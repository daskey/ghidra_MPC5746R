/* ###
 * IP: GHIDRA
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package ghidra.program.emulation;

import java.math.BigInteger;

/**
 * Single-precision arithmetic, conversions and compares as the e200z4's EFPU2 does them
 *
 * <p>
 * The embedded floating-point unit is not IEEE 754: it makes no infinities, NaNs or denormalized
 * numbers. These functions follow the results summary of the SPE Programming Environments
 * Manual (Rev. 0, appendix A, and the conversion pseudocode in section 5.3.2) and, for the fused
 * multiply-adds, engineering bulletin EB689. Values are single-precision encodings in an
 * {@code int}.
 * <ul>
 * <li>A denormalized operand counts as a zero of its sign.</li>
 * <li>An infinity or a NaN operand gives the largest normal number (pmax or nmax): with the
 * sign of the first such operand in an addition, with the product's sign in a multiplication.
 * Dividing by an infinity or a NaN gives a zero, dividing by a zero or a denormal the largest
 * number.</li>
 * <li>A result whose exact value lies beyond the largest normal number is the largest normal
 * number of its sign; one whose exact value lies closer to zero than the smallest normal number
 * is a zero.</li>
 * <li>A fused multiply-add multiplies exactly and rounds once.</li>
 * <li>Conversions to integers and fractions saturate. A NaN converts to 0, and so does a
 * negative number in an unsigned conversion.</li>
 * <li>A compare takes every encoding as the number its sign and magnitude bits give, NaNs and
 * infinities above the largest numbers; +0 and -0 are equal.</li>
 * </ul>
 *
 * <p>
 * SPEFSCR is neither read nor written: rounding is always to nearest, ties to even (the mode
 * after reset), and no status or sticky bit is set. The manual lets an implementation detect
 * overflow and underflow early from the operands' exponents; that is not modelled.
 */
public final class Efpu2 {
	private static final int SIGN = 0x80000000;
	/** The largest normal number; with the sign bit set, the most negative */
	private static final int MAX = 0x7F7FFFFF;

	private Efpu2() {
	}

	private static int exponent(int x) {
		return (x >>> 23) & 0xFF;
	}

	private static int fraction(int x) {
		return x & 0x7FFFFF;
	}

	/** An infinity or a NaN */
	private static boolean huge(int x) {
		return exponent(x) == 0xFF;
	}

	/** A zero or a denormalized number, which the EFPU2 takes for a zero */
	private static boolean tiny(int x) {
		return exponent(x) == 0;
	}

	private static int sign(int x) {
		return x & SIGN;
	}

	/** The significand of a normal number, its value times 2^(-exponentOf(x)), signed */
	private static BigInteger significand(int x) {
		BigInteger m = BigInteger.valueOf(0x800000 | fraction(x));
		return x < 0 ? m.negate() : m;
	}

	/** The power of two the significand of a normal number is scaled by */
	private static int exponentOf(int x) {
		return exponent(x) - 150;
	}

	/**
	 * The single nearest to {@code m} &times; 2<sup>e</sup>, ties to even; the largest number of
	 * its sign if it lies beyond the range, {@code underflow} if it lies closer to zero than the
	 * smallest normal number
	 *
	 * @param m a nonzero integer
	 * @param e its scale
	 * @param underflow the result for an exact value below the normal range
	 * @return the encoding
	 */
	private static int round(BigInteger m, int e, int underflow) {
		int sign = m.signum() < 0 ? SIGN : 0;
		BigInteger a = m.abs();
		int n = a.bitLength();
		// |value| < 2^(n+e): below 2^-126, the smallest normal number, whatever it rounds to
		if (n + e <= -126) {
			return underflow;
		}
		int shift = n - 24;
		BigInteger q;
		if (shift > 0) {
			q = a.shiftRight(shift);
			BigInteger rest = a.subtract(q.shiftLeft(shift));
			int half = rest.compareTo(BigInteger.ONE.shiftLeft(shift - 1));
			if (half > 0 || half == 0 && q.testBit(0)) {
				q = q.add(BigInteger.ONE);
				if (q.bitLength() > 24) {
					q = q.shiftRight(1);
					shift++;
				}
			}
		}
		else {
			q = a.shiftLeft(-shift);
		}
		// q holds 24 bits: the value is 1.f * 2^(biased - 127)
		int biased = e + shift + 150;
		if (biased > 254) {
			return sign | MAX;
		}
		return sign | biased << 23 | (q.intValue() & 0x7FFFFF);
	}

	/**
	 * The rounded sum of two normal numbers
	 */
	private static int sumOfNormals(int a, int b) {
		int e = Math.min(exponentOf(a), exponentOf(b));
		BigInteger sum = significand(a).shiftLeft(exponentOf(a) - e)
				.add(significand(b).shiftLeft(exponentOf(b) - e));
		if (sum.signum() == 0) {
			return 0; // x + -x is +0 when rounding to nearest
		}
		return round(sum, e, sum.signum() < 0 ? SIGN : 0);
	}

	/**
	 * {@code efsadd}: a + b
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return the encoding of the sum
	 */
	public static int add(int a, int b) {
		if (huge(a)) {
			return sign(a) | MAX;
		}
		if (huge(b)) {
			return sign(b) | MAX;
		}
		if (tiny(a)) {
			// zeros of opposite signs add to +0
			return tiny(b) ? a & b & SIGN : b;
		}
		if (tiny(b)) {
			return a;
		}
		return sumOfNormals(a, b);
	}

	/**
	 * {@code efssub}: a - b, which in every case is a + (-b)
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return the encoding of the difference
	 */
	public static int subtract(int a, int b) {
		return add(a, b ^ SIGN);
	}

	/**
	 * {@code efsmul}: a * b
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return the encoding of the product
	 */
	public static int multiply(int a, int b) {
		int sign = (a ^ b) & SIGN;
		if (tiny(a) || tiny(b)) {
			return sign;
		}
		if (huge(a) || huge(b)) {
			return sign | MAX;
		}
		return round(significand(a).multiply(significand(b)), exponentOf(a) + exponentOf(b),
			sign);
	}

	/**
	 * {@code efsdiv}: a / b
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return the encoding of the quotient
	 */
	public static int divide(int a, int b) {
		int sign = (a ^ b) & SIGN;
		if (huge(b)) {
			return sign;
		}
		if (tiny(b)) {
			return sign | MAX;
		}
		if (huge(a)) {
			return sign | MAX;
		}
		if (tiny(a)) {
			return sign;
		}
		// A quotient of 26 or 27 bits and a sticky bit for the remainder round as the exact
		// quotient does
		long dividend = (long) (0x800000 | fraction(a)) << 26;
		long divisor = 0x800000 | fraction(b);
		long quotient = dividend / divisor;
		long m = quotient << 1 | (dividend % divisor != 0 ? 1 : 0);
		BigInteger signed = BigInteger.valueOf(sign != 0 ? -m : m);
		return round(signed, exponentOf(a) - exponentOf(b) - 27, sign);
	}

	/**
	 * The fused multiply-adds: a * b + d, or a * b - d with {@code subtract}, the result negated
	 * with {@code negate}. EB689 describes the special cases:
	 * <ul>
	 * <li>A zero or denormal factor makes the product a zero of the product's sign.</li>
	 * <li>Otherwise an infinite or NaN factor makes the result the largest number of the
	 * product's sign, negated for the negative forms (EB689 says so for {@code efsnmsub}; its
	 * text for {@code efsnmadd} omits the negation, taken here for a slip).</li>
	 * <li>Otherwise an infinite or NaN rD makes the result the largest number of the sign rD
	 * takes in the sum.</li>
	 * <li>A result below the normal range is +0, -0 for the negative forms, whatever the sign of
	 * the exact result, as EB689 gives for rounding to nearest.</li>
	 * </ul>
	 */
	private static int fused(int a, int b, int d, boolean subtract, boolean negate) {
		int productSign = (a ^ b) & SIGN;
		int addend = subtract ? d ^ SIGN : d;
		int result;
		if (!tiny(a) && !tiny(b) && (huge(a) || huge(b))) {
			result = productSign | MAX;
		}
		else if (huge(addend)) {
			result = sign(addend) | MAX;
		}
		else if (tiny(a) || tiny(b)) {
			// a zero product: the addend, or a zero (+0 unless both zeros are negative)
			result = tiny(addend) ? productSign & addend & SIGN : addend;
		}
		else {
			BigInteger product = significand(a).multiply(significand(b));
			int productExponent = exponentOf(a) + exponentOf(b);
			if (tiny(addend)) {
				result = round(product, productExponent, 0);
			}
			else {
				int e = Math.min(productExponent, exponentOf(addend));
				BigInteger sum = product.shiftLeft(productExponent - e)
						.add(significand(addend).shiftLeft(exponentOf(addend) - e));
				result = sum.signum() == 0 ? 0 : round(sum, e, 0);
			}
		}
		return negate ? result ^ SIGN : result;
	}

	/**
	 * {@code efsmadd}: a * b + d, rounded once
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @param d the encoding in rD before the instruction
	 * @return the encoding of the result
	 */
	public static int multiplyAdd(int a, int b, int d) {
		return fused(a, b, d, false, false);
	}

	/**
	 * {@code efsmsub}: a * b - d, rounded once
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @param d the encoding in rD before the instruction
	 * @return the encoding of the result
	 */
	public static int multiplySubtract(int a, int b, int d) {
		return fused(a, b, d, true, false);
	}

	/**
	 * {@code efsnmadd}: -(a * b + d), rounded once
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @param d the encoding in rD before the instruction
	 * @return the encoding of the result
	 */
	public static int negativeMultiplyAdd(int a, int b, int d) {
		return fused(a, b, d, false, true);
	}

	/**
	 * {@code efsnmsub}: -(a * b - d), rounded once
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @param d the encoding in rD before the instruction
	 * @return the encoding of the result
	 */
	public static int negativeMultiplySubtract(int a, int b, int d) {
		return fused(a, b, d, true, true);
	}

	/**
	 * The conversions to integers and fractions, CnvtFP32ToI32Sat in the SPE manual:
	 * {@code efsctui}, {@code efsctsi}, {@code efsctuf}, {@code efsctsf}, {@code efsctuiz} and
	 * {@code efsctsiz}
	 *
	 * <p>
	 * A fraction is the value times 2<sup>32</sup> (unsigned) or 2<sup>31</sup> (signed). Values
	 * out of range give the nearest end of the range, +infinity included: the manual's results
	 * table gives 0x7FFFFFFF for {@code efsctuf} of +infinity, its pseudocode 0xFFFFFFFF, the
	 * same as for any other value of 1 or more, which is followed here.
	 *
	 * @param b the encoding in rB
	 * @param signed whether the result is signed
	 * @param fraction whether the result is a fraction rather than an integer
	 * @param truncate whether to round toward zero (the z forms) rather than to nearest even
	 * @return the integer or fraction
	 */
	public static int toInteger(int b, boolean signed, boolean fraction, boolean truncate) {
		boolean negative = b < 0;
		int highest = signed ? negative ? 0x80000000 : 0x7FFFFFFF : negative ? 0 : 0xFFFFFFFF;
		if (huge(b)) {
			return fraction(b) != 0 ? 0 : highest;
		}
		if (tiny(b) || !signed && negative) {
			return 0;
		}
		int exponent = exponent(b);
		int maxExponent;
		int shift;
		if (fraction) {
			maxExponent = 126;
			shift = 126 - exponent + (signed ? 1 : 0);
		}
		else {
			// -2^31 is the one value with exponent 158 a signed integer holds
			boolean lowest = signed && negative && exponent == 158 && fraction(b) == 0;
			maxExponent = signed && !lowest ? 157 : 158;
			shift = 158 - exponent;
		}
		if (exponent > maxExponent) {
			return highest;
		}
		// the significand with its leading one in bit 31, shifted right with guard and sticky bits
		long significand = (0x800000L | fraction(b)) << 8;
		long result;
		boolean guard;
		boolean sticky;
		if (shift == 0) {
			result = significand;
			guard = false;
			sticky = false;
		}
		else if (shift <= 32) {
			result = significand >>> shift;
			guard = (significand >>> (shift - 1) & 1) != 0;
			sticky = (significand & ((1L << (shift - 1)) - 1)) != 0;
		}
		else {
			result = 0;
			guard = false;
			sticky = true;
		}
		if (!truncate && guard && (sticky || (result & 1) != 0)) {
			result++;
		}
		return (int) (negative ? -result : result);
	}

	/** The number an encoding stands for in a compare, scaled to an integer */
	private static long ordered(int x) {
		long magnitude = x & 0x7FFFFFFF;
		return x < 0 ? -magnitude : magnitude;
	}

	/**
	 * {@code efscmpgt} and {@code efststgt}
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return whether a &gt; b
	 */
	public static boolean greater(int a, int b) {
		return ordered(a) > ordered(b);
	}

	/**
	 * {@code efscmplt} and {@code efststlt}
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return whether a &lt; b
	 */
	public static boolean less(int a, int b) {
		return ordered(a) < ordered(b);
	}

	/**
	 * {@code efscmpeq} and {@code efststeq}
	 *
	 * @param a the encoding in rA
	 * @param b the encoding in rB
	 * @return whether a = b
	 */
	public static boolean equal(int a, int b) {
		return ordered(a) == ordered(b);
	}

	/**
	 * {@code efsabs}: the sign bit cleared, whatever the value (the manual leaves the handling of
	 * infinities, NaNs and denormals to the implementation; this is its pseudocode)
	 *
	 * @param a the encoding in rA
	 * @return the encoding of |a|
	 */
	public static int absolute(int a) {
		return a & ~SIGN;
	}

	/**
	 * {@code efsnabs}: the sign bit set
	 *
	 * @param a the encoding in rA
	 * @return the encoding of -|a|
	 */
	public static int negativeAbsolute(int a) {
		return a | SIGN;
	}

	/**
	 * {@code efsneg}: the sign bit inverted
	 *
	 * @param a the encoding in rA
	 * @return the encoding of -a
	 */
	public static int negate(int a) {
		return a ^ SIGN;
	}
}
