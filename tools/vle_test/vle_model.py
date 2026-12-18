"""Independent model of the e200z4 VLE instructions tested by vle_tests.py.

Written from the Power ISA 2.06 Book VLE and EREF 2.0 descriptions, and for EFPU2 from the
SPE Programming Environments Manual and EB689, not from the SLEIGH or the module's Java.
Each handler gets the decoded operands (as Ghidra displays them) and the machine state, and
returns the new values of the registers it writes, the bytes it stores and the next PC.
Encodings whose result the architecture leaves undefined raise Skip.
"""
import math
import re
import struct
from fractions import Fraction

M32 = 0xFFFFFFFF
LT, GT, EQ, SO = 8, 4, 2, 1


class Skip(Exception):
    """The architecture leaves the result undefined, or the case is outside the model."""


def pattern(address):
    """Memory contents outside the test code; RunVleTests.pattern must agree."""
    return ((address * 0x9E3779B1) & M32) >> 24


def s32(v):
    v &= M32
    return v - (1 << 32) if v & 0x80000000 else v


def sext(v, bits):
    v &= (1 << bits) - 1
    return v - (1 << bits) if v >> (bits - 1) else v


def rotl(v, n):
    n &= 31
    v &= M32
    return ((v << n) | (v >> (32 - n))) & M32 if n else v


def mask(mb, me):
    """PowerPC MASK(mb, me) with bit 0 the most significant."""
    if mb <= me:
        return sum(1 << (31 - i) for i in range(mb, me + 1))
    return M32 & ~mask(me + 1, mb - 1) if me + 1 <= mb - 1 else M32


def cr_signed(result, so):
    r = s32(result)
    return (LT if r < 0 else GT if r > 0 else EQ) | (SO if so else 0)


def compare(a, b, so):
    return (LT if a < b else GT if a > b else EQ) | (SO if so else 0)


# ---- operand parsing ----------------------------------------------------------------------

MEM_RE = re.compile(r'^(-?0x[0-9a-f]+|-?\d+)\((r\d+|0)\)$')


def num(text):
    return int(text, 0)


def reg(text):
    if not re.fullmatch(r'r\d+', text):
        raise ValueError(f'not a register: {text}')
    return int(text[1:])


def reg_or_zero(text):
    """X-form rA shown as 0 when the field is 0 and means the value 0."""
    return None if text == '0' else reg(text)


def crf(text):
    return int(text[2:])


def crbit(text):
    """A CR bit as the field and its mask: '4*cr7+so', or 'gt' in cr0."""
    m = re.fullmatch(r'(?:4\*cr(\d)\+)?(lt|gt|eq|so)', text)
    return int(m.group(1) or 0), {'lt': LT, 'gt': GT, 'eq': EQ, 'so': SO}[m.group(2)]


def memop(text):
    m = MEM_RE.match(text)
    return num(m.group(1)), (None if m.group(2) == '0' else int(m.group(2)[1:]))


# ---- machine state ------------------------------------------------------------------------

def check_access(ea, size):
    """The emulator faults on an access past the end of the address space instead of
    wrapping around; such addresses are not memory on the MPC5746R anyway."""
    if ea + size > M32 + 1:
        raise Skip('access wraps past 0xffffffff')


class State:
    def __init__(self, values, address, image):
        self.gpr = values[:32]
        self.cr = values[32:40]
        self.so, self.ov, self.ca = values[40:43]
        self.lr, self.ctr = values[43:45]
        self.address = address
        self.image = image  # address -> byte of the test code

    def load(self, ea, size):
        check_access(ea, size)
        value = 0
        for i in range(size):
            a = (ea + i) & M32
            value = (value << 8) | self.image.get(a, pattern(a))
        return value


class Result:
    def __init__(self):
        self.gpr = {}
        self.cr = {}
        self.xer = {}
        self.lr = None
        self.ctr = None
        self.pc = None
        self.memory = {}

    def store(self, ea, size, value):
        check_access(ea, size)
        for i in range(size):
            self.memory[(ea + i) & M32] = (value >> (8 * (size - 1 - i))) & 0xFF


# ---- floating point -----------------------------------------------------------------------
# The EFPU2 as the SPE Programming Environments Manual describes it (the results tables of
# Appendix A and the CnvtFP32ToI32Sat pseudocode) and EB689 the fused multiply-adds. Values are
# exact fractions; rounding is to nearest even, the mode after reset.

SIGN = 0x80000000
PMAX = 0x7F7FFFFF             # the largest number
PMIN = Fraction(1, 1 << 126)  # the smallest normal number


def f32(bits):
    return struct.unpack('>f', struct.pack('>I', bits & M32))[0]


def bits(f):
    try:
        return struct.unpack('>I', struct.pack('>f', f))[0]
    except OverflowError:
        return 0x7F800000 if f > 0 else 0xFF800000


def normal(b):
    e = (b >> 23) & 0xFF
    return 0 < e < 255


def need_normal(*values):
    """efsmax and efsmin are IEEE p-code: denormals, infinities and NaNs are beyond them by
    design (see the README's modelling notes)."""
    for v in values:
        if not (normal(v) or v & 0x7FFFFFFF == 0):
            raise Skip('operand not zero or normal')


def kind(x):
    """'huge' (an infinity or NaN), 'tiny' (a zero or denormal) or 'norm'"""
    e = (x >> 23) & 0xFF
    return 'huge' if e == 0xFF else 'tiny' if e == 0 else 'norm'


def value(x):
    """The exact value of a normal number"""
    v = Fraction((x & 0x7FFFFF) | 0x800000) * Fraction(2) ** (((x >> 23) & 0xFF) - 150)
    return -v if x & SIGN else v


def largest(sign):
    return sign & SIGN | PMAX


def single(v, underflow=None):
    """A nonzero exact result as the EFPU2 delivers it: rounded to nearest even; beyond the
    largest number, that number with the result's sign; below the smallest normal number, a
    zero with the result's sign, or `underflow`."""
    sign = SIGN if v < 0 else 0
    a = abs(v)
    if a < PMIN:
        return sign if underflow is None else underflow
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fraction(2) ** e > a:
        e -= 1  # now 2^e <= a < 2^(e+1)
    q = a / Fraction(2) ** (e - 23)  # the significand, in [2^23, 2^24)
    n, rest = divmod(q.numerator, q.denominator)
    if 2 * rest > q.denominator or (2 * rest == q.denominator and n & 1):
        n += 1
    if n == 1 << 24:
        n, e = n >> 1, e + 1
    if e + 127 > 254:
        return largest(sign)
    return sign | (e + 127) << 23 | (n & 0x7FFFFF)


def efs_add(a, b):
    """Table A-1: an infinity or NaN gives the largest number of its sign, A's first; a zero
    or denormal counts as zero"""
    ka, kb = kind(a), kind(b)
    if ka == 'huge':
        return largest(a)
    if kb == 'huge':
        return largest(b)
    if ka == 'tiny' and kb == 'tiny':
        return a & b & SIGN  # -0 only when both are negative
    if ka == 'tiny':
        return b
    if kb == 'tiny':
        return a
    v = value(a) + value(b)
    return single(v) if v else 0


def efs_sub(a, b):
    ka, kb = kind(a), kind(b)
    if ka == 'huge':
        return largest(a)
    if kb == 'huge':
        return largest(b ^ SIGN)
    if ka == 'tiny' and kb == 'tiny':
        return a & ~b & SIGN  # -0 only when A is negative and B positive
    if ka == 'tiny':
        return b ^ SIGN
    if kb == 'tiny':
        return a
    v = value(a) - value(b)
    return single(v) if v else 0


def efs_mul(a, b):
    sign = (a ^ b) & SIGN
    ka, kb = kind(a), kind(b)
    if 'tiny' in (ka, kb):
        return sign
    if 'huge' in (ka, kb):
        return largest(sign)
    return single(value(a) * value(b))


def efs_div(a, b):
    sign = (a ^ b) & SIGN
    ka, kb = kind(a), kind(b)
    if kb == 'huge':
        return sign
    if kb == 'tiny':
        return largest(sign)
    if ka == 'huge':
        return largest(sign)
    if ka == 'tiny':
        return sign
    return single(value(a) / value(b))


def efs_fused(a, b, d, subtract, negate):
    """EB689: a * b + d, or a * b - d, rounded once, and negated for efsnmadd and efsnmsub.
    A zero or denormal factor makes the product a zero of its sign; otherwise an infinite or
    NaN factor makes the result the largest number of the product's sign (EB689 says
    negated for efsnmsub, and its efsnmadd text, which leaves the negation out, is taken to
    mean the same). An infinite or NaN rD then gives the largest number of the addend's
    sign. An underflow gives +0 before the negation."""
    ka, kb, kd = kind(a), kind(b), kind(d)
    product_sign = (a ^ b) & SIGN
    addend = d ^ SIGN if subtract else d
    if 'tiny' not in (ka, kb) and 'huge' in (ka, kb):
        r = largest(product_sign)
    elif kd == 'huge':
        r = largest(addend)
    else:
        p = 0 if 'tiny' in (ka, kb) else value(a) * value(b)
        q = 0 if kd == 'tiny' else value(addend)
        if p + q:
            r = single(p + q, underflow=0)
        elif p == 0 and q == 0:
            r = product_sign & addend & SIGN  # two zeros add as in IEEE 754
        else:
            r = 0  # exact cancellation
    return r ^ SIGN if negate else r


def efs_convert(x, signed, fraction, rounding):
    """CnvtFP32ToI32Sat: NaNs give 0, infinities and values out of range saturate, denormals
    and negative values converted to unsigned give 0; a fraction is the value times 2^32
    (unsigned) or 2^31 (signed). Rounding is to nearest even, or toward zero without
    `rounding`."""
    sign, exp, frac = x >> 31, (x >> 23) & 0xFF, x & 0x7FFFFF
    saturated = (0x80000000 if sign else 0x7FFFFFFF) if signed else (0 if sign else M32)
    if exp == 0xFF:
        return 0 if frac else saturated
    if exp == 0 and frac:
        return 0
    if not signed and sign:
        return 0
    if exp == 0:
        return 0
    if fraction:
        max_exp, shift = 126, 126 - exp + (1 if signed else 0)
    else:
        max_exp, shift = 158, 158 - exp
        if signed and (exp != 158 or frac or not sign):
            max_exp -= 1  # only -2^31 itself has the exponent of 2^31
    if exp > max_exp:
        return saturated
    result = (0x800000 | frac) << 8
    guard = sticky = 0
    for _ in range(shift):
        sticky |= guard
        guard = result & 1
        result >>= 1
    if rounding and guard and (sticky or result & 1):
        result += 1
    return (-result) & M32 if signed and sign else result


def efs_order(x):
    """Compares treat NaNs, infinities and denormals as normal numbers, and +0 as -0"""
    m = x & 0x7FFFFFFF
    return -m if x & SIGN else m


# ---- instruction semantics ----------------------------------------------------------------

def execute(mnemonic, operands, st, length):
    """Returns a Result, or raises Skip."""
    r = Result()
    g = st.gpr
    ops = operands.split('|') if operands else []
    nia = (st.address + length) & M32
    r.pc = nia
    base = mnemonic.rstrip('.')
    record = mnemonic.endswith('.')

    def setg(n, v):
        r.gpr[n] = v & M32

    def cr0(v):
        r.cr[0] = cr_signed(v, st.so)

    def branch(target, link=False):
        r.pc = target & M32
        if link:
            r.lr = nia

    def cond(field, name):
        c = st.cr[field]
        return {'eq': c & EQ, 'ne': not c & EQ, 'lt': c & LT, 'ge': not c & LT,
                'gt': c & GT, 'le': not c & GT, 'so': c & SO, 'ns': not c & SO}[name]

    # -- branches --
    m = re.fullmatch(r'(se|e)_b(eq|ne|lt|ge|gt|le|so|ns)(l?)', mnemonic)
    if m:
        field = crf(ops[0]) if len(ops) == 2 else 0
        target = num(ops[-1])
        if m.group(3):
            r.lr = nia
        if cond(field, m.group(2)):
            r.pc = target
        return r
    if mnemonic in ('se_b', 'e_b', 'se_bl', 'e_bl'):
        branch(num(ops[0]), mnemonic.endswith('l'))
        return r
    m = re.fullmatch(r'e_bd(n?)z(l?)', mnemonic)
    if m:
        r.ctr = (st.ctr - 1) & M32
        if m.group(2):
            r.lr = nia
        if bool(r.ctr) == bool(m.group(1)):
            r.pc = num(ops[0])
        return r
    if mnemonic in ('se_blr', 'se_blrl'):
        branch(st.lr & ~1, mnemonic == 'se_blrl')
        return r
    if mnemonic in ('se_bctr', 'se_bctrl'):
        if st.ctr & 1:
            raise Skip('odd CTR: the p-code does not clear bit 0 (README)')
        branch(st.ctr, mnemonic == 'se_bctrl')
        return r

    # -- loads and stores --
    loads = {'lbz': (1, False), 'lhz': (2, False), 'lha': (2, True), 'lwz': (4, False)}
    stores = {'stb': 1, 'sth': 2, 'stw': 4}
    # se_ and e_ D-forms (e_...u: update), and X-forms (...x, ...ux)
    m = re.fullmatch(r'(se_|e_)?(lbz|lhz|lha|lwz|stb|sth|stw)(u?)(x?)', base)
    if m and (m.group(1) or m.group(4)):
        prefix, op, update, indexed = m.groups()
        rt = reg(ops[0])
        if indexed:
            ra = reg_or_zero(ops[1])
            ea = ((g[ra] if ra is not None else 0) + g[reg(ops[2])]) & M32
        elif prefix == 'se_':
            disp, ra = memop(ops[1])
            ea = (g[ra] + disp) & M32  # se_ forms use (RX), never 0
        else:
            disp, ra = memop(ops[1])
            ea = ((g[ra] if ra is not None else 0) + disp) & M32
        if update:
            if ra is None or (op in loads and ra == rt):
                raise Skip('invalid update form')
            setg(ra, ea)
        if op in loads:
            size, signed = loads[op]
            v = st.load(ea, size)
            setg(rt, sext(v, 8 * size) if signed else v)
        else:
            r.store(ea, stores[op], g[rt])
        return r
    if mnemonic in ('e_lmw', 'e_stmw'):
        rt = reg(ops[0])
        disp, ra = memop(ops[1])
        ea = ((g[ra] if ra is not None else 0) + disp) & M32
        if mnemonic == 'e_lmw' and ra is not None and ra >= rt:
            raise Skip('rA in the loaded range')
        for i, n in enumerate(range(rt, 32)):
            if mnemonic == 'e_lmw':
                setg(n, st.load(ea + 4 * i, 4))
            else:
                r.store(ea + 4 * i, 4, g[n])
        return r
    # -- 16-bit integer --
    if mnemonic.startswith('se_'):
        rx = reg(ops[0])
        x = g[rx]
        y = g[reg(ops[1])] if len(ops) > 1 and ops[1].startswith('r') else None
        imm = num(ops[1]) if len(ops) > 1 and not ops[1].startswith('r') else None
        if base == 'se_add':
            setg(rx, x + y)
        elif base == 'se_addi':
            setg(rx, x + imm)
        elif base == 'se_and':
            setg(rx, x & y)
            if record:
                cr0(x & y)
        elif base == 'se_andc':
            setg(rx, x & ~y)
        elif base == 'se_andi':
            setg(rx, x & imm)
        elif base == 'se_or':
            setg(rx, x | y)
        elif base == 'se_sub':
            setg(rx, x - y)
        elif base == 'se_subf':
            setg(rx, y - x)
        elif base == 'se_subi':
            setg(rx, x - imm)
            if record:
                cr0(x - imm)
        elif base == 'se_mullw':
            setg(rx, x * y)
        elif base == 'se_neg':
            setg(rx, -x)
        elif base == 'se_not':
            setg(rx, ~x)
        elif base == 'se_mr':
            setg(rx, y)
        elif base in ('se_mfar', 'se_mtar'):
            setg(rx, y)
        elif base == 'se_li':
            setg(rx, imm)
        elif base == 'se_bclri':
            setg(rx, x & ~(0x80000000 >> imm))
        elif base == 'se_bseti':
            setg(rx, x | (0x80000000 >> imm))
        elif base == 'se_bgeni':
            setg(rx, 0x80000000 >> imm)
        elif base == 'se_bmaski':
            setg(rx, M32 if imm == 0 else (1 << imm) - 1)
        elif base == 'se_btsti':
            r.cr[0] = (GT if x & (0x80000000 >> imm) else EQ) | (SO if st.so else 0)
        elif base == 'se_cmp':
            r.cr[0] = compare(s32(x), s32(y), st.so)
        elif base == 'se_cmpl':
            r.cr[0] = compare(x, y, st.so)
        elif base == 'se_cmpi':
            r.cr[0] = compare(s32(x), imm, st.so)
        elif base == 'se_cmpli':
            r.cr[0] = compare(x, imm, st.so)
        elif base == 'se_cmph':
            r.cr[0] = compare(sext(x & 0xFFFF, 16), sext(y & 0xFFFF, 16), st.so)
        elif base == 'se_cmphl':
            r.cr[0] = compare(x & 0xFFFF, y & 0xFFFF, st.so)
        elif base == 'se_extsb':
            setg(rx, sext(x, 8))
        elif base == 'se_extsh':
            setg(rx, sext(x, 16))
        elif base == 'se_extzb':
            setg(rx, x & 0xFF)
        elif base == 'se_extzh':
            setg(rx, x & 0xFFFF)
        elif base == 'se_slwi':
            setg(rx, x << imm)
        elif base == 'se_srwi':
            setg(rx, x >> imm)
        elif base == 'se_srawi':
            setg(rx, s32(x) >> imm)
            r.xer['ca'] = int(s32(x) < 0 and (x & ((1 << imm) - 1)) != 0)
        elif base in ('se_slw', 'se_srw', 'se_sraw'):
            n = y & 0x3F
            if base == 'se_slw':
                setg(rx, 0 if n > 31 else x << n)
            elif base == 'se_srw':
                setg(rx, 0 if n > 31 else x >> n)
            else:
                setg(rx, s32(x) >> min(n, 31))
                r.xer['ca'] = int(s32(x) < 0 and (x & ((1 << min(n, 32)) - 1) & M32) != 0)
        elif base == 'se_mfctr':
            setg(rx, st.ctr)
        elif base == 'se_mflr':
            setg(rx, st.lr)
        elif base == 'se_mtctr':
            r.ctr = x
        elif base == 'se_mtlr':
            r.lr = x
        else:
            raise KeyError(mnemonic)
        return r

    # -- 32-bit VLE integer --
    if mnemonic.startswith('e_'):
        if base in ('e_add16i', 'e_addi', 'e_mulli', 'e_subfic'):
            rd, ra, imm = reg(ops[0]), reg(ops[1]), num(ops[2])
            a = g[ra]
            if base == 'e_add16i':
                v = a + imm
            elif base == 'e_addi':
                v = a + imm
            elif base == 'e_mulli':
                v = s32(a) * s32(imm)
            else:
                v = imm - a
                r.xer['ca'] = int((~a & M32) + (imm & M32) + 1 > M32)
            setg(rd, v)
            if record:
                cr0(v)
        elif base in ('e_add2is', 'e_or2i', 'e_or2is', 'e_and2i', 'e_and2is', 'e_li', 'e_lis',
                      'e_cmp16i', 'e_cmpl16i'):
            rd, imm = reg(ops[0]), num(ops[1])
            d = g[rd]
            if base == 'e_add2is':
                setg(rd, d + (imm << 16))
            elif base == 'e_or2i':
                setg(rd, d | (imm & 0xFFFF))
            elif base == 'e_or2is':
                setg(rd, d | ((imm & 0xFFFF) << 16))
            elif base == 'e_and2i':
                setg(rd, d & (imm & 0xFFFF))
                cr0(d & (imm & 0xFFFF))
            elif base == 'e_and2is':
                setg(rd, d & ((imm & 0xFFFF) << 16))
                cr0(d & ((imm & 0xFFFF) << 16))
            elif base == 'e_li':
                setg(rd, imm)
            elif base == 'e_lis':
                setg(rd, imm << 16)
            elif base == 'e_cmp16i':
                r.cr[0] = compare(s32(d), s32(imm), st.so)
            else:
                r.cr[0] = compare(d, imm & M32, st.so)
        elif base in ('e_andi', 'e_ori', 'e_xori'):
            ra, rs, imm = reg(ops[0]), reg(ops[1]), num(ops[2]) & M32
            s = g[rs]
            v = {'e_andi': s & imm, 'e_ori': s | imm, 'e_xori': s ^ imm}[base]
            setg(ra, v)
            if record:
                cr0(v)
        elif base in ('e_cmpi', 'e_cmpli'):
            field, ra, imm = crf(ops[0]), reg(ops[1]), num(ops[2])
            if base == 'e_cmpi':
                r.cr[field] = compare(s32(g[ra]), s32(imm), st.so)
            else:
                r.cr[field] = compare(g[ra], imm & M32, st.so)
        elif base in ('e_rlwinm', 'e_rlwimi'):
            ra, rs, sh, mb, me = reg(ops[0]), reg(ops[1]), num(ops[2]), num(ops[3]), num(ops[4])
            rot, m = rotl(g[rs], sh), mask(mb, me)
            setg(ra, rot & m if base == 'e_rlwinm' else (rot & m) | (g[ra] & ~m))
        elif base == 'e_rlw':
            ra, rs, rb = reg(ops[0]), reg(ops[1]), reg(ops[2])
            v = rotl(g[rs], g[rb] & 31)
            setg(ra, v)
            if record:
                cr0(v)
        elif base in ('e_slwi', 'e_srwi'):
            ra, rs, sh = reg(ops[0]), reg(ops[1]), num(ops[2])
            v = g[rs] << sh if base == 'e_slwi' else g[rs] >> sh
            setg(ra, v)
            if record:
                cr0(v)
        elif base in ('e_addbus', 'e_addhus', 'e_addwus', 'e_addwss', 'e_subfbus', 'e_subfhus'):
            rd, a, b = reg(ops[0]), g[reg(ops[1])], g[reg(ops[2])]
            width = {'b': 8, 'h': 16, 'w': 32}[base[-3]]
            top = (1 << width) - 1
            a, b = a & top, b & top
            if base == 'e_addwss':
                v = max(-(1 << 31), min((1 << 31) - 1, s32(a) + s32(b)))
            elif base.startswith('e_add'):
                v = min(top, a + b)
            else:
                v = max(0, b - a)
            setg(rd, v)
        elif base in ('e_cmph', 'e_cmphl'):
            field, a, b = crf(ops[0]), g[reg(ops[1])] & 0xFFFF, g[reg(ops[2])] & 0xFFFF
            if base == 'e_cmph':
                a, b = sext(a, 16), sext(b, 16)
            r.cr[field] = compare(a, b, st.so)
        elif base in ('e_cmph16i', 'e_cmphl16i'):
            a, imm = g[reg(ops[0])] & 0xFFFF, num(ops[1]) & 0xFFFF
            if base == 'e_cmph16i':
                a, imm = sext(a, 16), sext(imm, 16)
            r.cr[0] = compare(a, imm, st.so)
        elif base == 'e_mcrf':
            r.cr[crf(ops[0])] = st.cr[crf(ops[1])]
        elif base in ('e_crand', 'e_crandc', 'e_creqv', 'e_crnand', 'e_crnor', 'e_cror',
                      'e_crorc', 'e_crxor'):
            (fd, bd), (fa, ba), (fb, bb) = crbit(ops[0]), crbit(ops[1]), crbit(ops[2])
            a, b = bool(st.cr[fa] & ba), bool(st.cr[fb] & bb)
            v = {'e_crand': a and b, 'e_crandc': a and not b, 'e_creqv': a == b,
                 'e_crnand': not (a and b), 'e_crnor': not (a or b), 'e_cror': a or b,
                 'e_crorc': a or not b, 'e_crxor': a != b}[base]
            r.cr[fd] = (st.cr[fd] & ~bd) | (bd if v else 0)
        elif base == 'e_rlwi':
            ra, rs, sh = reg(ops[0]), reg(ops[1]), num(ops[2])
            v = rotl(g[rs], sh)
            setg(ra, v)
            if record:
                cr0(v)
        elif base == 'e_addic':
            rd, a, imm = reg(ops[0]), g[reg(ops[1])], num(ops[2]) & M32
            v = a + imm
            r.xer['ca'] = int(v > M32)
            setg(rd, v)
            if record:
                cr0(v & M32)
        elif base in ('e_add2i', 'e_mull2i'):
            ra, imm = reg(ops[0]), num(ops[1])
            v = g[ra] + imm if base == 'e_add2i' else s32(g[ra]) * imm
            setg(ra, v)
            if record:
                cr0(v & M32)
        elif base in ('e_ldmvgprw', 'e_stmvgprw'):
            disp, ra = memop(ops[0])
            ea = ((g[ra] if ra is not None else 0) + disp) & M32
            regs = [0] + list(range(3, 13))  # the volatile GPRs, r0 and r3-r12
            if base == 'e_ldmvgprw' and ra in regs:
                raise Skip('rA in the loaded registers')
            for i, n in enumerate(regs):
                if base == 'e_ldmvgprw':
                    setg(n, st.load(ea + 4 * i, 4))
                else:
                    r.store(ea + 4 * i, 4, g[n])
        else:
            raise KeyError(mnemonic)
        return r

    # -- EFPU2 --
    if mnemonic.startswith('efs'):
        compares = base.startswith(('efscmp', 'efstst'))
        rd = crf(ops[0]) if compares else reg(ops[0])
        a = g[reg(ops[1])]
        b = g[reg(ops[2])] if len(ops) > 2 else None
        if base in ('efsabs', 'efsnabs', 'efsneg'):
            setg(rd, {'efsabs': a & ~SIGN, 'efsnabs': a | SIGN, 'efsneg': a ^ SIGN}[base])
        elif base in ('efsadd', 'efssub', 'efsmul', 'efsdiv'):
            op = {'efsadd': efs_add, 'efssub': efs_sub, 'efsmul': efs_mul, 'efsdiv': efs_div}[base]
            setg(rd, op(a, b))
        elif base in ('efsmadd', 'efsmsub', 'efsnmadd', 'efsnmsub'):
            setg(rd, efs_fused(a, b, g[rd], base.endswith('sub'), base.startswith('efsn')))
        elif base in ('efsmax', 'efsmin'):
            need_normal(a, b)
            x, y = f32(a), f32(b)
            if x == y:
                raise Skip('equal values: sign of zero')
            setg(rd, a if (x > y) == (base == 'efsmax') else b)
        elif base in ('efscfsi', 'efscfui', 'efscfsf', 'efscfuf'):
            v = Fraction(s32(a) if base[-2] == 's' else a)
            if base.endswith('f'):
                v /= 1 << (31 if base[-2] == 's' else 32)
            setg(rd, single(v) if v else 0)
        elif base == 'efssqrt':
            if not (a == 0 or (normal(a) and not a & SIGN)):
                raise Skip('operand not +0 or a positive normal number')
            setg(rd, bits(math.sqrt(f32(a))))  # one rounding: 53 >= 2 * 24 + 2 bits
        elif re.fullmatch(r'efsct[su][if]z?', base):
            setg(rd, efs_convert(a, base[5] == 's', base[6] == 'f', not base.endswith('z')))
        elif compares:
            x, y = efs_order(a), efs_order(b)
            hit = {'gt': x > y, 'lt': x < y, 'eq': x == y}[base[-2:]]
            r.cr[rd] = ('gt-only', GT if hit else 0)
        else:
            raise KeyError(mnemonic)
        return r

    # -- 32-bit X-form integer --
    d = reg(ops[0]) if ops and ops[0].startswith('r') else None
    m = (re.fullmatch(r'(add|addc|adde|addme|addze|subf|subfc|subfe|subfme|subfze|neg|mullw|'
                      r'divw|divwu)(o)', base) or
         re.fullmatch(r'(addc|adde|addme|addze|subfc|subfe|subfme|subfze)()', base))
    if m:
        op, overflow = m.group(1), bool(m.group(2))
        a = g[reg(ops[1])]
        b = g[reg(ops[2])] if len(ops) > 2 else 0
        if op in ('addme', 'subfme'):
            b = M32  # rB is -1
        ca = None
        if op in ('add', 'addc', 'adde', 'addme', 'addze'):
            cin = st.ca if op in ('adde', 'addme', 'addze') else 0
            full, sv = a + b + cin, s32(a) + s32(b) + cin
            if op != 'add':
                ca = int(full > M32)
        elif op in ('subf', 'subfc', 'subfe', 'subfme', 'subfze'):  # ~rA + rB + 1, or + CA
            cin = 1 if op in ('subf', 'subfc') else st.ca
            full, sv = (~a & M32) + b + cin, -s32(a) - 1 + s32(b) + cin
            if op != 'subf':
                ca = int(full > M32)
        elif op == 'neg':
            full = sv = -s32(a)
        elif op == 'mullw':
            full = sv = s32(a) * s32(b)
        elif op == 'divw':
            if b == 0 or (a == 0x80000000 and b == M32):
                raise Skip('undefined quotient')
            q = abs(s32(a)) // abs(s32(b))
            full = sv = q if (s32(a) < 0) == (s32(b) < 0) else -q
        else:
            if b == 0:
                raise Skip('undefined quotient')
            full = sv = a // b
        setg(d, full)
        if ca is not None:
            r.xer['ca'] = ca
        so = st.so
        if overflow:
            ov = 0 if op == 'divwu' else int(not -2**31 <= sv < 2**31)
            r.xer['ov'] = ov
            so = int(st.so or ov)
            r.xer['so'] = so
        if record:
            r.cr[0] = cr_signed(full & M32, so)
        return r
    if base in ('add', 'subf', 'divw', 'divwu', 'mullw'):
        a, b = g[reg(ops[1])], g[reg(ops[2])]
        if base == 'add':
            v = a + b
        elif base == 'subf':
            v = b - a
        elif base == 'mullw':
            v = s32(a) * s32(b)
        elif base == 'divw':
            if b == 0 or (a == 0x80000000 and b == M32):
                raise Skip('undefined quotient')
            q = abs(s32(a)) // abs(s32(b))
            v = q if (s32(a) < 0) == (s32(b) < 0) else -q
        else:
            if b == 0:
                raise Skip('undefined quotient')
            v = a // b
        setg(d, v)
        if record:
            cr0(v)
    elif base == 'neg':
        v = -g[reg(ops[1])]
        setg(d, v)
        if record:
            cr0(v)
    elif base in ('and', 'andc', 'or', 'orc', 'nor', 'nand', 'xor', 'eqv', 'slw', 'srw', 'sraw'):
        s, b = g[reg(ops[1])], g[reg(ops[2])]
        if base in ('slw', 'srw', 'sraw'):
            n = b & 0x3F
            if base == 'slw':
                v = 0 if n > 31 else s << n
            elif base == 'srw':
                v = 0 if n > 31 else s >> n
            else:
                v = s32(s) >> min(n, 31)
                r.xer['ca'] = int(s32(s) < 0 and (s & ((1 << min(n, 32)) - 1) & M32) != 0)
        else:
            v = {'and': s & b, 'andc': s & ~b, 'or': s | b, 'orc': s | ~b, 'nor': ~(s | b),
                 'nand': ~(s & b), 'xor': s ^ b, 'eqv': ~(s ^ b)}[base]
        setg(d, v)
        if record:
            cr0(v & M32)
    elif base == 'srawi':
        s, n = g[reg(ops[1])], num(ops[2])
        setg(d, s32(s) >> n)
        r.xer['ca'] = int(s32(s) < 0 and (s & ((1 << n) - 1)) != 0)
        if record:
            cr0((s32(s) >> n) & M32)
    elif base in ('mulhw', 'mulhwu'):
        a, b = g[reg(ops[1])], g[reg(ops[2])]
        v = (s32(a) * s32(b) if base == 'mulhw' else a * b) >> 32
        setg(d, v)
        if record:
            cr0(v & M32)
    elif base == 'mcrxr':
        r.cr[crf(ops[0])] = (LT if st.so else 0) | (GT if st.ov else 0) | (EQ if st.ca else 0)
        r.xer['so'] = r.xer['ov'] = r.xer['ca'] = 0
    elif base in ('lwbrx', 'lhbrx', 'stwbrx', 'sthbrx', 'lbcbx', 'lhcbx', 'lwcbx'):
        rt, ra = reg(ops[0]), reg_or_zero(ops[1])
        ea = ((g[ra] if ra is not None else 0) + g[reg(ops[2])]) & M32
        size = {'lwbrx': 4, 'lhbrx': 2, 'stwbrx': 4, 'sthbrx': 2, 'lbcbx': 1, 'lhcbx': 2,
                'lwcbx': 4}[base]
        reverse = lambda v: int.from_bytes((v & ((1 << 8 * size) - 1)).to_bytes(size, 'big')[::-1], 'big')
        if base.startswith('st'):
            r.store(ea, size, reverse(g[rt]))
        elif base.endswith('brx'):
            setg(rt, reverse(st.load(ea, size)))
        else:  # cache bypass: an ordinary load
            setg(rt, st.load(ea, size))
    elif base == 'lwarx':
        rt, ra = reg(ops[0]), reg_or_zero(ops[1])
        ea = ((g[ra] if ra is not None else 0) + g[reg(ops[2])]) & M32
        if ea & 3:
            raise Skip('lwarx not word aligned: an alignment interrupt')
        setg(rt, st.load(ea, 4))
    elif base in ('extsb', 'extsh', 'cntlzw'):
        s = g[reg(ops[1])]
        if base == 'cntlzw':
            v = 32 - s.bit_length()
        else:
            v = sext(s, 8 if base == 'extsb' else 16)
        setg(d, v)
        if record:
            cr0(v & M32)
    elif base in ('cmpw', 'cmplw'):
        if not ops[0].startswith('cr'):
            ops = ['cr0'] + ops  # cr0 is not displayed
        field, a, b = crf(ops[0]), g[reg(ops[1])], g[reg(ops[2])]
        r.cr[field] = compare(s32(a), s32(b), st.so) if base == 'cmpw' else compare(a, b, st.so)
    elif base.startswith('isel'):
        ra = reg_or_zero(ops[1])
        a = g[ra] if ra is not None else 0
        field = crf(ops[3])
        setg(d, a if cond(field, base[4:]) else g[reg(ops[2])])
    elif base == 'mfcr':
        setg(d, sum(st.cr[i] << (4 * (7 - i)) for i in range(8)))
    elif base == 'mfocrf':
        # the field selected; the other bits of rD are undefined
        field = crf(ops[1])
        shift = 4 * (7 - field)
        r.gpr[d] = (0xF << shift, st.cr[field] << shift)
    elif base in ('mtcrf', 'mtocrf'):
        fxm, s = num(ops[0]), g[reg(ops[1])]
        if base == 'mtocrf' and bin(fxm).count('1') != 1:
            raise Skip('mtocrf selecting no field or several: the CR is undefined')
        for i in range(8):
            if fxm & (0x80 >> i):
                r.cr[i] = (s >> (4 * (7 - i))) & 0xF
    elif base == 'mfspr':
        # Of the special registers the state holds XER's SO, OV and CA (bits 31-29; the
        # reserved bits and the string byte count below them are not in it), LR and CTR
        spr = ops[1]
        if spr == 'XER':
            r.gpr[d] = (0xE0000000, st.so << 31 | st.ov << 30 | st.ca << 29)
        elif spr in ('LR', 'CTR'):
            setg(d, st.lr if spr == 'LR' else st.ctr)
        else:
            r.gpr[d] = (0, 0)  # a register the state does not hold: rD is not defined
    elif base == 'mtspr':
        spr, s = ops[0], g[reg(ops[1])]
        if spr == 'XER':
            r.xer['so'], r.xer['ov'], r.xer['ca'] = s >> 31 & 1, s >> 30 & 1, s >> 29 & 1
        elif spr == 'LR':
            r.lr = s
        elif spr == 'CTR':
            r.ctr = s
        # any other: nothing the state holds changes
    else:
        raise KeyError(mnemonic)
    return r
