// Counts the instructions of a saved program whose stored prototype is not the one the language
// now decodes from their own bytes and context, and how many of those have different p-code.
// The counts are by mnemonic. Run it before raising the language version: once the version
// differs from the program's, Ghidra decodes every instruction again when the program opens.
//@category Test
import java.util.*;

import ghidra.app.script.GhidraScript;
import ghidra.app.util.PseudoInstruction;
import ghidra.program.model.address.Address;
import ghidra.program.model.lang.*;
import ghidra.program.model.listing.Instruction;
import ghidra.program.model.mem.MemBuffer;
import ghidra.program.model.mem.MemoryBufferImpl;

public class StalePrototypes extends GhidraScript {
	@Override
	protected void run() throws Exception {
		Language lang = currentProgram.getLanguage();
		Register ctx = lang.getContextBaseRegister();
		Map<String, int[]> byMnemonic = new TreeMap<>();
		int total = 0, stale = 0, differs = 0;
		for (Instruction ins : currentProgram.getListing().getInstructions(true)) {
			monitor.checkCancelled();
			total++;
			Address a = ins.getAddress();
			MemBuffer buf = new MemoryBufferImpl(currentProgram.getMemory(), a);
			ProcessorContextImpl context = new ProcessorContextImpl(lang);
			RegisterValue value = ctx == null ? null : ins.getRegisterValue(ctx);
			if (value != null) {
				context.setRegisterValue(value);
			}
			InstructionPrototype fresh = lang.parse(buf, context, ins.isInDelaySlot());
			if (fresh.hashCode() == ins.getPrototype().hashCode()) {
				continue;
			}
			stale++;
			PseudoInstruction decoded = new PseudoInstruction(a, fresh, buf, context);
			boolean pcodeDiffers =
				!Arrays.toString(decoded.getPcode()).equals(Arrays.toString(ins.getPcode()));
			if (pcodeDiffers) {
				differs++;
			}
			int[] c = byMnemonic.computeIfAbsent(
				ins.getMnemonicString() + " -> " + decoded.getMnemonicString(), k -> new int[2]);
			c[0]++;
			if (pcodeDiffers) {
				c[1]++;
			}
		}
		println(lang.getLanguageID() + " " + lang.getVersion() + "." + lang.getMinorVersion() +
			": " + total + " instructions, " + stale + " with a stale prototype, " + differs +
			" of them with different p-code");
		for (Map.Entry<String, int[]> e : byMnemonic.entrySet()) {
			println("  " + e.getKey() + ": " + e.getValue()[0] + " stale, " + e.getValue()[1] +
				" with different p-code");
		}
	}
}
