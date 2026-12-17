import Snpfw.Proofs.AsmAbs

/-! # The kernel's check that the handlers' abstract states are a closed set (some minutes, about 7 GB) -/

namespace Snpfw.Fwl.Asm

set_option maxRecDepth 100000 in
theorem handlers_run : follow 10000 entries .leaf = true := by decide +kernel

end Snpfw.Fwl.Asm
