import FormalRV.Descent.Passes.CliffordT.CliffordTCerts

/-!
# Kernel checks of the Clifford+T word certificates, `24 ≤ e ≤ 32`

This module checks in the kernel the word certificates of `CliffordTCerts` for the rotations by
`±π/2^e` with `24 ≤ e ≤ 32`: the theorems `w24p_check`, `w24n_check`, ..., `w32n_check` state that
the words for the positive and the negative angle pass `check` against `gammaCert`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Descent.Passes.CliffordTCerts

open FormalRV.Descent.Passes.ExactQuat

theorem w24p_check : w24p.check gammaCert = true := by decide +kernel

theorem w24n_check : w24n.check gammaCert = true := by decide +kernel

theorem w25p_check : w25p.check gammaCert = true := by decide +kernel

theorem w25n_check : w25n.check gammaCert = true := by decide +kernel

theorem w26p_check : w26p.check gammaCert = true := by decide +kernel

theorem w26n_check : w26n.check gammaCert = true := by decide +kernel

theorem w27p_check : w27p.check gammaCert = true := by decide +kernel

theorem w27n_check : w27n.check gammaCert = true := by decide +kernel

theorem w28p_check : w28p.check gammaCert = true := by decide +kernel

theorem w28n_check : w28n.check gammaCert = true := by decide +kernel

theorem w29p_check : w29p.check gammaCert = true := by decide +kernel

theorem w29n_check : w29n.check gammaCert = true := by decide +kernel

theorem w30p_check : w30p.check gammaCert = true := by decide +kernel

theorem w30n_check : w30n.check gammaCert = true := by decide +kernel

theorem w31p_check : w31p.check gammaCert = true := by decide +kernel

theorem w31n_check : w31n.check gammaCert = true := by decide +kernel

theorem w32p_check : w32p.check gammaCert = true := by decide +kernel

theorem w32n_check : w32n.check gammaCert = true := by decide +kernel

end FormalRV.Descent.Passes.CliffordTCerts
