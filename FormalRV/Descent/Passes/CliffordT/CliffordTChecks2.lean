import FormalRV.Descent.Passes.CliffordT.CliffordTCerts

/-!
# Kernel checks of the Clifford+T word certificates, `14 ≤ e ≤ 23`

This module checks in the kernel the word certificates of `CliffordTCerts` for the rotations by
`±π/2^e` with `14 ≤ e ≤ 23`: the theorems `w14p_check`, `w14n_check`, ..., `w23n_check` state that
the words for the positive and the negative angle pass `check` against `gammaCert`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Descent.Passes.CliffordTCerts

open FormalRV.Descent.Passes.ExactQuat

theorem w14p_check : w14p.check gammaCert = true := by decide +kernel

theorem w14n_check : w14n.check gammaCert = true := by decide +kernel

theorem w15p_check : w15p.check gammaCert = true := by decide +kernel

theorem w15n_check : w15n.check gammaCert = true := by decide +kernel

theorem w16p_check : w16p.check gammaCert = true := by decide +kernel

theorem w16n_check : w16n.check gammaCert = true := by decide +kernel

theorem w17p_check : w17p.check gammaCert = true := by decide +kernel

theorem w17n_check : w17n.check gammaCert = true := by decide +kernel

theorem w18p_check : w18p.check gammaCert = true := by decide +kernel

theorem w18n_check : w18n.check gammaCert = true := by decide +kernel

theorem w19p_check : w19p.check gammaCert = true := by decide +kernel

theorem w19n_check : w19n.check gammaCert = true := by decide +kernel

theorem w20p_check : w20p.check gammaCert = true := by decide +kernel

theorem w20n_check : w20n.check gammaCert = true := by decide +kernel

theorem w21p_check : w21p.check gammaCert = true := by decide +kernel

theorem w21n_check : w21n.check gammaCert = true := by decide +kernel

theorem w22p_check : w22p.check gammaCert = true := by decide +kernel

theorem w22n_check : w22n.check gammaCert = true := by decide +kernel

theorem w23p_check : w23p.check gammaCert = true := by decide +kernel

theorem w23n_check : w23n.check gammaCert = true := by decide +kernel

end FormalRV.Descent.Passes.CliffordTCerts
