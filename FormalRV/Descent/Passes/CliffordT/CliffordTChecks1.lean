import FormalRV.Descent.Passes.CliffordT.CliffordTCerts

/-!
# Kernel checks of the Clifford+T word certificates, `4 ≤ e ≤ 13`

This module checks in the kernel the word certificates of `CliffordTCerts` for the rotations by
`±π/2^e` with `4 ≤ e ≤ 13`: the theorems `w4p_check`, `w4n_check`, ..., `w13n_check` state that
the words for the positive and the negative angle pass `check` against `gammaCert`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Descent.Passes.CliffordTCerts

open FormalRV.Descent.Passes.ExactQuat

theorem w4p_check : w4p.check gammaCert = true := by decide +kernel

theorem w4n_check : w4n.check gammaCert = true := by decide +kernel

theorem w5p_check : w5p.check gammaCert = true := by decide +kernel

theorem w5n_check : w5n.check gammaCert = true := by decide +kernel

theorem w6p_check : w6p.check gammaCert = true := by decide +kernel

theorem w6n_check : w6n.check gammaCert = true := by decide +kernel

theorem w7p_check : w7p.check gammaCert = true := by decide +kernel

theorem w7n_check : w7n.check gammaCert = true := by decide +kernel

theorem w8p_check : w8p.check gammaCert = true := by decide +kernel

theorem w8n_check : w8n.check gammaCert = true := by decide +kernel

theorem w9p_check : w9p.check gammaCert = true := by decide +kernel

theorem w9n_check : w9n.check gammaCert = true := by decide +kernel

theorem w10p_check : w10p.check gammaCert = true := by decide +kernel

theorem w10n_check : w10n.check gammaCert = true := by decide +kernel

theorem w11p_check : w11p.check gammaCert = true := by decide +kernel

theorem w11n_check : w11n.check gammaCert = true := by decide +kernel

theorem w12p_check : w12p.check gammaCert = true := by decide +kernel

theorem w12n_check : w12n.check gammaCert = true := by decide +kernel

theorem w13p_check : w13p.check gammaCert = true := by decide +kernel

theorem w13n_check : w13n.check gammaCert = true := by decide +kernel

end FormalRV.Descent.Passes.CliffordTCerts
