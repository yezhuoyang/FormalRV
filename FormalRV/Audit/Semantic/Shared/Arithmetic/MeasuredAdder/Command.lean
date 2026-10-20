import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Core.WordContract
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.QParam.ExE_Loops

/-!
# The measured Gidney adder on three separate registers, as commands

Gidney's measured ripple-carry adder (arXiv:1709.06648, Fig. 3; `FormalRV/Examples/MeasAdder`'s
members) with its three rails on separate registers: the addend on `[aB, aB + n)`, the target on
`[bB, bB + L)`, the carries on `[cB, cB + L - 1)`, `n < L`.  Above the addend's width the target
is extended by a carry tail (Jacinto, Gouzien and Sangouard's `c_pad` padding bits): a half-adder
ripple over `[n, L - 1)`, the top bit, and the measured release of the tail's carries.  The
records are `[r0, r0 + L - 1)`: the tail's first, then the reverse sweep's.

These are the commands the lowering produces (Jacinto2026's `jcAdder`, Examples/MeasAdder's members
placed by a three-register map): the forward sweep `fwdCom`, the tail `tailCom`, the cascade
`casCom` and the reverse sweep `revCom`.  A release is GE2021's phase-corrected cell `relCell`,
its phase a `CZ` (`czCom`, the lowering's controlled phase).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.MeasAdder

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParam.ExE (comAsc)

section Commands

variable (dim aB bB cB : Nat)

/-- `CZ(a, b)`, as the lowering emits it (`.ctrl a (.Rz b 0)`). -/
noncomputable def czCom (a b : Nat) : BaseCom dim :=
  Com.embedU (UCom.seq (BaseUCom.Rz ((-(Real.pi / (2 : ℝ) ^ (0 : Nat))) / 2) a)
    (UCom.seq (BaseUCom.CNOT a b)
      (UCom.seq (BaseUCom.Rz (-((-(Real.pi / (2 : ℝ) ^ (0 : Nat))) / 2)) b)
        (UCom.seq (BaseUCom.CNOT a b)
          (BaseUCom.Rz ((-(Real.pi / (2 : ℝ) ^ (0 : Nat))) / 2) b)))))

/-- The first forward cell: the carry of bit `0`, and its spread into bit `1`. -/
noncomputable def fwdFirst : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CCX aB bB cB))
    (Com.useq (Com.embedU (BaseUCom.CNOT cB (aB + 1))) (Com.embedU (BaseUCom.CNOT cB (bB + 1))))

/-- Forward cell `i ≥ 1`. -/
noncomputable def fwdInt (i : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CCX (aB + i) (bB + i) (cB + i)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (cB + (i - 1)) (cB + i)))
      (Com.useq (Com.embedU (BaseUCom.CNOT (cB + i) (aB + (i + 1))))
        (Com.embedU (BaseUCom.CNOT (cB + i) (bB + (i + 1))))))

/-- Forward cell `k` of the propagation sweep. -/
noncomputable def fwdCell (k : Nat) : BaseCom dim :=
  if k ≠ 0 then fwdInt dim aB bB cB k else fwdFirst dim aB bB cB

/-- The last forward cell, at bit `i`. -/
noncomputable def fwdLast (i : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CCX (aB + i) (bB + i) (cB + i)))
    (if i ≠ 0 then Com.embedU (BaseUCom.CNOT (cB + (i - 1)) (cB + i)) else Com.cskip)

/-- The forward sweep over `n` addend bits. -/
noncomputable def fwdCom (n : Nat) : BaseCom dim :=
  Com.useq (comAsc (fwdCell dim aB bB cB) (n - 1)) (fwdLast dim aB bB cB (n - 1))

/-- A tail ripple cell at bit `j`: the half adder of the carry into `j`. -/
noncomputable def tailCell (j : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (cB + (j - 1)) (bB + j)))
    (Com.useq (Com.embedU (BaseUCom.CCX (cB + (j - 1)) (bB + j) (cB + j)))
      (Com.embedU (BaseUCom.CNOT (cB + (j - 1)) (cB + j))))

/-- A tail release: the carry of bit `j = L - 2 - k` into record `r0 + k`. -/
noncomputable def tailRel (L r0 k : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (cB + (L - 3 - k)) (cB + (L - 2 - k))))
    (Com.useq (Com.embedU (BaseUCom.H (cB + (L - 2 - k))))
      (Com.useq (writeCell dim (cB + (L - 2 - k)) (r0 + k))
        (Com.meas (r0 + k) (Com.useq (czCom dim (cB + (L - 3 - k)) (bB + (L - 2 - k)))
          (Com.embedU (BaseUCom.X (cB + (L - 2 - k))))) Com.cskip)))

/-- The tail: the ripple over `[n, L - 1)`, the top bit, the releases of its carries. -/
noncomputable def tailCom (n L r0 : Nat) : BaseCom dim :=
  Com.useq (comAsc (fun k ↦ tailCell dim bB cB (n + k)) (L - 1 - n))
    (Com.useq (Com.embedU (BaseUCom.CNOT (cB + (L - 2)) (bB + (L - 1))))
      (comAsc (tailRel dim bB cB L r0) (L - 1 - n)))

/-- The cascade: the addend into the target. -/
noncomputable def casCom (n : Nat) : BaseCom dim :=
  comAsc (fun i ↦ Com.embedU (BaseUCom.CNOT (aB + i) (bB + i))) n

/-- The reverse sweep's phase fix at bit `i`: `X(b); CZ(a, b); X(b)`, then the carry's flip. -/
noncomputable def revFix (i : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X (bB + i)))
    (Com.useq (czCom dim (aB + i) (bB + i))
      (Com.useq (Com.embedU (BaseUCom.X (bB + i))) (Com.embedU (BaseUCom.X (cB + i)))))

/-- The release of bit `i`'s carry into record `r`. -/
noncomputable def revRelease (i r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H (cB + i)))
    (Com.useq (writeCell dim (cB + i) r) (Com.meas r (revFix dim aB bB cB i) Com.cskip))

/-- The last reverse cell, at bit `i`. -/
noncomputable def revLast (i r : Nat) : BaseCom dim :=
  Com.useq (if i ≠ 0 then Com.embedU (BaseUCom.CNOT (cB + (i - 1)) (cB + i)) else Com.cskip)
    (revRelease dim aB bB cB i r)

/-- An interior reverse cell, at bit `i ≥ 1`: the sum bit `i + 1`, the addend restored, the
carry of bit `i` released. -/
noncomputable def revInt (i r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (cB + i) (bB + (i + 1))))
    (Com.useq (Com.embedU (BaseUCom.CNOT (cB + i) (aB + (i + 1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (cB + (i - 1)) (cB + i)))
        (revRelease dim aB bB cB i r)))

/-- The first reverse cell. -/
noncomputable def revFirst (r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT cB (bB + 1)))
    (Com.useq (Com.embedU (BaseUCom.CNOT cB (aB + 1))) (revRelease dim aB bB cB 0 r))

/-- The reverse sweep over `n` addend bits, records from `r`. -/
noncomputable def revCom (n r : Nat) : BaseCom dim :=
  Com.useq (revLast dim aB bB cB (n - 1) r)
    (Com.useq (comAsc (fun k ↦ revInt dim aB bB cB (n - 2 - k) (r + 1 + k)) (n - 2))
      (revFirst dim aB bB cB (r + n - 1)))

/-- ★ **The measured adder with its carry tail**: the target on `[bB, bB + L)` becomes the sum
with the `n`-bit addend modulo `2^L`; records `[r0, r0 + L - 1)`. -/
noncomputable def adderCom (n L r0 : Nat) : BaseCom dim :=
  Com.useq (fwdCom dim aB bB cB n)
    (Com.useq (tailCom dim bB cB n L r0)
      (Com.useq (casCom dim aB bB n) (revCom dim aB bB cB n (r0 + L - n - 1))))

end Commands

end FormalRV.Audit.Shared.MeasAdder
