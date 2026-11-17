import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Lit
import FormalRV.Descent.Passes.Admit.AdmitContractIntro
import FormalRV.Descent.Passes.Ground.GroundAdmit
import Mathlib.Tactic.CasesM

/-!
# IonQ admission: the contracts

One `Contract` per gadget of the inlined source (`iqInlinedLit`): a precondition on its formals
and a rank bounding its call depth.  `Q` is the quantum width (every gate and measured qubit lies
below it) and `D` the data width (every record lies in `[Q, D)`).  Every call of the inlined
source is identity-placed, so every precondition fixes the placement offset to `0`.

The table is filled tier by tier, callees before callers.  A gadget not yet in the table has the
contract `False`, as have the gadgets no call reaches (the measured adder's cells and the
arithmetic written at fixed registers, which are inlined into their callers).  The tiers proved
so far are listed in the folder's guide.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.IonQ.Compilation

/-- The value a name has in an environment. -/
abbrev val (env : VarEnv) (x : String) : Nat := FormalRV.Symbolic.ScalarEnv.get env x

/-- Two wire intervals `[a, a + n)` and `[b, b + m)` are disjoint. -/
def Disj (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

/-- The wire `x` is off the interval `[a, a + n)`. -/
def Off (x a n : Nat) : Prop := x < a ∨ a + n ≤ x

variable (Q D : Nat)

/-! ## Preconditions -/

/-- A constant written into the wires `base + stride·k`, `k < n`. -/
def preXor (base stride n : Nat) : Prop := ∀ k, k < n → base + stride * k < Q

/-- The same, controlled on `ctl`. -/
def preCx (ctl base stride n : Nat) : Prop :=
  ctl < Q ∧ ∀ k, k < n → base + stride * k < Q ∧ base + stride * k ≠ ctl

/-- A controlled swap of two registers of `n` wires. -/
def preCswap (n ctl aB bB : Nat) : Prop :=
  ctl < Q ∧ aB + n ≤ Q ∧ bB + n ≤ Q ∧ Disj aB n bB n ∧ Off ctl aB n ∧ Off ctl bB n

/-- The history of the binary GCD: five wires from `zB`, exchanged with the wires the registers
`uB`, `wB` of `M` wires free from their tops, group `j`. -/
def preTape (M j uB wB zB : Nat) : Prop :=
  uB + M ≤ Q ∧ wB + M ≤ Q ∧ zB + 5 ≤ Q ∧ (5 * j + 4) / 2 < M ∧ Disj zB 5 uB M ∧ Disj zB 5 wB M

/-- A register measured in the `X` basis, its records from `cb`. -/
def preClear (n base cb : Nat) : Prop := base + n ≤ Q ∧ Q ≤ cb ∧ cb + n ≤ D

/-- The top `tau` wires of a register of `n` compared with its lowest wire. -/
def preTopEq (n tau bB : Nat) : Prop := tau + 1 ≤ n ∧ bB + n ≤ Q

/-- The AND ladder over the top `tau` wires of `bB`, its ancillas in `cB`. -/
def preLadder (n tau bB cB : Nat) : Prop :=
  2 ≤ n ∧ tau ≤ n ∧ bB + n ≤ Q ∧ cB + n ≤ Q ∧ Disj bB n cB n

/-- The recursive lookup at depth `d`: address wires `[addrB, addrB + d)`, ancillas
`[ancB, ancB + d)`, the outputs `[o1, o1 + n)` and `[o2, o2 + n)` and the control `ctl`; its
`2^d − 1` records from `cb`. -/
def preQrom (d n addrB ancB o1 o2 ctl cb : Nat) : Prop :=
  addrB + d ≤ Q ∧ ancB + d ≤ Q ∧ o1 + n ≤ Q ∧ o2 + n ≤ Q ∧ ctl < Q ∧ Disj addrB d ancB d ∧
    Off ctl addrB d ∧ Off ctl ancB d ∧ Off ctl o1 n ∧ Off ctl o2 n ∧ Disj ancB d o1 n ∧
    Disj ancB d o2 n ∧ Q ≤ cb ∧ cb + 2 ^ d - 1 ≤ D

/-- The phase lookup's ladder of `L` ancillas from `ancB` under the address wires
`[aTop + 1 − L, aTop]` and the control `ctl`; its `L` records from `cb`. -/
def prePhase (L aTop ancB ctl cb : Nat) : Prop :=
  L ≤ aTop + 1 ∧ aTop < Q ∧ ancB + L ≤ Q ∧ ctl < Q ∧ Disj (aTop + 1 - L) L ancB L ∧
    Off ctl (aTop + 1 - L) L ∧ Off ctl ancB L ∧ Q ≤ cb ∧ cb + L ≤ D

/-- A layout clause, kept apart from the arithmetic's hypotheses.  `omega` is slow on a records
goal beside the layout's inequalities, so `arith` clears the layout for such a goal. -/
structure Lay (p : Prop) : Prop where
  out : p

theorem lay_iff {p : Prop} : Lay p ↔ p := ⟨Lay.out, Lay.mk⟩

/-- A record-budget clause, kept apart likewise: `arith` reduces a records goal `e ≤ D` by it to
a goal without `D`. -/
structure Rcd (p : Prop) : Prop where
  out : p

theorem rcd_iff {p : Prop} : Rcd p ↔ p := ⟨Rcd.out, Rcd.mk⟩

/-- The clauses bounding the record budgets of a gadget's parts, kept apart likewise: only a
records goal reads them. -/
structure Bud (p : Prop) : Prop where
  out : p

theorem bud_iff {p : Prop} : Bud p ↔ p := ⟨Bud.out, Bud.mk⟩

/-- The records `[cb, cb + len)` lie among the records. -/
def Rec (cb len : Nat) : Prop := Q ≤ cb ∧ Rcd (cb + len ≤ D)

/-- The measured adder of `n` bits on the registers `a` and `b`, its `n − 1` carries from `c`. -/
def Add3 (a b c n : Nat) : Prop :=
  a + n ≤ Q ∧ b + n ≤ Q ∧ c + (n - 1) ≤ Q ∧ Disj a n b n ∧ Disj a n c (n - 1) ∧ Disj b n c (n - 1)

/-- The same with the carry out: `n` carries. -/
def Add3C (a b c n : Nat) : Prop :=
  a + n ≤ Q ∧ b + n ≤ Q ∧ c + n ≤ Q ∧ Disj a n b n ∧ Disj a n c n ∧ Disj b n c n

/-- The addition with wraparound: `sA` into `tW` over `w` bits with the carry out, then the
constant under the carry into `tL` through the pad `zB`, then the comparison of the top `del`. -/
def preWrapAdd (w kap del sA tW tL cB zB cb : Nat) : Prop :=
  1 ≤ w ∧ 1 ≤ kap ∧ 1 ≤ del ∧ del ≤ w ∧
    Lay (Add3C Q sA tW cB w ∧ Off (cB + w - 1) zB kap ∧ Add3 Q zB tL cB kap) ∧
    Rec Q D cb (w + kap + del - 1)

/-- The modular addition and subtraction at registers: `aB` into `bB`, carries and pad in `cB`;
`len` records. -/
def preModAdd (n kap del aB bB cB cb len : Nat) : Prop :=
  1 ≤ kap ∧ 1 ≤ del ∧ del ≤ n ∧ 2 * kap + 1 ≤ n ∧ Lay (Add3C Q aB bB cB n) ∧ Rec Q D cb len

/-- The complement modulo the prime at registers. -/
def preModCompl (n kap bB cB cb : Nat) : Prop :=
  Lay (bB + n ≤ Q ∧ Add3 Q (cB + kap) bB cB kap) ∧ Rec Q D cb (kap - 1)

/-- The release of the AND ladder over the top `tau` wires of `bB`. -/
def preRelLadder (n tau bB cB cb : Nat) : Prop :=
  2 ≤ tau ∧ tau ≤ n ∧ Lay (bB + n ≤ Q ∧ cB + n ≤ Q ∧ Disj bB n cB n) ∧ Rec Q D cb (tau - 1)

/-- The negation modulo the prime at registers. -/
def preModNeg (n kap tau bB cB cb : Nat) : Prop :=
  1 ≤ kap ∧ 2 * kap + 1 ≤ n ∧ 2 ≤ tau ∧ tau + 1 ≤ n ∧
    Lay (bB + n ≤ Q ∧ cB + n ≤ Q ∧ Disj bB n cB n) ∧ Rec Q D cb (kap + tau - 2)

/-! ### The square-subtract: registers in the program's order

The gadgets below are called only under `iqSquareSub`, whose registers lie in the order
`x < t < g < v < p < z < c < h`; their preconditions state that order. -/

/-- The square's registers: `x` of `n` wires, the product `v` of `2n`, the pad `p`, carries. -/
def SqChain (x p v c n : Nat) : Prop := x + n ≤ v ∧ v + 2 * n ≤ p ∧ p + 2 ≤ c ∧ c + n ≤ Q

/-- One step of the square, at bit `si`. -/
def preSqStep (n si xB pB vB cB cb : Nat) : Prop :=
  si + 2 ≤ n ∧ Lay (SqChain Q xB pB vB cB n) ∧ Rec Q D cb (n - si)

/-- The square of `n` bits. -/
def preSquare (n xB pB vB cB cb : Nat) : Prop :=
  2 ≤ n ∧ Lay (SqChain Q xB pB vB cB n) ∧ Rec Q D cb (n * (n + 3) / 2 - 1)

/-- The local addition of `sA` (`w` wires, padded by `rr` of `zB`) into `tW`. -/
def preLocalAdd (w rr sA tW cB zB cb : Nat) : Prop :=
  Lay (tW + (w + rr) ≤ sA ∧ sA + w ≤ zB ∧ zB + rr ≤ cB ∧ cB + (w + rr - 1) ≤ Q) ∧
    Rec Q D cb (w + rr - 1)

/-- The complement of `tB` modulo the prime through the pad `zB`. -/
def preComplC (n kap tB cB zB cb : Nat) : Prop :=
  kap ≤ n ∧ Lay (tB + n ≤ zB ∧ zB + kap ≤ cB ∧ cB + (kap - 1) ≤ Q) ∧ Rec Q D cb (kap - 1)

/-- The local subtraction. -/
def preLocalSub (n kap w rr sA tB t cB zB cb : Nat) : Prop :=
  1 ≤ kap ∧ kap ≤ n ∧ 1 ≤ w + rr ∧ t + w + rr ≤ n ∧
    Lay (tB + n ≤ sA ∧ sA + w ≤ zB ∧ zB + kap ≤ cB ∧ zB + rr ≤ cB ∧ cB + n ≤ Q) ∧
    Rec Q D cb (2 * kap + w + rr - 3)

/-- The subtraction with wraparound. -/
def preWrapSub (n kap del w sA tB cB zB cb : Nat) : Prop :=
  1 ≤ kap ∧ kap ≤ n ∧ 1 ≤ del ∧ del ≤ w ∧ w ≤ n ∧
    Lay (tB + n ≤ sA ∧ sA + w ≤ zB ∧ zB + kap ≤ cB ∧ cB + n ≤ Q) ∧
    Rec Q D cb (3 * kap + w + del - 3)

/-- One digit of the multiple of the high half added at shift `d`. -/
def preAddBDigit (n ns kap rr d sB tB cB zB cb : Nat) : Prop :=
  1 ≤ kap ∧ kap ≤ n ∧ n / 2 ≤ ns ∧ 1 ≤ ns - n / 2 + rr ∧ d + (ns - n / 2) + rr ≤ n ∧
    Lay (tB + n ≤ sB ∧ sB + ns ≤ zB ∧ zB + kap ≤ cB ∧ zB + rr ≤ cB ∧ cB + n ≤ Q) ∧
    Rec Q D cb (2 * kap + ns - n / 2 + rr - 3)

/-- The five digits after the low half; `len` records. -/
def preAddB (n ns kap del rr d0 d1 d2 d3 d4 sB tB cB zB cb len : Nat) : Prop :=
  2 ≤ n ∧ 1 ≤ kap ∧ kap ≤ n ∧ 1 ≤ del ∧ del ≤ n / 2 ∧ n / 2 ≤ ns ∧ 1 ≤ ns - n / 2 + rr ∧
    d0 + (ns - n / 2) + rr ≤ n ∧ d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0 ∧ d4 ≤ d0 ∧
    Lay (tB + n ≤ sB ∧ sB + ns ≤ zB ∧ zB + kap ≤ cB ∧ zB + rr ≤ cB ∧ cB + n ≤ Q) ∧
    Rec Q D cb len

/-- One digit of the multiple of the whole register added at shift `d`. -/
def preAddCDigit (n kap del d sB tB cB zB cb : Nat) : Prop :=
  1 ≤ kap ∧ kap ≤ n ∧ 1 ≤ del ∧ del + d ≤ n ∧
    Lay (tB + n ≤ sB ∧ sB + n ≤ zB ∧ zB + kap ≤ cB ∧ cB + n ≤ Q) ∧
    Rec Q D cb (3 * kap + n + del - 3)

/-- One digit of the top bits' multiple `h`. -/
def preHsDigit (n hw d sB hB cB zB cb : Nat) : Prop :=
  d ≤ n ∧ Lay (sB + n ≤ zB ∧ zB + hw ≤ cB ∧ cB + (hw - 1) ≤ hB ∧ hB + hw ≤ Q) ∧
    Rec Q D cb (hw - 1)

/-- The five digits of `h`. -/
def preHs (n hw d0 d1 d2 d3 d4 sB hB cB zB cb : Nat) : Prop :=
  d0 ≤ n ∧ d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0 ∧ d4 ≤ d0 ∧
    Lay (sB + n ≤ zB ∧ zB + hw ≤ cB ∧ cB + (hw - 1) ≤ hB ∧ hB + hw ≤ Q) ∧
    Rec Q D cb (5 * (hw - 1))

/-- One digit of the reduction's multiple `g`. -/
def preGDigit (gw hw d hB gB cB zB cb : Nat) : Prop :=
  d ≤ gw ∧ Lay (gB + gw ≤ zB ∧ zB + gw ≤ cB ∧ cB + (gw - 1) ≤ hB ∧ hB + hw ≤ Q) ∧
    Rec Q D cb (gw - 1)

/-- The five digits of `g`. -/
def preG (gw hw d0 d1 d2 d3 d4 hB gB cB zB cb : Nat) : Prop :=
  d0 ≤ gw ∧ d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0 ∧ d4 ≤ d0 ∧
    Lay (gB + gw ≤ zB ∧ zB + gw ≤ cB ∧ cB + (gw - 1) ≤ hB ∧ hB + hw ≤ Q) ∧
    Rec Q D cb (5 * (gw - 1))

/-- The subtraction of the whole register's multiple with the reduction through `g`, `h`. -/
def preAddCMinus (n kap del rr gw hw d0 d1 d2 d3 d4 sB tB cB zB gB hB cb : Nat) : Prop :=
  1 ≤ kap ∧ kap ≤ n ∧ 1 ≤ del ∧ del + d0 ≤ n ∧ d0 ≤ n ∧ d0 ≤ gw ∧ d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0 ∧
    d4 ≤ d0 ∧ 1 ≤ hw ∧ hw ≤ gw ∧ gw + rr ≤ n ∧
    Lay (tB + n ≤ gB ∧ gB + gw ≤ sB ∧ sB + n ≤ zB ∧ zB + kap ≤ cB ∧ zB + rr ≤ cB ∧
      zB + gw ≤ cB ∧ cB + n ≤ hB ∧ hB + hw ≤ Q) ∧
    Rec Q D cb (5 * (3 * kap + n + del - 3) + 2 * 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw +
      rr - 3)

/-- The registers and sizes of the square-subtract (`n` even); `len` records. -/
def preFam (n kap del rr gw hw d0 d1 d2 d3 d4 xB pB vB tB cB zB gB hB cb len : Nat) : Prop :=
  4 ≤ n ∧ n % 2 = 0 ∧ 1 ≤ kap ∧ kap ≤ n ∧ 1 ≤ del ∧ del ≤ n / 2 ∧ d0 + n / 2 + 2 + rr ≤ n ∧
    d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0 ∧ d4 ≤ d0 ∧ d0 ≤ gw ∧ 1 ≤ hw ∧ hw ≤ gw ∧ gw + rr ≤ n ∧
    Lay (xB + (n + 1) ≤ tB ∧ tB + n ≤ gB ∧ gB + gw ≤ vB ∧ vB + (n + 2) ≤ pB ∧ pB + 2 ≤ zB ∧
      zB + kap ≤ cB ∧ zB + rr ≤ cB ∧ zB + gw ≤ cB ∧ cB + (n + 2) ≤ hB ∧ hB + hw ≤ Q) ∧
    Rec Q D cb len

/-! ### The binary GCD: registers in the program's order

`b < w < u < z < c < a`: the dividend `b` of `n + 1` wires, the GCD's registers `w`, `u` of `M`,
the six history wires `z`, the carries `c` and the other operand `a`. -/

/-- One step of the binary GCD on the low `Dg` wires. -/
def preGcdStep (Dg tr uB wB zA zM cB cb : Nat) : Prop :=
  2 ≤ Dg ∧ 1 ≤ tr ∧ tr ≤ Dg ∧
    Lay (wB + Dg ≤ uB ∧ uB + Dg ≤ zA ∧ zM = zA + 1 ∧ zM < cB ∧ cB + Dg ≤ Q) ∧
    Rec Q D cb (Dg + tr - 1)

/-- The GCD's registers. -/
def GcdChain (n M uB wB zB cB : Nat) : Prop :=
  wB + M ≤ uB ∧ uB + M ≤ zB ∧ zB + 6 ≤ cB ∧ cB + (n + 2) ≤ Q

/-- The three steps of group `j` and their six history bits on the tape. -/
def preGcdGroup (n pad tr M j uB wB zB cB cb : Nat) : Prop :=
  1 ≤ tr ∧ tr ≤ n + 2 ∧ 1000 * (3 * j + 2) / 1413 ≤ n + pad ∧ (5 * j + 4) / 2 < M ∧ n + 2 ≤ M ∧
    Lay (GcdChain Q n M uB wB zB cB) ∧ Rec Q D cb (3 * (n + 2 + tr))

/-- The `nG` groups. -/
def preGcdRecord (n pad tr M nG uB wB zB cB cb : Nat) : Prop :=
  1 ≤ nG ∧ 1 ≤ tr ∧ tr ≤ n + 2 ∧ 1000 * (3 * nG - 1) / 1413 ≤ n + pad ∧ (5 * nG - 1) / 2 < M ∧
    n + 2 ≤ M ∧ Lay (GcdChain Q n M uB wB zB cB) ∧
    Rec Q D cb (n + 1 + 3 * nG * (n + 2 + tr))

/-- The halving and the doubling modulo the prime: `bB` of `n + 1` wires. -/
def preHalve (n kap bB cB cb : Nat) : Prop :=
  1 ≤ n ∧ kap ≤ n ∧ Lay (bB + n + 1 ≤ cB ∧ cB + 2 * kap ≤ Q) ∧ Rec Q D cb (kap - 1)

/-- The exchange of zero with the prime under `ctl`. -/
def preZeroP (n tau ctl bB cB cb : Nat) : Prop :=
  2 ≤ tau ∧ tau + 1 ≤ n ∧ Lay (bB + n ≤ ctl ∧ ctl < cB ∧ cB + tau ≤ Q) ∧ Rec Q D cb tau

/-- The addition and halving of one replayed step. -/
def preGcdDivAdd (n kap del aB bB cB zA cb : Nat) : Prop :=
  1 ≤ kap ∧ 1 ≤ del ∧ del ≤ n ∧ 2 * kap + 1 ≤ n ∧
    Lay (bB + n + 1 ≤ zA ∧ zA < cB ∧ cB + n ≤ aB ∧ aB + n ≤ Q) ∧
    Rec Q D cb (n + 2 * kap + del - 2)

/-- One replayed step. -/
def preGcdRStep (n kap del tau aB bB cB zA zM cb : Nat) : Prop :=
  1 ≤ kap ∧ 1 ≤ del ∧ del ≤ n ∧ 2 * kap + 1 ≤ n ∧ 2 ≤ tau ∧ tau + 1 ≤ n ∧
    Lay (bB + n + 1 ≤ zA ∧ zA < cB ∧ bB + n + 1 ≤ zM ∧ zM < cB ∧ cB + n ≤ aB ∧ aB + n ≤ Q) ∧
    Rec Q D cb (n + 2 * kap + del + tau - 2)

/-- The replay of the recorded steps. -/
def preGcdReplay (n kap del tau M nG uB wB zB aB bB cB cb : Nat) : Prop :=
  1 ≤ kap ∧ 1 ≤ del ∧ del ≤ n ∧ 2 * kap + 1 ≤ n ∧ 2 ≤ tau ∧ tau + 1 ≤ n ∧ 1 ≤ nG ∧
    (5 * nG - 1) / 2 < M ∧
    Lay (bB + n + 1 ≤ wB ∧ wB + M ≤ uB ∧ uB + M ≤ zB ∧ zB + 6 ≤ cB ∧ cB + n ≤ aB ∧
      aB + n ≤ Q) ∧
    Rec Q D cb (3 * nG * (n + 2 * kap + del + tau - 2))

/-- The masked addition, on the program's registers. -/
def preAddMask (nb kappa delta gM cb : Nat) : Prop :=
  1 ≤ kappa ∧ 1 ≤ delta ∧ delta ≤ nb ∧ 2 * kappa + 1 ≤ nb ∧ nb ≤ 2 * gM + 6 ∧
    Lay (3 * nb + 9 + 2 * gM ≤ Q) ∧ Rec Q D cb (nb + kappa + delta - 1)

/-- The records of the three parts of the square-subtract, as their headers write them. -/
def lenSqLow (n kap del rr : Nat) : Nat :=
  2 * (n / 2 * (n / 2 + 3) / 2 - 1) + n / 2 + kap + del - 1 + 5 * (2 * kap + n - n / 2 + rr - 3) +
    3 * kap + n + del - 3

def lenSqHigh (n kap del rr gw hw : Nat) : Nat :=
  2 * (n / 2 * (n / 2 + 3) / 2 - 1) + n / 2 + kap + del - 1 + 5 * (2 * kap + n - n / 2 + rr - 3) +
    5 * (3 * kap + n + del - 3) + 2 * 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3

def lenSqCross (n kap del rr : Nat) : Nat :=
  2 * (n / 2) + 2 * ((n / 2 + 1) * (n / 2 + 1 + 3) / 2 - 1) + 3 * kap + n / 2 + del - 3 +
    5 * (2 * kap + (n + 2) - n / 2 + rr - 3)

/-- The records of one point addition, as `iqAffineAdd` lays them out. -/
def lenAffine (nb kappa delta tauz wWin bSq bRec bRpl : Nat) : Nat :=
  (2 ^ wWin - 1) + 2 * (nb + 3 * kappa + delta - 3) + bRec + bRpl + bRec +
    (nb + kappa + delta - 1) + (2 ^ wWin - 1) + (nb + kappa + delta - 1) + bSq +
    (nb + kappa + delta - 1) + bRec + bRpl + bRec + (2 ^ wWin - 1) +
    (nb + 3 * kappa + delta - 3) + (nb + 3 * kappa + delta - 3) + (kappa + tauz - 2) + 5 * nb +
    2 ^ (wWin - 1) * (wWin - 1) + (wWin - 1)

/-- The point addition, on the program's registers: the sizes the arithmetic asks for, the record
budgets of its parts, the quantum width. -/
def preAffine (nb kappa delta rho tauz gwid hwid gPad gTr gM gG wWin w0 bSq bRec bRpl bAff d0 d1 d2
    d3 d4 cb : Nat) : Prop :=
  4 ≤ nb ∧ nb % 2 = 0 ∧ 1 ≤ kappa ∧ kappa + 1 ≤ nb / 2 ∧ 1 ≤ delta ∧ delta ≤ nb / 2 ∧ 3 ≤ tauz ∧
    2 * kappa + tauz ≤ nb ∧ d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0 ∧ d4 ≤ d0 ∧ d0 + nb / 2 + 2 + rho < nb ∧
    2 ≤ hwid ∧ gwid = d0 + hwid ∧ gwid + rho < nb ∧ 2 ≤ gG ∧ 1 ≤ gTr ∧ gTr ≤ nb + 2 ∧
    nb + 4 + kappa ≤ gM ∧ nb + 4 + rho ≤ gM ∧ nb + 4 + gwid ≤ gM ∧ nb + gwid ≤ gM ∧
    1000 * (3 * gG - 1) / 1413 ≤ nb + gPad ∧ (5 * gG - 1) / 2 < gM ∧ 2 ≤ wWin ∧ wWin ≤ w0 ∧
    Bud (nb + 1 + 3 * gG * (nb + 2 + gTr) ≤ bRec ∧
      3 * gG * (nb + 2 * kappa + delta + tauz - 2) ≤ bRpl ∧
      lenSqLow nb kappa delta rho + lenSqHigh nb kappa delta rho gwid hwid +
        lenSqCross nb kappa delta rho ≤ bSq ∧
      lenAffine nb kappa delta tauz wWin bSq bRec bRpl ≤ bAff) ∧
    Lay (Q = 3 * nb + 10 + 2 * gM + 2 * w0) ∧ Rec Q D cb bAff

/-! ## The contract table -/

/-- **The IonQ contracts.**  Every call is identity-placed (offset `0`). -/
def K : String → Contract
  | "iqXorConst" =>
      ⟨fun e o ↦ o = 0 ∧ preXor Q (val e "base") (val e "stride") (val e "n"), fun _ ↦ 0⟩
  | "iqCxConst" =>
      ⟨fun e o ↦ o = 0 ∧ preCx Q (val e "ctl") (val e "base") (val e "stride") (val e "n"),
        fun _ ↦ 0⟩
  | "iqCswap" =>
      ⟨fun e o ↦ o = 0 ∧ preCswap Q (val e "n") (val e "ctl") (val e "aB") (val e "bB"),
        fun _ ↦ 0⟩
  | "iqCompress6" => ⟨fun e o ↦ o = 0 ∧ val e "b" + 6 ≤ Q, fun _ ↦ 0⟩
  | "iqDecompress6" => ⟨fun e o ↦ o = 0 ∧ val e "b" + 6 ≤ Q, fun _ ↦ 0⟩
  | "iqGcdStore" =>
      ⟨fun e o ↦ o = 0 ∧ preTape Q (val e "M") (val e "j") (val e "uB") (val e "wB") (val e "zB"),
        fun _ ↦ 0⟩
  | "iqGcdFetch" =>
      ⟨fun e o ↦ o = 0 ∧ preTape Q (val e "M") (val e "j") (val e "uB") (val e "wB") (val e "zB"),
        fun _ ↦ 0⟩
  | "iqXClear" =>
      ⟨fun e o ↦ o = 0 ∧ preClear Q D (val e "n") (val e "base") (val e "cb"), fun _ ↦ 0⟩
  | "iqTopEqLowAt" =>
      ⟨fun e o ↦ o = 0 ∧ preTopEq Q (val e "n") (val e "tau") (val e "bB"), fun _ ↦ 0⟩
  | "iqAndLadderAt" =>
      ⟨fun e o ↦ o = 0 ∧ preLadder Q (val e "n") (val e "tau") (val e "bB") (val e "cB"),
        fun _ ↦ 0⟩
  | "iqQrom2" =>
      ⟨fun e o ↦ o = 0 ∧ preQrom Q D (val e "d") (val e "n") (val e "addrB") (val e "ancB")
        (val e "o1") (val e "o2") (val e "ctl") (val e "cb"), fun e ↦ val e "d"⟩
  | "iqQrom1" =>
      ⟨fun e o ↦ o = 0 ∧ preQrom Q D (val e "d") (val e "n") (val e "addrB") (val e "ancB")
        (val e "o1") (val e "o1") (val e "ctl") (val e "cb"), fun e ↦ val e "d"⟩
  | "iqPfStep" =>
      ⟨fun e o ↦ o = 0 ∧ prePhase Q D (val e "L") (val e "aTop") (val e "ancB") (val e "ctl")
        (val e "cb"), fun _ ↦ 0⟩
  | "iqPfFinish" =>
      ⟨fun e o ↦ o = 0 ∧ prePhase Q D (val e "L") (val e "aTop") (val e "ancB") (val e "ctl")
        (val e "cb"), fun _ ↦ 0⟩
  | "iqWrapAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preWrapAdd Q D (val e "w") (val e "kap") (val e "del") (val e "sA")
        (val e "tW") (val e "tL") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 1⟩
  | "iqModAddAt" =>
      ⟨fun e o ↦ o = 0 ∧ preModAdd Q D (val e "n") (val e "kap") (val e "del") (val e "aB")
        (val e "bB") (val e "cB") (val e "cb") (val e "n" + val e "kap" + val e "del" - 1),
        fun _ ↦ 2⟩
  | "iqModSubAt" =>
      ⟨fun e o ↦ o = 0 ∧ preModAdd Q D (val e "n") (val e "kap") (val e "del") (val e "aB")
        (val e "bB") (val e "cB") (val e "cb") (val e "n" + 3 * val e "kap" + val e "del" - 3),
        fun _ ↦ 2⟩
  | "iqModComplAt" =>
      ⟨fun e o ↦ o = 0 ∧ preModCompl Q D (val e "n") (val e "kap") (val e "bB") (val e "cB")
        (val e "cb"), fun _ ↦ 1⟩
  | "iqAndLadderReleaseAt" =>
      ⟨fun e o ↦ o = 0 ∧ preRelLadder Q D (val e "n") (val e "tau") (val e "bB") (val e "cB")
        (val e "cb"), fun _ ↦ 0⟩
  | "iqModNegAt" =>
      ⟨fun e o ↦ o = 0 ∧ preModNeg Q D (val e "n") (val e "kap") (val e "tau") (val e "bB")
        (val e "cB") (val e "cb"), fun _ ↦ 2⟩
  | "iqSquareStep" =>
      ⟨fun e o ↦ o = 0 ∧ preSqStep Q D (val e "n") (val e "si") (val e "xB") (val e "pB")
        (val e "vB") (val e "cB") (val e "cb"), fun _ ↦ 0⟩
  | "iqSquareUnstep" =>
      ⟨fun e o ↦ o = 0 ∧ preSqStep Q D (val e "n") (val e "si") (val e "xB") (val e "pB")
        (val e "vB") (val e "cB") (val e "cb"), fun _ ↦ 0⟩
  | "iqSquare" =>
      ⟨fun e o ↦ o = 0 ∧ preSquare Q D (val e "n") (val e "xB") (val e "pB") (val e "vB")
        (val e "cB") (val e "cb"), fun _ ↦ 1⟩
  | "iqSquareInv" =>
      ⟨fun e o ↦ o = 0 ∧ preSquare Q D (val e "n") (val e "xB") (val e "pB") (val e "vB")
        (val e "cB") (val e "cb"), fun _ ↦ 1⟩
  | "iqLocalAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preLocalAdd Q D (val e "w") (val e "rr") (val e "sA") (val e "tW")
        (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 0⟩
  | "iqComplC" =>
      ⟨fun e o ↦ o = 0 ∧ preComplC Q D (val e "n") (val e "kap") (val e "tB") (val e "cB")
        (val e "zB") (val e "cb"), fun _ ↦ 1⟩
  | "iqLocalSub" =>
      ⟨fun e o ↦ o = 0 ∧ preLocalSub Q D (val e "n") (val e "kap") (val e "w") (val e "rr")
        (val e "sA") (val e "tB") (val e "t") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 2⟩
  | "iqWrapSub" =>
      ⟨fun e o ↦ o = 0 ∧ preWrapSub Q D (val e "n") (val e "kap") (val e "del") (val e "w")
        (val e "sA") (val e "tB") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 2⟩
  | "iqAddBDigit" =>
      ⟨fun e o ↦ o = 0 ∧ preAddBDigit Q D (val e "n") (val e "ns") (val e "kap") (val e "rr")
        (val e "d") (val e "sB") (val e "tB") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 3⟩
  | "iqAddBPlus" =>
      ⟨fun e o ↦ o = 0 ∧ preAddB Q D (val e "n") (val e "ns") (val e "kap") (val e "del")
        (val e "rr") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3") (val e "tcD4")
        (val e "sB") (val e "tB") (val e "cB") (val e "zB") (val e "cb")
        (val e "n" / 2 + val e "kap" + val e "del" - 1 +
          5 * (2 * val e "kap" + val e "ns" - val e "n" / 2 + val e "rr" - 3)), fun _ ↦ 4⟩
  | "iqAddBMinus" =>
      ⟨fun e o ↦ o = 0 ∧ preAddB Q D (val e "n") (val e "ns") (val e "kap") (val e "del")
        (val e "rr") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3") (val e "tcD4")
        (val e "sB") (val e "tB") (val e "cB") (val e "zB") (val e "cb")
        (3 * val e "kap" + val e "n" / 2 + val e "del" - 3 +
          5 * (2 * val e "kap" + val e "ns" - val e "n" / 2 + val e "rr" - 3)), fun _ ↦ 4⟩
  | "iqAddCDigit" =>
      ⟨fun e o ↦ o = 0 ∧ preAddCDigit Q D (val e "n") (val e "kap") (val e "del") (val e "d")
        (val e "sB") (val e "tB") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 3⟩
  | "iqHsDigit" =>
      ⟨fun e o ↦ o = 0 ∧ preHsDigit Q D (val e "n") (val e "hw") (val e "d") (val e "sB")
        (val e "hB") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 1⟩
  | "iqHsCompute" =>
      ⟨fun e o ↦ o = 0 ∧ preHs Q D (val e "n") (val e "hw") (val e "tcD0") (val e "tcD1")
        (val e "tcD2") (val e "tcD3") (val e "tcD4") (val e "sB") (val e "hB") (val e "cB")
        (val e "zB") (val e "cb"), fun _ ↦ 2⟩
  | "iqHsUncompute" =>
      ⟨fun e o ↦ o = 0 ∧ preHs Q D (val e "n") (val e "hw") (val e "tcD0") (val e "tcD1")
        (val e "tcD2") (val e "tcD3") (val e "tcD4") (val e "sB") (val e "hB") (val e "cB")
        (val e "zB") (val e "cb"), fun _ ↦ 2⟩
  | "iqGDigit" =>
      ⟨fun e o ↦ o = 0 ∧ preGDigit Q D (val e "gw") (val e "hw") (val e "d") (val e "hB")
        (val e "gB") (val e "cB") (val e "zB") (val e "cb"), fun _ ↦ 1⟩
  | "iqGCompute" =>
      ⟨fun e o ↦ o = 0 ∧ preG Q D (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1")
        (val e "tcD2") (val e "tcD3") (val e "tcD4") (val e "hB") (val e "gB") (val e "cB")
        (val e "zB") (val e "cb"), fun _ ↦ 2⟩
  | "iqGUncompute" =>
      ⟨fun e o ↦ o = 0 ∧ preG Q D (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1")
        (val e "tcD2") (val e "tcD3") (val e "tcD4") (val e "hB") (val e "gB") (val e "cB")
        (val e "zB") (val e "cb"), fun _ ↦ 2⟩
  | "iqAddCMinus" =>
      ⟨fun e o ↦ o = 0 ∧ preAddCMinus Q D (val e "n") (val e "kap") (val e "del") (val e "rr")
        (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3")
        (val e "tcD4") (val e "sB") (val e "tB") (val e "cB") (val e "zB") (val e "gB")
        (val e "hB") (val e "cb"), fun _ ↦ 4⟩
  | "iqSqLow" =>
      ⟨fun e o ↦ o = 0 ∧ preFam Q D (val e "n") (val e "kap") (val e "del") (val e "rr")
        (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3")
        (val e "tcD4") (val e "xB") (val e "pB") (val e "vB") (val e "tB") (val e "cB")
        (val e "zB") (val e "gB") (val e "hB") (val e "cb")
        (lenSqLow (val e "n") (val e "kap") (val e "del") (val e "rr")), fun _ ↦ 5⟩
  | "iqSqHigh" =>
      ⟨fun e o ↦ o = 0 ∧ preFam Q D (val e "n") (val e "kap") (val e "del") (val e "rr")
        (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3")
        (val e "tcD4") (val e "xB") (val e "pB") (val e "vB") (val e "tB") (val e "cB")
        (val e "zB") (val e "gB") (val e "hB") (val e "cb")
        (lenSqHigh (val e "n") (val e "kap") (val e "del") (val e "rr") (val e "gw")
          (val e "hw")), fun _ ↦ 5⟩
  | "iqSqCross" =>
      ⟨fun e o ↦ o = 0 ∧ preFam Q D (val e "n") (val e "kap") (val e "del") (val e "rr")
        (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3")
        (val e "tcD4") (val e "xB") (val e "pB") (val e "vB") (val e "tB") (val e "cB")
        (val e "zB") (val e "gB") (val e "hB") (val e "cb")
        (lenSqCross (val e "n") (val e "kap") (val e "del") (val e "rr")), fun _ ↦ 5⟩
  | "iqSquareSub" =>
      ⟨fun e o ↦ o = 0 ∧ preFam Q D (val e "n") (val e "kap") (val e "del") (val e "rr")
        (val e "gw") (val e "hw") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3")
        (val e "tcD4") (val e "xB") (val e "pB") (val e "vB") (val e "tB") (val e "cB")
        (val e "zB") (val e "gB") (val e "hB") (val e "cb")
        (lenSqLow (val e "n") (val e "kap") (val e "del") (val e "rr") +
          lenSqHigh (val e "n") (val e "kap") (val e "del") (val e "rr") (val e "gw")
            (val e "hw") +
          lenSqCross (val e "n") (val e "kap") (val e "del") (val e "rr")), fun _ ↦ 6⟩
  | "iqGcdStep" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdStep Q D (val e "D") (val e "tr") (val e "uB") (val e "wB")
        (val e "zA") (val e "zM") (val e "cB") (val e "cb"), fun _ ↦ 1⟩
  | "iqGcdUnstep" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdStep Q D (val e "D") (val e "tr") (val e "uB") (val e "wB")
        (val e "zA") (val e "zM") (val e "cB") (val e "cb"), fun _ ↦ 1⟩
  | "iqGcdGroup" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdGroup Q D (val e "n") (val e "pad") (val e "tr") (val e "M")
        (val e "j") (val e "uB") (val e "wB") (val e "zB") (val e "cB") (val e "cb"), fun _ ↦ 2⟩
  | "iqGcdUngroup" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdGroup Q D (val e "n") (val e "pad") (val e "tr") (val e "M")
        (val e "j") (val e "uB") (val e "wB") (val e "zB") (val e "cB") (val e "cb"), fun _ ↦ 2⟩
  | "iqGcdRecord" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdRecord Q D (val e "n") (val e "pad") (val e "tr") (val e "M")
        (val e "nG") (val e "uB") (val e "wB") (val e "zB") (val e "cB") (val e "cb"),
        fun _ ↦ 3⟩
  | "iqGcdUnrecord" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdRecord Q D (val e "n") (val e "pad") (val e "tr") (val e "M")
        (val e "nG") (val e "uB") (val e "wB") (val e "zB") (val e "cB") (val e "cb"),
        fun _ ↦ 3⟩
  | "iqHalveMod" =>
      ⟨fun e o ↦ o = 0 ∧ preHalve Q D (val e "n") (val e "kap") (val e "bB") (val e "cB")
        (val e "cb"), fun _ ↦ 1⟩
  | "iqDoubleMod" =>
      ⟨fun e o ↦ o = 0 ∧ preHalve Q D (val e "n") (val e "kap") (val e "bB") (val e "cB")
        (val e "cb"), fun _ ↦ 1⟩
  | "iqZeroPSwap" =>
      ⟨fun e o ↦ o = 0 ∧ preZeroP Q D (val e "n") (val e "tau") (val e "ctl") (val e "bB")
        (val e "cB") (val e "cb"), fun _ ↦ 1⟩
  | "iqGcdDivAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdDivAdd Q D (val e "n") (val e "kap") (val e "del") (val e "aB")
        (val e "bB") (val e "cB") (val e "zA") (val e "cb"), fun _ ↦ 3⟩
  | "iqGcdDivStep" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdRStep Q D (val e "n") (val e "kap") (val e "del") (val e "tau")
        (val e "aB") (val e "bB") (val e "cB") (val e "zA") (val e "zM") (val e "cb"),
        fun _ ↦ 4⟩
  | "iqGcdMulStep" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdRStep Q D (val e "n") (val e "kap") (val e "del") (val e "tau")
        (val e "aB") (val e "bB") (val e "cB") (val e "zA") (val e "zM") (val e "cb"),
        fun _ ↦ 4⟩
  | "iqGcdDiv" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdReplay Q D (val e "n") (val e "kap") (val e "del") (val e "tau")
        (val e "M") (val e "nG") (val e "uB") (val e "wB") (val e "zB") (val e "aB") (val e "bB")
        (val e "cB") (val e "cb"), fun _ ↦ 5⟩
  | "iqGcdMul" =>
      ⟨fun e o ↦ o = 0 ∧ preGcdReplay Q D (val e "n") (val e "kap") (val e "del") (val e "tau")
        (val e "M") (val e "nG") (val e "uB") (val e "wB") (val e "zB") (val e "aB") (val e "bB")
        (val e "cB") (val e "cb"), fun _ ↦ 5⟩
  | "iqAddMask" =>
      ⟨fun e o ↦ o = 0 ∧ preAddMask Q D (val e "nb") (val e "kappa") (val e "delta")
        (val e "gM") (val e "cb"), fun _ ↦ 3⟩
  | "iqAffineAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preAffine Q D (val e "nb") (val e "kappa") (val e "delta") (val e "rho")
        (val e "tauz") (val e "gwid") (val e "hwid") (val e "gPad") (val e "gTr") (val e "gM")
        (val e "gG") (val e "wWin") (val e "w0") (val e "bSq") (val e "bRec") (val e "bRpl")
        (val e "bAff") (val e "tcD0") (val e "tcD1") (val e "tcD2") (val e "tcD3") (val e "tcD4")
        (val e "cb"), fun e ↦ val e "wWin" + 20⟩
  | _ => ⟨fun _ _ ↦ False, fun _ ↦ 0⟩

variable (ae : ArrEnv)

/-- **A gadget meets its contract** in the inlined source. -/
abbrev GadgetOK (g : String) : Prop :=
  GadgetKP iqInlinedLit (SynthOK D ae) D ae (K Q D) g

set_option hygiene false in
/-- Unfold a gadget of the inlined source: find it, compute its IR, read its precondition. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [iqInlinedLit, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, preXor, preCx, preCswap, preTape,
    preClear, preTopEq, preLadder, preQrom, prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd,
    preModAdd, preModCompl, preRelLadder, preModNeg, SqChain, preSqStep, preSquare, preLocalAdd,
    preComplC, preLocalSub, preWrapSub, preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs,
    preGDigit, preG, preAddCMinus, preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord,
    preHalve, preZeroP, preGcdDivAdd, preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow,
    lenSqHigh, lenSqCross, lenAffine] at hpre ⊢))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

set_option hygiene false in
/-- Linear arithmetic by `omega`, each goal with the hypotheses it needs: the sizes alone (the
layout `hL` and the budgets `hB` cleared), a wire below `Q`, a records goal `e ≤ D` or `e < D`
reduced by the record budget (`Rcd`) to a goal without `D`, then the layout, then everything.
`omega` is slow on a records goal beside the layout's inequalities. -/
scoped macro "arith" : tactic => `(tactic| first
  | (clear hL; (try clear hB); omega)
  | ((try clear hB); refine Nat.lt_of_lt_of_le ?_ hQD; omega)
  | (clear hL; refine Nat.le_trans ?_ (Rcd.out (by assumption)); omega)
  | (clear hL; refine Nat.lt_of_lt_of_le ?_ (Rcd.out (by assumption)); omega)
  | ((try clear hB); omega)
  | omega)

/-- Split the obligations: conjunctions, binders, leaf runs by the run and backend checks, and
arithmetic by `omega`.  Call sites are left open. -/
scoped macro "obl" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try arith)))

set_option hygiene false in
/-- An identity-placed call site by the callee's contract, the callee's formals computed by
evaluation, its precondition and rank unfolded. -/
scoped macro "callk" : tactic => `(tactic| (
  refine callKP_id (K := K Q D) _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_ <;>
    simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preXor, preCx,
      preCswap, preTape, preClear, preTopEq, preLadder, preQrom, prePhase, Disj, Off, Rec, Add3,
      Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder, preModNeg, SqChain, preSqStep,
      preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub, preAddBDigit, preAddB,
      preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus, preFam, preGcdStep,
      GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd, preGcdRStep,
      preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine, lay_iff,
      rcd_iff, bud_iff] <;>
    simp))

set_option hygiene false in
/-- `gadget_intro`, then the environment's values read through one function `u` (`hu`), so that
the arithmetic sees `u "n"` in place of a lookup in the environment, the precondition split
into its clauses, the layout clause named `hL` and the budgets `hB`. -/
scoped macro "gadget_start" : tactic => `(tactic| (
  gadget_intro
  obtain ⟨u, hu⟩ : ∃ u : String → Nat, ∀ s,
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hu] at hpre
  obtain ⟨rfl, hpre⟩ := hpre
  casesm* _ ∧ _
  first | (have hL := Lay.out (by assumption)) | skip
  first | (have hB := Bud.out (by assumption)) | skip))

set_option hygiene false in
/-- Close a gadget's obligations: split them, discharge each call site by the callee's contract,
and the arithmetic by `omega` after splitting the selectors. -/
scoped macro "admit_all" : tactic => `(tactic| (
  try simp only [hu]
  obl
  all_goals (try (callk <;> (try simp only [hu]) <;> obl))
  all_goals (try (split_ifs at * <;> arith))))

/-- The comparator's top wire, `3·d − 1` under a map of triples: its residue and its triple. -/
theorem three_pred_mod {d : Nat} (h : 1 ≤ d) : (3 * d - 1) % 3 = 2 := by omega

theorem three_pred_div {d : Nat} (h : 1 ≤ d) : (3 * d - 1) / 3 = d - 1 := by omega

end FormalRV.Audit.IonQ.Compilation.Admission
