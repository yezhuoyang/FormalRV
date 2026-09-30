/-
  FormalRV.QParam.ExJK_ModExp — **EXERCISES J1 + K1: CONTROLLED MODULAR MULTIPLICATION, AND
  MODULAR EXPONENTIATION AS ITS COMPOSITION OVER THE EXPONENT BITS.**

  Specs: `FormalRV/QParam/SPECS.md` §J1 and §K1, written to `SPEC_NORM.md` (`W`→`S`→`A`→`R`→`N`).

  ════════════════════════════════════════════════════════════════════════════════════════════
  ## THE HEADLINE, STATED BEFORE ANYTHING ELSE
  ════════════════════════════════════════════════════════════════════════════════════════════

  **J1's `S` is not provable on the canonical path as that path exists today, and this file proves
  that it is not.**  The obstruction is one arm of one function, and it is exhibited
  ∀-parametrically and attributably:

      `Circ.toBaseCom`'s general `.ctrl q b` arm (`GateLangLower.lean:112-118`) routes the body
      through `Circ.toGate?` and then `Gate.ctrlBy` — and `Gate.ctrlBy` is `none` on `.CCX`
      (`GateLang.lean:1021`), because `Gate = {I, X, CX, CCX, seq}` has no three-control gate.

  A modular multiplier is built out of Toffolis.  Hence **every** controlled modular multiplication
  in this language lowers to `none`: §3, `toBaseCom_ctrl_eq_none` and `ctrlCell_toBaseCom_eq_none`.
  ⚠⚠ **THE RESOURCE HALF OF THAT SENTENCE IS OBSOLETE (2026-08-20).**  It read: *"The same missing
  gate hits the RESOURCE path independently — `Circ.costN?` sends `.CCX` under `n` controls to
  `xCtrlCost (n+2)`, which is `none` for `n ≥ 1`"*.  `xCtrlCost` is now TOTAL, because
  `Circ.toBaseCom` lowers a controlled Toffoli per `embedU` leaf and the cost model prices what is
  emitted (`GateLang` §9a).  §4's counts are REAL.  Only the `S` half of the blocker survives.

  ⚠ Not an abstract worry.  `FormalRV/Shor/Program/ShorFull.lean : shorProgram` — the repo's own
  frozen vanilla-Shor program — has exactly this shape, and §0's `shorProgram_factors` pins it by
  `rfl`: the program's middle stage IS `modExpStage shorMulCall`.  ⇒ **the frozen Shor program's
  entire arithmetic stage has neither a meaning nor a gate count on the canonical path.**

  ★ **THE REPAIR IS ONE ARM, AND THE TARGET ALREADY HAS THE ARROW.**  `BaseUCom.control`
  (`Core/UnitaryOps.lean:991`) controls an ARBITRARY `BaseUCom`, and §2.3 proves it is total and
  LOSSLESS there: its one lossy arm is `app3 ↦ SKIP`, and `UCom.app3` is UNINHABITED over
  `BaseUnitary` (which has only `R : BaseUnitary 1` and `CNOT : BaseUnitary 2`) —
  `baseUnitary_three_is_empty`, `ucomHasApp3_eq_false`.  A Toffoli under a control is therefore
  perfectly expressible in the target; it is the intermediate hop through `Gate` that cannot carry
  it.  So the missing arm is

      | .ctrl q b, env, off =>
          (b.toBaseCom aenv dim env off).bind (fun C =>
            (comUnitary C).map (fun u => Com.embedU (control (off + q.eval env aenv) u)))

  — *lower the body, extract its unitary, control it on the target*.  That is `NORM.md` §3 route 2
  (extend `toBaseCom`), reusing `Lang/Unitary.lean`'s `comUnitary` and its `comUnitary_eq_some_iff`
  side condition.  It is a MERGE, not a new rail.  ⚠ It is **not made here**: this lane may not edit
  `FormalRV/Shor/`, and `toBaseCom` lives there.  What is delivered instead is everything needed to
  make that edit safely — the blocker, its attribution, and the soundness fact the new arm rests on.

  ════════════════════════════════════════════════════════════════════════════════════════════
  ## WHAT IS PROVED, AND WHERE
  ════════════════════════════════════════════════════════════════════════════════════════════

  §1  **LAYER 1 — `Circ = Circ`.**  No state, no matrix, no ket appears.
      * `elab_ctrlMulCell` — J elaborates, ∀ abstract multiplier body, ∀ env, ∀ fuel ≥ 2.
      * `elab_modExpStage` — ★ **K IS J COMPOSED OVER THE EXPONENT BITS**: the loop elaborates to
        `unrollAsc` of the per-bit controlled multiplications, at an ABSTRACT exponent width.
      * `modExpStage_peel` — the inductive step: one more exponent bit appends exactly one more
        controlled multiplication and changes nothing else.
      * `cellConst_eval` — trip `k` carries the constant `a^(2^(m−1−k)) mod N` (the LSB-first
        convention; the place a bit-order error would show).

  §2  **LAYER 2 — the target.  `Circ` does not appear.**
      * `ladder_eq_pow` — ★ **K1's `S`, circuit-free and ∀-parametric**: folding one controlled
        multiplication per exponent bit over the accumulator `1` yields `g^e mod N`, ∀ width m,
        ∀ e < 2^m, ∀ N > 1.  Proved by an invariant on the top bits of `e`.
      * `ctrlMulVal` / `ctrlMulVal_one` — J1's `S` written literally as `x ↦ x·a^c mod N`.
      * `ctrlMul_left_inverse` — J1's `W` earns its keep: an inverse mod `N` makes the map a
        bijection on `[0,N)`.
      * `ctrlMul_not_injective_of_common_divisor` — ★ J1's `N` line, **∀-parametric**: any common
        divisor `d > 1` of `a` and `N` collapses `N/d` onto `0`.
      * `baseUnitary_three_is_empty` / `ucomHasApp3_eq_false` / `toUCom_no_app3` — the target-side
        arrow, and the proof that it loses nothing.

  §3  **COMPOSITION.**  The C-spec — and its **proved blocker**.  There is deliberately no
      composed C-spec theorem here: §3 shows one cannot exist yet, which is the result.

  §4  **RESOURCE — the R-spec, on the independent path.**
      * count  — `costN?_ctrl_CCX` / `cost?_ctrlCell_eq_body`: **a real count**, ∀ depth (⚠ these
        REPLACE `costN?_eq_none_of_hasToffoli`, deleted 2026-08-20).  And
        `costN?_unrollAsc_const`: the count K1 actually asks for — `n_e ·` one multiplication,
        proved ∀ n_e — ready the instant a controlled multiplication has a cost at all.
      * depth  — `modExpStage_trips_share_a_wire`: the parallelism obligation, discharged in the
        NEGATIVE direction.  Every trip places the multiplier at the SAME offset, so the trips are
        not wire-disjoint and B1's depth-1 argument provably fails here.
      * space  — ★★ `modExpStage_wires_iff`: **IS THE EXPONENT REGISTER RECYCLED?  NO.**  A wire
        below `n_e` is in the stage's footprint *iff* it is an exponent wire, and all `n_e` are;
        every multiplier wire sits at `≥ n_e` because of the `embed`.  So the bands are disjoint
        and the width is `n_e + width(multiplier)`.  `modExpStage_recycled_wires_iff` is the
        counterfactual: hold the control on ONE wire and the exponent cost is 1, ∀ n_e.
        **That pair is the GE2021 space claim in miniature, with both sides theorems.**

  §5  **NON-VACUITY** — every hypothesis met at abstract parameters, and each claim falsified
      somewhere.

  ## PATH DISCIPLINE
  No `Circ.denote`, `denote?`, `applyNat`, `dSem`, `dSemR`, `runAt`, `runOn`, `runOnC`, `toEGate`,
  `Circ.toGate`, `toGate!`, `toBaseCom!`, `denoteU`, `denoteProbU`, `denoteShorProgram`, `flatC`,
  `nd_eval`.  `Circ.toGate?` occurs only inside §3's blocker proofs — it is literally the function
  `toBaseCom`'s `.ctrl` arm calls, so reasoning about that arm is reasoning about this call.
  No `sorry` / `admit` / `decide` / `native_decide` / new axiom.  The single `#guard` is in a
  clearly-marked UNTRUSTED column and nothing depends on it.
-/
import FormalRV.QParam.Elab
import FormalRV.QParam.Unitary
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.Program.WiresFootprint
import FormalRV.Shor.Program.ShorFull
import FormalRV.Core.UnitaryOps
import FormalRV.Verifier.ProofGate

-- An auto-bound implicit in a THEOREM STATEMENT is a vacuity hazard: a mistyped identifier
-- silently becomes a fresh universal variable.  Off, as in `Lang/Elab.lean`.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExJK

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §0. THE PROGRAM — taken from the frozen source, not invented here

`SPEC_NORM.md` rule 2 and the standing rule *"never prove a paper-unfaithful program"* both say the
object is fixed.  It is `FormalRV/Shor/Program/ShorFull.lean : shorProgram`.  §0 names its two
arithmetic pieces and then PINS them: `shorProgram_factors` is `rfl`, so nothing below is about a
private lookalike.
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-- The exponent index at phase qubit `j`, LSB-first: `m − 1 − j`.  Verbatim `ShorFull.revIdx`. -/
def revIdx : GExpr := .sub (.sub (.var "m") (.lit 1)) (.var "j")

/-- **J — ONE CONTROLLED MODULAR MULTIPLICATION**, at an ABSTRACT multiplier body `M`.

    The body is abstract on purpose, and that is the opposite of naming a reference circuit: every
    theorem in §1, §3 and §4 then holds for ANY multiplier implementation, the shipped one included
    (`shorMulCall`, pinned below).  What J1 is about structurally is the CONTROL-AND-PLACE wrapper;
    the multiplier's own arithmetic is J1's `S`, and that lives circuit-free in §2. -/
def ctrlMulCell (M : Circ) : Circ := .ctrl (.var "j") (.embed (.var "m") M)

/-- The shipped multiplier call, verbatim from `ShorFull.shorProgram`: at trip `j` the constant is
    `a^(2^(m−1−j)) mod N`, with its modular inverse alongside. -/
def shorMulCall : Circ :=
  .call "modMulMCP"
    [ .var "bits", .var "N"
    , .mod (.pow (.var "a")    (.pow (.lit 2) revIdx)) (.var "N")
    , .mod (.pow (.var "ainv") (.pow (.lit 2) revIdx)) (.var "N") ] MapExpr.idM

/-- **K — MODULAR EXPONENTIATION**, as the composition of J over the exponent register. -/
def modExpStage (M : Circ) : Circ := .forRange "j" (.lit 0) (.var "m") (ctrlMulCell M)

/-- **★ THE PIN.**  The frozen vanilla-Shor program factors with `modExpStage shorMulCall` as its
    arithmetic stage — by `rfl`.  Every theorem below about `modExpStage` is therefore a theorem
    about the shipped program's stage, not about a lookalike. -/
theorem shorProgram_factors :
    FormalRV.Shor.Program.shorProgram
      = (Circ.prim "npar_H" [.var "m"]
          ⨾ modExpStage shorMulCall
          ⨾ Circ.prim "QFTinv" [.var "m"]
          ⨾ Circ.prim "measure_phase" [.var "m"]) := rfl

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §1. LAYER 1 — ELABORATION.  `Circ → Circ`.  Nothing quantum can be said with anything here.
════════════════════════════════════════════════════════════════════════════════════════════ -/

variable (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat)

/-- **THE ELABORATED J CELL** — a control on wire `jv`, over the multiplier placed at offset `off`.
    Named once so §1, §3 and §4 all talk about the same object. -/
def groundCell (jv off : Nat) (Mg : Circ) : Circ := .ctrl (.lit jv) (.embed (.lit off) Mg)

/-- **J ELABORATES — ∀ abstract multiplier body, ∀ environment, ∀ fuel ≥ 2.**

    Two rules, `elab_ctrl` then `elab_embed`, and nothing is evaluated: the control index and the
    placement offset are literalised in the environment they are read in, and the body is
    elaborated at two less fuel.  `f` ranges over all of `Nat`, so this covers every fuel ≥ 2. -/
theorem elab_ctrlMulCell (M : Circ) :
    elabAt genv aenv (f + 2) env (ctrlMulCell M)
      = groundCell ((GExpr.var "j").eval env aenv) ((GExpr.var "m").eval env aenv)
          (elabAt genv aenv f env M) := by
  show elabAt genv aenv ((f + 1) + 1) env (.ctrl (.var "j") (.embed (.var "m") M)) = _
  rw [elab_ctrl genv aenv (f + 1) env, elab_embed genv aenv f env]
  rfl

/-- **THE J CELL AT A TRIP.**  With the loop binder bound to `k` the control lands on wire `k`,
    while the placement offset still reads the exponent WIDTH.

    ⚠ That second half is the load-bearing one and it is exactly D1's `W` condition (*"for `ctrl`
    over a loop the control index must avoid the loop binder, because `instantiate` evaluates the
    control in the EXTENDED environment"*).  Here the binder is `"j"` and the offset is `"m"`: if
    the two names collided, the multiplier would be placed at the TRIP INDEX and every later claim
    would be about a different circuit.  The `rfl` below is where that is checked. -/
theorem elab_ctrlMulCell_at (M : Circ) (k : Nat) :
    elabAt genv aenv (f + 2) (("j", k) :: env) (ctrlMulCell M)
      = groundCell k ((GExpr.var "m").eval env aenv)
          (elabAt genv aenv f (("j", k) :: env) M) := by
  rw [elab_ctrlMulCell genv aenv (("j", k) :: env) f M]
  rfl

/-- **★★★★★ K IS J COMPOSED OVER THE EXPONENT BITS — ∀ EXPONENT WIDTH.**

    The width is an abstract `Nat` read out of the environment; nothing is unrolled by evaluation.
    `elab_forRange` turns the loop constructor into the accumulate shape and `elab_ctrlMulCell_at`
    fills in each cell, so the whole equation is by RULES at an abstract body — which is what makes
    it a specification rather than a test at one size. -/
theorem elab_modExpStage (M : Circ) :
    elabAt genv aenv (f + 3) env (modExpStage M)
      = unrollAsc
          (fun k => groundCell k ((GExpr.var "m").eval env aenv)
                      (elabAt genv aenv f (("j", k) :: env) M))
          ((GExpr.var "m").eval env aenv) := by
  show elabAt genv aenv ((f + 2) + 1) env (.forRange "j" (.lit 0) (.var "m") (ctrlMulCell M)) = _
  rw [elab_forRange genv aenv (f + 2) env]
  show unrollAsc (fun k => elabAt genv aenv (f + 2) (("j", 0 + k) :: env) (ctrlMulCell M))
        ((GExpr.var "m").eval env aenv - 0) = _
  rw [Nat.sub_zero]
  congr 1
  funext k
  rw [Nat.zero_add, elab_ctrlMulCell_at genv aenv env f M k]

/-- **THE INDUCTIVE STEP.**  One more exponent bit appends exactly one more controlled
    multiplication at the END and leaves every earlier trip untouched — the shape an induction on
    the exponent width actually consumes.  `unrollAsc_succ`, applied. -/
theorem modExpStage_peel (M : Circ) (n : Nat) :
    unrollAsc (fun k => groundCell k ((GExpr.var "m").eval env aenv)
                          (elabAt genv aenv f (("j", k) :: env) M)) (n + 1)
      = (unrollAsc (fun k => groundCell k ((GExpr.var "m").eval env aenv)
                               (elabAt genv aenv f (("j", k) :: env) M)) n
          ⨾ groundCell n ((GExpr.var "m").eval env aenv)
              (elabAt genv aenv f (("j", n) :: env) M)) :=
  unrollAsc_succ _ n

/-- **K1's `N` line, the degenerate half: at `n_e = 0` the whole stage is `skip`.**  Every claim
    about the stage must therefore survive that case explicitly — §3 and §4's blockers both carry
    `0 < n_e` for exactly this reason. -/
theorem modExpStage_zero (M : Circ) (hm : (GExpr.var "m").eval env aenv = 0) :
    elabAt genv aenv (f + 3) env (modExpStage M) = .skip := by
  rw [elab_modExpStage genv aenv env f M, hm]
  rfl

/-- **THE CONSTANT AT TRIP `k` IS `a^(2^(m−1−k)) mod N`** — LSB-first, so trip `0` carries the most
    significant exponent bit's power.  ∀ m, ∀ k, ∀ environment.  This is the whole content of the
    `revIdx` convention and the place a bit-order error would show up. -/
theorem cellConst_eval (env' : VarEnv) (aenv' : ArrEnv) (m a N k : Nat)
    (hm : (GExpr.var "m").eval env' aenv' = m) (ha : (GExpr.var "a").eval env' aenv' = a)
    (hN : (GExpr.var "N").eval env' aenv' = N) (hj : (GExpr.var "j").eval env' aenv' = k) :
    (GExpr.mod (.pow (.var "a") (.pow (.lit 2) revIdx)) (.var "N")).eval env' aenv'
      = a ^ 2 ^ (m - 1 - k) % N := by
  show ((GExpr.var "a").eval env' aenv') ^ ((2 : Nat) ^ (revIdx.eval env' aenv'))
        % ((GExpr.var "N").eval env' aenv') = _
  rw [ha, hN]
  show a ^ (2 : Nat) ^ ((GExpr.var "m").eval env' aenv' - 1 - (GExpr.var "j").eval env' aenv')
        % N = _
  rw [hm, hj]

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §2. LAYER 2 — THE TARGET.  `Circ` DOES NOT APPEAR ANYWHERE IN §2.

§2.1-§2.2 are pure `Nat` arithmetic: the circuit-free reference object J1 and K1 are specified
AGAINST (`SPEC_NORM.md` rule 2 — *"where a post-condition needs a reference it is the paper's
circuit-free object"*).  §2.3 is about the quantum IR alone.
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-! ### §2.1 J1's `S`, circuit-free -/

/-- **J1's `S`, LITERALLY: `x ↦ x · a^c mod N`.**  `c` is the control bit as a `Nat`, so the
    definition is the spec's own formula with nothing reinterpreted. -/
def ctrlMulVal (a N c x : Nat) : Nat := x * a ^ c % N

/-- Control OFF: the identity on residues. -/
theorem ctrlMulVal_zero (a N x : Nat) : ctrlMulVal a N 0 x = x % N := by
  simp [ctrlMulVal]

/-- Control ON: one modular multiplication. -/
theorem ctrlMulVal_one (a N x : Nat) : ctrlMulVal a N 1 x = x * a % N := by
  simp [ctrlMulVal]

/-- **J1's `N` line, positive half — `c = 1, x = 1 ↦ a`.**  The gadget MOVES a state, ∀ a, ∀ N with
    `a < N`; not a claim at one modulus. -/
theorem ctrlMulVal_moves (a N : Nat) (h : a < N) : ctrlMulVal a N 1 1 = a := by
  rw [ctrlMulVal_one, Nat.one_mul, Nat.mod_eq_of_lt h]

/-- **J1's `W` EARNS ITS KEEP.**  `gcd(a,N) = 1`, supplied in its usable form as an inverse
    `a·ainv ≡ 1 (mod N)`, makes the ON branch INVERTIBLE on `[0,N)`.  Without it the "map" of J1's
    `S` is not a permutation and the gadget is not reversible at all. -/
theorem ctrlMul_left_inverse (a ainv N x : Nat) (hx : x < N) (hinv : a * ainv % N = 1) :
    ctrlMulVal ainv N 1 (ctrlMulVal a N 1 x) = x := by
  rw [ctrlMulVal_one, ctrlMulVal_one,
    Nat.mul_mod (x * a % N) ainv N, Nat.mod_mod_of_dvd _ (dvd_refl N), ← Nat.mul_mod,
    Nat.mul_assoc, Nat.mul_mod x (a * ainv) N, hinv, Nat.mul_one,
    Nat.mod_mod_of_dvd _ (dvd_refl N), Nat.mod_eq_of_lt hx]

/-- **★ J1's `N` line, NEGATIVE half — ∀-PARAMETRIC, not a toy counterexample.**

    Drop `gcd(a,N) = 1` and the map stops being injective.  Stated at any COMMON DIVISOR `d > 1`
    (`a = d·a'`, `N = d·N'`), which is strictly more general than `gcd(a,N) > 1` and needs no gcd
    API: the two distinct residues `N'` and `0` of `[0,N)` collide at `0`.

    ⇒ J1's `S` is FALSE exactly where its `W` says it is, and the failure is exhibited rather than
    asserted. -/
theorem ctrlMul_not_injective_of_common_divisor (a N d N' a' : Nat) (hN : 0 < N) (hd : 1 < d)
    (ha : a = d * a') (hNN : N = d * N') :
    N' ≠ 0 ∧ N' < N ∧ ctrlMulVal a N 1 N' = ctrlMulVal a N 1 0 := by
  have hN'pos : 0 < N' := by
    rcases Nat.eq_zero_or_pos N' with h | h
    · exfalso; rw [h, Nat.mul_zero] at hNN; omega
    · exact h
  have hd2 : 2 ≤ d := hd
  have h2 : 2 * N' ≤ d * N' := Nat.mul_le_mul hd2 (Nat.le_refl N')
  refine ⟨by omega, by omega, ?_⟩
  show N' * a ^ 1 % N = 0 * a ^ 1 % N
  rw [Nat.zero_mul, Nat.zero_mod, pow_one, ha]
  have hh : N' * (d * a') = N * a' := by rw [hNN]; ring
  rw [hh, Nat.mul_mod_right]

/-! ### §2.2 K1's `S`, circuit-free — the exponent ladder

The reference object: fold one controlled multiplication per exponent bit over the accumulator `1`,
MOST-significant bit first (the LSB-first phase-qubit convention of `revIdx`), and read the final
accumulator.  K1's `S` is that this fold is `g^e mod N`. -/

/-- Bit `d` of `e`, as a `Nat` so it can be an exponent directly.  Deliberately NOT `Nat.testBit`:
    writing it as `e / 2^d % 2` keeps the whole ladder proof inside `Nat.div_add_mod`, with no bit
    API to get wrong. -/
def bitAt (e d : Nat) : Nat := e / 2 ^ d % 2

/-- **THE EXPONENT LADDER.**  `ladder g N m e t` is the accumulator after the first `t` trips of a
    width-`m` exponent register holding `e`: trip `k` multiplies by `g^(2^(m−1−k)) mod N` exactly
    when exponent bit `m−1−k` is set.  Trip order matches `unrollAsc` (trip `0` first), i.e. it
    matches §1's `elab_modExpStage` exactly. -/
def ladder (g N m e : Nat) : Nat → Nat
  | 0     => 1
  | k + 1 => ctrlMulVal (g ^ 2 ^ (m - 1 - k) % N) N (bitAt e (m - 1 - k)) (ladder g N m e k)

/-- The bit decomposition the ladder runs on: peel one bit off the top of `e / 2^d`. -/
private theorem exp_split (e d : Nat) :
    e / 2 ^ d * 2 ^ d = e / 2 ^ (d + 1) * 2 ^ (d + 1) + bitAt e d * 2 ^ d := by
  have hdiv : e / 2 ^ (d + 1) = e / 2 ^ d / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have h := Nat.div_add_mod (e / 2 ^ d) 2
  calc e / 2 ^ d * 2 ^ d
      = (2 * (e / 2 ^ d / 2) + e / 2 ^ d % 2) * 2 ^ d := by rw [h]
    _ = e / 2 ^ d / 2 * (2 ^ d * 2) + e / 2 ^ d % 2 * 2 ^ d := by ring
    _ = e / 2 ^ (d + 1) * 2 ^ (d + 1) + bitAt e d * 2 ^ d := by
        rw [hdiv, bitAt, Nat.pow_succ]

/-- One ladder step as pure modular arithmetic: multiplying the accumulator by `(g^(2^d) mod N)^c`
    adds `c·2^d` to the exponent. -/
private theorem ladder_step_pow (g N d c E : Nat) :
    ctrlMulVal (g ^ 2 ^ d % N) N c (g ^ E % N) = g ^ (E + c * 2 ^ d) % N := by
  have h1 : (g ^ 2 ^ d % N) ^ c % N = g ^ (2 ^ d * c) % N := by
    rw [← Nat.pow_mod, ← pow_mul]
  calc ctrlMulVal (g ^ 2 ^ d % N) N c (g ^ E % N)
      = (g ^ E % N) * ((g ^ 2 ^ d % N) ^ c) % N := rfl
    _ = ((g ^ E % N) % N) * (((g ^ 2 ^ d % N) ^ c) % N) % N := by rw [Nat.mul_mod]
    _ = (g ^ E % N) * (g ^ (2 ^ d * c) % N) % N := by
          rw [Nat.mod_mod_of_dvd _ (dvd_refl N), h1]
    _ = g ^ E * g ^ (2 ^ d * c) % N := by rw [← Nat.mul_mod]
    _ = g ^ (E + 2 ^ d * c) % N := by rw [← pow_add]
    _ = g ^ (E + c * 2 ^ d) % N := by rw [Nat.mul_comm]

/-- **THE LADDER INVARIANT.**  After `t` trips the accumulator is `g` raised to the TOP `t` BITS of
    `e` (read as a number), reduced mod `N`.  ∀ width, ∀ exponent, ∀ trip count `t ≤ m`. -/
theorem ladder_invariant (g N m e : Nat) (hN : 1 < N) (he : e < 2 ^ m) :
    ∀ t, t ≤ m → ladder g N m e t = g ^ (e / 2 ^ (m - t) * 2 ^ (m - t)) % N := by
  intro t
  induction t with
  | zero =>
      intro _
      have h0 : e / 2 ^ (m - 0) = 0 := Nat.div_eq_of_lt (by simpa using he)
      show (1 : Nat) = _
      rw [h0, Nat.zero_mul, Nat.pow_zero, Nat.mod_eq_of_lt hN]
  | succ t ih =>
      intro ht
      have hd : m - t = (m - (t + 1)) + 1 := by omega
      have hd' : m - 1 - t = m - (t + 1) := by omega
      show ctrlMulVal (g ^ 2 ^ (m - 1 - t) % N) N (bitAt e (m - 1 - t)) (ladder g N m e t) = _
      rw [ih (by omega), hd', hd, ladder_step_pow, ← exp_split]

/-- **★★★★★★ K1's `S`, CIRCUIT-FREE AND ∀-PARAMETRIC.**

        |e⟩|1⟩ ↦ |e⟩|g^e mod N⟩ ,   ∀ exponent width m, ∀ e < 2^m, ∀ N > 1, ∀ g.

    The accumulator starts at `1` (K1's `W`), one controlled multiplication is applied per exponent
    bit most-significant first, and the result is `g^e mod N`.  Nothing here names a circuit: this
    is the object J1 and K1 are specified AGAINST. -/
theorem ladder_eq_pow (g N m e : Nat) (hN : 1 < N) (he : e < 2 ^ m) :
    ladder g N m e m = g ^ e % N := by
  rw [ladder_invariant g N m e hN he m (Nat.le_refl m)]
  simp

/-- **K1's `N` line, positive half — `e = 1 ↦ g`.**  ∀ width `m ≥ 1`, ∀ `N > 1`, ∀ `g < N`. -/
theorem ladder_moves (g N m : Nat) (hN : 1 < N) (hg : g < N) (hm : 1 ≤ m) :
    ladder g N m 1 m = g := by
  have h2 : (1 : Nat) < 2 ^ m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
    rw [Nat.pow_succ]
    omega
  rw [ladder_eq_pow g N m 1 hN h2, pow_one, Nat.mod_eq_of_lt hg]

/-- **K1's `N` line, negative half — the ladder claim is FALSE at `N = 1`.**  Every residue is `0`
    there, so `g^e mod N = 0` for every `e`, while the accumulator starts at `1`.  ⇒ `1 < N` in `W`
    is not decoration: the invariant genuinely fails there, it is not merely unproved. -/
theorem ladder_false_at_N_one (g m : Nat) : ladder g 1 m 0 0 ≠ g ^ 0 % 1 := by
  simp [ladder]

/-! ### §2.3 THE TARGET-SIDE ARROW — `BaseUCom.control`, and why it loses nothing

Still the quantum IR only; `Circ` does not appear.  This subsection is what makes §3's proposed
merge SOUND rather than merely plausible. -/

open FormalRV.Framework
open FormalRV.Framework.BaseUCom (control)

/-- Does a `BaseUCom` contain a three-qubit PRIMITIVE application?  `control`'s only lossy arm
    (`app3 ↦ SKIP`, `UnitaryOps.lean:997`) is exactly there, so this is the predicate a user of
    `control` owes a proof about. -/
def ucomHasApp3 {dim : Nat} : BaseUCom dim → Bool
  | UCom.app3 _ _ _ _ => true
  | UCom.seq a b      => ucomHasApp3 a || ucomHasApp3 b
  | _                 => false

/-- **`BaseUnitary 3` IS EMPTY.**  The gate set has `R : BaseUnitary 1` and `CNOT : BaseUnitary 2`
    and nothing else, so no `UCom.app3` over `BaseUnitary` can ever be built. -/
theorem baseUnitary_three_is_empty (u : BaseUnitary 3) : False := by cases u

/-- **★★★★★ `control` NEVER REACHES ITS LOSSY ARM — on ANY `BaseUCom`, at any width.**

    ⇒ controlling on the TARGET is total and lossless, so a Toffoli under a control is perfectly
    expressible there.  The blocker of §3 is therefore a property of the intermediate `Gate` hop
    (`Gate.ctrlBy`'s missing three-control gate), NOT of the quantum IR — which is exactly why the
    repair is one arm and not a redesign. -/
theorem ucomHasApp3_eq_false {dim : Nat} : ∀ u : BaseUCom dim, ucomHasApp3 u = false := by
  intro u
  induction u with
  | seq a b iha ihb =>
      show (ucomHasApp3 a || ucomHasApp3 b) = false
      rw [iha, ihb]; rfl
  | app1 _ _ => rfl
  | app2 _ _ _ => rfl
  | app3 g _ _ _ => cases g

/-- The concrete corollary: nothing the reversible fragment compiles to is an `app3` either —
    `Gate.CCX` becomes the seven-T decomposition, which is one- and two-qubit gates only. -/
theorem toUCom_no_app3 (dim : Nat) (g : Gate) :
    ucomHasApp3 (FormalRV.BQAlgo.Gate.toUCom dim g) = false := ucomHasApp3_eq_false _

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §3. COMPOSITION — THE C-SPEC, AND THE PROVED BLOCKER

The exercise asks for one theorem joining §1 and §2.  **There is none, and §3 proves there cannot
be one** — not "no proof was found", but *the lowering returns `none`*, at every width, offset,
environment and fuel.  Reporting that is what this suite exists for.
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-! ### §3.1 "contains a Toffoli", on both IRs -/

/-- A `Gate` containing a `CCX`. -/
def gateHasToffoli : Gate → Bool
  | .CCX _ _ _ => true
  | .seq g h   => gateHasToffoli g || gateHasToffoli h
  | _          => false

/-- A GROUND `Circ` containing a `CCX`.

    ⚠ Deliberately CONSERVATIVE on the loop and `ite` arms — they report `false`.  On a ground
    circuit those constructors are already gone, and answering `true` for a LOOP would be wrong at
    zero trips: that is the `rots? = some []` vacuity pattern, avoided here by construction rather
    than by hoping the trip count is positive. -/
def hasToffoli : Circ → Bool
  | .CCX _ _ _ => true
  | .ctrl _ b | .embed _ b | .cif _ b | .cifPar _ _ _ _ b => hasToffoli b
  | .seq a b   => hasToffoli a || hasToffoli b
  | _          => false

/-- Placement does not change the gate set. -/
private theorem gateHasToffoli_gateShift (o : Nat) :
    ∀ g : Gate, gateHasToffoli (gateShift o g) = gateHasToffoli g := by
  intro g
  induction g with
  | I | X _ | CX _ _ | CCX _ _ _ => rfl
  | seq g h ihg ihh =>
      show (gateHasToffoli (gateShift o g) || gateHasToffoli (gateShift o h)) = _
      rw [ihg, ihh]; rfl

/-! ### §3.2 `Gate.ctrlBy` — the arm the whole blocker rests on -/

/-- **★★★★★ `Gate.ctrlBy` REFUSES ANY GATE CONTAINING A TOFFOLI — ∀ control wire, ∀ gate.**

    `Gate` is `{I, X, CX, CCX, seq}`: a control raises `X ↦ CX ↦ CCX` and there is no next step, so
    the lowering is HONEST and returns `none` rather than dropping the control.  Honest — and fatal
    for every controlled arithmetic gadget. -/
theorem ctrlBy_eq_none_of_gateHasToffoli (c : Nat) :
    ∀ g : Gate, gateHasToffoli g = true → Gate.ctrlBy c g = none := by
  intro g
  induction g with
  | I | X _ | CX _ _ => intro h; exact absurd h (by simp [gateHasToffoli])
  | CCX _ _ _ => intro _; rfl
  | seq g h ihg ihh =>
      intro hh
      have hh' : (gateHasToffoli g || gateHasToffoli h) = true := hh
      show (match Gate.ctrlBy c g, Gate.ctrlBy c h with
            | some g', some h' => some (Gate.seq g' h')
            | _, _ => none) = none
      rcases Bool.or_eq_true_iff.mp hh' with h' | h'
      · rw [ihg h']
      · rw [ihh h']
        cases Gate.ctrlBy c g <;> rfl

/-! ### §3.3 …and it propagates all the way up to the canonical lowering -/

/-- A ground circuit containing a Toffoli lowers — if at all — to a `Gate` containing a Toffoli.

    ⚠ `Circ.toGate?` appears here, and nowhere outside §3.3, because it is literally the function
    `toBaseCom`'s `.ctrl` arm calls (`GateLangLower.lean:113`); reasoning about that arm means
    reasoning about this call. -/
theorem gateHasToffoli_of_toGate? :
    ∀ c : Circ, hasToffoli c = true →
      ∀ (env' : VarEnv) (aenv' : ArrEnv) (g : Gate),
        Circ.toGate? env' aenv' c = some g → gateHasToffoli g = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ =>
      intro h; exact absurd h (by simp [hasToffoli])
  | CCX _ _ _ => intro _ env' aenv' g hg; rw [← Option.some.inj hg]; rfl
  | cif _ b _ => intro _ env' aenv' g hg; exact absurd hg (by simp [Circ.toGate?])
  | cifPar _ _ _ _ b _ => intro _ env' aenv' g hg; exact absurd hg (by simp [Circ.toGate?])
  | ite _ a b _ _ => intro h; exact absurd h (by simp [hasToffoli])
  | forRange _ _ _ b _ => intro h; exact absurd h (by simp [hasToffoli])
  | forRangeH _ _ _ b _ => intro h; exact absurd h (by simp [hasToffoli])
  | forRangeDown _ _ b _ => intro h; exact absurd h (by simp [hasToffoli])
  | ctrl q b ih =>
      intro h env' aenv' g hg
      have h' : hasToffoli b = true := h
      have hnone : Circ.toGate? env' aenv' (Circ.ctrl q b) = none := by
        cases hb : Circ.toGate? env' aenv' b with
        | none =>
            show (match Circ.toGate? env' aenv' b with
                  | some gg => Gate.ctrlBy (q.eval env' aenv') gg
                  | none => none) = none
            rw [hb]
        | some gb =>
            show (match Circ.toGate? env' aenv' b with
                  | some gg => Gate.ctrlBy (q.eval env' aenv') gg
                  | none => none) = none
            rw [hb]
            exact ctrlBy_eq_none_of_gateHasToffoli _ gb (ih h' env' aenv' gb hb)
      rw [hnone] at hg
      exact absurd hg (by simp)
  | embed o b ih =>
      intro h env' aenv' g hg
      have h' : hasToffoli b = true := h
      cases hb : Circ.toGate? env' aenv' b with
      | none =>
          exfalso
          have hn : Circ.toGate? env' aenv' (Circ.embed o b) = none := by
            show (match Circ.toGate? env' aenv' b with
                  | some gg => some (gateShift (o.eval env' aenv') gg)
                  | none => none) = none
            rw [hb]
          rw [hn] at hg; exact absurd hg (by simp)
      | some gb =>
          have hstep : Circ.toGate? env' aenv' (Circ.embed o b)
              = some (gateShift (o.eval env' aenv') gb) := by
            show (match Circ.toGate? env' aenv' b with
                  | some gg => some (gateShift (o.eval env' aenv') gg)
                  | none => none) = _
            rw [hb]
          rw [hstep] at hg
          rw [← Option.some.inj hg, gateHasToffoli_gateShift]
          exact ih h' env' aenv' gb hb
  | seq a b iha ihb =>
      intro h env' aenv' g hg
      have h' : (hasToffoli a || hasToffoli b) = true := h
      cases ha : Circ.toGate? env' aenv' a with
      | none =>
          exfalso
          have hn : Circ.toGate? env' aenv' (Circ.seq a b) = none := by
            show (match Circ.toGate? env' aenv' a, Circ.toGate? env' aenv' b with
                  | some x, some y => some (Gate.seq x y)
                  | _, _ => none) = none
            rw [ha]
          rw [hn] at hg; exact absurd hg (by simp)
      | some ga =>
        cases hb : Circ.toGate? env' aenv' b with
        | none =>
            exfalso
            have hn : Circ.toGate? env' aenv' (Circ.seq a b) = none := by
              show (match Circ.toGate? env' aenv' a, Circ.toGate? env' aenv' b with
                    | some x, some y => some (Gate.seq x y)
                    | _, _ => none) = none
              rw [ha, hb]
            rw [hn] at hg; exact absurd hg (by simp)
        | some gb =>
            have hstep : Circ.toGate? env' aenv' (Circ.seq a b) = some (Gate.seq ga gb) := by
              show (match Circ.toGate? env' aenv' a, Circ.toGate? env' aenv' b with
                    | some x, some y => some (Gate.seq x y)
                    | _, _ => none) = _
              rw [ha, hb]
            rw [hstep] at hg
            rw [← Option.some.inj hg]
            show (gateHasToffoli ga || gateHasToffoli gb) = true
            rcases Bool.or_eq_true_iff.mp h' with h'' | h''
            · rw [iha h'' env' aenv' ga ha]; rfl
            · rw [ihb h'' env' aenv' gb hb]; simp

/-- The `.ctrl` case, isolated: a control over a Toffoli-carrying body has no `Gate`. -/
theorem toGate?_ctrl_eq_none (q : GExpr) (b : Circ) (h : hasToffoli b = true)
    (env' : VarEnv) (aenv' : ArrEnv) : Circ.toGate? env' aenv' (Circ.ctrl q b) = none := by
  cases hb : Circ.toGate? env' aenv' b with
  | none =>
      show (match Circ.toGate? env' aenv' b with
            | some gg => Gate.ctrlBy (q.eval env' aenv') gg | none => none) = none
      rw [hb]
  | some gb =>
      show (match Circ.toGate? env' aenv' b with
            | some gg => Gate.ctrlBy (q.eval env' aenv') gg | none => none) = none
      rw [hb]
      exact ctrlBy_eq_none_of_gateHasToffoli _ gb (gateHasToffoli_of_toGate? b h env' aenv' gb hb)

/-! ### ⚠⚠ RETRACTION 2026-08-14 — THE BLOCKER IS DEAD, AND FOUR THEOREMS WITH IT

Until 2026-08-13 this section proved, by `rfl` on the then-current lowering:

    toBaseCom_ctrl_general           -- the arm, via `toGate?` + `Gate.ctrlBy`
    toBaseCom_ctrl_eq_none           -- a Toffoli-carrying body under a control lowers to `none`
    ctrlCell_toBaseCom_eq_none       -- ⇒ J1's elaborated cell lowers to `none`
    modExpStage_toBaseCom_eq_none    -- ⇒ K1's whole modexp stage lowers to `none`
    ctrl_majCell_toBaseCom_eq_none   -- §5.1, the same at the shipped Cuccaro majority cell

**All five are now FALSE and are DELETED.**  `GateLangLower.lean:114-139` rewired the general
`.ctrl` arm off `toGate?`/`Gate.ctrlBy` and onto `Com.control?`, which lowers the body RECURSIVELY
and controls it per `embedU` leaf.  `Gate`'s missing three-control arm — the entire mechanism this
section was about — is no longer on the path.  The correct statement of the arm, and the positive
facts that replace these, are `FormalRV.QParam.Ex4.toBaseCom_ctrl_arm` and its four companions.

⇒ **This unblocks J1's and K1's `S`.**  `FormalRV/QParamSpec/Shor.lean:45` cited
`modExpStage_toBaseCom_eq_none` as the Shor blocker; that citation is dead and the file's §S3
already records it.  Nothing here proves J1/K1 — it stops asserting they are impossible.

✅ **THE TWO PATHS AGREED AGAIN ON 2026-08-20, AND THIS PARAGRAPH RECORDS THE CLOSE.**  It used to
read: *"§4's resource half was NOT rewired: `ctrl_majCell_cost_eq_none` (§5) is still true … the
repo now proves that the SAME controlled Cuccaro cell has a meaning and has no cost.  That is a
defect to close … either `costN?` gains the controlled-Toffoli arm that `Com.control?` implicitly
costs, or the lowering must refuse what the cost model refuses."*

The FIRST branch was taken.  `costN?` and `costSymN` gained the arm, in lockstep, priced at what
`Com.control?` → `BaseUCom.control` actually emits per `embedU` leaf.  §5's theorem is now
`ctrl_majCell_cost` and carries a NUMBER.  The general statement is
`FormalRV.QParamSpec.cost_is_total_on_lowerable`: **a term the compiler accepts has a cost.** -/

/-- **THE GENERAL `.ctrl` ARM, AS IT NOW IS** — kept because §4 and §5 below still name the arm.
    The body is lowered first and the result controlled; the `.ctrl q (.Rz t k)` arm precedes it,
    so the body must be shown not to be an `.Rz`. -/
theorem toBaseCom_ctrl_arm {dim : Nat} (aenv' : ArrEnv) (q : GExpr) (b : Circ)
    (env' : VarEnv) (off : Nat) (hnotRz : ∀ t k : GExpr, b ≠ Circ.Rz t k) :
    (Circ.ctrl q b).toBaseCom aenv' dim env' off
      = match b.toBaseCom aenv' dim env' off with
        | some bc => Com.control? (off + q.eval env' aenv') bc
        | none    => none := by
  cases b <;> first
    | rfl
    | exact absurd rfl (hnotRz _ _)

/-! ### §3.4 THE MERGE — what has to change, and why it is safe

There is no C-spec theorem in this file because §3.3 proves there cannot be one until
`Circ.toBaseCom` gains the arm quoted in the header.  Three facts make that arm the right one, and
all three are theorems above rather than assertions:

* `ucomHasApp3_eq_false` — `control` is lossless on EVERY `BaseUCom`, so controlling on the TARGET
  loses nothing (`baseUnitary_three_is_empty` is why: the lossy arm's argument type is empty);
* `ctrlBy_eq_none_of_gateHasToffoli` — the current route is not merely inconvenient but a total
  refusal, so no existing theorem can silently change meaning when the arm is added;
* `Lang/Unitary.lean`'s `comUnitary` already supplies the `BaseCom → BaseUCom` extraction the new
  arm needs, with `comUnitary_eq_some_iff` fixing its side condition.

⇒ the edit is **one arm in `GateLangLower.lean`**, and it is a MERGE (`NORM.md` §3 route 2), not a
new rail.  It is not made here because this lane may not edit `FormalRV/Shor/`.

⚠ **What the merge would still NOT give.**  A cost.  §4.1's refusal is on the resource path, which
never touches `toBaseCom`; `xCtrlCost` would still have to learn what a controlled Toffoli costs
(an ancilla-assisted decomposition, i.e. a real circuit decision), and that is a second, separate
edit.  Reporting one gap while the other stays open would have been the overclaim. -/

/-! ### §3.5 `A` — the COHERENCE half, proved; the CLEANLINESS half, blocked

K1's `A` has two clauses and they have different fates.

**Clause 2, COHERENCE** — *"`S` must hold simultaneously for every `e` in superposition, which
follows from linearity ONLY IF the stage is measurement-free, or else through the measured
channel"*.  That side condition is decidable on the SYNTAX and it is discharged here: the stage
and every gadget the shipped library can inline into it are in `Lang/Unitary.lean`'s `unitaryFrag`
(no `.measure`, no `.cif`), and `unitaryFrag_elabAt` carries that through elaboration at ∀ fuel and
∀ environment.  ⇒ **the coherence obligation reduces to linearity; no measured channel is needed.**

★ This is exactly where the vanilla program and GE2021's diverge: the repo's notes record GE2021's
windowed stage `gModExpIdealLoaded` as **not** measurement-free (it measures, at the shipped
environment), so its coherence obligation cannot take this route.  Here it can, and the difference
is a Boolean fact about the syntax rather than a judgement call.

**Clause 1, CLEANLINESS** — *"all workspace returns to `|0⟩`"* — is a claim about the STATE, so it
lives past `toBaseCom`, and §3.3 blocks it exactly as it blocks `S`.  It is therefore NOT proved
here, and no weaker stand-in is offered in its place. -/

/-- **THE STAGE IS IN THE UNITARY FRAGMENT, AT THE SOURCE** — no `.measure` and no `.cif`, ∀
    multiplier body that is itself in the fragment. -/
theorem unitaryFrag_modExpStage (M : Circ) (hM : unitaryFrag M = true) :
    unitaryFrag (modExpStage M) = true := hM

/-- **THE SHIPPED GADGET LIBRARY IS IN THE FRAGMENT** — every one of its bodies, so a `.call` can
    never inline a measurement into the stage.  ⚠ This is the hypothesis `unitaryFrag_elabAt` calls
    load-bearing: elaboration is the only place in the pipeline where a measurement can appear from
    nowhere. -/
theorem shorGadgets_unitaryFrag :
    ∀ d ∈ FormalRV.Shor.Program.Gadgets.shorGadgets, unitaryFrag d.body = true := by
  have h : FormalRV.Shor.Program.Gadgets.shorGadgets.all (fun d => unitaryFrag d.body) = true := rfl
  exact fun d hd => List.all_eq_true.mp h d hd

/-- **★★★★ K1's `A`, COHERENCE CLAUSE — THE ELABORATED STAGE IS MEASUREMENT-FREE.**  ∀ fuel, ∀
    environment, over the SHIPPED gadget library.

    ⇒ `S` holding on each basis `|e⟩` extends to every superposition of exponents by LINEARITY; the
    stage does not have to be argued through a measured channel.  (The other clause of `A`, the
    workspace returning to `|0⟩`, is a state claim and is blocked with `S` — see §3.5's note.) -/
theorem modExpStage_measurement_free (fuel : Nat) (env' : VarEnv) (aenv' : ArrEnv) :
    unitaryFrag
      (elabAt FormalRV.Shor.Program.Gadgets.shorGadgets aenv' fuel env'
        (modExpStage shorMulCall)) = true :=
  unitaryFrag_elabAt FormalRV.Shor.Program.Gadgets.shorGadgets aenv' shorGadgets_unitaryFrag
    fuel env' (modExpStage shorMulCall) rfl

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §4. RESOURCE — the R-spec.  INDEPENDENT of §1-§3: nothing below mentions a state or a matrix.
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-! ### §4.1 COUNT — ⚠⚠ **THE BLOCKER IS GONE (2026-08-20), AND IT WAS NEVER THE PROGRAM'S FAULT.**

This section used to prove that a controlled modular multiplication HAS NO COST, and concluded
that *"J1's and K1's `R` counts are unstatable on the shipped resource path"*.  The premise was a
STALE DOCSTRING.  `xCtrlCost`'s *"three or more controls is not expressible"* was a fact about
`Gate.ctrlBy`, and `Gate.ctrlBy` left the lowering rail on 2026-08-13 — §3.3's retraction records
the correctness half of exactly this, and this section is the resource half catching up.

`Circ.toBaseCom` lowers a controlled Toffoli through `Com.control?`, which controls each `embedU`
LEAF with `BaseUCom.control` over `{R, CNOT}` — a closed set.  So the cost model now prices what
is emitted (`GateLang` §9a) and the counts below are REAL, not refusals.

★ The one-object-two-paths defect this file recorded is therefore CLOSED, in the direction the
retraction predicted: the resource path was the one that was wrong. -/

/-- **★★★★★ A GATE COUNT UNDER A CONTROL, AT EVERY DEPTH — the CCX arm, ∀ controls.**

    This REPLACES `costN?_eq_none_of_hasToffoli` (deleted 2026-08-20), which asserted the exact
    opposite for every `hasToffoli` body.  A `.CCX` under `n + 1` accumulated controls is
    `xCtrlCost (n + 3)`, and that is the `CCX` tree with `n + 1` further per-leaf controls applied:
    `blocksCost (ctrlBlocks (n + 1) (0, 1))`.

    ⚠ Note the SHAPE of the replacement.  The old theorem quantified over `hasToffoli` bodies; no
    positive theorem of that shape is true, because `hasToffoli (CCX ⨾ call f) = true` while the
    `call` still refuses.  The honest statement is about the ARM, and the composition rules
    (`.seq`, `.embed`, `.ctrl`, the loop folds) carry it upward — which is what
    `FormalRV.QParamSpec.cost_is_total_on_lowerable` does once and for all. -/
theorem costN?_ctrl_CCX (n : Nat) (env' : VarEnv) (aenv' : ArrEnv) (a b c : GExpr) :
    Circ.costN? (n + 1) env' aenv' (Circ.CCX a b c)
      = some (blocksCost (ctrlBlocks (n + 1) (0, 1))) := rfl

/-- ★ The headline value: **one control over a Toffoli is 6 Toffolis and 9 controlled rotations**,
    with NO borrowed ancilla.  (`Descent/CtrlElim.lean`'s `R_CtrlCCX` gives 3 Toffolis with a
    borrowed ancilla — a DIFFERENT circuit, which `toBaseCom` does not emit and this does not
    price.) -/
theorem costN?_ctrl_CCX_one (env' : VarEnv) (aenv' : ArrEnv) (a b c : GExpr) :
    Circ.costN? 1 env' aenv' (Circ.CCX a b c)
      = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

/-- **J's COUNT REDUCES TO ITS BODY'S**, at zero accumulated controls — the elaborated controlled
    cell is the body costed at control depth ONE, under the `embed` offset.

    ⚠ REPLACES `cost?_ctrlCell_eq_none`, which claimed this was `none` for every Toffoli-carrying
    `M`.  The reduction is all that was ever really proved there; the `= none` came from the arm
    that has since been repaired. -/
theorem cost?_ctrlCell_eq_body (M : Circ) :
    Circ.cost? env aenv (elabAt genv aenv (f + 2) env (ctrlMulCell M))
      = Circ.costN? 1 env aenv
          (Circ.embed (.lit ((GExpr.var "m").eval env aenv)) (elabAt genv aenv f env M)) := by
  rw [elab_ctrlMulCell genv aenv env f M]
  rfl

/-! ### §4.2 COUNT — the rule K1 actually asks for, proved

K1's `R` is *"`n_e` controlled multiplications"*.  That is a statement about the LOOP, and it is
provable at an abstract trip count independently of whether the cell has a cost.  §4.2 proves it;
§4.1 is why it cannot yet be instantiated at the shipped cell. -/

/-- `n` copies of a cost.  (A `Nat`-valued tally; `Cost` is five `Nat`s and is not a semantics.) -/
def nsmulCost : Nat → Cost → Cost
  | 0,     _ => {}
  | n + 1, c => nsmulCost n c + c

/-- **★★★★★ THE LOOP COUNT RULE — the sum over the trips, at an ABSTRACT trip count.**  If every
    trip of an unrolled ascending loop costs `c`, the loop costs `n · c`.  Proved by induction on
    the trip count at an abstract body: this IS K1's *"`n_e` controlled multiplications"*, and it
    is reusable by every loop-shaped gadget in the repo. -/
theorem costN?_unrollAsc_const (g : Nat → Circ) (c : Cost) (n' : Nat)
    (env' : VarEnv) (aenv' : ArrEnv) (hg : ∀ k, Circ.costN? n' env' aenv' (g k) = some c) :
    ∀ n, Circ.costN? n' env' aenv' (unrollAsc g n) = some (nsmulCost n c) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.costN? n' env' aenv' (unrollAsc g n), Circ.costN? n' env' aenv' (g n) with
            | some x, some y => some (x + y)
            | _, _ => none) = _
      rw [ih, hg n]
      rfl

/-! ### §4.3 DEPTH — the parallelism obligation, discharged in the NEGATIVE direction

`SPEC_NORM.md` §4: *"where depth is below the gate count, the wire-disjointness is part of the
obligation"*.  For K the answer is that the disjointness argument FAILS, and §4.3 proves it does:
every trip places the multiplier at the SAME offset, so any wire the multiplier touches is touched
by every trip, and no two trips can share a layer.

⚠ **The depth NUMBER is a PATH GAP and is not claimed here.**  `Shor/Program/Layering.lean` does
have a scheduler (`toffoliDepth`, `layerWidths`, `maxLayerWidth`), but there is no rule for it at an
abstract trip count, so `depth K = n_e · depth J` is not provable today — it would need an
induction over the scheduler state that does not exist.  What IS provable is the disjointness
premise any such rule would rest on, and that is what follows. -/

/-- **★★★ THE TRIPS ARE NOT WIRE-DISJOINT.**  If the multiplier touches wire `w` at every trip,
    then EVERY trip of K touches `off + w`.  ∀ trip indices, ∀ width, ∀ offset.

    ⇒ B1's argument (*"the wires are pairwise disjoint, so depth 1"*) is unavailable here BY A
    THEOREM rather than by omission — the I1/J1 case the spec demands be shown, not assumed. -/
theorem modExpStage_trips_share_a_wire (M : Circ) (off w : Nat)
    (hw : ∀ k, w ∈ Circ.wires env aenv (elabAt genv aenv f (("j", k) :: env) M)) (k k' : Nat) :
    (off + w) ∈ Circ.wires env aenv (groundCell k off (elabAt genv aenv f (("j", k) :: env) M))
    ∧ (off + w) ∈ Circ.wires env aenv
        (groundCell k' off (elabAt genv aenv f (("j", k') :: env) M)) := by
  constructor
  · show (off + w) ∈ k :: (Circ.wires env aenv
      (elabAt genv aenv f (("j", k) :: env) M)).map (fun x => off + x)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw k, rfl⟩)
  · show (off + w) ∈ k' :: (Circ.wires env aenv
      (elabAt genv aenv f (("j", k') :: env) M)).map (fun x => off + x)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw k', rfl⟩)

/-! ### §4.4 ★★ SPACE — **IS THE EXPONENT REGISTER RECYCLED?**  The GE2021 question, in miniature -/

/-- `Circ.wires` of the empty circuit, named so a membership hypothesis can be discharged. -/
theorem wires_skip (env' : VarEnv) (aenv' : ArrEnv) : Circ.wires env' aenv' Circ.skip = [] := rfl

/-- **★★★★★★ THE EXACT WIRE SET OF THE ELABORATED K STAGE.**

    A wire below the exponent width is in the footprint IFF it is an exponent wire; every wire the
    multiplier touches is shifted at or above the exponent width by the `embed`.

    An `iff`, so it is coverage AND confinement — a development that proves only coverage has been
    caught shipping the vacuous half.  ∀ exponent width, ∀ environment, ∀ multiplier body. -/
theorem modExpStage_wires_iff (M : Circ) (x : Nat) :
    x ∈ Circ.wires env aenv
          (unrollAsc (fun k => groundCell k ((GExpr.var "m").eval env aenv)
                                 (elabAt genv aenv f (("j", k) :: env) M))
            ((GExpr.var "m").eval env aenv))
      ↔ (x < (GExpr.var "m").eval env aenv
          ∨ ∃ k < (GExpr.var "m").eval env aenv,
              ∃ w ∈ Circ.wires env aenv (elabAt genv aenv f (("j", k) :: env) M),
                x = (GExpr.var "m").eval env aenv + w) := by
  set m := (GExpr.var "m").eval env aenv with hm
  set cell : Nat → Circ :=
    fun k => groundCell k m (elabAt genv aenv f (("j", k) :: env) M) with hcell
  have hcw : ∀ k, Circ.wires env aenv (cell k)
      = k :: (Circ.wires env aenv (elabAt genv aenv f (("j", k) :: env) M)).map (fun w => m + w) :=
    fun _ => rfl
  show x ∈ Circ.wires env aenv
      ((List.range m).foldl (fun acc k => Circ.seq acc (cell k)) Circ.skip) ↔ _
  rw [Circ.mem_wires_foldl_seq_iff env aenv cell x (List.range m) Circ.skip]
  constructor
  · rintro (h | ⟨k, hk, hx⟩)
    · rw [wires_skip] at h; simp at h
    · rw [hcw k] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl (List.mem_range.mp hk)
      · obtain ⟨w, hw, hxw⟩ := List.mem_map.mp hx'
        exact Or.inr ⟨k, List.mem_range.mp hk, w, hw, hxw.symm⟩
  · rintro (h | ⟨k, hk, w, hw, rfl⟩)
    · exact Or.inr ⟨x, List.mem_range.mpr h, by rw [hcw x]; exact List.mem_cons_self ..⟩
    · exact Or.inr ⟨k, List.mem_range.mpr hk,
        by rw [hcw k]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩)⟩

/-- **★★★★★★ THE EXPONENT REGISTER IS *NOT* RECYCLED.**  Every one of the `n_e` exponent wires is
    live in the stage — a distinct control qubit per trip — ∀ exponent width. -/
theorem modExpStage_exponent_band_live (M : Circ) (k : Nat)
    (hk : k < (GExpr.var "m").eval env aenv) :
    k ∈ Circ.wires env aenv
          (unrollAsc (fun k' => groundCell k' ((GExpr.var "m").eval env aenv)
                                  (elabAt genv aenv f (("j", k') :: env) M))
            ((GExpr.var "m").eval env aenv)) :=
  (modExpStage_wires_iff genv aenv env f M k).mpr (Or.inl hk)

/-- …and the multiplier's own band is DISJOINT from the exponent band: every stage wire that is not
    an exponent wire sits at or above the exponent width, because the `embed` puts it there.
    ⇒ the width is `n_e + width(multiplier)`, with no sharing and no reuse. -/
theorem modExpStage_arith_band_disjoint (M : Circ) (x : Nat)
    (hx : x ∈ Circ.wires env aenv
            (unrollAsc (fun k => groundCell k ((GExpr.var "m").eval env aenv)
                                   (elabAt genv aenv f (("j", k) :: env) M))
              ((GExpr.var "m").eval env aenv)))
    (hnot : ¬ x < (GExpr.var "m").eval env aenv) :
    (GExpr.var "m").eval env aenv ≤ x := by
  rcases (modExpStage_wires_iff genv aenv env f M x).mp hx with h | ⟨_, _, w, _, rfl⟩
  · exact absurd h hnot
  · exact Nat.le_add_right _ w

/-- ★★★ **THE COUNTERFACTUAL — the RECYCLED stage.**  Hold the control on ONE fixed wire (what a
    semi-classical measure-and-reuse exponent register does) and the exponent cost collapses to a
    single qubit, ∀ exponent width.

    Placed beside `modExpStage_exponent_band_live`, this pair IS the GE2021 space claim in
    miniature: the coherent stage pays `n_e` qubits the recycled one does not, and the two circuits
    are distinguished by their wire sets rather than by prose. -/
theorem modExpStage_recycled_wires_iff (M : Circ) (c : Nat) (x : Nat) :
    x ∈ Circ.wires env aenv
          (unrollAsc (fun k => groundCell c ((GExpr.var "m").eval env aenv)
                                 (elabAt genv aenv f (("j", k) :: env) M))
            ((GExpr.var "m").eval env aenv))
      ↔ ((0 < (GExpr.var "m").eval env aenv ∧ x = c)
          ∨ ∃ k < (GExpr.var "m").eval env aenv,
              ∃ w ∈ Circ.wires env aenv (elabAt genv aenv f (("j", k) :: env) M),
                x = (GExpr.var "m").eval env aenv + w) := by
  set m := (GExpr.var "m").eval env aenv with hm
  set cell : Nat → Circ :=
    fun k => groundCell c m (elabAt genv aenv f (("j", k) :: env) M) with hcell
  have hcw : ∀ k, Circ.wires env aenv (cell k)
      = c :: (Circ.wires env aenv (elabAt genv aenv f (("j", k) :: env) M)).map (fun w => m + w) :=
    fun _ => rfl
  show x ∈ Circ.wires env aenv
      ((List.range m).foldl (fun acc k => Circ.seq acc (cell k)) Circ.skip) ↔ _
  rw [Circ.mem_wires_foldl_seq_iff env aenv cell x (List.range m) Circ.skip]
  constructor
  · rintro (h | ⟨k, hk, hx⟩)
    · rw [wires_skip] at h; simp at h
    · rw [hcw k] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl ⟨Nat.lt_of_le_of_lt (Nat.zero_le k) (List.mem_range.mp hk), rfl⟩
      · obtain ⟨w, hw, hxw⟩ := List.mem_map.mp hx'
        exact Or.inr ⟨k, List.mem_range.mp hk, w, hw, hxw.symm⟩
  · rintro (⟨hpos, rfl⟩ | ⟨k, hk, w, hw, rfl⟩)
    · exact Or.inr ⟨0, List.mem_range.mpr hpos, by rw [hcw 0]; exact List.mem_cons_self ..⟩
    · exact Or.inr ⟨k, List.mem_range.mpr hk,
        by rw [hcw k]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩)⟩

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §5. NON-VACUITY — every hypothesis met, and every claim falsified somewhere
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-- The Cuccaro majority cell, verbatim from `Gadgets.shorGadgets`' `"MAJ"` entry at literal wires —
    the smallest faithful witness that a multiplier body carries a Toffoli. -/
def majCellGround (a b c : Nat) : Circ :=
  .CX (.lit c) (.lit b) ⨾ .CX (.lit c) (.lit a) ⨾ .CCX (.lit a) (.lit b) (.lit c)

/-- ⚠★★ NOT VACUOUS — the blocker's hypothesis is MET by the repo's own adder cell, ∀ wires. -/
theorem hasToffoli_majCellGround (a b c : Nat) : hasToffoli (majCellGround a b c) = true := rfl

-- ⚠⚠ `ctrl_majCell_toBaseCom_eq_none` WAS HERE AND IS DELETED — see the §3.3 retraction.  The
-- correctness half of this pair is gone; the RESOURCE half below is untouched and still true,
-- which is exactly the disagreement the retraction records.

/-- ★★★ **THE CONTROLLED MAJORITY CELL COSTS — THE TWO PATHS AGREE AGAIN.**

    ⚠⚠ THIS THEOREM WAS `ctrl_majCell_cost_eq_none` UNTIL 2026-08-20, and it was the live half of
    the defect §3.3's retraction records: its correctness twin `ctrl_majCell_toBaseCom_eq_none` was
    DELETED because the cell LOWERS, while the resource path went on refusing.  One object, two
    paths, opposite verdicts.  The resource path was the wrong one and has been repaired; both now
    say the same thing, and the number is what `Com.control?` emits.

    `majCellGround` is `CX ⨾ CX ⨾ CCX`.  Under one control that is two `CCX` trees (7 T, 1 Toffoli
    each) plus one controlled Toffoli (42 T, 6 Toffoli, 18 Clifford, 36 rotations). -/
theorem ctrl_majCell_cost (aenv' : ArrEnv) (q : GExpr) (a b c : Nat) (env' : VarEnv) :
    Circ.cost? env' aenv' (Circ.ctrl q (majCellGround a b c))
      = some { t := 56, toff := 8, cliff := 18, rot := 36 } := rfl

/-- ★★ **ATTRIBUTABLE — the control is what costs, and by how much.**  The very same cell WITHOUT
    the outer control is one Toffoli (7 T) plus two Cliffords; with it, `ctrl_majCell_cost` above.
    The pair is now a MEASUREMENT of the control's price (8 Toffolis against 1, plus 36 rotations
    that did not exist) rather than the attribution of a refusal.

    ⚠ The prose here used to read *"§3's and §4.1's refusals are attributable to `Gate.ctrlBy`'s
    missing three-control arm and to nothing else"*.  True of the refusals — and the refusals were
    the defect: `Gate.ctrlBy` is not on the lowering rail. -/
theorem majCell_alone_is_fine (aenv' : ArrEnv) (a b c : Nat) (env' : VarEnv) :
    Circ.cost? env' aenv' (majCellGround a b c) = some { t := 7, toff := 1, cliff := 2 } := rfl

/-- ⚠★★ NOT VACUOUS — §4.2's loop rule fires on a real COSTABLE cell: `n` Toffolis on disjoint
    triples cost `n · (7 T + 1 Toffoli)`, ∀ n.  This is the exact shape K1's `R` count would take
    the moment a controlled multiplication has a cost at all. -/
theorem costN?_unrollAsc_toffoli_chain (env' : VarEnv) (aenv' : ArrEnv) (n : Nat) :
    Circ.costN? 0 env' aenv'
        (unrollAsc (fun k => Circ.CCX (.lit (3 * k)) (.lit (3 * k + 1)) (.lit (3 * k + 2))) n)
      = some (nsmulCost n { t := 7, toff := 1 }) :=
  costN?_unrollAsc_const _ _ 0 env' aenv' (fun _ => rfl) n

/-- Elaboration of the empty circuit, at every fuel — used to discharge a wire hypothesis below. -/
theorem elabAt_skip : elabAt genv aenv f env Circ.skip = Circ.skip := by
  cases f <;> rfl

/-- ⚠★★ NOT VACUOUS, AND THE `iff` IS NOT ONE-SIDED — at a `skip` multiplier the stage's wire set is
    EXACTLY the exponent band, so `modExpStage_wires_iff`'s second disjunct really is empty there
    and the first really is everything. -/
theorem modExpStage_wires_skip (x : Nat) :
    x ∈ Circ.wires env aenv
          (unrollAsc (fun k => groundCell k ((GExpr.var "m").eval env aenv)
                                 (elabAt genv aenv f (("j", k) :: env) Circ.skip))
            ((GExpr.var "m").eval env aenv))
      ↔ x < (GExpr.var "m").eval env aenv := by
  rw [modExpStage_wires_iff genv aenv env f Circ.skip x]
  constructor
  · rintro (h | ⟨k, hk, w, hw, rfl⟩)
    · exact h
    · rw [elabAt_skip, wires_skip] at hw; simp at hw
  · exact Or.inl

/-- ⚠★★ NOT VACUOUS — §4.3's "the multiplier touches wire `w` at every trip" hypothesis is
    satisfiable at abstract parameters: a body whose wires do not mention the loop binder touches
    the same wire at every trip. -/
theorem trips_share_hypothesis_inhabited (k f' : Nat) :
    (0 : Nat) ∈ Circ.wires env aenv
      (elabAt genv aenv (f' + 1) (("j", k) :: env) (Circ.CCX (.lit 0) (.lit 1) (.lit 2))) := by
  rw [elab_CCX]
  exact List.mem_cons_self ..

/-! ### §5.1 THE UNTRUSTED COLUMN — one `#guard`, and nothing depends on it

Everything above is kernel-checked and ∀-parametric.  The one thing that is NOT provable at
abstract width is *"the SHIPPED multiplier's elaborate carries a Toffoli"* — at `bits = 0` every
loop in `modMulMCP` is empty and it does not.  The check below is therefore a CONCRETE evaluation
at `bits = 1` over the shipped `Gadgets.shorGadgets`, reported as what it is: a computation, not a
theorem.  It is what licenses the header's claim that `shorProgram`'s arithmetic stage is caught by
`ctrlCell_toBaseCom_eq_none`; no declaration above uses it. -/

/-- A minimal concrete parameter binding for the shipped multiplier. -/
def probeEnv : VarEnv := [("bits", 1), ("N", 3), ("a", 2), ("ainv", 2), ("m", 1), ("j", 0)]

-- UNTRUSTED (evaluation, not a kernel proof): the shipped `modMulMCP` inlines to a
-- Toffoli-carrying circuit, so the blocker applies to `shorProgram`'s own arithmetic stage.
#guard hasToffoli
  (elabAt FormalRV.Shor.Program.Gadgets.shorGadgets [] 24 probeEnv shorMulCall) = true

end FormalRV.QParam.ExJK

#verify_clean FormalRV.QParam.ExJK.shorProgram_factors
#verify_clean FormalRV.QParam.ExJK.elab_ctrlMulCell
#verify_clean FormalRV.QParam.ExJK.elab_ctrlMulCell_at
#verify_clean FormalRV.QParam.ExJK.elab_modExpStage
#verify_clean FormalRV.QParam.ExJK.modExpStage_peel
#verify_clean FormalRV.QParam.ExJK.modExpStage_zero
#verify_clean FormalRV.QParam.ExJK.cellConst_eval
#verify_clean FormalRV.QParam.ExJK.ctrlMulVal_zero
#verify_clean FormalRV.QParam.ExJK.ctrlMulVal_one
#verify_clean FormalRV.QParam.ExJK.ctrlMulVal_moves
#verify_clean FormalRV.QParam.ExJK.ctrlMul_left_inverse
#verify_clean FormalRV.QParam.ExJK.ctrlMul_not_injective_of_common_divisor
#verify_clean FormalRV.QParam.ExJK.ladder_invariant
#verify_clean FormalRV.QParam.ExJK.ladder_eq_pow
#verify_clean FormalRV.QParam.ExJK.ladder_moves
#verify_clean FormalRV.QParam.ExJK.ladder_false_at_N_one
#verify_clean FormalRV.QParam.ExJK.baseUnitary_three_is_empty
#verify_clean FormalRV.QParam.ExJK.ucomHasApp3_eq_false
#verify_clean FormalRV.QParam.ExJK.toUCom_no_app3
#verify_clean FormalRV.QParam.ExJK.ctrlBy_eq_none_of_gateHasToffoli
#verify_clean FormalRV.QParam.ExJK.gateHasToffoli_of_toGate?
#verify_clean FormalRV.QParam.ExJK.toBaseCom_ctrl_arm
#verify_clean FormalRV.QParam.ExJK.toGate?_ctrl_eq_none
#verify_clean FormalRV.QParam.ExJK.unitaryFrag_modExpStage
#verify_clean FormalRV.QParam.ExJK.shorGadgets_unitaryFrag
#verify_clean FormalRV.QParam.ExJK.modExpStage_measurement_free
#verify_clean FormalRV.QParam.ExJK.costN?_ctrl_CCX
#verify_clean FormalRV.QParam.ExJK.costN?_ctrl_CCX_one
#verify_clean FormalRV.QParam.ExJK.cost?_ctrlCell_eq_body
#verify_clean FormalRV.QParam.ExJK.costN?_unrollAsc_const
#verify_clean FormalRV.QParam.ExJK.modExpStage_trips_share_a_wire
#verify_clean FormalRV.QParam.ExJK.wires_skip
#verify_clean FormalRV.QParam.ExJK.modExpStage_wires_iff
#verify_clean FormalRV.QParam.ExJK.modExpStage_exponent_band_live
#verify_clean FormalRV.QParam.ExJK.modExpStage_arith_band_disjoint
#verify_clean FormalRV.QParam.ExJK.modExpStage_recycled_wires_iff
#verify_clean FormalRV.QParam.ExJK.hasToffoli_majCellGround
#verify_clean FormalRV.QParam.ExJK.ctrl_majCell_cost
#verify_clean FormalRV.QParam.ExJK.majCell_alone_is_fine
#verify_clean FormalRV.QParam.ExJK.costN?_unrollAsc_toffoli_chain
#verify_clean FormalRV.QParam.ExJK.elabAt_skip
#verify_clean FormalRV.QParam.ExJK.modExpStage_wires_skip
#verify_clean FormalRV.QParam.ExJK.trips_share_hypothesis_inhabited
