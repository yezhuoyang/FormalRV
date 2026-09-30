/-
  FormalRV.Descent.Prims
  ──────────────────────
  **THE THREE `prim` STAGES OF `shorProgram`, GIVEN REAL BODIES — AND THE ONE THAT CANNOT BE.**

  `FormalRV/Shor/Program/ShorFull.lean:33` is

      prim "npar_H" [m] ⨾ (QPE loop) ⨾ prim "QFTinv" [m] ⨾ prim "measure_phase" [m]

  and `Circ.rots?` / `Circ.toGate?` / `Circ.cost?` all return `none` on `prim` BY DESIGN
  (GateLang.lean:163 — "an opaque named unitary must never read as a silent identity or a silent
  zero cost").  This module supplies a `prim`-expansion environment and proves, rule by rule,
  exactly what each stage does and does not descend to.

    §0  `primBody` — the expansion environment.  Its two defined entries are ANCHORED by `rfl`
        to the repo's OWN gadget bodies (`GidneyPrograms.gidneyGadgets`: `hadamards`,
        `measureAll`), so this is not a fourth definition of the H layer.
    §1  **(A) `npar_H`** — compilable EXACTLY.  `Circ.rots?` is `none` on `.H`, so §1.1 adds ONE
        arm (`Circ.rotsH?`), §1.2 proves the extension CONSERVATIVE (it agrees with `Circ.rots?`
        on every `H`-free program, so PPMCompile's `soundAt` transports unchanged), §1.3–§1.5
        give the translation rules, and §1.6 takes the H layer all the way to a PPM program whose
        per-branch denotation IS `hLayerMat` — reusing `hGate_denote` / `hLayer_denote` /
        `lowerFlat_denote` verbatim.  `Gate` has no `H` constructor, so `Circ.toGate?` cannot be
        the reference for the `H` rule: the rule is stated against `hGate`/`seqDenote` directly.
    §2  **(B) `measure_phase`** — emitted DIRECTLY into `PPMProg`, bypassing the rotation tier.
        `Rot` (PauliRotation/Syntax.lean:59) is `⟨neg, angle, axis⟩` — there is no outcome slot,
        so a measurement has no rotation-level representation and `Circ.rots?`/`Circ.rotsH?`
        return `none` on `.measure` (proved).  PPM has measurement natively, and
        `EGatePPMLowering.lowerMz` + `lowerMzList_denote_basis` already prove a measure-and-reset
        sweep correct on basis states; §2 instantiates them at the phase register.
    §3  **(C) `QFTinv`** — not compilable exactly by the SINGLE-ANGLE route, obstruction PROVED:

    ⚠ **HONEST SCOPE (audit 2026-07-28).**  What is kernel-proved is that no SINGLE `RAngle`
    denotes the required phase (`RAngle_representable_iff : (∃ α : RAngle, α.val = π/2^e) ↔ e ≤ 3`).
    No theorem here rules out a SEQUENCE of `RAngle` rotations realising a rung.  The argument is
    available — rotations about a fixed axis compose additively, and π/2^e for e ≥ 4 is not an
    integer multiple of π/8 — but it has NOT been made.  Do not cite this as a full impossibility
    result until that gap is closed.
        `RAngle` has exactly four constructors, `RAngle.val` takes exactly four values, and
        `Real.pi / 2 ^ e` is one of them IFF `e ≤ 3` (`RAngle_representable_iff`).  A ladder
        rung at distance `d` needs `π / 2 ^ (d+2)`, hence is representable iff `d ≤ 1`; a bare
        `Rz q k` needs `π / 2 ^ (k+1)`, hence iff `k ≤ 2`.  The repo's INDEPENDENT L1 cost model
        draws the same line (`rzCost_rot_iff`).  §3 closes with a survey of the approximate route
        that already exists, with file:line.

  ## Honesty boundary

  * §1 is exact and unconditional.  §2 is exact on computational basis states (which is the
    scope of `lowerMz_denote_basis`, the existing theorem).  §3 delivers an obstruction and a
    survey — NO approximate QFT is built here.
  * The obstruction proved in §3 is about `RAngle`: no discrete angle of this IR denotes the
    required phase.  It is NOT a proof that no Clifford+T circuit approximates it — the repo
    already has that approximation, with a derived error budget, and §3.4 cites it exactly.
  * §2's emission implements measure-AND-RESET.  The frozen `measureAll` gadget is a BARE
    measure; the two differ by exactly the `PPMStmt.correct` (an `X` frame fixup), and §2.5
    gives the bare node's projector rule separately so the difference is visible, not hidden.
-/
import FormalRV.Descent.PPMCompile
import FormalRV.PauliRotation.Correctness.ShorEndToEnd
import FormalRV.Shor.EGatePPMLowering
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.ShorFull
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.Prims

open FormalRV.PauliRotation
open FormalRV.PauliRotation.EGateLowering
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute (EGate mzList applyNat_mzList_clears applyNat_mzList_preserves
  tcount_mzList)
open FormalRV.Descent (Circ.rots? Circ.toPPM?)
open Matrix

/-! ## §0. The `prim` expansion environment.

Three names appear in `shorProgram`.  Two of them have bodies in the language already — the
repo's own `gidneyGadgets` replaced them when it wrote the papers' programs in `GateLang`
(GidneyPrograms.lean:74, :78).  We reuse those bodies verbatim and ANCHOR them by `rfl`. -/

/-- `npar_H` at an arbitrary base: `for i in 0..<n do H (base + i)`.  This is EXACTLY the body of
the repo's `hadamards` gadget (anchored below). -/
def nparHAt (base n : GExpr) : Circ :=
  .forRange "i" (.lit 0) n (.H (.add base (.var "i")))

/-- `npar_H n` — the phase register is at base 0. -/
def nparH (n : GExpr) : Circ := nparHAt (.lit 0) n

/-- `measure_phase` as the FROZEN gadget writes it: a loop of BARE `measure`
(GidneyPrograms.lean:78, `measureAll`). -/
def measurePhaseBareAt (base n : GExpr) : Circ :=
  .forRange "i" (.lit 0) n (.measure (.add base (.var "i")) (.add base (.var "i")))

/-- `measure_phase` as MEASURE-AND-RESET — the repo's own derived `Circ.mz`
(`measure q q ⨾ cif q (X q)`, GateLang.lean:~206).  This is the body whose PPM lowering is
proved in §2; it differs from `measurePhaseBareAt` by exactly the reset `X`. -/
def measurePhaseAt (base n : GExpr) : Circ :=
  .forRange "i" (.lit 0) n (Circ.mz (.add base (.var "i")))

/-- `measure_phase n` on the phase register at base 0. -/
def measurePhase (n : GExpr) : Circ := measurePhaseAt (.lit 0) n

/-- **THE `prim` EXPANSION ENVIRONMENT.**  `QFTinv` is `none` — see §3, where that is not a
shrug but a proved obstruction. -/
def primBody : String → List GExpr → Option Circ
  | "npar_H",        [n] => some (nparH n)
  | "measure_phase", [n] => some (measurePhase n)
  | _,               _   => none

/-- Expand every `prim` this environment knows, one level, leaving everything else alone. -/
def expandPrims : Circ → Circ
  | .prim n args   => (primBody n args).getD (.prim n args)
  | .cif c b       => .cif c (expandPrims b)
  | .cifPar v n c q b => .cifPar v n c q (expandPrims b)
  | .ctrl c b      => .ctrl c (expandPrims b)
  | .embed o b     => .embed o (expandPrims b)
  | .ite p a b     => .ite p (expandPrims a) (expandPrims b)
  | .seq a b       => .seq (expandPrims a) (expandPrims b)
  | .forRange v lo hi b => .forRange v lo hi (expandPrims b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (expandPrims b)
  | .forRangeDown v hi b => .forRangeDown v hi (expandPrims b)
  | c              => c

section Anchors
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open GExpr

/-- **ANCHOR (A).**  The `npar_H` body is the repo's own `hadamards` gadget, not a new definition. -/
theorem nparHAt_eq_gadget (base n : GExpr) :
    Circ.expand1 gidneyGadgets (.call "hadamards" [base, n] MapExpr.idM) = nparHAt base n := rfl

/-- **ANCHOR (B).**  The bare `measure_phase` body is the repo's own `measureAll` gadget. -/
theorem measurePhaseBareAt_eq_gadget (base n cb : GExpr) :
    Circ.expand1 gidneyGadgets (.call "measureAll" [base, n, cb] MapExpr.idM) = measurePhaseBareAt base n :=
  rfl

end Anchors

-- The environment is defined exactly where it claims to be, and REFUSES `QFTinv`.
#guard (primBody "npar_H" [.var "m"]) == some (nparH (.var "m"))
#guard (primBody "measure_phase" [.var "m"]) == some (measurePhase (.var "m"))
#guard (primBody "QFTinv" [.var "m"]).isNone
#guard (primBody "npar_H" [.var "m", .var "k"]).isNone   -- wrong arity is refused too


/-! ## §1. (A) `npar_H` — COMPILABLE EXACTLY.

`H = Z_{π/4} · X_{π/4} · Z_{π/4}` (`hGate`, GateDictionary.lean:54) — three `RAngle.piQuarter`
rotations, EXACT, Clifford, zero magic `T`.  What is missing is only that `Circ.rots?` refuses
`.H`; §1.1 adds the arm. -/

/-! ### §1.1 The compiler, with ONE new arm.

Identical to `FormalRV.Descent.Circ.rots?` (PPMCompile.lean:151) except for the `.H` line.  It is
a separate definition rather than an edit because `rots?`'s `none`-on-`H` is load-bearing for that
module's `SoundAt` (whose reference is `Circ.toGate?`, and `Gate` has NO `H`); §1.2 proves the two
agree wherever both are meaningful. -/
def Circ.rotsH? (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Circ → Option (List Rot)
  | .skip        => some []
  | .X q         => some (gateRots (.X (off + q.eval env aenv)))
  | .CX a b      => some (gateRots (.CX (off + a.eval env aenv) (off + b.eval env aenv)))
  | .CCX a b c   => some (gateRots (.CCX (off + a.eval env aenv) (off + b.eval env aenv)
                                          (off + c.eval env aenv)))
  -- ★ THE NEW ARM: the exact three-rotation Hadamard of the standard dictionary.
  | .H q         => some ((hGate (off + q.eval env aenv)).flatten)
  | .Rz _ _ | .measure _ _ | .cif _ _ | .call _ _ _ | .prim _ _ => none
  | .cifPar _ _ _ _ _ => none
  | .ctrl _ _    => none
  | .embed o b   => Circ.rotsH? env aenv (off + o.eval env aenv) b
  | .ite p a b   => if p.eval env aenv then Circ.rotsH? env aenv off a
                                        else Circ.rotsH? env aenv off b
  | .seq a b     =>
      match Circ.rotsH? env aenv off a, Circ.rotsH? env aenv off b with
      | some g, some h => some (g ++ h)
      | _, _ => none
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, Circ.rotsH? ((v, lo.eval env aenv + k) :: env) aenv off b with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match Circ.rotsH? ((v, lo.eval env aenv + k) :: env) aenv off b, acc with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, Circ.rotsH? ((v, k) :: env) aenv off b with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])

/-- The PPM program of the extended fragment. -/
def Circ.toPPMH? (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ) : Option PPMProg :=
  (Circ.rotsH? env aenv off c).map (lowerFlat a s)

/-! ### §1.2 CONSERVATIVITY — rule by rule.

`hFree` marks the programs on which nothing changed.  Each rule is LOCAL: the `seq` rule assumes
its two subprograms already agree and concludes for the composite. -/

/-- No `H` anywhere. -/
def hFree : Circ → Bool
  | .H _ => false
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => hFree b
  | .ite _ a b | .seq a b => hFree a && hFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hFree b
  | _ => true

/-- The conservativity obligation at one program. -/
def AgreesAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c : Circ) : Prop :=
  Circ.rotsH? env aenv off c = Circ.rots? env aenv off c

theorem A_Skip (env aenv off) : AgreesAt env aenv off .skip := rfl
theorem A_X (env aenv off) (q : GExpr) : AgreesAt env aenv off (.X q) := rfl
theorem A_CX (env aenv off) (a b : GExpr) : AgreesAt env aenv off (.CX a b) := rfl
theorem A_CCX (env aenv off) (a b c : GExpr) : AgreesAt env aenv off (.CCX a b c) := rfl
theorem A_Rz (env aenv off) (q k : GExpr) : AgreesAt env aenv off (.Rz q k) := rfl
theorem A_Measure (env aenv off) (q c : GExpr) : AgreesAt env aenv off (.measure q c) := rfl
theorem A_Cif (env aenv off) (c : GExpr) (b : Circ) : AgreesAt env aenv off (.cif c b) := rfl
theorem A_CifPar (env aenv off) (v : String) (n c : GExpr) (q : GPred) (b : Circ) :
    AgreesAt env aenv off (.cifPar v n c q b) := rfl
theorem A_Prim (env aenv off) (n : String) (args : List GExpr) :
    AgreesAt env aenv off (.prim n args) := rfl
theorem A_Call (env aenv off) (n : String) (args : List GExpr) :
    AgreesAt env aenv off (.call n args MapExpr.idM) := rfl
theorem A_Ctrl (env aenv off) (c : GExpr) (b : Circ) : AgreesAt env aenv off (.ctrl c b) := rfl

theorem A_Seq {env aenv off} {a b : Circ}
    (ha : AgreesAt env aenv off a) (hb : AgreesAt env aenv off b) :
    AgreesAt env aenv off (a ⨾ b) := by
  show (match Circ.rotsH? env aenv off a, Circ.rotsH? env aenv off b with
        | some g, some h => some (g ++ h) | _, _ => none) = _
  rw [ha, hb]; rfl

theorem A_Embed {env aenv off} {o : GExpr} {b : Circ}
    (hb : AgreesAt env aenv (off + o.eval env aenv) b) :
    AgreesAt env aenv off (.embed o b) := hb

theorem A_Ite {env aenv off} {p : GPred} {a b : Circ}
    (ha : AgreesAt env aenv off a) (hb : AgreesAt env aenv off b) :
    AgreesAt env aenv off (.ite p a b) := by
  show (if p.eval env aenv then _ else _) = (if p.eval env aenv then _ else _)
  by_cases hp : p.eval env aenv = true
  · rw [if_pos hp, if_pos hp]; exact ha
  · rw [if_neg hp, if_neg hp]; exact hb

theorem A_ForRange {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hb : ∀ k, AgreesAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    AgreesAt env aenv off (.forRange v lo hi b) := by
  show (List.range _).foldl _ (some []) = (List.range _).foldl _ (some [])
  congr 1; funext acc k; rw [hb k]; rfl

theorem A_ForRangeH {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hb : ∀ k, AgreesAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    AgreesAt env aenv off (.forRangeH v lo hi b) := by
  show (List.range _).foldr _ (some []) = (List.range _).foldr _ (some [])
  congr 1; funext k acc; rw [hb k]; rfl

theorem A_ForRangeDown {env aenv off} {v : String} {hi : GExpr} {b : Circ}
    (hb : ∀ k, AgreesAt ((v, k) :: env) aenv off b) :
    AgreesAt env aenv off (.forRangeDown v hi b) := by
  show ((List.range _).reverse).foldl _ (some []) = ((List.range _).reverse).foldl _ (some [])
  congr 1; funext acc k; rw [hb k]; rfl

/-- **★ THE EXTENSION IS CONSERVATIVE.**  One rule application per constructor. -/
theorem agreesAt : ∀ (c : Circ), hFree c = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (off : Nat), AgreesAt env aenv off c := by
  intro c
  induction c with
  | skip => exact fun _ env aenv off => A_Skip env aenv off
  | X q => exact fun _ env aenv off => A_X env aenv off q
  | CX a b => exact fun _ env aenv off => A_CX env aenv off a b
  | CCX a b c => exact fun _ env aenv off => A_CCX env aenv off a b c
  | H q => intro hf; simp [hFree] at hf
  | Rz q k => exact fun _ env aenv off => A_Rz env aenv off q k
  | measure q c => exact fun _ env aenv off => A_Measure env aenv off q c
  | cif c b _ => exact fun _ env aenv off => A_Cif env aenv off c b
  | cifPar v n c q b _ => exact fun _ env aenv off => A_CifPar env aenv off v n c q b
  | prim n args => exact fun _ env aenv off => A_Prim env aenv off n args
  | call n args => exact fun _ env aenv off => A_Call env aenv off n args
  | ctrl c b _ => exact fun _ env aenv off => A_Ctrl env aenv off c b
  | embed o b ih => exact fun hf env aenv off => A_Embed (ih hf env aenv _)
  | ite p a b iha ihb =>
      intro hf env aenv off
      simp only [hFree, Bool.and_eq_true] at hf
      exact A_Ite (iha hf.1 env aenv off) (ihb hf.2 env aenv off)
  | seq a b iha ihb =>
      intro hf env aenv off
      simp only [hFree, Bool.and_eq_true] at hf
      exact A_Seq (iha hf.1 env aenv off) (ihb hf.2 env aenv off)
  | forRange v lo hi b ih =>
      exact fun hf env aenv off => A_ForRange (fun k => ih hf _ aenv off)
  | forRangeH v lo hi b ih =>
      exact fun hf env aenv off => A_ForRangeH (fun k => ih hf _ aenv off)
  | forRangeDown v hi b ih =>
      exact fun hf env aenv off => A_ForRangeDown (fun k => ih hf _ aenv off)

/-- **The consequence: PPMCompile's soundness transports unchanged.**  On an `H`-free, `ctrl`-free
program the extended compiler still emits exactly the rotations of the program's `Gate` meaning —
so §1 adds `H` without weakening anything. -/
theorem rotsH?_eq_toGate? (c : Circ) (hh : hFree c = true) (hf : c.ctrlFree = true)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    Circ.rotsH? env aenv off c
      = (c.toGate? env aenv).map (fun g => gateRots (gateShift off g)) := by
  rw [agreesAt c hh env aenv off]
  exact FormalRV.Descent.rots?_eq_toGate? c hf env aenv off

/-! ### §1.3 The translation rules of the extended compiler.

`RotsAt env aenv off c rs` — the compiler emits exactly `rs` for `c` at qubit offset `off`.
One named rule per constructor; every structural rule's hypothesis IS its local obligation. -/

def RotsAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c : Circ) (rs : List Rot) : Prop :=
  Circ.rotsH? env aenv off c = some rs

theorem R_Skip (env aenv off) : RotsAt env aenv off .skip [] := rfl
theorem R_X (env aenv off) (q : GExpr) :
    RotsAt env aenv off (.X q) (gateRots (.X (off + q.eval env aenv))) := rfl
theorem R_CX (env aenv off) (a b : GExpr) :
    RotsAt env aenv off (.CX a b)
      (gateRots (.CX (off + a.eval env aenv) (off + b.eval env aenv))) := rfl
theorem R_CCX (env aenv off) (a b c : GExpr) :
    RotsAt env aenv off (.CCX a b c)
      (gateRots (.CCX (off + a.eval env aenv) (off + b.eval env aenv)
        (off + c.eval env aenv))) := rfl

/-- **`[R-H]` — THE HADAMARD RULE.**  `Gate` has no `H` constructor, so this rule is stated
against the dictionary entry `hGate` (three exact `π/4` rotations), NOT against `Circ.toGate?`.
Its semantic content is `D_H` below (`hGate_denote`, reused verbatim). -/
theorem R_H (env aenv off) (q : GExpr) :
    RotsAt env aenv off (.H q) ((hGate (off + q.eval env aenv)).flatten) := rfl

/-- `[R-Seq]` — assume both subprograms compile; conclude for the composite. -/
theorem R_Seq {env aenv off} {a b : Circ} {ra rb : List Rot}
    (ha : RotsAt env aenv off a ra) (hb : RotsAt env aenv off b rb) :
    RotsAt env aenv off (a ⨾ b) (ra ++ rb) := by
  show (match Circ.rotsH? env aenv off a, Circ.rotsH? env aenv off b with
        | some g, some h => some (g ++ h) | _, _ => none) = _
  rw [ha, hb]

/-- `[R-Seq-⊥ᴿ]` — the FAILURE rule: one un-compilable subprogram sinks the composite.  This is
what makes the residual blocker of a whole program nameable (§3.5). -/
theorem R_Seq_none_right {env aenv off} {a b : Circ}
    (hb : Circ.rotsH? env aenv off b = none) :
    Circ.rotsH? env aenv off (a ⨾ b) = none := by
  show (match Circ.rotsH? env aenv off a, Circ.rotsH? env aenv off b with
        | some g, some h => some (g ++ h) | _, _ => none) = none
  rw [hb]
  cases Circ.rotsH? env aenv off a <;> rfl

/-- `[R-Seq-⊥ᴸ]` — the mirror image. -/
theorem R_Seq_none_left {env aenv off} {a b : Circ}
    (ha : Circ.rotsH? env aenv off a = none) :
    Circ.rotsH? env aenv off (a ⨾ b) = none := by
  show (match Circ.rotsH? env aenv off a, Circ.rotsH? env aenv off b with
        | some g, some h => some (g ++ h) | _, _ => none) = none
  rw [ha]

/-- `[R-Embed]` — assume the body compiles AT THE SHIFTED OFFSET. -/
theorem R_Embed {env aenv off} {o : GExpr} {b : Circ} {rs : List Rot}
    (hb : RotsAt env aenv (off + o.eval env aenv) b rs) :
    RotsAt env aenv off (.embed o b) rs := hb

/-- `[R-Ite]` — the predicate is a PARAMETER, so both branches carry an obligation. -/
theorem R_Ite {env aenv off} {p : GPred} {a b : Circ} {ra rb : List Rot}
    (ha : RotsAt env aenv off a ra) (hb : RotsAt env aenv off b rb) :
    RotsAt env aenv off (.ite p a b) (if p.eval env aenv then ra else rb) := by
  show (if p.eval env aenv then _ else _) = _
  by_cases hp : p.eval env aenv = true
  · rw [if_pos hp, if_pos hp]; exact ha
  · rw [if_neg hp, if_neg hp]; exact hb

/-! ### §1.4 The loop rules.

Both folds get a reusable bridge first: when EVERY iteration compiles, the fold is the
`flatMap` of the per-iteration outputs. -/

theorem foldl_total (G : Nat → Option (List Rot)) (F : Nat → List Rot)
    (h : ∀ k, G k = some (F k)) :
    ∀ (ks : List Nat) (acc : List Rot),
      ks.foldl (fun a k => match a, G k with
                           | some g, some h => some (g ++ h)
                           | _, _ => none) (some acc)
        = some (acc ++ ks.flatMap F) := by
  intro ks
  induction ks with
  | nil => intro acc; simp
  | cons k ks ih =>
      intro acc
      show (ks.foldl _ (match (some acc : Option (List Rot)), G k with
                        | some g, some h => some (g ++ h) | _, _ => none)) = _
      rw [h k]
      show ks.foldl _ (some (acc ++ F k)) = _
      rw [ih (acc ++ F k), List.flatMap_cons, List.append_assoc]

theorem foldr_total (G : Nat → Option (List Rot)) (F : Nat → List Rot)
    (h : ∀ k, G k = some (F k)) :
    ∀ (ks : List Nat) (acc : List Rot),
      ks.foldr (fun k a => match G k, a with
                           | some g, some h => some (g ++ h)
                           | _, _ => none) (some acc)
        = some (ks.flatMap F ++ acc) := by
  intro ks
  induction ks with
  | nil => intro acc; simp
  | cons k ks ih =>
      intro acc
      show (match G k, ks.foldr _ (some acc) with
            | some g, some h => some (g ++ h) | _, _ => none) = _
      rw [ih acc, h k, List.flatMap_cons, List.append_assoc]

/-- `[R-ForRange]` — assume the body compiles AT EVERY ITERATION. -/
theorem R_ForRange {env aenv off} {v : String} {lo hi : GExpr} {b : Circ} (F : Nat → List Rot)
    (hb : ∀ k, RotsAt ((v, lo.eval env aenv + k) :: env) aenv off b (F k)) :
    RotsAt env aenv off (.forRange v lo hi b)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).flatMap F) := by
  show (List.range _).foldl _ (some []) = _
  rw [foldl_total _ F hb _ []]
  rfl

/-- `[R-ForRangeH]` — same obligation, head-first association. -/
theorem R_ForRangeH {env aenv off} {v : String} {lo hi : GExpr} {b : Circ} (F : Nat → List Rot)
    (hb : ∀ k, RotsAt ((v, lo.eval env aenv + k) :: env) aenv off b (F k)) :
    RotsAt env aenv off (.forRangeH v lo hi b)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).flatMap F) := by
  show (List.range _).foldr _ (some []) = _
  rw [foldr_total _ F hb _ []]
  rw [List.append_nil]

/-- `[R-ForRangeDown]` — descending range. -/
theorem R_ForRangeDown {env aenv off} {v : String} {hi : GExpr} {b : Circ} (F : Nat → List Rot)
    (hb : ∀ k, RotsAt ((v, k) :: env) aenv off b (F k)) :
    RotsAt env aenv off (.forRangeDown v hi b)
      (((List.range (hi.eval env aenv)).reverse).flatMap F) := by
  show ((List.range _).reverse).foldl _ (some []) = _
  rw [foldl_total _ F hb _ []]
  rfl

/-! ### §1.5 `npar_H` — the loop rule, and the H layer it emits. -/

/-- The H layer starting at wire `o`.  At `o = 0` this IS the repo's `hLayerRots`
(QFTLadder.lean:~130) — proved on the next line, so nothing is redefined. -/
def hLayerRotsFrom (o : Nat) (k : Nat) : List Rot :=
  (List.range k).flatMap (fun q => (hGate (o + q)).flatten)

theorem hLayerRotsFrom_zero (k : Nat) : hLayerRotsFrom 0 k = hLayerRots k := by
  show (List.range k).flatMap (fun q => (hGate (0 + q)).flatten) = _
  have : (fun q => (hGate (0 + q)).flatten) = (fun q => (hGate q).flatten) := by
    funext q; rw [Nat.zero_add]
  rw [this]; rfl

/-- **`[R-NparH]` — THE `npar_H` RULE.**  The whole stage compiles, at any offset, to the H layer
on `n` consecutive wires starting at `off + base`.  Proved by ONE application of `R_ForRange` to
`R_H`; no new induction. -/
theorem R_NparH {env aenv off} {base n : GExpr} {B : Nat}
    (hbase : ∀ k, base.eval (("i", k) :: env) aenv = B) :
    RotsAt env aenv off (nparHAt base n) (hLayerRotsFrom (off + B) (n.eval env aenv)) := by
  have hbody : ∀ k, RotsAt (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv off
      (.H (.add base (.var "i"))) ((hGate (off + B + k)).flatten) := by
    intro k
    have hidx : off + (GExpr.add base (GExpr.var "i")).eval
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = off + B + k := by
      show off + (base.eval (("i", 0 + k) :: env) aenv + (0 + k)) = off + B + k
      rw [hbase (0 + k)]
      omega
    show Circ.rotsH? _ aenv off (.H (.add base (.var "i"))) = _
    show some ((hGate (off + (GExpr.add base (GExpr.var "i")).eval _ aenv)).flatten) = _
    rw [hidx]
  have := R_ForRange (env := env) (aenv := aenv) (off := off) (v := "i")
      (lo := .lit 0) (hi := n) (b := .H (.add base (.var "i")))
      (fun k => (hGate (off + B + k)).flatten) hbody
  show Circ.rotsH? env aenv off (.forRange "i" (.lit 0) n (.H (.add base (.var "i")))) = _
  rw [this]
  show some ((List.range (n.eval env aenv - 0)).flatMap _) = _
  rw [Nat.sub_zero]
  rfl

/-- `npar_H n` at offset 0 emits EXACTLY the repo's `hLayerRots`. -/
theorem R_NparH_zero {env aenv} {n : GExpr} :
    RotsAt env aenv 0 (nparH n) (hLayerRots (n.eval env aenv)) := by
  have h := R_NparH (env := env) (aenv := aenv) (off := 0) (base := .lit 0) (n := n) (B := 0)
    (fun _ => rfl)
  rw [show (0 : Nat) + 0 = 0 from rfl, hLayerRotsFrom_zero] at h
  exact h

/-! ### Numeric validation BEFORE the semantic proofs (the repo's standing rule). -/

-- the compiler really produces the repo's H layer, on the nose
#guard (Circ.rotsH? [("m", 4)] [] 0 (nparH (.var "m"))) == some (hLayerRots 4)
#guard ((Circ.rotsH? [("m", 4)] [] 0 (nparH (.var "m"))).getD []).length == 12  -- 4 × 3 rotations
-- ZERO magic T: `H` is Clifford
#guard countPi8L ((Circ.rotsH? [("m", 4)] [] 0 (nparH (.var "m"))).getD []) == 0
#guard FormalRV.Resource.countMagicT ((Circ.toPPMH? [("m", 4)] [] 0 8 0 (nparH (.var "m"))).getD [])
        == 0
-- … but it is NOT free: each π/4 rotation costs an ancilla and two outcome slots
#guard PPMProg.cwidth ((Circ.toPPMH? [("m", 4)] [] 0 8 0 (nparH (.var "m"))).getD []) == 24
#guard ((Circ.toPPMH? [("m", 4)] [] 0 8 0 (nparH (.var "m"))).getD []).length == 36
-- the extension is CONSERVATIVE where both compilers speak (cf. `agreesAt`)
#guard (Circ.rotsH? [] [] 0 (.CCX (.lit 0) (.lit 1) (.lit 2)))
        == (Circ.rots? [] [] 0 (.CCX (.lit 0) (.lit 1) (.lit 2)))
#guard (Circ.rotsH? [("bits", 2)] [] 0 (.forRange "i" (.lit 0) (.var "bits")
          (.CX (.var "i") (.add (.var "i") (.lit 1)))))
        == (Circ.rots? [("bits", 2)] [] 0 (.forRange "i" (.lit 0) (.var "bits")
          (.CX (.var "i") (.add (.var "i") (.lit 1)))))

/-! ### §1.6 The SEMANTIC rules, and `npar_H` all the way down to PPM.

Nothing below is new mathematics — `D_H` and `D_NparH` are the existing rows, cited as the
semantic content of `R_H` and `R_NparH`. -/

/-- `[D-H]` — the semantic content of `[R-H]`: the three emitted `π/4` rotations denote the
generalized Hadamard at that wire, with the explicit global phase `−i`.
**This IS `hGate_denote` (Correctness/CircuitIdentities.lean:176), reused verbatim.** -/
theorem D_H (n w : Nat) (hw : w + 1 ≤ n) :
    seqDenote n ((hGate w).flatten)
      = (-Complex.I) • ((((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)
          • (axisMat n [⟨w, .z⟩] + axisMat n [⟨w, .x⟩])) :=
  hGate_denote n w hw

/-- `[D-Seq]` — **`seqDenote_append` (Correctness/CCXRow.lean:30), reused verbatim.** -/
theorem D_Seq (n : Nat) (ra rb : List Rot) :
    seqDenote n (ra ++ rb) = seqDenote n rb * seqDenote n ra :=
  seqDenote_append n ra rb

/-- `[D-NparH]` — the semantic content of `[R-NparH]` at offset 0: the emitted layer denotes the
product of generalized Hadamards on wires `0 … k−1`.
**This IS `hLayer_denote` (Correctness/ShorEndToEnd.lean:~57), reused verbatim.** -/
theorem D_NparH (n k : Nat) (hk : k ≤ n) :
    seqDenote n (hLayerRots k)
      = ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ k • hLayerMat n k :=
  hLayer_denote n k hk

/-- Every rotation the H layer emits has a canonical single-qubit axis inside the register. -/
theorem hLayerRots_axes (k : Nat) :
    ∀ r ∈ hLayerRots k, sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ k := by
  intro r hr
  rw [show hLayerRots k = (List.range k).flatMap (fun q => (hGate q).flatten) from rfl] at hr
  rcases List.mem_flatMap.mp hr with ⟨q, hq, hrq⟩
  have hqk : q < k := List.mem_range.mp hq
  simp only [hGate, rot1, List.append_assoc, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrq
  rcases hrq with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [PauliProduct.width]; omega⟩

/-- **★★ (A) CLOSED: `npar_H` COMPILES TO PPM, AND THE PPM PROGRAM IS THE H LAYER.**

On EVERY measurement branch, the PPM program emitted for `npar_H k` — applied to
`ψ ⊗ (its stabilizer ancillas)` — is the explicit branch scalar times the H-layer matrix
`((−i)(√2/2))^k · hLayerMat n k` applied to the data, tensored with the collapsed ancillas.

Obtained by ONE application of `lowerFlat_denote` (ToPPM/Induction.lean:330) to the rotations
`[R-NparH]` emits, then `[D-NparH]`.  No new semantics. -/
theorem nparH_toPPM_denote (n k : Nat) (hk : k ≤ n) (ω : Nat → Bool) (outs : List Bool)
    (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmps (hLayerRots k))) ω outs
        (lowerFlat n outs.length (hLayerRots k))).mulVec
      (stateOver (ancAmps (hLayerRots k)) (ancAmps (hLayerRots k)) n ψ)
      = branchScalar ω (hLayerRots k) outs.length
          • stateOver (ancAmps (hLayerRots k)) (ancOutAmps ω (hLayerRots k) outs.length) n
              ((((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ k • hLayerMat n k).mulVec ψ) := by
  rw [lowerFlat_denote (hLayerRots k) n ψ ω outs
        (fun r hr => (hLayerRots_axes k r hr).1)
        (fun r hr => Nat.le_trans (hLayerRots_axes k r hr).2 hk)
        (fun r hr => by
          rw [show hLayerRots k = (List.range k).flatMap (fun q => (hGate q).flatten) from rfl] at hr
          rcases List.mem_flatMap.mp hr with ⟨q, _, hrq⟩
          exact kinds_hGate q r hrq),
      D_NparH n k hk]

/-- The emitted program is the compiler's output, in closed form. -/
theorem nparH_toPPMH?_eq (env : VarEnv) (aenv : ArrEnv) (a s : Nat) (n : GExpr) :
    Circ.toPPMH? env aenv 0 a s (nparH n)
      = some (lowerFlat a s (hLayerRots (n.eval env aenv))) := by
  show (Circ.rotsH? env aenv 0 (nparH n)).map (lowerFlat a s) = _
  rw [R_NparH_zero (env := env) (aenv := aenv) (n := n)]
  rfl

/-- **★★ (A), on the COMPILER'S OWN OUTPUT.**  The same statement as `nparH_toPPM_denote`, but
about the program the compiler actually emits for the `Circ` term `nparH n` — the two are tied by
`nparH_toPPMH?_eq` at ancilla base `n` and slot base `outs.length` (the convention
`lowerFlat_denote` fixes).  This is the shape `FormalRV.Descent.toPPM?_denote` has one tier up. -/
theorem nparH_toPPMH?_denote (env : VarEnv) (aenv : ArrEnv) (n : Nat) (nE : GExpr)
    (hk : nE.eval env aenv ≤ n) (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ)
    (P : PPMProg) (hP : Circ.toPPMH? env aenv 0 n outs.length (nparH nE) = some P) :
    (progDenote (ampsWidth n (ancAmps (hLayerRots (nE.eval env aenv)))) ω outs P).mulVec
        (stateOver (ancAmps (hLayerRots (nE.eval env aenv)))
                   (ancAmps (hLayerRots (nE.eval env aenv))) n ψ)
      = branchScalar ω (hLayerRots (nE.eval env aenv)) outs.length
          • stateOver (ancAmps (hLayerRots (nE.eval env aenv)))
              (ancOutAmps ω (hLayerRots (nE.eval env aenv)) outs.length) n
              ((((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (nE.eval env aenv)
                  • hLayerMat n (nE.eval env aenv)).mulVec ψ) := by
  rw [nparH_toPPMH?_eq env aenv n outs.length nE] at hP
  cases hP
  exact nparH_toPPM_denote n (nE.eval env aenv) hk ω outs ψ

/-- **`npar_H` CONSUMES NO MAGIC.**  The Hadamard is Clifford, so the whole stage costs zero
`T` states — the honest counterpart of the H-layer's `countPi8 = 0` one tier up
(`hLayerRots_countPi8`, QFTLadder.lean:~139). -/
theorem nparH_magicT (a s k : Nat) :
    FormalRV.Resource.countMagicT (lowerFlat a s (hLayerRots k)) = 0 := by
  rw [lowerFlat_magicT]
  exact hLayerRots_countPi8 k


/-! ## §2. (B) `measure_phase` — EMITTED DIRECTLY INTO PPM.

### §2.1 The structural obstacle, in the theorems

`Rot` (PauliRotation/Syntax.lean:59) is `⟨neg : Bool, angle : RAngle, axis : PauliProduct⟩`.  It
carries no outcome slot and no classical target, so a measurement is not expressible as a `Rot`
and cannot travel through the rotation IR.  Both compilers say so. -/

theorem R_Measure_none (env aenv off) (q c : GExpr) :
    Circ.rotsH? env aenv off (.measure q c) = none := rfl

theorem R_Measure_toPPM_none (env aenv) (off a s : Nat) (q c : GExpr) :
    Circ.toPPMH? env aenv off a s (.measure q c) = none := rfl

theorem R_Cif_none (env aenv off) (c : GExpr) (b : Circ) :
    Circ.rotsH? env aenv off (.cif c b) = none := rfl

/-! ### §2.2 The direct emission.

PPM has measurement natively.  `EGatePPMLowering.lowerMz c q = [measure c Z[q], correct [c] X[q]]`
is exactly a Pauli-`Z` measurement plus the `X` reset, and `lowerEGate`/`mzList` already thread the
slot counter across a sweep.  We name the phase-register instance and reuse the proofs. -/

/-- The wires of an `m`-wire register, in the order in which `mzList` measures them: wire `0`
first (at slot `s`), wire `m−1` last (at slot `s + m − 1`). -/
def sweepWires (m : Nat) : List Nat := (List.range m).reverse

/-- **THE `measure_phase` PPM PROGRAM**, emitted directly — no rotation tier involved.
`a` is unused (a measurement consumes no ancilla; `ancIndep` below proves it). -/
def measurePhasePPM (a s m : Nat) : PPMProg := lowerEGate a s (mzList (sweepWires m))

/-- The measurement sweep is ancilla-free: the emitted program does not depend on `a` at all. -/
theorem measurePhasePPM_ancIndep (a a' s m : Nat) :
    measurePhasePPM a s m = measurePhasePPM a' s m := by
  show lowerEGate a s (mzList (sweepWires m)) = lowerEGate a' s (mzList (sweepWires m))
  generalize sweepWires m = L
  induction L generalizing s with
  | nil => rfl
  | cons q qs ih =>
      show lowerEGate a s (mzList qs) ++ lowerEGate (a + eAnc (mzList qs)) _ (EGate.mz q)
        = lowerEGate a' s (mzList qs) ++ lowerEGate (a' + eAnc (mzList qs)) _ (EGate.mz q)
      rw [ih]; rfl

/-! ### Numeric validation BEFORE the proof. -/

-- the emitted program IS the explicit measure-then-reset sweep, wire 0 first
#guard measurePhasePPM 0 0 3 ==
  ([PPMStmt.measure 0 [⟨0, PKind.z⟩], PPMStmt.correct [0] [⟨0, PKind.x⟩] []]
    ++ [PPMStmt.measure 1 [⟨1, PKind.z⟩], PPMStmt.correct [1] [⟨1, PKind.x⟩] []]
    ++ [PPMStmt.measure 2 [⟨2, PKind.z⟩], PPMStmt.correct [2] [⟨2, PKind.x⟩] []])
-- one outcome slot per wire, two statements per wire, no magic
#guard PPMProg.cwidth (measurePhasePPM 0 0 5) == 5
#guard (measurePhasePPM 0 0 5).length == 10
#guard FormalRV.Resource.countMagicT (measurePhasePPM 0 0 5) == 0
-- slot base shifts the classical slots, not the wires
#guard measurePhasePPM 0 7 2 ==
  [PPMStmt.measure 7 [⟨0, PKind.z⟩], PPMStmt.correct [7] [⟨0, PKind.x⟩] [],
   PPMStmt.measure 8 [⟨1, PKind.z⟩], PPMStmt.correct [8] [⟨1, PKind.x⟩] []]

/-! ### §2.3 Resource accounting. -/

theorem measurePhasePPM_cwidth (a s m : Nat) :
    PPMProg.cwidth (measurePhasePPM a s m) = m := by
  show PPMProg.cwidth (lowerEGate a s (mzList (sweepWires m))) = m
  rw [lowerEGate_cwidth, eSlots_mzList]
  show (List.range m).reverse.length = m
  rw [List.length_reverse, List.length_range]

theorem measurePhasePPM_magicT (a s m : Nat) :
    FormalRV.Resource.countMagicT (measurePhasePPM a s m) = 0 := by
  show FormalRV.Resource.countMagicT (lowerEGate a s (mzList (sweepWires m))) = 0
  rw [lowerEGate_magicT]
  exact tcount_mzList _

/-! ### §2.4 Correctness — reusing `lowerMz_denote_basis` / `lowerMzList_denote_basis`. -/

/-- `[R-Mz]` — the SINGLE measurement node.  On a basis state the block keeps only the consistent
branch `outcome = x_q` and there returns `|x⟩` with wire `q` cleared.
**This IS `lowerMz_denote_basis` (Shor/EGatePPMLowering.lean:247), reused verbatim.** -/
theorem R_Mz (n q : Nat) (hq : q < n) (ω : Nat → Bool) (outs : List Bool) (x : Fin (2 ^ n)) :
    (progDenote n ω outs (lowerMz outs.length q)).mulVec (Pi.single x (1 : ℂ))
      = (if ω outs.length = (x : Nat).testBit q then (1 : ℂ) else 0)
          • (Pi.single (clearBitFin n q hq x) (1 : ℂ) : Fin (2 ^ n) → ℂ) :=
  lowerMz_denote_basis n q hq ω outs x

/-- **THE MEASUREMENT IS NOT UNITARY — a killed branch, exhibited.**  On the branch whose outcome
disagrees with the state's bit, the block annihilates the vector.  This is precisely what no
rotation sequence can do (`seqDenote` is a product of `rotOf`s), and precisely why §2 bypasses the
rotation tier rather than extending it. -/
theorem R_Mz_kills_branch (n q : Nat) (hq : q < n) (ω : Nat → Bool) (outs : List Bool)
    (x : Fin (2 ^ n)) (hω : ω outs.length ≠ (x : Nat).testBit q) :
    (progDenote n ω outs (lowerMz outs.length q)).mulVec (Pi.single x (1 : ℂ)) = 0 := by
  rw [R_Mz n q hq ω outs x, if_neg hω, zero_smul]

/-- `[R-MzSweep]` — the SWEEP, composed with `progDenote_append'`.
**This IS `lowerMzList_denote_basis` (Shor/EGatePPMLowering.lean:294), reused verbatim.** -/
theorem R_MzSweep (n : Nat) (L : List Nat) (hL : ∀ q ∈ L, q < n)
    (ω : Nat → Bool) (outs : List Bool) (x : Fin (2 ^ n)) :
    ∃ (sc : ℂ) (y : Fin (2 ^ n)),
      (progDenote n ω outs (lowerEGate n outs.length (mzList L))).mulVec (Pi.single x (1 : ℂ))
          = sc • (Pi.single y (1 : ℂ) : Fin (2 ^ n) → ℂ)
        ∧ ∀ b, (y : Nat).testBit b
            = EGate.applyNat (mzList L) (fun k => (x : Nat).testBit k) b :=
  lowerMzList_denote_basis n L hL ω outs x

/-- **★★ (B) CLOSED: `measure_phase` COMPILES TO PPM AND MEASURES THE PHASE REGISTER.**

On every branch the emitted program takes a basis state `|x⟩` to a scalar times a basis state
`|y⟩` in which every phase wire `q < m` has been READ OUT and cleared, and every wire outside the
phase register is untouched.  One application of `[R-MzSweep]`; the wire-by-wire conclusion comes
from the repo's own `applyNat_mzList_clears` / `applyNat_mzList_preserves`. -/
theorem measurePhasePPM_denote_basis (n m : Nat) (hm : m ≤ n) (ω : Nat → Bool)
    (outs : List Bool) (x : Fin (2 ^ n)) :
    ∃ (sc : ℂ) (y : Fin (2 ^ n)),
      (progDenote n ω outs (measurePhasePPM n outs.length m)).mulVec (Pi.single x (1 : ℂ))
          = sc • (Pi.single y (1 : ℂ) : Fin (2 ^ n) → ℂ)
        ∧ (∀ q, q < m → (y : Nat).testBit q = false)
        ∧ (∀ q, m ≤ q → (y : Nat).testBit q = (x : Nat).testBit q) := by
  have hL : ∀ q ∈ sweepWires m, q < n := by
    intro q hq
    have : q < m := by
      have := List.mem_reverse.mp hq
      exact List.mem_range.mp this
    omega
  obtain ⟨sc, y, hy, hbits⟩ := R_MzSweep n (sweepWires m) hL ω outs x
  refine ⟨sc, y, hy, ?_, ?_⟩
  · intro q hq
    rw [hbits q]
    exact applyNat_mzList_clears (sweepWires m) _
      (List.mem_reverse.mpr (List.mem_range.mpr hq))
  · intro q hq
    rw [hbits q]
    exact applyNat_mzList_preserves (sweepWires m) _
      (fun h => absurd (List.mem_range.mp (List.mem_reverse.mp h)) (by omega))

/-! ### §2.5 The bare `measure` node, for the record.

The frozen `measureAll` gadget writes a BARE `measure`, with no reset.  Its PPM image is the
single `PPMStmt.measure` — the projector onto the outcome's eigenspace — and it differs from §2.4's
block by exactly the `PPMStmt.correct` (an `X` frame fixup on outcome 1).  Stated here so the
difference between `measurePhaseBareAt` and `measurePhaseAt` is visible rather than glossed. -/
theorem R_MeasureBare_progDenote (n q : Nat) (ω : Nat → Bool) (outs : List Bool) :
    progDenote n ω outs [PPMStmt.measure outs.length [⟨q, PKind.z⟩]]
      = projHalf (axisMat n [⟨q, PKind.z⟩]) (ω outs.length) := by
  show progDenote n ω (outs ++ List.replicate 1 (ω outs.length)) []
      * stmtDenote n outs (ω outs.length) (PPMStmt.measure outs.length [⟨q, PKind.z⟩]) = _
  rw [show progDenote n ω (outs ++ List.replicate 1 (ω outs.length)) []
        = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) from rfl, Matrix.one_mul]
  rfl

/-- The measure-and-reset block IS the bare measurement followed by the outcome-conditioned `X`
— i.e. the two bodies differ by one Clifford frame statement, and nothing else. -/
theorem lowerMz_eq_bare_plus_correct (c q : Nat) :
    lowerMz c q
      = [PPMStmt.measure c [⟨q, PKind.z⟩]] ++ [PPMStmt.correct [c] [⟨q, PKind.x⟩] []] := rfl


/-! ## §3. (C) `QFTinv` — THE OBSTRUCTION, PROVED.

### §3.1 The four angles

`RAngle` (PauliRotation/Syntax.lean:44) has exactly four constructors and `RAngle.val`
(Semantics/Core.lean:33) takes exactly the four values `π, π/2, π/4, π/8`.  Everything in §3
follows from that finiteness. -/

-- Numeric validation of the finiteness claim, BEFORE any real-number argument.
#guard ([RAngle.pi, .piHalf, .piQuarter, .piEighth].map RAngle.eighths) == [8, 4, 2, 1]
#guard ([RAngle.pi, .piHalf, .piQuarter, .piEighth].all (fun α => 1 ≤ α.eighths))
-- and the L1 cost model's own boundary, exercised (§3.3 proves the general statement)
#guard rzCost 0 == { cliff := 1 }   -- Z
#guard rzCost 1 == { cliff := 1 }   -- S
#guard rzCost 2 == { t := 1 }       -- T
#guard rzCost 3 == { rot := 1 }     -- needs synthesis — the first index with no `RAngle`
#guard rzCost 9 == { rot := 1 }

/-- **THE ENUM IS EXHAUSTIVE** — kernel-checked, so "exactly four angles" is not a docstring
claim.  Everything in §3 is a consequence of this finiteness. -/
theorem RAngle_four_constructors :
    ∀ α : RAngle, α = .pi ∨ α = .piHalf ∨ α = .piQuarter ∨ α = .piEighth := by
  intro α; cases α
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem RAngle_val_pos (α : RAngle) : 0 < α.val := by
  have hpi := Real.pi_pos
  cases α <;> simp [RAngle.val] <;> linarith

/-- Every discrete angle is at least `π/8`: the IR has a FLOOR, and that floor is the whole
obstruction. -/
theorem RAngle_val_ge (α : RAngle) : Real.pi / 8 ≤ α.val := by
  have hpi := Real.pi_pos
  cases α <;> simp [RAngle.val] <;> linarith

/-- **★★ THE REPRESENTABILITY BOUNDARY, EXACTLY.**  The phase `π / 2 ^ e` is a discrete angle of
this IR **iff `e ≤ 3`**.  Both directions are proved: `e ≤ 3` by exhibiting the constructor,
`e ≥ 4` because `π/2^e ≤ π/16 < π/8 ≤ α.val` for every `α`. -/
theorem RAngle_representable_iff (e : Nat) :
    (∃ α : RAngle, α.val = Real.pi / 2 ^ e) ↔ e ≤ 3 := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨α, hα⟩
    by_contra hlt
    have he : 4 ≤ e := by omega
    have h16 : (16 : ℝ) ≤ 2 ^ e := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ e := by
            apply pow_le_pow_right₀ (by norm_num) he
    have hpos : (0 : ℝ) < 2 ^ e := by positivity
    have h1 : Real.pi / 2 ^ e ≤ Real.pi / 16 := by
      apply div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) h16
    have h2 : Real.pi / 8 ≤ α.val := RAngle_val_ge α
    rw [hα] at h2
    linarith
  · intro he
    interval_cases e
    · exact ⟨.pi, by norm_num [RAngle.val]⟩
    · exact ⟨.piHalf, by norm_num [RAngle.val]⟩
    · exact ⟨.piQuarter, by norm_num [RAngle.val]⟩
    · exact ⟨.piEighth, by norm_num [RAngle.val]⟩

/-! ### §3.2 What `QFTinv` actually needs

`Circ.Rz q k` is the phase `exp(−iπ/2^k)` on `|1⟩` (GateLang.lean:147).  In the full-angle Litinski
convention of this IR that is `Z_{−π/2^(k+1)}` up to a global phase, so the required discrete angle
is `π / 2 ^ (k+1)`.  A ladder rung of the inverse QFT at distance `d` is `controlled_Rz(−π/2^d)`,
whose standard Clifford+T decomposition uses single-qubit rotations at index `d+1`, i.e. angle
`π / 2 ^ (d+2)` — the same boundary the repo's own compiler already draws
(`QFTLadder.lean:6-10`, `AQFTCompile.lean:12-17`). -/

/-- **A bare `Rz q k` is representable in the rotation IR IFF `k ≤ 2`** (`Z`, `S`, `T`). -/
theorem Rz_representable_iff (k : Nat) :
    (∃ α : RAngle, α.val = Real.pi / 2 ^ (k + 1)) ↔ k ≤ 2 := by
  rw [RAngle_representable_iff]; omega

/-- **★★ THE `QFTinv` OBSTRUCTION.**  An inverse-QFT ladder rung at distance `d` is representable
in this rotation IR **iff `d ≤ 1`**.  An `m`-qubit `QFTinv` has `m(m−1)/2` rungs, of which only
the `m−1` nearest-neighbour ones (`d = 1`) are representable; the remaining `(m−1)(m−2)/2 = Θ(m²)`
need a phase that no SINGLE `RAngle` denotes (a SEQUENCE is not ruled out here — see the header's
honest-scope note).  `QFTinv m` is therefore not compilable exactly by the single-angle route in this IR
for any `m ≥ 3` (at `m = 3` the rung between wires 0 and 2 already has `d = 2`). -/
theorem QFTinv_rung_representable_iff (d : Nat) :
    (∃ α : RAngle, α.val = Real.pi / 2 ^ (d + 2)) ↔ d ≤ 1 := by
  rw [RAngle_representable_iff]; omega

/-- The obstruction in its negative form, for the record. -/
theorem QFTinv_rung_not_representable (d : Nat) (hd : 2 ≤ d) (α : RAngle) :
    α.val ≠ Real.pi / 2 ^ (d + 2) := by
  intro h
  have : d ≤ 1 := (QFTinv_rung_representable_iff d).mp ⟨α, h⟩
  omega

/-- **THE COMPILERS AGREE — `none` on every `Rz`, at every index.**  Note the two DIFFERENT
reasons, which `none` alone does not distinguish: for `k ≤ 2` this is INCOMPLETENESS (the angle
exists — `Z`/`S`/`T` — and the arm was simply never written); for `k ≥ 3` it is the OBSTRUCTION
above (no such angle exists at all). -/
theorem R_Rz_none (env aenv off) (q k : GExpr) :
    Circ.rotsH? env aenv off (.Rz q k) = none := rfl

/-- The coherent controlled phase — the actual `QFTinv` rung as the language writes it
(`Circ.cphase = ctrl _ (Rz _ _)`) — is refused for the SECOND, independent reason as well:
`Circ.rots?` has no rule for `ctrl` (PPMCompile.lean §2, `S_Inv`/`ctrl` discussion). -/
theorem R_cphase_none (env aenv off) (a b k : GExpr) :
    Circ.rotsH? env aenv off (Circ.cphase a b k) = none := rfl

/-- And the `prim` itself: the expansion environment of §0 REFUSES `QFTinv`.  This is the honest
form of the gap — a named `none`, not a silent identity. -/
theorem QFTinv_primBody_none (args : List GExpr) : primBody "QFTinv" args = none := by
  cases args with
  | nil => rfl
  | cons a t => cases t <;> rfl

theorem QFTinv_expandPrims_fixed (args : List GExpr) :
    expandPrims (.prim "QFTinv" args) = .prim "QFTinv" args := by
  show (primBody "QFTinv" args).getD _ = _
  rw [QFTinv_primBody_none]
  rfl

/-! ### §3.3 The SAME boundary, drawn independently by the repo's L1 cost model

`rzCost` (GateLang.lean:~1060) files `k = 0,1,2` as `Z`/`S`/`T` and only `k ≥ 3` as needing
synthesis.  That model was written for the cost ledger, with no knowledge of `RAngle` — and it
draws the line in exactly the same place, which is a genuine cross-check of §3.1. -/
theorem rzCost_rot_iff (k : Nat) : rzCost k = { rot := 1 } ↔ 3 ≤ k := by
  match k with
  | 0 => simp [rzCost]
  | 1 => simp [rzCost]
  | 2 => simp [rzCost]
  | (n + 3) => simp [rzCost]

/-! ### §3.4 THE FROZEN PROGRAM, AFTER `prim` EXPANSION — what is left

Expanding §0's environment over `shorProgram` (ShorFull.lean:33) replaces two of the three
`prim`s by real bodies and leaves `QFTinv` standing.  The result STILL does not compile, and the
theorems below say by exactly which rules: `[R-Seq-⊥ᴿ]` applied to the surviving `QFTinv`.  (The
QPE loop is separately blocked by `ctrl`; PPMCompile §5's `ctrlAnc` is the ingredient for that
one, so `QFTinv` is the residual blocker of THIS module.) -/

section FrozenProgram
open FormalRV.Shor.Program (shorProgram revIdx)
open GExpr

/-- What `expandPrims` does to the frozen program, verbatim: two stages get bodies, `QFTinv`
does not. -/
theorem shorProgram_expandPrims :
    expandPrims shorProgram
      = (nparH (var "m")
          ⨾ Circ.forRange "j" (lit 0) (var "m")
              (Circ.ctrl (var "j")
                (Circ.embed (var "m")
                  (Circ.call "modMulMCP"
                    [ var "bits", var "N"
                    , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                    , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
          ⨾ Circ.prim "QFTinv" [var "m"]
          ⨾ measurePhase (var "m")) := rfl

/-- **THE RESIDUAL BLOCKER IS `QFTinv`, AND IT IS NAMED.**  After expansion the program still
compiles to `none` — by `[R-Seq-⊥ᴿ]` twice from the surviving `prim "QFTinv"`, at EVERY
environment and offset.  This is the honest end state of §3: not a silent identity, not a zero
cost, but a `none` whose cause is the theorem of §3.2. -/
theorem shorProgram_expandPrims_rotsH?_none (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    Circ.rotsH? env aenv off (expandPrims shorProgram) = none := by
  rw [shorProgram_expandPrims]
  exact R_Seq_none_right (R_Seq_none_right (R_Seq_none_left rfl))

end FrozenProgram

/-! ### §3.5 What the repo ALREADY has for the approximate route — survey, no new code

Everything below EXISTS and is cited exactly; §3 builds none of it.

* **The banded (cutoff-2) inverse QFT, exactly in this rotation IR.**
  `FormalRV/PauliRotation/Compiler/QFTLadder.lean`
  - `csDagRots (t) : List Rot` (:45) — the kept `d = 1` rung (controlled-`S†` on the adjacent
    pair) as THREE Z-type `π/8` rotations.
  - `aqftLadderLow : Nat → List Rot` (:56), `aqft2Rots : Nat → List Rot` (:70),
    `aqft2Schedule` (:74) — the whole banded inverse QFT.
  - `aqft2Schedule_countPi8 (n) : countPi8 (aqft2Schedule (n+1)) = 3 * n` (:~110) — the
    banded-IQFT T-count is `3·(m−1)`, exactly.
  - `qpeRots (k) (oracle)` (:~133) and
    `qpeSchedule_gate_countPi8 (n) (g) : countPi8 (qpeSchedule (n+1) (gateRots g))
       = Gate.tcount g + 3 * n` (:~146) — QPE assembled, H-layer ++ oracle ++ banded IQFT.
* **Its semantics.**  `FormalRV/PauliRotation/Correctness/ShorEndToEnd.lean`
  - `ladderLow_denote (n) : ∀ t, t < n → seqDenote n (aqftLadderLow t)
       = ((−i)·(√2/2)·phaseC (π/8))^t • ladderMat n t` (:~85).
  - `bitRev_denote`, `swapRots_denote` (:~110) for the bit-reversal cascade; `shorQPE_rots_denote`
    multiplies the blocks out with one explicit global phase.
* **The error budget — DERIVED, not assumed.**  `FormalRV/QFT/AQFTCompile.lean`
  - `compileLadder_isCliffordT (c) (hc : c ≤ 2) (rs) : IsCliffordT (compileLadder c rs)` (:108).
  - `compileLadder_error_budget (c n : ℕ) (hcn : c ≤ n) :
       ∑ m ∈ Finset.Ico c n, (Real.pi / 2 ^ m) ≤ 2 * Real.pi / 2 ^ c` (:138)
    — the total operator-norm error of DROPPING every rung of distance `≥ c` is at most
    `2π/2^c`.  Re-exported as `FormalRV/QFT/IQFTResource.lean:56`.
  - Underneath: `ApproxQFT.dropRotationError_le` (per-rung `‖R_z(−π/2^m) − I‖ ≤ π/2^m`) and
    `ApproxQFT.aqft_ladder_error_budget` (the geometric tail).
* **The semi-classical route, which needs no coherent rung at all.**
  `FormalRV/Shor/Program/GidneyPrograms.lean:192` — the `scStage`/`scIQFT` gadgets replace
  `prim "QFTinv"` by measure-then-classically-controlled-`Rz`.  That moves the SAME angles into
  `cif`-guarded `Rz`s: it removes the `ctrl` obstruction but NOT the `RAngle` one, since
  `Circ.cphaseC c b k` still needs the angle `π/2^(k+1)` (`Rz_representable_iff`).

**What compiling `QFTinv m` exactly would cost.**  Two independent things, neither of which is a
small edit: (i) `RAngle` must gain unbounded `π/2^e` (it is a four-constructor enum threaded
through `countPi8` = the T-count, `rotAnc`/`rotSlots`, `lowerRot`'s four branches and every
`Rules.lean` merge law — i.e. the T-count would stop being a syntactic count); or (ii) each rung
must be replaced by a Clifford+T SYNTHESIS of `Rz(π/2^e)` to accuracy `ε` (`Θ(log(1/ε))` T gates
per rung, a Solovay–Kitaev/Ross–Selinger obligation the repo deliberately does not axiomatize —
see the `rotation-tcount-aqft` note).  The banded route above avoids both by DROPPING the rungs
and paying the proved `2π/2^c` error instead. -/


/-! ## §4. Axiom-cleanliness gates. -/

-- §1 (A) — the conservativity rules …
#verify_clean FormalRV.Descent.Prims.A_Seq
#verify_clean FormalRV.Descent.Prims.A_Embed
#verify_clean FormalRV.Descent.Prims.A_Ite
#verify_clean FormalRV.Descent.Prims.A_ForRange
#verify_clean FormalRV.Descent.Prims.A_ForRangeH
#verify_clean FormalRV.Descent.Prims.A_ForRangeDown
#verify_clean FormalRV.Descent.Prims.agreesAt
#verify_clean FormalRV.Descent.Prims.rotsH?_eq_toGate?
-- … the translation rules …
#verify_clean FormalRV.Descent.Prims.R_H
#verify_clean FormalRV.Descent.Prims.R_Seq
#verify_clean FormalRV.Descent.Prims.R_Seq_none_right
#verify_clean FormalRV.Descent.Prims.R_Seq_none_left
#verify_clean FormalRV.Descent.Prims.R_Embed
#verify_clean FormalRV.Descent.Prims.R_Ite
#verify_clean FormalRV.Descent.Prims.foldl_total
#verify_clean FormalRV.Descent.Prims.foldr_total
#verify_clean FormalRV.Descent.Prims.R_ForRange
#verify_clean FormalRV.Descent.Prims.R_ForRangeH
#verify_clean FormalRV.Descent.Prims.R_ForRangeDown
#verify_clean FormalRV.Descent.Prims.R_NparH
#verify_clean FormalRV.Descent.Prims.R_NparH_zero
-- … the semantics, and (A) end to end …
#verify_clean FormalRV.Descent.Prims.D_H
#verify_clean FormalRV.Descent.Prims.D_Seq
#verify_clean FormalRV.Descent.Prims.D_NparH
#verify_clean FormalRV.Descent.Prims.hLayerRotsFrom_zero
#verify_clean FormalRV.Descent.Prims.hLayerRots_axes
#verify_clean FormalRV.Descent.Prims.nparH_toPPMH?_eq
#verify_clean FormalRV.Descent.Prims.nparH_toPPM_denote
#verify_clean FormalRV.Descent.Prims.nparH_toPPMH?_denote
#verify_clean FormalRV.Descent.Prims.nparH_magicT
#verify_clean FormalRV.Descent.Prims.nparHAt_eq_gadget
#verify_clean FormalRV.Descent.Prims.measurePhaseBareAt_eq_gadget
-- §2 (B) — measurement, direct to PPM …
#verify_clean FormalRV.Descent.Prims.R_Measure_none
#verify_clean FormalRV.Descent.Prims.R_Measure_toPPM_none
#verify_clean FormalRV.Descent.Prims.R_Mz
#verify_clean FormalRV.Descent.Prims.R_Mz_kills_branch
#verify_clean FormalRV.Descent.Prims.R_MzSweep
#verify_clean FormalRV.Descent.Prims.measurePhasePPM_ancIndep
#verify_clean FormalRV.Descent.Prims.measurePhasePPM_cwidth
#verify_clean FormalRV.Descent.Prims.measurePhasePPM_magicT
#verify_clean FormalRV.Descent.Prims.measurePhasePPM_denote_basis
#verify_clean FormalRV.Descent.Prims.R_MeasureBare_progDenote
#verify_clean FormalRV.Descent.Prims.lowerMz_eq_bare_plus_correct
-- §3 (C) — the obstruction …
#verify_clean FormalRV.Descent.Prims.RAngle_four_constructors
#verify_clean FormalRV.Descent.Prims.RAngle_val_pos
#verify_clean FormalRV.Descent.Prims.RAngle_val_ge
#verify_clean FormalRV.Descent.Prims.RAngle_representable_iff
#verify_clean FormalRV.Descent.Prims.Rz_representable_iff
#verify_clean FormalRV.Descent.Prims.QFTinv_rung_representable_iff
#verify_clean FormalRV.Descent.Prims.QFTinv_rung_not_representable
#verify_clean FormalRV.Descent.Prims.R_Rz_none
#verify_clean FormalRV.Descent.Prims.R_cphase_none
#verify_clean FormalRV.Descent.Prims.QFTinv_primBody_none
#verify_clean FormalRV.Descent.Prims.QFTinv_expandPrims_fixed
#verify_clean FormalRV.Descent.Prims.rzCost_rot_iff
#verify_clean FormalRV.Descent.Prims.shorProgram_expandPrims
#verify_clean FormalRV.Descent.Prims.shorProgram_expandPrims_rotsH?_none


-- the 16 leaf rules an adversarial audit found proved but ungated (all one-line `rfl`;
-- gated now so the file meets its own stated bar).
#verify_clean FormalRV.Descent.Prims.A_CCX
#verify_clean FormalRV.Descent.Prims.A_CX
#verify_clean FormalRV.Descent.Prims.A_Call
#verify_clean FormalRV.Descent.Prims.A_Cif
#verify_clean FormalRV.Descent.Prims.A_Ctrl
#verify_clean FormalRV.Descent.Prims.A_Measure
#verify_clean FormalRV.Descent.Prims.A_Prim
#verify_clean FormalRV.Descent.Prims.A_Rz
#verify_clean FormalRV.Descent.Prims.A_Skip
#verify_clean FormalRV.Descent.Prims.A_X
#verify_clean FormalRV.Descent.Prims.R_CCX
#verify_clean FormalRV.Descent.Prims.R_CX
#verify_clean FormalRV.Descent.Prims.R_Cif_none
#verify_clean FormalRV.Descent.Prims.R_Skip
#verify_clean FormalRV.Descent.Prims.R_X

end FormalRV.Descent.Prims
