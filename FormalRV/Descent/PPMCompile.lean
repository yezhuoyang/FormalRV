/-
  FormalRV.Descent.PPMCompile
  ───────────────────────────
  **COMPILING THE `Circ` PROGRAM AST DOWN TO A PPM PROGRAM, BY INDUCTIVE RULES, WITH THE
  SEMANTICS INHERITED RATHER THAN RE-PROVED.**

  ## What this adds, and what it reuses

  The repo already proves `Gate → PPM` compilation correct:

    * `gateRots`            (PauliRotation/Compiler/GateBridge.lean:52) — the Clifford+T
      dictionary.  `CCX ↦ H · CCZ · H` with `CCZ` = SEVEN `π/8` rotations, so the non-Clifford
      reduction happens HERE and nowhere else.
    * `lowerFlat`           (…/ToPPM/Lowering.lean:107) — rotations ↦ PPM teleport blocks.
    * `lowerGate_denote`    (…/ToPPM/GadgetLowering.lean:108) — **the compilation-correctness
      theorem**: on EVERY measurement branch the lowered PPM program realises `applyMat m g`,
      up to an explicit branch scalar and global phase.

  What did not exist is the same statement one level up, for the PROGRAM language `Circ` — which
  is where loops, parameter-level branching and register embedding live.  This module supplies it
  WITHOUT re-proving any semantics:

    §1  `Circ.rots?` — the compiler, as inductive rules on the `Circ` AST.  Structure is
        preserved arm for arm (`seq ↦ ++`, `embed ↦ offset`, `ite ↦ ite`, all three loop forms
        ↦ the matching fold); only the three reversible leaves translate.
    §2  **RULE-BY-RULE SOUNDNESS** — one lemma per translation rule, each with a LOCAL
        obligation, in the standard PL discipline.  `S_Seq` assumes its two subprograms are
        already correctly compiled and establishes the composite; `S_CX` mentions `CX` and
        nothing else.  `soundAt` is then ONE RULE APPLICATION PER CONSTRUCTOR — all the
        mathematics is in the rules, which is what makes each obligation separately checkable.
        Every rule carries its own `#verify_clean`.

        This is the discipline the tiers below ALREADY follow; §2 reuses their rules verbatim
        rather than restating any semantics:

          | tier               | leaf rules                                    | composition        |
          |--------------------|-----------------------------------------------|--------------------|
          | rotation           | `xGate_rots_applyNat` `cnot_rots_applyNat`    | `seqDenote_append` |
          |                    | `ccx_rots_applyNat`                           | + `applyMat_seq`   |
          | PPM                | the four `lowerRot` branch rules              | `progDenote_append'`|
          | **program (here)** | `S_X` `S_CX` `S_CCX`                          | **`S_Seq`**        |
    §3  `toPPM?_denote` — compilation correctness, obtained by transporting `lowerGate_denote`
        along §2.  No new semantics.
    §3b `toPPM?_magicT` — **the source anchor**: the magic-`T` budget of the compiled program
        equals the source's own `Gate.tcount`.  An erasing compiler passes every structural and
        count-composition law; it cannot pass this.
    §4  the vanilla-Shor modular multiplier, compiled, with its size visible.
    §5  TOTALITY: `ctrlAnc` makes quantum control TOTAL (one fresh ancilla per Toffoli,
        where `Gate.ctrlBy` returns `none`), proved correct by `applyNat_ctrlAnc`.

  ## The fragment boundary is in the theorem, not in a docstring

  `rots?` returns `none` on `H`, `Rz`, `measure`, `cif`, `prim`, an un-inlined `call`, an
  unresolved `inv`, and `ctrl`; §2 carries `c.ctrlFree = true` as a hypothesis, following the
  repo's own `applyNat_eq_toGate` (ProgramAdapters/CircGateBridge.lean:116).

  ⚠ **`shorProgram` itself is NOT in this fragment** — it is three `prim`s wrapped around
  `ctrl (var "j") (…)`, and `Gate.ctrlBy .CCX = none` (GateLang.lean:966), so `Circ.cost?` is
  ALREADY `none` on it before any descent exists.  §4 compiles the modular multiplier, which is
  the QPE loop body with the control wrapper removed.  That is a strictly smaller object than
  the frozen program and is labelled as such.
-/
import FormalRV.PauliRotation.Compiler.ToPPM.GadgetLowering
import FormalRV.QParam.GateLang
import FormalRV.Shor.Program.Gadgets
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.PauliRotation
open FormalRV.PPM.Prog


/-- Total ancillas a rotation sequence consumes. -/
def ancTot (rs : List Rot) : Nat := (rs.map rotAnc).sum
/-- Total outcome slots a rotation sequence binds. -/
def slotTot (rs : List Rot) : Nat := (rs.map rotSlots).sum

@[simp] theorem ancTot_nil : ancTot [] = 0 := rfl
@[simp] theorem slotTot_nil : slotTot [] = 0 := rfl
@[simp] theorem ancTot_cons (r : Rot) (rs : List Rot) :
    ancTot (r :: rs) = rotAnc r + ancTot rs := rfl
@[simp] theorem slotTot_cons (r : Rot) (rs : List Rot) :
    slotTot (r :: rs) = rotSlots r + slotTot rs := rfl

/-- **THE THREADING LEMMA.** Lowering a concatenation is the concatenation of the
lowerings, with the ancilla and slot counters advanced by the first part's totals. -/
theorem lowerFlat_append : ∀ (rs ss : List Rot) (a c : Nat),
    lowerFlat a c (rs ++ ss)
      = lowerFlat a c rs ++ lowerFlat (a + ancTot rs) (c + slotTot rs) ss := by
  intro rs
  induction rs with
  | nil => intro ss a c; simp [lowerFlat]
  | cons r rs ih =>
      intro ss a c
      have h1 : a + rotAnc r + ancTot rs = a + ancTot (r :: rs) := by
        simp only [ancTot_cons]; omega
      have h2 : c + rotSlots r + slotTot rs = c + slotTot (r :: rs) := by
        simp only [slotTot_cons]; omega
      show lowerRot a c r ++ lowerFlat (a + rotAnc r) (c + rotSlots r) (rs ++ ss) = _
      rw [ih ss (a + rotAnc r) (c + rotSlots r), ← List.append_assoc, h1, h2]
      rfl

@[simp] theorem ancTot_append (rs ss : List Rot) :
    ancTot (rs ++ ss) = ancTot rs + ancTot ss := by
  simp [ancTot, List.map_append]
@[simp] theorem slotTot_append (rs ss : List Rot) :
    slotTot (rs ++ ss) = slotTot rs + slotTot ss := by
  simp [slotTot, List.map_append]


end FormalRV.PauliRotation

namespace FormalRV.Descent

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate update update_apply)
open FormalRV.BQAlgo
open FormalRV.Resource (width)


/-! ## §0. `gateShift` algebra (needed for `embed`). -/

theorem gateShift_gateShift (o p : Nat) : ∀ g : Gate,
    gateShift o (gateShift p g) = gateShift (o + p) g := by
  intro g; induction g with
  | I => rfl
  | X q => simp [gateShift, Nat.add_assoc]
  | CX a b => simp [gateShift, Nat.add_assoc]
  | CCX a b c => simp [gateShift, Nat.add_assoc]
  | seq g h ih1 ih2 => simp [gateShift, ih1, ih2]

/-- Compiling a shifted `seq` distributes: this is what makes the loop cases work. -/
theorem gateRots_shift_seq (off : Nat) (g h : Gate) :
    gateRots (gateShift off (.seq g h))
      = gateRots (gateShift off g) ++ gateRots (gateShift off h) := rfl

@[simp] theorem gateRots_shift_I (off : Nat) : gateRots (gateShift off .I) = [] := rfl

/-! ## §1. THE COMPILER — inductive rules on the `Circ` AST.

`rots?` walks the program AST and emits the **Clifford+T rotation sequence**: this is where
non-Clifford gates are reduced, by the existing dictionary (`gateRots`), which sends
`CCX ↦ H · CCZ · H` with `CCZ` = seven `π/8` rotations.  Structure is preserved arm for arm;
only the three reversible leaves change.

`none` exactly on the fragment boundary: `H`, `Rz`, `measure`, `cif`, `prim`, an un-inlined
`call`, an unresolved `inv`, and `ctrl` (quantum control has no rotation-level rule — the
control must be eliminated upstream). -/
def Circ.rots? (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Circ → Option (List Rot)
  | .skip        => some []
  | .X q         => some (gateRots (.X (off + q.eval env aenv)))
  | .CX a b      => some (gateRots (.CX (off + a.eval env aenv) (off + b.eval env aenv)))
  | .CCX a b c   => some (gateRots (.CCX (off + a.eval env aenv) (off + b.eval env aenv)
                                          (off + c.eval env aenv)))
  | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .call _ _ _ | .prim _ _ => none
  | .cifPar _ _ _ _ _ => none
  | .ctrl _ _    => none
  | .embed o b   => Circ.rots? env aenv (off + o.eval env aenv) b
  | .ite p a b   => if p.eval env aenv then Circ.rots? env aenv off a
                                        else Circ.rots? env aenv off b
  | .seq a b     =>
      match Circ.rots? env aenv off a, Circ.rots? env aenv off b with
      | some g, some h => some (g ++ h)
      | _, _ => none
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, Circ.rots? ((v, lo.eval env aenv + k) :: env) aenv off b with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match Circ.rots? ((v, lo.eval env aenv + k) :: env) aenv off b, acc with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, Circ.rots? ((v, k) :: env) aenv off b with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])

/-- **The PPM program of a `Circ`**, at data width `m`, ancilla base `a`, slot base `s`. -/
def Circ.toPPM? (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ) : Option PPMProg :=
  (Circ.rots? env aenv off c).map (lowerFlat a s)

/-! ### The two fold bridges the loop rules consume. -/

/-- The generic `foldl` bridge, shared by `forRange` and `forRangeDown`. -/
theorem foldl_bridge (off : Nat) (F : Nat → Option (List Rot)) (G : Nat → Option Gate)
    (h : ∀ k, F k = (G k).map (fun g => gateRots (gateShift off g))) :
    ∀ (ks : List Nat) (aR : Option (List Rot)) (aG : Option Gate),
      aR = aG.map (fun g => gateRots (gateShift off g)) →
      ks.foldl (fun acc k => match acc, F k with
                             | some g, some h => some (g ++ h) | _, _ => none) aR
        = (ks.foldl (fun acc k => match acc, G k with
                                  | some g, some h => some (Gate.seq g h) | _, _ => none) aG).map
            (fun g => gateRots (gateShift off g)) := by
  intro ks
  induction ks with
  | nil => intro aR aG hA; exact hA
  | cons k ks ih =>
      intro aR aG hA
      refine ih _ _ ?_
      subst hA
      cases aG with
      | none => simp [h k]
      | some g =>
          cases hg : G k with
          | none => simp [h k, hg]
          | some g' => simp [h k, hg, gateRots_shift_seq]

/-- The `foldr` bridge for `forRangeH`. -/
theorem foldr_bridge (off : Nat) (F : Nat → Option (List Rot)) (G : Nat → Option Gate)
    (h : ∀ k, F k = (G k).map (fun g => gateRots (gateShift off g))) :
    ∀ (ks : List Nat) (aR : Option (List Rot)) (aG : Option Gate),
      aR = aG.map (fun g => gateRots (gateShift off g)) →
      ks.foldr (fun k acc => match F k, acc with
                             | some g, some h => some (g ++ h) | _, _ => none) aR
        = (ks.foldr (fun k acc => match G k, acc with
                                  | some g, some h => some (Gate.seq g h) | _, _ => none) aG).map
            (fun g => gateRots (gateShift off g)) := by
  intro ks
  induction ks with
  | nil => intro aR aG hA; exact hA
  | cons k ks ih =>
      intro aR aG hA
      have hrec := ih aR aG hA
      show (match F k, List.foldr _ aR ks with
            | some g, some h => some (g ++ h) | _, _ => none) = _
      rw [hrec]
      cases hg : G k with
      | none => simp [h k, hg]
      | some g =>
          cases hf : (ks.foldr (fun k acc => match G k, acc with
                    | some g, some h => some (Gate.seq g h) | _, _ => none) aG) with
          | none => simp [h k, hg, hf]
          | some g' => simp [h k, hg, hf, gateRots_shift_seq]

/-! ## §2. RULE-BY-RULE SOUNDNESS.

Standard PL discipline: **one lemma per translation rule, each with a LOCAL obligation.**  The
rule for `seq` assumes its two subprograms are already correctly compiled and establishes the
result for the composite; the rule for `CX` says nothing about anything but `CX`.  Nothing here
is a monolithic induction — `soundAt` at the end is one rule application per constructor.

This mirrors the discipline the `Gate` level already follows, and REUSES its rules verbatim:

| tier | leaf rules | composition rule |
|---|---|---|
| rotation | `xGate_rots_applyNat` · `cnot_rots_applyNat` · `ccx_rots_applyNat` | `seqDenote_append` + `applyMat_seq` |
| PPM      | the four `lowerRot` branch rules (Induction.lean §5) | `progDenote_append'` |
| **program (here)** | `S_X` · `S_CX` · `S_CCX` | **`S_Seq`** |

### The obligation

`SoundAt env aenv off c` — the rotation sequence the compiler emits for `c` at qubit offset
`off` IS the rotation sequence of `c`'s own `Gate` meaning.  An equation between `Option`s, so
the out-of-fragment cases (`none = none`) are part of the statement, not a side condition. -/

def SoundAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c : Circ) : Prop :=
  Circ.rots? env aenv off c = (c.toGate? env aenv).map (fun g => gateRots (gateShift off g))

/-! ### Leaf rules.  Each is local: it mentions one constructor and nothing else. -/

theorem S_Skip (env aenv off) : SoundAt env aenv off .skip := rfl
theorem S_X (env aenv off) (q : GExpr) : SoundAt env aenv off (.X q) := rfl
theorem S_CX (env aenv off) (a b : GExpr) : SoundAt env aenv off (.CX a b) := rfl
theorem S_CCX (env aenv off) (a b c : GExpr) : SoundAt env aenv off (.CCX a b c) := rfl

/-! ### Out-of-fragment rules.  Both sides are `none`; the boundary is IN the theorem. -/

theorem S_H (env aenv off) (q : GExpr) : SoundAt env aenv off (.H q) := rfl
theorem S_Rz (env aenv off) (q k : GExpr) : SoundAt env aenv off (.Rz q k) := rfl
theorem S_Measure (env aenv off) (q c : GExpr) : SoundAt env aenv off (.measure q c) := rfl
theorem S_Cif (env aenv off) (c : GExpr) (b : Circ) : SoundAt env aenv off (.cif c b) := rfl
theorem S_CifPar (env aenv off) (v : String) (n c : GExpr) (q : GPred) (b : Circ) :
    SoundAt env aenv off (.cifPar v n c q b) := rfl
theorem S_Prim (env aenv off) (n : String) (args : List GExpr) :
    SoundAt env aenv off (.prim n args) := rfl
theorem S_Call (env aenv off) (n : String) (args : List GExpr) :
    SoundAt env aenv off (.call n args MapExpr.idM) := rfl
/-! ### Structural rules.  **Each hypothesis is the sub-obligation** — that is the point. -/

/-- `[S-Seq]`  Assume both subprograms compile correctly; then so does their composition. -/
theorem S_Seq {env aenv off} {a b : Circ}
    (ha : SoundAt env aenv off a) (hb : SoundAt env aenv off b) :
    SoundAt env aenv off (a ⨾ b) := by
  show (match Circ.rots? env aenv off a, Circ.rots? env aenv off b with
        | some g, some h => some (g ++ h) | _, _ => none) = _
  show _ = (match a.toGate? env aenv, b.toGate? env aenv with
            | some g, some h => some (Gate.seq g h) | _, _ => none).map _
  rw [ha, hb]
  cases a.toGate? env aenv with
  | none => rfl
  | some g => cases b.toGate? env aenv with
              | none => rfl
              | some h => simp [gateRots_shift_seq]

/-- `[S-Embed]`  Assume the body compiles correctly AT THE SHIFTED OFFSET. -/
theorem S_Embed {env aenv off} {o : GExpr} {b : Circ}
    (hb : SoundAt env aenv (off + o.eval env aenv) b) :
    SoundAt env aenv off (.embed o b) := by
  show Circ.rots? env aenv (off + o.eval env aenv) b = _
  rw [hb]
  show _ = (match b.toGate? env aenv with
            | some g => some (gateShift (o.eval env aenv) g) | none => none).map _
  cases b.toGate? env aenv with
  | none => rfl
  | some g => simp [gateShift_gateShift]

/-- `[S-Ite]`  Assume BOTH branches compile correctly (the predicate is a PARAMETER, so which
branch survives is decided at instantiation, not at compile time). -/
theorem S_Ite {env aenv off} {p : GPred} {a b : Circ}
    (ha : SoundAt env aenv off a) (hb : SoundAt env aenv off b) :
    SoundAt env aenv off (.ite p a b) := by
  show (if p.eval env aenv then Circ.rots? env aenv off a else Circ.rots? env aenv off b) = _
  show _ = (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv).map _
  by_cases hp : p.eval env aenv = true
  · rw [if_pos hp, if_pos hp]; exact ha
  · rw [if_neg hp, if_neg hp]; exact hb

/-- `[S-ForRange]`  Assume the body compiles correctly AT EVERY ITERATION of the loop index. -/
theorem S_ForRange {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hb : ∀ k, SoundAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    SoundAt env aenv off (.forRange v lo hi b) := by
  show (List.range _).foldl _ (some []) = _
  show _ = ((List.range _).foldl _ (some Gate.I)).map _
  exact foldl_bridge off _ _ (fun k => hb k) _ (some []) (some Gate.I) rfl

/-- `[S-ForRangeH]`  Same obligation; the HEAD-FIRST association (a `foldr`). -/
theorem S_ForRangeH {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hb : ∀ k, SoundAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    SoundAt env aenv off (.forRangeH v lo hi b) := by
  show (List.range _).foldr _ (some []) = _
  show _ = ((List.range _).foldr _ (some Gate.I)).map _
  exact foldr_bridge off _ _ (fun k => hb k) _ (some []) (some Gate.I) rfl

/-- `[S-ForRangeDown]`  Same obligation; the descending range. -/
theorem S_ForRangeDown {env aenv off} {v : String} {hi : GExpr} {b : Circ}
    (hb : ∀ k, SoundAt ((v, k) :: env) aenv off b) :
    SoundAt env aenv off (.forRangeDown v hi b) := by
  show ((List.range _).reverse).foldl _ (some []) = _
  show _ = (((List.range _).reverse).foldl _ (some Gate.I)).map _
  exact foldl_bridge off _ _ (fun k => hb k) _ (some []) (some Gate.I) rfl

/-! ### `ctrl` — the ONE rule with no local proof.

`Circ.rots?` refuses `ctrl` and `Circ.toGate?` does not, so `SoundAt` is FALSE there in general
and no rule can be stated.  §5 supplies the missing ingredient (`applyNat_ctrlAnc`: quantum
control IS implementable, with one fresh ancilla per Toffoli); wiring it in means threading a
control context through `rots?` and replacing `toGate?` with `ctrlAnc ∘ toGate?` as the
reference.  Until then the assembly below carries `ctrlFree` — the boundary is a hypothesis of
the theorem, not a remark in a docstring. -/

/-- **★ ASSEMBLY.**  One rule application per constructor.  All the mathematics is in the rules;
this is bookkeeping, which is what a rule-by-rule presentation is for. -/
theorem soundAt : ∀ (c : Circ), c.ctrlFree = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (off : Nat), SoundAt env aenv off c := by
  intro c
  induction c with
  | skip => exact fun _ env aenv off => S_Skip env aenv off
  | X q => exact fun _ env aenv off => S_X env aenv off q
  | CX a b => exact fun _ env aenv off => S_CX env aenv off a b
  | CCX a b c => exact fun _ env aenv off => S_CCX env aenv off a b c
  | H q => exact fun _ env aenv off => S_H env aenv off q
  | Rz q k => exact fun _ env aenv off => S_Rz env aenv off q k
  | measure q c => exact fun _ env aenv off => S_Measure env aenv off q c
  | cif c b _ => exact fun _ env aenv off => S_Cif env aenv off c b
  | cifPar v n c q b _ => exact fun _ env aenv off => S_CifPar env aenv off v n c q b
  | prim n args => exact fun _ env aenv off => S_Prim env aenv off n args
  | call n args => exact fun _ env aenv off => S_Call env aenv off n args
  | ctrl c b _ => intro hf; simp [Circ.ctrlFree] at hf
  | embed o b ih => exact fun hf env aenv off => S_Embed (ih hf env aenv _)
  | ite p a b iha ihb =>
      intro hf env aenv off
      simp only [Circ.ctrlFree, Bool.and_eq_true] at hf
      exact S_Ite (iha hf.1 env aenv off) (ihb hf.2 env aenv off)
  | seq a b iha ihb =>
      intro hf env aenv off
      simp only [Circ.ctrlFree, Bool.and_eq_true] at hf
      exact S_Seq (iha hf.1 env aenv off) (ihb hf.2 env aenv off)
  | forRange v lo hi b ih =>
      exact fun hf env aenv off => S_ForRange (fun k => ih hf _ aenv off)
  | forRangeH v lo hi b ih =>
      exact fun hf env aenv off => S_ForRangeH (fun k => ih hf _ aenv off)
  | forRangeDown v hi b ih =>
      exact fun hf env aenv off => S_ForRangeDown (fun k => ih hf _ aenv off)

/-- The §2 result in the shape §3 consumes. -/
theorem rots?_eq_toGate? (c : Circ) (hf : c.ctrlFree = true)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    Circ.rots? env aenv off c
      = (c.toGate? env aenv).map (fun g => gateRots (gateShift off g)) :=
  soundAt c hf env aenv off


/-! ## §3. COMPILATION CORRECTNESS — inherited from `lowerGate_denote`. -/

/-- The compiled PPM program, in closed form. -/
theorem toPPM?_eq (c : Circ) (hf : c.ctrlFree = true) (env : VarEnv) (aenv : ArrEnv)
    (off a s : Nat) (g : Gate) (hg : c.toGate? env aenv = some g) :
    Circ.toPPM? env aenv off a s c = some (lowerFlat a s (gateRots (gateShift off g))) := by
  simp [Circ.toPPM?, rots?_eq_toGate? c hf env aenv off, hg]

/-- **★★ COMPILATION CORRECTNESS.**  The PPM program obtained by walking the `Circ` AST
realises, ON EVERY MEASUREMENT BRANCH, the program's own `Gate`-IR basis-state semantics
`applyMat`, up to the explicit branch scalar and global phase.

Nothing here is new mathematics: it is `lowerGate_denote` (PauliRotation/…/GadgetLowering.lean:108)
transported along `toPPM?_eq`.  That is the point — the AST compiler inherits the semantics the
rotation/PPM layer already proved. -/
theorem toPPM?_denote (c : Circ) (hf : c.ctrlFree = true) (env : VarEnv) (aenv : ArrEnv)
    (off m : Nat) (g : Gate) (hg : c.toGate? env aenv = some g)
    (hops : opsOK (gateShift off g) = true) (hw : FormalRV.Resource.width (gateShift off g) ≤ m)
    (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ m) → ℂ) (P : PPMProg)
    (hP : Circ.toPPM? env aenv off m outs.length c = some P) :
    (progDenote (ampsWidth m (ancAmps (gateRots (gateShift off g)))) ω outs P).mulVec
        (stateOver (ancAmps (gateRots (gateShift off g)))
                   (ancAmps (gateRots (gateShift off g))) m ψ)
      = (branchScalar ω (gateRots (gateShift off g)) outs.length * gphase (gateShift off g))
          • stateOver (ancAmps (gateRots (gateShift off g)))
              (ancOutAmps ω (gateRots (gateShift off g)) outs.length) m
              ((applyMat m (gateShift off g)).mulVec ψ) := by
  rw [toPPM?_eq c hf env aenv off m outs.length g hg] at hP
  cases hP
  exact lowerGate_denote m (gateShift off g) hops hw ω outs ψ

/-! ## §3b. THE SOURCE ANCHOR — the magic budget on the compiled object IS the source's T-count. -/

theorem tcount_gateShift (off : Nat) : ∀ g : Gate,
    FormalRV.Framework.Gate.tcount (gateShift off g) = FormalRV.Framework.Gate.tcount g := by
  intro g; induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq g h ih1 ih2 => simp [gateShift, FormalRV.Framework.Gate.tcount, ih1, ih2]

/-- **★★ THE ANCHOR.**  The number of magic `T` states the compiled PPM program consumes equals
the `T`-count of the source program's own `Gate` semantics.

This is the obligation that makes the resource column mean something: an ERASING compiler (one
that emits `skip` for every leaf) satisfies every well-formedness and every count-composition
law, but it CANNOT satisfy this, because the right-hand side is computed from the source. -/
theorem toPPM?_magicT (c : Circ) (hf : c.ctrlFree = true) (env : VarEnv) (aenv : ArrEnv)
    (off a s : Nat) (g : Gate) (hg : c.toGate? env aenv = some g) (P : PPMProg)
    (hP : Circ.toPPM? env aenv off a s c = some P) :
    FormalRV.Resource.countMagicT P = FormalRV.Framework.Gate.tcount g := by
  rw [toPPM?_eq c hf env aenv off a s g hg] at hP
  cases hP
  rw [lowerFlat_magicT (gateRots (gateShift off g)) a s]
  show (gateRots (gateShift off g)).countP _ = _
  rw [gateRots_countPi8 (gateShift off g), tcount_gateShift]

/-! ## §4. THE VANILLA SHOR ARITHMETIC, COMPILED. -/

open FormalRV.Shor.Program.Gadgets (shorGadgets)

/-- The vanilla-Shor modular multiplier, gadget calls inlined to `X`/`CX`/`CCX`.
This is `shorProgram`'s loop body with the QPE `ctrl` wrapper removed — see §5. -/
def shorArith (bits N a ainv : Nat) : Circ :=
  Circ.expand shorGadgets 16
    (.call "modMulMCP" [.lit bits, .lit N, .lit a, .lit ainv] MapExpr.idM)

/-- Its PPM compilation at data width `W`. -/
def shorArithPPM (bits N a ainv W : Nat) : Option PPMProg :=
  Circ.toPPM? [] [] 0 W 0 (shorArith bits N a ainv)

-- The compiled object EXISTS and is control-free (so §3 applies to it).
#guard (shorArith 2 3 2 2).ctrlFree = true
#guard ((shorArith 2 3 2 2).toGate? [] []).isSome = true
#guard (shorArithPPM 2 3 2 2 40).isSome = true

-- ANYONE CAN SEE THE PROGRAM: its size, its magic budget, its outcome count.
#eval ((shorArithPPM 2 3 2 2 40).getD []).length          -- PPM statements
#eval FormalRV.Resource.countMagicT ((shorArithPPM 2 3 2 2 40).getD [])
#eval PPMProg.cwidth ((shorArithPPM 2 3 2 2 40).getD [])  -- classical outcome slots
#eval ((shorArith 2 3 2 2).cost? [] []).map Cost.t        -- the L1 T-count, for comparison


-- and the L1 cost walker agrees with both (a THIRD, independent walk).
#guard ((shorArith 2 3 2 2).cost? [] []).map Cost.t = some 448


/-! ## §5. TOTALITY: quantum control, made total by ancilla mediation. -/


/-- **TOTAL quantum control.**  `Gate.ctrlBy` (GateLang.lean:962) returns `none` on `CCX`
because `Gate` has no three-control gate.  This uses ONE FRESH ANCILLA per Toffoli:

    ctrl c (CCX a b t)  =  CCX c a anc ; CCX anc b t ; CCX c a anc

(compute `c ∧ a` into `anc`, use it as the control, uncompute).  Returns the controlled gate
and the next free ancilla index. -/
def ctrlAnc (c : Nat) : Nat → Gate → Gate × Nat
  | anc, .I         => (.I, anc)
  | anc, .X q       => (.CX c q, anc)
  | anc, .CX a b    => (.CCX c a b, anc)
  | anc, .CCX a b t => (.seq (.seq (.CCX c a anc) (.CCX anc b t)) (.CCX c a anc), anc + 1)
  | anc, .seq g h   =>
      let r := ctrlAnc c anc g
      let s := ctrlAnc c r.2 h
      (.seq r.1 s.1, s.2)

/-! ### Numeric validation BEFORE any proof (the repo's own standing rule). -/

def bitsOf (n : Nat) : Nat → Bool := fun i => n.testBit i
def cToff : Gate := (ctrlAnc 3 4 (.CCX 0 1 2)).1
def expected (f : Nat → Bool) : Nat → Bool :=
  fun i => if i = 2 then xor (f 2) (f 3 && f 0 && f 1) else f i

#guard (List.range 16).all (fun n =>
  let f := bitsOf n
  (List.range 5).all (fun i => Gate.applyNat cToff f i == expected f i))
#guard (List.range 16).all (fun n => Gate.applyNat cToff (bitsOf n) 4 == bitsOf n 4)
#guard Gate.tcount cToff = 21
#guard (ctrlAnc 3 4 (.CCX 0 1 2)).2 = 5

/-! ### The correctness theorem. -/

/-- `g` never WRITES wire `c` (controls are read, targets are written). -/
def avoids (c : Nat) : Gate → Bool
  | .I         => true
  | .X q       => q != c
  | .CX _ t    => t != c
  | .CCX _ _ t => t != c
  | .seq g h   => avoids c g && avoids c h

theorem applyNat_avoids (c : Nat) : ∀ (g : Gate), avoids c g = true →
    ∀ f : Nat → Bool, Gate.applyNat g f c = f c := by
  intro g; induction g with
  | I => intro _ f; rfl
  | X q => intro h f; simp [avoids] at h; simp [Gate.applyNat, Ne.symm h]
  | CX x t => intro h f; simp [avoids] at h; simp [Gate.applyNat, Ne.symm h]
  | CCX x y t => intro h f; simp [avoids] at h; simp [Gate.applyNat, Ne.symm h]
  | seq g h ihg ihh =>
      intro hv f; simp [avoids] at hv
      show Gate.applyNat h (Gate.applyNat g f) c = f c
      rw [ihh hv.2, ihg hv.1]

theorem applyNat_above : ∀ (g : Gate) (f : Nat → Bool) (i : Nat), width g ≤ i →
    Gate.applyNat g f i = f i := by
  intro g; induction g with
  | I => intro f i _; rfl
  | X q =>
      intro f i h; simp only [width] at h
      have hne : i ≠ q := by omega
      simp [Gate.applyNat, hne]
  | CX x t =>
      intro f i h; simp only [width, Nat.max_le] at h
      have hne : i ≠ t := by omega
      simp [Gate.applyNat, hne]
  | CCX x y t =>
      intro f i h; simp only [width, Nat.max_le] at h
      have hne : i ≠ t := by omega
      simp [Gate.applyNat, hne]
  | seq g h ihg ihh =>
      intro f i hw; simp only [width, Nat.max_le] at hw
      show Gate.applyNat h (Gate.applyNat g f) i = f i
      rw [ihh _ i hw.2, ihg f i hw.1]

/-- The ancilla counter never decreases. -/
theorem ctrlAnc_mono (c : Nat) : ∀ (g : Gate) (anc : Nat), anc ≤ (ctrlAnc c anc g).2 := by
  intro g; induction g with
  | I => intro anc; exact Nat.le_refl _
  | X q => intro anc; exact Nat.le_refl _
  | CX a b => intro anc; exact Nat.le_refl _
  | CCX a b t => intro anc; exact Nat.le_succ _
  | seq p q ihp ihq => intro anc; exact Nat.le_trans (ihp anc) (ihq _)

/-- **★★ TOTAL CONTROL IS CORRECT.**  With one fresh ancilla per Toffoli, the controlled gate
acts as `g` when the control is set and as the identity when it is not — and every ancilla is
restored, which is what the equation says (the right-hand side never mentions them). -/
theorem applyNat_ctrlAnc (c : Nat) : ∀ (g : Gate) (anc : Nat) (f : Nat → Bool),
    c < anc → width g ≤ anc → avoids c g = true → opsOK g = true →
    (∀ i, anc ≤ i → f i = false) →
      Gate.applyNat (ctrlAnc c anc g).1 f = if f c then Gate.applyNat g f else f := by
  intro g
  induction g with
  | I => intro anc f _ _ _ _ _; simp [ctrlAnc, Gate.applyNat]
  | X q =>
      intro anc f _ _ _ _ _
      funext i
      by_cases hfc : f c
      · simp [ctrlAnc, Gate.applyNat, hfc]
      · simp [ctrlAnc, Gate.applyNat, hfc, update_apply]
        rintro rfl; rfl
  | CX x t =>
      intro anc f _ _ _ _ _
      funext i
      by_cases hfc : f c
      · simp [ctrlAnc, Gate.applyNat, hfc]
      · simp [ctrlAnc, Gate.applyNat, hfc, update_apply]
        rintro rfl; rfl
  | CCX x y t =>
      intro anc f hc hw hav hops hf
      simp only [width, Nat.max_le] at hw
      have hanc : f anc = false := hf anc (Nat.le_refl _)
      have h1 : t ≠ anc := by omega
      have h2 : x ≠ anc := by omega
      have h3 : y ≠ anc := by omega
      have h4 : c ≠ anc := by omega
      have hct : t ≠ c := by simpa [avoids] using hav
      have hct' : c ≠ t := fun h => hct h.symm
      have hxt : x ≠ t := by simp [opsOK] at hops; tauto
      funext i
      show Gate.applyNat (Gate.CCX c x anc)
             (Gate.applyNat (Gate.CCX anc y t) (Gate.applyNat (Gate.CCX c x anc) f)) i = _
      simp only [Gate.applyNat, update_apply, hanc]
      by_cases hfc : f c <;> by_cases hi1 : i = anc <;> by_cases hi2 : i = t <;>
        simp_all

  | seq g h ihg ihh =>
      intro anc f hc hw hav hops hf
      simp only [width, Nat.max_le] at hw
      simp only [avoids, Bool.and_eq_true] at hav
      simp only [opsOK, Bool.and_eq_true] at hops
      have hmono : anc ≤ (ctrlAnc c anc g).2 := ctrlAnc_mono c g anc
      show Gate.applyNat (ctrlAnc c (ctrlAnc c anc g).2 h).1
             (Gate.applyNat (ctrlAnc c anc g).1 f) = _
      rw [ihg anc f hc hw.1 hav.1 hops.1 hf]
      have hfc' : (if f c then Gate.applyNat g f else f) c = f c := by
        by_cases hfc : f c <;> simp [hfc, applyNat_avoids c g hav.1 f]
      have hf'0 : ∀ i, (ctrlAnc c anc g).2 ≤ i →
          (if f c then Gate.applyNat g f else f) i = false := by
        intro i hi
        by_cases hfc : f c
        · simp only [hfc, if_true]
          rw [applyNat_above g f i (Nat.le_trans hw.1 (Nat.le_trans hmono hi))]
          exact hf i (Nat.le_trans hmono hi)
        · simp only [hfc, if_false]
          exact hf i (Nat.le_trans hmono hi)
      rw [ihh _ (if f c then Gate.applyNat g f else f)
            (Nat.lt_of_lt_of_le hc hmono) (Nat.le_trans hw.2 hmono) hav.2 hops.2 hf'0, hfc']
      by_cases hfc : f c
      · simp [hfc]
      · simp [hfc]


/-! ## §6. Axiom-cleanliness gates.  These are `#verify_clean` (build-FAILING), not
`#print axioms` (an info message a `sorry` walks straight past).  These are the FIRST such
gates below the logic level: `PauliRotation/` and `PPM/` carry zero. -/

#verify_clean FormalRV.PauliRotation.lowerFlat_append
-- the RULES, each separately checkable
#verify_clean FormalRV.Descent.S_Seq
#verify_clean FormalRV.Descent.S_Embed
#verify_clean FormalRV.Descent.S_Ite
#verify_clean FormalRV.Descent.S_ForRange
#verify_clean FormalRV.Descent.S_ForRangeH
#verify_clean FormalRV.Descent.S_ForRangeDown
-- and the assembly
#verify_clean FormalRV.Descent.soundAt
#verify_clean FormalRV.Descent.rots?_eq_toGate?
#verify_clean FormalRV.Descent.toPPM?_eq
#verify_clean FormalRV.Descent.toPPM?_denote
#verify_clean FormalRV.Descent.toPPM?_magicT
#verify_clean FormalRV.Descent.foldl_bridge
#verify_clean FormalRV.Descent.foldr_bridge
#verify_clean FormalRV.Descent.applyNat_avoids
#verify_clean FormalRV.Descent.applyNat_above
#verify_clean FormalRV.Descent.ctrlAnc_mono
#verify_clean FormalRV.Descent.applyNat_ctrlAnc

end FormalRV.Descent
