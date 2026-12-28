import FormalRV.Descent.CoherentPPM

/-!
# The `.prog` → `.qppm` front end as inference rules: P3 dictionary, P4 merge, P5 selection

Design: `docs/design/PROG_TO_QPPM_PASSES.md`.  OCaml twin:
`compiler/lib/pass_{ir,dict,merge,select}.ml`.

Between the source circuit and the indexed PPM program the compiler runs three passes that
never change the control structure; they rewrite only the straight-line leaves.  So all
intermediate programs share one skeleton `Item L`, parameterised by the leaf type:

* after P3/P4 a leaf is a `Run` — a list of symbolic Pauli rotations plus the operand
  distinctness facts its own gate leaves assert;
* after P5 a leaf is a `Block` — a list of PPM templates, none of which names a resource site.

Each pass is given twice: as an inductive judgement (the rules — what a proof inducts over and
what a validator checks) and as a function (what runs).  `dict_iff` and friends prove the two
agree, so the rules are neither weaker nor stronger than the implementation.

The leaf tables are the existing ones — `gateRotsSym`, `hRotsSym`, `rzRotSym`, `cpRungSym`,
`RotMerge.mergeCliffords` — whose semantic laws are already proved
(`FormalRV/QParamSpecPPM/GateDictionary/GateDictionary.lean` `local_rule`,
`QParamPPM/RotMergeSoundness.lean`).  This module adds the rule system around them, not a second
dictionary.

The record-parity guard is the skeleton's `condPar` item — the OCaml skeleton's `CondPar`
(`docs/design/RECORD_PARITY_GUARD.md`): [D-Par] carries a `Circ.cifPar`'s binder, count, source
site and predicate over to it, and P6's [A-Par] lays its `parity` step and guarded body.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

/-! ## §1. The skeleton -/

/-- The three loop forms of the source language. -/
inductive LoopKind where
  | asc   -- `for lo ≤ v < hi`
  | head  -- `for lo ≤ v < hi headfirst`
  | desc  -- `for hi > v ≥ 0`; its lower bound is always `0`
  deriving DecidableEq, Repr

/-- One statement of an intermediate program.  Nested bodies are lists of statements. -/
inductive Item (L : Type) where
  | leaf  (l : L)
  | meas  (q k : GExpr)
  | cond  (s : CSite) (body : List (Item L))
  | embed (o : GExpr) (body : List (Item L))
  | loop  (κ : LoopKind) (v : String) (lo hi : GExpr) (body : List (Item L))
  | ite   (p : GPred) (thenB elseB : List (Item L))
  | call  (g : String) (args : List GExpr) (m : MapExpr)
  /-- `when ⊕ v < n . (s(v) ∧ p(v)): body` — a guard on the parity of records (the OCaml
  skeleton's `CondPar`).  Appended last, like every later constructor of this repo's IRs. -/
  | condPar (v : String) (n : GExpr) (s : CSite) (p : GPred) (body : List (Item L))

mutual
/-- Rewrite every leaf; the congruence rule of every leaf-only pass. -/
def Item.mapLeaves {L L' : Type} (f : L → L') : Item L → Item L'
  | .leaf l => .leaf (f l)
  | .meas q k => .meas q k
  | .cond s b => .cond s (Item.mapLeavesList f b)
  | .embed o b => .embed o (Item.mapLeavesList f b)
  | .loop κ v lo hi b => .loop κ v lo hi (Item.mapLeavesList f b)
  | .ite p x y => .ite p (Item.mapLeavesList f x) (Item.mapLeavesList f y)
  | .call g as m => .call g as m
  | .condPar v n s q b => .condPar v n s q (Item.mapLeavesList f b)

def Item.mapLeavesList {L L' : Type} (f : L → L') : List (Item L) → List (Item L')
  | [] => []
  | i :: is => i.mapLeaves f :: Item.mapLeavesList f is
end

@[simp] theorem Item.mapLeavesList_nil {L L' : Type} (f : L → L') :
    Item.mapLeavesList f ([] : List (Item L)) = [] := by
  simp [Item.mapLeavesList]

@[simp] theorem Item.mapLeavesList_cons {L L' : Type} (f : L → L') (i : Item L)
    (is : List (Item L)) :
    Item.mapLeavesList f (i :: is) = i.mapLeaves f :: Item.mapLeavesList f is := by
  simp [Item.mapLeavesList]

/-! ## §2. P3 — the dictionary  `c ⇒D R` -/

/-- A straight-line run of rotations, the distinctness facts of its gate leaves, the source
gates it came from, and the wire the statement after it measures, if it is a measurement.  `src`
lets the channel theorem regroup the source by the runs P3 fused; the only pass that reads it is
P5 under the Toffoli form `.andOpen`, which looks at its first gate (`andHead`).  `read` is set by
`markReadsL` and read only by P5 under `.andOpen` (rule `S-HX`, `matchH`); P3 leaves it `none`. -/
structure Run where
  rots : List RotSym
  dist : PauliAlgebra.DistinctWires
  src : Circ
  read : Option GExpr

/-- The rotation IR. -/
abbrev RotIR := List (Item Run)

/-- `A ⊕ B`: concatenation that fuses a trailing run with a leading one — which is why a run is
maximal across arbitrary `seq`/`skip` nesting. -/
def fuse (A B : RotIR) : RotIR :=
  match A.reverse, B with
  | .leaf r₁ :: ra, .leaf r₂ :: rb =>
      ra.reverse ++ (.leaf ⟨r₁.rots ++ r₂.rots, r₁.dist ++ r₂.dist, .seq r₁.src r₂.src, r₂.read⟩ ::
        rb)
  | _, _ => A ++ B

/-- **The rules of P3.**  Six leaf rules — the fixed dictionary — and one congruence per
structural constructor.  `ctrl` over anything but `Rz`, and `prim`, have no rule: the fragment
boundary is the absence of a derivation. -/
inductive Dict : Circ → RotIR → Prop where
  | x (q : GExpr) : Dict (.X q) [.leaf ⟨gateRotsSym (.X q), [], .X q, none⟩]
  | cx (a b : GExpr) : Dict (.CX a b) [.leaf ⟨gateRotsSym (.CX a b), [(a, b)], .CX a b, none⟩]
  | ccx (a b c : GExpr) :
      Dict (.CCX a b c) [.leaf ⟨gateRotsSym (.CCX a b c), [(a, b), (a, c), (b, c)],
      .CCX a b c, none⟩]
  | h (q : GExpr) : Dict (.H q) [.leaf ⟨hRotsSym q, [], .H q, none⟩]
  | rz (q k : GExpr) : Dict (.Rz q k) [.leaf ⟨[rzRotSym q k], [], .Rz q k, none⟩]
  | ctrlRz (a b k : GExpr) :
    Dict (.ctrl a (.Rz b k)) [.leaf ⟨cpRungSym k a b, [], .ctrl a (.Rz b k), none⟩]
  | skip : Dict .skip []
  | seq {a b : Circ} {A B : RotIR} : Dict a A → Dict b B → Dict (.seq a b) (fuse A B)
  | measure (q k : GExpr) : Dict (.measure q k) [.meas q k]
  | cif {k : GExpr} {b : Circ} {B : RotIR} : Dict b B → Dict (.cif k b) [.cond ⟨k, .c⟩ B]
  | embed {o : GExpr} {b : Circ} {B : RotIR} :
      Dict b B → (∀ g as, b ≠ .call g as .idM) → Dict (.embed o b) [.embed o B]
  /-- **A placed call keeps its placement on the call** (owner's ruling: a placed block is not
  artifact syntax).  The `.prog` reader spells `g(args) @ shift(o)` as `embed o (g(args) @ id)`;
  the artifact spells it as the call with the shift map `#i ↦ o + #i`. -/
  | placedCall (o : GExpr) (g : String) (as : List GExpr) :
      Dict (.embed o (.call g as .idM)) [.call g as (.gen (.add o (.var idxVar)))]
  | forRange {v : String} {lo hi : GExpr} {b : Circ} {B : RotIR} :
      Dict b B → Dict (.forRange v lo hi b) [.loop .asc v lo hi B]
  | forRangeH {v : String} {lo hi : GExpr} {b : Circ} {B : RotIR} :
      Dict b B → Dict (.forRangeH v lo hi b) [.loop .head v lo hi B]
  | forRangeDown {v : String} {hi : GExpr} {b : Circ} {B : RotIR} :
      Dict b B → Dict (.forRangeDown v hi b) [.loop .desc v (.lit 0) hi B]
  | ite {p : GPred} {x y : Circ} {X Y : RotIR} :
      Dict x X → Dict y Y → Dict (.ite p x y) [.ite p X Y]
  | call (g : String) (as : List GExpr) (m : MapExpr) : Dict (.call g as m) [.call g as m]
  /-- **[D-Par]**: a record parity keeps its binder, count, source site and predicate; the body is
  compiled under it. -/
  | cifPar {v : String} {n k : GExpr} {q : GPred} {b : Circ} {B : RotIR} :
      Dict b B → Dict (.cifPar v n k q b) [.condPar v n ⟨k, .c⟩ q B]

/-- **P3 as a function.**  `none` exactly where no rule applies. -/
def dict : Circ → Option RotIR
  | .X q => some [.leaf ⟨gateRotsSym (.X q), [], .X q, none⟩]
  | .CX a b => some [.leaf ⟨gateRotsSym (.CX a b), [(a, b)], .CX a b, none⟩]
  | .CCX a b c => some [.leaf ⟨gateRotsSym (.CCX a b c), [(a, b), (a, c), (b, c)],
    .CCX a b c, none⟩]
  | .H q => some [.leaf ⟨hRotsSym q, [], .H q, none⟩]
  | .Rz q k => some [.leaf ⟨[rzRotSym q k], [], .Rz q k, none⟩]
  | .ctrl a (.Rz b k) => some [.leaf ⟨cpRungSym k a b, [], .ctrl a (.Rz b k), none⟩]
  | .ctrl _ _ => none
  | .prim _ _ => none
  | .skip => some []
  | .seq a b => match dict a, dict b with
      | some A, some B => some (fuse A B)
      | _, _ => none
  | .measure q k => some [.meas q k]
  | .cif k b => (dict b).map fun B => [.cond ⟨k, .c⟩ B]
  | .embed o b =>
      match b with
      | .call g as m =>
          if m = .idM then some [.call g as (.gen (.add o (.var idxVar)))]
          else (dict b).map fun B => [.embed o B]
      | _ => (dict b).map fun B => [.embed o B]
  | .forRange v lo hi b => (dict b).map fun B => [.loop .asc v lo hi B]
  | .forRangeH v lo hi b => (dict b).map fun B => [.loop .head v lo hi B]
  | .forRangeDown v hi b => (dict b).map fun B => [.loop .desc v (.lit 0) hi B]
  | .ite p x y => match dict x, dict y with
      | some X, some Y => some [.ite p X Y]
      | _, _ => none
  | .call g as m => some [.call g as m]
  | .cifPar v n k q b => (dict b).map fun B => [.condPar v n ⟨k, .c⟩ q B]

/-- An `embed` that is not a placed call is compiled structurally. -/
theorem dict_embed_of_not_placed {o : GExpr} {b : Circ} (hne : ∀ g as, b ≠ .call g as .idM) :
    dict (.embed o b) = (dict b).map fun B => [.embed o B] := by
  cases b with
  | call g as m =>
      have hm : m ≠ .idM := fun h => hne g as (by rw [h])
      simp only [dict, hm, ite_false]
  | _ => rfl

/-- Every derivation is computed by `dict`. -/
theorem dict_of_Dict {c : Circ} {R : RotIR} (h : Dict c R) : dict c = some R := by
  induction h with
  | x | cx | ccx | h | rz | ctrlRz | skip | measure | call => rfl
  | seq _ _ iha ihb => simp [dict, iha, ihb]
  | cif _ ih | forRange _ ih | forRangeH _ ih | forRangeDown _ ih | cifPar _ ih =>
      simp [dict, ih]
  | @embed o b B hb hne ih => rw [dict_embed_of_not_placed hne, ih]; rfl
  | placedCall o g as => simp [dict]
  | ite _ _ ihx ihy => simp [dict, ihx, ihy]

/-- Every output of `dict` has a derivation. -/
theorem Dict_of_dict : ∀ {c : Circ} {R : RotIR}, dict c = some R → Dict c R := by
  intro c
  induction c with
  | X q => intro R h; cases h; exact .x q
  | CX a b => intro R h; cases h; exact .cx a b
  | CCX a b c => intro R h; cases h; exact .ccx a b c
  | H q => intro R h; cases h; exact .h q
  | Rz q k => intro R h; cases h; exact .rz q k
  | ctrl a body _ =>
      intro R h
      cases body with
      | Rz b k => cases h; exact .ctrlRz a b k
      | _ => simp [dict] at h
  | prim _ _ => intro R h; simp [dict] at h
  | skip => intro R h; cases h; exact .skip
  | seq a b iha ihb =>
      intro R h
      simp only [dict] at h
      split at h
      · rename_i A B ha hb
        cases h
        exact .seq (iha ha) (ihb hb)
      · cases h
  | measure q k => intro R h; cases h; exact .measure q k
  | cif k b ih =>
      intro R h
      simp only [dict, Option.map_eq_some_iff] at h
      obtain ⟨B, hb, rfl⟩ := h
      exact .cif (ih hb)
  | embed o b ih =>
      intro R h
      cases b with
      | call g as m =>
          by_cases hm : m = .idM
          · subst hm
            simp only [dict, ite_true, Option.some.injEq] at h
            subst h
            exact .placedCall o g as
          · simp only [dict, hm, ite_false, Option.map_eq_some_iff] at h
            obtain ⟨B, hb, rfl⟩ := h
            exact .embed (ih hb) (by intro g' as' he; cases he; exact hm rfl)
      | _ =>
          rw [dict_embed_of_not_placed (fun g as he => by cases he), Option.map_eq_some_iff] at h
          obtain ⟨B, hb, rfl⟩ := h
          exact .embed (ih hb) (fun g as he => by cases he)
  | forRange v lo hi b ih =>
      intro R h
      simp only [dict, Option.map_eq_some_iff] at h
      obtain ⟨B, hb, rfl⟩ := h
      exact .forRange (ih hb)
  | forRangeH v lo hi b ih =>
      intro R h
      simp only [dict, Option.map_eq_some_iff] at h
      obtain ⟨B, hb, rfl⟩ := h
      exact .forRangeH (ih hb)
  | forRangeDown v hi b ih =>
      intro R h
      simp only [dict, Option.map_eq_some_iff] at h
      obtain ⟨B, hb, rfl⟩ := h
      exact .forRangeDown (ih hb)
  | ite p x y ihx ihy =>
      intro R h
      simp only [dict] at h
      split at h
      · rename_i X Y hx hy
        cases h
        exact .ite (ihx hx) (ihy hy)
      · cases h
  | call g as m => intro R h; cases h; exact .call g as m
  | cifPar v n k q b ih =>
      intro R h
      simp only [dict, Option.map_eq_some_iff] at h
      obtain ⟨B, hb, rfl⟩ := h
      exact .cifPar (ih hb)

/-- **The rules and the function agree.** -/
theorem dict_iff {c : Circ} {R : RotIR} : dict c = some R ↔ Dict c R :=
  ⟨Dict_of_dict, dict_of_Dict⟩

/-- P3 is deterministic. -/
theorem Dict.deterministic {c : Circ} {R R' : RotIR} (h : Dict c R) (h' : Dict c R') : R = R' := by
  have := (dict_of_Dict h).symm.trans (dict_of_Dict h')
  exact Option.some.inj this

/-- **The leaf rules are the compiler's run table.**  For every gate the existing compiler
treats as a run leaf, P3 emits exactly `Circ.runRots` with `Circ.runDistinct` — the objects whose
matrix laws `GateDictionary.local_rule` proves.  So a D-Leaf derivation inherits that proof
unchanged, and the dictionary cannot drift from the proved one. -/
theorem dict_gate {c : Circ} {rs : List RotSym} (hr : Circ.runRots c = some rs)
    (hc : c ≠ .skip) : dict c = some [.leaf ⟨rs, Circ.runDistinct c, c, none⟩] := by
  cases c with
  | skip => exact absurd rfl hc
  | X q | CX a b | CCX a b c | H q | Rz q k =>
      simp only [Circ.runRots, Option.some.injEq] at hr
      subst hr
      rfl
  | ctrl a body =>
      cases body with
      | Rz b k =>
          simp only [Circ.runRots, Option.some.injEq] at hr
          subst hr
          rfl
      | _ => simp [Circ.runRots] at hr
  | _ => simp [Circ.runRots] at hr


/-! ## §3. P4 — the Clifford merge  `R ⇒M R'`

One leaf rule under the skeleton's congruence:

    Leaf ⟨rs, d⟩ ⇒M Leaf ⟨mergeCliffords d rs, d⟩                                 [M-Run]

`mergeCliffords` is the existing strategy over the three local laws (merge, cancel, exact
commutation under `d`); `RotMergeSoundness.mergeCliffords_denoteSeq` proves it preserves the run's
product.  Nothing here restates that algebra. -/

/-- [M-Run]. -/
def mergeRun (r : Run) : Run := ⟨RotMerge.mergeCliffords r.dist r.rots, r.dist, r.src, r.read⟩

/-- **P4.**  The congruence closure of [M-Run]. -/
def merge (R : RotIR) : RotIR := Item.mapLeavesList mergeRun R

/-- The merge a run receives in P4 is the one the existing compiler applies when it flushes a
pending run — the object `RotMergeSoundness` is about. -/
theorem mergeRun_is_flush_merge (r : Run) (a : GExpr) :
    PendingRun.flushAt ⟨r.rots, r.dist, a⟩ =
      ((rotsToPPMFrom a (mergeRun r).rots).1,
        .add a (.lit (rotsToPPMFrom a (mergeRun r).rots).2)) := rfl

/-! ## §4. P5 — selection  `r ⇒S t`

A template names no resource site; its demand is a function of the template alone. -/

/-- The five PPM templates. -/
inductive Tmpl where
  /-- `exp(∓iπP) = −I`: a global phase, nothing emitted. -/
  | phase
  /-- The Pauli itself: a frame update. -/
  | frame (P : List PFactorS)
  /-- A π/4 rotation: `|Y+⟩` teleportation.  Demand: 1 site, 2 records. -/
  | quarter (r : RotSym)
  /-- A π/8 rotation: `|T⟩` injection with S repair.  Demand: 3 sites, 4 or 6 records. -/
  | inject (r : RotSym)
  /-- Any other depth, or a depth that is not closed: an opaque synthesis request whose band is
  local to the service invocation, and whose error is `synthEps[e]`. -/
  | synth (r : RotSym)
  /-- The seven π/8 rotations of one Toffoli (`cczRotsSym a b c`): teleportation through one
  `|CCZ⟩`.  Demand: 12 sites, 24 records.  Chosen only by the window rule `S-CCZ`. -/
  | cczTel (a b c : GExpr)
  /-- The whole Toffoli window `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)`: teleportation
  through one `|CCZ⟩` with the target coupled through `X_t`.  Demand: 12 sites, 24 records.
  Chosen only by the window rule `S-CCX`. -/
  | ccxTel (a b t : GExpr)
  /-- The same Toffoli window through one `|AutoCCZ⟩` (`Ppmc.auto_ccx`): each routing pair is
  measured in `Z` or in `X` by its choice record, with no Clifford correction.  Demand: 9 sites,
  18 records.  Chosen only by the window rule `S-ACCX`. -/
  | accxTel (a b t : GExpr)
  /-- The AND of `a` and `b` written to `t` through one `|CCZ⟩` (`Ppmc.and_tel`): the Toffoli
  window after a measured reset of `t`.  Demand: 12 sites, 24 records.  Chosen only by `S-AND`
  and `S-AND-OPEN` (`andHead`). -/
  | andTel (a b t : GExpr)
  /-- A π/4 rotation about an axis, with the `|Y+⟩` ancilla coupled in `X` and read in `Z`
  (`Ppmc.quarter_rot_x`).  Demand: 1 site, 2 records.  Chosen only by `S-HX` (`matchH`). -/
  | quarterX (r : RotSym)

/-- **The Toffoli form** of the window rule on `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)`
(`docs/design/CCZ_SELECTION_PASS.md` §8.4, OCaml `Pass_select.tof_form`): no window rule (`off`),
`S-CCX` through one plain `|CCZ⟩` (`plain`), or `S-ACCX` through one `|AutoCCZ⟩` (`auto`);
`autoOpen` and `plainOpen` also take the open window, whose closing `Q(Z_t)` P4 merged into a later
rotation (`S-ACCX-OPEN`, `S-CCX-OPEN`; §8.16).  `andOpen` takes `S-AND` or `S-AND-OPEN` where the
window is the head of a run whose first source gate is that Toffoli (`andHead`, §8.17), `S-ACCX`
and `S-ACCX-OPEN` at any other window, and the cat form's Clifford rules: `M-CxPCx` in P4
(`mergeRunW`), `S-HX` and `S-CXCX` in P5 (`matchH`, `matchCxPair`). -/
inductive TofForm where
  | off
  | plain
  | auto
  | autoOpen
  | plainOpen
  | andOpen
  deriving DecidableEq, Repr

/-- Whether the Toffoli window rule is on. -/
def TofForm.window : TofForm → Bool
  | .off => false
  | _ => true

/-- Whether the rule also takes the open window. -/
def TofForm.opens : TofForm → Bool
  | .autoOpen => true
  | .plainOpen => true
  | .andOpen => true
  | _ => false

/-- Whether the form takes the cat form's Clifford rules `S-HX` and `S-CXCX` (and `M-CxPCx`). -/
def TofForm.cat : TofForm → Bool
  | .andOpen => true
  | _ => false

/-- The template the Toffoli window rule lays on `(a, b, t)` inside a run (`selectRunF`); under
`andOpen` the head of a run is `andHead`'s. -/
def TofForm.tmpl : TofForm → GExpr → GExpr → GExpr → Tmpl
  | .auto, a, b, t => .accxTel a b t
  | .autoOpen, a, b, t => .accxTel a b t
  | .andOpen, a, b, t => .accxTel a b t
  | _, a, b, t => .ccxTel a b t

/-- **The rules of P5**, decided by the value of the depth. -/
inductive Select : RotSym → Tmpl → Prop where
  | phase {r : RotSym} : closedE r.exp = true → r.exp.eval [] [] = 0 → Select r .phase
  | pauli {r : RotSym} : closedE r.exp = true → r.exp.eval [] [] = 1 → Select r (.frame r.axis)
  | quarter {r : RotSym} : closedE r.exp = true → r.exp.eval [] [] = 2 → Select r (.quarter r)
  | inject {r : RotSym} : closedE r.exp = true → r.exp.eval [] [] = 3 → Select r (.inject r)
  | synthDeep {r : RotSym} : closedE r.exp = true → 4 ≤ r.exp.eval [] [] → Select r (.synth r)
  | synthOpen {r : RotSym} : closedE r.exp = false → Select r (.synth r)

/-- **P5 as a function.** -/
def select (r : RotSym) : Tmpl :=
  if closedE r.exp then
    match r.exp.eval [] [] with
    | 0 => .phase
    | 1 => .frame r.axis
    | 2 => .quarter r
    | 3 => .inject r
    | _ => .synth r
  else .synth r

theorem Select_select (r : RotSym) : Select r (select r) := by
  unfold select
  by_cases hc : closedE r.exp = true
  · rw [ite_eq_left hc]
    generalize hn : r.exp.eval [] [] = n
    match n, hn with
    | 0, hn => exact .phase hc hn
    | 1, hn => exact .pauli hc hn
    | 2, hn => exact .quarter hc hn
    | 3, hn => exact .inject hc hn
    | n + 4, hn => exact .synthDeep hc (by omega)
  · rw [ite_eq_right hc]
    exact .synthOpen (by simpa using hc)

theorem Select.deterministic {r : RotSym} {t : Tmpl} (h : Select r t) : t = select r := by
  cases h with
  | phase hc h => simp [select, hc, h]
  | pauli hc h => simp [select, hc, h]
  | quarter hc h => simp [select, hc, h]
  | inject hc h => simp [select, hc, h]
  | synthDeep hc h =>
      simp only [select, hc, ite_true]
      obtain ⟨n, hn⟩ : ∃ n, r.exp.eval [] [] = n + 4 := ⟨r.exp.eval [] [] - 4, by omega⟩
      rw [hn]
      split <;> first | rfl | omega
  | synthOpen hc => simp [select, hc]

/-- **The rules and the function agree.** -/
theorem select_iff {r : RotSym} {t : Tmpl} : select r = t ↔ Select r t :=
  ⟨fun h => h ▸ Select_select r, fun h => (Select.deterministic h).symm⟩

/-- Ancilla sites one instance consumes. -/
def Tmpl.anc : Tmpl → Nat
  | .quarter _ => 1
  | .inject _ => 3
  | .cczTel _ _ _ => 12
  | .ccxTel _ _ _ => 12
  | .accxTel _ _ _ => 9
  | .andTel _ _ _ => 12
  | .quarterX _ => 1
  | _ => 0

/-- Outcome records one instance writes (the negative π/8 runs its second repair). -/
def Tmpl.recs : Tmpl → Nat
  | .quarter _ => 2
  | .inject r => if r.neg then 6 else 4
  | .cczTel _ _ _ => 24
  | .ccxTel _ _ _ => 24
  | .accxTel _ _ _ => 18
  | .andTel _ _ _ => 24
  | .quarterX _ => 2
  | _ => 0

/-- The demand P5 assigns is the site count the existing compiler reserves. -/
theorem select_anc (r : RotSym) : (select r).anc = rotAncSlots r := by
  unfold select rotAncSlots
  split
  · split <;> simp_all [Tmpl.anc]
  · simp [Tmpl.anc]

/-! ## §4b. The window rule `S-CCZ` (OCaml `Pass_select.match_ccz`, `select_run`) -/

/-- A plain `Z` on a data qubit. -/
def plainZ (f : PFactorS) : Option GExpr :=
  if f.kind = .z ∧ f.reg = .q then some f.qubit else none

/-- `ccz(a, b, c)` at the head of a run, on wires the run declares distinct. -/
def matchCcz (d : PauliAlgebra.DistinctWires) :
    List RotSym → Option ((GExpr × GExpr × GExpr) × List RotSym)
  | r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: r7 :: rest =>
      match r1.axis, r2.axis, r3.axis with
      | [fa], [fb], [fc] =>
          match plainZ fa, plainZ fb, plainZ fc with
          | some a, some b, some c =>
              if [r1, r2, r3, r4, r5, r6, r7] = cczRotsSym a b c ∧
                  PauliAlgebra.knownDistinct d a b = true ∧
                  PauliAlgebra.knownDistinct d a c = true ∧
                  PauliAlgebra.knownDistinct d b c = true
              then some ((a, b, c), rest) else none
          | _, _, _ => none
      | _, _, _ => none
  | _ => none

/-! ## §4c. The window rules `S-CCX` and `S-ACCX` (OCaml `Pass_select.match_accx`) -/

/-- A closed depth of the given value. -/
def depthIs (k : Nat) (e : GExpr) : Bool := closedE e && e.eval [] [] == k

/-- A positive rotation of depth `k` on the single factor `P_t`. -/
def oneOn (k : Nat) (kind : FormalRV.PPM.Prog.PKind) (t : GExpr) (r : RotSym) : Bool :=
  !r.neg && depthIs k r.exp && r.axis == [⟨t, kind, .q⟩]

/-- `Q(−Z_t)`, the inverse of the window's closing quarter. -/
def unQuarterZ (t : GExpr) : RotSym := ⟨true, .lit 2, [⟨t, .z, .q⟩]⟩

/-- The window's close after `Q(X_t)`: its `Q(Z_t)`; or, when `opn`, none, and the rest starts
with `Q(−Z_t)` so that the window's template followed by it is the open window. -/
def closeCcx (opn : Bool) (a b t : GExpr) :
    List RotSym → Option ((GExpr × GExpr × GExpr) × List RotSym)
  | qz2 :: rest =>
      if oneOn 2 .z t qz2 then some ((a, b, t), rest)
      else if opn then some ((a, b, t), unQuarterZ t :: qz2 :: rest) else none
  | [] => if opn then some ((a, b, t), [unQuarterZ t]) else none

/-- `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` at the head of a run, positive quarters, on
wires the run declares distinct; when `opn`, also the open window without the closing `Q(Z_t)`. -/
def matchCcx (d : PauliAlgebra.DistinctWires) (opn : Bool) :
    List RotSym → Option ((GExpr × GExpr × GExpr) × List RotSym)
  | qz1 :: qx1 :: fz :: rest =>
      match qz1.axis with
      | [ft] =>
          match plainZ ft with
          | some t =>
              if oneOn 2 .z t qz1 && oneOn 2 .x t qx1 && depthIs 1 fz.exp &&
                  fz.axis == [⟨t, .z, .q⟩] then
                match matchCcz d rest with
                | some ((a, b, c), qx2 :: rest') =>
                    if c == t && oneOn 2 .x t qx2 then closeCcx opn a b t rest' else none
                | _ => none
              else none
          | none => none
      | _ => none
  | _ => none

/-! ## §4d. [M-CxPCx], P4 under the Toffoli form `.andOpen` (OCaml `Pass_merge.conjugate_cx`)

    CX(c,t) P CX(c,t)  ⇒M  P'        P a Pauli on `c` or `t`, P' = CX P CX

`Z_t` becomes `Z_c Z_t`, `X_c` becomes `X_c X_t`, `Z_c` and `X_t` stay.  It runs before the merge,
on the run's own rotations: the six quarters of the two `CNOT`s and the Pauli between them become
the one conjugated Pauli. -/

/-- The axis of `CX(c,t) P CX(c,t)` for a one-factor Pauli `P` on `c` or `t`. -/
def conjAxis (c t : GExpr) (f : PFactorS) : List PFactorS :=
  if f.kind = .z ∧ f.qubit = t then [⟨c, .z, .q⟩, f]
  else if f.kind = .x ∧ f.qubit = c then [f, ⟨t, .x, .q⟩]
  else [f]

/-- [M-CxPCx] left to right over a rotation list, structural in a fuel bound. -/
def conjugateCxF : Nat → List RotSym → List RotSym
  | 0, rs => rs
  | n + 1, r1 :: r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest =>
      match r1.axis, p.axis with
      | [fc, ft], [f] =>
          if fc.kind = .z ∧ ft.kind = .x ∧ fc.reg = .q ∧ ft.reg = .q ∧
              [r1, r2, r3] = cxRotsSym fc.qubit ft.qubit ∧ [r4, r5, r6] = [r1, r2, r3] ∧
              depthIs 1 p.exp = true ∧ f.reg = .q ∧ (f.kind = .z ∨ f.kind = .x) ∧
              (f.qubit = fc.qubit ∨ f.qubit = ft.qubit) then
            { p with axis := conjAxis fc.qubit ft.qubit f } :: conjugateCxF n rest
          else r1 :: conjugateCxF n (r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest)
      | _, _ => r1 :: conjugateCxF n (r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest)
  | n + 1, r :: rest => r :: conjugateCxF n rest
  | _ + 1, [] => []

/-- [M-CxPCx] over a run's rotations. -/
def conjugateCx (rs : List RotSym) : List RotSym := conjugateCxF rs.length rs

/-- **P4 by Toffoli form**: under `.andOpen`, [M-CxPCx] then [M-Run]; otherwise [M-Run]. -/
def mergeRunW (tof : TofForm) (r : Run) : Run :=
  match tof with
  | .andOpen => ⟨RotMerge.mergeCliffords r.dist (conjugateCx r.rots), r.dist, r.src, r.read⟩
  | _ => mergeRun r

/-- **P4 by Toffoli form**, the congruence closure of `mergeRunW`. -/
def mergeW (tof : TofForm) (R : RotIR) : RotIR := Item.mapLeavesList (mergeRunW tof) R

/-! ## §4e. The rules `S-HX` and `S-CXCX` (OCaml `Pass_select.match_h`, `match_cx_pair`) -/

/-- Whether the rotations left are one closing `Q(Z_t)` and the statement after the run measures
`t` (OCaml `select_run`'s `read`). -/
def readsClose (read : Option GExpr) (t : GExpr) : List RotSym → Bool
  | [close] => read == some t && oneOn 2 .z t close
  | _ => false

/-- **`S-HX`**: the first two quarters of a Hadamard on one wire, `Q(Z_t) Q(X_t)`, except the
Hadamard that ends the run right before the measurement of `t`. -/
def matchH (read : Option GExpr) : List RotSym → Option (RotSym × RotSym × List RotSym)
  | qz :: qx :: rest =>
      match qz.axis with
      | [ft] =>
          match plainZ ft with
          | some t =>
              if oneOn 2 .z t qz && oneOn 2 .x t qx && !readsClose read t rest then
                some (qz, qx, rest)
              else none
          | none => none
      | _ => none
  | _ => none

/-- **`S-CXCX`**: two `CNOT`s from one control, `CX(c,t) CX(c,u)`, as P4 leaves them (their two
`Q(−Z_c)` merged into the Pauli `Z_c`): `Q(Z_c X_t) Z_c Q(−X_t) Q(Z_c X_u) Q(−X_u)`, given back as
the six quarters `cxRotsSym c t ++ cxRotsSym c u`. -/
def matchCxPair : List RotSym → Option (List RotSym × List RotSym)
  | r1 :: z :: r3 :: r4 :: r5 :: rest =>
      match r1.axis, r4.axis with
      | [⟨c, .z, .q⟩, ⟨t, .x, .q⟩], [⟨c', .z, .q⟩, ⟨u, .x, .q⟩] =>
          if c = c' ∧ t ≠ u ∧ r1 = ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩ ∧
              r3 = ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩ ∧
              r4 = ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩ ∧
              r5 = ⟨true, .lit 2, [⟨u, .x, .q⟩]⟩ ∧ depthIs 1 z.exp = true ∧
              z.axis = [⟨c, .z, .q⟩] then
            some (cxRotsSym c t ++ cxRotsSym c u, rest)
          else none
      | _, _ => none
  | _ => none

/-- **P5 on a run**: leftmost-greedy, the Toffoli window rule (`S-CCX` or `S-ACCX`, with or
without the open window, by `tof`), then `S-CCZ` when enabled, then under the cat form (`tof.cat`)
`S-HX` (reading `read`) and `S-CXCX`, then the per-rotation template.  Structural in a fuel bound
(the run's length), so the kernel reduces it. -/
def selectRunR (ccz : Bool) (tof : TofForm) (d : PauliAlgebra.DistinctWires)
    (read : Option GExpr) : Nat → List RotSym → List Tmpl
  | _, [] => []
  | 0, _ :: _ => []
  | n + 1, r :: rs =>
      match (if tof.window then matchCcx d tof.opens (r :: rs) else none) with
      | some ((a, b, t), rest) => tof.tmpl a b t :: selectRunR ccz tof d read n rest
      | none =>
        match (if ccz then matchCcz d (r :: rs) else none) with
        | some ((a, b, c), rest) => .cczTel a b c :: selectRunR ccz tof d read n rest
        | none =>
          match (if tof.cat then matchH read (r :: rs) else none) with
          | some (qz, qx, rest) => .quarter qz :: .quarterX qx :: selectRunR ccz tof d read n rest
          | none =>
            match (if tof.cat then matchCxPair (r :: rs) else none) with
            | some (six, rest) => six.map select ++ selectRunR ccz tof d read n rest
            | none => select r :: selectRunR ccz tof d read n rs

/-- P5 on a run with no measurement read after it. -/
abbrev selectRunF (ccz : Bool) (tof : TofForm) (d : PauliAlgebra.DistinctWires) :
    Nat → List RotSym → List Tmpl :=
  selectRunR ccz tof d none

def selectRun (ccz : Bool) (tof : TofForm) (d : PauliAlgebra.DistinctWires) (rs : List RotSym) :
    List Tmpl :=
  selectRunF ccz tof d rs.length rs

theorem selectRunF_false (d : PauliAlgebra.DistinctWires) :
    ∀ (n : Nat) (rs : List RotSym), rs.length ≤ n →
      selectRunF false .off d n rs = rs.map select
  | n, [], _ => by cases n <;> rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, r :: rs, h => by
      have ih := selectRunF_false d n rs (by simp at h; omega)
      simp only [selectRunF] at ih
      simp only [selectRunF, selectRunR, TofForm.window, TofForm.cat, Bool.false_eq_true, ite_false,
        List.map_cons, ih]

/-- Without the options, `selectRun` is the per-rotation map. -/
theorem selectRun_false (d : PauliAlgebra.DistinctWires) (rs : List RotSym) :
    selectRun false .off d rs = rs.map select :=
  selectRunF_false d _ rs le_rfl

/-! ## §4f. The window rules `S-AND` and `S-AND-OPEN` (OCaml `Pass_select.TofAndOpen`) -/

/-- The first gate of a source: the leftmost leaf of its `seq` tree. -/
def firstGate : Circ → Circ
  | .seq a _ => firstGate a
  | c => c

/-- **Where `S-AND` and `S-AND-OPEN` fire**: the run's merged rotations start with a Toffoli
window on `(a, b, t)`, closed or open, on wires the run declares distinct, and the run's first
source gate is `CCX a b t`.  A window anywhere else in the run is not taken. -/
def andHead (d : PauliAlgebra.DistinctWires) (rs : List RotSym) (src : Circ) :
    Option ((GExpr × GExpr × GExpr) × List RotSym) :=
  match matchCcx d true rs, firstGate src with
  | some ((a, b, t), rest), .CCX a' b' t' =>
      if a' == a && b' == b && t' == t then some ((a, b, t), rest) else none
  | _, _ => none

/-- What an `andHead` match is: a window match at the head of the run, and the run's first gate
is its Toffoli. -/
theorem andHead_spec {d : PauliAlgebra.DistinctWires} {rs rest : List RotSym} {src : Circ}
    {a b t : GExpr} (h : andHead d rs src = some ((a, b, t), rest)) :
    matchCcx d true rs = some ((a, b, t), rest) ∧ firstGate src = .CCX a b t := by
  unfold andHead at h
  split at h
  · rename_i a₀ b₀ t₀ rest₀ a' b' t' hm hf
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨hm, hf⟩
  · exact absurd h (by simp)

/-- **P5 on a run with its source gates and its read.**  Under `.andOpen`: the AND template where
`andHead` matches, then the rest of the run by `selectRunR` with the cat form's rules; the whole run
that way otherwise.  Under every other form, `selectRun`. -/
def selectRunSrc (ccz : Bool) (tof : TofForm) (read : Option GExpr)
    (d : PauliAlgebra.DistinctWires) (rs : List RotSym) (src : Circ) : List Tmpl :=
  match tof with
  | .andOpen =>
      match andHead d rs src with
      | some ((a, b, t), rest) => .andTel a b t :: selectRunR ccz .andOpen d read rest.length rest
      | none => selectRunR ccz .andOpen d read rs.length rs
  | tof => selectRun ccz tof d rs

theorem selectRunSrc_of_ne {ccz : Bool} {tof : TofForm} (h : tof ≠ .andOpen) (read : Option GExpr)
    (d : PauliAlgebra.DistinctWires) (rs : List RotSym) (src : Circ) :
    selectRunSrc ccz tof read d rs src = selectRun ccz tof d rs := by
  cases tof <;> first | rfl | exact absurd rfl h

/-- A block: the templates of one run, in order. -/
abbrev Block := List Tmpl

/-- The template IR. -/
abbrev TmplIR := List (Item Block)

/-- **P5** over a program. -/
def selectIR (R : RotIR) : TmplIR := Item.mapLeavesList (fun r => r.rots.map select) R

/-- The wire the first statement of a list measures, if it is a measurement. -/
def readOf : List (Item Run) → Option GExpr
  | .meas q _ :: _ => some q
  | _ => none

/-- A run reads `q`; any other statement is left as it is. -/
def setRead : Option GExpr → Item Run → Item Run
  | some q, .leaf r => .leaf ⟨r.rots, r.dist, r.src, some q⟩
  | _, i => i

mutual
/-- **The read of each run** (OCaml `Pass_select.run`): a run followed in its list by the
measurement of `q` reads `q`. -/
def markReadsL : List (Item Run) → List (Item Run)
  | [] => []
  | i :: rest => setRead (readOf rest) (markReadsI i) :: markReadsL rest

def markReadsI : Item Run → Item Run
  | .leaf r => .leaf r
  | .meas q k => .meas q k
  | .cond s b => .cond s (markReadsL b)
  | .embed o b => .embed o (markReadsL b)
  | .loop κ v lo hi b => .loop κ v lo hi (markReadsL b)
  | .ite p x y => .ite p (markReadsL x) (markReadsL y)
  | .call g as m => .call g as m
  | .condPar v n s q b => .condPar v n s q (markReadsL b)
end

/-- **P5** with the optional window rules, each run with its read. -/
def selectIRWith (ccz : Bool) (tof : TofForm) (R : RotIR) : TmplIR :=
  Item.mapLeavesList (fun r => selectRunSrc ccz tof r.read r.dist r.rots r.src) (markReadsL R)

theorem mapLeaves_setRead {L : Type} (f : Run → L)
    (hf : ∀ (r : Run) (q : GExpr), f ⟨r.rots, r.dist, r.src, some q⟩ = f r) :
    ∀ (o : Option GExpr) (i : Item Run), (setRead o i).mapLeaves f = i.mapLeaves f
  | none, _ => rfl
  | some q, .leaf r => by simp only [setRead, Item.mapLeaves, hf]
  | some _, .meas _ _ => rfl
  | some _, .cond _ _ => rfl
  | some _, .embed _ _ => rfl
  | some _, .loop _ _ _ _ _ => rfl
  | some _, .ite _ _ _ => rfl
  | some _, .call _ _ _ => rfl
  | some _, .condPar _ _ _ _ _ => rfl

mutual
/-- A leaf map that does not look at the read does not see `markReadsL`. -/
theorem mapLeaves_markReadsI {L : Type} (f : Run → L)
    (hf : ∀ (r : Run) (q : GExpr), f ⟨r.rots, r.dist, r.src, some q⟩ = f r) :
    ∀ i : Item Run, (markReadsI i).mapLeaves f = i.mapLeaves f
  | .leaf _ => rfl
  | .meas _ _ => rfl
  | .cond s b => by
      simp only [markReadsI, Item.mapLeaves, mapLeavesList_markReadsL f hf b]
  | .embed o b => by
      simp only [markReadsI, Item.mapLeaves, mapLeavesList_markReadsL f hf b]
  | .loop κ v lo hi b => by
      simp only [markReadsI, Item.mapLeaves, mapLeavesList_markReadsL f hf b]
  | .ite p x y => by
      simp only [markReadsI, Item.mapLeaves, mapLeavesList_markReadsL f hf x,
        mapLeavesList_markReadsL f hf y]
  | .call _ _ _ => rfl
  | .condPar v n s q b => by
      simp only [markReadsI, Item.mapLeaves, mapLeavesList_markReadsL f hf b]

theorem mapLeavesList_markReadsL {L : Type} (f : Run → L)
    (hf : ∀ (r : Run) (q : GExpr), f ⟨r.rots, r.dist, r.src, some q⟩ = f r) :
    ∀ is : List (Item Run), Item.mapLeavesList f (markReadsL is) = Item.mapLeavesList f is
  | [] => rfl
  | i :: rest => by
      simp only [markReadsL, Item.mapLeavesList_cons, mapLeaves_setRead f hf,
        mapLeaves_markReadsI f hf i, mapLeavesList_markReadsL f hf rest]
end

/-- A leaf map keeps which statements are measurements. -/
theorem readOf_mapLeavesList (g : Run → Run) :
    ∀ is : List (Item Run), readOf (Item.mapLeavesList g is) = readOf is
  | [] => rfl
  | i :: _ => by cases i <;> rfl

mutual
/-- **`markReadsL` commutes with a leaf map that keeps the read** (P4 is one). -/
theorem markReadsI_mapLeaves (g : Run → Run)
    (hg : ∀ (r : Run) (o : Option GExpr), setRead o (.leaf (g r)) =
    (setRead o (.leaf r)).mapLeaves g) :
    ∀ i : Item Run, markReadsI (i.mapLeaves g) = (markReadsI i).mapLeaves g
  | .leaf _ => rfl
  | .meas _ _ => rfl
  | .cond s b => by
      simp only [Item.mapLeaves, markReadsI, markReadsL_mapLeaves g hg b]
  | .embed o b => by
      simp only [Item.mapLeaves, markReadsI, markReadsL_mapLeaves g hg b]
  | .loop κ v lo hi b => by
      simp only [Item.mapLeaves, markReadsI, markReadsL_mapLeaves g hg b]
  | .ite p x y => by
      simp only [Item.mapLeaves, markReadsI, markReadsL_mapLeaves g hg x,
        markReadsL_mapLeaves g hg y]
  | .call _ _ _ => rfl
  | .condPar v n s q b => by
      simp only [Item.mapLeaves, markReadsI, markReadsL_mapLeaves g hg b]

theorem markReadsL_mapLeaves (g : Run → Run)
    (hg : ∀ (r : Run) (o : Option GExpr), setRead o (.leaf (g r)) =
    (setRead o (.leaf r)).mapLeaves g) : ∀ is : List (Item Run),
      markReadsL (Item.mapLeavesList g is) = Item.mapLeavesList g (markReadsL is)
  | [] => rfl
  | i :: rest => by
      have hs : ∀ (o : Option GExpr) (j : Item Run),
          setRead o (j.mapLeaves g) = (setRead o j).mapLeaves g := by
        intro o j
        cases j with
        | leaf r => exact hg r o
        | _ => cases o <;> rfl
      simp only [Item.mapLeavesList_cons, markReadsL, readOf_mapLeavesList,
        markReadsI_mapLeaves g hg i, hs, markReadsL_mapLeaves g hg rest]
end

/-- P4 by Toffoli form keeps a run's read. -/
theorem mergeRunW_setRead (tof : TofForm) (r : Run) (o : Option GExpr) :
    setRead o (.leaf (mergeRunW tof r)) = (setRead o (.leaf r)).mapLeaves (mergeRunW tof) := by
  cases o <;> cases tof <;> rfl

theorem selectIRWith_false (R : RotIR) : selectIRWith false .off R = selectIR R := by
  simp only [selectIRWith, selectIR, selectRunSrc, selectRun_false]
  exact mapLeavesList_markReadsL _ (fun _ _ ↦ rfl) R

/-- **P5 ∘ P4 ∘ P3.** -/
def toTmplIR (c : Circ) : Option TmplIR := (dict c).map (selectIR ∘ merge)

end FormalRV.Descent.Passes
