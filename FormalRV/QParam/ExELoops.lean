import FormalRV.QParam.ExELoops.Meaning

/-!
# Exercise E: the three loop constructors

This module proves the specification of `forRange`, `forRangeH` and `forRangeDown` at an abstract
body, trip count, environment and fuel, without unrolling at a number. `forRangeDown` elaborates as
an ascending loop over the reversed range (`elab_forRangeDown_as_unrollAsc`), and `forRange` and
`forRangeH`, which differ only in `seq` association, give the same channel
(`forRangeH_same_channel`), the same unitary on the measurement-free fragment
(`forRangeH_same_unitary`), the same cell schedule and depth (`cellsOf_unrollHead`,
`circLayerDepth_forRangeH_eq`) and the same cost expression (`costSym_forRange_eq_forRangeH`),
though they elaborate to different terms (`Elab.unrollAsc_ne_unrollHead`, the premise that makes
§4's agreement theorems non-trivial).

The specification is `FormalRV/QParam/SPECS.md` §E1. No obligation is discharged by `decide`,
`native_decide` or `rfl` on an instantiated program.

## The design answer

The `forRange`/`forRangeH` distinction is purely presentational: invisible to the state, the
unitary, the cost and the schedule, while forcing every parametric lemma to be proved twice, so one
ascending loop constructor suffices (finding E-2). `forRangeDown` is derivable at the cell level,
`unrollDown g n = unrollAsc (fun k => g (n - 1 - k)) n` (`unrollDown_eq_unrollAsc_rev`), but the
reflection lives in the environment: a `Circ`-to-`Circ` rewrite would need the body re-indexed by
`hi - 1 - v`, i.e. `Circ.substE` commuting with `Circ.instantiate`, which this development does not
have (E-4). So `forRangeDown` can stay only as sugar whose meaning is
`elab_forRangeDown_as_unrollAsc`.

## Structure

§1 is Layer 1, pure structure (`Circ = Circ`, no matrix, state or `dim`); §2 is Layer 2, the target
(`BaseCom`/`BaseUCom` only, no `Circ`); §3 the shipped lowering; §4 the composition (C-spec); §5 the
resource R-spec, independent of §1–§4, with counts through `Circ.costSymN` and depth through a
scheduler built here because the tree has none (E-1); §6 non-vacuity and negative controls; §7
the findings E-1 to E-8; §8 the verifier gate. The only `Circ`-consuming functions used are
`elabAt` (the shipped `Circ.instantiate`), `Circ.toBaseCom`, `Circ.costSymN`, `Circ.wires`, and
`cellsOf`, a static analysis of the syntax rather than a semantics; no other semantic rail (such as
`Circ.denote` or `Circ.runAt`) appears in a proof. The loop shapes, `unrollAsc`, `unrollHead`,
`unrollDown`, `downFrom` and their peel rules are reused from `QParam/Elab.lean`.

`ExELoops.Meaning` holds the first part of this development.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExE

open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval)
open FormalRV.QParam

/-! ## §5.2 The depth — a layering, because the tree has none

`FormalRV/QParam/Unitary.lean` §7 records the gap in terms:

  > **Not closed — depth.** … `Cost` is a five-field tally with no layering, and there is no
  > `Circ → layers` function in the tree at all.  A depth entry point … needs a schedule, and a
  > schedule needs `Circ.wires` per node plus a disjointness/`Nodup` rule.

§5.2 builds that schedule.  It is an ASAP (as-soon-as-possible) list scheduler over a program's
gate footprints — a `List (List Nat)`, one wire list per gate, in program order.  Nothing in §5.2.1
mentions `Circ`: it is list algebra, and it is where the parallelism obligation actually lives. -/

namespace Sched

/-! ### §5.2.1 The scheduler — `List (List Nat)` only -/

/-- The largest ready-time among a gate's wires.  `peak t [] = 0`. -/
def peak (t : Nat → Nat) : List Nat → Nat
  | []      => 0
  | w :: ws => max (t w) (peak t ws)

/-- Schedule one gate: every wire it touches advances to one past the latest of them; every other
wire is untouched.  **This is where parallelism comes from** — a gate on disjoint wires reads a
ready-time that the other gates never advanced. -/
def step (W : List Nat) (t : Nat → Nat) : Nat → Nat :=
  fun w => if w ∈ W then 1 + peak t W else t w

/-- The ASAP schedule of a gate sequence. -/
def run : List (List Nat) → (Nat → Nat) → (Nat → Nat)
  | [],     t => t
  | W :: l, t => run l (step W t)

/-- Every wire starts ready at time `0`. -/
def zeroT : Nat → Nat := fun _ => 0

/-- **The layer depth** of a gate sequence: the number of layers the ASAP schedule uses.  A `Nat`;
it never sees a `Circ`, a state or a matrix. -/
def layerDepth (l : List (List Nat)) : Nat := peak (run l zeroT) l.flatten

theorem peak_mem {t : Nat → Nat} {w : Nat} : ∀ {ws : List Nat}, w ∈ ws → t w ≤ peak t ws := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd h (by simp)
  | cons a l ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem peak_le {t : Nat → Nat} {m : Nat} : ∀ {ws : List Nat},
    (∀ w ∈ ws, t w ≤ m) → peak t ws ≤ m := by
  intro ws
  induction ws with
  | nil => intro _; exact Nat.zero_le _
  | cons a l ih =>
      intro h
      exact Nat.max_le.mpr
        ⟨h a (List.mem_cons_self ..), ih (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

theorem peak_append (t : Nat → Nat) : ∀ (a b : List Nat),
    peak t (a ++ b) = max (peak t a) (peak t b) := by
  intro a
  induction a with
  | nil => intro b; simp [peak]
  | cons x xs ih => intro b; simp only [List.cons_append, peak, ih, Nat.max_assoc]

theorem peak_congr {t₁ t₂ : Nat → Nat} : ∀ {ws : List Nat}, (∀ w ∈ ws, t₁ w = t₂ w) →
    peak t₁ ws = peak t₂ ws := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      simp only [peak, h a (List.mem_cons_self ..),
        ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem run_append : ∀ (l₁ l₂ : List (List Nat)) (t : Nat → Nat),
    run (l₁ ++ l₂) t = run l₂ (run l₁ t) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ t; rfl
  | cons W l ih => intro l₂ t; simp only [List.cons_append, run, ih]

/-- A wire nobody touches keeps its ready-time. -/
theorem run_outside : ∀ (l : List (List Nat)) (t : Nat → Nat) (w : Nat),
    w ∉ l.flatten → run l t w = t w := by
  intro l
  induction l with
  | nil => intro t w _; rfl
  | cons W rest ih =>
      intro t w hw
      simp only [List.flatten_cons, List.mem_append, not_or] at hw
      rw [run, ih _ _ hw.2, step, ite_eq_right hw.1]

/-- **Locality — the lemma parallelism rests on.**  The schedule of a gate sequence, restricted to
the wires it touches, depends only on the initial ready-times of those wires.  ⇒ two gate sequences
on disjoint wires cannot see each other. -/
theorem run_congr : ∀ (l : List (List Nat)) (t₁ t₂ : Nat → Nat),
    (∀ w ∈ l.flatten, t₁ w = t₂ w) → ∀ w ∈ l.flatten, run l t₁ w = run l t₂ w := by
  intro l
  induction l with
  | nil => intro t₁ t₂ _ w hw; exact absurd hw (by simp)
  | cons W rest ih =>
      intro t₁ t₂ h w hw
      simp only [List.flatten_cons, List.mem_append] at h hw
      have hW : ∀ x ∈ W, t₁ x = t₂ x := fun x hx => h x (Or.inl hx)
      have hpk : peak t₁ W = peak t₂ W := peak_congr hW
      have hstep : ∀ x ∈ rest.flatten, step W t₁ x = step W t₂ x := by
        intro x hx
        by_cases hxW : x ∈ W
        · simp only [step, ite_eq_left hxW, hpk]
        · simp only [step, ite_eq_right hxW]; exact h x (Or.inr hx)
      rcases hw with hw | hw
      · by_cases hrest : w ∈ rest.flatten
        · exact ih _ _ hstep w hrest
        · rw [run, run, run_outside _ _ _ hrest, run_outside _ _ _ hrest,
            step, step, ite_eq_left hw, ite_eq_left hw, hpk]
      · exact ih _ _ hstep w hw

/-- **Disjoint supports ⇒ the depths do not add, they max.**  ∀ two gate sequences whose
wire sets are disjoint.  This is the entire content of "gates on disjoint wires share a layer", and
every parallelism claim below is a corollary. -/
theorem layerDepth_append_of_disjoint (l₁ l₂ : List (List Nat))
    (hdisj : ∀ w ∈ l₁.flatten, w ∉ l₂.flatten) :
    layerDepth (l₁ ++ l₂) = max (layerDepth l₁) (layerDepth l₂) := by
  have hone : ∀ w ∈ l₁.flatten, run l₂ (run l₁ zeroT) w = run l₁ zeroT w :=
    fun w hw => run_outside l₂ _ w (hdisj w hw)
  have hzero : ∀ w ∈ l₂.flatten, run l₁ zeroT w = zeroT w := by
    intro w hw
    refine run_outside l₁ zeroT w ?_
    intro hc
    exact hdisj w hc hw
  have htwo : ∀ w ∈ l₂.flatten, run l₂ (run l₁ zeroT) w = run l₂ zeroT w :=
    run_congr l₂ _ _ hzero
  simp only [layerDepth, List.flatten_append, run_append, peak_append]
  rw [peak_congr hone, peak_congr htwo]

/-- **A shared wire serialises.**  If every gate touches wire `q`, the schedule advances `q`
by at least one layer per gate. -/
theorem run_shared_ge (q : Nat) : ∀ (l : List (List Nat)), (∀ W ∈ l, q ∈ W) →
    ∀ t : Nat → Nat, t q + l.length ≤ run l t q := by
  intro l
  induction l with
  | nil => intro _ t; simp [run]
  | cons W rest ih =>
      intro h t
      have hq : q ∈ W := h W (List.mem_cons_self ..)
      have hpk : t q ≤ peak t W := peak_mem hq
      have hstep : 1 + t q ≤ step W t q := by
        simp only [step, ite_eq_left hq]
        omega
      have hrec := ih (fun X hX => h X (List.mem_cons_of_mem _ hX)) (step W t)
      show t q + (W :: rest).length ≤ run rest (step W t) q
      simp only [List.length_cons]
      omega

/-- **The `I1` case — no parallelism at all.**  If every gate touches a common wire, the depth
is at least the gate count.  ∀ gate sequence, ∀ shared wire. -/
theorem length_le_layerDepth (q : Nat) (l : List (List Nat)) (h : ∀ W ∈ l, q ∈ W) :
    l.length ≤ layerDepth l := by
  cases l with
  | nil => simp [layerDepth, peak]
  | cons W rest =>
      have hq : q ∈ (W :: rest).flatten := by
        simp only [List.flatten_cons, List.mem_append]
        exact Or.inl (h W (List.mem_cons_self ..))
      have h1 : zeroT q + (W :: rest).length ≤ run (W :: rest) zeroT q := run_shared_ge q _ h zeroT
      have h2 : run (W :: rest) zeroT q ≤ layerDepth (W :: rest) := peak_mem hq
      simp only [zeroT, Nat.zero_add] at h1
      omega

/-- **The `B2` case, exactly.**  A chain of single-wire gates on one wire has depth equal to
its length — `n` gates, `n` layers.  The deliberate contrast to the parallel band. -/
theorem layerDepth_of_all_singleton (q : Nat) : ∀ (l : List (List Nat)), (∀ W ∈ l, W = [q]) →
    layerDepth l = l.length := by
  intro l h
  have hrun : ∀ (l' : List (List Nat)), (∀ W ∈ l', W = [q]) →
      ∀ t : Nat → Nat, run l' t q = t q + l'.length := by
    intro l'
    induction l' with
    | nil => intro _ t; simp [run]
    | cons W rest ih =>
        intro hW t
        have hq : W = [q] := hW W (List.mem_cons_self ..)
        subst hq
        rw [run, ih (fun X hX => hW X (List.mem_cons_of_mem _ hX)) (step [q] t)]
        have : step [q] t q = t q + 1 := by
          simp only [step, ite_eq_left (List.mem_cons_self ..), peak]
          omega
        simp only [this, List.length_cons]
        omega
  have hflat : ∀ w ∈ l.flatten, w = q := by
    intro w hw
    obtain ⟨W, hW, hwW⟩ := List.mem_flatten.mp hw
    rw [h W hW] at hwW
    simpa using hwW
  cases l with
  | nil => simp [layerDepth, peak]
  | cons W rest =>
      have hq : q ∈ (W :: rest).flatten := by
        simp only [List.flatten_cons, List.mem_append]
        rw [h W (List.mem_cons_self ..)]
        exact Or.inl (List.mem_cons_self ..)
      have hle : layerDepth (W :: rest) ≤ run (W :: rest) zeroT q :=
        peak_le (fun w hw => by rw [hflat w hw])
      have hge : run (W :: rest) zeroT q ≤ layerDepth (W :: rest) := peak_mem hq
      have := hrun (W :: rest) h zeroT
      simp only [zeroT, Nat.zero_add] at this
      omega

/-- A single gate is one layer.  Not `rfl`: `step` decides `w ∈ W`, and at an abstract wire `q`
the test `q ∈ [q]` does not reduce definitionally — which is exactly why this is a theorem and why
none of the depth claims in this file is a closed-term evaluation. -/
theorem layerDepth_single (q : Nat) : layerDepth [[q]] = 1 := by
  have h := layerDepth_of_all_singleton q [[q]] (by intro W hW; simpa using hW)
  simpa using h

/-! ### §5.2.2 The loop's gate sequence — concatenation over trips -/

/-- The gate sequence of `n` trips, in ascending index order. -/
def concatUpto (cs : Nat → List (List Nat)) : Nat → List (List Nat)
  | 0     => []
  | n + 1 => concatUpto cs n ++ cs n

/-- The largest of the first `n` values — the depth an `n`-trip loop reaches when its trips are
pairwise disjoint. -/
def maxUpto (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => max (maxUpto f n) (f n)

theorem concatUpto_shift (cs : Nat → List (List Nat)) :
    ∀ n, cs 0 ++ concatUpto (fun j => cs (j + 1)) n = concatUpto cs (n + 1) := by
  intro n
  induction n with
  | zero => simp [concatUpto]
  | succ n ih =>
      show cs 0 ++ (concatUpto (fun j => cs (j + 1)) n ++ cs (n + 1)) = _
      rw [← List.append_assoc, ih]
      rfl

theorem mem_flatten_concatUpto (cs : Nat → List (List Nat)) (w : Nat) :
    ∀ n, w ∈ (concatUpto cs n).flatten ↔ ∃ i < n, w ∈ (cs i).flatten := by
  intro n
  induction n with
  | zero => simp [concatUpto]
  | succ n ih =>
      show w ∈ (concatUpto cs n ++ cs n).flatten ↔ _
      rw [List.flatten_append, List.mem_append, ih]
      constructor
      · rintro (⟨i, hi, hw⟩ | hw)
        · exact ⟨i, by omega, hw⟩
        · exact ⟨n, by omega, hw⟩
      · rintro ⟨i, hi, hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact Or.inl ⟨i, hi', hw⟩
        · exact Or.inr hw

theorem mem_concatUpto (cs : Nat → List (List Nat)) (W : List Nat) :
    ∀ n, W ∈ concatUpto cs n → ∃ i < n, W ∈ cs i := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [concatUpto])
  | succ n ih =>
      intro h
      rcases List.mem_append.mp h with h' | h'
      · obtain ⟨i, hi, hw⟩ := ih h'
        exact ⟨i, by omega, hw⟩
      · exact ⟨n, by omega, h'⟩

theorem length_concatUpto (cs : Nat → List (List Nat)) (m : Nat) (h : ∀ k, (cs k).length = m) :
    ∀ n, (concatUpto cs n).length = n * m := by
  intro n
  induction n with
  | zero => simp [concatUpto]
  | succ n ih =>
      show (concatUpto cs n ++ cs n).length = _
      rw [List.length_append, ih, h n]
      ring

/-- **The `B1` case — pairwise-disjoint trips do not add depth.**  ∀ trip count, at an
abstract per-trip gate sequence: if no two trips share a wire, the loop's depth is the largest
single trip's depth, not the sum.  **This is the entire parallelism claim of the E1 spec.** -/
theorem layerDepth_concatUpto_of_disjoint (cs : Nat → List (List Nat))
    (hdisj : ∀ i j, i ≠ j → ∀ w ∈ (cs i).flatten, w ∉ (cs j).flatten) :
    ∀ n, layerDepth (concatUpto cs n) = maxUpto (fun k => layerDepth (cs k)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show layerDepth (concatUpto cs n ++ cs n) = _
      rw [layerDepth_append_of_disjoint _ _ ?_, ih]
      · rfl
      · intro w hw
        obtain ⟨i, hi, hwi⟩ := (mem_flatten_concatUpto cs w n).mp hw
        exact hdisj i n (by omega) w hwi

/-- `maxUpto` of a constant is that constant, from the first trip on.  Turns the previous theorem
into a number for the uniform case. -/
theorem maxUpto_const (d : Nat) : ∀ n, maxUpto (fun _ => d) (n + 1) = d := by
  intro n
  induction n with
  | zero => simp [maxUpto]
  | succ n ih => show max (maxUpto (fun _ => d) (n + 1)) d = d; rw [ih]; omega

end Sched

/-! ### §5.2.3 The bridge — a `Circ`'s gate sequence

`cellsOf` is a static analysis of the syntax, `Circ → Option (List (List Nat))`: one wire list per
gate, in program order. The `.ctrl` arm adds the control wire, and the `.cif` arm the condition
wire, to every cell of the body, because each gate of the body uses that wire. The result is `none`
on `.call` and `.prim`, so a gadget that was not inlined is never counted as free.

The loop arms follow those of `Circ.wires` (`FormalRV/QParam/GateLang/GuardsAndSemantics.lean`), but
their agreement with the elaborated circuit is not proved. Every depth theorem in this file is
stated on the elaborated circuit, which has no loop node. Do not rely on `cellsOf` of an
un-elaborated loop. (Finding **E-1**.) -/

/-- **The gate sequence of a circuit** — one wire list per gate, in program order. -/
def cellsOf (aenv : ArrEnv) : Circ → VarEnv → Option (List (List Nat))
  | .skip,        _   => some []
  | .X q,         env => some [[q.eval env aenv]]
  | .CX a b,      env => some [[a.eval env aenv, b.eval env aenv]]
  | .CCX a b c,   env => some [[a.eval env aenv, b.eval env aenv, c.eval env aenv]]
  | .H q,         env => some [[q.eval env aenv]]
  | .Rz q _,      env => some [[q.eval env aenv]]
  | .measure q c, env => some [[q.eval env aenv, c.eval env aenv]]
  | .cif c b,     env =>
      (cellsOf aenv b env).map
        (fun cs => [c.eval env aenv] :: cs.map (fun W => c.eval env aenv :: W))
  | .ctrl q b,    env =>
      (cellsOf aenv b env).map (fun cs => cs.map (fun W => q.eval env aenv :: W))
  | .embed o b,   env =>
      (cellsOf aenv b env).map (fun cs => cs.map (fun W => W.map (fun w => o.eval env aenv + w)))
  | .ite p a b,   env =>
      if p.eval env aenv then cellsOf aenv a env else cellsOf aenv b env
  | .seq a b,     env =>
      match cellsOf aenv a env, cellsOf aenv b env with
      | some x, some y => some (x ++ y)
      | _, _ => none
  | .forRange v lo hi b, env =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, cellsOf aenv b ((v, lo.eval env aenv + k) :: env) with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .forRangeH v lo hi b, env =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match cellsOf aenv b ((v, lo.eval env aenv + k) :: env), acc with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .forRangeDown v hi b, env =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, cellsOf aenv b ((v, k) :: env) with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .cifPar v n c q b, env =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          match acc, (if q.eval ((v, k) :: env) aenv then
              (cellsOf aenv b ((v, k) :: env)).map (fun cs =>
                [c.eval ((v, k) :: env) aenv] :: cs.map (fun W => c.eval ((v, k) :: env) aenv :: W))
            else some []) with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .call _ _ _,    _   => none
  | .prim _ _,    _   => none

/-- **The depth of a circuit** — `Circ → Option Nat`.  The R-spec's depth column, on the canonical
resource path: elaborate first, then schedule. -/
def circLayerDepth (aenv : ArrEnv) (env : VarEnv) (c : Circ) : Option Nat :=
  (cellsOf aenv c env).map Sched.layerDepth

/-- **The refusal is live.**  An un-inlined gadget call has no gate sequence and therefore no
depth — it is never silently reported as zero.  (`Circ.wires` reports `[]` for a `.call`, which is
exactly the vacuity `WiresFootprint.lean` §7 is built around; `cellsOf` refuses instead.) -/
theorem cellsOf_call (aenv : ArrEnv) (env : VarEnv) (n : String) (args : List GExpr) :
    cellsOf aenv (.call n args MapExpr.idM) env = none := rfl

theorem circLayerDepth_call (aenv : ArrEnv) (env : VarEnv) (n : String) (args : List GExpr) :
    circLayerDepth aenv env (.call n args MapExpr.idM) = none := rfl

theorem cellsOf_seq (aenv : ArrEnv) (env : VarEnv) (a b : Circ) (x y : List (List Nat))
    (ha : cellsOf aenv a env = some x) (hb : cellsOf aenv b env = some y) :
    cellsOf aenv (a ⨾ b) env = some (x ++ y) := by
  show (match cellsOf aenv a env, cellsOf aenv b env with
        | some x, some y => some (x ++ y) | _, _ => none) = _
  rw [ha, hb]

/-- The ascending unrolling's gate sequence is the concatenation over trips. -/
theorem cellsOf_unrollAsc (aenv : ArrEnv) (env : VarEnv) (g : Nat → Circ)
    (cs : Nat → List (List Nat)) (h : ∀ k, cellsOf aenv (g k) env = some (cs k)) :
    ∀ n, cellsOf aenv (unrollAsc g n) env = some (Sched.concatUpto cs n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      exact cellsOf_seq aenv env _ _ _ _ ih (h n)

/-- **…and so is the head-first unrolling's — the same list.**  The two ascending loops do not
merely have the same count, they have the same gate sequence; so every schedule-derived quantity
(depth, layer widths, qubit-time) agrees too, by construction. -/
theorem cellsOf_unrollHead (aenv : ArrEnv) (env : VarEnv) :
    ∀ (n : Nat) (g : Nat → Circ) (cs : Nat → List (List Nat)),
      (∀ k, cellsOf aenv (g k) env = some (cs k)) →
      cellsOf aenv (unrollHead g n) env = some (Sched.concatUpto cs n) := by
  intro n
  induction n with
  | zero => intro g cs _; rfl
  | succ n ih =>
      intro g cs h
      rw [unrollHead_succ]
      rw [cellsOf_seq aenv env _ _ _ _ (h 0)
        (ih (fun k => g (k + 1)) (fun j => cs (j + 1)) (fun k => h (k + 1)))]
      rw [Sched.concatUpto_shift]

/-- **The two ascending loops have the same depth.**  The third strength of the design
answer, and the one on the resource path: same gate sequence ⇒ same schedule ⇒ same depth, at
∀ trip count, ∀ environment, abstract body. -/
theorem circLayerDepth_forRangeH_eq (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cs : Nat → List (List Nat))
    (h : ∀ k, cellsOf aenv (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env
        = some (cs k)) :
    circLayerDepth aenv env (elabAt genv aenv (f + 1) env (.forRange v lo hi b))
      = circLayerDepth aenv env (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) := by
  rw [elab_forRange_at genv aenv f env v lo hi b n hn,
    elab_forRangeH_at genv aenv f env v lo hi b n hn, circLayerDepth, circLayerDepth,
    cellsOf_unrollAsc aenv env _ cs h n, cellsOf_unrollHead aenv env n _ cs h]

/-! ### §5.2.4 The two sides of the parallelism spec, as theorems about real gadgets -/

/-- **`B1` — `n` gates, depth `1`.**  The parallel Hadamard band: `for i in 0..<n do H(base+i)`
elaborated at an abstract `base` and an abstract `n`, with the loop binder distinct from the base
parameter.  Its gate sequence has `n` gates and its ASAP depth is `1`, for every `n ≥ 1`.

The wire-disjointness is not assumed: it is discharged from `base + i ≠ base + j`, which is the
obligation the spec says "*is* the obligation". -/
theorem hBand_depth_one (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    circLayerDepth aenv env (unrollAsc (fun k => Circ.H (.lit (base + k))) (n + 1)) = some 1 := by
  have hcell : ∀ k, cellsOf aenv (Circ.H (GExpr.lit (base + k))) env = some [[base + k]] :=
    fun _ => rfl
  have hdisj : ∀ i j, i ≠ j → ∀ w ∈ ([[base + i]] : List (List Nat)).flatten,
      w ∉ ([[base + j]] : List (List Nat)).flatten := by
    intro i j hij w hw hw'
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw hw'
    omega
  have hone : (fun k => Sched.layerDepth ([[base + k]] : List (List Nat))) = (fun _ => 1) := by
    funext k
    exact Sched.layerDepth_single _
  rw [circLayerDepth, cellsOf_unrollAsc aenv env _ (fun k => [[base + k]]) hcell (n + 1),
    Option.map_some]
  congr 1
  rw [Sched.layerDepth_concatUpto_of_disjoint _ hdisj (n + 1), hone]
  exact Sched.maxUpto_const 1 n

/-- The same band's gate count is `n` — so "`n` gates, depth 1" is one theorem, not a slogan. -/
theorem hBand_gate_count (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    (cellsOf aenv (unrollAsc (fun k => Circ.H (.lit (base + k))) n) env).map List.length
      = some n := by
  have hcell : ∀ k, cellsOf aenv (Circ.H (GExpr.lit (base + k))) env = some [[base + k]] :=
    fun _ => rfl
  rw [cellsOf_unrollAsc aenv env _ (fun k => [[base + k]]) hcell n, Option.map_some]
  congr 1
  rw [Sched.length_concatUpto _ 1 (fun _ => rfl) n]
  omega

/-- **`B2` / `I1` — `n` gates, depth `n`.**  The same loop shape, same trip count, with the
body on one wire (the phase ladder of spec §B2, and the abstract shape of the carry chain of §I1).
Its depth is `n`, not `1`.

⇒ The parallelism claim is attributable: it comes from the wire-disjointness and from nothing else.
Two loops with identical structure and identical gate counts have depths `1` and `n`. -/
theorem sameWire_ladder_depth_n (aenv : ArrEnv) (env : VarEnv) (q n : Nat) :
    circLayerDepth aenv env (unrollAsc (fun _ => Circ.H (.lit q)) n) = some n := by
  have hcell : ∀ k : Nat, cellsOf aenv (Circ.H (GExpr.lit q)) env = some [[q]] := fun _ => rfl
  rw [circLayerDepth, cellsOf_unrollAsc aenv env _ (fun _ => [[q]]) hcell n, Option.map_some]
  congr 1
  rw [Sched.layerDepth_of_all_singleton q _ ?_, Sched.length_concatUpto _ 1 (fun _ => rfl) n]
  · omega
  · intro W hW
    obtain ⟨i, _, hWi⟩ := Sched.mem_concatUpto _ W n hW
    simpa using hWi

/-- **The general lower bound — A shared wire costs `n · depth b`.**  Not restricted to
single-gate bodies: if every gate of every trip touches a common wire, the loop's depth is at least
the total gate count, which is `n` times the per-trip gate count.  ∀ trip count, abstract body. -/
theorem loop_depth_ge_of_shared_wire (q : Nat) (cs : Nat → List (List Nat)) (m : Nat)
    (hlen : ∀ k, (cs k).length = m) (hshared : ∀ k, ∀ W ∈ cs k, q ∈ W) (n : Nat) :
    n * m ≤ Sched.layerDepth (Sched.concatUpto cs n) := by
  have h : ∀ W ∈ Sched.concatUpto cs n, q ∈ W := by
    intro W hW
    obtain ⟨i, _, hWi⟩ := Sched.mem_concatUpto cs W n hW
    exact hshared i W hWi
  have := Sched.length_le_layerDepth q (Sched.concatUpto cs n) h
  rw [Sched.length_concatUpto cs m hlen n] at this
  exact this

/-! ### §5.2.5 The R-spec on a source-level loop — `n` gates, depth `1`, both parametric

§5.2.4 is stated on the elaborated band.  §5.2.5 states the same thing about the source gadget, so
the claim is about the resource path as a whole: `elab → cellsOf → layerDepth` for the depth, and
`elab-free costSymN → CostExpr.eval` for the count. -/

/-- **The headline R-spec.**  For the spec's own §B1 gadget, at ∀ base, ∀ width `n+1`,
∀ environment, ∀ fuel, ∀ identifiers with the binder distinct from the base parameter:

  * the source loop elaborates to a band of exactly `n+1` gates, and
  * the ASAP depth of that band is `1`.

Nothing is instantiated; the disjointness that gives depth `1` is discharged from `base+i ≠ base+j`
and from nothing else. -/
theorem hBandLoop_count_and_depth (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n + 1) :
    (cellsOf aenv (elabAt genv aenv (f + 2) env
        (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))) env).map List.length
        = some (n + 1)
      ∧ circLayerDepth aenv env (elabAt genv aenv (f + 2) env
          (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))) = some 1 := by
  rw [elab_hBandLoop genv aenv f env bv nv iv hne, hb, hn]
  exact ⟨hBand_gate_count aenv env base (n + 1), hBand_depth_one aenv env base n⟩

/-- **…and the same count through the shipped symbolic cost walk.**  `n` Clifford gates and
nothing else, as an expression in the width parameter, evaluated at ∀ `n`.

Note the fuel: `0`.  The count must be taken on the parametric term — elaborating first would
unroll the loop at a concrete width and destroy the ∀-quantifier the R-spec is made of. -/
theorem hBandLoop_cost (bv nv iv : String) (env : VarEnv) (aenv : ArrEnv) (genv : GadgetEnv)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    circCostSym? (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))
          env genv aenv 0
        = some (CostExpr.sum iv (.lit 0) (.var nv) (CostExpr.lit { cliff := 1 }))
      ∧ (CostExpr.sum iv (.lit 0) (.var nv) (CostExpr.lit { cliff := 1 })).eval env aenv
        = { cliff := n } := by
  refine ⟨circCostSym?_forRange iv (.lit 0) (.var nv) _ _ env genv aenv rfl, ?_⟩
  rw [eval_sum_const iv (.lit 0) (.var nv) _ env aenv { cliff := 1 } n
    (by simp only [nexpr_eval, Nat.sub_zero]; exact hn) (fun _ => rfl)]
  exact scale_cliff_one n

/-! # §6. Non-vacuity and the attributable negative controls -/

/-- **The scheduler is not degenerate.**  A single gate has depth `1`, and the empty program has
depth `0` — so `layerDepth` is not the constant `0` that would make every parallelism theorem
vacuous. -/
theorem layerDepth_nondegenerate (q : Nat) :
    Sched.layerDepth [] = 0 ∧ Sched.layerDepth [[q]] = 1 := ⟨rfl, Sched.layerDepth_single q⟩

/-- **The aliasing hazard of the `A` clause, witnessed.**  A body that ignores the loop index
puts every trip on the same wires.  The spec's `A` clause ("bodies do not alias each other's
ancillas across trips") is therefore not automatic, and the failure is silent: the program
elaborates, lowers, and costs exactly as the disjoint one does — only the depth differs, `n`
against `1`.

Stated as one theorem so the separation is attributable to the body's index-dependence and to
nothing else: same loop constructor, same trip count, same gate count, different depth. -/
theorem index_blind_body_aliases (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    circLayerDepth aenv env (unrollAsc (fun k => Circ.H (.lit (base + k))) (n + 1)) = some 1
      ∧ circLayerDepth aenv env (unrollAsc (fun _ => Circ.H (.lit base)) (n + 1)) = some (n + 1)
      ∧ (cellsOf aenv (unrollAsc (fun k => Circ.H (.lit (base + k))) (n + 1)) env).map List.length
          = some (n + 1)
      ∧ (cellsOf aenv (unrollAsc (fun _ => Circ.H (.lit base)) (n + 1)) env).map List.length
          = some (n + 1) := by
  refine ⟨hBand_depth_one aenv env base n, sameWire_ladder_depth_n aenv env base (n + 1),
    hBand_gate_count aenv env base (n + 1), ?_⟩
  have hcell : ∀ k : Nat, cellsOf aenv (Circ.H (GExpr.lit base)) env = some [[base]] :=
    fun _ => rfl
  rw [cellsOf_unrollAsc aenv env _ (fun _ => [[base]]) hcell (n + 1), Option.map_some]
  congr 1
  rw [Sched.length_concatUpto _ 1 (fun _ => rfl) (n + 1)]
  omega

/-- **The `A` principle is not vacuous.**  Its hypothesis is satisfiable at an abstract
invariant and abstract cells: the identity chain preserves everything.  (Without this, §2.2 could
be a true statement about an empty class of loops.) -/
theorem comAsc_preserves_inhabited {dim : Nat} (Clean : DensityMat dim → Prop) (n : Nat)
    (ρ : DensityMat dim) (h : Clean ρ) : Clean (c_eval (comAsc (fun _ => Com.cskip) n) ρ) :=
  comAsc_preserves Clean (fun _ => Com.cskip) (fun _ _ hc => hc) n ρ h

/-- The per-trip cell of the loop `for v in lo ..< hi do H v`, named once and shared by the three
inhabitation witnesses below. -/
private theorem H_body_cell {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo : GExpr) (k : Nat) :
    Circ.toBaseCom aenv dim
        (elabAt genv aenv (f + 1) ((v, lo.eval env aenv + k) :: env) (Circ.H (.var v))) env off
      = some (Com.embedU (BaseUCom.H (off + (lo.eval env aenv + k)))) := by
  have hm : (GExpr.var v).eval ((v, lo.eval env aenv + k) :: env) aenv = lo.eval env aenv + k := by
    simp [nexpr_eval, List.find?]
  rw [elab_H, hm]
  rfl

/-- **The C-spec is not vacuous.**  All the hypotheses of §4 are jointly satisfiable at
abstract parameters: a real parametric loop over a real gate, at ∀ width, ∀ base, ∀ trip count,
∀ environment, ∀ offset, ∀ fuel — with the cells named, so the conclusion has content. -/
theorem forRange_lowers_inhabited {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    Circ.toBaseCom aenv dim
        (elabAt genv aenv (f + 2) env (.forRange v lo hi (Circ.H (.var v)))) env off
      = some (comAsc (fun k => Com.embedU (BaseUCom.H (off + (lo.eval env aenv + k)))) n) :=
  forRange_lowers genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _
    (fun k => H_body_cell genv aenv f env off v lo k)

/-- **The design answer is not vacuous, channel form.**  Every hypothesis of
`forRangeH_same_channel` is met on a real parametric loop, at ∀ `dim`, ∀ trip count, ∀ environment,
∀ offset, ∀ fuel.  Without this, "the two loops have the same channel" could be a true statement
about an empty class of loops. -/
theorem forRangeH_same_channel_inhabited {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    ∃ CA CH : BaseCom dim,
      Circ.toBaseCom aenv dim
            (elabAt genv aenv (f + 2) env (.forRange v lo hi (Circ.H (.var v)))) env off = some CA
        ∧ Circ.toBaseCom aenv dim
            (elabAt genv aenv (f + 2) env (.forRangeH v lo hi (Circ.H (.var v)))) env off = some CH
        ∧ c_eval CA = c_eval CH :=
  forRangeH_same_channel genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _
    (fun k => H_body_cell genv aenv f env off v lo k)

/-- **…and unitary form.**  Both hypotheses of `forRangeH_same_unitary` — the lowering and the
extraction — are met at once, so the one-call entry point `circUnitary?` really does return a named
unitary for both spellings, and the two matrices really are equal. -/
theorem forRangeH_same_unitary_inhabited {dim : Nat} (hd : 0 < dim) (genv : GadgetEnv)
    (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    circUnitary? dim (.forRange v lo hi (Circ.H (.var v))) env off genv aenv (f + 2)
        = some (ucAsc (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n)
      ∧ circUnitary? dim (.forRangeH v lo hi (Circ.H (.var v))) env off genv aenv (f + 2)
        = some (ucHead (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n)
      ∧ uc_eval (ucAsc (dim := dim) (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n)
        = uc_eval (ucHead (dim := dim) (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n) :=
  forRangeH_same_unitary hd genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _ _
    (fun k => H_body_cell genv aenv f env off v lo k) (fun _ => rfl)

/-- **The zero-trip case is computed, not omitted.**  At `n = 0` all three loops lower to
`Com.cskip`, whose channel is the identity — true, and the case where every `S` claim degenerates.
This is the `N` clause's "false at: `n = 0`" made explicit rather than hidden. -/
theorem loops_zero_trip_lower {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (h0 : hi.eval env aenv - lo.eval env aenv = 0) (h0' : hi.eval env aenv = 0) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRange v lo hi b)) env off
        = some (Com.cskip : BaseCom dim)
      ∧ Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) env off
        = some (Com.cskip : BaseCom dim)
      ∧ Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeDown v hi b)) env off
        = some (Com.cskip : BaseCom dim) := by
  obtain ⟨ha, hh, hd⟩ := elab_loops_zero_trip genv aenv f env v lo hi b h0 h0'
  exact ⟨by rw [ha]; rfl, by rw [hh]; rfl, by rw [hd]; rfl⟩

/-- **The resource entry point refuses an un-inlined loop body.**  A loop whose body is a
gadget call has no symbolic cost — so a loop can never report a cost of `0` because its body was
never inlined. -/
theorem circCostSym?_forRange_call_none (v : String) (lo hi : GExpr) (nm : String)
    (args : List GExpr) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? (.forRange v lo hi (.call nm args MapExpr.idM)) env genv aenv 0 = none := rfl

/-- …and so does the depth entry point, on the same term. -/
theorem circLayerDepth_forRange_call_none (v : String) (lo hi : GExpr) (nm : String)
    (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n + 1) :
    circLayerDepth aenv env (.forRange v lo hi (.call nm args MapExpr.idM)) = none := by
  show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => match acc, cellsOf aenv (Circ.call nm args MapExpr.idM)
      ((v, lo.eval env aenv + k) :: env) with | some x, some y => some (x ++ y) | _, _ => none)
      (some [])).map Sched.layerDepth = none
  rw [hn]
  have hnone : ∀ (l : List Nat) (a : Option (List (List Nat))),
      l.foldl (fun acc k =>
        match acc, cellsOf aenv (Circ.call nm args MapExpr.idM)
          ((v, lo.eval env aenv + k) :: env) with
        | some x, some y => some (x ++ y) | _, _ => none) a
        = if l = [] then a else none := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons k ks ih =>
        intro a
        rw [List.foldl_cons]
        have : (match a, cellsOf aenv (Circ.call nm args MapExpr.idM)
          ((v, lo.eval env aenv + k) :: env) with
                | some x, some y => some (x ++ y) | _, _ => none) = none := by
          cases a <;> rfl
        rw [this, ih none]
        cases ks <;> simp
  rw [List.range_succ, hnone]
  simp

/-! # §7. Findings

Each entry names the theorem of this file that shows it, or says that it is a reading of the source.

* **E-1. Depth.** `Cost` is a tally (`t`, `toff`, `cliff`, `rot`, `meas`) and carries no layering.
  §5.2 supplies depth for loops: `Sched.layerDepth` is an ASAP scheduler over gate footprints,
  `cellsOf` extracts the footprints of a `Circ`, and `Sched.layerDepth_append_of_disjoint` is the
  parallelism theorem. Three things are not proved:
  (i) `layerDepth` is not shown subadditive, which a general upper bound "depth of a loop
      `≤ n · depth b`" would need. The disjoint case (`layerDepth_concatUpto_of_disjoint`) and the
      shared single-wire case (`sameWire_ladder_depth_n`) are exact. The general shared case is a
      lower bound (`loop_depth_ge_of_shared_wire`).
  (ii) The loop arms of `cellsOf` are not shown to agree with the elaborated form. The theorems here
       go through `elabAt` first.
  (iii) `cellsOf` reads a `.ctrl` or `.cif` body as a sequence of cells that each carry the control
        wire, while `Circ.toBaseCom` lowers a `.ctrl` to a single `Com.embedU`. For that constructor
        the scheduler models the source and not the lowered term.

* **E-2. `forRangeH` and `forRange` agree in every semantics and cost of this file.** They have the
  same channel (`forRangeH_same_channel`, without a side condition and with measured bodies
  included), the same unitary (`forRangeH_same_unitary`), the same gate sequence and depth
  (`cellsOf_unrollHead`, `circLayerDepth_forRangeH_eq`) and the same cost expression
  (`costSym_forRange_eq_forRangeH`, by `rfl`). They differ in the association of `Circ.instantiate`
  (`Elab.unrollAsc_ne_unrollHead`), so a parametric lemma needs two inductions: `unrollHead_succ`
  peels the front and `unrollAsc_succ` the back. `comHead_preserves` shows the alternative, which
  transports the ascending lemma by `c_eval_comAsc_eq_comHead`. See also defect D4 in
  `Ex1ParallelH.lean`.

* **E-3. `forRangeDown` is a re-indexing.** `unrollDown_eq_unrollAsc_rev` states
  `unrollDown g n = unrollAsc (fun k => g (n-1-k)) n` for every cell function. So a theorem about
  descending loops follows from the ascending one, as in `toBaseCom_unrollDown`.

* **E-4. The re-indexing is not performed in the source.** The reflection `k ↦ n-1-k` lives in the
  environment, where the binder is bound to `n-1-k`. Rewriting `forRangeDown v hi b` into
  `forRange v 0 hi (b[v := hi-1-v])` would need `Circ.substE` to commute with `Circ.instantiate`,
  which is not proved. `elab_forRangeDown_as_unrollAsc` is therefore stated for cells.

* **E-5. Ascending and descending loops are separated as terms, not as channels.**
  `unrollDown_ne_unrollAsc` refutes the identification for two trips with `g 0 ≠ g 1`. The channels
  can differ only for cells that do not commute, and no matrix witness is given here.

* **E-6. Three mistakes give a loop with no trips, and no guard reports them.**
  (i) A misspelled bound (`elab_loops_unbound_bound`: the `var` arm of `GExpr.eval` ends in
      `.getD 0`).
  (ii) A backwards range (`elab_forRange_backwards`: `hi - lo` is truncated `Nat` subtraction).
  (iii) A bound that mentions the binder (`elab_forRange_bound_reads_outer`: `lo` and `hi` are
        evaluated in the outer environment).
  All three elaborate to `Circ.skip`, which `isGround` accepts. The `W` obligation of the E1 spec
  cannot be stated inside `Circ` and is an external hypothesis, like the wire range in defect D3 of
  `Ex1ParallelH.lean`.

* **E-7. The resource path identifies the two ascending loops and the correctness path does not.**
  `Circ.costSymN`, `Circ.costN?` and `Circ.wires` give `forRange` and `forRangeH` a shared match
  arm. `Circ.instantiate` and `Circ.toBaseCom` split them. So a resource theorem transfers between
  the two by `rfl` and a correctness theorem does not.

* **E-8. `cellsOf` refuses what `Circ.wires` reads as empty.** `Circ.wires` returns `[]` on a
  `.call` (`WiresFootprint.Circ.wires_call_is_empty`), so a confinement claim about a gadget that is
  not inlined is vacuous. `cellsOf` is `none` on the three constructors that `Circ.toBaseCom`
  refuses (`cellsOf_call`, `circLayerDepth_call`, `circLayerDepth_forRange_call_none`), so a loop
  over such a body has no depth, rather than depth `0`. -/

end FormalRV.QParam.ExE

/-! # §8. Verifier gate -/

#verify_clean FormalRV.QParam.ExE.elab_forRange_at
#verify_clean FormalRV.QParam.ExE.elab_forRangeH_at
#verify_clean FormalRV.QParam.ExE.elab_forRangeDown_at
#verify_clean FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev
#verify_clean FormalRV.QParam.ExE.elab_forRangeDown_as_unrollAsc
#verify_clean FormalRV.QParam.ExE.elab_loops_zero_trip
#verify_clean FormalRV.QParam.ExE.elab_loops_unbound_bound
#verify_clean FormalRV.QParam.ExE.elab_forRange_backwards
#verify_clean FormalRV.QParam.ExE.elab_forRange_bound_reads_outer
#verify_clean FormalRV.QParam.ExE.unrollAsc_one_ne_skip
#verify_clean FormalRV.QParam.ExE.unrollDown_ne_unrollAsc
#verify_clean FormalRV.QParam.ExE.elab_hBandLoop
#verify_clean FormalRV.QParam.ExE.c_eval_comAsc
#verify_clean FormalRV.QParam.ExE.applyCells_shift
#verify_clean FormalRV.QParam.ExE.c_eval_comHead
#verify_clean FormalRV.QParam.ExE.c_eval_comAsc_eq_comHead
#verify_clean FormalRV.QParam.ExE.applyCells_preserves
#verify_clean FormalRV.QParam.ExE.comAsc_preserves
#verify_clean FormalRV.QParam.ExE.comHead_preserves
#verify_clean FormalRV.QParam.ExE.uc_eval_ucAsc
#verify_clean FormalRV.QParam.ExE.matProd_shift
#verify_clean FormalRV.QParam.ExE.uc_eval_ucHead
#verify_clean FormalRV.QParam.ExE.uc_eval_ucAsc_eq_ucHead
#verify_clean FormalRV.QParam.ExE.comUnitary_comAsc
#verify_clean FormalRV.QParam.ExE.comUnitary_comHead
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollAsc
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollHead
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollDown
#verify_clean FormalRV.QParam.ExE.forRange_lowers
#verify_clean FormalRV.QParam.ExE.forRangeH_lowers
#verify_clean FormalRV.QParam.ExE.forRangeDown_lowers
#verify_clean FormalRV.QParam.ExE.forRangeH_same_channel
#verify_clean FormalRV.QParam.ExE.forRangeH_same_unitary
#verify_clean FormalRV.QParam.ExE.forRange_preserves
#verify_clean FormalRV.QParam.ExE.costSym_forRange_eq_forRangeH
#verify_clean FormalRV.QParam.ExE.circCostSym?_forRange
#verify_clean FormalRV.QParam.ExE.circCostSym?_forRangeDown
#verify_clean FormalRV.QParam.ExE.foldl_cost_const
#verify_clean FormalRV.QParam.ExE.eval_sum_const
#verify_clean FormalRV.QParam.ExE.eval_sumDown_const
#verify_clean FormalRV.QParam.ExE.Sched.peak_mem
#verify_clean FormalRV.QParam.ExE.Sched.peak_le
#verify_clean FormalRV.QParam.ExE.Sched.peak_append
#verify_clean FormalRV.QParam.ExE.Sched.peak_congr
#verify_clean FormalRV.QParam.ExE.Sched.run_append
#verify_clean FormalRV.QParam.ExE.Sched.run_outside
#verify_clean FormalRV.QParam.ExE.Sched.run_congr
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_append_of_disjoint
#verify_clean FormalRV.QParam.ExE.Sched.run_shared_ge
#verify_clean FormalRV.QParam.ExE.Sched.length_le_layerDepth
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_of_all_singleton
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_single
#verify_clean FormalRV.QParam.ExE.Sched.concatUpto_shift
#verify_clean FormalRV.QParam.ExE.Sched.mem_flatten_concatUpto
#verify_clean FormalRV.QParam.ExE.Sched.mem_concatUpto
#verify_clean FormalRV.QParam.ExE.Sched.length_concatUpto
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_concatUpto_of_disjoint
#verify_clean FormalRV.QParam.ExE.Sched.maxUpto_const
#verify_clean FormalRV.QParam.ExE.cellsOf_call
#verify_clean FormalRV.QParam.ExE.circLayerDepth_call
#verify_clean FormalRV.QParam.ExE.cellsOf_seq
#verify_clean FormalRV.QParam.ExE.cellsOf_unrollAsc
#verify_clean FormalRV.QParam.ExE.cellsOf_unrollHead
#verify_clean FormalRV.QParam.ExE.circLayerDepth_forRangeH_eq
#verify_clean FormalRV.QParam.ExE.hBand_depth_one
#verify_clean FormalRV.QParam.ExE.hBand_gate_count
#verify_clean FormalRV.QParam.ExE.sameWire_ladder_depth_n
#verify_clean FormalRV.QParam.ExE.loop_depth_ge_of_shared_wire
#verify_clean FormalRV.QParam.ExE.hBandLoop_count_and_depth
#verify_clean FormalRV.QParam.ExE.hBandLoop_cost
#verify_clean FormalRV.QParam.ExE.layerDepth_nondegenerate
#verify_clean FormalRV.QParam.ExE.index_blind_body_aliases
#verify_clean FormalRV.QParam.ExE.comAsc_preserves_inhabited
#verify_clean FormalRV.QParam.ExE.forRange_lowers_inhabited
#verify_clean FormalRV.QParam.ExE.forRangeH_same_channel_inhabited
#verify_clean FormalRV.QParam.ExE.forRangeH_same_unitary_inhabited
#verify_clean FormalRV.QParam.ExE.loops_zero_trip_lower
#verify_clean FormalRV.QParam.ExE.circCostSym?_forRange_call_none
#verify_clean FormalRV.QParam.ExE.circLayerDepth_forRange_call_none
