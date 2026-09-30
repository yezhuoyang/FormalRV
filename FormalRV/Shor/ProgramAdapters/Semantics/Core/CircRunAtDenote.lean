/-
  FormalRV.Shor.ProgramAdapters.CircRunAtDenote — **OBLIGATION G1a: the `runAt` ↔ `denote` bridge.
  CLOSED.**

  ## The seam this closes

  `GateLang.lean` carries TWO bit-value semantics over one syntax:

    * `Circ.runAt` (`:871`) — EXECUTABLE, over `Array Bool` pairs, with an accumulating `off`;
    * `Circ.denote` (`:926`) — PROOF-FACING, over `(Nat → Bool) × (Nat → Bool)`, with `embed`
      implemented as a state-window SHIFT.

  **Nothing in the repo relates them.**  A grep for a theorem mentioning both returns nothing, and
  the consequence is structural: EVERY circuit-vs-model result for the frozen Gidney-2025 program is
  a `#guard` on `runAt`/`runOn` (`Gidney2025Direct.lean:2170`, `:2225`, `:2434`, `:3005`), while
  every proof would be written on `denote`.  Until the two are joined, that `#guard` evidence buys a
  `denote`-based proof nothing.

  ## What this file establishes

  The register laws `rd`/`wr`/`growTo` never had — memory records "`rd`/`wr`/`growTo` have NO
  lemmas", and that absence is exactly why the bridge was never attempted.  With these three, an
  `Array Bool` read at a `false` default provably IS a total function `Nat → Bool`, and `wr` IS the
  pointwise update.  That is the entire content of the `runAt` side of the bridge.

  §3 NAMES the obligation as a `Prop` (`RunAtDenoteAgree`), and **§3c DISCHARGES IT — at all 18
  constructors**, by structural induction universal in the variable environment (the loop arms
  rebind it, so a fixed-`env` statement could not carry its own induction hypothesis).
  `runAt_eq_denote_at_zero` and `..._classical_at_zero` are the headline corollaries at `off = 0`,
  which is the form every `#guard` in the frozen program is stated at.

  ⇒ **G1a is CLOSED.**  The `#guard` evidence on `runAt`/`runOn` is now transferable to a
  `denote`-based proof, which is the whole content of the obligation.

  ⚠ SCOPE — read §3d before quoting this.  The bridge transfers BIT VALUES and nothing else.
  `H` and `Rz` are the identity on BOTH rails, and `prim`/`call`/`inv` are too; those arms are
  trivial precisely because both semantics agree they carry no bit-value meaning.  So this file says
  nothing about the scatter mask, nothing about the vent's phase correction, and nothing about an
  un-expanded `call`.  §3d pins each of those as a theorem rather than a caveat, and
  `offset_is_load_bearing` pins that the reconciliation is real: the two semantics are NOT the same
  function on the nose.
-/
import FormalRV.QParam.GateLang
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircRunAtDenote

open FormalRV.Shor.Program.GateLang

/-! ## §1. The register laws -/

/-- Pushing a `false` never changes what any index reads: beyond the old size, `rd` already
    returned the default. -/
theorem rd_push (s : Array Bool) (j : Nat) : rd (s.push false) j = rd s j := by
  unfold rd
  by_cases h : j < s.size
  · simp only [Array.getD, dif_pos h,
      dif_pos (show j < (s.push false).size by simp [Array.size_push]; omega)]
    exact Array.getElem_push_lt h
  · by_cases h2 : j = s.size
    · subst h2; simp [Array.getD, h]
    · simp [Array.getD, h, Array.size_push]
      omega

/-- **`growTo` is read-transparent** — it only appends `false`s, so it never changes any read.

    ⚠ Deliberately NOT `@[simp]` (nor is `rd_wr`): `rd`/`wr` are used across the whole
    Gidney-2025 tree, and a global rewrite here would silently change how `simp` behaves in modules
    this one cannot test.  Callers name both explicitly. -/
theorem rd_growTo (s : Array Bool) (n j : Nat) : rd (growTo s n) j = rd s j := by
  unfold growTo
  generalize (n - s.size) = k
  induction k generalizing s with
  | zero => rfl
  | succ m ih => rw [List.range_succ]; simp only [List.foldl_append, List.foldl_cons,
                   List.foldl_nil]; rw [rd_push]; exact ih s

/-- `growTo s n` really does reach size `n` — needed so the `set!` in `wr` lands in range. -/
theorem size_growTo (s : Array Bool) (n : Nat) : n ≤ (growTo s n).size := by
  unfold growTo
  rcases Nat.lt_or_ge s.size n with h | h
  · have : ∀ (k : Nat) (a : Array Bool),
        (List.foldl (fun a _ => Array.push a false) a (List.range k)).size = a.size + k := by
      intro k
      induction k with
      | zero => intro a; simp
      | succ m ih =>
          intro a
          rw [List.range_succ]
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [Array.size_push, ih a]; omega
    rw [this]; omega
  · have : ∀ (a : Array Bool),
        (List.foldl (fun a _ => Array.push a false) a (List.range (n - s.size))).size = a.size := by
      intro a; rw [Nat.sub_eq_zero_of_le h]; simp
    rw [this]; omega

/-- **THE WRITE LAW** — reading a written register is the pointwise update.  This is the statement
    that makes `wr`/`rd` a faithful implementation of the pointwise update, and it is the one fact
    the whole `runAt` side of the bridge rests on. -/
theorem rd_wr (s : Array Bool) (i j : Nat) (b : Bool) :
    rd (wr s i b) j = if j = i then b else rd s j := by
  unfold wr rd
  have hi : i < (growTo s (i + 1)).size := Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
    (size_growTo s (i + 1))
  by_cases h : j = i
  · subst h
    rw [Array.set!_eq_setIfInBounds]
    simp [Array.getD, Array.getElem?_setIfInBounds, hi]
  · rw [Array.set!_eq_setIfInBounds, if_neg h]
    have hgt := rd_growTo s (i + 1) j
    unfold rd at hgt
    rw [← hgt]
    simp only [Array.getD, Array.size_setIfInBounds]
    by_cases hj : j < (growTo s (i + 1)).size
    · rw [dif_pos hj, dif_pos hj]
      exact Array.getElem_setIfInBounds_ne hj (by omega)
    · rw [dif_neg hj, dif_neg hj]

/-! ## §2. `rd` of a register IS a total function

The abstraction the bridge is stated over. -/

/-- The total function a machine state's qubit register denotes. -/
def qFn (s : St) : Nat → Bool := fun i => rd s.q i

/-- The total function a machine state's classical register denotes. -/
def cFn (s : St) : Nat → Bool := fun i => rd s.c i

/-- The `denote`-side state a `runAt`-side state denotes. -/
def fnOf (s : St) : (Nat → Bool) × (Nat → Bool) := (qFn s, cFn s)

/-- ★ `wr` on the register IS the pointwise update of the function it denotes.  This is the exact
    correspondence every gate arm of the bridge needs, and it follows from `rd_wr` alone.
    ⚠ Stated with an explicit `if` rather than `Function.update`: `GateLang` is deliberately
    Mathlib-free, so `Function.update` is not in scope at this layer. -/
theorem qFn_wr (s : St) (i : Nat) (b : Bool) :
    (fun j => rd (wr s.q i b) j) = (fun j => if j = i then b else qFn s j) := by
  funext j
  rw [rd_wr]
  rfl

/-! ## §3. THE OBLIGATION, NAMED

Stated as a `Prop` so `G1a` is a thing that can be cited and discharged, rather than a paragraph in
a design document.  It is DISCHARGED in §3c, in full; §3 proves the first two rungs by hand so the
statement's content is visible before the induction subsumes them.

The three conjuncts are all needed, and the third is the one a first attempt forgets:

1. ABOVE the offset the shifted reads agree — the payload;
2. the CLASSICAL register agrees, and it is NOT shifted by `off` on either side (`runAt`'s
   `.measure q c` writes `s.c` at `c.eval` with no `off`; `denote`'s `embed` passes `s.2` through
   unchanged).  This is the slot convention that makes both rails disagree with `toBaseCom`;
3. BELOW the offset nothing moves — the frame.  Without it the `embed` case cannot close, because
   `denote`'s `embed` arm restores `s.1 i` for `i < d` and only a frame fact supplies that. -/

/-- **OBLIGATION G1a** — `runAt` at offset `off` agrees with `denote` on the shifted state. -/
def RunAtDenoteAgree (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Prop :=
  ∀ (off : Nat) (s : St),
    (∀ j, rd (c.runAt env aenv off s).q (off + j)
            = (c.denote env aenv (fun i => qFn s (off + i), cFn s)).1 j)
  ∧ (∀ j, rd (c.runAt env aenv off s).c j
            = (c.denote env aenv (fun i => qFn s (off + i), cFn s)).2 j)
  ∧ (∀ i, i < off → rd (c.runAt env aenv off s).q i = qFn s i)

/-- ★ The obligation is NOT vacuous: it holds for `skip`, by all three conjuncts. -/
theorem runAtDenoteAgree_skip (env : VarEnv) (aenv : ArrEnv) :
    RunAtDenoteAgree env aenv Circ.skip := by
  intro off s
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- ★★ ...and it has real content at a gate: `X` at offset `off` flips exactly wire `off + q` and
    leaves everything below `off` alone.  Both non-trivial conjuncts fire. -/
theorem runAtDenoteAgree_X (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    RunAtDenoteAgree env aenv (Circ.X q) := by
  intro off s
  refine ⟨fun j => ?_, fun _ => rfl, fun i hi => ?_⟩
  · simp only [Circ.runAt, Circ.denote, rd_wr, qFn]
    by_cases h : j = q.eval env aenv
    · subst h; simp
    · simp [h, Nat.add_right_cancel_iff]
  · simp only [Circ.runAt, rd_wr, qFn]
    rw [if_neg (by omega)]

/-- ★★★ **THE COMPOSITIONAL RUNG** — the obligation is closed under sequencing.  This is what makes
    the fragment usable: a program's agreement follows from its parts', with no re-derivation.

    ★ Note where conjunct 3 earns its keep.  Sequencing needs the state after `a.runAt` to DENOTE
    the state after `a.denote` — a full function equality, which conjuncts 1 and 2 supply by
    `funext`.  Conjunct 3 is then what carries the below-offset frame through `b`. -/
theorem runAtDenoteAgree_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ)
    (ha : RunAtDenoteAgree env aenv a) (hb : RunAtDenoteAgree env aenv b) :
    RunAtDenoteAgree env aenv (Circ.seq a b) := by
  intro off s
  have h1 := ha off s
  have h2 := hb off (a.runAt env aenv off s)
  have hst : ((fun i => qFn (a.runAt env aenv off s) (off + i)), cFn (a.runAt env aenv off s))
      = a.denote env aenv (fun i => qFn s (off + i), cFn s) := by
    apply Prod.ext
    · funext i; exact h1.1 i
    · funext j; exact h1.2.1 j
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · show rd (b.runAt env aenv off (a.runAt env aenv off s)).q (off + j) = _
    rw [h2.1 j, hst]; rfl
  · show rd (b.runAt env aenv off (a.runAt env aenv off s)).c j = _
    rw [h2.2.1 j, hst]; rfl
  · show rd (b.runAt env aenv off (a.runAt env aenv off s)).q i = _
    rw [h2.2.2 i hi]; exact h1.2.2 i hi

/-- ★ The fragment is INHABITED at a composite: `X ; X` at any offset. -/
theorem runAtDenoteAgree_XX (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    RunAtDenoteAgree env aenv (Circ.seq (Circ.X q) (Circ.X q)) :=
  runAtDenoteAgree_seq env aenv _ _ (runAtDenoteAgree_X env aenv q)
    (runAtDenoteAgree_X env aenv q)

/-! ## §3b. The abstraction, and the fold law

`Denotes off s fs` says the machine state `s`, read from `off` upward, IS the function-pair `fs`.
Since a `denote` state is literally a pair of functions, "denotes" and "equals after shifting" are
the same thing — `shiftSt_eq_of_denotes` — and that is what lets the loop folds go through. -/

/-- The `denote`-side state that a machine state denotes when read from `off` upward. -/
def shiftSt (off : Nat) (s : St) : (Nat → Bool) × (Nat → Bool) := (fun i => qFn s (off + i), cFn s)

/-- The machine state `s`, read from `off` upward, denotes `fs`. -/
def Denotes (off : Nat) (s : St) (fs : (Nat → Bool) × (Nat → Bool)) : Prop :=
  (∀ j, rd s.q (off + j) = fs.1 j) ∧ (∀ j, rd s.c j = fs.2 j)

/-- ★ Pointwise agreement IS equality here, because a `denote` state is a pair of FUNCTIONS.
    This is the step that makes the loop arms tractable. -/
theorem shiftSt_eq_of_denotes {off : Nat} {s : St} {fs : (Nat → Bool) × (Nat → Bool)}
    (h : Denotes off s fs) : shiftSt off s = fs := by
  apply Prod.ext
  · funext j; exact h.1 j
  · funext j; exact h.2 j

/-- ★★★ **THE FOLD LAW** — one lemma serving all three loop constructors, since `forRange`,
    `forRangeH` and `forRangeDown` differ only in which list they fold and how they bind. -/
theorem foldl_agree (aenv : ArrEnv) (b : Circ)
    (ihb : ∀ env, RunAtDenoteAgree env aenv b) (off : Nat) (g : Nat → VarEnv) :
    ∀ (L : List Nat) (s : St),
      Denotes off (L.foldl (fun acc k => b.runAt (g k) aenv off acc) s)
                  (L.foldl (fun acc k => b.denote (g k) aenv acc) (shiftSt off s))
      ∧ (∀ i, i < off →
            rd (L.foldl (fun acc k => b.runAt (g k) aenv off acc) s).q i = qFn s i) := by
  intro L
  induction L with
  | nil => intro s; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  | cons k t ih =>
      intro s
      have hb := ihb (g k) off s
      have hstep : shiftSt off (b.runAt (g k) aenv off s) = b.denote (g k) aenv (shiftSt off s) :=
        shiftSt_eq_of_denotes ⟨hb.1, hb.2.1⟩
      have hrest := ih (b.runAt (g k) aenv off s)
      rw [List.foldl_cons, List.foldl_cons, ← hstep]
      refine ⟨hrest.1, fun i hi => ?_⟩
      rw [hrest.2 i hi]
      exact hb.2.2 i hi

/-- ★ **THE RECORD-PARITY CELL** — one trip of `Circ.cifPar`'s per-record fold is exactly
    `ite cond (cif rec body) skip`, so its agreement follows from the body's the way the `ite` and
    `cif` arms do.  Stated on the cell so `runAt_denote_agree`'s `cifPar` arm is one application of
    `foldl_agree`, like the three loop arms. -/
theorem runAtDenoteAgree_parCell (aenv : ArrEnv) (q : GPred) (c : GExpr) (b : Circ)
    (hb : ∀ e, RunAtDenoteAgree e aenv b) (env : VarEnv) :
    RunAtDenoteAgree env aenv (Circ.ite q (Circ.cif c b) Circ.skip) := by
  intro off s
  by_cases hq : q.eval env aenv = true
  · by_cases h : rd s.c (c.eval env aenv) = true
    · have hc : cFn s (c.eval env aenv) = true := by simpa [cFn] using h
      simp only [Circ.runAt, Circ.denote, hq, if_true, h, hc]
      exact hb env off s
    · have hc : cFn s (c.eval env aenv) = false := by simpa [cFn] using h
      simp only [Circ.runAt, Circ.denote, hq, if_true, h, hc, Bool.false_eq_true, if_false]
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · simp only [Circ.runAt, Circ.denote, hq, Bool.false_eq_true, if_false]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-! ## §3c. ★★★★★ **G1a — CLOSED.** `runAt` and `denote` agree, at every constructor.

Proved by structural induction, universally in the variable environment (the loop arms rebind it,
so a fixed-`env` statement could not carry its own induction hypothesis).

★ Where the three conjuncts each earn their keep:
  * `embed` is the only case with real content — it is where `runAt`'s accumulating `off` meets
    `denote`'s state-window shift. Its BELOW-`d` branch is discharged by **conjunct 3** and by
    nothing else, which is why the frame had to be in the statement from the start.
  * `measure`/`cif` are where **conjunct 2** matters: neither semantics offsets the classical slot,
    and both read it at the raw `c.eval`. That is exactly the convention `toBaseCom` breaks.
  * all three loop arms are one application of `foldl_agree`. -/

/-- **★★★★★ OBLIGATION G1a, DISCHARGED — at every one of the 18 constructors.** -/
theorem runAt_denote_agree (aenv : ArrEnv) :
    ∀ (c : Circ) (env : VarEnv), RunAtDenoteAgree env aenv c
  | .skip, env => runAtDenoteAgree_skip env aenv
  | .X q, env => runAtDenoteAgree_X env aenv q
  | .CX a b, env => by
      intro off s
      refine ⟨fun j => ?_, fun _ => rfl, fun i hi => ?_⟩
      · simp only [Circ.runAt, Circ.denote, rd_wr, qFn]
        by_cases h : j = b.eval env aenv
        · subst h; simp
        · simp [h, Nat.add_right_cancel_iff]
      · simp only [Circ.runAt, rd_wr, qFn]; rw [if_neg (by omega)]
  | .CCX a b c, env => by
      intro off s
      refine ⟨fun j => ?_, fun _ => rfl, fun i hi => ?_⟩
      · simp only [Circ.runAt, Circ.denote, rd_wr, qFn]
        by_cases h : j = c.eval env aenv
        · subst h; simp
        · simp [h, Nat.add_right_cancel_iff]
      · simp only [Circ.runAt, rd_wr, qFn]; rw [if_neg (by omega)]
  | .H _, _ => by intro off s; exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .Rz _ _, _ => by intro off s; exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .prim _ _, _ => by intro off s; exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .call _ _ _, _ => by intro off s; exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .measure q c, env => by
      intro off s
      refine ⟨fun _ => rfl, fun j => ?_, fun _ _ => rfl⟩
      simp only [Circ.runAt, Circ.denote, rd_wr, qFn, cFn]
  | .seq a b, env =>
      runAtDenoteAgree_seq env aenv a b (runAt_denote_agree aenv a env)
        (runAt_denote_agree aenv b env)
  | .ite p a b, env => by
      intro off s
      by_cases h : p.eval env aenv
      · simpa [Circ.runAt, Circ.denote, h] using runAt_denote_agree aenv a env off s
      · simpa [Circ.runAt, Circ.denote, h] using runAt_denote_agree aenv b env off s
  | .cif c b, env => by
      intro off s
      by_cases h : rd s.c (c.eval env aenv)
      · simpa [Circ.runAt, Circ.denote, h, cFn] using runAt_denote_agree aenv b env off s
      · simp only [Circ.runAt, Circ.denote, if_neg h]
        have hc : cFn s (c.eval env aenv) = false := by simpa [cFn] using h
        simp only [hc, if_false]
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .ctrl q b, env => by
      intro off s
      by_cases h : rd s.q (off + q.eval env aenv)
      · simpa [Circ.runAt, Circ.denote, h, qFn] using runAt_denote_agree aenv b env off s
      · simp only [Circ.runAt, Circ.denote, if_neg h]
        have hq : qFn s (off + q.eval env aenv) = false := by simpa [qFn] using h
        simp only [hq, if_false]
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | .embed o b, env => by
      intro off s
      have hb := runAt_denote_agree aenv b env (off + o.eval env aenv) s
      -- ★ the ONE reconciliation the whole case turns on: `runAt` accumulates the offset
      -- (`off + d + i`), `denote` shifts the state window (`off + (i + d)`).  Same function.
      have hstate : (fun i => qFn s (off + o.eval env aenv + i))
          = (fun j => qFn s (off + (j + o.eval env aenv))) := by
        funext i; simp only [qFn]; congr 1; omega
      refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
      · simp only [Circ.runAt, Circ.denote, ← hstate]
        by_cases hj : o.eval env aenv ≤ j
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
          rw [if_pos (by omega)]
          have hk : o.eval env aenv + k - o.eval env aenv = k := by omega
          have he : off + (o.eval env aenv + k) = off + o.eval env aenv + k := by omega
          rw [hk, he]
          exact hb.1 k
        · -- ★★ BELOW the embed offset: discharged by CONJUNCT 3 and by nothing else.
          rw [if_neg hj]
          exact hb.2.2 (off + j) (by omega)
      · simp only [Circ.runAt, Circ.denote, ← hstate]
        exact hb.2.1 j
      · simp only [Circ.runAt]
        exact hb.2.2 i (by omega)
  | .forRange v lo hi b, env => by
      intro off s
      have h := foldl_agree aenv b (fun e => runAt_denote_agree aenv b e) off
        (fun k => (v, lo.eval env aenv + k) :: env)
        (List.range (hi.eval env aenv - lo.eval env aenv)) s
      exact ⟨h.1.1, h.1.2, h.2⟩
  | .forRangeH v lo hi b, env => by
      intro off s
      have h := foldl_agree aenv b (fun e => runAt_denote_agree aenv b e) off
        (fun k => (v, lo.eval env aenv + k) :: env)
        (List.range (hi.eval env aenv - lo.eval env aenv)) s
      exact ⟨h.1.1, h.1.2, h.2⟩
  | .forRangeDown v hi b, env => by
      intro off s
      have h := foldl_agree aenv b (fun e => runAt_denote_agree aenv b e) off
        (fun k => (v, k) :: env) (List.range (hi.eval env aenv)).reverse s
      exact ⟨h.1.1, h.1.2, h.2⟩
  -- ★ the record parity is the fold of its per-record cell (`runAtDenoteAgree_parCell`).
  | .cifPar v n c q b, env => by
      intro off s
      have h := foldl_agree aenv (Circ.ite q (Circ.cif c b) Circ.skip)
        (runAtDenoteAgree_parCell aenv q c b (fun e => runAt_denote_agree aenv b e)) off
        (fun k => (v, k) :: env) (List.range (n.eval env aenv)) s
      exact ⟨h.1.1, h.1.2, h.2⟩

/-- ★ **THE HEADLINE, at `off = 0`** — the form every `#guard` in the frozen program is stated at.
    `Circ.runAt`'s reads and `Circ.denote`'s output are the SAME FUNCTION.

    ⇒ The `#guard` evidence on `runAt`/`runOn` (`Gidney2025Direct.lean:2170`, `:2225`, `:2434`,
    `:3005`) is now transferable to a `denote`-based proof. That transfer was the content of
    obligation G1a. -/
theorem runAt_eq_denote_at_zero (env : VarEnv) (aenv : ArrEnv) (c : Circ) (s : St) :
    (fun j => rd (c.runAt env aenv 0 s).q j) = (c.denote env aenv (qFn s, cFn s)).1 := by
  funext j
  have h := (runAt_denote_agree aenv c env) 0 s
  simpa using h.1 j

/-- ★ ...and the CLASSICAL register too — the half a qubit-only reading would drop.
    `Circ.mz` writes its outcome here and `runOn` cannot see it (`runOnC` exists for that reason). -/
theorem runAt_eq_denote_classical_at_zero (env : VarEnv) (aenv : ArrEnv) (c : Circ) (s : St) :
    (fun j => rd (c.runAt env aenv 0 s).c j) = (c.denote env aenv (qFn s, cFn s)).2 := by
  funext j
  have h := (runAt_denote_agree aenv c env) 0 s
  simpa using h.2.1 j

/-! ## §3c′. ★★★ THE CONSUMABLE FORM — `runOn` / `runOnC`, which is what the guards actually use

`runAt_eq_denote_at_zero` is the right theorem but the wrong shape: every `#guard` in the frozen
program is written with `Circ.runOn` (or `runOnC`), which seeds a state from a bit-pattern and
returns a `List Bool`.  These two corollaries put the bridge in exactly that shape, so a guard's
evidence transfers with no plumbing at the call site.

⚠ A theorem with no consumers is an island (`l6-discharged-theorems-have-no-consumers`).  This is
the rung that stops G1a from being one. -/

/-- The machine state `Circ.runOn` seeds from a bit-pattern — named, so the corollaries below can
    talk about it. -/
def seedSt (nq x : Nat) : St :=
  { q := (List.range nq).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }

/-- ★★★ **`runOn` IS `denote`** — the form every frozen-program `#guard` is stated in. -/
theorem runOn_eq_denote (env : VarEnv) (aenv : ArrEnv) (nq x : Nat) (c : Circ) :
    c.runOn env aenv nq x
      = (List.range nq).map (c.denote env aenv (qFn (seedSt nq x), cFn (seedSt nq x))).1 := by
  show (List.range nq).map (fun i => rd (c.runAt env aenv 0 (seedSt nq x)).q i) = _
  rw [runAt_eq_denote_at_zero]

/-- ★★★ **`runOnC` IS `denote`, on both registers.**  `Circ.mz` writes its outcome to the classical
    register and then CLEARS the wire, so a qubit-only reading loses it — which is precisely why
    `runOnC` exists.  Measurement-based uncomputation is the whole of Gidney-2025, so this is the
    half that matters for this program. -/
theorem runOnC_eq_denote (env : VarEnv) (aenv : ArrEnv) (nq nc x : Nat) (c : Circ) :
    c.runOnC env aenv nq nc x
      = ((List.range nq).map (c.denote env aenv (qFn (seedSt nq x), cFn (seedSt nq x))).1,
         (List.range nc).map (c.denote env aenv (qFn (seedSt nq x), cFn (seedSt nq x))).2) := by
  show ((List.range nq).map (fun i => rd (c.runAt env aenv 0 (seedSt nq x)).q i),
        (List.range nc).map (fun i => rd (c.runAt env aenv 0 (seedSt nq x)).c i)) = _
  rw [runAt_eq_denote_at_zero, runAt_eq_denote_classical_at_zero]

/-! ## §3d. ★★ ANTI-VACUITY — the statement is DISCRIMINATING, and its scope is stated

Two things a reader could wrongly conclude from §3c, both excluded here. -/

/-- ★★ **THE OFFSET IS LOAD-BEARING.**  `runAt … off` and `denote` are NOT the same function on the
    nose: run `X 0` at offset 1 and wire 0 stays clear, while `denote` sets it.  So the `off + j`
    indexing in `RunAtDenoteAgree` is doing real work, and a version that dropped it would be FALSE
    rather than merely weaker.

    Without this control, `runAt_denote_agree` could be misread as "the two semantics are trivially
    the same". They are not; the theorem is a reconciliation. -/
theorem offset_is_load_bearing :
    rd ((Circ.X (.lit 0)).runAt [] [] 1 { q := #[], c := #[] }).q 0 = false
  ∧ ((Circ.X (.lit 0)).denote [] [] (fun _ => false, fun _ => false)).1 0 = true := by
  constructor <;> rfl

/-- ⚠ **SCOPE, stated as a theorem rather than prose.**  The `prim` / `call` / `inv` arms of §3c are
    trivial, and that is CORRECT rather than a gap: BOTH semantics send those three constructors to
    the identity, because neither has a bit-value meaning until `expand`/`instantiate` resolves it.
    So agreement there is a statement about two semantics that agree to say nothing.

    ⇒ `runAt_denote_agree` transfers `#guard` evidence about a program's BIT VALUES.  It says
    nothing about phases (`Rz` is the identity on both sides), nothing about superposition (`H` is
    the identity on both sides), and nothing about an un-expanded `call`. -/
theorem call_and_prim_are_identity_on_both_rails (env : VarEnv) (aenv : ArrEnv) (n : String)
    (args : List GExpr) (off : Nat) (s : St) (fs : (Nat → Bool) × (Nat → Bool)) :
    (Circ.call n args MapExpr.idM).runAt env aenv off s = s
  ∧ (Circ.call n args MapExpr.idM).denote env aenv fs = fs
  ∧ (Circ.prim n args).runAt env aenv off s = s
  ∧ (Circ.prim n args).denote env aenv fs = fs :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠ ...and the same for the two constructors that carry the ALGORITHM's quantum content: `H` and
    `Rz` are the identity on both rails.  Anyone quoting `runAt_denote_agree` for the scatter mask
    or for the vent's phase correction is quoting it out of scope. -/
theorem h_and_rz_are_identity_on_both_rails (env : VarEnv) (aenv : ArrEnv) (q k : GExpr)
    (off : Nat) (s : St) (fs : (Nat → Bool) × (Nat → Bool)) :
    (Circ.H q).runAt env aenv off s = s ∧ (Circ.H q).denote env aenv fs = fs
  ∧ (Circ.Rz q k).runAt env aenv off s = s ∧ (Circ.Rz q k).denote env aenv fs = fs :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4. Verifier gate -/

#verify_clean rd_push
#verify_clean rd_growTo
#verify_clean size_growTo
#verify_clean rd_wr
#verify_clean qFn_wr
#verify_clean runAtDenoteAgree_skip
#verify_clean runAtDenoteAgree_X
#verify_clean runAtDenoteAgree_seq
#verify_clean runAtDenoteAgree_XX
#verify_clean shiftSt_eq_of_denotes
#verify_clean foldl_agree
#verify_clean runAt_denote_agree
#verify_clean runAt_eq_denote_at_zero
#verify_clean runAt_eq_denote_classical_at_zero
#verify_clean runOn_eq_denote
#verify_clean runOnC_eq_denote
#verify_clean offset_is_load_bearing
#verify_clean call_and_prim_are_identity_on_both_rails
#verify_clean h_and_rz_are_identity_on_both_rails

end FormalRV.Shor.ProgramAdapters.CircRunAtDenote
