import FormalRV.Examples.DJ.GadgetSpec.SemanticRows

/-!
# Deutsch–Jozsa spec: the depth row and the core read-off

This part discharges the depth line. `djPeval_opSupports` gives the supports walk of the partially
evaluated program and `dj_R_depth_sups` its non-vacuity clause, and `dj_R_depth_of_depth_eq` reduces
the line to the depth equation. The ASAP scheduler lemmas (`sched_singleWireBand`,
`sched_oracleBand`, `sched_recordBand`, `popCountBelow_last`) compose over the six bands into
`dj_depth_eq` and `dj_R_depth_holds`, which close `djObligations_proved`, `djSpecProved` and
`dj_decides_constancy_final`. The part ends with the pins that DJ's read-off and `|−⟩` projector are
the core's (`dj_probAllRecordsZero_is_bandReadsProb`, `minusProj_is_pmProj`) and the limits of the
claims.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open FormalRV.QParamSpec.Basis (minusAt minusAt_update_self cnot_minusAt z_minusAt x_minusAt)
open Matrix

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)

/-! ### §12.8 `R_depth` — the non-vacuity clause discharged, and the residual made arithmetic

**`R_depth_holds` IS NOT DISCHARGED.**  It is a CONJUNCTION and only one half closes here; half a
field is not a field.  What this section does is make the other half a statement with no `Circ` in
it:

  * `dj_R_depth_sups` — the `∃ sups` clause, ∀ `env`.  §9 FINDING 2 showed `circDepth` reports `0`
    on a program `opSupports` refused; this is the guard that the depth claim is about a program
    that WAS analysed, and it is now a theorem rather than a hope.
  * `opWires_djPeval` — the scheduler's input, `djWires env`, written out at abstract `n`, `a` and
    `rec`: `n` single-wire `H`s, the `X`/`H` on the target, `p` oracle `CNOT`s sharing that target,
    `n` more `H`s, and TWO operations per record cell.  `4n + 2 + p` in all, matching §6's count.
  * `dj_R_depth_of_depth_eq` — the reduction: the field follows from the depth EQUATION alone.
  * `circDepth_djPeval` — and that equation is `(schedAll ⟨fun _ => 0, 0⟩ (djWires env)).depth = …`,
    i.e. pure `Nat` arithmetic over an explicit list.

**What is left, precisely.**  The ASAP fold over `djWires` at abstract width.  The intended
argument (checked against §10's twelve `#guard`s): the first `H` band puts every input wire at `1`;
`X`/`H` put the target at `2`; the `p` oracle `CNOT`s all share the target so they serialise to
`2 + p`, leaving set-bit wire `k` at `3 + popCountBelow k a`; the second `H` band adds one, peaking
at `3 + p`; each record cell adds TWO to its own wire, giving `5 + p` — and `4` when `p = 0`,
because with no `CNOT` the target never gates an input wire and one layer disappears.

The two places that need real work are the ones the sketch glosses: the oracle band's invariant is
indexed by `popCountBelow k a`, and the peak after the second band is a MAXIMUM over set bits, which
needs the LAST set bit to exist when `p > 0`.
-/

/-! #### §12.8.1 What `Circ.pevalAt` leaves: the call inlined, the three loops SYMBOLIC -/

/-- The partially-evaluated Deutsch–Jozsa program, written out.  `rfl`: `pevalAt` stops as soon
    as the term is call-free, so this is ONE `peval1` pass, and the oracle's compile-time `ite`
    survives because `dj_rknown` is EMPTY (§6). -/
theorem djPeval_eq :
    Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg
      = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.ite (GPred.testBit (.var "a") (.var "i"))
                (Circ.CX (.var "i") (.var "n")) Circ.skip)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))) := rfl

/-! #### §12.8.2 `opSupports` over a symbolic loop -/

/-- The left-nested concatenation an `opSupports` loop fold builds. -/
def concatMap {α : Type} (g : Nat → List α) : Nat → List α
  | 0 => []
  | k + 1 => concatMap g k ++ g k

theorem concatMap_succ {α : Type} (g : Nat → List α) (k : Nat) :
    concatMap g (k + 1) = concatMap g k ++ g k := rfl

/-- **The loop rule for the supports walk**, at an ABSTRACT trip count. -/
theorem opSupports_forRange {v : String} {lo hi : GExpr} {b : Circ} {env : VarEnv}
    {aenv : ArrEnv} {off : Nat} {ctrls deps : List Nat}
    {cell : Nat → List (Bool × List Nat)}
    (h : ∀ k, opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b = some (cell k)) :
    opSupports env aenv off ctrls deps (.forRange v lo hi b)
      = some (concatMap cell (hi.eval env aenv - lo.eval env aenv)) := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl _ (some []) = _
  generalize hi.eval env aenv - lo.eval env aenv = n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, concatMap_succ]
      show (match some (concatMap cell k),
              opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b with
            | some x, some y => some (x ++ y) | _, _ => none) = _
      rw [h k]

/-! #### §12.8.3 The supports walk of the whole partially-evaluated program -/

/-- **THE OPERATION LIST**, at abstract `n`, `a` and `rec`.  `4n + 2 + p` entries: two `H` bands of
    `n`, the `X`/`H` on the target, `p` oracle `CNOT`s, and TWO operations per record cell.

    The readout cell `Circ.mzInto` contributes two operations per trip.  No `#guard` checks this
    count (the R-line `#guard`s check `Circ.cost` and `circDepth`, not `(djWires env).length`);
    `(djWires (envAt n a (n+1))).length` is `7, 11, 17, 22, 22` at
    `(n,a) = (1,1), (2,1), (3,7), (4,15), (5,0)`, i.e. `4n + 2 + p`. -/
def djSups (env : VarEnv) : List (Bool × List Nat) :=
  concatMap (fun k => [(false, [k])]) (djN env)
  ++ ([(false, [djN env])]
  ++ ([(false, [djN env])]
  ++ (concatMap (fun k => if (djA env).testBit k then [(false, [k, djN env])] else []) (djN env)
  ++ (concatMap (fun k => [(false, [k])]) (djN env)
  -- the readout band: TWO ops per trip, each touching the qubit and its record slot.
  --   Was three (collapse / CX-copy / reset) while the record had to be reached by a `CX`.
  ++ concatMap (fun k => [(false, [k, djRecBase env + k]), (false, [k, djRecBase env + k])])
       (djN env)))))

theorem concatMap_congr {α : Type} {f g : Nat → List α} (h : ∀ k, f k = g k) :
    ∀ n, concatMap f n = concatMap g n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [concatMap_succ, concatMap_succ, ih, h k]

/-- The seq rule for the supports walk — the EQUATIONAL form. -/
theorem opSupports_seq {a b : Circ} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {ctrls deps : List Nat} {x y : List (Bool × List Nat)}
    (ha : opSupports env aenv off ctrls deps a = some x)
    (hb : opSupports env aenv off ctrls deps b = some y) :
    opSupports env aenv off ctrls deps (a ⨾ b) = some (x ++ y) := by
  show (match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
        | some u, some v => some (u ++ v) | _, _ => none) = _
  rw [ha, hb]

theorem opSupports_hBand (e : VarEnv) :
    opSupports e [] 0 [] [] (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))
      = some (concatMap (fun k => [(false, [k])]) (djN e)) := by
  rw [opSupports_forRange (cell := fun k => [(false, [0 + (0 + k)])]) (fun k => rfl)]
  show some (concatMap (fun k => [(false, [0 + (0 + k)])]) (djN e)) = _
  rw [concatMap_congr (g := fun k => [(false, [k])]) (fun k => by simp only [Nat.zero_add])]

theorem opSupports_oracle (env : VarEnv) :
    opSupports env [] 0 [] []
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (.var "a") (.var "i")) (Circ.CX (.var "i") (.var "n"))
            Circ.skip))
      = some (concatMap
          (fun k => if (djA env).testBit k then [(false, [k, djN env])] else []) (djN env)) := by
  rw [opSupports_forRange
    (cell := fun k => if (djA env).testBit (0 + k)
                      then [(false, [0 + (0 + k), 0 + djN env])] else []) (fun k => by
    rw [apply_ite (f := fun l : List (Bool × List Nat) => (some l : Option _))]
    rfl)]
  show some (concatMap (fun k => if (djA env).testBit (0 + k)
                                 then [(false, [0 + (0 + k), 0 + djN env])] else []) (djN env)) = _
  rw [concatMap_congr (g := fun k => if (djA env).testBit k then [(false, [k, djN env])] else [])
    (fun k => by simp only [Nat.zero_add])]

theorem opSupports_recBand (env : VarEnv) :
    opSupports env [] 0 [] []
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))
      -- Two ops per trip, and both touch `{k, rec+n+k}`: the measurement writes the slot, then
      -- the reset.  The slot is `rec + n + k` (`djRecBase`), not `rec + k`.
      -- At `n = 2, rec = 5`: `[(false,[0,7]),(false,[0,7]),(false,[1,8]),(false,[1,8])]`.
      --
      -- `Layering.opSupports` STILL ADDS `off` TO THE RECORD INDEX while `Circ.toBaseCom` no
      -- longer does.  Invisible here (DJ lowers at `off = 0`) and everywhere in the suite (measured:
      -- no measurement sits under an `embed`), but it is a real divergence between the depth walk
      -- and the semantics, and it should be closed when a placed measurement first appears.
      = some (concatMap
          (fun k => [(false, [k, djRecBase env + k]), (false, [k, djRecBase env + k])])
          (djN env)) := by
  rw [opSupports_forRange
    (cell := fun k => [(false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))]),
                       (false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))])]) (fun k => rfl)]
  show some (concatMap (fun k => [(false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))]),
                       (false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))])]) (djN env)) = _
  rw [concatMap_congr
    (g := fun k => [(false, [k, djRecBase env + k]), (false, [k, djRecBase env + k])])
    (fun k => by simp only [Nat.zero_add])]

theorem djPeval_opSupports (env : VarEnv) :
    opSupports env [] 0 [] [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
      = some (djSups env) := by
  have hX : opSupports env [] 0 [] [] (Circ.X (.var "n")) = some [(false, [djN env])] := by
    show (some [(false, (0 + djN env) :: ([] ++ []))] : Option (List (Bool × List Nat))) = _
    simp
  have hH : opSupports env [] 0 [] [] (Circ.H (.var "n")) = some [(false, [djN env])] := by
    show (some [(false, (0 + djN env) :: [])] : Option (List (Bool × List Nat))) = _
    simp
  rw [djPeval_eq]
  exact opSupports_seq (opSupports_hBand env)
    (opSupports_seq hX
      (opSupports_seq hH
        (opSupports_seq (opSupports_oracle env)
          (opSupports_seq (opSupports_hBand env) (opSupports_recBand env)))))

/-- **DISCHARGED — the FIRST conjunct of `dj_R_depth`.**  The depth model is not looking at a
    program it failed to analyse (§9 FINDING 2). -/
theorem dj_R_depth_sups (env : VarEnv) :
    ∃ sups, opSupports env [] 0 [] []
      (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some sups :=
  ⟨_, djPeval_opSupports env⟩

/-! #### §12.8.4 The SCHEDULER'S INPUT, written out -/

theorem concatMap_map {α β : Type} (f : Nat → List α) (g : α → β) :
    ∀ n, (concatMap f n).map g = concatMap (fun k => (f k).map g) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [concatMap_succ, List.map_append, ih, concatMap_succ]

/-- **THE `4n + 2 + p` OPERATION SUPPORTS, IN PROGRAM ORDER** — exactly what `circDepth` folds the
    ASAP rule over.  ∀ `n`, ∀ secret `a`, ∀ record base. -/
def djWires (env : VarEnv) : List (List Nat) :=
  concatMap (fun k => [[k]]) (djN env)
  ++ ([[djN env]]
  ++ ([[djN env]]
  ++ (concatMap (fun k => if (djA env).testBit k then [[k, djN env]] else []) (djN env)
  ++ (concatMap (fun k => [[k]]) (djN env)
  -- two ops per trip, each on {qubit, its record slot} — see `djSups`.
  ++ concatMap (fun k => [[k, djRecBase env + k], [k, djRecBase env + k]]) (djN env)))))

theorem opWires_djPeval (env : VarEnv) :
    FormalRV.QParam.ExH.opWires env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
      = djWires env := by
  show ((opSupports env [] 0 [] [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)).getD
      []).map Prod.snd = _
  rw [djPeval_opSupports env]
  show (djSups env).map Prod.snd = _
  rw [djSups, djWires]
  simp only [List.map_append, concatMap_map]
  rw [concatMap_congr
    (f := fun k => List.map Prod.snd
            (if (djA env).testBit k then [((false : Bool), [k, djN env])] else []))
    (g := fun k => if (djA env).testBit k then [[k, djN env]] else [])
    (fun k => by
      show List.map Prod.snd (if (djA env).testBit k then [((false : Bool), [k, djN env])] else [])
        = if (djA env).testBit k then [[k, djN env]] else []
      rw [apply_ite (f := fun l : List (Bool × List Nat) => l.map Prod.snd)]
      rfl)
    (djN env)]
  rfl

/-! #### §12.8.5 The remaining hypothesis is the depth equation and nothing else -/

/-- **`dj_R_depth` REDUCES TO ITS SECOND CONJUNCT.**  The `∃ sups` non-vacuity clause is
    discharged above, so a lane closing this field owes ONLY the ASAP-schedule equation.

    Not a discharge of the field: `dj_R_depth` is a CONJUNCTION and half of it is not it.  What
    this buys is that the remaining work is one arithmetic statement about `djWires`, with the
    guard already in hand. -/
theorem dj_R_depth_of_depth_eq
    (h : ∀ env : VarEnv, 0 < djN env → djN env < djRec env →
      circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
        = (if popCountBelow (djN env) (djA env) = 0 then 4
           else popCountBelow (djN env) (djA env) + 5)) :
    dj_R_depth :=
  fun env h1 h4 => ⟨dj_R_depth_sups env, h env h1 h4⟩

/-- …and the equation it owes, stated over the EXPLICIT operation list.  `circDepth` is exactly the
    ASAP fold over `djWires`, so the residual is `Nat` arithmetic with no `Circ` in it. -/
theorem circDepth_djPeval (env : VarEnv) :
    circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
      = (FormalRV.QParam.ExH.schedAll ⟨fun _ => 0, 0⟩ (djWires env)).depth := by
  rw [circDepth, opWires_djPeval env]

#verify_clean FormalRV.Examples.DJ.Spec.djPeval_eq
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_forRange
#verify_clean FormalRV.Examples.DJ.Spec.concatMap_congr
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_seq
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_hBand
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_oracle
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_recBand
#verify_clean FormalRV.Examples.DJ.Spec.djPeval_opSupports
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_sups
#verify_clean FormalRV.Examples.DJ.Spec.concatMap_map
#verify_clean FormalRV.Examples.DJ.Spec.opWires_djPeval
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_of_depth_eq
#verify_clean FormalRV.Examples.DJ.Spec.circDepth_djPeval



/-- The bundle, taking the depth EQUATION rather than the whole `R_depth` field — the form a lane
    closing §12.8 will actually produce. -/
def djObligations_of_depth_eq
    (h : ∀ env : VarEnv, 0 < djN env → djN env < djRec env →
      circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
        = (if popCountBelow (djN env) (djA env) = 0 then 4
           else popCountBelow (djN env) (djA env) + 5)) : DJObligations :=
  djObligations_of_R_depth (dj_R_depth_of_depth_eq h)



/-! ### §12.9 THE ASAP SCHEDULER — the three load-bearing band lemmas

**`R_depth_holds` IS STILL OPEN.**  What follows are the pieces of its depth equation, verified;
the composition over the six bands of `djWires` is NOT done.

**A correction to §12.8's own estimate, recorded because it was wrong in the direction this
project keeps getting wrong.**  §12.8 called two steps "not routine" — the `popCountBelow`-indexed
oracle invariant, and the maximum over set bits — and budgeted 400–500 lines.  Both are below, and
`popCountBelow_last` (the argmax) went through on the first attempt in twelve lines.  The three
lemmas together are ~180 lines.  The estimate was made without attempting the work, which is the
same failure mode as the `H^{⊗n}` estimate §11 item 3 retracts.

  * `sched_singleWireBand` — a band of `n` operations on pairwise-DISJOINT wires: every wire
    advances by one and the depth is the running max.  This is `B1` and `B5`.
  * `popCountBelow_{succ,mono,lt_of_testBit,last}` — the bit-counting facts.  `popCountBelow_last`
    is the one that pins the PEAK of the schedule: a nonzero population below `n` has a LAST set
    bit, and the count strictly below it is `p − 1`.
  * `sched_oracleBand` — `B4`.  Every oracle `CNOT` touches the shared target, so they SERIALISE:
    the `j`-th runs at `ready c + j`, and set-bit wire `k` is left at `ready c + popCountBelow k a + 1`.
    Its `hdom` hypothesis (the target is never earlier than any input wire) is what collapses the
    `max`; in DJ it holds because the target has had `X` and `H` while the inputs have had one `H`.

**What is left:** the record band `B6` (two operations per wire, each on the PAIR `{k, rec + k}`
— `Circ.mzInto`'s measurement writes the record slot itself, so the cell no longer contains a `CX`
copy), and the composition of the six bands through `schedAll_append`, evaluating the running max
at each stage.  ~150–200 lines on this evidence.
-/

open FormalRV.QParam.ExH (Sched stepAll schedAll schedAll_append)

/-- Running max of `f` over `[0,n)`, seeded at `d`. -/
def maxUpTo (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     d => d
  | k + 1, d => max (maxUpTo f k d) (f k)

/-- **PROBE — a band of `n` single-wire operations on pairwise-DISJOINT wires.**
    Every wire advances by one; the depth is the running max.  This is `B1` and `B5` of `djWires`. -/
theorem sched_singleWireBand (st : Sched) : ∀ n : Nat,
    schedAll st (concatMap (fun k => [[k]]) n)
      = ⟨fun q => if q < n then 1 + st.ready q else st.ready q,
         maxUpTo (fun k => 1 + st.ready k) n st.depth⟩ := by
  intro n
  induction n with
  | zero =>
      show st = _
      cases st
      simp [maxUpTo]
  | succ k ih =>
      rw [concatMap_succ]
      show (concatMap (fun k => [[k]]) k ++ [[k]]).foldl stepAll st = _
      rw [List.foldl_append]
      show stepAll (schedAll st (concatMap (fun k => [[k]]) k)) [k] = _
      rw [ih]
      show (⟨fun q => if ([k] : List Nat).contains q then
                        1 + ([k] : List Nat).foldl
                          (fun a r => max a (if r < k then 1 + st.ready r else st.ready r)) 0
                      else (if q < k then 1 + st.ready q else st.ready q),
             max (maxUpTo (fun j => 1 + st.ready j) k st.depth)
               (1 + ([k] : List Nat).foldl
                 (fun a r => max a (if r < k then 1 + st.ready r else st.ready r)) 0)⟩ : Sched) = _
      have hfold : ([k] : List Nat).foldl
          (fun a r => max a (if r < k then 1 + st.ready r else st.ready r)) 0 = st.ready k := by
        show max 0 (if k < k then 1 + st.ready k else st.ready k) = _
        rw [if_neg (Nat.lt_irrefl k), Nat.zero_max]
      rw [hfold]
      have hready : (fun q => if ([k] : List Nat).contains q then 1 + st.ready k
                              else (if q < k then 1 + st.ready q else st.ready q))
          = fun q => if q < k + 1 then 1 + st.ready q else st.ready q := by
        funext q
        by_cases hq : q = k
        · subst hq
          rw [if_pos (by simp), if_pos (by omega)]
        · rw [if_neg (by simp; omega)]
          by_cases hlt : q < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      rw [hready]
      rfl

/-! ### PROBE 2 — the part I claimed is hard: the MAXIMUM is at the LAST set bit -/

theorem popCountBelow_succ (n a : Nat) :
    popCountBelow (n + 1) a = popCountBelow n a + (if a.testBit n then 1 else 0) := by
  show ((List.range (n + 1)).filter (fun i => a.testBit i)).length = _
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : a.testBit n <;> simp [h, popCountBelow]

theorem popCountBelow_mono (a : Nat) : ∀ m n, m ≤ n → popCountBelow m a ≤ popCountBelow n a := by
  intro m n
  induction n with
  | zero => intro h; rw [Nat.le_zero.mp h]
  | succ k ih =>
      intro h
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · exact le_trans (ih (by omega)) (by rw [popCountBelow_succ]; omega)
      · rw [show m = k + 1 from by omega]

/-- Every set bit below `n` has strictly fewer set bits below IT than `n` has. -/
theorem popCountBelow_lt_of_testBit (a n k : Nat) (hk : k < n) (hb : a.testBit k) :
    popCountBelow k a + 1 ≤ popCountBelow n a := by
  have h1 : popCountBelow (k + 1) a = popCountBelow k a + 1 := by
    rw [popCountBelow_succ, if_pos hb]
  rw [← h1]
  exact popCountBelow_mono a (k + 1) n (by omega)

/-- **THE ARGMAX EXISTS.**  A nonzero population below `n` has a LAST set bit, and the count
    strictly below it is `p − 1` — which is what pins the peak of the ASAP schedule. -/
theorem popCountBelow_last (a : Nat) : ∀ n, 0 < popCountBelow n a →
    ∃ j, j < n ∧ a.testBit j = true ∧ popCountBelow j a + 1 = popCountBelow n a := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [popCountBelow])
  | succ k ih =>
      intro h
      by_cases hb : a.testBit k
      · exact ⟨k, by omega, hb, by rw [popCountBelow_succ, if_pos hb]⟩
      · rw [popCountBelow_succ, if_neg hb, Nat.add_zero] at h ⊢
        obtain ⟨j, hj, hjb, hjc⟩ := ih h
        exact ⟨j, by omega, hjb, hjc⟩

/-! ### PROBE 3 — the ORACLE band: `p` operations all sharing the target, so they SERIALISE -/

/-- **The oracle band.**  Every `CNOT` touches the shared target `c`, so the `j`-th one runs at
    `ready c + j` and set-bit wire `k` is left at `ready c + popCountBelow k a + 1`.

    `hdom` (the target is never earlier than any input wire) is what makes the `max` collapse; it
    holds in DJ because the target has had `X` and `H` while the inputs have had one `H`. -/
theorem sched_oracleBand (st : Sched) (a c : Nat)
    (hdom : ∀ k, st.ready k ≤ st.ready c) : ∀ m : Nat, m ≤ c →
    schedAll st (concatMap
        (fun k => if a.testBit k then [[k, c]] else []) m)
      = ⟨fun q => if q = c then st.ready c + popCountBelow m a
                  else if q < m then
                    (if a.testBit q then st.ready c + popCountBelow q a + 1 else st.ready q)
                  else st.ready q,
         if popCountBelow m a = 0 then st.depth
         else max st.depth (st.ready c + popCountBelow m a)⟩ := by
  intro m
  induction m with
  | zero =>
      intro _
      show st = _
      cases st
      simp only [popCountBelow, List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero,
        Sched.mk.injEq]
      constructor
      · funext q; by_cases h : q = c <;> simp [h]
      · simp
  | succ k ih =>
      intro hk
      rw [concatMap_succ]
      rw [schedAll_append, ih (by omega)]
      by_cases hb : a.testBit k
      · -- a CNOT fires: it runs one tick after the target, and drags wire `k` up with it
        rw [if_pos hb]
        show stepAll _ [k, c] = _
        have hkc : k ≠ c := by omega
        have hfold : ([k, c] : List Nat).foldl (fun x r => max x
              (if r = c then st.ready c + popCountBelow k a
               else if r < k then
                 (if a.testBit r then st.ready c + popCountBelow r a + 1 else st.ready r)
               else st.ready r)) 0
            = st.ready c + popCountBelow k a := by
          show max (max 0 (if k = c then _ else if k < k then _ else st.ready k))
                (if c = c then st.ready c + popCountBelow k a else _) = _
          rw [if_pos rfl, if_neg hkc, if_neg (Nat.lt_irrefl k), Nat.zero_max]
          exact Nat.max_eq_right (le_trans (hdom k) (Nat.le_add_right _ _))
        show (⟨fun q => if ([k, c] : List Nat).contains q
                then 1 + ([k, c] : List Nat).foldl (fun x r => max x
                  (if r = c then st.ready c + popCountBelow k a
                   else if r < k then
                     (if a.testBit r then st.ready c + popCountBelow r a + 1 else st.ready r)
                   else st.ready r)) 0
                else (if q = c then st.ready c + popCountBelow k a
                      else if q < k then
                        (if a.testBit q then st.ready c + popCountBelow q a + 1 else st.ready q)
                      else st.ready q),
               max (if popCountBelow k a = 0 then st.depth
                    else max st.depth (st.ready c + popCountBelow k a))
                 (1 + ([k, c] : List Nat).foldl (fun x r => max x
                   (if r = c then st.ready c + popCountBelow k a
                    else if r < k then
                      (if a.testBit r then st.ready c + popCountBelow r a + 1 else st.ready r)
                    else st.ready r)) 0)⟩ : Sched) = _
        rw [hfold, popCountBelow_succ, if_pos hb]
        have hready : (fun q => if ([k, c] : List Nat).contains q
                        then 1 + (st.ready c + popCountBelow k a)
                        else (if q = c then st.ready c + popCountBelow k a
                              else if q < k then
                                (if a.testBit q then st.ready c + popCountBelow q a + 1
                                 else st.ready q)
                              else st.ready q))
            = fun q => if q = c then st.ready c + (popCountBelow k a + 1)
                       else if q < k + 1 then
                         (if a.testBit q then st.ready c + popCountBelow q a + 1 else st.ready q)
                       else st.ready q := by
          funext q
          by_cases hqc : q = c
          · subst hqc; simp; omega
          · by_cases hqk : q = k
            · subst hqk; simp [hqc, hb]; omega
            · by_cases hlt : q < k
              · simp [hqc, hqk, hlt, show q < k + 1 by omega]
              · simp [hqc, hqk, hlt, show ¬ q < k + 1 by omega]
        rw [hready]
        have hne : ¬ (popCountBelow k a + 1 = 0) := by omega
        rw [if_neg hne]
        congr 1
        by_cases hp : popCountBelow k a = 0
        · rw [if_pos hp]; omega
        · rw [if_neg hp]; omega
      · -- no CNOT: the band contributes nothing at this index
        rw [if_neg hb]
        show schedAll _ [] = _
        rw [popCountBelow_succ, if_neg hb, Nat.add_zero]
        show (⟨_, _⟩ : Sched) = _
        congr 1
        funext q
        by_cases hqc : q = c
        · simp [hqc]
        · by_cases hlt : q < k
          · simp [hqc, hlt, show q < k + 1 by omega]
          · by_cases hqk : q = k
            · simp [hqk, hb]
            · simp [hqc, hlt, show ¬ q < k + 1 by omega]

#verify_clean FormalRV.Examples.DJ.Spec.sched_oracleBand
#verify_clean FormalRV.Examples.DJ.Spec.sched_singleWireBand
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_succ
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_mono
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_lt_of_testBit
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_last



/-! ### §12.10 `R_depth_holds`

`dj_depth_eq` closes the ASAP-schedule equation at abstract `n`, abstract secret `a` and abstract
record base, by composing the six bands of `djWires` through `schedAll_append`:

  first `H` band → every input wire at `1` (disjoint, one layer) ·
  `X`/`H` on the target → `2` ·
  the oracle → its `p` `CNOT`s ALL share the target, so they serialise to `2 + p`, leaving set-bit
    wire `k` at `3 + popCountBelow k a` ·
  second `H` band → peak `3 + p` ·
  the readout band → two operations per wire, both on `{k, rec + k}` → `5 + p`, and `4` when
    `p = 0`.

The peak is pinned by `popCountBelow_last` (§12.9): the maximum is attained at the last set bit,
where the count strictly below is `p − 1`.  `maxUpTo_eq_max` turns "upper bound + attained" into an
equality, which is what lets a `max` over a data-dependent family be evaluated.

With this field, `djObligations_proved` needs no hypothesis, `djSpecProved` is an inhabited
`GadgetSpec`, and `dj_decides_constancy_final` says unconditionally: at every `W`-admitted
parameter point the Deutsch–Jozsa program lowers, does at least one operation, and its record band
reads all-zero iff `f_a` is constant — with one oracle query, ∀ `dim`, ∀ `n`, ∀ `a`, ∀ `rec`.
-/

/-! ### `maxUpTo`, evaluated -/

theorem maxUpTo_le (f : Nat → Nat) (d B : Nat) : ∀ n, d ≤ B → (∀ k, k < n → f k ≤ B) →
    maxUpTo f n d ≤ B := by
  intro n
  induction n with
  | zero => intro hd _; exact hd
  | succ k ih => intro hd h; exact max_le (ih hd (fun j hj => h j (by omega))) (h k (by omega))

theorem d_le_maxUpTo (f : Nat → Nat) (d : Nat) : ∀ n, d ≤ maxUpTo f n d := by
  intro n
  induction n with
  | zero => exact le_refl d
  | succ k ih => exact le_trans ih (le_max_left _ _)

theorem le_maxUpTo (f : Nat → Nat) (d : Nat) : ∀ n j, j < n → f j ≤ maxUpTo f n d := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j k with hlt | hge
      · exact le_trans (ih j hlt) (le_max_left _ _)
      · rw [show j = k from by omega]; exact le_max_right _ _

/-- `maxUpTo` is `max d B` once `B` is an upper bound that is ATTAINED. -/
theorem maxUpTo_eq_max (f : Nat → Nat) (d B n : Nat)
    (hub : ∀ k, k < n → f k ≤ B) (hj : ∃ j, j < n ∧ f j = B) :
    maxUpTo f n d = max d B := by
  obtain ⟨j, hjn, hfj⟩ := hj
  refine Nat.le_antisymm
    (maxUpTo_le f d (max d B) n (le_max_left _ _)
      (fun k hk => le_trans (hub k hk) (le_max_right _ _)))
    (max_le (d_le_maxUpTo f d n) (hfj ▸ le_maxUpTo f d n j hjn))

/-! ### `B6` — the readout band: TWO operations per wire, each on `{k, rec + k}` -/

theorem sched_ext (x y : Sched) (h1 : x.ready = y.ready) (h2 : x.depth = y.depth) : x = y := by
  cases x; cases y; simp_all

/-- One operation on a support whose LATEST wire is `w`. -/
theorem schedAll_single (S : Sched) (s : List Nat) : schedAll S [s] = stepAll S s := rfl

theorem stepAll_eval (S : Sched) (s : List Nat) (w : Nat)
    (hw : s.foldl (fun x r => max x (S.ready r)) 0 = w) :
    stepAll S s = ⟨fun q => if s.contains q then 1 + w else S.ready q, max S.depth (1 + w)⟩ := by
  rw [← hw]; rfl

/-- **`B6` — the readout band, as `Circ.mzInto` now lowers it.**  TWO operations per trip, each on
    the SAME support `{k, rec + k}`: the measurement (which writes the record slot itself) and the
    `cif`-guarded reset.  There is no longer a `CX` copy between them, so the cell is two layers
    deep, not three, and the record slot ends level with the qubit rather than one tick behind it.

    The hypothesis is now `st.ready (rec + q) ≤ st.ready q` — NOT `… + 1`.  With both operations
    touching both wires the record slot is read on the FIRST operation, so its readiness has to be
    dominated outright for the `max` to collapse; the old cell only read it on the second. -/
theorem sched_recordBand (st : Sched) (rec : Nat) : ∀ m : Nat, m ≤ rec →
    (∀ q, q < m → st.ready (rec + q) ≤ st.ready q) →
    schedAll st (concatMap (fun k => [[k, rec + k], [k, rec + k]]) m)
      = ⟨fun q => if q < m then st.ready q + 2
                  else if rec ≤ q ∧ q - rec < m then st.ready (q - rec) + 2
                  else st.ready q,
         maxUpTo (fun k => st.ready k + 2) m st.depth⟩ := by
  intro m
  induction m with
  | zero =>
      intro _ _
      show st = _
      refine sched_ext _ _ ?_ rfl
      funext q
      simp
  | succ k ih =>
      intro hk hrec
      rw [concatMap_succ, schedAll_append, ih (by omega) (fun q hq => hrec q (by omega))]
      have hkey := hrec k (by omega)
      show schedAll (⟨_, _⟩ : Sched) [[k, rec + k], [k, rec + k]] = _
      -- ── step 0: the IH state, read at the two wires this cell touches ──
      set B : Sched :=
        ⟨fun q => if q < k then st.ready q + 2
                  else if rec ≤ q ∧ q - rec < k then st.ready (q - rec) + 2 else st.ready q,
         maxUpTo (fun j => st.ready j + 2) k st.depth⟩ with hBdef
      have hB : B.ready k = st.ready k := by
        rw [hBdef]
        show (if k < k then st.ready k + 2
              else if rec ≤ k ∧ k - rec < k then st.ready (k - rec) + 2 else st.ready k) = _
        rw [if_neg (Nat.lt_irrefl k), if_neg (by omega)]
      have hBR : B.ready (rec + k) = st.ready (rec + k) := by
        rw [hBdef]
        show (if rec + k < k then st.ready (rec + k) + 2
              else if rec ≤ rec + k ∧ rec + k - rec < k then st.ready (rec + k - rec) + 2
              else st.ready (rec + k)) = _
        rw [if_neg (by omega), if_neg (by omega)]
      -- ── the two operations of the cell, innermost first ──
      show stepAll (stepAll B [k, rec + k]) [k, rec + k] = _
      rw [stepAll_eval B [k, rec + k] (st.ready k)
        (by show max (max 0 (B.ready k)) (B.ready (rec + k)) = _; rw [hB, hBR]; omega)]
      set C : Sched :=
        ⟨fun q => if ([k, rec + k] : List Nat).contains q then 1 + st.ready k else B.ready q,
         max B.depth (1 + st.ready k)⟩ with hCdef
      have hC : C.ready k = 1 + st.ready k := by
        rw [hCdef]; show (if ([k, rec + k] : List Nat).contains k then _ else _) = _
        rw [if_pos (by simp)]
      have hCR : C.ready (rec + k) = 1 + st.ready k := by
        rw [hCdef]; show (if ([k, rec + k] : List Nat).contains (rec + k) then _ else _) = _
        rw [if_pos (by simp)]
      rw [stepAll_eval C [k, rec + k] (1 + st.ready k)
        (by
          show max (max 0 (C.ready k)) (C.ready (rec + k)) = _
          rw [hC, hCR]; omega)]
      -- ── assemble ──
      refine sched_ext _ _ ?_ ?_
      · funext q
        show (if ([k, rec + k] : List Nat).contains q then 1 + (1 + st.ready k) else C.ready q)
            = (if q < k + 1 then st.ready q + 2
               else if rec ≤ q ∧ q - rec < k + 1 then st.ready (q - rec) + 2 else st.ready q)
        by_cases hq : q = k
        · have hr : st.ready q = st.ready k := by rw [hq]
          rw [if_pos (by simp [hq]), if_pos (show q < k + 1 by omega)]
          omega
        · by_cases hqr : q = rec + k
          · have hr : st.ready (q - rec) = st.ready k := by
              congr 1; omega
            rw [if_pos (by simp [hqr]), if_neg (show ¬ q < k + 1 by omega),
              if_pos (show rec ≤ q ∧ q - rec < k + 1 from ⟨by omega, by omega⟩)]
            omega
          · rw [if_neg (by simp; omega)]
            show (if ([k, rec + k] : List Nat).contains q then 1 + st.ready k else B.ready q) = _
            rw [if_neg (by simp; omega), hBdef]
            show (if q < k then st.ready q + 2
                  else if rec ≤ q ∧ q - rec < k then st.ready (q - rec) + 2 else st.ready q) = _
            by_cases hlt : q < k
            · rw [if_pos hlt, if_pos (show q < k + 1 by omega)]
            · rw [if_neg hlt, if_neg (show ¬ q < k + 1 by omega)]
              by_cases hin : rec ≤ q ∧ q - rec < k
              · rw [if_pos hin, if_pos ⟨hin.1, by omega⟩]
              · rw [if_neg hin, if_neg (by rintro ⟨h1, h2⟩; exact hin ⟨h1, by omega⟩)]
      · show max C.depth (1 + (1 + st.ready k))
            = maxUpTo (fun j => st.ready j + 2) (k + 1) st.depth
        rw [hCdef, hBdef]
        show max (max (maxUpTo (fun j => st.ready j + 2) k st.depth) (1 + st.ready k))
              (1 + (1 + st.ready k))
            = max (maxUpTo (fun j => st.ready j + 2) k st.depth) (st.ready k + 2)
        omega

theorem maxUpTo_const (c d n : Nat) (hn : 0 < n) : maxUpTo (fun _ => c) n d = max d c :=
  maxUpTo_eq_max _ d c n (fun _ _ => le_refl c) ⟨0, hn, rfl⟩

/-! ### The six-band composition -/

/-- **THE DEPTH EQUATION**, at abstract `n`, abstract secret `a` and abstract record base.
    `p + 5` when the oracle fires at all, `4` when it does not — independent of `n`, against a gate
    count of `4n + 2 + p` (see `djSups`).  That gap is the parallelism claim.

    The readout cell `Circ.mzInto` lowers to two operations on `{k, rec + n + k}`, because the
    measurement writes the record slot itself; the §R `#guard` checks the value.
    `sched_recordBand` takes the band base as a parameter, and the schedule depends on it only
    through "record wires are untouched when the readout starts", which `W4` gives. -/
theorem dj_depth_eq (env : VarEnv) (hn : 0 < djN env) (hnr : djN env < djRec env) :
    (FormalRV.QParam.ExH.schedAll ⟨fun _ => 0, 0⟩ (djWires env)).depth
      = (if popCountBelow (djN env) (djA env) = 0 then 4
         else popCountBelow (djN env) (djA env) + 5) := by
  -- the record band starts STRICTLY above the target: `rec + n > n` because `rec > n ≥ 1`.
  have hle : djN env < djRecBase env := by
    have h : djRecBase env = djRec env + djN env := rfl
    omega
  set n := djN env with hnd
  set a := djA env with had
  set rec := djRecBase env with hrd
  rw [djWires, ← hnd, ← had, ← hrd]
  rw [schedAll_append, schedAll_append, schedAll_append, schedAll_append, schedAll_append]
  -- B1: the first H band
  rw [sched_singleWireBand ⟨fun _ => 0, 0⟩ n]
  rw [show maxUpTo (fun _ : Nat => 1 + 0) n 0 = 1 from by
    rw [maxUpTo_const 1 0 n hn]; omega]
  have hS1 : (⟨fun q => if q < n then 1 + (⟨fun _ => 0, 0⟩ : Sched).ready q
                        else (⟨fun _ => 0, 0⟩ : Sched).ready q, 1⟩ : Sched)
      = ⟨fun q => if q < n then 1 else 0, 1⟩ := by
    refine sched_ext _ _ ?_ rfl
    funext q
    by_cases h : q < n <;> simp [h]
  rw [hS1]
  -- B2 and B3: the X and the H on the target
  have hS3 : schedAll (schedAll (⟨fun q => if q < n then 1 else 0, 1⟩ : Sched) [[n]]) [[n]]
      = ⟨fun q => if q = n then 2 else if q < n then 1 else 0, 2⟩ := by
    refine sched_ext _ _ ?_ ?_
    · funext q
      by_cases hq : q = n <;> simp [schedAll, stepAll, hq]
    · simp [schedAll, stepAll, Nat.lt_irrefl]
  rw [hS3]
  -- B4: the oracle.  from here on the states are normalised POINTWISE, never restated whole
  set r3 : Nat → Nat := fun q => if q = n then 2 else if q < n then 1 else 0 with hr3
  have h3n : r3 n = 2 := by rw [hr3]; simp
  have h3k : ∀ k, k < n → r3 k = 1 := by
    intro k hk; rw [hr3]; simp only []; rw [if_neg (by omega), if_pos hk]
  rw [sched_oracleBand ⟨r3, 2⟩ a n
    (fun k => by
      show r3 k ≤ r3 n
      rw [h3n, hr3]
      simp only []
      split
      · omega
      · split <;> omega) n (le_refl n)]
  -- B5: the second H band
  rw [sched_singleWireBand _ n]
  -- B6: the readout band
  -- the record band now reads `rec + q` on its FIRST operation, so the hypothesis is the
  -- outright domination `ready (rec + q) ≤ ready q`, not `≤ ready q + 1`.  It holds because no
  -- band before `B6` has ever touched a record wire: `ready (rec + q)` is still `0`.
  rw [sched_recordBand _ rec n (by omega) (fun q hq => by
    show (if rec + q < n then 1 + _ else _) ≤ _
    rw [if_neg (by omega)]
    show (if rec + q = n then (⟨r3, 2⟩ : Sched).ready n + popCountBelow n a
          else if rec + q < n then _ else (⟨r3, 2⟩ : Sched).ready (rec + q)) ≤ _
    rw [if_neg (by omega), if_neg (by omega)]
    show r3 (rec + q) ≤ _
    rw [hr3]
    simp only []
    rw [if_neg (by omega), if_neg (by omega)]
    exact Nat.zero_le _)]
  -- what is left is `Nat` arithmetic over two nested `maxUpTo`s
  have hR4 : ∀ k, k < n →
      (if k = n then 2 + popCountBelow n a
       else if k < n then (if a.testBit k then 2 + popCountBelow k a + 1 else r3 k) else r3 k)
        = (if a.testBit k then 3 + popCountBelow k a else 1) := by
    intro k hk
    rw [if_neg (by omega), if_pos hk, h3k k hk]
    by_cases hb : a.testBit k <;> simp [hb] <;> omega
  show maxUpTo (fun k => (if k < n then 1 + _ else _) + 2) n
        (maxUpTo (fun k => 1 + _) n (if popCountBelow n a = 0 then (⟨r3, 2⟩ : Sched).depth
          else max (⟨r3, 2⟩ : Sched).depth ((⟨r3, 2⟩ : Sched).ready n + popCountBelow n a))) = _
  rw [show (⟨r3, 2⟩ : Sched).ready n = 2 from h3n,
    show (⟨r3, 2⟩ : Sched).depth = 2 from rfl]
  by_cases hp : popCountBelow n a = 0
  · have hnb : ∀ k, k < n → a.testBit k = false := by
      intro k hk
      by_contra hb
      have := popCountBelow_lt_of_testBit a n k hk (by simpa using hb)
      omega
    rw [maxUpTo_eq_max _ _ 4 n
        (fun k hk => by simp only []; rw [if_pos hk, hR4 k hk, hnb k hk]; simp)
        ⟨0, hn, by simp only []; rw [if_pos hn, hR4 0 hn, hnb 0 hn]; simp⟩]
    rw [maxUpTo_eq_max _ _ 2 n
        (fun k hk => by simp only []; rw [hR4 k hk, hnb k hk]; simp)
        ⟨0, hn, by simp only []; rw [hR4 0 hn, hnb 0 hn]; simp⟩,
      if_pos hp]
    rw [if_pos hp]
    omega
  · obtain ⟨j, hjn, hjb, hjc⟩ := popCountBelow_last a n (by omega)
    rw [maxUpTo_eq_max _ _ (5 + popCountBelow n a) n
        (fun k hk => by
          simp only []
          rw [if_pos hk, hR4 k hk]
          by_cases hb : a.testBit k
          · rw [if_pos hb]
            have := popCountBelow_lt_of_testBit a n k hk hb
            omega
          · rw [if_neg hb]; omega)
        ⟨j, hjn, by simp only []; rw [if_pos hjn, hR4 j hjn, if_pos hjb]; omega⟩]
    rw [maxUpTo_eq_max _ _ (3 + popCountBelow n a) n
        (fun k hk => by
          simp only []
          rw [hR4 k hk]
          by_cases hb : a.testBit k
          · rw [if_pos hb]
            have := popCountBelow_lt_of_testBit a n k hk hb
            omega
          · rw [if_neg hb]; omega)
        ⟨j, hjn, by simp only []; rw [hR4 j hjn, if_pos hjb]; omega⟩,
      if_neg hp]
    rw [if_neg hp]
    omega

/-- **DISCHARGED — `DJObligations.R_depth_holds`, THE LAST FIELD.** -/
theorem dj_R_depth_holds : dj_R_depth :=
  dj_R_depth_of_depth_eq (fun env hn hnr => by
    rw [circDepth_djPeval env]
    exact dj_depth_eq env hn hnr)

/-- **ALL NINE OBLIGATIONS, DISCHARGED.**  No hypothesis remains. -/
def djObligations_proved : DJObligations := djObligations_of_R_depth dj_R_depth_holds

/-- **THE DELIVERABLE.**  `FormalRV/QParamSpec/SPECS.md` §1 as an INHABITED `GadgetSpec` —
    W/S/A/R/N, every line a field, every field a theorem. -/
noncomputable def djSpecProved : FormalRV.QParamSpec.GadgetSpec := djSpec djObligations_proved

/-- **DEUTSCH–JOZSA IS DECIDED, UNCONDITIONALLY.**  ∀ `dim`, ∀ `n`, ∀ secret `a`,
    ∀ record base, at every `W`-admitted point: the program lowers, does at least one operation,
    and its record band reads all-zero **iff `f_a` is CONSTANT** — with ONE oracle query. -/
theorem dj_decides_constancy_final (dim : Nat) (env : VarEnv) (hw : dj_W dim env) :
    ∃ C : FormalRV.Framework.BaseCom dim,
      (FormalRV.QParam.elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < FormalRV.QParamSpec.comOps C
        ∧ (probAllRecordsZero dim
              (FormalRV.Framework.BaseCom.c_eval C
                (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false)))
              (djRecBase env) (djN env) = 1
            ↔ ∀ x, djF (djN env) (djA env) x = false) :=
  dj_decides_constancy_of_R_depth dj_R_depth_holds dim env hw

#verify_clean FormalRV.Examples.DJ.Spec.maxUpTo_eq_max
#verify_clean FormalRV.Examples.DJ.Spec.sched_recordBand
#verify_clean FormalRV.Examples.DJ.Spec.dj_depth_eq
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_decides_constancy_final
-- THESE TWO WERE UNGATED.  `djSpecProved` is the suite's ONE inhabited `GadgetSpec` and the
-- file's headline deliverable, and nothing was checking its axioms.  An obligation that is not
-- under the verifier is not a closed obligation, however green the build looks.
#verify_clean FormalRV.Examples.DJ.Spec.djObligations_proved
#verify_clean FormalRV.Examples.DJ.Spec.djSpecProved


/-! ## §13. DJ's read-off and `|−⟩` projector are the core's

`recProj`, `probAllRecordsZero` and `minusProj` are DJ's spellings of the core's band projector,
Born read-off and `|−⟩` projector (`QParamSpec/QParam/QParamMeaning.lean`: `bandProj`,
`bandReadsProb`, `pmProj`). DJ's `probAllRecordsZero` is `(tr (P ρ Pᴴ)).re` where the core reads
`tr (P ρ)`; the two agree because `P` is a Hermitian idempotent. These theorems state each
agreement; `scripts/checks/check_one_semantics.py` requires them as the pins of DJ's copies. -/

section CoreBridge

open FormalRV.QParamSpec.QParamSpec.Meaning (bandProj bandReadsProb bandProj_eq_padBand
  padBand_trace_sandwich bool_to_matrix_idem pmProj pmMat)
open FormalRV.QParamSpec.QParamSpec.Bridge (recWires bandProj_recWires recWires_nodup)

/-- The bit pattern of `0` is `false` everywhere, so the core's `bandProj … (Nat.testBit 0)` on
    the record band IS DJ's all-zeros `recProj`. -/
theorem djRecProj_eq (dim rec n : Nat) :
    recProj dim rec n = bandProj dim (recWires rec n) (Nat.testBit 0) := by
  rw [bandProj_recWires]
  unfold recProj
  simp only [Nat.zero_testBit]
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.foldl_append, ih]
      simp

/-- DJ's read-off, written entirely in core vocabulary. -/
theorem dj_probAllRecordsZero_eq (dim rec n : Nat) (ρ : DensityMat dim) :
    probAllRecordsZero dim ρ rec n
      = (Matrix.trace (bandProj dim (recWires rec n) (Nat.testBit 0) * ρ
          * (bandProj dim (recWires rec n) (Nat.testBit 0))ᴴ)).re := by
  unfold probAllRecordsZero
  rw [djRecProj_eq]

/-- **DJ's `Pr[all records = 0]` IS the core's `Pr[c[0,n) = 0]`** — same projector, same number. -/
theorem dj_probAllRecordsZero_is_bandReadsProb (dim rec n : Nat) (ρ : DensityMat dim) :
    probAllRecordsZero dim ρ rec n = (bandReadsProb dim (recWires rec n) 0 ρ).re := by
  rw [dj_probAllRecordsZero_eq]
  unfold bandReadsProb
  rw [bandProj_eq_padBand]
  rw [padBand_trace_sandwich dim _ (recWires_nodup rec n) _
        (fun j => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose _)
        (fun j => bool_to_matrix_idem _)]

/-- DJ's `|−⟩` projector is the core's `pmProj … true`, by `rfl`. -/
theorem minusProj_is_pmProj (dim q : Nat) : minusProj q dim = pmProj dim q true := rfl

/-- …and DJ's `minusProj_eq_pad` is the core's `pmProj_eq_pad`, stated as a consumer of DJ's
    lemma so that a drift between the two fails here. -/
theorem dj_minusProj_eq_pad_is_the_core_lemma (dim q : Nat) :
    minusProj q dim = pad_u dim q (pmMat true) :=
  minusProj_eq_pad dim q

end CoreBridge

#verify_clean FormalRV.Examples.DJ.Spec.djRecProj_eq
#verify_clean FormalRV.Examples.DJ.Spec.dj_probAllRecordsZero_is_bandReadsProb
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_is_pmProj
#verify_clean FormalRV.Examples.DJ.Spec.dj_minusProj_eq_pad_is_the_core_lemma

end FormalRV.Examples.DJ.Spec

/-! ## §11. Limits of the claims

All nine `DJObligations` fields are discharged: `djObligations_proved` takes no hypothesis,
`djSpecProved` is an inhabited `GadgetSpec`, and `dj_decides_constancy_final` is unconditional and
∀-parametric in `dim`, `n`, the secret `a` and the record base.  The Deutsch–Jozsa promise is the
theorem `dj_promise` (§1), not a field.  What a reviewer must not read into them:

  1. The record's `loopsLive` (`FormalRV/QParamSpec/Norm.lean`) is vacuous for this program (§9,
     compiled); this file adds the obligation `loopsLiveSource` instead.
  2. `loopsLiveSource` is blind to the oracle's own loop (§8), because `loopsRun` has no `.call`
     arm.  `W1` is what excludes that zero-trip point.
  3. `Layering.supportsOf`'s `.getD []` makes `circDepth` report `0` on an un-inlined program (§9,
     compiled).  `dj_R_depth`'s `∃ sups` clause guards it; the depth equation itself already
     excludes `0` (it asserts `4` or `p+5`), and the clause is kept as the separating obligation.
  4. `R`'s `meas = n` is not "the program measures `n` times" (§6).  The lowering contains `2n`
     `Com.meas` nodes, because `costSymN` prices `.cif` at its body while `toBaseCom` lowers it to
     a measurement.  The `R` equation as stated is true; the physical reading is not.
  5. §10's `#guard`s are instantiations and are not part of any proof.
-/
