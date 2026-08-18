/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.PassValueLoaded
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **The value column survives the LOAD/ACT/UNLOAD palindrome.**

  ## What `PassValue.lean` left open, and why it was not a detail

  `PassValue.ldOnePass_accumulates` is about `mulAddFold (.lit 2) (windowBody (qromXE …) …)` — the
  window fold of the INLINED lookup-add core.  The shipped pass body is `gLaRwAtLoaded`, which
  `TwoPass.gLaRwAtLoaded_is_loadUnload` pins (`rfl`) as the five-factor palindrome
  `load ⨾ load ⨾ inner ⨾ load ⨾ load`.  This module closes the value column across that wrapper.

  ## ⚠★★★★★ §1 first: the frozen body CANNOT carry a `denote` value theorem

  `Circ.denote`'s last three arms send `.prim`, **`.call`** and `.inv` to the identity
  (`Shor/Program/GateLang.lean:956-958`).  `gLaRwAtLoaded`'s body is FIVE `Circ.call`s and nothing
  else, so *the frozen body denotes as the identity function.*  §1 proves that, and then proves the
  consequence that matters: **any theorem of the form "the frozen body adds `v`" forces `v = 0`.**

  ⇒ So "state the milestone about the frozen body instead" is not a stricter version of this work —
  it is a FALSE version, satisfiable only at a zero increment.  The object a `denote` value theorem
  can be about is the expansion, and §2–§6 are about the expansion of the wrapper.

  ⚠ This is a real, named residual, not a discharged one: the identification of the adapter-side
  `windowBody (qromXE …)` with `expand ge2021Gadgets fuel (call "gLaRunwayAt" …)` is NOT proved here
  or anywhere.  `unaryQROMSeg` recurses on its address width, so `Circ.expand` runs out of fuel on it
  (`GateLang.lean:430-433` says exactly this) and the identification needs `expandAt`.  What IS
  pinned is the argument list and the layout (`TwoPass.ldLayout_is_program_anchored`,
  `ldTOffE_is_the_program_offset`, and §3's `ldLoad_is_program_anchored` below).

  ## The shape of the closure

  | § | content |
  |---|---|
  | §1 | the `.call` trap, as a theorem and as a forced-zero control |
  | §2 | ★ the generic lift: a value theorem through `loadUnload`, given two accumulator frames |
  | §3 | the shipped loads, numeralized, anchored to `loadedAddrE`, and their frames DISCHARGED |
  | §4 | `LoadedWindowStep` — the per-window obligations, one named field each |
  | §5 | ★★★★★ the pass over the FIVE-factor body |
  | §6 | the shipped instance: §3 discharges the two frame fields, two semantic fields remain |

  ## Why the two frames are free and the two semantic fields are not

  A `copyWindowTo` is a CX cascade into the address zone (`TwoPass` §9).  The accumulator lives at
  wires `< segBase 3 2 = 18`; the address zone starts at `40`.  So "the load does not disturb the
  accumulator" is an interval fact and §3 discharges it outright, ∀-state, which is what the wrapper's
  four intermediate states require.

  What is NOT free is `loads_establish`: the loads are what PUT the exponent and multiplier windows
  into the address zone, so the inner lookup-add's `WindowInv` — whose `addr_pinned` field says the
  address register holds `addrVal k` — holds at the POST-LOAD state and not at the entry state.  That
  is why §4 carries TWO invariants, `invOut` and `invIn`, rather than one.  Collapsing them would be
  the error that makes the whole thing vacuous.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.PassValue
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass
open FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation (shipEnv shipPos)
open FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant (WindowInv)
open FormalRV.BQAlgo (decodeReg cuccaroAdder)
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies (mulAddFold)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous
  (contiguousDecode contiguousDecode_congr)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase)

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## §1. ⚠★★★★★ THE `.call` TRAP — the frozen body denotes as the IDENTITY

Not a caveat: a load-bearing fact about which object a `denote` value theorem may be stated about. -/

/-- **`Circ.denote` sends an un-inlined call to the identity.**  `rfl` — it is the ninth-from-last arm
of the definition. -/
theorem denote_call_is_identity (env : VarEnv) (aenv : ArrEnv) (n : String) (args : List GExpr)
    (s : DState) : Circ.denote env aenv (Circ.call n args MapExpr.idM) s = s := rfl

/-- **★★★ THE FROZEN PASS BODY DENOTES AS THE IDENTITY.**

`TwoPass.gLaRwAtLoaded_is_loadUnload` pins the shipped body as `loadUnload` of three `Circ.call`s.
Under `Circ.denote` every one of the five factors is the identity, so the composite is too. -/
theorem frozen_loadUnload_denotes_as_identity (env : VarEnv) (aenv : ArrEnv)
    (n₁ n₂ n₃ : String) (a₁ a₂ a₃ : List GExpr) (s : DState) :
    Circ.denote env aenv (loadUnload (Circ.call n₁ a₁ MapExpr.idM) (Circ.call n₂ a₂ MapExpr.idM) (Circ.call n₃ a₃ MapExpr.idM)) s
      = s := rfl

/-- **⚠★★★★★ A VALUE THEOREM ON THE FROZEN BODY FORCES A ZERO INCREMENT.**

The negative control for the whole module.  If someone states "the shipped `gLaRwAtLoaded` body adds
`v` to the accumulator" directly on the frozen term, under `Circ.denote`, then `v = 0` — the statement
is satisfiable only by the degenerate increment.

⇒ This is why §2–§6 are about the EXPANSION of the wrapper and say so, rather than quietly being
about a lookalike while claiming the frozen name. -/
theorem value_on_the_frozen_body_forces_zero (env : VarEnv) (aenv : ArrEnv)
    (n₁ n₂ n₃ : String) (a₁ a₂ a₃ : List GExpr) (gSep pc q v : Nat) (t : DState)
    (h : contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv
            (loadUnload (Circ.call n₁ a₁ MapExpr.idM) (Circ.call n₂ a₂ MapExpr.idM) (Circ.call n₃ a₃ MapExpr.idM)) t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + v) :
    v = 0 := by
  rw [frozen_loadUnload_denotes_as_identity] at h
  omega

/-- ⚠★★ **…and the expanded load is NOT the identity**, so §2's object genuinely differs from §1's.

At width `1`, source base `0`, window `0`, destination `40`: the cascade drives wire `40` from a state
whose wire `0` is set.  Pairs with the control above — one says the frozen term is inert, this says
the term §3 actually runs is not. -/
theorem expanded_load_is_not_the_identity :
    (Circ.denote [] [] (copyBody (.lit 1) (.lit 0) (.lit 0) (.lit 40))
      ((fun p => decide (p = 0)), (fun _ => false))).1 40 = true := by
  rfl

/-! ## §2. ★★★★★ THE GENERIC LIFT — a value theorem through the palindrome

`TwoPass.loadUnload_reduces_to_inner` is the ONE-WIRE version of this.  The accumulator is a
`contiguousDecode` over `segBase gSep pc` wires, so the lift needs the frames at every one of them and
a `contiguousDecode` congruence — which `RunwayAdderContiguous.contiguousDecode_congr` already is. -/

/-- **★★★★★ THE VALUE COLUMN CROSSES THE WRAPPER.**

Given only that the two loads never drive an accumulator wire (∀-state — required, because the wrapper
visits four intermediate states, `TwoPass.loadUnload_visits_four_intermediate_states`), a value theorem
for `inner` AT THE POST-LOAD STATE becomes a value theorem for the whole five-factor body at the entry
state.

Both `+ v`s are the same `v`: the wrapper contributes nothing to the accumulator, which is exactly the
content — the loads are pure address-zone traffic. -/
theorem loadUnload_accumulates (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ)
    (gSep pc q v : Nat) (t : DState)
    (h₁ : ∀ (x : DState) (i : Nat), i < segBase gSep pc →
      (Circ.denote env aenv c₁ x).1 (i + q) = x.1 (i + q))
    (h₂ : ∀ (x : DState) (i : Nat), i < segBase gSep pc →
      (Circ.denote env aenv c₂ x).1 (i + q) = x.1 (i + q))
    (hinner : GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
        (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t))).1
      = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t)).1 + v) :
    GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
        (Circ.denote env aenv (loadUnload c₁ c₂ inner) t).1
      = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc t.1 + v := by
  -- * the frame bound `segBase gSep pc = pc*(2*gSep+3)` is UNCHANGED by the relayout: the
  -- contiguous workspace is `pc*(2*pieceLen+1)` and `pieceLen = gSep+1` makes those the same
  -- formula.  The decoder needs only the first `pc*(gSep+1)` of it, hence `hspan`.
  have hspan : forall p, p < pc * (gSep + 1) -> p < segBase gSep pc := by
    intro p hp
    have h : segBase gSep pc = pc * (2 * gSep + 3) := rfl
    have hle : pc * (gSep + 1) <= pc * (2 * gSep + 3) :=
      Nat.mul_le_mul_left pc (by omega)
    omega
  have hpost : GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
      (Circ.denote env aenv (loadUnload c₁ c₂ inner) t).1
    = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
        (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t))).1 := by
    refine GE2021RunwayCertificate.relocContigDecode_congr (gSep + 1) q pc _ _ (fun p hp => ?_)
    have hp' := hspan p hp
    show (Circ.denote env aenv (loadUnload c₁ c₂ inner) t).1 (p + q)
      = (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t))).1 (p + q)
    rw [loadUnload_visits_four_intermediate_states, h₁ _ p hp', h₂ _ p hp']
  have hpre : GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
      (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t)).1
    = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc t.1 := by
    refine GE2021RunwayCertificate.relocContigDecode_congr (gSep + 1) q pc _ _ (fun p hp => ?_)
    have hp' := hspan p hp
    show (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t)).1 (p + q) = t.1 (p + q)
    rw [h₂ _ p hp', h₁ _ p hp']
  rw [hpost, hinner, hpre]

/-! ## §3. THE SHIPPED LOADS — numeralized, ANCHORED, and their frames discharged

⚠★★ Why numeralized rather than `loadedAddrE (.var "wExp") …`: the fold runs in
`rwEnvOf 6 3 (3+1) 0`, which binds `bits`, `gSep`, `pieceLen` and `q` and NOTHING ELSE.  `GExpr.eval`
resolves an unbound variable to `0` silently, so `loadedAddrE`'s `.var "addrZone"` would evaluate to
`0` there and the "address zone" would collide with the accumulator.  The numeralized family is the
same fix §11 made for `ldAddrBaseE`, and it carries the same obligation: an ANCHOR. -/

/-- The exponent-window load at window `k`, at the loaded layout: `copyWindowTo(wExp, eBase, eWin,
loadedAddr k)` with `wExp = 2` and the destination numeralized. -/
def ldLoadExp : Circ := copyBody (.lit 2) (.var "eBase") (.var "eWin") ldAddrBaseE

/-- The multiplier-window load at window `k`: `copyWindowTo(wMul, srcBase, k, loadedAddr k + wExp)`
with `wMul = 1`. -/
def ldLoadMul : Circ := copyBody (.lit 1) (.var "srcBase") (.var "k") (.add ldAddrBaseE (.lit 2))

/-- **★★★ THE ANCHOR — the numeralized destination IS the program's `loadedAddrE`.**

At `fullEnvG`'s own bindings (`wExp = 2`, `wMul = 1`, `addrZone = 40`), the program's destination
expression and `ldAddrBaseE` evaluate to the same wire.  `rfl` per window: the stride
`2(wExp+wMul) + 2^⌊(wExp+wMul)/2⌋ + 2^⌈(wExp+wMul)/2⌉` is closed at those bindings and reduces to `12`.

⚠★ **Why `j < 2` and not ∀-`j`.**  `numWin = 2`, so `j < 2` IS every window of the shipped pass — but
the restriction is not chosen for that reason, it is forced.  MEASURED, not guessed: at a closed `j`
the whole evaluation folds and `rfl` closes it; at a SYMBOLIC `j` the goal becomes
`40 + j * S = 40 + j * 12` and neither `rfl`, `simp only [GExpr.eval, …]` nor
`norm_num [fullEnvG]` reduces `S` to `12` — the `List.find?` over the environment stays stuck under a
symbolic multiplier.  ★ Recorded because the ∀-`k` layout lemmas one file down (`ldAddrBaseE_at`) DO
hold symbolically: they are `rfl` against the NUMERALIZED family, which never looks anything up.  The
difference between the two is exactly the price of the anchor.

⇒ Without this, §3's frames would be about a hand-typed address family; with it they are about the
shipped one, at every window the program runs. -/
theorem ldLoad_is_program_anchored (j : Nat) (hj : j < 2) :
    (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k")).eval
        (("k", j) :: shipEnv) []
      = ldAddrBaseE.eval (("k", j) :: shipEnv) [] := by
  rcases j with _ | _ | m
  · rfl
  · rfl
  · exact absurd hj (by omega)

/-- ⚠★ **The anchor is not vacuous: the stride is `12`, not `0`.**  A destination family that did not
move with `k` would satisfy an equation of the shape above too. -/
theorem ldLoad_stride_is_twelve :
    (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k")).eval
        (("k", 1) :: shipEnv) []
      = (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k")).eval
        (("k", 0) :: shipEnv) [] + 12 := by
  rfl

/-- **★★★★ THE EXPONENT LOAD FRAMES THE ACCUMULATOR, ∀-STATE.**

`p < 18 = segBase 3 2` is the accumulator; the destination is `40 + 12k …` — an interval fact. -/
theorem ldLoadExp_frames (E : VarEnv) (A : ArrEnv) (j p : Nat) (hp : p < segBase 3 2) :
    ∀ x : DState, (Circ.denote (("k", j) :: E) A ldLoadExp x).1 (p + 0) = x.1 (p + 0) := by
  refine copyBody_denote_frame (("k", j) :: E) A (.lit 2) (.var "eBase") (.var "eWin")
    ldAddrBaseE (p + 0) (by decide) (fun i hi => ?_)
  rw [ldAddrBaseE_at j E A]
  have hp' : p < 18 := hp
  omega

/-- **★★★★ THE MULTIPLIER LOAD FRAMES THE ACCUMULATOR, ∀-STATE.** -/
theorem ldLoadMul_frames (E : VarEnv) (A : ArrEnv) (j p : Nat) (hp : p < segBase 3 2) :
    ∀ x : DState, (Circ.denote (("k", j) :: E) A ldLoadMul x).1 (p + 0) = x.1 (p + 0) := by
  refine copyBody_denote_frame (("k", j) :: E) A (.lit 1) (.var "srcBase") (.var "k")
    (.add ldAddrBaseE (.lit 2)) (p + 0) (by decide) (fun i hi => ?_)
  show p + 0 ≠ ldAddrBaseE.eval (("k", j) :: E) A + 2 + i
  rw [ldAddrBaseE_at j E A]
  have hp' : p < 18 := hp
  omega

/-- ⚠★ **The accumulator really is below the address zone**, at the shipped numbers — the interval
fact the two frames rest on, stated so it is checkable rather than implicit in an `omega`. -/
theorem ldAccumulator_is_below_the_address_zone :
    segBase 3 2 = 18 ∧ (∀ j : Nat, 18 ≤ 40 + j * 12) := by
  refine ⟨rfl, fun j => by omega⟩

/-! ## §4. THE PER-WINDOW OBLIGATIONS OF THE LOADED BODY — one named field each -/

/-- **The obligations of one LOADED window**, bundled.  Four fields, and the split between the two
invariants is the load-bearing part.

⚠ `invOut` is the invariant at the palindrome's ENTRY state; `invIn` is the one the inner lookup-add
consumes.  They are NOT the same predicate and must not be identified: the loads are precisely what
put the exponent and multiplier windows into the address zone, so `WindowInv`'s `addr_pinned` — the
field that makes the increment a function of the window index alone — is a statement about the
POST-LOAD state.  A version of this bundle with one invariant would either be unsatisfiable or would
silently be about a body whose loads do nothing. -/
structure LoadedWindowStep (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ)
    (gSep pc q : Nat) (invOut invIn : DState → Prop) (v : Nat) : Prop where
  /-- The first load never drives an accumulator wire, at EVERY state.  ∀-state is required, not
  cosmetic: the wrapper runs the term at two different intermediate states. -/
  frame_load₁ : ∀ (x : DState) (i : Nat), i < segBase gSep pc →
    (Circ.denote env aenv c₁ x).1 (i + q) = x.1 (i + q)
  /-- Likewise for the second load. -/
  frame_load₂ : ∀ (x : DState) (i : Nat), i < segBase gSep pc →
    (Circ.denote env aenv c₂ x).1 (i + q) = x.1 (i + q)
  /-- ★ **The loads establish the inner invariant.**  This is the address-zone value obligation:
  after both copies, the window's address register holds this window's address.  `TwoPass.copyBody_loads`
  is the wire-level content; assembling it into `invIn` is per-instantiation. -/
  loads_establish : ∀ t : DState, invOut t →
    invIn (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ t))
  /-- ★ **The inner lookup-add adds `v`** whenever the inner invariant holds. -/
  inner_adds : ∀ t : DState, invIn t →
    GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc (Circ.denote env aenv inner t).1
      = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc t.1 + v

/-- **★★★★★ ONE LOADED WINDOW — the FIVE-factor body — ADDS `v`.** -/
theorem loadedWindow_adds (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ)
    (gSep pc q : Nat) (invOut invIn : DState → Prop) (v : Nat)
    (H : LoadedWindowStep env aenv c₁ c₂ inner gSep pc q invOut invIn v)
    (t : DState) (ht : invOut t) :
    GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
        (Circ.denote env aenv (loadUnload c₁ c₂ inner) t).1
      = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc t.1 + v :=
  loadUnload_accumulates env aenv c₁ c₂ inner gSep pc q v t H.frame_load₁ H.frame_load₂
    (H.inner_adds _ (H.loads_establish t ht))

/-! ## §5. ★★★★★ THE PASS OVER THE FIVE-FACTOR BODY -/

/-- **★★★★★ THE MULTIPLY-ADD PASS, OVER THE LOAD/ACT/UNLOAD BODY.**

Same conclusion as `PassValue.ldOnePass_accumulates`, one structural layer up: the fold body is the
whole palindrome rather than its middle factor.

`invIn` is indexed by the window: each window's loads establish that window's own address, so a single
inner invariant across windows would be false as soon as `numWin > 1`.  ★ That indexing is the reason
this is a separate rule and not an instance of the inner one. -/
theorem loadedPass_accumulates (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (c₁ c₂ inner : Circ) (gSep pc q : Nat) (word : Nat → Nat)
    (invOut : DState → Prop) (invIn : Nat → DState → Prop)
    (hpres : ∀ (t : DState) (k : Nat), k < numWinE.eval env aenv → invOut t →
      invOut (Circ.denote (("k", (0 : Nat) + k) :: env) aenv (loadUnload c₁ c₂ inner) t))
    (H : ∀ k, k < numWinE.eval env aenv →
      LoadedWindowStep (("k", (0 : Nat) + k) :: env) aenv c₁ c₂ inner gSep pc q invOut (invIn k)
        (word k)) :
    ∀ (s : DState), invOut s →
      GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc
          (Circ.denote env aenv (mulAddFold numWinE (loadUnload c₁ c₂ inner)) s).1
        = GE2021RunwayCertificate.relocContigDecode (gSep + 1) q pc s.1
          + (((List.range (numWinE.eval env aenv)).map word).sum) :=
  GE2021FoldFunctional.mulAddFold_accumulates_inv_lt env aenv numWinE (loadUnload c₁ c₂ inner)
    gSep pc q word invOut hpres
    (fun t k hk ht => loadedWindow_adds _ aenv c₁ c₂ inner gSep pc q invOut (invIn k) (word k)
      (H k hk) t ht)

/-! ## §6. THE SHIPPED INSTANCE — two of the four fields discharged outright

What remains after this is exactly two obligations, both semantic, both named:

* `loads_establish` — the two copies put window `k`'s exponent and multiplier bits into its address
  register.  `TwoPass.copyBody_loads` is the wire-level content and `shipped_copy_disjointness` its
  two side conditions; what is missing is the assembly into `WindowInv`.
* `inner_adds` — the inner lookup-add's value step.  ⚠ This is NOT `PassValue.ldWindow_adds` modulo
  the post-load state, as an earlier draft of this line said: that lemma's increment reads the state
  and its seven hypotheses are not implied by any entry-state invariant.  `inner_adds` is genuinely
  open, and `Fold/Witness` §7 shows why an entry-state invariant of `WindowInv`'s strength cannot
  supply it — it does not bound the accumulator, so the addition can wrap.

⇒ The frame column of the wrapper is CLOSED. -/

/-- **★★★ THE TWO WRAPPER FRAMES HOLD AT THE SHIPPED LOADED LAYOUT** — so instantiating
`LoadedWindowStep` there needs only the two semantic fields. -/
theorem shipped_wrapper_frames (E : VarEnv) (A : ArrEnv) (j : Nat) :
    (∀ (x : DState) (i : Nat), i < segBase 3 2 →
      (Circ.denote (("k", j) :: E) A ldLoadExp x).1 (i + 0) = x.1 (i + 0))
    ∧ (∀ (x : DState) (i : Nat), i < segBase 3 2 →
      (Circ.denote (("k", j) :: E) A ldLoadMul x).1 (i + 0) = x.1 (i + 0)) :=
  ⟨fun x i hi => ldLoadExp_frames E A j i hi x, fun x i hi => ldLoadMul_frames E A j i hi x⟩

/-- **★★★★★ THE LOADED WINDOW STEP AT THE SHIPPED LAYOUT**, with the frame column discharged and the
two semantic obligations carried as named hypotheses. -/
theorem shipped_LoadedWindowStep (E : VarEnv) (A : ArrEnv) (j : Nat) (inner : Circ)
    (invOut invIn : DState → Prop) (v : Nat)
    (hloads : ∀ t : DState, invOut t →
      invIn (Circ.denote (("k", j) :: E) A ldLoadMul
        (Circ.denote (("k", j) :: E) A ldLoadExp t)))
    (hadds : ∀ t : DState, invIn t →
      FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 2 (Circ.denote (("k", j) :: E) A inner t).1
        = FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 2 t.1 + v) :
    LoadedWindowStep (("k", j) :: E) A ldLoadExp ldLoadMul inner 3 2 0 invOut invIn v where
  frame_load₁ := fun x i hi => ldLoadExp_frames E A j i hi x
  frame_load₂ := fun x i hi => ldLoadMul_frames E A j i hi x
  loads_establish := hloads
  inner_adds := hadds

/-! ## §7. ★★★★★ `loads_establish` REDUCED TO ONE FIELD

§4's `LoadedWindowStep.loads_establish` asks that the two loads take the palindrome's ENTRY invariant
to the invariant the inner lookup-add consumes.  Eight of `WindowInv`'s nine fields are FRAMES — the
loads drive exactly three wires, `{40+12j, 41+12j, 42+12j}`, and every other field names a wire below
`18` or the control at `900`.  §7 transports all eight and leaves `addr_pinned` carried, which is
correct: `addr_pinned` is the one field the loads are FOR.

★ Same shape as `PassValue` §2c one layer down: reduce a bundle obligation to the single field that
carries content, rather than assuming the bundle.

⚠ `no_overflow` is NOT transported by a frame, and the attempt to do so is instructive: the field
reads the accumulator at `fun i => t.1 (i + q)` for EVERY `i`, so a pointwise frame would have to hold
above the address zone too, where it is false.  It is derived instead from
`Preservation.no_overflow_is_implied` — which is sound precisely because that lemma proves the field
contentless. -/

/-- **★★★★ THE TWO LOADS FRAME EVERY WIRE OUTSIDE THEIR THREE DESTINATIONS.** -/
theorem ldLoads_frame (E : VarEnv) (A : ArrEnv) (j p : Nat)
    (h : ∀ i, i < 3 → p ≠ 40 + j * 12 + i) (x : DState) :
    (Circ.denote (("k", j) :: E) A ldLoadMul
      (Circ.denote (("k", j) :: E) A ldLoadExp x)).1 p = x.1 p := by
  have h2 : (Circ.denote (("k", j) :: E) A ldLoadMul
      (Circ.denote (("k", j) :: E) A ldLoadExp x)).1 p
      = (Circ.denote (("k", j) :: E) A ldLoadExp x).1 p := by
    refine copyBody_denote_frame (("k", j) :: E) A (.lit 1) (.var "srcBase") (.var "k")
      (.add ldAddrBaseE (.lit 2)) p (by decide) (fun i hi => ?_) _
    have hi1 : i < 1 := hi
    show p ≠ ldAddrBaseE.eval (("k", j) :: E) A + 2 + i
    rw [ldAddrBaseE_at j E A]
    have h2' := h 2 (by omega)
    omega
  have h1 : (Circ.denote (("k", j) :: E) A ldLoadExp x).1 p = x.1 p := by
    refine copyBody_denote_frame (("k", j) :: E) A (.lit 2) (.var "eBase") (.var "eWin")
      ldAddrBaseE p (by decide) (fun i hi => ?_) _
    have hi2 : i < 2 := hi
    rw [ldAddrBaseE_at j E A]
    have h0 := h 0 (by omega)
    have h1' := h 1 (by omega)
    omega
  rw [h2, h1]

/-- **★★★★★ THE LOADS PRESERVE EVERY `WindowInv` FIELD EXCEPT `addr_pinned`.**

⇒ `LoadedWindowStep.loads_establish` at the shipped layout reduces to the single obligation `hpin` —
that after both copies, window `n`'s address register holds `addrVal' n`.  That is the content of
`TwoPass.copyBody_loads` (`Gate` rail, transported by `copyBody_represents`), and it is the only thing
the loads are supposed to do. -/
theorem ldLoads_preserve_all_but_addr_pinned (E : VarEnv) (A : ArrEnv) (j : Nat) (t : DState)
    (addrVal addrVal' : Nat → Nat → Bool)
    (I : WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t)
    (hpin : ∀ n i, n < 2 → i < 3 →
      (Circ.denote (("k", j) :: E) A ldLoadMul
        (Circ.denote (("k", j) :: E) A ldLoadExp t)).1 (ldAddrBase n + i) = addrVal' n i) :
    WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal'
      (Circ.denote (("k", j) :: E) A ldLoadMul
        (Circ.denote (("k", j) :: E) A ldLoadExp t)) where
  ctrl_high := by
    rw [ldLoads_frame E A j 900 (fun i hi => by omega) t]
    exact I.ctrl_high
  ctrl_off_pp := I.ctrl_off_pp
  ctrl_off_acc := I.ctrl_off_acc
  addr_pinned := hpin
  anc_clean := by
    intro n i hn hi
    have hb : ldAncBase n = 40 + n * 12 + 3 := rfl
    rw [ldLoads_frame E A j (ldAncBase n + i) (fun i' hi' => by rw [hb]; omega) t]
    exact I.anc_clean n i hn hi
  word_clean := by
    intro jj hjj
    have hp : shipPos jj ≤ 14 := by
      rw [FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.shipPos_at]
      exact (FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldPos_le jj hjj).2
    rw [ldLoads_frame E A j (shipPos jj) (fun i' hi' => by omega) t]
    exact I.word_clean jj hjj
  high_clean := by
    intro x hx hx'
    -- RE-KEYED: the seam wire is now spelt `rwAddIdx 4 8 3 5`; the VALUE `15` is unchanged.
    have hw : FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAddBase (3 + 1) (0 + 6 / 3 * (3 + 1)) (x / 3) + x % 3 = 15 := by
      interval_cases x <;> rfl
    rw [hw, ldLoads_frame E A j 15 (fun i' hi' => by omega) t]
    have hI := I.high_clean x hx hx'
    rw [hw] at hI
    exact hI
  -- RE-KEYED: the guarded wires are the addend block's carry-in `8 + 5m + 4` and pad `8 + 5m + 3`
  -- (`{11,12,16,17}`), not the interleaved `segBase 3 m` / `addendIdx (segBase 3 m) 3` pair.
  iter_ready := by
    rw [FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff]
    have hI := (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff (3 + 1) 0 (0 + 6 / 3 * (3 + 1)) (6 / 3) t.1).mp I.iter_ready
    intro m hm
    have hs : (0 : Nat) + 6 / 3 * (3 + 1) + m * (3 + 1 + 1) + (3 + 1) = 8 + m * 5 + 4 := by omega
    have ha : (0 : Nat) + 6 / 3 * (3 + 1) + m * (3 + 1 + 1) + (3 + 1 - 1) = 8 + m * 5 + 3 := by
      omega
    have hm2 : m < 2 := hm
    refine ⟨?_, ?_⟩
    · rw [ldLoads_frame E A j (0 + 6 / 3 * (3 + 1) + m * (3 + 1 + 1) + (3 + 1))
        (fun i' hi' => by rw [hs]; omega) t]
      exact (hI m hm).1
    · rw [ldLoads_frame E A j (0 + 6 / 3 * (3 + 1) + m * (3 + 1 + 1) + (3 + 1 - 1))
        (fun i' hi' => by rw [ha]; omega) t]
      exact (hI m hm).2
  no_overflow := by
    refine FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.no_overflow_is_implied 3 0 (0 + 6 / 3 * (3 + 1)) (6 / 3)
      (by decide) _ ?_
    intro x hx
    have hx' : x < 6 := hx
    have hle : FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.rwAddIdx (3 + 1) (0 + 6 / 3 * (3 + 1)) 3 x ≤ 15 := by
      interval_cases x <;> decide
    rw [ldLoads_frame E A j (FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.rwAddIdx (3 + 1) (0 + 6 / 3 * (3 + 1)) 3 x)
      (fun i' hi' => by omega) t]
    interval_cases x
    · exact I.word_clean 0 (by decide)
    · exact I.word_clean 1 (by decide)
    · exact I.word_clean 2 (by decide)
    · exact I.word_clean 3 (by decide)
    · exact I.word_clean 4 (by decide)
    · exact I.high_clean 5 (by decide) (by decide)

/-- **★★★★★ `loads_establish`, IN THE FIELD'S OWN SHAPE, FROM `addr_pinned` ALONE.**

Plugs directly into `shipped_LoadedWindowStep`'s `hloads` slot.  Together with §3's two discharged
frames, `LoadedWindowStep` at the shipped layout now needs exactly two things: this `hpin` and the
inner value step. -/
theorem shipped_loads_establish (E : VarEnv) (A : ArrEnv) (j : Nat)
    (addrVal addrVal' : Nat → Nat → Bool)
    (hpin : ∀ t : DState,
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t →
      ∀ n i, n < 2 → i < 3 →
        (Circ.denote (("k", j) :: E) A ldLoadMul
          (Circ.denote (("k", j) :: E) A ldLoadExp t)).1 (ldAddrBase n + i) = addrVal' n i) :
    ∀ t : DState,
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t →
      WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal'
        (Circ.denote (("k", j) :: E) A ldLoadMul
          (Circ.denote (("k", j) :: E) A ldLoadExp t)) :=
  fun t I => ldLoads_preserve_all_but_addr_pinned E A j t addrVal addrVal' I (hpin t I)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.shipped_loads_establish
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldLoads_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldLoads_preserve_all_but_addr_pinned

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.denote_call_is_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.frozen_loadUnload_denotes_as_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.value_on_the_frozen_body_forces_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.expanded_load_is_not_the_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.loadUnload_accumulates
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldLoad_is_program_anchored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldLoad_stride_is_twelve
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldLoadExp_frames
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldLoadMul_frames
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.ldAccumulator_is_below_the_address_zone
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.loadedWindow_adds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.loadedPass_accumulates
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.shipped_wrapper_frames
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded.shipped_LoadedWindowStep

end FormalRV.Shor.ProgramAdapters.GE2021FoldPassValueLoaded
