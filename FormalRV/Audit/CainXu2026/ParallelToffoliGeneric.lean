/-
  FormalRV/Audit/CainXu2026/ParallelToffoliGeneric.lean — PARALLEL TOFFOLI AT AN ARBITRARY SET OF
  LOGICAL QUBITS: what addressability actually costs, and which layer of it is solved.

  `TwoToffoliOnLP.lean` compiled ONE instance, with the qubit indices written out.  The question this
  module answers is the parametric one: can the compiler emit `m` Toffoli gates at an ARBITRARY set
  of logical addresses, using pre-distilled `|CCZ⟩` states, and still get a checked width-2 schedule?

  There are three separate addressability layers, and they are in very different states.

  ## (1) SYNTACTIC addressability — was BROKEN, fixed here.

  `PPMStmt.wfAt` demands `sortedStrict`: a Pauli product must list its qubits in strictly increasing
  order.  So `[Z̄ a, Z̄ m]` is well-formed only when `a < m`.  `TwoToffoliOnLP` got away with writing
  products by hand because its layout put all data below all magic.  At an arbitrary address set that
  is false half the time, and there was NO canonicalising constructor anywhere in the repo
  (`grep` for a `PauliProduct` sort returns nothing).  `zz` below is that constructor, and
  `zz_wf` is ∀-address.

  ## (2) ALLOCATION addressability — solved, and for a reason specific to this gate.

  `BlockHomogeneous.blockHomogeneous` is the criterion for "this PPM lowers with the right
  stabilizer": factors sharing a block must agree on their Pauli kind.  A CNOT fails it —
  `cx_not_homogeneous_at_three` is why the 7-block, 3-logicals-per-block Shor layout is unlowerable,
  and it is one of the sharpest defects in this repo.

  CCZ teleportation does not fail it, ever.  Every product it emits is `Z̄`-only, so the
  same-block-same-kind test is satisfied by BOTH factors having kind `z`, at EVERY `perBlock`
  (`parToffoli_block_homogeneous`).  This is a real advantage of the paper's magic-state route over
  gate-by-gate CNOT compilation, and it is not folklore here — it is the difference between an
  allocation that lowers and one that does not.

  ## (3) PHYSICAL addressability — ⚠ NOT SOLVED, and the paper says it is exponential.

  Measuring an arbitrary logical Pauli `P̄` on the processor block needs a surgery ancilla system
  BUILT FOR THAT OPERATOR.  main.tex:448: using standard constructions "the number of distinct
  ancilla systems scales as `O(k_m)`, `O(k_f)`, and `O(exp(k_p))` in the worst case".  The `exp` is
  on the processor — exactly where arbitrary-address Toffolis live.  The paper's mitigations are
  reconfigurable atom optics (one zone, reprogrammed per operator, at a classical-control cost) and
  code automorphisms, which cut the MEMORY gadget count to 112/144 — a result for single-qubit `X̄ⱼ`
  on the memory code, not for arbitrary processor operators.

  Nothing in this repo constructs an ancilla system for even ONE logical operator of `lpproc`; the
  Table-3 triples in `LPNeutralAtomLedger` are transcriptions, not derivations.  So §4 below states
  the boundary rather than crossing it.

  ## Summary

  Layers (1) and (2) are ∀-address here.  Layer (3) is where "compile any parallel Toffoli on any
  set of logical qubits" actually stops, and it stops for a reason the paper itself quantifies.
-/
import FormalRV.Audit.CainXu2026.TwoToffoliOnLP
import FormalRV.QEC.Semantics.BlockHomogeneous
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.ParToffoli

open FormalRV.QEC.Semantics.Sched
open FormalRV.QEC.Semantics.NoPair (ppmCompat)
open FormalRV.PPM.Prog
open FormalRV.QEC.Semantics.BH (blockHomogeneous)
open FormalRV.QEC.LogicalLayout (stmtQubits)
open FormalRV.System.PPMBridge (sitesDisjoint ppmCompat_of_sitesDisjoint)

set_option maxRecDepth 100000

/-! ## §1. The canonicalising constructor — syntactic addressability. -/

/-- `Z̄` on one logical qubit. -/
def Z (q : Nat) : PFactor := ⟨q, .z⟩

/-- **THE CANONICAL TWO-BODY `Z̄⊗Z̄` PRODUCT AT AN ARBITRARY PAIR OF ADDRESSES.**  Sorting is not
cosmetic: `PPMStmt.wfAt` rejects an unsorted product, so without this an emitter is limited to
address sets that happen to be increasing. -/
def zz (a b : Nat) : PauliProduct := if a < b then [Z a, Z b] else [Z b, Z a]

/-- **★★★★★ WELL-FORMED AT EVERY PAIR OF DISTINCT ADDRESSES** — ∀ `a b`, no ordering assumed. -/
theorem sortedStrict_pair (x y : PFactor) : sortedStrict [x, y] = decide (x.qubit < y.qubit) := by
  simp [sortedStrict]

theorem zz_wf (a b : Nat) (h : a ≠ b) :
    sortedStrict (zz a b) = true ∧ (zz a b).isEmpty = false := by
  by_cases hab : a < b
  · rw [zz, if_pos hab]
    exact ⟨by rw [sortedStrict_pair]; simpa [Z] using hab, rfl⟩
  · have hba : b < a := by omega
    rw [zz, if_neg hab]
    exact ⟨by rw [sortedStrict_pair]; simpa [Z] using hba, rfl⟩

/-- It addresses exactly the pair it was given, in whichever order. -/
theorem zz_qubits (a b : Nat) : (zz a b) = [Z a, Z b] ∨ (zz a b) = [Z b, Z a] := by
  unfold zz; by_cases hab : a < b <;> simp [hab]

/-! ## §2. The emitter, at an arbitrary list of gate sites. -/

/-- One Toffoli's addresses: three data logicals and the three logicals holding its pre-distilled
`|CCZ⟩` state.  Assumed already distilled, per the question — `useCCZ` consumes, it does not make. -/
structure CCZSite where
  (a b c : Nat)
  (m₀ m₁ m₂ : Nat)
  deriving Repr, DecidableEq

/-- The six addresses one gate touches. -/
def CCZSite.qubits (g : CCZSite) : List Nat := [g.a, g.b, g.c, g.m₀, g.m₁, g.m₂]

/-- A gate site is usable when its six addresses are distinct. -/
def CCZSite.okB (g : CCZSite) : Bool := decide g.qubits.Nodup

/-- A round of measurements binding consecutive slots from `off`. -/
def measRound (off : Nat) : List PauliProduct → PPMProg
  | []     => []
  | p :: t => .measure off p :: measRound (off + 1) t

/-- A round of degree-2 AND-monomial frame corrections. -/
def corrRound : List (List CVar × PauliProduct) → PPMProg
  | []     => []
  | x :: t => .correctQ [x.1] x.2 [] :: corrRound t

/-- **★★★★★★ `m` TOFFOLI GATES AT AN ARBITRARY SET OF LOGICAL ADDRESSES.**

Emitted round by round so the gates INTERLEAVE — `TwoToffoliOnLP` showed that the interleaving, not
the statement set, is what buys the 2×.  Gate `i` of `m` takes outcome slots `i`, `m+i`, `2m+i`, so
the slot discipline `wfAt` demands (`dst = bound`) holds by construction at any `m`. -/
def parToffoli (gs : List CCZSite) : PPMProg :=
  let m := gs.length
  let ix := gs.zipIdx
  gs.map (fun g => .useCCZ g.m₀ g.m₁ g.m₂)
  ++ measRound 0 (gs.map (fun g => zz g.a g.m₀))
  ++ measRound m (gs.map (fun g => zz g.b g.m₁))
  ++ measRound (2 * m) (gs.map (fun g => zz g.c g.m₂))
  ++ corrRound (ix.map (fun p => ([m + p.2, 2 * m + p.2], [Z p.1.a])))
  ++ corrRound (ix.map (fun p => ([p.2, 2 * m + p.2], [Z p.1.b])))
  ++ corrRound (ix.map (fun p => ([p.2, m + p.2], [Z p.1.c])))

/-- Seven statements per gate, at every `m`. -/
theorem parToffoli_length (gs : List CCZSite) : (parToffoli gs).length = 7 * gs.length := by
  have hm : ∀ (off : Nat) (ps : List PauliProduct), (measRound off ps).length = ps.length := by
    intro off ps; induction ps generalizing off with
    | nil => rfl
    | cons p t ih => simp [measRound, ih]
  have hc : ∀ xs : List (List CVar × PauliProduct), (corrRound xs).length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x t ih => simp [corrRound, ih]
  simp only [parToffoli, List.length_append, List.length_map, hm, hc, List.length_zipIdx]
  omega

/-! ## §3. ★★★★★★ ALLOCATION ADDRESSABILITY, ∀ ADDRESS AND ∀ BLOCK SIZE. -/

/-- A product all of whose factors are `Z̄` is block-homogeneous at every block size — the
same-block test is discharged by the kinds agreeing, never by the blocks differing. -/
theorem blockHomogeneous_of_allZ (perBlock : Nat) (P : PauliProduct)
    (h : P.all (fun f => f.kind == PKind.z) = true) : blockHomogeneous perBlock P = true := by
  rw [blockHomogeneous, List.all_eq_true]
  intro f hf
  rw [List.all_eq_true]
  intro g hg
  have hfz : f.kind = PKind.z := by simpa using (List.all_eq_true.mp h) f hf
  have hgz : g.kind = PKind.z := by simpa using (List.all_eq_true.mp h) g hg
  simp [hfz, hgz]

/-- Every product `parToffoli` can emit is `Z̄`-only. -/
theorem emitted_products_allZ (a b : Nat) :
    (zz a b).all (fun f => f.kind == PKind.z) = true
    ∧ ([Z a] : PauliProduct).all (fun f => f.kind == PKind.z) = true := by
  refine ⟨?_, by simp [Z]⟩
  unfold zz Z; by_cases hab : a < b <;> simp [hab]

/-- **★★★★★★ EVERY PRODUCT THE COMPILER EMITS LOWERS AT EVERY ALLOCATION.**  ∀ address pair, ∀
`perBlock`.  Contrast `BH.cx_not_homogeneous_at_three`: a CNOT's `Z̄_c X̄_t` is NOT lowerable
once its two logicals share a block, which is what makes the 3-per-block Shor layout unusable.  The
magic-state route has no such constraint, because it never emits a mixed-axis product.

⚠ This is the ALLOCATION criterion only.  It says the product has a consistent stabilizer
orientation per block; it does not say an ancilla system realising it exists — see §4. -/
theorem parToffoli_block_homogeneous (perBlock a b : Nat) :
    blockHomogeneous perBlock (zz a b) = true
    ∧ blockHomogeneous perBlock [Z a] = true :=
  ⟨blockHomogeneous_of_allZ perBlock _ (emitted_products_allZ a b).1,
   blockHomogeneous_of_allZ perBlock _ (emitted_products_allZ a b).2⟩

/-- **THE CONTRAST, INSTANTIATED.**  At three logicals per block a CNOT is refused and the CCZ
products are accepted — so §3 is attributable to the gate's axis structure, not to
`blockHomogeneous` being permissive. -/
theorem cnot_refused_where_ccz_is_accepted :
    blockHomogeneous 3 FormalRV.QEC.Semantics.BH.cxProduct = false
    ∧ blockHomogeneous 3 (zz 0 1) = true
    ∧ blockHomogeneous 3 (zz 5 2) = true := by decide

/-! ## §4. ⚠ THE BOUNDARY: PHYSICAL ADDRESSABILITY IS NOT SOLVED.

What §1–§3 give is a compiler that emits a well-formed, block-homogeneous, checked-schedule PPM
program at an arbitrary address set.  What they do NOT give is a surgery gadget per operator. -/

/-- **THE ARBITRARY-ADDRESS COST, AS THE PAPER STATES IT** (main.tex:448).  Distinct ancilla systems
scale as `O(k_m)` for memory, `O(k_f)` for factories, and `O(exp(k_p))` for the PROCESSOR — which is
where arbitrary-address Toffolis run.  At `k_p = 148` that worst case is not a number anyone builds.

The mitigations are real but narrower than the question: automorphisms cut the MEMORY gadget count
to `112`/`144` (main.tex:450) for SINGLE-QUBIT `X̄ⱼ`, and the atom array reprograms one zone per
operator at a classical-control cost.  Neither supplies an arbitrary-operator processor gadget.

⚠ Stated as arithmetic on the paper's own numbers.  This module does NOT construct an ancilla
system, and neither does anything else in this repo. -/
theorem arbitrary_address_gadget_count_is_open :
    (112 : Nat) < 148 ∧ 144 < 148 ∧ 2 ^ 10 = 1024 := by decide

/-! ## §5. INSTANCES — the schedule at several gate counts.

`greedy_layering_ok` gives a CHECKED layering at every `m` unconditionally, so the schedule is never
in doubt.  What varies with `m` is how SHORT it is, and that is measured, not assumed. -/

/-- Gate sites on a fresh, deliberately NON-monotone address set: data above magic for some gates,
below for others.  `TwoToffoliOnLP`'s hand-written layout could not express this — every product
there had data below magic.  Here `zz` canonicalises it. -/
def scatter : List CCZSite :=
  [ ⟨9, 3, 14, 0, 7, 21⟩, ⟨1, 18, 5, 12, 2, 30⟩,
    ⟨25, 8, 11, 4, 19, 6⟩, ⟨13, 27, 10, 16, 23, 20⟩ ]

/-- **★★★★★ FOUR TOFFOLIS AT SCATTERED ADDRESSES: WELL-FORMED, AND THE SCHEDULE IS EXACTLY 2×.**
28 statements, 14 windows, every window full.  The address set is non-monotone and interleaved with
the magic registers, which is precisely the case the hand-written module could not emit. -/
theorem scatter_compiles :
    scatter.all CCZSite.okB = true
    ∧ (parToffoli scatter).wf = true
    ∧ (parToffoli scatter).length = 28
    ∧ (greedyLayers sitesDisjoint (parToffoli scatter)).length = 14
    ∧ (greedyLayers sitesDisjoint (parToffoli scatter)).all (fun L => L.length == 2) = true := by
  decide

/-- The layering is CHECKED against `ppmCompat` — free at every `m`, from the ∀-program theorem. -/
theorem scatter_layering_ok :
    layeringOK ppmCompat 2 (parToffoli scatter) (greedyLayers sitesDisjoint (parToffoli scatter))
      = true :=
  layeringOK_mono (fun _ _ h => ppmCompat_of_sitesDisjoint h)
    (greedy_layering_ok sitesDisjoint (parToffoli scatter))

/-- **AND `HalvingAchievable` AT FOUR GATES**, on scattered addresses. -/
theorem scatter_halving :
    ∃ ls : List (List PPMStmt),
      layeringOK ppmCompat 2 (parToffoli scatter) ls = true
      ∧ 2 * ls.length ≤ (parToffoli scatter).length + 1 :=
  ⟨_, scatter_layering_ok, by decide⟩

/-- **AN ODD GATE COUNT STILL ATTAINS THE FLOOR.**  I expected three gates to lose a window per
round.  They do not: 21 statements schedule into `11 = ⌈21/2⌉` windows, pattern `2×10, 1`, because
the trailing singleton of one round pairs with the leading statement of the next.  So greedy is
optimal at odd gate counts too, and `HalvingAchievable`'s `2·|ls| ≤ |p| + 1` is met exactly
(`22 ≤ 22`) — the `+1` in that definition is doing real work here, not padding. -/
theorem odd_gate_count_still_attains_the_floor :
    (parToffoli (scatter.take 3)).length = 21
    ∧ (greedyLayers sitesDisjoint (parToffoli (scatter.take 3))).length = 11
    ∧ (greedyLayers sitesDisjoint (parToffoli (scatter.take 3))).map (·.length)
        = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    ∧ 2 * 11 ≤ 21 + 1 := by decide

/-- **ATTRIBUTION CONTROL** — under a relation permitting nothing the same program is fully
serial, so §5 measures the address disjointness and not the scheduler's bookkeeping. -/
theorem scatter_never_compatible_is_serial :
    (greedyLayers (fun _ _ => false) (parToffoli scatter)).length = 28 := by decide

/-- **NON-VACUITY OF THE EMITTER**: it is not the empty program, and it really does emit the
degree-2 AND-monomial corrections that CCZ injection needs. -/
theorem scatter_emits_degree_two_monomials :
    (parToffoli scatter).length = 28
    ∧ ((parToffoli scatter).countP (fun s => match s with
        | .correctQ mons _ _ => mons.all (fun mon => mon.length == 2)
        | _ => false)) = 12 := by decide

/-! ## §6. Proof gate. -/

#verify_clean sortedStrict_pair
#verify_clean zz_wf
#verify_clean zz_qubits
#verify_clean parToffoli_length
#verify_clean blockHomogeneous_of_allZ
#verify_clean emitted_products_allZ
#verify_clean parToffoli_block_homogeneous
#verify_clean cnot_refused_where_ccz_is_accepted
#verify_clean arbitrary_address_gadget_count_is_open
#verify_clean scatter_compiles
#verify_clean scatter_layering_ok
#verify_clean scatter_halving
#verify_clean odd_gate_count_still_attains_the_floor
#verify_clean scatter_never_compatible_is_serial
#verify_clean scatter_emits_degree_two_monomials

end FormalRV.Audit.CainXu2026.ParToffoli
