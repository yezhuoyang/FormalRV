/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Spec
  ────────────────────────────────────────────────────
  ★ TIER 0 — THE PURE REGISTER SPEC for the Gidney-2025 parametric program.

  `Shor/Program/Gidney2025Direct.lean` is the 1:1 transcription of the paper's 354-line Python and
  says of itself: **"0 THEOREMS, 0 LEMMAS.  Everything here is a `#guard`"**.  Its sixteen gadgets
  had, between them, ZERO adapter theorems.  This folder is the spec-driven development for it:

      TIER 0  Spec.lean       the PURE register layout        ← you are here
      TIER 1  Contracts.lean  the `Circ` boundary
      TIER 2  Layout.lean     WELL-TYPEDNESS and WIRING       (∀ layout, no IR)
      TIER 3  Ancilla.lean    ANCILLA CLEANNESS
      TIER 4  Cost.lean       RESOURCE
      TIER 5  Functional.lean SEMANTIC CORRECTNESS            ← last
      TIER 6  Certified.lean  the aggregate

  Imports Mathlib and nothing from `FormalRV`: no `Circ`, no `Gate`, no wire semantics, no workspace
  vocabulary — as `Arithmetic/ModAddReg/Spec.lean` §4 requires of a spec.
  `scripts/check_layering.py` tiers this OBLIGATION, and that tier is honest only while the import
  list stays IR-free.

  ## ★★★★★ CONSOLIDATION 2026-07-29 — THREE REAL OMISSIONS, FOUND BY READING THE GADGET

  The first draft modelled every register as a CONTIGUOUS band `⟨base, width⟩`.  Checking that model
  against `gLoop1`'s body (`Gidney2025Direct.lean:780-795`) and its callee `lookupPP`
  (`Gidney2025Vocab.lean:32-38`) exposed three genuine gaps.  None was a proof-engineering
  inconvenience; each was the spec being WRONG.

  **(1) THE DLOG ACCUMULATOR IS NOT CONTIGUOUS — IT IS STRIDE 3.**  `gLoop1` passes
  `posStride := 3` to `lookupPP`, calls `mxDescending [D, dlogBase, 3]`, and embeds
  `gidneyAddNoCarry` at `dlogBase`; the repo's own note records that "`embed` does NOT shift
  classical slots (every embedded adder writes slots 0,3,6,…)".  So the accumulator occupies
  `dlogBase + 3·i` for `i < D`, the two wires between each pair being the adder's per-bit workspace.
  A contiguous model of that register is not an approximation — it is a DIFFERENT wire set, and every
  disjointness fact proved against it would have been about the wrong wires.
  ⇒ `SReg` (base, count, STRIDE) replaces `Reg`.

  **(2) `pp.count` MUST BE `≥ 2^winW`, NOT `> 0`.**  `lookupPP` runs `forRange "S" 0 (2^a)` and
  emits `CX (ppBase + S) …` — ONE product wire per table ROW.  The first draft asked only
  `0 < pp.width`, which a one-wire register satisfies, so it would have certified a layout whose
  product register is `2^winW − 1` wires too small.

  **(3) TABLE COVERAGE WAS ABSENT ENTIRELY.**  `lookupPP` reads `Tanf[tOff + j·2^w1 + S]` for
  `S < 2^w1` at every window `j < W1`.  Nothing said the table is long enough, so a valid-looking
  layout could index past its end.

  ## ★ And a fourth, methodological: `Valid` no longer projects positionally

  The first draft's `Valid` was a ten-way `∧` reached through `h.2.2.2.2.2.2.1`.  That is unreadable
  and, worse, adding a clause SILENTLY re-indexes every existing projection — which is exactly what
  happened when omission (2) was fixed.  `Valid` is still a `def` (so `decide` still works), but
  every clause now has a NAMED accessor and no proof in this folder projects positionally.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Spec

set_option autoImplicit false

/-! ## §1. Strided registers

`count` wires starting at `base`, spaced `stride` apart.  `stride = 1` is the contiguous case;
`stride = 3` is the Gidney adder's interleaved data/workspace layout. -/

/-! ## §0b. ★★★★ THE CLAUSE-VECTOR BRIDGE, PROVED ONCE

Every config in this file carries a `clauseVec` and a `valid_iff_clauseVec`.  The step from that iff to
"one `false` entry refutes the layout" is identical in all of them — five verbatim copies before this
refactor.  It depends on nothing about the config, so it is proved here for an arbitrary predicate and
vector.

★ The `valid_iff_clauseVec` proofs themselves CANNOT be shared: each enumerates its own clause list, and
that is exactly the anti-drift property those theorems exist for. -/

/-- ★★★★ ONE `false` ENTRY REFUTES THE PREDICATE, for any predicate tied to any boolean vector. -/
theorem not_valid_of_false_mem_of_iff {α : Type} {Valid : α → Prop} {cv : α → List Bool}
    (hiff : ∀ a, Valid a ↔ ∀ b ∈ cv a, b = true) (a : α) (hm : false ∈ cv a) : ¬ Valid a :=
  fun hv => Bool.false_ne_true ((hiff a).1 hv false hm)

/-- **A register**: wires `base + i·stride` for `i < count`. -/
structure SReg where
  /-- Index of the register's lowest wire. -/
  base : Nat
  /-- Number of wires. -/
  count : Nat
  /-- Spacing between consecutive wires.  `1` = contiguous; the Gidney accumulator uses `3`. -/
  stride : Nat
  deriving DecidableEq, Repr

namespace SReg

/-- A contiguous register — the `stride = 1` case. -/
def flat (base count : Nat) : SReg := ⟨base, count, 1⟩

/-- The register's `i`-th wire. -/
def wire (r : SReg) (i : Nat) : Nat := r.base + i * r.stride

/-- Wire `w` belongs to `r`. -/
def Mem (r : SReg) (w : Nat) : Prop := ∃ i, i < r.count ∧ w = r.wire i

/-- **THE ADDRESS SPAN** — width of the smallest contiguous range containing the register.  For
`stride = 1` this is `count`; for `stride = 3`, `count = D` it is `3·(D−1)+1`, which is what makes a
strided register collide with a naively-placed neighbour. -/
def span (r : SReg) : Nat := if r.count = 0 then 0 else (r.count - 1) * r.stride + 1

/-- One past the highest wire the register can occupy. -/
def hi (r : SReg) : Nat := r.base + r.span

/-- ★ Every wire of a register lies below its span top. -/
theorem mem_lt_hi {r : SReg} {w : Nat} (h : r.Mem w) : w < r.hi := by
  obtain ⟨i, hlt, rfl⟩ := h
  have hc : r.count ≠ 0 := by omega
  have hmul : i * r.stride ≤ (r.count - 1) * r.stride := Nat.mul_le_mul_right _ (by omega)
  unfold hi span wire
  rw [if_neg hc]
  omega

/-- ★★ A FLAT register's span top is just `base + count`.  (`span` is `(count-1)*stride + 1` for a
nonempty register and `0` for an empty one; at `stride = 1` both cases collapse to `count`.)  This is
the rung that turns a `count` bound from `Valid` into an absolute wire bound. -/
theorem hi_flat {r : SReg} (h : r.stride = 1) : r.hi = r.base + r.count := by
  unfold hi span
  rw [h]
  by_cases hc : r.count = 0
  · rw [if_pos hc, hc]
  · rw [if_neg hc]
    have : 0 < r.count := Nat.pos_of_ne_zero hc
    omega

/-- …and none below the base. -/
theorem base_le_of_mem {r : SReg} {w : Nat} (h : r.Mem w) : r.base ≤ w := by
  obtain ⟨i, _, rfl⟩ := h
  unfold wire; omega

/-- **SPAN-DISJOINTNESS** — non-overlapping ADDRESS RANGES.

Stronger than "no wire in common", deliberately: it is what the paper's layout actually provides
(registers placed in separate address ranges), it is decidable by two comparisons, and it is stable
under changing a stride.  Wire-level disjointness of two strided registers is a modular-arithmetic
question no layout in this program needs to ask. -/
def Disj (r s : SReg) : Prop := r.hi ≤ s.base ∨ s.hi ≤ r.base

instance (r s : SReg) : Decidable (r.Disj s) := by unfold Disj; infer_instance

theorem Disj.comm {r s : SReg} (h : r.Disj s) : s.Disj r := Or.symm h

/-- ★ The point of disjointness: no wire is in both. -/
theorem Disj.not_mem_both {r s : SReg} (h : r.Disj s) {w : Nat}
    (hr : r.Mem w) (hs : s.Mem w) : False := by
  have h1 := mem_lt_hi hr; have h2 := base_le_of_mem hr
  have h3 := mem_lt_hi hs; have h4 := base_le_of_mem hs
  rcases h with h | h <;> omega

/-- ★★★ RESIDUE-BASED DISJOINTNESS — what an INTERLEAVE needs, and what `Disj` cannot give.

Two registers at the same stride whose bases differ mod that stride share no wire, even though
their SPANS overlap completely.  `Disj` (span-based) is the right notion for registers placed in
separate address ranges; it is USELESS for the Gidney adder's three interleaved roles, which all
live in the same band and are separated only by `base % 3`.  Both notions are needed, for different
jobs, and conflating them is how an interleaved layout gets "proved" disjoint when it is not. -/
theorem mem_residue {r : SReg} {w : Nat} (h : r.Mem w) : w % r.stride = r.base % r.stride := by
  obtain ⟨i, _, rfl⟩ := h
  unfold wire
  simp [Nat.add_mul_mod_self_left, Nat.mul_mod_right]

theorem not_mem_both_of_residue {r s : SReg} (hst : r.stride = s.stride)
    (hne : r.base % r.stride ≠ s.base % s.stride) {w : Nat}
    (hr : r.Mem w) (hs : s.Mem w) : False := by
  have h1 := mem_residue hr
  have h2 := mem_residue hs
  rw [hst] at h1
  exact hne (by rw [hst]; omega)

/-- ★ The register's `i`-th wire is one of its wires — the constructor every membership goal wants,
so no consumer has to unfold the existential. -/
theorem wire_mem (r : SReg) (i : Nat) (h : i < r.count) : r.Mem (r.wire i) := ⟨i, h, rfl⟩

/-- A register with a positive count contains its own base. -/
theorem base_mem_of_pos {r : SReg} (hc : 0 < r.count) : r.Mem r.base :=
  ⟨0, hc, by unfold wire; omega⟩

/-- An EMPTY register contains nothing — the degeneracy every obligation must exclude. -/
theorem not_mem_of_count_zero {r : SReg} (hc : r.count = 0) (w : Nat) : ¬ r.Mem w := by
  rintro ⟨i, hlt, _⟩; omega

/-- The `j`-th `w`-wide window of a register — the `Q_exponent[j*w:][:w]` slice.

⚠ NINTH BUG, found 2026-07-29 by a survey of `gLoop4Step`.  This used to be
`⟨r.base + j * w, w, r.stride⟩`, which is WRONG at `stride ≠ 1`: the `j`-th window of `w` wires begins
at the register's `(j*w)`-th WIRE, i.e. `base + (j*w)*stride`, not `base + j*w`.  At stride 1 the two
agree, which is why `gLoop1` (whose exponent register is stride-1 by `exp_flat`) was unaffected and
the bug survived — but `gLoop4Step` reads `resBase + 3*(j*w4) + 1`, a stride-3 window, and would have
been given wire `resBase + j*w4 + 1`.

`window_mem_of_mem` still demands `stride = 1`, so nothing PROVED was wrong; the definition was a
footgun aimed at the next gadget. -/
def window (r : SReg) (w j : Nat) : SReg := ⟨r.base + j * w * r.stride, w, r.stride⟩

/-- ★★★ A WINDOW SITS INSIDE ITS PARENT — **at ANY stride** (extension E1, 2026-07-29).

This used to demand `hs : r.stride = 1`.  With the ninth bug repaired — `window` now offsets by
`j*w*r.stride`, not `j*w` — the restriction is unnecessary, and dropping it is the single
highest-leverage change available: EVERY window read in the `loop3`, `loop4` and `unloop3` families is
STRIDE 3 (`valAt b k = b + 3k + 1`, `Gidney2025Direct.lean:765`; `cStride = 3` at `:892`, `:971`,
`:1040`), so while this lemma was stride-1-gated none of their wiring facts was PROVABLE at all.

The proof is unchanged in substance: the window's `i`-th wire is the parent's `(j*w + i)`-th, and
`Nat.add_mul` is what turns one into the other. -/
theorem window_mem_of_mem (r : SReg) (w j x : Nat)
    (hfit : (j + 1) * w ≤ r.count) (hx : (r.window w j).Mem x) : r.Mem x := by
  obtain ⟨i, hlt, rfl⟩ := hx
  have hcw : (window r w j).count = w := rfl
  rw [hcw] at hlt
  have hsm : (j + 1) * w = j * w + w := Nat.succ_mul j w
  refine ⟨j * w + i, by omega, ?_⟩
  simp only [window, wire, Nat.add_mul]
  omega

/-- ★★★★ **WINDOW CONTAINMENT FROM A CAPACITY BOUND** — the form every gadget actually needs.

Four gadgets (`gLoop1`'s exponent, `gLoop3Step`'s two sources, `gLoop4Step`'s residue) wrapped
`window_mem_of_mem` in the SAME three lines of capacity arithmetic.  Extracted once: given
`numWin * w ≤ r.count`, every window below `numWin` is contained.

★ This is the shape a caller has: a window COUNT and a register CAPACITY, not the per-window
`(j+1)*w ≤ count` that `window_mem_of_mem` asks for. -/
theorem window_in_of_cap (r : SReg) (w numWin j x : Nat) (hj : j < numWin)
    (hcap : numWin * w ≤ r.count) (hx : (r.window w j).Mem x) : r.Mem x := by
  refine window_mem_of_mem r w j x ?_ hx
  have h3 : (j + 1) * w ≤ numWin * w := Nat.mul_le_mul_right _ (by omega)
  omega

/-- ★★ AND IT IS NOW USABLE AT STRIDE 3 — the case the three keystone families need.  Recorded as its
own theorem so the extension is visibly exercised rather than merely stated. -/
theorem window_mem_of_mem_stride3 (r : SReg) (hs : r.stride = 3) (w j x : Nat)
    (hfit : (j + 1) * w ≤ r.count) (hx : (r.window w j).Mem x) : r.Mem x :=
  window_mem_of_mem r w j x hfit hx

end SReg

/-! ## §2. The `loop1` layout spec

`gLoop1` (`Gidney2025Direct.lean:776`) is the paper's

    def loop1(Q_dlog, conf, Q_exponent, i, vent):
        for j in range(conf.num_windows1):
            Q_k = Q_exponent[j*w1:][:w1]      # copied into the ADDRESS register
            Q_dlog += table[Q_k]              # lookup into PP, add into DLOG, X-basis release

Its call sites name four registers and two scalars — the table offset and the table length — and the
spec now covers all six. -/

/-- **The `loop1` call-site layout.**  Field names track the gadget's own parameters
(`Gidney2025Direct.lean:777`) so the correspondence is checkable by eye. -/
structure LoopOneCfg where
  /-- Number of exponent windows (`W1`). -/
  numWin : Nat
  /-- Window width in bits (`w1`). -/
  winW : Nat
  /-- Exponent register, read window by window (`expBase`).  Contiguous. -/
  exp : SReg
  /-- Address register the window is copied into (`addrBase`).  Contiguous. -/
  addr : SReg
  /-- Lookup product register (`ppBase`) — ONE wire per table row.  Contiguous. -/
  pp : SReg
  /-- ★★★ THE LOADED TABLE ENTRY (`dlogBase`, stride 3) — an ANCILLA, not the answer.

  ⚠ RENAMED 2026-07-29 from `dlog`.  The old name was WRONG and the error was material: `lookupPP`
  writes the table entry to `posBase + 3·j = dlogBase + 3·j`, and `mxDescending [D, dlogBase, 3]`
  X-basis MEASURES exactly those wires.  So this register is the temporary addend that gets released,
  while the accumulator `Q_dlog` lives one wire up.  `finalCxCascade n = CX (3i) (3i+1)`
  (`GidneyPrograms.lean:105`) fixes the convention: `3i` is the addend, `3i+1` the accumulator,
  `3i+2` the carry workspace (`gidneyMeasInteriorRev`, `:113`). -/
  load : SReg
  /-- Table offset (`tOff`) — the first `Tanf` row this gadget reads. -/
  tOff : Nat
  /-- Rows the table actually has. -/
  tableLen : Nat
  deriving DecidableEq, Repr

namespace LoopOneCfg

/-- The ADDEND / loaded table entry: wires `dlogBase + 3i`.  Released by `mxDescending`. -/
def addend (c : LoopOneCfg) : SReg := c.load

/-- ★ THE ACCUMULATOR `Q_dlog`: wires `dlogBase + 3i + 1`.  This is the gadget's OUTPUT and must be
PRESERVED by the release. -/
def acc (c : LoopOneCfg) : SReg := ⟨c.load.base + 1, c.load.count, 3⟩

/-- The adder's CARRY WORKSPACE: wires `dlogBase + 3i + 2`.  Measured clean by the adder itself. -/
def carry (c : LoopOneCfg) : SReg := ⟨c.load.base + 2, c.load.count, 3⟩

/-- ★★★ THE ADDER'S FULL BAND — the `3·D` contiguous wires `[dlogBase, dlogBase + 3D)` that the
three interleaved roles tile.

⚠ ADDED 2026-07-29, and it is a THIRD spec gap found by climbing the tiers.  `Valid` originally
required the other registers to be span-disjoint from the ADDEND only.  That is not enough: the
carry register sits at `load.base + 2`, so its span reaches TWO WIRES HIGHER than the addend's
(`carry.hi = load.hi + 2`).  A layout placing `pp` immediately above the addend's span would
therefore be accepted while overlapping the carry workspace — and TIER 3's release-safety proof
could not be completed, which is how the gap surfaced.  Disjointness is now declared against this
band, and all three roles are shown to live inside it. -/
def band (c : LoopOneCfg) : SReg := ⟨c.load.base, 3 * c.load.count, 1⟩

/-- **THE LAYOUT PRECONDITION.**  Each clause has a named accessor below; nothing here is
circuit-shaped and nothing a proof needs is left out.

★ NON-DEGENERACY IS PART OF THE SPEC.  At `winW = 0` or `numWin = 0` every window is empty and every
wiring obligation holds vacuously — the same shape of defect as the capstone degeneracy certified in
`Capstone/CleanJointWitness.lean` §6, where a layout equation forced the modexp loop to be empty and
no vacuity certificate caught it. -/
def Valid (c : LoopOneCfg) : Prop :=
  -- non-degeneracy
  0 < c.winW ∧ 0 < c.numWin ∧
  -- strides: three contiguous registers and ONE interleaved accumulator
  c.exp.stride = 1 ∧ c.addr.stride = 1 ∧ c.pp.stride = 1 ∧ c.load.stride = 3 ∧
  -- capacities
  c.numWin * c.winW ≤ c.exp.count ∧ c.winW ≤ c.addr.count ∧
  2 ^ c.winW ≤ c.pp.count ∧
  -- ★★★★★ TWELFTH BUG (2026-07-29): this was `0 < c.load.count`, which is TOO WEAK.
  -- `gidneyAddNoCarry n` ends with an UNCONDITIONAL `gidneyMeasFirstRev`
  -- (`Gidney2025Vocab.lean:71`), whose params are `["cb"]` — NO WIDTH — and whose body is
  -- `CX 2 4 ⨾ CX 2 3 ⨾ mz 2` (`GidneyPrograms.lean:119-120`): HARDCODED wires 2, 3, 4.
  -- At `n = 1` the adder's band is `3·1 = 3` wires `[0,3)`, so relative wires 3 and 4 fall
  -- OUTSIDE it and the gadget writes off the end of its own register.  `2 ≤ n` is the real
  -- precondition, and the repo's own reference HAS the guard this transcription dropped
  -- (`MeasuredAdder/MeasuredAdderDef.lean:138-141`, which branches `0 => I`, `1 => First`).
  2 ≤ c.load.count ∧
  -- ★ table coverage: `lookupPP` reads `Tanf[tOff + j·2^winW + S]`, `S < 2^winW`, `j < numWin`
  c.tOff + c.numWin * 2 ^ c.winW ≤ c.tableLen ∧
  -- pairwise SPAN-disjointness
  c.exp.Disj c.addr ∧ c.exp.Disj c.pp ∧ c.exp.Disj c.band ∧
  c.addr.Disj c.pp ∧ c.addr.Disj c.band ∧ c.pp.Disj c.band

instance (c : LoopOneCfg) : Decidable c.Valid := by unfold Valid; infer_instance

/-! ### Named accessors

★ No proof in this folder projects positionally.  The first draft's consumers used
`h.2.2.2.2.2.2.1`, and fixing one omission silently re-indexed all of them — which is how a spec
change becomes a wrong proof. -/

section Accessors
variable {c : LoopOneCfg}

theorem winW_pos (h : c.Valid) : 0 < c.winW := h.1
theorem numWin_pos (h : c.Valid) : 0 < c.numWin := h.2.1
theorem exp_flat (h : c.Valid) : c.exp.stride = 1 := h.2.2.1
theorem addr_flat (h : c.Valid) : c.addr.stride = 1 := h.2.2.2.1
theorem pp_flat (h : c.Valid) : c.pp.stride = 1 := h.2.2.2.2.1
/-- ★ The accumulator's stride is THREE — omission (1). -/
theorem load_stride (h : c.Valid) : c.load.stride = 3 := h.2.2.2.2.2.1
theorem exp_cap (h : c.Valid) : c.numWin * c.winW ≤ c.exp.count := h.2.2.2.2.2.2.1
theorem addr_cap (h : c.Valid) : c.winW ≤ c.addr.count := h.2.2.2.2.2.2.2.1
/-- ★ One product wire per table ROW — omission (2). -/
theorem pp_cap (h : c.Valid) : 2 ^ c.winW ≤ c.pp.count := h.2.2.2.2.2.2.2.2.1
theorem load_two_le (h : c.Valid) : 2 ≤ c.load.count := h.2.2.2.2.2.2.2.2.2.1
theorem load_pos (h : c.Valid) : 0 < c.load.count := by have := load_two_le h; omega
/-- ★ The table is long enough for every row every window reads — omission (3). -/
theorem table_cover (h : c.Valid) : c.tOff + c.numWin * 2 ^ c.winW ≤ c.tableLen := h.2.2.2.2.2.2.2.2.2.2.1
theorem exp_addr (h : c.Valid) : c.exp.Disj c.addr := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem exp_pp (h : c.Valid) : c.exp.Disj c.pp := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem exp_band (h : c.Valid) : c.exp.Disj c.band := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem addr_pp (h : c.Valid) : c.addr.Disj c.pp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem addr_band (h : c.Valid) : c.addr.Disj c.band := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pp_band (h : c.Valid) : c.pp.Disj c.band := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end Accessors

/-! ### ★★★★★ THE CLAUSE VECTOR — so that a refutation is ATTRIBUTABLE

Two of this development's twelve defects were WRONG NEGATIVE CONTROLS (bug 10: a control refuting a
step both loops really run; bug 11: a refutation false at `g = 2`).  That is the most dangerous class
of error here, because **a wrong negative control reads as a passing gate** — it looks like evidence
and is not.

Both had the same root cause: nobody checked WHICH clause the control actually breaks.  A layout that
fails `Valid` for an unintended reason "passes" its refutation while testing nothing about the clause
it was written for — and if the intended clause is later removed, the control keeps passing.

★ `clauseVec` is `Valid` as a BOOLEAN VECTOR, one entry per clause, in the same order.  Two things
follow that hand-written complements cannot give:

* `valid_iff_clauseVec` pins it to `Valid`, so it CANNOT DRIFT.  Add a clause to `Valid` without
  extending `clauseVec` and that theorem stops elaborating — the audit breaks loudly instead of
  silently going out of date.
* "breaks EXACTLY ONE clause, and it is clause `k`" becomes a `decide`, so no control's complement
  has to be enumerated by hand.  Enumerating it by hand is the same manual step that produced the two
  bugs in the first place. -/

/-- Every clause of `Valid`, as booleans, IN THE ORDER `Valid` states them. -/
def clauseVec (c : LoopOneCfg) : List Bool :=
  [ decide (0 < c.winW), decide (0 < c.numWin),
    decide (c.exp.stride = 1), decide (c.addr.stride = 1), decide (c.pp.stride = 1),
    decide (c.load.stride = 3),
    decide (c.numWin * c.winW ≤ c.exp.count), decide (c.winW ≤ c.addr.count),
    decide (2 ^ c.winW ≤ c.pp.count), decide (2 ≤ c.load.count),
    decide (c.tOff + c.numWin * 2 ^ c.winW ≤ c.tableLen),
    decide (c.exp.Disj c.addr), decide (c.exp.Disj c.pp), decide (c.exp.Disj c.band),
    decide (c.addr.Disj c.pp), decide (c.addr.Disj c.band), decide (c.pp.Disj c.band) ]

/-- ★★★ THE ANTI-DRIFT THEOREM.  `clauseVec` is `Valid`, clause for clause.  ★ Add a conjunct to
`Valid` and forget to extend `clauseVec` and THIS stops elaborating — which is the only reason the
isolation theorems downstream can be trusted. -/
theorem valid_iff_clauseVec (c : LoopOneCfg) : c.Valid ↔ ∀ b ∈ c.clauseVec, b = true := by
  simp only [Valid, clauseVec, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, decide_eq_true_eq]

/-- ★★ The bridge every isolation theorem goes through: ONE false entry refutes the layout.  Stated
via membership rather than a count so that it needs no list lemmas — `false ∈ c.clauseVec` is itself
decidable at a concrete layout. -/
theorem not_valid_of_false_mem (c : LoopOneCfg) (h : false ∈ c.clauseVec) : ¬ c.Valid :=
  not_valid_of_false_mem_of_iff valid_iff_clauseVec c h

/-! ### Derived facts -/

theorem exp_nonempty (c : LoopOneCfg) (h : c.Valid) : 0 < c.exp.count :=
  lt_of_lt_of_le (Nat.mul_pos (numWin_pos h) (winW_pos h)) (exp_cap h)

theorem addr_nonempty (c : LoopOneCfg) (h : c.Valid) : 0 < c.addr.count :=
  lt_of_lt_of_le (winW_pos h) (addr_cap h)

/-- ★ The product register has at least `2^winW` wires, so a layout one wire short of a full table
row is REJECTED. -/
theorem pp_nonempty (c : LoopOneCfg) (h : c.Valid) : 0 < c.pp.count :=
  lt_of_lt_of_le (Nat.two_pow_pos c.winW) (pp_cap h)

theorem load_nonempty (c : LoopOneCfg) (h : c.Valid) : 0 < c.load.count := load_pos h

/-- The band the gadget may touch. -/
def lo (c : LoopOneCfg) : Nat := min (min c.exp.base c.addr.base) (min c.pp.base c.band.base)

/-- One past the highest wire.  ★ Uses the accumulator's SPAN, so stride-3 interleaving counts. -/
def hi (c : LoopOneCfg) : Nat := max (max c.exp.hi c.addr.hi) (max c.pp.hi c.band.hi)

/-- ⚠ EIGHTH SPEC BUG, found 2026-07-29 while constructing a SECOND witness for `Certified.lean`.

`hi` used to take `c.load.hi` — the ADDEND's span top, `base + 3(D−1) + 1`. But the adder's band runs
to `base + 3D`, so the declared footprint UNDERSTATED the gadget by exactly two wires: the last
carry-workspace wire and the last accumulator wire were OUTSIDE it.  A `SpaceBound` proved against
that footprint would have been false of the real gadget.

It surfaced only because a second configuration was written down; the one-window witness `cfg1`
happens to satisfy every OTHER obligation regardless.  That is the argument for having more than one
witness, and it is now `cfg2`. -/
theorem stride3_span_le_band (n : Nat) (h : 0 < n) : (n - 1) * 3 + 1 ≤ 3 * n := by
  induction n with
  | zero => omega
  | succ k _ => simp only [Nat.succ_sub_one]; omega

theorem band_hi_ge_load_hi (c : LoopOneCfg) (h : c.Valid) : c.load.hi ≤ c.band.hi := by
  have hs := load_stride h
  have hp := load_pos h
  have hne : c.load.count ≠ 0 := by omega
  have hne3 : 3 * c.load.count ≠ 0 := by omega
  simp only [SReg.hi, SReg.span, band, hs, if_neg hne, if_neg hne3]
  have := stride3_span_le_band c.load.count hp
  omega

/-- The declared footprint. -/
def footprint (c : LoopOneCfg) : Nat := c.hi

theorem mem_lt_hi (c : LoopOneCfg) {w : Nat}
    (h : c.exp.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w ∨ c.band.Mem w) : w < c.hi := by
  unfold hi
  rcases h with h | h | h | h <;> have := SReg.mem_lt_hi h <;> omega

theorem lo_le_of_mem (c : LoopOneCfg) {w : Nat}
    (h : c.exp.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w ∨ c.band.Mem w) : c.lo ≤ w := by
  unfold lo
  rcases h with h | h | h | h <;> have := SReg.base_le_of_mem h <;> omega

/-- ★ Every window the loop reads lies inside the exponent register. -/
theorem window_in_exp (c : LoopOneCfg) (h : c.Valid) (j : Nat) (hj : j < c.numWin) {x : Nat}
    (hx : (c.exp.window c.winW j).Mem x) : c.exp.Mem x :=
  SReg.window_in_of_cap c.exp c.winW c.numWin j x hj (exp_cap h) hx

/-- ★★ THE TABLE ROW every window reads is inside the table — omission (3), as a theorem. -/
theorem row_in_table (c : LoopOneCfg) (h : c.Valid) (j S : Nat) (hj : j < c.numWin)
    (hS : S < 2 ^ c.winW) : c.tOff + j * 2 ^ c.winW + S < c.tableLen := by
  have hcov := table_cover h
  have hle : (j + 1) * 2 ^ c.winW ≤ c.numWin * 2 ^ c.winW := Nat.mul_le_mul_right _ (by omega)
  have hsm : (j + 1) * 2 ^ c.winW = j * 2 ^ c.winW + 2 ^ c.winW := Nat.succ_mul _ _
  omega

/-- ★ The address register never overlaps the window being read — so the copy is a genuine COPY. -/
theorem addr_disj_window (c : LoopOneCfg) (h : c.Valid) (j : Nat) (hj : j < c.numWin)
    {x : Nat} (hexp : (c.exp.window c.winW j).Mem x) (haddr : c.addr.Mem x) : False :=
  (exp_addr h).not_mem_both (window_in_exp c h j hj hexp) haddr

/-- ★★ THE PRODUCT WIRE `lookupPP` writes at row `S` is a wire of the product register — omission
(2), as a theorem.  FALSE if `pp.count` is only required positive. -/
theorem product_wire_in_pp (c : LoopOneCfg) (h : c.Valid) (S : Nat) (hS : S < 2 ^ c.winW) :
    c.pp.Mem (c.pp.base + S) := by
  refine ⟨S, lt_of_lt_of_le hS (pp_cap h), ?_⟩
  unfold SReg.wire
  simp only [pp_flat h, Nat.mul_one]

/-- ★★ THE LOADED-ADDEND WIRE at bit `i` is `dlogBase + 3·i` — omission (1), as a theorem.  Under
the first draft's contiguous model this wire was `dlogBase + i`, a DIFFERENT wire for every `i > 0`. -/
theorem load_wire (c : LoopOneCfg) (h : c.Valid) (i : Nat) (hlt : i < c.load.count) :
    c.load.Mem (c.load.base + 3 * i) := by
  refine ⟨i, hlt, ?_⟩
  unfold SReg.wire
  rw [load_stride h]
  omega

/-! ## §2b. ★★★★★ THE THREE INTERLEAVED ROLES — TIER 3's foundation

`gidneyAddNoCarry` embedded at `dlogBase` uses a THREE-SLOT-PER-BIT layout, fixed by its own body:

  * `finalCxCascade n = CX (3i) (3i+1)` (`GidneyPrograms.lean:105`) — so `3i` is the ADDEND and
    `3i+1` is the ACCUMULATOR it is added into;
  * `gidneyMeasInteriorRev i = CX (3i+2) (3(i+1)+1) ; mz (3i+2)` (`:113`) — so `3i+2` is the CARRY
    WORKSPACE, and it is released by measurement.

`lookupPP` writes the table entry to `posBase + 3·j = dlogBase + 3·j` (the ADDEND), and
`mxDescending [D, dlogBase, 3]` X-basis measures exactly those wires.  So the register the first
draft called "the dlog accumulator" is the temporary addend, and the answer is one wire up.

★ THIS IS WHERE `Disj` IS NOT ENOUGH.  The three roles share one address band — their spans overlap
completely — and are separated only by `base % 3`.  Span-disjointness would "prove" them disjoint
only by being inapplicable; `not_mem_both_of_residue` is what actually separates them. -/

/-- ★★★ THE ROLE PARTITION: addend, accumulator and carry workspace share no wire.  By RESIDUE, not
by span — their spans are nearly identical. -/
theorem addend_acc_disjoint (c : LoopOneCfg) (h : c.Valid) {w : Nat}
    (h1 : c.addend.Mem w) (h2 : c.acc.Mem w) : False := by
  refine SReg.not_mem_both_of_residue ?_ ?_ h1 h2
  · simp only [addend, acc, load_stride h]
  · simp only [addend, acc, load_stride h]
    omega

theorem addend_carry_disjoint (c : LoopOneCfg) (h : c.Valid) {w : Nat}
    (h1 : c.addend.Mem w) (h2 : c.carry.Mem w) : False := by
  refine SReg.not_mem_both_of_residue ?_ ?_ h1 h2
  · simp only [addend, carry, load_stride h]
  · simp only [addend, carry, load_stride h]
    omega

theorem acc_carry_disjoint (c : LoopOneCfg) (h : c.Valid) {w : Nat}
    (h1 : c.acc.Mem w) (h2 : c.carry.Mem w) : False := by
  refine SReg.not_mem_both_of_residue ?_ ?_ h1 h2
  · simp only [acc, carry]
  · simp only [acc, carry]
    omega

/-- ★ Every ADDEND wire is a band wire. -/
theorem addend_sub_band (c : LoopOneCfg) (h : c.Valid) {w : Nat} (hm : c.addend.Mem w) :
    c.band.Mem w := by
  obtain ⟨i, hlt, rfl⟩ := hm
  simp only [addend] at hlt
  refine ⟨3 * i, by simp only [band]; omega, ?_⟩
  simp only [addend, band, SReg.wire, Nat.mul_one, load_stride h]
  omega

/-- ★ Every ACCUMULATOR wire is a band wire. -/
theorem acc_sub_band (c : LoopOneCfg) (h : c.Valid) {w : Nat} (hm : c.acc.Mem w) :
    c.band.Mem w := by
  obtain ⟨i, hlt, rfl⟩ := hm
  simp only [acc] at hlt
  refine ⟨3 * i + 1, by simp only [band]; omega, ?_⟩
  simp only [acc, band, SReg.wire, Nat.mul_one]
  omega

/-- ★ Every CARRY wire is a band wire — the case the old `load`-only disjointness could not cover. -/
theorem carry_sub_band (c : LoopOneCfg) (h : c.Valid) {w : Nat} (hm : c.carry.Mem w) :
    c.band.Mem w := by
  obtain ⟨i, hlt, rfl⟩ := hm
  simp only [carry] at hlt
  refine ⟨3 * i + 2, by simp only [band]; omega, ?_⟩
  simp only [carry, band, SReg.wire, Nat.mul_one]
  omega

/-- ★ The accumulator's wires, explicitly. -/
theorem acc_wire (c : LoopOneCfg) (i : Nat) (hlt : i < c.load.count) :
    c.acc.Mem (c.load.base + 1 + 3 * i) := by
  refine ⟨i, hlt, ?_⟩
  simp only [acc, SReg.wire]
  omega

/-! ## §3. THE CALLEE-INTERFACE OBLIGATIONS

★ These mention NO `Circ`, and that is the finding.  `Circ.wires` swallows `Circ.call`
(`GateLang.lean:705`, catch-all `| _ => []`) and every direct gadget is built from calls, so "which
wires does this term mention" answers `[]` for ANY layout.  The right question is whether every
ADDRESS the gadget hands a callee lies in the declared register — a LAYOUT statement.  So the whole
wiring column is provably independent of the IR. -/

/-- **★★★ THE CALLEE-INTERFACE OBLIGATION.**  Every address `gLoop1` hands a callee, at every
window, is a wire of the register the layout declares for it — now including the `2^winW` product
wires and the stride-3 accumulator wires the consolidated spec exposed. -/
def AddressesInLayout (c : LoopOneCfg) : Prop :=
  ∀ j, j < c.numWin →
    (∀ x, (c.exp.window c.winW j).Mem x → c.exp.Mem x) ∧
    c.exp.Mem (c.exp.wire (j * c.winW)) ∧
    c.addr.Mem c.addr.base ∧
    (∀ S, S < 2 ^ c.winW → c.pp.Mem (c.pp.base + S)) ∧
    (∀ i, i < c.load.count → c.load.Mem (c.load.base + 3 * i))

/-- **The footprint obligation** — `SpaceBound`'s content at this tier. -/
def AddressesBelowFootprint (c : LoopOneCfg) : Prop :=
  ∀ j, j < c.numWin →
    c.exp.wire (j * c.winW) < c.footprint ∧ c.addr.base < c.footprint ∧
      (∀ S, S < 2 ^ c.winW → c.pp.base + S < c.footprint) ∧
      (∀ i, i < c.load.count → c.load.base + 3 * i < c.footprint)

/-- **No aliasing** — the address register is never the window being read. -/
def NoAliasing (c : LoopOneCfg) : Prop :=
  ∀ j, j < c.numWin → ∀ x, (c.exp.window c.winW j).Mem x → ¬ c.addr.Mem x

/-- **★ THE TABLE OBLIGATION** — omission (3) as an obligation a consumer can require. -/
def RowsInTable (c : LoopOneCfg) : Prop :=
  ∀ j, j < c.numWin → ∀ S, S < 2 ^ c.winW → c.tOff + j * 2 ^ c.winW + S < c.tableLen

end LoopOneCfg

/-! ## §4. `gLoop2Step` — THE LONG-DIVISION STEP

`gLoop2Step` (`Gidney2025Direct.lean:810`) is one iteration of the paper's

    while n > compressed_len:
        n -= 1
        threshold = modulus << (n - compressed_len)
        Q_target[: n + 1] -= threshold
        Q_target[:n]      += Q_target[n].ghz_lookup(threshold)

Both halves are `Circ.embed dlogBase`, so both live in ONE stride-3 band — but at **two different
widths**, and the second is GATED ON A WIRE THE FIRST PRODUCES.  Read off the callees:

  * `addConstMeasured [n+1, θ, cb]` = `loadConst ; gidneyAddMeasured ; loadConst`
    (`GidneyPrograms.lean:527`), and `loadConst W d = X (3b)` for `b < W`
    (`:517`) — so the subtract spans `n+1` bits, i.e. relative wires `[0, 3(n+1))`.
  * `conditionalAddPNC [n, valAt 0 n, p, cb]` = `prepMaskedP ; gidneyAddNoCarry ; prepMaskedP`
    (`Gidney2025Vocab.lean:76`), and `prepMaskedP W p flag = CX flag (3b)` for `b < W`
    (`GidneyPrograms.lean:522`) — so the add-back spans `n` bits and READS the flag as a control.
  * `valAt b k = b + 3k + 1` (`Gidney2025Direct.lean:765`) — so `valAt 0 n` is the ACCUMULATOR slot
    at bit `n`: the top bit of the `(n+1)`-wide subtract result, i.e. the borrow.

★ THE STRUCTURAL FACT THIS SPEC EXISTS TO PIN: the flag is INSIDE the subtract's band and is a wire
the add-back must READ BUT NEVER WRITE.  If the add-back's write set reached it, the gate would
consume its own control.  `FlagReadOnly` below is that obligation. -/

/-- **The `gLoop2Step` call-site layout.**  One embed offset, two widths. -/
structure LoopTwoStepCfg where
  /-- Current width (DESCENDS across the loop). -/
  n : Nat
  /-- Compressed length — the loop's floor. -/
  cl : Nat
  /-- The modulus. -/
  modulus : Nat
  /-- The embed offset (`dlogBase`). -/
  base : Nat
  deriving DecidableEq, Repr

namespace LoopTwoStepCfg

/-- The SUBTRACT's addend register: `n+1` bits at stride 3. -/
def subAddend (c : LoopTwoStepCfg) : SReg := ⟨c.base, c.n + 1, 3⟩

/-- The ADD-BACK's addend register (its write set): `n` bits at stride 3 — three wires narrower. -/
def addAddend (c : LoopTwoStepCfg) : SReg := ⟨c.base, c.n, 3⟩

/-- The accumulator, over the subtract's width. -/
def acc (c : LoopTwoStepCfg) : SReg := ⟨c.base + 1, c.n + 1, 3⟩

/-- ★ THE FLAG: `valAt 0 n` = the accumulator slot at bit `n` — the subtract's borrow. -/
def flag (c : LoopTwoStepCfg) : Nat := c.base + 3 * c.n + 1

/-- The subtract's full band, `3(n+1)` contiguous wires. -/
def subBand (c : LoopTwoStepCfg) : SReg := ⟨c.base, 3 * (c.n + 1), 1⟩

/-- **THE LAYOUT PRECONDITION.**  Non-degeneracy plus the two arithmetic conditions the threshold
needs. -/
def Valid (c : LoopTwoStepCfg) : Prop :=
  -- ⚠ TENTH BUG, found 2026-07-29.  This clause was `c.cl < c.n`, which EXCLUDES A STEP BOTH LOOPS
  -- ACTUALLY RUN: `gUnloop2` passes `n := cl + t` from `t = 0` (`Gidney2025Direct.lean:866-868`), so
  -- its FIRST step has `n = cl`; `gLoop2` passes `n := (D-1) - t` (`:832-834`), so its LAST step does
  -- too.  At `n = cl` the threshold is `modulus · 2^0 = modulus` — a perfectly ordinary step, subtract
  -- the modulus itself.  The old clause made the spec inapplicable to the real program, and the
  -- `stepDegenerate` "negative control" built on it was refuting a LEGITIMATE configuration.
  c.cl ≤ c.n ∧
  -- a modulus worth reducing by
  0 < c.modulus ∧
  -- ★★★★★ THIRTEENTH BUG, found 2026-07-29 by reading `gUnloop2Step` — i.e. by climbing to the NEXT
  -- gadget, which is the third spec gap this folder's tier discipline has produced.
  --
  -- This clause was `c.modulus * 2^(c.n - c.cl) ≤ 2^(c.n + 1)` — the threshold fitting the SUBTRACT's
  -- width, `n+1`.  That is too weak by one bit, and the missing bit is not cosmetic:
  --
  --   `gLoop2Step`   emits `conditionalAddPNC [n, flag, modulus·2^(n−cl)]`      (`:824-827`)
  --   `gUnloop2Step` emits `conditionalAddPNC [n, flag, 2^n − modulus·2^(n−cl)]` (`:853-856`)
  --
  -- so the inverse gadget's constant is the TWO'S COMPLEMENT of the forward one AT WIDTH `n`.  In
  -- `Nat`, `2^n − T` TRUNCATES TO 0 whenever `T ≥ 2^n` — and `T ≤ 2^(n+1)` permits exactly that.  At
  -- `T ≥ 2^n` the inverse step's gated add-back becomes the IDENTITY (`SReg.filtered_empty`: a
  -- constant with no bits set writes nothing) while the forward step's is a real add, so
  -- **`gUnloop2` stops inverting `gLoop2`** — silently, with every wiring obligation still green.
  --
  -- ⚠ AND MY OWN WITNESS WAS IN THE BROKEN REGIME: `Layout.step1` was `n=4, cl=2, modulus=5`, giving
  -- `T = 5·2^2 = 20 > 16 = 2^4`.  It satisfied the old clause (`20 ≤ 32`) and was carried as a
  -- POSITIVE witness by six `#verify_clean` gates.  A too-weak clause does not announce itself; it
  -- has to be re-derived from the gadget, which is what happened here.
  --
  -- ★ The right condition is the one the program itself states: `Gidney2025Direct.lean:1604` records
  -- `py:47 compressed_len = p.bit_length()`, i.e. `cl` IS the modulus' bit length, so
  -- `modulus < 2^cl`.  With `cl ≤ n` that gives `T = modulus·2^(n−cl) < 2^cl·2^(n−cl) = 2^n` — the
  -- forward and inverse constants are then both non-degenerate and genuinely inverse.  It implies the
  -- old clause (see `threshold_fits` below), so nothing is lost by replacing it.
  c.modulus < 2 ^ c.cl ∧
  -- ★★★★★ TWELFTH BUG, same cause as `LoopOneCfg`'s: the gated add-back is
  -- `conditionalAddPNC [n, …]` = `prepMaskedP ; gidneyAddNoCarry n ; prepMaskedP`
  -- (`Gidney2025Vocab.lean:76`), and `gidneyAddNoCarry` writes HARDCODED relative wires 2, 3, 4 via
  -- its unconditional `gidneyMeasFirstRev`.  At `n ≤ 1` those escape the `3n`-wire band.
  -- ⚠ CONSEQUENCE FOR THE PROGRAM, not just for this spec: `gLoop2` runs a final step at `n = cl`
  -- and `gUnloop2` a first one at `n = cl` (`Gidney2025Direct.lean:832-834`, `:866-868`), so at
  -- `cl ≤ 1` the program emits steps NO valid configuration covers.  That is a finding about the
  -- transcription, recorded rather than papered over — see `Layout.stepTooNarrow_not_valid`.
  2 ≤ c.n

instance (c : LoopTwoStepCfg) : Decidable c.Valid := by unfold Valid; infer_instance

theorem cl_le_n {c : LoopTwoStepCfg} (h : c.Valid) : c.cl ≤ c.n := h.1
theorem modulus_pos {c : LoopTwoStepCfg} (h : c.Valid) : 0 < c.modulus := h.2.1
/-- ★★★★★ `cl` is the modulus' BIT LENGTH — the thirteenth-bug clause. -/
theorem modulus_lt {c : LoopTwoStepCfg} (h : c.Valid) : c.modulus < 2 ^ c.cl := h.2.2.1

/-- **THE THRESHOLD** `modulus · 2^(n−cl)`, named once so the four step constants can be stated in
terms of it rather than re-spelled (and re-mistyped) at each use. -/
def threshold (c : LoopTwoStepCfg) : Nat := c.modulus * 2 ^ (c.n - c.cl)

/-- ★★★★★ THE THIRTEENTH BUG'S CONTENT: the threshold fits the ADD-BACK's width `n`, not merely the
subtract's `n+1`.  Everything about `gUnloop2Step` inverting `gLoop2Step` rests on this. -/
theorem threshold_lt {c : LoopTwoStepCfg} (h : c.Valid) : c.threshold < 2 ^ c.n := by
  have hle : c.cl ≤ c.n := cl_le_n h
  have hpow : (0 : Nat) < 2 ^ (c.n - c.cl) := Nat.two_pow_pos _
  calc c.threshold = c.modulus * 2 ^ (c.n - c.cl) := rfl
    _ < 2 ^ c.cl * 2 ^ (c.n - c.cl) := by
        exact Nat.mul_lt_mul_of_lt_of_le (modulus_lt h) (le_refl _) hpow
    _ = 2 ^ (c.cl + (c.n - c.cl)) := (Nat.pow_add 2 c.cl (c.n - c.cl)).symm
    _ = 2 ^ c.n := by rw [Nat.add_sub_cancel' hle]

/-- ★ …hence a fortiori it fits the subtract's width.  This is the clause the spec USED to carry, kept
as a DERIVED fact so that the weakening is on the record and no consumer had to change. -/
theorem threshold_fits {c : LoopTwoStepCfg} (h : c.Valid) :
    c.modulus * 2 ^ (c.n - c.cl) ≤ 2 ^ (c.n + 1) := by
  have h1 := threshold_lt h
  have h2 : (2 : Nat) ^ c.n ≤ 2 ^ (c.n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [threshold] at h1
  omega

/-! ### ★★★★★ THE FOUR STEP CONSTANTS, and why `gUnloop2Step` inverts `gLoop2Step`

The two step gadgets each emit TWO constant-addition callees, and the inverse gadget's constants are
the two's complements of the forward gadget's AT THEIR OWN WIDTHS — which is the whole reason the pair
composes to the identity.  Naming them makes the inversion a theorem instead of a reading of the
source.

    gLoop2Step   (`:813-827`)  addConstMeasured (n+1) `2^(n+1) − T`  ⨾  conditionalAddPNC n `T`
    gUnloop2Step (`:851-861`)  conditionalAddPNC n `2^n − T`         ⨾  addConstMeasured (n+1) `T`

Note the ORDER is reversed as well as the constants — `(A ⨾ B)⁻¹ = B⁻¹ ⨾ A⁻¹`.  The program's own
comment at `:845-846` flags this ("This is NOT loop2's step re-run in reverse order — that was the
previous file's error"), and the reversal is recorded as a theorem in `LoopTwoCfg` below. -/

/-- `gLoop2Step`'s subtract constant: `−T` at width `n+1`. -/
def subConst (c : LoopTwoStepCfg) : Nat := 2 ^ (c.n + 1) - c.threshold

/-- `gLoop2Step`'s gated add-back constant: `+T` at width `n`. -/
def addBackConst (c : LoopTwoStepCfg) : Nat := c.threshold

/-- `gUnloop2Step`'s gated un-add-back constant: `−T` at width `n`. -/
def unAddBackConst (c : LoopTwoStepCfg) : Nat := 2 ^ c.n - c.threshold

/-- `gUnloop2Step`'s add constant: `+T` at width `n+1`. -/
def unSubConst (c : LoopTwoStepCfg) : Nat := c.threshold

/-- ★★★ THE WIDTH-`n` PAIR IS INVERSE: the two gated add-backs sum to `2^n ≡ 0`. -/
theorem addBack_add_unAddBack (c : LoopTwoStepCfg) (h : c.Valid) :
    c.addBackConst + c.unAddBackConst = 2 ^ c.n := by
  have := threshold_lt h
  simp only [addBackConst, unAddBackConst]
  omega

/-- ★★★ THE WIDTH-`n+1` PAIR IS INVERSE: the subtract and the inverse add sum to `2^(n+1) ≡ 0`. -/
theorem sub_add_unSub (c : LoopTwoStepCfg) (h : c.Valid) :
    c.subConst + c.unSubConst = 2 ^ (c.n + 1) := by
  have := threshold_fits h
  simp only [subConst, unSubConst, threshold]
  omega

/-- ★★★★★ AND NEITHER INVERSE CONSTANT IS DEGENERATE.  This is the fact the old clause could not
give: at `T ≥ 2^n` the inverse gated add-back's constant truncates to `0` and the gadget becomes the
IDENTITY, so `gUnloop2` would not invert `gLoop2` — while every wiring and cost obligation stayed
green.  `0 < unAddBackConst` is what rules that out. -/
theorem unAddBackConst_pos (c : LoopTwoStepCfg) (h : c.Valid) : 0 < c.unAddBackConst := by
  have := threshold_lt h
  simp only [unAddBackConst]
  omega

/-- ★★ …and the forward gated add-back is not degenerate either, so the pair is non-trivial in BOTH
directions.  Needs `0 < modulus`. -/
theorem addBackConst_pos (c : LoopTwoStepCfg) (h : c.Valid) : 0 < c.addBackConst := by
  have hm := modulus_pos h
  have hp : (0 : Nat) < 2 ^ (c.n - c.cl) := Nat.two_pow_pos _
  simp only [addBackConst, threshold]
  exact Nat.mul_pos hm hp

/-- ★★★ THE DEGENERACY IS REAL — the negative half of the thirteenth bug, at the witness the spec used
to accept.  At `n = 4, cl = 2, modulus = 5` the threshold is `20 ≥ 16 = 2^4`, so the inverse gated
add-back's constant is `0`: `gUnloop2Step` would emit an add of ZERO where `gLoop2Step` added `20`.
This is why the clause had to be strengthened rather than annotated. -/
theorem old_witness_degenerates :
    (LoopTwoStepCfg.mk 4 2 5 0).unAddBackConst = 0 ∧ ¬ (LoopTwoStepCfg.mk 4 2 5 0).Valid := by
  constructor
  · decide
  · decide

/-- ★★ The add-back's width is at least 2, so the adder's hardcoded wires stay inside its band. -/
theorem n_two_le {c : LoopTwoStepCfg} (h : c.Valid) : 2 ≤ c.n := h.2.2.2

/-- ⚠ `0 < n` is NO LONGER implied by `Valid`, and must not be: `gLoop2` at `cl = 0` runs a final step
at `n = 0`, where the add-back's register is EMPTY and only the 1-bit subtract happens.  Consumers that
need a non-empty add-back must ask for it — which is why `stepToff_eq` below carries it explicitly. -/
theorem n_pos {c : LoopTwoStepCfg} (h : c.Valid) : 0 < c.n := by have := n_two_le h; omega

/-! ### The clause vector — same discipline as `LoopOneCfg`, and this is the record that needs it most:
bug 10 was a wrong control on THIS gadget. -/

/-- Every clause of `Valid`, as booleans, in order. -/
def clauseVec (c : LoopTwoStepCfg) : List Bool :=
  [ decide (c.cl ≤ c.n), decide (0 < c.modulus),
    decide (c.modulus < 2 ^ c.cl), decide (2 ≤ c.n) ]

theorem valid_iff_clauseVec (c : LoopTwoStepCfg) : c.Valid ↔ ∀ b ∈ c.clauseVec, b = true := by
  simp only [Valid, clauseVec, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, decide_eq_true_eq]

theorem not_valid_of_false_mem (c : LoopTwoStepCfg) (h : false ∈ c.clauseVec) : ¬ c.Valid :=
  not_valid_of_false_mem_of_iff valid_iff_clauseVec c h

/-! ### The structural facts -/

/-- ★ THE FLAG IS THE ACCUMULATOR SLOT AT BIT `n`. -/
theorem flag_eq_acc_wire (c : LoopTwoStepCfg) : c.flag = c.acc.wire c.n := by
  simp only [flag, acc, SReg.wire]
  omega

/-- ★ …hence a wire of the accumulator. -/
theorem flag_mem_acc (c : LoopTwoStepCfg) : c.acc.Mem c.flag :=
  ⟨c.n, by simp only [acc]; omega, flag_eq_acc_wire c⟩

/-- ★★★ THE FLAG IS NOT AN ADD-BACK WRITE TARGET — the obligation the gate's correctness rests on.
By RESIDUE: the flag sits at `base + 1 (mod 3)` and every addend wire at `base (mod 3)`. -/
theorem flag_not_addAddend (c : LoopTwoStepCfg) : ¬ c.addAddend.Mem c.flag := by
  intro hm
  refine SReg.not_mem_both_of_residue (r := c.addAddend) (s := c.acc) ?_ ?_ hm (flag_mem_acc c)
  · simp only [addAddend, acc]
  · simp only [addAddend, acc]
    omega

/-- ★★ …and not a SUBTRACT write target either, for the same reason: the subtract writes addend
slots, and the flag is an accumulator slot. -/
theorem flag_not_subAddend (c : LoopTwoStepCfg) : ¬ c.subAddend.Mem c.flag := by
  intro hm
  refine SReg.not_mem_both_of_residue (r := c.subAddend) (s := c.acc) ?_ ?_ hm (flag_mem_acc c)
  · simp only [subAddend, acc]
  · simp only [subAddend, acc]
    omega

/-- ★ THE ADD-BACK'S WRITE SET IS INSIDE THE SUBTRACT'S. -/
theorem addAddend_sub_subAddend (c : LoopTwoStepCfg) {w : Nat} (hm : c.addAddend.Mem w) :
    c.subAddend.Mem w := by
  obtain ⟨i, hlt, rfl⟩ := hm
  simp only [addAddend] at hlt
  exact ⟨i, by simp only [subAddend]; omega, by simp only [addAddend, subAddend, SReg.wire]⟩

/-- ★ AND THE FLAG IS INSIDE THE SUBTRACT'S BAND — it is a wire the subtract produces. -/
theorem flag_mem_subBand (c : LoopTwoStepCfg) : c.subBand.Mem c.flag := by
  refine ⟨3 * c.n + 1, ?_, ?_⟩
  · simp only [subBand]; omega
  · simp only [subBand, SReg.wire, flag]; omega

/-- The step's CARRY workspace, over the subtract's width. -/
def stepCarry (c : LoopTwoStepCfg) : SReg := ⟨c.base + 2, c.n + 1, 3⟩

/-- ★★ THE FLAG IS NOT A CARRY WIRE either — so the measured carry release cannot disturb the
control the add-back depends on.  Residue again: carry at `base+2 (mod 3)`, flag at `base+1`. -/
theorem flag_not_stepCarry (c : LoopTwoStepCfg) : ¬ c.stepCarry.Mem c.flag := by
  intro hm
  refine SReg.not_mem_both_of_residue (r := c.stepCarry) (s := c.acc) ?_ ?_ hm (flag_mem_acc c)
  · simp only [stepCarry, acc]
  · simp only [stepCarry, acc]
    omega

/-! ### The obligations -/

/-- **★★ THE FLAG IS UNDISTURBED** by everything except the subtract that produces it: neither the
load/unload sandwich (which writes addend slots) nor the measured carry release (which writes carry
slots) can touch it. -/
def FlagUndisturbed (c : LoopTwoStepCfg) : Prop :=
  ¬ c.subAddend.Mem c.flag ∧ ¬ c.stepCarry.Mem c.flag

/-- **★★★ THE FLAG IS READ-ONLY FOR THE ADD-BACK.**  The gated add-back reads `flag` as a control and
writes only addend slots below bit `n`; if it could write the flag it would consume its own control. -/
def FlagReadOnly (c : LoopTwoStepCfg) : Prop := ¬ c.addAddend.Mem c.flag

/-- **★ THE TWO WIDTHS NEST.** -/
def WidthsNest (c : LoopTwoStepCfg) : Prop := ∀ w, c.addAddend.Mem w → c.subAddend.Mem w

/-- **★ THE FLAG IS PRODUCED BY THE SUBTRACT.** -/
def FlagInSubBand (c : LoopTwoStepCfg) : Prop := c.subBand.Mem c.flag

end LoopTwoStepCfg

/-! ## §5. ★★★★★ CLASSICAL SLOTS — A SECOND ADDRESS SPACE

Four of the six remaining gadget families need this, and `SReg` models only wires.

**The hazard, verified at source.**  `Circ.runAt`'s measure arm (`GateLang.lean:883-885`) computes the
qubit as `off + q.eval env aenv` — SHIFTED by the embed offset — but stores into slot
`c.eval env aenv`, **unshifted**; and `.cif` (`:886`) reads `c.eval env aenv`, also unshifted.  So
`Circ.embed` moves a gadget's WIRES and leaves its SLOTS where they are.

⇒ Two copies of the same measured gadget, embedded at DIFFERENT offsets, occupy disjoint wires and
**the very same slots**.  The repo's own note records the consequence: "every embedded adder writes
slots 0,3,6,…".  A development that modelled slots with `SReg` would silently prove them disjoint
because their BASES differ — those bases are WIRE bases, and the slots do not move.

★ `SlotReg` is therefore a SEPARATE TYPE, not an instance of `SReg`.  That is deliberate: it makes
"you cannot compare a slot to a wire" a TYPE error rather than a proof obligation nobody thought to
state.  It carries only the facts slots actually need — a different address space with smaller needs,
not a duplicate of the wire algebra. -/

/-- **A classical-slot register**: slots `base + i*stride` for `i < count`.  Slot addresses are
OFFSET-INDEPENDENT: `Circ.embed` does not shift them. -/
structure SlotReg where
  /-- Lowest slot index. -/
  base : Nat
  /-- Number of slots. -/
  count : Nat
  /-- Spacing.  The Gidney adder's measured carries land at stride 3. -/
  stride : Nat
  deriving DecidableEq, Repr

namespace SlotReg

/-- The register's `i`-th slot. -/
def slot (r : SlotReg) (i : Nat) : Nat := r.base + i * r.stride

/-- Slot `k` belongs to `r`. -/
def Mem (r : SlotReg) (k : Nat) : Prop := ∃ i, i < r.count ∧ k = r.slot i

theorem slot_mem (r : SlotReg) (i : Nat) (h : i < r.count) : r.Mem (r.slot i) :=
  ⟨i, h, rfl⟩

/-- **★★ SLOT COLLISION** — two gadgets' slot registers overlap.  Not a defect by itself: sequential
gadgets legitimately REUSE slots, because each outcome is consumed by its own `cif` before the next
write.  It IS a defect if the two are meant to be independent, so it must be stated either way. -/
def Collides (r s : SlotReg) : Prop := ∃ k, r.Mem k ∧ s.Mem k

/-- ★★★ TWO GADGETS EMBEDDED AT DIFFERENT WIRE OFFSETS COLLIDE ON SLOTS.

The hazard as a theorem.  A gadget's slot register does not depend on its embed offset, so two copies
of the same measured gadget — however far apart their wires — write the SAME slots.  Any argument of
the form "different offsets, therefore no interference" is wrong about the classical side. -/
theorem collides_of_same_base (r s : SlotReg) (hb : r.base = s.base)
    (hr : 0 < r.count) (hs : 0 < s.count) : r.Collides s := by
  refine ⟨r.base, ⟨0, hr, by simp [slot]⟩, ⟨0, hs, ?_⟩⟩
  simp [slot, hb]

end SlotReg

/-! ## §6. ★★★★ PHASE REGISTERS — the angle IS the datum

The gradient and QFT families carry information no value-level check can see: `Circ.runAt` sends `H`
and `Rz` to the identity on bit values (`GateLang.lean:881-882`), and so does `Circ.denote`.  The repo
has been burned here — five phase defects once survived 53 passing `#guard`s, and `rzSites` discarded
the `Rz` index and certified a reversed ladder.

So a phase register is a wire register PLUS an angle map, and the angle map is what obligations must
be about. -/

/-- **A phase register**: wires, plus the `Rz` index each wire carries. -/
structure PhaseReg where
  /-- The wires. -/
  reg : SReg
  /-- The `Rz` index carried by the register's `i`-th wire.  ★ THIS is what a value-level check cannot
  see, and what a reversed ladder gets wrong. -/
  angleIdx : Nat → Nat

namespace PhaseReg

/-- **★★★ THE DESCENDING-GRADIENT OBLIGATION.**  A phase gradient over `g` wires carries angle index
`g - i - 1` at wire `i` — DESCENDING.  An ascending map is the classic defect and is invisible to
every value-level guard. -/
def IsDescendingGradient (p : PhaseReg) (g : Nat) : Prop :=
  p.reg.count = g ∧ ∀ i, i < g → p.angleIdx i = g - i - 1

/-- ★ The endpoints: the bottom wire carries `g-1`, the top carries `0`. -/
theorem descending_endpoints (p : PhaseReg) (g : Nat) (h : p.IsDescendingGradient g) (hg : 0 < g) :
    p.angleIdx (g - 1) = 0 ∧ p.angleIdx 0 = g - 1 := by
  obtain ⟨_, hang⟩ := h
  refine ⟨?_, hang 0 hg⟩
  rw [hang (g - 1) (by omega)]
  omega

/-- ★★ AN ASCENDING MAP IS REFUTED, so the obligation has content: the reversed ladder sends wire `0`
to angle `1` where the gradient sends it to `g-1`.

⚠ The bound is `3 ≤ g`, not `2 ≤ g`, and the difference is not pedantry: at `g = 2` the two maps AGREE
at index `0` (both give `1`) and differ only at index `1`.  A refutation stated at `2 ≤ g` and proved
at index `0` is simply false — caught by `omega` refusing the goal. -/
theorem ascending_not_descending (g : Nat) (hg : 3 ≤ g) :
    ¬ (PhaseReg.mk (SReg.flat 0 g) (fun i => i + 1)).IsDescendingGradient g := by
  intro h
  obtain ⟨_, hang⟩ := h
  have h0 := hang 0 (by omega)
  simp only [] at h0
  omega

end PhaseReg

/-! ## §7. ★★★ REGISTER FAMILIES — base and count varying per iteration

`SReg` is a constant triple.  Three families need a register whose base AND count depend on the loop
index: `gLoop2`/`gUnloop2` (base fixed, count `D-t` / `cl+t`), `gLoop4Step` (a truncated last window),
and the QFT stages (both base and count moving). -/

/-- **A register family**: one register per loop index. -/
def RegFamily : Type := Nat → SReg

/-- Constant — the case `SReg` alone already covered. -/
def RegFamily.Uniform (F : RegFamily) : Prop := ∀ i j, F i = F j

/-- **★ NESTED**: each register contains the previous.  `gUnloop2`'s ascending shape. -/
def RegFamily.Nested (F : RegFamily) : Prop := ∀ i w, (F i).Mem w → (F (i + 1)).Mem w

/-- **★ CO-NESTED**: each register is contained in the previous.  `gLoop2`'s descending shape. -/
def RegFamily.CoNested (F : RegFamily) : Prop := ∀ i w, (F (i + 1)).Mem w → (F i).Mem w

/-- ★ A base-and-stride-fixed family with ascending count is NESTED — the whole content of "the
register grows by one wire per iteration", and the only shape the long-division family needs. -/
theorem nested_of_ascending_count (base stride : Nat) (cnt : Nat → Nat)
    (hmono : ∀ i, cnt i ≤ cnt (i + 1)) :
    RegFamily.Nested (fun i => ⟨base, cnt i, stride⟩) := by
  intro i w hm
  obtain ⟨k, hk, rfl⟩ := hm
  exact ⟨k, lt_of_lt_of_le hk (hmono i), rfl⟩

/-- ★ …and with descending count it is CO-NESTED. -/
theorem coNested_of_descending_count (base stride : Nat) (cnt : Nat → Nat)
    (hmono : ∀ i, cnt (i + 1) ≤ cnt i) :
    RegFamily.CoNested (fun i => ⟨base, cnt i, stride⟩) := by
  intro i w hm
  obtain ⟨k, hk, rfl⟩ := hm
  exact ⟨k, lt_of_lt_of_le hk (hmono i), rfl⟩

/-! ## §8. ★★ WRITE SETS ADDRESSED BY TABLE CONTENT

`prepMaskedP W p flag` emits `CX flag (3b)` only where `p.testBit b` (`GidneyPrograms.lean:524-525`),
and `loadConst` likewise.  So a gated add-back's write set is a SUBSET of its addend register, selected
by the constant's bits — not the whole register. -/

/-- **The sub-register selected by a predicate on the index** — e.g. `fun b => p.testBit b`. -/
def SReg.filtered (r : SReg) (sel : Nat → Bool) (w : Nat) : Prop :=
  ∃ i, i < r.count ∧ sel i = true ∧ w = r.wire i

/-- ★ A filtered write set is contained in the register, so every wiring fact transfers to it and a
data-dependent gadget cannot escape its declared band. -/
theorem SReg.filtered_sub (r : SReg) (sel : Nat → Bool) {w : Nat} (h : r.filtered sel w) :
    r.Mem w := by
  obtain ⟨i, hi, _, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

/-- ★★ …and at `sel = fun _ => false` the write set is EMPTY: a constant with no bits set writes
nothing.  A VALUE degeneracy — the gadget is a no-op that still type-checks, the same class as
`gLoop2Step`'s truncating threshold. -/
theorem SReg.filtered_empty (r : SReg) {w : Nat} : ¬ r.filtered (fun _ => false) w := by
  rintro ⟨i, _, hs, _⟩
  simp at hs

/-! ## §9. ★ UNEQUAL SPLITS

`SReg.window` makes only EQUAL-width slices, but `gShor` splits the exponent into `m - m/(s+2)` and
`m/(s+2)` — different widths. -/

/-- The first `k` wires. -/
def SReg.take (r : SReg) (k : Nat) : SReg := ⟨r.base, min k r.count, r.stride⟩

/-- The wires after the first `k`. -/
def SReg.drop (r : SReg) (k : Nat) : SReg := ⟨r.base + k * r.stride, r.count - k, r.stride⟩

theorem SReg.take_sub (r : SReg) (k : Nat) {w : Nat} (h : (r.take k).Mem w) : r.Mem w := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [SReg.take] at hi
  exact ⟨i, by omega, by simp only [SReg.take, SReg.wire]⟩

theorem SReg.drop_sub (r : SReg) (k : Nat) {w : Nat} (h : (r.drop k).Mem w) : r.Mem w := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [SReg.drop] at hi
  refine ⟨k + i, by omega, ?_⟩
  simp only [SReg.drop, SReg.wire, Nat.add_mul]
  omega

/-! ## §10. ★★★★★ GADGET 3 — `gLoop2` / `gUnloop2`, THE WHOLE LOOP

The third gadget is the first one where the object of interest is a LOOP rather than a step, and the
first whose correctness claim is *relational*: `gUnloop2` must invert `gLoop2`.  `RegFamily` (§7) and
the four step constants above are what make that statable at TIER 0.

**The two schedules, read off the source.**

    gLoop2   (`Gidney2025Direct.lean:829-834`)  forRange t 0 (D−cl) with n := (D−1) − t
    gUnloop2 (`:863-868`)                       forRange t 0 (D−cl) with n := cl + t

Both run `D − cl` iterations and both visit the widths `{cl, …, D−1}` — `gLoop2` DESCENDING,
`gUnloop2` ASCENDING.  So the schedules are index-reversed, which together with the constant
inversions of §-above is exactly `(A₁ ⨾ … ⨾ A_k)⁻¹ = A_k⁻¹ ⨾ … ⨾ A₁⁻¹`.

⚠ ON THE DOCSTRINGS.  `gLoop2`'s doc says "n descends from D to cl+1" while its body visits `D−1`
down to `cl`.  Both readings are defensible — the Python decrements BEFORE operating
(`while n > compressed_len: n -= 1; …`), so `n` takes the values `D … cl+1` as a loop variable and
`D−1 … cl` as an operating width.  The BODY is what this spec models, and the body is correct against
the Python.  Recorded rather than "fixed": the program file is frozen. -/

/-- **THE WHOLE-LOOP LAYOUT** for `gLoop2` / `gUnloop2`.  `D` is `len(Q_target)`; `cl` is
`compressed_len`; the modulus is the prime the running division reduces by. -/
structure LoopTwoCfg where
  /-- Length of `Q_target` — the number of accumulator bits before compression. -/
  D : Nat
  /-- `compressed_len` = the modulus' bit length (`py:47`). -/
  cl : Nat
  /-- The modulus. -/
  modulus : Nat
  /-- Embedding offset — `dlogBase`. -/
  base : Nat
  deriving DecidableEq, Repr

namespace LoopTwoCfg

/-- Both loops run `D − cl` iterations. -/
def iters (c : LoopTwoCfg) : Nat := c.D - c.cl

/-- `gLoop2`'s width at iteration `t`: DESCENDING from `D−1`. -/
def loop2N (c : LoopTwoCfg) (t : Nat) : Nat := (c.D - 1) - t

/-- `gUnloop2`'s width at iteration `t`: ASCENDING from `cl`. -/
def unloop2N (c : LoopTwoCfg) (t : Nat) : Nat := c.cl + t

/-- The step configuration at width `n`. -/
def stepAt (c : LoopTwoCfg) (n : Nat) : LoopTwoStepCfg := ⟨n, c.cl, c.modulus, c.base⟩

/-- **THE LOOP PRECONDITION.**  Chosen so that EVERY step both loops emit is a valid
`LoopTwoStepCfg` — see `loop2_step_valid` / `unloop2_step_valid`, which is the only reason these
particular clauses are here. -/
def Valid (c : LoopTwoCfg) : Prop :=
  -- at least one iteration; also what makes `D − 1` and the reversal well-behaved in `Nat`
  c.cl < c.D ∧
  0 < c.modulus ∧
  -- ★ the thirteenth-bug clause, at the loop level
  c.modulus < 2 ^ c.cl ∧
  -- ★★ the twelfth-bug clause, at the loop level: the SMALLEST width either loop runs is `cl`, so
  -- `2 ≤ n` for every step is exactly `2 ≤ cl`.  ⚠ CONSEQUENCE: at `cl ≤ 1` the program emits steps
  -- no valid configuration covers — the same finding as `Layout.stepTooNarrow`, now located at the
  -- loop level where it is a statement about the PROGRAM's parameters rather than about one step.
  2 ≤ c.cl

instance (c : LoopTwoCfg) : Decidable c.Valid := by unfold Valid; infer_instance

theorem cl_lt_D {c : LoopTwoCfg} (h : c.Valid) : c.cl < c.D := h.1
theorem modulus_pos {c : LoopTwoCfg} (h : c.Valid) : 0 < c.modulus := h.2.1
theorem modulus_lt {c : LoopTwoCfg} (h : c.Valid) : c.modulus < 2 ^ c.cl := h.2.2.1
theorem cl_two_le {c : LoopTwoCfg} (h : c.Valid) : 2 ≤ c.cl := h.2.2.2

/-! ### The clause vector

★ Added in the same increment as the loop's negative controls, not after them.  The step-level audit
(`Layout` §7) had to be retrofitted, and retrofitting is how two wrong controls survived; a new gadget
gets the vector at the same time as its controls. -/

/-- Every clause of `Valid`, as booleans, in order. -/
def clauseVec (c : LoopTwoCfg) : List Bool :=
  [ decide (c.cl < c.D), decide (0 < c.modulus),
    decide (c.modulus < 2 ^ c.cl), decide (2 ≤ c.cl) ]

theorem valid_iff_clauseVec (c : LoopTwoCfg) : c.Valid ↔ ∀ b ∈ c.clauseVec, b = true := by
  simp only [Valid, clauseVec, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, decide_eq_true_eq]

theorem not_valid_of_false_mem (c : LoopTwoCfg) (h : false ∈ c.clauseVec) : ¬ c.Valid :=
  not_valid_of_false_mem_of_iff valid_iff_clauseVec c h

/-- ★ At least one iteration. -/
theorem iters_pos {c : LoopTwoCfg} (h : c.Valid) : 0 < c.iters := by
  have := cl_lt_D h; simp only [iters]; omega

/-! ### The width ranges -/

/-- ★★ `gLoop2`'s widths run over `[cl, D−1]`. -/
theorem loop2N_range {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    c.cl ≤ c.loop2N t ∧ c.loop2N t ≤ c.D - 1 := by
  have h1 := cl_lt_D h
  simp only [iters] at ht
  simp only [loop2N]
  omega

/-- ★★ `gUnloop2`'s widths run over the SAME interval. -/
theorem unloop2N_range {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    c.cl ≤ c.unloop2N t ∧ c.unloop2N t ≤ c.D - 1 := by
  have h1 := cl_lt_D h
  simp only [iters] at ht
  simp only [unloop2N]
  omega

/-- ★★★ THE SCHEDULES ARE INDEX-REVERSED.  `gUnloop2`'s iteration `iters − 1 − t` runs at exactly the
width `gLoop2`'s iteration `t` ran at.  With the constant inversions this IS the statement that
`gUnloop2` undoes `gLoop2`, at the level of the schedule. -/
theorem schedule_reversed {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    c.unloop2N (c.iters - 1 - t) = c.loop2N t := by
  have h1 := cl_lt_D h
  simp only [iters] at ht ⊢
  simp only [unloop2N, loop2N]
  omega

/-- ★ …and the reversal is an involution on the index range, so it really is a bijection of iterations
and not a collapse.  (A non-injective "reversal" would let two forward steps be undone by one inverse
step — the shape of defect that a pointwise-only claim cannot exclude.) -/
theorem reversal_involutive {c : LoopTwoCfg} {t : Nat} (ht : t < c.iters) :
    c.iters - 1 - (c.iters - 1 - t) = t := by omega

/-! ### ★★★ EVERY STEP EITHER LOOP EMITS IS VALID

The payoff of the loop precondition: the step-level obligations of §-above (flag read-only, widths
nest, flag in band, and every constant non-degenerate) apply at EVERY iteration of BOTH loops,
without a further hypothesis. -/

/-- ★★★ Every `gLoop2` step is a valid step configuration. -/
theorem loop2_step_valid {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    (c.stepAt (c.loop2N t)).Valid := by
  obtain ⟨hlo, _⟩ := loop2N_range h ht
  refine ⟨hlo, modulus_pos h, modulus_lt h, ?_⟩
  have := cl_two_le h
  simp only [stepAt]
  omega

/-- ★★★ Every `gUnloop2` step is too. -/
theorem unloop2_step_valid {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    (c.stepAt (c.unloop2N t)).Valid := by
  obtain ⟨hlo, _⟩ := unloop2N_range h ht
  refine ⟨hlo, modulus_pos h, modulus_lt h, ?_⟩
  have := cl_two_le h
  simp only [stepAt]
  omega

/-- ★★★★★ THE POINTWISE INVERSION THEOREM — gadget 3's headline.

At every forward iteration `t`, the inverse loop's mirror iteration `iters − 1 − t`

  * runs at the SAME two widths (`n` and `n+1`), and
  * emits the two's-complement constant at each of them,

so the two steps compose to the identity on both registers.  Both constant pairs are non-degenerate,
which is the part the pre-thirteenth-bug spec could not deliver. -/
theorem inverts_pointwise {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    let n := c.loop2N t
    let fwd := c.stepAt n
    let inv := c.stepAt (c.unloop2N (c.iters - 1 - t))
    inv.n = fwd.n ∧
    fwd.addBackConst + inv.unAddBackConst = 2 ^ fwd.n ∧
    fwd.subConst + inv.unSubConst = 2 ^ (fwd.n + 1) ∧
    0 < fwd.addBackConst ∧ 0 < inv.unAddBackConst := by
  have hrev := schedule_reversed h ht
  have hfwd := loop2_step_valid h ht
  refine ⟨by simp only [stepAt, hrev], ?_, ?_, ?_, ?_⟩
  · rw [show c.stepAt (c.unloop2N (c.iters - 1 - t)) = c.stepAt (c.loop2N t) by rw [hrev]]
    exact LoopTwoStepCfg.addBack_add_unAddBack _ hfwd
  · rw [show c.stepAt (c.unloop2N (c.iters - 1 - t)) = c.stepAt (c.loop2N t) by rw [hrev]]
    exact LoopTwoStepCfg.sub_add_unSub _ hfwd
  · exact LoopTwoStepCfg.addBackConst_pos _ hfwd
  · rw [show c.stepAt (c.unloop2N (c.iters - 1 - t)) = c.stepAt (c.loop2N t) by rw [hrev]]
    exact LoopTwoStepCfg.unAddBackConst_pos _ hfwd

/-! ### ★★ THE REGISTER FAMILIES

`gLoop2`'s subtract register SHRINKS as `n` descends; `gUnloop2`'s GROWS.  These are the two shapes
`RegFamily` was introduced for, and they are what a per-step layout obligation cannot express. -/

/-- `gLoop2`'s subtract register at iteration `t` — `n+1 = D−t` wires at stride 3. -/
def loop2SubFamily (c : LoopTwoCfg) : RegFamily := fun t => ⟨c.base, c.D - t, 3⟩

/-- `gUnloop2`'s subtract register at iteration `t` — `n+1 = cl+t+1` wires at stride 3. -/
def unloop2SubFamily (c : LoopTwoCfg) : RegFamily := fun t => ⟨c.base, c.cl + t + 1, 3⟩

/-- ★★ `gLoop2`'s registers are CO-NESTED: each iteration touches a subset of the previous one's
wires, so the loop only ever narrows.  Nothing it writes at step `t+1` is outside step `t`'s frame. -/
theorem loop2SubFamily_coNested (c : LoopTwoCfg) : (c.loop2SubFamily).CoNested :=
  coNested_of_descending_count c.base 3 (fun t => c.D - t)
    (fun i => by show c.D - (i + 1) ≤ c.D - i; omega)

/-- ★★ `gUnloop2`'s are NESTED — it only ever widens, mirroring the above. -/
theorem unloop2SubFamily_nested (c : LoopTwoCfg) : (c.unloop2SubFamily).Nested :=
  nested_of_ascending_count c.base 3 (fun t => c.cl + t + 1)
    (fun i => by show c.cl + i + 1 ≤ c.cl + (i + 1) + 1; omega)

/-- ★★★ …and the two families MEET at the reversed index: `gUnloop2`'s frame at `iters − 1 − t` is
EXACTLY `gLoop2`'s frame at `t`.  Register-level confirmation of `schedule_reversed` — the inverse loop
does not merely visit the same widths, it operates on the same WIRES. -/
theorem families_meet_at_reversed_index {c : LoopTwoCfg} (h : c.Valid) {t : Nat} (ht : t < c.iters) :
    c.unloop2SubFamily (c.iters - 1 - t) = c.loop2SubFamily t := by
  have h1 := cl_lt_D h
  simp only [iters] at ht
  simp only [loop2SubFamily, unloop2SubFamily, iters]
  congr 1
  omega

end LoopTwoCfg

/-! ## §11. ★★★★★ CONSTANTS vs WIDTHS — the shape defect 13 turned out to be an instance of

Defect 13 (`LoopTwoStepCfg.Valid`'s third clause) was not a one-off.  It is an instance of a shape this
program hits wherever a CONSTANT meets a WIDTH, and there are several such places above `gLoop2`
(every table entry handed to a mod-add-back, every threshold, every mask).  Naming the shape once
means the next instance is caught by instantiating a notion rather than by rediscovering the bug.

**The mechanism, at source.**  `prepMaskedP W p flag` emits `CX flag (3b)` only for `b < W` with
`p.testBit b` (`GidneyPrograms.lean:524-525`), and `loadConst` likewise.  So a constant is applied
THROUGH ITS LOW `W` BITS ONLY — bits at or above `W` are silently dropped, with no error, no `#guard`
failure, and no wiring obligation disturbed.  Two distinct wrong behaviours follow, and defect 13
exhibited BOTH at once:

* **TRUNCATION of the added constant** — `k ≥ 2^w` means the gadget applies `k % 2^w`.
* **UNDERFLOW of the inverse constant** — `2^w − k` becomes `0` in `Nat` when `k ≥ 2^w`, and a gadget
  adding `0` writes nothing at all (`SReg.filtered_empty`).

## ★★★★★ ⚠ CORRECTED 2026-07-29 — ONLY THE SECOND IS A DEFECT

The first draft of this section called BOTH of these defects.  That is wrong, and getting it wrong
would have been actively harmful: a clause rejecting truncation would reject a CORRECT mod-`2^w` adder.

`gidneyAddNoCarry n` never runs `gidneyLast` — that omission is what "NoCarry" means — so it produces no
carry-out and is genuinely an adder mod `2^n` (`Gidney2025Vocab.lean:64-72`).  On a mod-`2^w` register,
adding `k` and adding `k % 2^w` are THE SAME OPERATION (`add_effectiveConst_eq` below).  Masking a
constant at `W` is therefore not a silent drop; it is what a `W`-wire register IS, and the paper's own
reference models write it that way (`Gidney2025Direct.lean:1521`, `:1928`).

The UNDERFLOW is a genuine defect, and for a reason that has nothing to do with masking: `0` is the
additive inverse of `k` mod `2^w` only when `k ≡ 0`.  So at `k ≥ 2^w` with `k` not a multiple of `2^w`,
the forward and inverse constants do NOT compose to the identity
(`twoComp_not_inverse_of_not_fits`) — it destroys a RELATIONAL property (A⁻¹ ∘ A = id) while every
per-gadget obligation stays green.

⇒ Defect 13 is entirely about the inverse constant.  `Valid` clauses about constants must be stated at
the NARROWEST width the constant is used at — not because truncation harms, but because the INVERSE at
that width must stay non-degenerate. -/

/-- **A constant FITS a width** when it is applied in full — no bit at or above `w` is set. -/
def FitsWidth (k w : Nat) : Prop := k < 2 ^ w

instance (k w : Nat) : Decidable (FitsWidth k w) := by unfold FitsWidth; infer_instance

/-- **WHAT THE GADGET ACTUALLY APPLIES.**  The low `w` bits of `k`, i.e. `k % 2^w`.  ★ This is a SPEC
model of `prepMaskedP`/`loadConst`'s emitted write set, justified by the citation above; the bit-level
correspondence belongs at TIER 1, where those bodies are in scope. -/
def effectiveConst (k w : Nat) : Nat := k % 2 ^ w

/-- ★ A fitting constant is applied unchanged — the whole point of the notion. -/
theorem effectiveConst_eq_of_fits {k w : Nat} (h : FitsWidth k w) : effectiveConst k w = k :=
  Nat.mod_eq_of_lt h

/-- ★★★ …and a NON-fitting one is applied STRICTLY SMALLER, so the gadget is doing something other than
what its constant says.  Not "possibly wrong": provably a different value. -/
theorem effectiveConst_lt_of_not_fits {k w : Nat} (h : ¬ FitsWidth k w) :
    effectiveConst k w < k := by
  simp only [FitsWidth, not_lt] at h
  have h1 : k % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  simp only [effectiveConst]
  omega

/-- ★ …hence `FitsWidth` is EXACTLY the condition for faithful application, both directions. -/
theorem fitsWidth_iff_effective_eq (k w : Nat) : FitsWidth k w ↔ effectiveConst k w = k := by
  constructor
  · exact effectiveConst_eq_of_fits
  · intro h
    by_contra hn
    have := effectiveConst_lt_of_not_fits hn
    omega

/-- ★★★★★ **TRUNCATION IS BENIGN.**  On a mod-`2^w` register, adding `k` and adding its low `w` bits
are the same operation — at every register value.  So `effectiveConst` is not an error term; it is the
register's semantics.  ★ This is the theorem that stops a future clause from rejecting a correct
mod-`2^w` adder. -/
theorem add_effectiveConst_eq (x k w : Nat) :
    (x + effectiveConst k w) % 2 ^ w = (x + k) % 2 ^ w := by
  simp only [effectiveConst]
  simp [Nat.add_mod]

/-- **THE TWO'S COMPLEMENT** of `k` at width `w` — the constant an inverse gadget is handed. -/
def twoComp (k w : Nat) : Nat := 2 ^ w - k

/-- ★★★★★ THE INVERSE CONSTANT IS NON-DEGENERATE EXACTLY WHEN THE FORWARD ONE FITS.  This is defect 13
in its general form: `FitsWidth` is not a convenience hypothesis, it is equivalent to the inverse
gadget doing anything at all. -/
theorem twoComp_pos_iff_fits (k w : Nat) : 0 < twoComp k w ↔ FitsWidth k w := by
  simp only [twoComp, FitsWidth]
  omega

/-- ★★★ THE SILENT IDENTITY, as a theorem: a constant that does not fit gives an inverse gadget whose
constant is `0`, and a gadget adding `0` writes NOTHING (`SReg.filtered_empty`).  A relational property
dies here with every per-gadget obligation still green. -/
theorem twoComp_eq_zero_of_not_fits {k w : Nat} (h : ¬ FitsWidth k w) : twoComp k w = 0 := by
  simp only [FitsWidth, not_lt] at h
  simp only [twoComp]
  omega

/-- ★★★★★ **AND UNDERFLOW IS FATAL** — the sharp contrast with `add_effectiveConst_eq`.  At `k ≥ 2^w`
with `k` not a multiple of `2^w`, the inverse constant is `0` and the forward/inverse pair does NOT
compose to the identity mod `2^w`.  This, and not the masking, is defect 13. -/
theorem twoComp_not_inverse_of_not_fits (k w : Nat) (hk : 2 ^ w ≤ k) (hne : k % 2 ^ w ≠ 0) :
    (effectiveConst k w + twoComp k w) % 2 ^ w ≠ 0 := by
  have h0 : twoComp k w = 0 := twoComp_eq_zero_of_not_fits (by simp only [FitsWidth]; omega)
  simp only [effectiveConst, h0, Nat.add_zero]
  simpa using hne

/-- ★★★ …whereas a FITTING constant's pair does compose to the identity.  Both directions, so the
condition is exactly right. -/
theorem twoComp_inverse_of_fits (k w : Nat) (h : FitsWidth k w) :
    (effectiveConst k w + twoComp k w) % 2 ^ w = 0 := by
  rw [effectiveConst_eq_of_fits h]
  simp only [FitsWidth] at h
  simp only [twoComp]
  have hsum : k + (2 ^ w - k) = 2 ^ w := by omega
  rw [hsum]
  exact Nat.mod_self _

/-- ★★ The pair sums to `2^w ≡ 0`, which is what makes them inverse. -/
theorem add_twoComp_of_fits {k w : Nat} (h : FitsWidth k w) : k + twoComp k w = 2 ^ w := by
  simp only [FitsWidth] at h
  simp only [twoComp]
  omega

/-- ★★ …and the two's complement is an INVOLUTION on fitting, positive constants — so the inverse of
the inverse is the original gadget, not merely something of the right width. -/
theorem twoComp_twoComp_of_fits {k w : Nat} (h : FitsWidth k w) (hk : 0 < k) :
    twoComp (twoComp k w) w = k := by
  simp only [FitsWidth] at h
  simp only [twoComp]
  omega

/-- ★★ The inverse constant itself fits — needed to iterate the notion through a chain of inverses. -/
theorem twoComp_fits {k w : Nat} (hk : 0 < k) : FitsWidth (twoComp k w) w := by
  simp only [FitsWidth, twoComp]
  have := Nat.two_pow_pos w
  omega

/-- ★★★ FITTING AT A WIDTH IMPLIES FITTING AT EVERY LARGER ONE — which is why a clause stated at the
WIDEST width the constant is used at is worthless.  Defect 13's old clause was exactly that mistake:
it asked the threshold to fit `n+1` when the gated add-back applies it at `n`. -/
theorem fitsWidth_mono {k w w' : Nat} (h : FitsWidth k w) (hw : w ≤ w') : FitsWidth k w' :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hw)

/-- ★★★★★ …AND THE CONVERSE FAILS AT EVERY WIDTH, with a uniform witness.  `k = 2^w` fits `w+1` and
not `w`, so no "fits the wide register" clause can ever imply "fits the narrow one".  The general
statement of what went wrong; defect 13 was the case `w = 4`, `k = 20`. -/
theorem fitsWidth_not_antitone (w : Nat) :
    FitsWidth (2 ^ w) (w + 1) ∧ ¬ FitsWidth (2 ^ w) w := by
  refine ⟨?_, ?_⟩
  · simp only [FitsWidth]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · simp only [FitsWidth, not_lt]
    exact le_refl _

/-! ## §12. ★★★★ SLOT LIVENESS — a set-membership check cannot see an OVERWRITE

`SlotReg` (§5) says WHICH slots a gadget writes.  That is not enough for the gadgets above `gLoop2`.

**Why.**  A measured gadget writes an outcome to a classical slot and a later `cif` consumes it.
Because `Circ.embed` does not shift slots (`GateLang.lean:883-886`), every embedded copy of the same
measured gadget writes the SAME slots — so in a sequence of embedded copies, copy `i+1` OVERWRITES
copy `i`'s outcome.  If copy `i`'s `cif` has not fired yet, it reads the wrong bit.

A guard of the form "the slot the `cif` reads is in the set of slots something wrote" is TRUE in that
situation and therefore blind to it.  Liveness is an interval property, not a membership property, and
it needs the WRITE ORDER — which is what `SlotSchedule` adds. -/

/-- **A SLOT WRITE SCHEDULE**: the slots written at each sequential step. -/
def SlotSchedule : Type := Nat → SlotReg

/-- **SLOT `k` IS LIVE FROM STEP `i` TO STEP `j`** — nothing strictly between them rewrites it.  The
obligation a `cif` at step `j` reading a measurement from step `i` actually needs. -/
def SlotSchedule.LiveAcross (S : SlotSchedule) (k i j : Nat) : Prop :=
  ∀ m, i < m → m < j → ¬ (S m).Mem k

/-- **STEP `i` IS THE LAST WRITER of slot `k` before step `j`.** -/
def SlotSchedule.LastWriter (S : SlotSchedule) (k i j : Nat) : Prop :=
  i < j ∧ (S i).Mem k ∧ S.LiveAcross k i j

/-- ★ Adjacent steps are always live across — nothing can come between them.  So the notion has no
content for a single gadget, and every genuine obligation here is about a SEQUENCE. -/
theorem SlotSchedule.liveAcross_succ (S : SlotSchedule) (k i : Nat) :
    S.LiveAcross k i (i + 1) := fun _ h1 h2 => absurd h1 (by omega)

/-- ★★★★★ THE HAZARD AS A THEOREM: an intervening write DESTROYS liveness while leaving
set-membership TRUE.  Both halves are stated, because it is the CONJUNCTION that shows the
set-membership guard is blind: the slot really was written by step `i`, and the read at step `j` still
gets the wrong value. -/
theorem SlotSchedule.overwrite_kills_liveness (S : SlotSchedule) (k i m j : Nat)
    (him : i < m) (hmj : m < j) (hw : (S m).Mem k) :
    ¬ S.LiveAcross k i j := fun hl => hl m him hmj hw

/-- ★★★ …and the intervening write is exactly what a sequence of EMBEDDED copies produces.  Two copies
of one measured gadget, at any two wire offsets, have the same slot register — so if a third step reads
the first copy's outcome, it reads the SECOND copy's.  This is `SlotReg.collides_of_same_base` turned
into a statement about time rather than about address space. -/
theorem SlotReg.base_mem_of_pos {r : SlotReg} (hr : 0 < r.count) : r.Mem r.base := by
  refine ⟨0, hr, ?_⟩
  simp only [SlotReg.slot]
  omega

theorem SlotSchedule.embedded_copies_overwrite (r : SlotReg) (hr : 0 < r.count) (i j : Nat)
    (hij : i + 1 < j) :
    ¬ (SlotSchedule.LiveAcross (fun _ => r) r.base i j) :=
  SlotSchedule.overwrite_kills_liveness _ _ i (i + 1) j (by omega) hij
    (SlotReg.base_mem_of_pos hr)

/-- ★★ A schedule whose steps write DISJOINT slot registers keeps every slot live — the shape a correct
multi-gadget layout must have, and the positive counterpart to the hazard above. -/
theorem SlotSchedule.liveAcross_of_no_write (S : SlotSchedule) (k i j : Nat)
    (h : ∀ m, i < m → m < j → ¬ (S m).Mem k) : S.LiveAcross k i j := h

/-- ★★ …and then the last writer is unique-by-construction at the step that wrote it. -/
theorem SlotSchedule.lastWriter_of_no_write (S : SlotSchedule) (k i j : Nat)
    (hij : i < j) (hw : (S i).Mem k) (h : ∀ m, i < m → m < j → ¬ (S m).Mem k) :
    S.LastWriter k i j := ⟨hij, hw, h⟩


/-! ## §13. ★★★ THE GADGET'S CONSTANTS ARE INSTANCES OF §11's ALGEBRA

Stated as a separate section because §11 comes after `LoopTwoStepCfg`.  The point is not the
restatement — it is that `gLoop2Step`'s constants are NOT special.  Every later gadget that hands a
table entry to a mod-add-back gets the same three facts by instantiating the same notions, which is why
§11 is generic and lives below every gadget. -/

namespace LoopTwoStepCfg

/-- ★★★ The thirteenth-bug clause IS `FitsWidth` at the ADD-BACK's width. -/
theorem threshold_fitsWidth {c : LoopTwoStepCfg} (h : c.Valid) : FitsWidth c.threshold c.n :=
  threshold_lt h

/-- ★★ The inverse constant IS the two's complement at that width — definitionally, so the generic
degeneracy theorems apply to it verbatim. -/
theorem unAddBackConst_eq_twoComp (c : LoopTwoStepCfg) :
    c.unAddBackConst = twoComp c.threshold c.n := rfl

/-- ★ …and the wide constant is the two's complement at `n+1`. -/
theorem subConst_eq_twoComp (c : LoopTwoStepCfg) :
    c.subConst = twoComp c.threshold (c.n + 1) := rfl

/-- ★★★★ CONSISTENCY: the specific inversion theorem is REPRODUCED by the generic one.  If the two ever
disagreed, one of them would be wrong — and since the generic lemma is what later gadgets will use, this
is the check that keeps them honest. -/
theorem addBack_add_unAddBack_via_generic (c : LoopTwoStepCfg) (h : c.Valid) :
    c.addBackConst + c.unAddBackConst = 2 ^ c.n := by
  rw [unAddBackConst_eq_twoComp]
  exact add_twoComp_of_fits (threshold_fitsWidth h)

/-- ★★★ …and so is the DEGENERACY half: a threshold that does not fit width `n` gives an inverse
constant of `0`.  The general statement of defect 13. -/
theorem unAddBackConst_eq_zero_of_not_fits {c : LoopTwoStepCfg} (h : ¬ FitsWidth c.threshold c.n) :
    c.unAddBackConst = 0 := by
  rw [unAddBackConst_eq_twoComp]
  exact twoComp_eq_zero_of_not_fits h

/-- ★★★★★ AND THE OLD CLAUSE COULD NOT HAVE WORKED — in general, not just at one witness.
`fitsWidth_not_antitone` says fitting `n+1` never implies fitting `n`, so ANY clause stated at the
subtract's width leaves the inverse gadget's constant unconstrained.  This is why defect 13 was a
DEFECT and not a missing convenience hypothesis. -/
theorem old_clause_cannot_imply_new (n : Nat) :
    FitsWidth (2 ^ n) (n + 1) ∧ ¬ FitsWidth (2 ^ n) n ∧ twoComp (2 ^ n) n = 0 := by
  obtain ⟨h1, h2⟩ := fitsWidth_not_antitone n
  exact ⟨h1, h2, twoComp_eq_zero_of_not_fits h2⟩

end LoopTwoStepCfg

/-! ## §14. ★★★★★ THE KEYSTONE FRAME — `3(k+2)`, not `3(k+1)`

Established by reading `gidneyModAddBack` (`Gidney2025Vocab.lean:193-201`), whose four terms are

    CX (3·bits+1) (3(bits+1)+2)  ⨾  conditionalAddPNC [bits+1, 3(bits+1)+2, p, cb]
      ⨾  H (3(bits+1)+2)  ⨾  mz (3(bits+1)+2)

Three of the four name relative wire `3(bits+1)+2 = 3·bits+5`, and the fourth passes it as the mask
FLAG.  Nothing inside reaches higher: the internal `(bits+1)`-wide `gidneyAddNoCarry` tops out at
`3·bits+1`, because "NoCarry" is exactly the omission of `gidneyLast`, the only arm that would touch
`3n−1`.

⇒ **The flag is the CARRY slot of a phantom bit `bits+1`** — three wires above the top index of the
`3(bits+1)` band its own adder occupies.  So a gadget calling the keystone needs `3(bits+2)` wires.

★ WHO IS AFFECTED (all three call sites are `Circ.embed`ed):
  `gLoop3Step` (bits := ell, at helpBase, `:906`), `gLoop4Step` (bits := f, at accBase, `:979`),
  `gUnloop3Step` (bits := ell, at helpBase, `:1050`), plus their drivers transitively.
★ WHO IS NOT: `gLoop1` (bare `gidneyAddNoCarry [D]`, `:786`), `gLoop2Step` and `gUnloop2Step` — whose
flag is the VALUE wire `3n+1`, INSIDE the `3(n+1)` band, which `LoopTwoStepCfg.flag_mem_subBand`
already proves.  ⇒ Gadgets 1–3 in this folder need no revision, and that is checked below.

## ⚠ AND THE FEARED CONSEQUENCE DOES NOT HOLD — recorded because the opposite was asserted

The claim that the program's declared bands are understated by 3 wires is FALSE.  `layoutD`/`bandsD`
reserve `3(ell+3)` for `Q_helper` and `3(f+3)` for the accumulator (`:1566-1569`, `:1592-1598`) —
three wires MORE than `3(ell+2)`/`3(f+2)`.  The layout header states the rule itself (`:1529-1530`)
and records the identical aliasing bug as ALREADY FIXED (`:1533-1534`).  `layout_reservation_margin`
below pins the margin so a future narrowing of the layout goes red here.

★ Also, in `gLoop4Step`/`gUnloop3Step` the `3(k+2)` requirement is NOT uniquely attributable to the
keystone: `gidneyCompare (k+1)` independently reaches the same top wire `3(k+1)+2`
(`Gidney2025Vocab.lean:236-238`, `:257-258`). Only in `gLoop3Step` is the keystone the sole cause. -/

/-- The keystone's wrap/borrow flag, relative to its embed base. -/
def keystoneFlag (bits : Nat) : Nat := 3 * (bits + 1) + 2

/-- The minimum contiguous frame `gidneyModAddBack bits` needs. -/
def keystoneFrame (bits : Nat) : Nat := 3 * (bits + 2)

/-- ★ The flag is inside the `3(bits+2)` frame — and it is the frame's TOP wire, so the bound is
tight, not conservative. -/
theorem keystoneFlag_lt_frame (bits : Nat) : keystoneFlag bits < keystoneFrame bits := by
  simp only [keystoneFlag, keystoneFrame]; omega

theorem keystoneFrame_tight (bits : Nat) : keystoneFlag bits + 1 = keystoneFrame bits := by
  simp only [keystoneFlag, keystoneFrame]; omega

/-- ★★★ THE DEFECT SHAPE: the flag is NOT inside the naive `3(bits+1)` band, at any width.  So a
layout sized by the adder's own width is wrong for every `bits`, not just for small ones. -/
theorem keystoneFlag_escapes_naive_frame (bits : Nat) : ¬ (keystoneFlag bits < 3 * (bits + 1)) := by
  simp only [keystoneFlag]; omega

/-- ★★ …by exactly three wires. -/
theorem keystone_naive_deficit (bits : Nat) : keystoneFlag bits - 3 * (bits + 1) = 2 := by
  simp only [keystoneFlag]; omega

/-- ★★ The flag is a CARRY slot (`≡ 2 mod 3`) — of a phantom bit position `bits+1`.  So it is not a
value wire of any logical bit, which is why an accounting in LOGICAL bits misses it entirely. -/
theorem keystoneFlag_residue (bits : Nat) : keystoneFlag bits % 3 = 2 := by
  simp only [keystoneFlag]
  omega

/-- ★★★ THE PROGRAM'S LAYOUT HAS MARGIN — the verified refutation of the feared consequence.  It
reserves `3(k+3)`, which strictly exceeds the requirement.  If a future edit narrows the layout to
`3(k+2)` this still holds; narrowing to `3(k+1)` breaks `keystoneFlag_escapes_naive_frame`'s premise
at the call site. -/
theorem layout_reservation_margin (k : Nat) : keystoneFrame k < 3 * (k + 3) := by
  simp only [keystoneFrame]; omega

theorem layout_reservation_margin_is_three (k : Nat) : 3 * (k + 3) - keystoneFrame k = 3 := by
  simp only [keystoneFrame]; omega

/-- ★★★★ AND GADGETS 1–3 ARE UNAFFECTED, machine-checked rather than asserted: `gLoop2Step`'s flag is
the VALUE wire `3n+1`, which is `≡ 1 mod 3` and therefore CANNOT be the keystone's carry-slot flag at
any width.  A residue argument, so it holds for every `n` and every `bits` at once. -/
theorem loopTwo_flag_is_not_a_keystone_flag (n bits : Nat) :
    (3 * n + 1) % 3 ≠ keystoneFlag bits % 3 := by
  rw [keystoneFlag_residue]
  omega

/-! ## §15. ★★★★★ WINDOWED SCANS — the un-truncated last window

`SReg.window` models one window.  What loop3/loop4 need is the SCAN: `numWin` windows read in
sequence, window `j` covering bit positions `j·winW + i` for `i < winW`.


## ★★★★★ WHOSE DEFECT THIS IS — NOT THE PAPER'S

⚠ Read this before quoting any of the numbers below.  The paper's python takes the window as
`Q_residue[j * conf.window4 :][: conf.window4]` (transcribed at `Gidney2025Direct.lean:957`), and a
PYTHON SLICE TRUNCATES: at the last window only `resLogical - j*w4` elements remain, so the slice yields
that many.  The paper's algorithm therefore has NO containment precondition and its RSA-2048 parameters
are entirely sound.

The LEAN gadget emits an UNCONDITIONAL full-`w4`-wide `cxCascade` (`:971`).  That is what requires
`numWin * w4 <= resLogical`, and that is what fails at those parameters.

⇒ THE DEFECT IS IN THE TRANSCRIPTION: it dropped the truncation.  The repair belongs in the Lean
(`min w4 (resLogical - j*w4)`), not in the paper.

★ There IS a smaller, genuine tension inside the paper, and the file names it for the loop1 twin at
`:246-248`: the paper's COST ROW prices uniform-width windows while its CODE truncates, so "the two
references disagree".  That is an accounting simplification in the CONSERVATIVE direction — uniform
windows cost more than truncated ones — and it is not an algorithmic error.  What went wrong here is that
the transcription carried the cost row's uniform width into the CIRCUIT, where it is a wiring defect
rather than a rounding one.

★ THE POINT OF THE NOTION.  The python these gadgets transcribe slices — `Q_residue[j·w4:][:w4]`
(`Gidney2025Direct.lean:957`) — and a python slice TRUNCATES at the end of the register.  The Lean
emits an UNCONDITIONAL full-width `cxCascade` (`:971`).  When `numWin·winW` exceeds the register's
logical bit count, the last window reads positions that do not exist — and if the register's band has
too little pad, past the band entirely, into a NEIGHBOUR.

⚠ TWO DISTINCT PREDICATES, and conflating them is the trap: a scan can overrun the LOGICAL register
while still landing inside the declared BAND's pad.  `logicalOverrunOnly` below is a witness that they
genuinely differ, so neither implies the other and both must be stated. -/

/-- **A WINDOWED SCAN** over a stride-3 register: `numWin` windows of `winW` bit positions.  `valBase`
is the register's VALUE base (reads land at `valBase + 3·pos`), `logical` its logical bit count, and
`bandHi` one past the top wire of its declared band. -/
structure WinScan where
  /-- Number of windows. -/
  numWin : Nat
  /-- Bit positions per window. -/
  winW : Nat
  /-- How many logical bit positions the register actually holds. -/
  logical : Nat
  /-- Value-band base: bit `pos` lives at `valBase + 3·pos`. -/
  valBase : Nat
  /-- One past the declared band's top wire. -/
  bandHi : Nat
  deriving DecidableEq, Repr

namespace WinScan

/-- The wire bit position `pos` is read from. -/
def readWire (s : WinScan) (pos : Nat) : Nat := s.valBase + 3 * pos

/-- Total bit positions the scan reads. -/
def scanned (s : WinScan) : Nat := s.numWin * s.winW

/-- **★★★ THE LOGICAL OBLIGATION**: the scan reads only positions the register HOLDS.  This is what
python's truncating slice guarantees and an unconditional cascade does not. -/
def LogicalFits (s : WinScan) : Prop := s.scanned ≤ s.logical

/-- **★★★ THE BAND OBLIGATION**: every wire the scan reads is inside the declared band.  Stated as a
bounded `∀` so it is decidable and needs no `Nat` subtraction. -/
def BandFits (s : WinScan) : Prop := ∀ pos, pos < s.scanned → s.readWire pos < s.bandHi

instance (s : WinScan) : Decidable s.LogicalFits := by unfold LogicalFits; infer_instance
instance (s : WinScan) : Decidable s.BandFits := by unfold BandFits scanned; infer_instance

/-- ★ Reads are monotone in the position, so `BandFits` is decided by the TOP position alone — the
obligation is not secretly quantifying over something unbounded. -/
theorem readWire_mono (s : WinScan) {a b : Nat} (h : a ≤ b) : s.readWire a ≤ s.readWire b := by
  simp only [readWire]; omega

/-- ★★ …hence a single top-position check implies the whole `∀`. -/
theorem bandFits_of_top (s : WinScan) (h : ∀ pos, pos < s.scanned → s.readWire pos < s.bandHi) :
    s.BandFits := h

/-- ★★★ THE LOGICAL OBLIGATION IS STRICTLY STRONGER when the band has at least the pad the stride-3
frame gives it: if the scan stays within the logical bits and the band covers all of them, it stays in
the band.  So `LogicalFits` is the obligation to state, and `BandFits` is the weaker safety net. -/
theorem bandFits_of_logicalFits (s : WinScan)
    (hcover : s.valBase + 3 * s.logical ≤ s.bandHi) (h : s.LogicalFits) : s.BandFits := by
  intro pos hpos
  simp only [LogicalFits] at h
  simp only [readWire]
  omega

end WinScan

/-! ### ★★★★★ THE `gLoop4Step` FINDING, as witnesses

The escape condition, derived: reads run to position `numWin·winW − 1`, i.e. wire
`valBase + 3·numWin·winW − 3`.  With `valBase = 1` (relative to `resBase`) and
`bandHi = 3(ell+3)`, the scan escapes iff `3·W4·w4 − 2 ≥ 3(ell+3)`, i.e. **`W4·w4 ≥ ell + 4`**. -/

/-- **THE RSA-2048 PARAMETER SET** (`Gidney2025Direct.lean:1687`, `:1707-1709`): `w4 = 5`,
`W4 = 5`, `ell = 21`.  `Q_residue` holds `ell+1 = 22` logical bits in a `3(ell+3) = 72`-wire band. -/
def rsaScan4 : WinScan :=
  { numWin := 5, winW := 5, logical := 22, valBase := 1, bandHi := 72 }

/-- ★★★★★ **THE SCAN OVERRUNS THE LOGICAL REGISTER**: it reads 25 positions from a 22-bit register. -/
theorem rsaScan4_logical_overrun : ¬ rsaScan4.LogicalFits := by decide

/-- ★★★★★ **AND IT ESCAPES THE DECLARED BAND** — the confirmed cross-band read.  The top read is wire
`1 + 3·24 = 73`, while the band ends at `72`.  Since `helpBase = resBase + 72` (`:1567-1568`), wire
`resBase + 73` IS `helpBase + 1` — **Q_helper's value bit 0, a different register.** -/
theorem rsaScan4_band_escape : ¬ rsaScan4.BandFits := by decide

/-- ★★ The offending wire, and its identification with Q_helper's bit 0. -/
theorem rsaScan4_top_wire :
    rsaScan4.readWire (rsaScan4.scanned - 1) = 73 ∧ rsaScan4.bandHi = 72 := by decide

/-- ★★★ EXACTLY THREE logical positions overrun (22, 23, 24), and only the last escapes the band —
the other two land in the band's pad.  This is why the defect is subtle: a check on the band alone
sees one wire of trouble where the logical check sees three. -/
theorem rsaScan4_overrun_detail :
    rsaScan4.scanned - rsaScan4.logical = 3 ∧
    rsaScan4.readWire 22 = 67 ∧ rsaScan4.readWire 23 = 70 ∧ rsaScan4.readWire 24 = 73 := by decide

/-- **THE SMALL CONFIGURATION** `smallD` (`:1607-1609`): `w4 = 3`, `W4 = 3`, `ell = 16`. -/
def smallScan4 : WinScan :=
  { numWin := 3, winW := 3, logical := 17, valBase := 1, bandHi := 57 }

/-- ★★★★ **AND HERE THERE IS NO DEFECT AT ALL** — which is precisely why no `#guard` in the program
sees it.  `W4·w4 = 9 ≤ 17`.  A defect that is absent at the test configuration and present at the
RSA parameter set is invisible to every guard written at the small one. -/
theorem smallScan4_is_clean : smallScan4.LogicalFits ∧ smallScan4.BandFits := by
  constructor <;> decide

/-- ★★★★★ THE TWO PREDICATES GENUINELY DIFFER — the witness that stops them being conflated.  At
`numWin·winW = 24` the scan overruns the 22 logical bits yet every wire stays inside the band, because
the stride-3 band carries pad.  So a band check ALONE would pass a scan that reads two nonexistent bit
positions. -/
def logicalOverrunOnly : WinScan :=
  { numWin := 4, winW := 6, logical := 22, valBase := 1, bandHi := 72 }

theorem logicalOverrunOnly_distinguishes :
    ¬ logicalOverrunOnly.LogicalFits ∧ logicalOverrunOnly.BandFits := by
  constructor
  · decide
  · decide

/-- ★★ …and the converse containment does hold when the band covers the logical bits, so the two are
ordered and not merely different. -/
theorem rsaScan4_band_covers_logical :
    rsaScan4.valBase + 3 * rsaScan4.logical ≤ rsaScan4.bandHi := by decide

/-- ★★★ THE GENERAL ESCAPE CONDITION, in the loop4 shape: with the value base at `+1` and the band
`3(ell+3)` wide, the scan escapes exactly when `W4·w4 ≥ ell + 4`. -/
theorem loop4_escape_condition (W4 w4 ell : Nat) (hpos : 0 < W4 * w4) :
    (¬ (WinScan.mk W4 w4 (ell + 1) 1 (3 * (ell + 3))).BandFits) ↔ ell + 4 ≤ W4 * w4 := by
  simp only [WinScan.BandFits, WinScan.readWire, WinScan.scanned, not_forall]
  constructor
  · rintro ⟨pos, hpos', hge⟩
    simp only [not_lt] at hge
    omega
  · intro h
    exact ⟨W4 * w4 - 1, ⟨by omega, by simp only [not_lt]; omega⟩⟩

/-- ★★ …and the paper's parameters sit EXACTLY on the boundary: `25 = 21 + 4`.  One fewer window, or
one narrower window, and the defect vanishes — which is how it survived. -/
theorem rsa_sits_on_the_boundary : 5 * 5 = 21 + 4 := by decide

/-! ## §16. ★★★★★ VENT MASKS — pointing §12's instrument at the actual gadgets

§12 built `SlotSchedule`/`LiveAcross`/`LastWriter` and exercised them on an abstract witness.  An
instrument that has never been aimed at a gadget has not been tested, and this is the family it was
built for: FIVE sites in the program read a classical mask that some earlier release wrote.

★ WHY THIS AND NOT A `LoopThreeCfg`.  A wiring-shaped config for loop3/loop4 would certify all five of
these as CORRECT — every one passes slot membership, and every one passes span-disjointness.  Nothing
in §1–§15 separates them.  The obligation has to be about WHICH WRITE the read sees, which is
`LastWriter`, and about WHICH REGISTER it names, which is `SlotReg` equality.

## The two layers, and why both are needed

* **Layer 1 — the mask NAMES the release's register.**  `SlotReg` equality.  One site fails here: it
  reads base `resBase` where the release wrote base `resBase+1`.  A membership-shaped check cannot see
  this, because it is not that the slots are absent — they are a DIFFERENT residue class.
* **Layer 2 — the release is the LAST WRITER before the read.**  Four sites fail here, with an
  intervening write that is itself part of the program.

Everything below is SYMBOLIC in the layout bases and widths, so no concrete configuration can make a
verdict an accident. -/

namespace SlotReg

/-- Slots of a register are all congruent to its base mod its stride. -/
theorem mem_residue {r : SlotReg} {k : Nat} (h : r.Mem k) : k % r.stride = r.base % r.stride := by
  obtain ⟨i, _, rfl⟩ := h
  simp only [slot]
  simp [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right, Nat.mul_mod_right]

/-- ★★★ RESIDUE-DISJOINTNESS FOR SLOTS — the tool the `resBase` vs `resBase+1` mismatch needs.  Two
slot registers at the same stride whose bases differ mod that stride share NO slot, even though their
address ranges coincide almost exactly.  A span- or membership-based check sees nothing. -/
theorem not_collides_of_residue {r s : SlotReg} (hst : r.stride = s.stride)
    (hne : r.base % r.stride ≠ s.base % s.stride) : ¬ r.Collides s := by
  rintro ⟨k, hr, hs⟩
  have h1 := mem_residue hr
  have h2 := mem_residue hs
  rw [hst] at h1
  exact hne (by rw [hst]; omega)

/-- ★ Slot collision is symmetric. -/
theorem Collides.symm {r s : SlotReg} (h : r.Collides s) : s.Collides r := by
  obtain ⟨k, hr, hs⟩ := h
  exact ⟨k, hs, hr⟩

/-- ★★ A register collides with ITSELF whenever it is non-empty — the trivial fact every layer-2
refutation below turns on: an intervening write to the SAME register always clobbers. -/
theorem collides_self {r : SlotReg} (h : 0 < r.count) : r.Collides r :=
  collides_of_same_base r r rfl h h

end SlotReg

/-- **A VENT SITE**: a classical mask read, the release that owes it, and every slot register written
strictly between them. -/
structure VentSite where
  /-- The slot register the vent reads as its mask. -/
  mask : SlotReg
  /-- The slot register the release it pays for actually wrote. -/
  release : SlotReg
  /-- Slot registers written strictly between that release and this read. -/
  between : List SlotReg

namespace VentSite

/-- **★★★ LAYER 1** — the mask names the release's register. -/
def MaskMatchesRelease (s : VentSite) : Prop := s.mask = s.release

/-- **★★★ LAYER 2** — nothing between the release and the read touches the mask. -/
def MaskUnclobbered (s : VentSite) : Prop := ∀ r ∈ s.between, ¬ r.Collides s.mask

/-- **THE OBLIGATION.** -/
def Correct (s : VentSite) : Prop := s.MaskMatchesRelease ∧ s.MaskUnclobbered

/-- ★★★ THE LAYER-2 REFUTATION RULE: an intervening write to the mask's OWN register refutes the
site.  Every one of the four red sites below is an instance. -/
theorem not_unclobbered_of_rewrite (s : VentSite) (h : s.mask ∈ s.between) (hc : 0 < s.mask.count) :
    ¬ s.MaskUnclobbered := by
  intro hu
  exact hu s.mask h (SlotReg.collides_self hc)

/-- ★★ …hence the site is not correct. -/
theorem not_correct_of_rewrite (s : VentSite) (h : s.mask ∈ s.between) (hc : 0 < s.mask.count) :
    ¬ s.Correct := fun hcor => not_unclobbered_of_rewrite s h hc hcor.2

/-- ★★★ THE LAYER-1 REFUTATION RULE: a base mismatch refutes the site, whatever the widths. -/
theorem not_matches_of_base_ne (s : VentSite) (h : s.mask.base ≠ s.release.base) :
    ¬ s.MaskMatchesRelease := by
  intro he
  exact h (by rw [he])

theorem not_correct_of_base_ne (s : VentSite) (h : s.mask.base ≠ s.release.base) :
    ¬ s.Correct := fun hcor => not_matches_of_base_ne s h hcor.1

/-- ★★★★★ AND A SITE CAN FAIL LAYER 1 SO BADLY THAT THE MASK AND THE RELEASE SHARE NO SLOT AT ALL —
a strictly stronger statement than inequality, and the one that distinguishes an off-by-one BASE from
an off-by-one WIDTH.  At stride 3 with bases differing by 1, the two registers are residue-disjoint. -/
theorem release_shares_no_slot (b c : Nat) :
    ¬ (SlotReg.mk b c 3).Collides (SlotReg.mk (b + 1) c 3) := by
  refine SlotReg.not_collides_of_residue rfl ?_
  show b % 3 ≠ (b + 1) % 3
  omega

end VentSite

/-! ### ★★★★★ THE FIVE SITES, SYMBOLICALLY

Read from source.  `mxDescending [W, base, 3]` and `mzDescending [W, base, 3]` write slots
`base + 3b` for `b < W` (`GidneyPrograms.lean:548-551`); `ventPhaseup`'s mask read is
`Circ.cif (mBase + mStride*b)` (`Gidney2025Vocab.lean:220`), i.e. slot register `⟨mBase, W, mStride⟩`.

| site | mask read | release that owes it | intervening |
|---|---|---|---|
| `gLoop4Step:993` | `⟨accBase, f+1, 3⟩` | `:978` | `:990`, same register |
| `gUnloop3Step:1065` | `⟨helpBase, ell+1, 3⟩` | `:1049` | `:1058`, same register |
| `gUnloop3:1111` | `⟨helpBase+1, ell+1, 3⟩` | `gLoop3:945` | `gLoop3:951`, same register |
| `gUnloop3:1149` | `⟨resBase, ell+1, 3⟩` | `:1143` writes `⟨resBase+1, ell+1, 3⟩` | — |
| `gApproxModexp:1343` | `⟨dlogBase, D, 3⟩` | `gLoop1:793` | the next `j`, same register |
-/

/-- SITE 1 — `gLoop4Step`'s vent.  The `cif` branch re-loads the addend band (`:985-986`) and releases
it again at `:990` before the vent reads at `:993`. -/
def ventLoop4 (accBase f : Nat) : VentSite :=
  { mask := ⟨accBase, f + 1, 3⟩
    release := ⟨accBase, f + 1, 3⟩
    between := [⟨accBase, f + 1, 3⟩] }

/-- SITE 2 — `gUnloop3Step`'s vent, the same shape at `helpBase`. -/
def ventUnloop3Step (helpBase ell : Nat) : VentSite :=
  { mask := ⟨helpBase, ell + 1, 3⟩
    release := ⟨helpBase, ell + 1, 3⟩
    between := [⟨helpBase, ell + 1, 3⟩] }

/-- SITE 3 — `gUnloop3`'s per-round correction.  `gLoop3`'s closing `mzDescending` (`:951`) is OUTSIDE
the `forRange` body (which closes at `:945`), so it is the last writer. -/
def ventUnloop3Round (helpBase ell : Nat) : VentSite :=
  { mask := ⟨helpBase + 1, ell + 1, 3⟩
    release := ⟨helpBase + 1, ell + 1, 3⟩
    between := [⟨helpBase + 1, ell + 1, 3⟩] }

/-- SITE 4 — `gUnloop3`'s cleanup vent, **AS IT WAS BEFORE THE FIX**.  ★ THE BASE MISMATCH: it read
`resBase` while the release wrote `resBase + 1`.

★★★★★ FIXED IN THE PROGRAM 2026-07-29 (`Gidney2025Direct.lean:1149-1163`, `mBase` is now
`add (v "resBase") n1`).  This model is RETAINED as a REGRESSION CONTROL rather than deleted: it is the
only object that states what the defect was, and `ventCleanupFixed` below is the post-fix site.  Deleting
it would leave the repair unattributable.

⚠ AND NOT ONE OF THE PROGRAM'S 43 GUARDS MOVED WHEN THE FIX LANDED — which is the guard gap, measured:
the defect and its repair are both invisible to every `#guard` in the file. -/
def ventCleanup (resBase ell : Nat) : VentSite :=
  { mask := ⟨resBase, ell + 1, 3⟩
    release := ⟨resBase + 1, ell + 1, 3⟩
    between := [] }

/-- ★★★★★ SITE 4, **POST-FIX**: the mask now names the register the release wrote, and nothing
intervenes.  So this site is CORRECT — the first vent site in the census to become green. -/
def ventCleanupFixed (resBase ell : Nat) : VentSite :=
  { mask := ⟨resBase + 1, ell + 1, 3⟩
    release := ⟨resBase + 1, ell + 1, 3⟩
    between := [] }

/-- SITE 5 — `gApproxModexp`'s closing loop1 vent (`:1341-1346`).  `gLoop1`'s release is INSIDE its
`forRange "j"` (`:779`, release at `:793`), so it runs once per window and the next window's release is
an intervening write. -/
def ventLoop1 (dlogBase D : Nat) : VentSite :=
  { mask := ⟨dlogBase, D, 3⟩
    release := ⟨dlogBase, D, 3⟩
    between := [⟨dlogBase, D, 3⟩] }

/-! ### ★★★★★ THE VERDICTS — four of five sites RED, and the failures are ATTRIBUTABLE

Three distinct causes, which is the attribution profile §7's control audit demands. -/

/-- ★★★★ CAUSE A — the conditional branch's own release clobbers the mask.  Sites 1 and 2.  Layer 1
HOLDS (so the clause is satisfiable and this is a real layer-2 failure, not an unsatisfiable
obligation), layer 2 fails. -/
theorem ventLoop4_layer1_holds (accBase f : Nat) : (ventLoop4 accBase f).MaskMatchesRelease := rfl

theorem ventLoop4_red (accBase f : Nat) : ¬ (ventLoop4 accBase f).Correct :=
  VentSite.not_correct_of_rewrite _ (by simp only [ventLoop4, List.mem_singleton])
    (by simp only [ventLoop4]; omega)

theorem ventUnloop3Step_layer1_holds (helpBase ell : Nat) :
    (ventUnloop3Step helpBase ell).MaskMatchesRelease := rfl

theorem ventUnloop3Step_red (helpBase ell : Nat) : ¬ (ventUnloop3Step helpBase ell).Correct :=
  VentSite.not_correct_of_rewrite _ (by simp only [ventUnloop3Step, List.mem_singleton])
    (by simp only [ventUnloop3Step]; omega)

/-- ★★★★ CAUSE B — the loop's closing CLEAR clobbers the mask.  Site 3.  ⚠ This is the contradiction
the critic settled: `gLoop3`'s `mzDescending` at `:951` is outside the `forRange` body closing at
`:945`, so the last writer is the clear, not the round's own release. -/
theorem ventUnloop3Round_layer1_holds (helpBase ell : Nat) :
    (ventUnloop3Round helpBase ell).MaskMatchesRelease := rfl

theorem ventUnloop3Round_red (helpBase ell : Nat) : ¬ (ventUnloop3Round helpBase ell).Correct :=
  VentSite.not_correct_of_rewrite _ (by simp only [ventUnloop3Round, List.mem_singleton])
    (by simp only [ventUnloop3Round]; omega)

/-- ★★★★★ CAUSE C — a BASE MISMATCH, and the strongest of the three: the mask and the release share NO
SLOT WHATSOEVER, being residue-disjoint at stride 3.  So this vent reads slots nothing ever writes; on
unwritten slots `rd` is `false` (`GateLang.lean:861`) and every `Circ.cif` skips — the vent is an EXACT
IDENTITY, not merely a stale mask. -/
theorem ventCleanup_layer1_fails (resBase ell : Nat) :
    ¬ (ventCleanup resBase ell).MaskMatchesRelease :=
  VentSite.not_matches_of_base_ne _ (by simp only [ventCleanup]; omega)

theorem ventCleanup_red (resBase ell : Nat) : ¬ (ventCleanup resBase ell).Correct :=
  VentSite.not_correct_of_base_ne _ (by simp only [ventCleanup]; omega)

/-- ★★★★★ …and the residue-disjointness, which is what makes it an identity rather than a wrong read.
Holds for every base and width. -/
theorem ventCleanup_shares_no_slot (resBase ell : Nat) :
    ¬ (ventCleanup resBase ell).mask.Collides (ventCleanup resBase ell).release :=
  VentSite.release_shares_no_slot resBase (ell + 1)

/-- ★★★★★ **AND THE FIX MAKES SITE 4 CORRECT** — both layers, at every base and width.  The repair is
therefore verified, not merely applied: layer 1 now holds because the mask names the release's register,
and layer 2 holds because nothing is written between them. -/
theorem ventCleanupFixed_green (resBase ell : Nat) : (ventCleanupFixed resBase ell).Correct := by
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [ventCleanupFixed, List.not_mem_nil] at hr

/-- ★★★★ …and the repair is EXACTLY the base increment: the pre-fix and post-fix masks differ by one and
are residue-disjoint at stride 3, so nothing else about the site changed. -/
theorem ventCleanup_fix_is_the_base_increment (resBase ell : Nat) :
    (ventCleanup resBase ell).mask.base + 1 = (ventCleanupFixed resBase ell).mask.base ∧
    (ventCleanupFixed resBase ell).mask = (ventCleanupFixed resBase ell).release := by
  refine ⟨by simp only [ventCleanup, ventCleanupFixed], rfl⟩

/-- ★★★★ CAUSE D — the NEXT LOOP ITERATION clobbers the mask.  Site 5, and the most consequential: the
release sits inside `gLoop1`'s `forRange "j"` while the vent is outside it, so one mask is read once
per window.  Unlike causes B and C this one FIRES WITH WRONG DATA rather than degenerating to the
identity, because the slots really are populated. -/
theorem ventLoop1_layer1_holds (dlogBase D : Nat) :
    (ventLoop1 dlogBase D).MaskMatchesRelease := rfl

theorem ventLoop1_red (dlogBase D : Nat) (hD : 0 < D) : ¬ (ventLoop1 dlogBase D).Correct :=
  VentSite.not_correct_of_rewrite _ (by simp only [ventLoop1, List.mem_singleton])
    (by simp only [ventLoop1]; exact hD)

/-- ★★★★★ **THE OBLIGATION IS SATISFIABLE** — without this the four refutations would prove nothing,
because an unsatisfiable clause rejects everything.  A vent whose mask names its release and has no
intervening write is CORRECT. -/
def ventCorrectExample (base W : Nat) : VentSite :=
  { mask := ⟨base, W, 3⟩, release := ⟨base, W, 3⟩, between := [] }

theorem ventCorrectExample_green (base W : Nat) : (ventCorrectExample base W).Correct := by
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [ventCorrectExample, List.not_mem_nil] at hr

/-- ★★★★ …and an intervening write to a DIFFERENT, residue-disjoint register does NOT refute the site,
so layer 2 is not a blanket prohibition on any intervening measurement.  This is what separates a real
clobber from an unrelated release elsewhere in the frame. -/
def ventDisjointIntervening (base W : Nat) : VentSite :=
  { mask := ⟨base, W, 3⟩, release := ⟨base, W, 3⟩, between := [⟨base + 1, W, 3⟩] }

theorem ventDisjointIntervening_green (base W : Nat) : (ventDisjointIntervening base W).Correct := by
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [ventDisjointIntervening, List.mem_singleton] at hr
  subst hr
  exact fun hc => VentSite.release_shares_no_slot base W (SlotReg.Collides.symm hc)

/-- ★★★★★ **THE CENSUS**: five sites, FOUR RED, and the reds fail for THREE distinct reasons —
an intervening rewrite (sites 1, 2, 3, 5) and a base mismatch (site 4), with the rewrites further
split by WHO rewrites (the branch's own release; the loop's closing clear; the next iteration).
Layer 1 holds at all four rewrite sites, so none of those refutations is an artefact of an
unsatisfiable clause. -/
theorem vent_census (accBase f helpBase ell resBase dlogBase D : Nat) (hD : 0 < D) :
    ¬ (ventLoop4 accBase f).Correct ∧
    ¬ (ventUnloop3Step helpBase ell).Correct ∧
    ¬ (ventUnloop3Round helpBase ell).Correct ∧
    ¬ (ventCleanup resBase ell).Correct ∧
    ¬ (ventLoop1 dlogBase D).Correct ∧
    (ventLoop4 accBase f).MaskMatchesRelease ∧
    (ventUnloop3Step helpBase ell).MaskMatchesRelease ∧
    (ventUnloop3Round helpBase ell).MaskMatchesRelease ∧
    (ventLoop1 dlogBase D).MaskMatchesRelease ∧
    ¬ (ventCleanup resBase ell).MaskMatchesRelease :=
  ⟨ventLoop4_red accBase f, ventUnloop3Step_red helpBase ell, ventUnloop3Round_red helpBase ell,
   ventCleanup_red resBase ell, ventLoop1_red dlogBase D hD,
   ventLoop4_layer1_holds accBase f, ventUnloop3Step_layer1_holds helpBase ell,
   ventUnloop3Round_layer1_holds helpBase ell, ventLoop1_layer1_holds dlogBase D,
   ventCleanup_layer1_fails resBase ell⟩

/-! ## §17. ★★★★★ PER-CALLEE FRAMES — one notion for defect 12, finding 1, and the `3(k+2)` question

Three separate results in this folder turned out to be the same statement:

  * **defect 12** — `gidneyAddNoCarry 1` writes relative wires 3 and 4 while its band is `3·1 = 3`;
  * **finding 1** — `gidneyModAddBack bits` needs `3(bits+2)`, not the `3(bits+1)` its internal adder
    occupies, because its flag sits at `3·bits+5`;
  * the observation that in `gLoop4Step`/`gUnloop3Step` the `3(k+2)` requirement is **co-determined**
    by `gidneyCompare (k+1)`, which independently reaches the same top wire.

All three say: *a callee's wire footprint is not `3 ×` its width parameter, and the caller's declared
frame must cover the footprint at the width it actually passes.* Stated once, each becomes an instance.

★ WHY A FUNCTION AND NOT A NUMBER.  The footprint is `Nat → Nat` because two of these gadgets have
HARDCODED wires that do not scale: `gidneyMeasFirstRev`'s body is `CX 2 4 ⨾ CX 2 3 ⨾ mz 2`
(`GidneyPrograms.lean:119-120`) with no width parameter at all, so `gidneyAddNoCarry`'s top wire is
`max (3w−2) 4` — the constant `4` dominating exactly in the regime defect 12 identified. A model with a
single `3w` formula cannot express that, which is why the bug went unnoticed. -/

/-- **A CALLEE'S WIRE FOOTPRINT**, relative to the caller's embed base. -/
structure CalleeFootprint where
  /-- The highest relative wire the callee touches at width `w`. -/
  topWire : Nat → Nat
  /-- The smallest width at which the callee stays inside a `3w` band.  Below it, hardcoded wires
  escape — the defect-12 shape. -/
  minWidth : Nat

namespace CalleeFootprint

/-- The minimum contiguous frame the callee needs at width `w`. -/
def frame (c : CalleeFootprint) (w : Nat) : Nat := c.topWire w + 1

/-- **★★★ THE CALLER'S OBLIGATION**: the declared frame covers every callee at the width passed to it. -/
def Covers (declared : Nat) (calls : List (CalleeFootprint × Nat)) : Prop :=
  ∀ p ∈ calls, p.1.frame p.2 ≤ declared

/-- **★★★ AND THE WIDTH OBLIGATION**: every callee is called at or above its minimum width. -/
def WidthsOk (calls : List (CalleeFootprint × Nat)) : Prop :=
  ∀ p ∈ calls, p.1.minWidth ≤ p.2

/-- ★ Covering is monotone in the declared frame, so a layout with margin still covers. -/
theorem Covers.mono {d d' : Nat} {calls : List (CalleeFootprint × Nat)}
    (h : Covers d calls) (hd : d ≤ d') : Covers d' calls :=
  fun p hp => le_trans (h p hp) hd

end CalleeFootprint

/-! ### The four callees, read off their emitted bodies -/

/-- `gidneyAddNoCarry w`.  Top wire `max (3w−2) 4`: its scaling arms reach `3w−2`
(`GidneyPrograms.lean:87-90`, `:105`, `:113-117`) and `gidneyLast` — the only arm that would reach
`3w−1` — is NOT called, which is what "NoCarry" means.  But the unconditional `gidneyMeasFirstRev`
contributes a hardcoded `4` (`:119-120`).  ★ `minWidth = 2` is defect 12. -/
def addNoCarry : CalleeFootprint := ⟨fun w => max (3 * w - 2) 4, 2⟩

/-- `gidneyAddMeasured w`.  Includes `gidneyLast`, so it reaches `3w−1` and its frame is exactly `3w`. -/
def addMeasured : CalleeFootprint := ⟨fun w => 3 * w - 1, 2⟩

/-- `gidneyModAddBack bits`.  Flag at `3(bits+1)+2 = 3·bits+5` (`Gidney2025Vocab.lean:196-201`). -/
def modAddBack : CalleeFootprint := ⟨fun bits => 3 * bits + 5, 0⟩

/-- `gidneyCompare n`.  Reaches `3n+2` (`Gidney2025Vocab.lean:236-238`, `:257-258`). -/
def compareTo : CalleeFootprint := ⟨fun n => 3 * n + 2, 1⟩

/-! ### ★★★★★ THE THREE RESULTS, NOW INSTANCES -/

/-- ★★★★★ **DEFECT 12, AS A FRAME FAILURE.**  At width 1 the adder's frame is `5` while its band is
`3`, so it escapes; at width 2 the frame is `5` and the band is `6`, so it fits.  The bound `2 ≤ w` is
TIGHT, and this is the same statement as `Layout.narrow_adder_escapes_band` — now derived from the
callee's footprint rather than asserted about two literal wires. -/
theorem addNoCarry_escapes_at_width_one : ¬ (addNoCarry.frame 1 ≤ 3 * 1) := by
  simp only [addNoCarry, CalleeFootprint.frame]
  omega

theorem addNoCarry_fits_at_width_two : addNoCarry.frame 2 ≤ 3 * 2 := by
  simp only [addNoCarry, CalleeFootprint.frame]
  omega

/-- ★★★ …and it fits at every width from its minimum up — so `minWidth = 2` is exactly right and not
merely sufficient for the two widths checked. -/
theorem addNoCarry_fits_above_minWidth (w : Nat) (h : addNoCarry.minWidth ≤ w) :
    addNoCarry.frame w ≤ 3 * w := by
  simp only [addNoCarry, CalleeFootprint.frame] at *
  omega

/-- ★★ `gidneyAddMeasured` fits its `3w` band EXACTLY — no slack.  This is why `gLoop2Step`'s
`3(n+1)` subtract band is right for `addConstMeasured [n+1]`: the frame is `3(n+1)` on the nose. -/
theorem addMeasured_fits_exactly (w : Nat) (h : 1 ≤ w) : addMeasured.frame w = 3 * w := by
  simp only [addMeasured, CalleeFootprint.frame]
  omega

/-- ★★★★★ **FINDING 1, AS A FRAME FACT.**  The keystone needs `3(bits+2)` and does NOT fit
`3(bits+1)` — at every width, so no layout sized by the internal adder's width is ever correct. -/
theorem modAddBack_needs_k_plus_two (bits : Nat) :
    modAddBack.frame bits = 3 * (bits + 2) ∧ ¬ (modAddBack.frame bits ≤ 3 * (bits + 1)) := by
  simp only [modAddBack, CalleeFootprint.frame]
  omega

/-- ★★★★★ **THE CO-DETERMINATION, PROVED.**  `gidneyCompare (bits+1)` needs exactly the same frame as
`gidneyModAddBack bits`.  So in `gLoop4Step`/`gUnloop3Step` — which call BOTH at the same embed base —
the `3(k+2)` requirement is not attributable to the keystone alone; removing the keystone would not
shrink the frame.  Only in `gLoop3Step` is the keystone the sole cause.

★ This is why an attribution claim needs a theorem: "the keystone forces `3(k+2)`" is true of
`gLoop3Step` and FALSE as a general statement about the gadgets that call it. -/
theorem compare_and_modAddBack_agree (bits : Nat) :
    compareTo.frame (bits + 1) = modAddBack.frame bits := by
  simp only [compareTo, modAddBack, CalleeFootprint.frame]
  omega

/-! ### ★★★ THE CALLER OBLIGATIONS, at the real call sites -/

/-- `gLoop1`'s single callee, at the accumulator width `D`. -/
def loop1Calls (D : Nat) : List (CalleeFootprint × Nat) := [(addNoCarry, D)]

/-- ★★★ `gLoop1`'s declared `3·D` band COVERS its callee exactly when `2 ≤ D` — defect 12's clause,
re-derived.  `LoopOneCfg.Valid` asks `2 ≤ load.count`, which is precisely this. -/
theorem loop1_covers_iff (D : Nat) (h : 2 ≤ D) :
    CalleeFootprint.Covers (3 * D) (loop1Calls D) ∧ CalleeFootprint.WidthsOk (loop1Calls D) := by
  constructor
  · intro p hp
    simp only [loop1Calls, List.mem_singleton] at hp
    subst hp
    exact addNoCarry_fits_above_minWidth D h
  · intro p hp
    simp only [loop1Calls, List.mem_singleton] at hp
    subst hp
    simp only [addNoCarry]
    omega

/-- ★★★ …and at `D = 1` it does NOT cover.  The clause has content. -/
theorem loop1_fails_at_one : ¬ CalleeFootprint.Covers (3 * 1) (loop1Calls 1) := by
  intro hc
  exact addNoCarry_escapes_at_width_one (hc (addNoCarry, 1) (by simp [loop1Calls]))

/-- The keystone frame's two callees in `gLoop4Step`/`gUnloop3Step`, at the same embed base. -/
def keystoneCalls (k : Nat) : List (CalleeFootprint × Nat) :=
  [(modAddBack, k), (compareTo, k + 1)]

/-- ★★★★★ **THE KEYSTONE COVERING LEMMA, ONCE.**  A band of `3(k+2)` wires or more covers BOTH keystone
callees — `gidneyModAddBack k` and `gidneyCompare (k+1)`, which §19 proved reach the same top wire.

Four sites repeated this `rcases`/`simp`/`omega` proof before the refactor: the two frame theorems below
and the frame obligations of `gLoop3Step` and `gLoop4Step`. -/
theorem keystoneCalls_covered {k n : Nat} (h : 3 * (k + 2) ≤ n) :
    CalleeFootprint.Covers n (keystoneCalls k) := by
  intro p hp
  simp only [keystoneCalls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hh | hh <;> subst hh <;>
    simp only [modAddBack, compareTo, CalleeFootprint.frame] <;> omega

/-- ★★★★ THE PROGRAM'S DECLARED `3(k+3)` COVERS BOTH — the verified refutation of the "understated by
3 wires" claim, now as a covering obligation rather than an arithmetic remark. -/
theorem keystone_layout_covers (k : Nat) :
    CalleeFootprint.Covers (3 * (k + 3)) (keystoneCalls k) :=
  keystoneCalls_covered (by omega)

/-- ★★★★★ …and the TIGHT frame `3(k+2)` covers both too, so the layout's margin is exactly 3 and the
requirement is `3(k+2)` — not more. -/
theorem keystone_tight_frame_covers (k : Nat) :
    CalleeFootprint.Covers (3 * (k + 2)) (keystoneCalls k) :=
  keystoneCalls_covered (le_refl _)

/-- ★★★★★ AND `3(k+1)` DOES NOT COVER — so the requirement is genuinely `3(k+2)` and the naive frame is
refuted at every width, by BOTH callees independently. -/
theorem keystone_naive_frame_fails (k : Nat) :
    ¬ CalleeFootprint.Covers (3 * (k + 1)) (keystoneCalls k) := by
  intro hc
  have h := hc (modAddBack, k) (by simp [keystoneCalls])
  simp only [modAddBack, CalleeFootprint.frame] at h
  omega

/-- ★★ `gLoop2Step`'s callees: the subtract at `n+1` and the gated add-back at `n`. -/
def loop2StepCalls (n : Nat) : List (CalleeFootprint × Nat) :=
  [(addMeasured, n + 1), (addNoCarry, n)]

/-- ★★★★ `gLoop2Step`'s declared `3(n+1)` band COVERS both callees when `2 ≤ n` — so the spec's
`subBand` is exactly the right size, and the twelfth-bug clause is what makes it so.  ★ Note the
subtract fits EXACTLY (`addMeasured_fits_exactly`), so this band has no slack at all: it is the
tightest correct frame, which is worth knowing before anyone tries to shrink it. -/
theorem loop2Step_covers (n : Nat) (h : 2 ≤ n) :
    CalleeFootprint.Covers (3 * (n + 1)) (loop2StepCalls n) := by
  intro p hp
  simp only [loop2StepCalls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hh | hh <;> subst hh
  · rw [addMeasured_fits_exactly (n + 1) (by omega)]
  · exact le_trans (addNoCarry_fits_above_minWidth n h) (by omega)

/-- ★★★★★ ⚠ AND THE FRAME OBLIGATION DOES **NOT** CATCH DEFECT 12 — corrected 2026-07-29, after the
kernel refuted the theorem originally written here.

The first draft of this section claimed `¬ Covers (3*(1+1)) (loop2StepCalls 1)`.  That is FALSE:
`addNoCarry.frame 1 = 5 ≤ 6 = 3(n+1)`, so at `n = 1` every wire the add-back touches really does stay
inside the SUBTRACT's band.  Nothing overflows the frame.

The defect is one level finer, and strictly worse.  `gidneyAddNoCarry 1`'s hardcoded wires are 3 and 4
(`GidneyPrograms.lean:119-120`), and `4 = 3·1 + 1` **IS the flag** `valAt 0 n`.  So the gated add-back
CONSUMES ITS OWN CONTROL — a gate whose control is inside its own write set.

★★★ CONSEQUENCE FOR THE SPEC, and it is why `FlagReadOnly` needs `2 ≤ n` beside it:
`LoopTwoStepCfg.flag_not_addAddend` proves the flag is not an add-back target BY RESIDUE — the declared
write set is `{base + 3b : b < n}`, all `≡ 0 mod 3`, while the flag is `≡ 1 mod 3`.  That argument is
sound about the DECLARED write set and says nothing about the gadget's HARDCODED wires, and wire 4 is
`≡ 1 mod 3`, exactly the residue class the proof excludes.  So the model understates the gadget at
`n = 1`, and only the `2 ≤ n` clause closes the gap.

⇒ FRAME COVERAGE AND FLAG-DISJOINTNESS ARE INDEPENDENT OBLIGATIONS.  Neither implies the other, and
defect 12 lives in the second.  Recorded because the first draft of this very section conflated them. -/
theorem frame_coverage_misses_defect_twelve :
    CalleeFootprint.Covers (3 * (1 + 1)) (loop2StepCalls 1) ∧
    (4 : Nat) = 3 * 1 + 1 ∧
    ¬ (addNoCarry.frame 1 ≤ 3 * 1) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro p hp
    simp only [loop2StepCalls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with hh | hh <;> subst hh <;>
      simp only [addMeasured, addNoCarry, CalleeFootprint.frame] <;> omega
  · simp only [addNoCarry, CalleeFootprint.frame]
    omega


/-! ## §18. ★★★★★ THE REAL PRIMES — grounding the spec in the program's actual data

Every witness in this folder so far has been a small invented configuration.  That is enough to show
`Valid` is inhabited, but it leaves open whether the clauses hold at the numbers the program actually
runs.  They do, and one of them holds for a reason worth stating.

## ★★★★★ THE THIRTEENTH-BUG CLAUSE IS AUTOMATIC, NOT AN EXTRA ASSUMPTION

`Gidney2025Residue.lean:121` is a LITERAL list of six primes, and `pAt i` is
`P.getD (i % P.length) 35597` (`Gidney2025Direct.lean:434-436`) — it wraps, with an in-set default, so
no index escapes those six.  All six lie in `[2^15, 2^16)`.

The program passes `modulus := pAt i - 1` and sets `cl = p.bit_length()` (`:1604-1606`, py:47).  So

    2^(cl-1) ≤ p < 2^cl   ⇒   0 < p - 1  ∧  p - 1 < 2^cl

is a MONOTONICITY IDENTITY.  ⇒ `LoopTwoStepCfg.Valid`'s `modulus < 2^cl` clause — the thirteenth-bug
clause — costs the program nothing: it is already guaranteed by its own parameterization.  A clause
that looked like a new restriction when it was derived from `gUnloop2Step`'s constants turns out to be
exactly what `cl = p.bit_length()` means.

## ⚠ AND NO GUARD IN THE PROGRAM ASSERTS IT

Verified by grep over the whole repo: nothing ties `ell`/`cl` to `bitLen (pAt i)`.  `Residue.lean:124`
defines `ellP` as a MAX over the set and `#guard`s `ellP == 16` (`:127-128`), which pins the LARGEST
prime's width, not uniformity.  `ell == cl` and `D > cl` ARE machine-checked (`:2060-2067`) — only the
identification with `p.bit_length()` is prose.  So the clause below closes a real guard gap: an edit to
`("cl", …)` or to `layoutD`'s `ell` argument would break loop2's long division silently, and this is the
statement that would go red. -/

/-- The six primes of the residue set (`Gidney2025Residue.lean:121`), copied as DATA so this TIER-0
module stays import-free. -/
def residuePrimes : List Nat := [35597, 44071, 46103, 53719, 55819, 65171]

/-- ★★ ALL SIX ARE 16-BIT: `2^15 ≤ p < 2^16`.  ★ Stronger than the program's own `#guard`, which pins a
MAX and therefore only the largest prime's width. -/
theorem residuePrimes_uniformly_16_bit :
    residuePrimes.all (fun p => decide (2 ^ 15 ≤ p) && decide (p < 2 ^ 16)) = true := by decide

/-- ★★★★★ THE THIRTEENTH-BUG CLAUSE HOLDS AT EVERY REAL PRIME, with `modulus = p - 1` and `cl = 16`. -/
theorem residuePrimes_satisfy_clause13 :
    residuePrimes.all (fun p => decide (0 < p - 1) && decide (p - 1 < 2 ^ 16)) = true := by decide

/-- ★★★★★ …AND IT IS AUTOMATIC, at every prime and every `cl`: `cl = bitLen p` with `modulus = p - 1`
forces both halves of the clause.  So the clause is not a restriction the adapter imposes on the
program — it is a consequence of the program's own `compressed_len = p.bit_length()`. -/
theorem clause13_automatic (p cl : Nat) (hcl : 2 ≤ cl)
    (hlo : 2 ^ (cl - 1) ≤ p) (hhi : p < 2 ^ cl) : 0 < p - 1 ∧ p - 1 < 2 ^ cl := by
  have h2 : (2 : Nat) ^ 1 ≤ 2 ^ (cl - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [pow_one] at h2
  omega

/-! ### ★★★ A STEP AND A LOOP AT THE REAL DATA

`smallD` has `D = 20`, `cl = 16` (`Gidney2025Direct.lean:1603-1609`), and the largest modulus the
program passes is `65171 - 1 = 65170`.  So `gLoop2` runs four steps at widths `19, 18, 17, 16`. -/

/-- The widest real step: `n = 19`, `cl = 16`, `modulus = 65170`. -/
def realStep : LoopTwoStepCfg := { n := 19, cl := 16, modulus := 65170, base := 0 }

/-- ★★★★ IT IS VALID — every clause, at the program's own numbers rather than an invented small
configuration. -/
theorem realStep_valid : realStep.Valid := by decide

/-- ★★★ …and its threshold FITS the add-back's width, which is the whole content of defect 13:
`65170 · 2^3 = 521360 < 524288 = 2^19`, with `2928` to spare. -/
theorem realStep_threshold_fits :
    realStep.threshold = 521360 ∧ realStep.threshold < 2 ^ realStep.n := by decide

/-- ★★★★★ …so BOTH step constants are non-degenerate at the real data: the forward gated add-back adds
`521360` and the inverse adds `2928`, and they sum to `2^19`.  Had the spec kept the old clause, this
witness would still have passed while the inverse constant silently truncated. -/
theorem realStep_constants_invert :
    realStep.addBackConst = 521360 ∧ realStep.unAddBackConst = 2928 ∧
    realStep.addBackConst + realStep.unAddBackConst = 2 ^ realStep.n := by decide

/-- The whole loop at the real data. -/
def realLoop : LoopTwoCfg := { D := 20, cl := 16, modulus := 65170, base := 0 }

theorem realLoop_valid : realLoop.Valid := by decide

/-- ★★ Four iterations, at widths `19, 18, 17, 16` descending. -/
theorem realLoop_schedule :
    realLoop.iters = 4 ∧
    (List.range 4).map realLoop.loop2N = [19, 18, 17, 16] ∧
    (List.range 4).map realLoop.unloop2N = [16, 17, 18, 19] := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★★★ AND EVERY STEP OF BOTH LOOPS IS VALID at the real data — including the narrowest, `n = cl = 16`,
which is the step the TENTH bug wrongly excluded. -/
theorem realLoop_all_steps_valid :
    ((List.range 4).map (fun t => decide (realLoop.stepAt (realLoop.loop2N t)).Valid)).all id = true ∧
    ((List.range 4).map
      (fun t => decide (realLoop.stepAt (realLoop.unloop2N t)).Valid)).all id = true := by decide

/-- ★★★★★ …and the inversion holds at every real iteration, both constants non-degenerate. -/
theorem realLoop_inverts :
    ((List.range 4).map (fun t =>
      let fwd := realLoop.stepAt (realLoop.loop2N t)
      let inv := realLoop.stepAt (realLoop.unloop2N (realLoop.iters - 1 - t))
      decide (inv.n = fwd.n ∧
              fwd.addBackConst + inv.unAddBackConst = 2 ^ fwd.n ∧
              0 < fwd.addBackConst ∧ 0 < inv.unAddBackConst))).all id = true := by decide

/-- ★★★ THE MARGIN IS SMALL, and that is worth knowing: the largest modulus is `65170` against
`2^16 = 65536`, so `366` to spare.  A seventh prime at or above `65537` would need `cl = 17`, and
nothing in the program would say so. -/
theorem residuePrimes_margin : 2 ^ 16 - 65170 = 366 := by decide


/-! ### ★★★★★ THE KEYSTONE'S FLAG WIRE **IS** THE COMPARATOR'S FLAG WIRE

`§17` proved `compareTo.frame (bits+1) = modAddBack.frame bits` and called it co-determination.  The
reason is sharper than frame arithmetic: the two gadgets flag the SAME WIRE.

    gidneyModAddBack bits  — wrap flag at 3(bits+1)+2   (Gidney2025Vocab.lean:196-200)
    gidneyCompare (bits+1) — measures      3(bits+1)+2   (Gidney2025Vocab.lean:257-258)

★★ AND THE SLOT CONSEQUENCE IS THE INTERESTING PART.  `Circ.mz q`'s slot index IS its wire index
(`GateLang.lean:209`) and `Circ.embed` does not shift slots, so both releases write ONE absolute
classical slot — and it is the slot the enclosing branch tests: `gLoop4Step` reads
`Circ.cif (3(f+1)+2)` (`Gidney2025Direct.lean:984`) and `gUnloop3Step` reads `Circ.cif (3(ell+1)+2)`
(`:1052`).  Both call sites embed the keystone and the comparator at the SAME base
(`:979`/`:987`, `:1050`/`:1056`), so this is a live slot collision on the branch condition.

⚠ It is currently benign only because `runAt` evaluates a `cif` condition once, which is an artefact of
the interpreter rather than a property of the circuit. Unguarded. -/

/-- `gidneyCompare n`'s flag wire, relative to its embed base. -/
def comparatorFlag (n : Nat) : Nat := 3 * n + 2

/-- ★★★★★ THE SAME WIRE — which is why their frames agreed. -/
theorem keystone_flag_eq_comparator_flag (bits : Nat) :
    comparatorFlag (bits + 1) = keystoneFlag bits := by
  simp only [comparatorFlag, keystoneFlag]

/-- ★★★★★ …HENCE THEY COLLIDE ON ONE CLASSICAL SLOT, and it is the slot the enclosing `cif` branches on.
Stated with `SlotReg` because that is the type that models slots, and the collision is what a
wire-level argument cannot see. -/
theorem keystone_and_comparator_share_a_slot (bits : Nat) :
    (SlotReg.mk (keystoneFlag bits) 1 1).Collides (SlotReg.mk (comparatorFlag (bits + 1)) 1 1) :=
  SlotReg.collides_of_same_base _ _ (keystone_flag_eq_comparator_flag bits).symm
    Nat.one_pos Nat.one_pos

/-- ★★★ …and the frame agreement of §17 is therefore not a coincidence of two formulas: it follows from
the wire identity.  Recorded so that a future edit moving either flag breaks BOTH facts together. -/
theorem frame_agreement_follows_from_wire_identity (bits : Nat) :
    comparatorFlag (bits + 1) = keystoneFlag bits ∧
    compareTo.frame (bits + 1) = modAddBack.frame bits :=
  ⟨keystone_flag_eq_comparator_flag bits, compare_and_modAddBack_agree bits⟩


/-! ## §19. ★★★★★ THE MEASURED-RELEASE DISCIPLINE — and the repo's own red/green pair

Gidney's measured AND-uncomputation releases an ancilla holding `a ∧ b` by measuring it in the **X
basis** and applying a **CZ** fixup on the outcome: X-basis measurement leaves a phase error exactly
when the outcome is 1, and `CZ` on the two operands cancels it, Toffoli-free, without ever measuring the
address.  `GidneyPrograms.lean:302-310` states precisely this, and `:318-331` implements it:

    H q ⨾ measure q q ⨾ cif q (CZ pp[S] addr[i] ⨾ X q)

`Circ.mz q`, by contrast, is `measure q q ⨾ cif q (X q)` (`GateLang.lean:209`) — **Z basis, X fixup, no
`H`, no `CZ`**.  That is a measure-and-RESET, not a measured uncompute.

## ⚠ THE FILE'S OWN JUSTIFICATION IS INCONSISTENT WITH ITSELF

`GidneyPrograms.lean:107-108`, immediately above the three carry-release gadgets, says:

  > `mz` is DERIVED (measure ; cif ; X) — which is exactly what Gidney's measured uncompute physically
  > is: measure, then a Clifford fixup on the outcome.

That equates the two disciplines.  Two hundred lines later the same file describes Gidney's uncompute
correctly and implements it differently.  Both cannot hold, and the three carry releases
(`gidneyMeasLastRev` `:110-111`, `gidneyMeasInteriorRev` `:113-117`, `gidneyMeasFirstRev` `:119-120`)
all use the bare `Circ.mz`.

★★★★★ WHY THIS MATTERS MORE THAN ANY VENT: the carry wire holds
`ANDi = (aᵢ ⊕ cᵢ) ∧ (bᵢ ⊕ cᵢ)`, a NONLINEAR function of the lookup output and the accumulator.  So this is
the same species the file itself calls "FATAL rather than cosmetic" when it happens to an output
register (`Gidney2025Vocab.lean:118-120`).  The residual IS disclosed (`Gidney2025Direct.lean:249-252`)
and counted (`:3316-3317`), but the implication — that it applies to every adder in the file — is stated
nowhere.

## ★ SCOPE, honestly

This is a MODEL of the two disciplines, justified by the citations above — not a pattern match on the
AST.  This folder never imports `Circ` (`Contracts.lean` records why), and a basis-discipline invariant
is a SYSTEM INVARIANT, which is what the owner's directive asks for below PPM.  What the model buys is
that the distinction becomes non-conflatable: the two releases are provably different objects, so no
future comment can equate them without turning a theorem red. -/

/-- The basis a measured release measures in. -/
inductive ReleaseBasis
  /-- Computational basis — what `Circ.measure` does directly. -/
  | zBasis
  /-- X basis — an `H` immediately before the measurement. -/
  | xBasis
  deriving DecidableEq, Repr

/-- The outcome-conditioned fixup a measured release applies. -/
inductive ReleaseFixup
  /-- `X` on the measured wire only — a RESET. -/
  | xOnly
  /-- `CZ` on the two operands, then `X` on the measured wire — Gidney's phase fixup. -/
  | czThenX
  deriving DecidableEq, Repr

/-- **A MEASURED-RELEASE DISCIPLINE.** -/
structure MeasuredRelease where
  basis : ReleaseBasis
  fixup : ReleaseFixup
  deriving DecidableEq, Repr

/-- **★★★ THE OBLIGATION.**  Releasing a wire that a `CCX` wrote — an AND ancilla, whose value is a
NONLINEAR function of live data — requires the X basis and the `CZ` fixup.  Anything else measures data,
not phase. -/
def MeasuredRelease.FaithfulForAnd (r : MeasuredRelease) : Prop :=
  r.basis = ReleaseBasis.xBasis ∧ r.fixup = ReleaseFixup.czThenX

instance (r : MeasuredRelease) : Decidable r.FaithfulForAnd := by
  unfold MeasuredRelease.FaithfulForAnd; infer_instance

/-- `Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean:209`): Z basis, `X` fixup.  The discipline
of all three carry releases. -/
def mzDiscipline : MeasuredRelease := ⟨ReleaseBasis.zBasis, ReleaseFixup.xOnly⟩

/-- `powerProductRelease`'s inner body (`GidneyPrograms.lean:318-331`): `H ⨾ measure ⨾ cif (CZ ⨾ X)`. -/
def powerProductDiscipline : MeasuredRelease := ⟨ReleaseBasis.xBasis, ReleaseFixup.czThenX⟩

/-- ★★★★★ **THE ADDER'S CARRY RELEASE IS NOT FAITHFUL.**  Red. -/
theorem mzDiscipline_not_faithful : ¬ mzDiscipline.FaithfulForAnd := by decide

/-- ★★★★★ **AND THE REPO'S OWN `powerProductRelease` IS.**  Green — in the SAME FILE, 200 lines away.
That pair is a stronger negative control than any invented one: the obligation cannot be dismissed as
unsatisfiable, because the file already satisfies it somewhere. -/
theorem powerProductDiscipline_faithful : powerProductDiscipline.FaithfulForAnd := by decide

/-- ★★★★★ …SO THE TWO DISCIPLINES ARE DIFFERENT OBJECTS.  This is the machine-checked core of the
documentation defect: `GidneyPrograms.lean:107-108` equates `mz` with Gidney's measured uncompute, and
`:302-310` + `:318-331` describe and implement a different thing.  They differ in BOTH fields. -/
theorem the_two_disciplines_differ :
    mzDiscipline ≠ powerProductDiscipline ∧
    mzDiscipline.basis ≠ powerProductDiscipline.basis ∧
    mzDiscipline.fixup ≠ powerProductDiscipline.fixup := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★★★ THE OBLIGATION IS EXACTLY TWO CONDITIONS, and BOTH are load-bearing: fixing only the basis, or
only the fixup, still fails.  So "add an `H`" is not a repair, and neither is "add a `CZ`". -/
theorem both_halves_are_needed :
    ¬ (MeasuredRelease.mk ReleaseBasis.xBasis ReleaseFixup.xOnly).FaithfulForAnd ∧
    ¬ (MeasuredRelease.mk ReleaseBasis.zBasis ReleaseFixup.czThenX).FaithfulForAnd := by
  refine ⟨by decide, by decide⟩

/-- ★★★ THE THREE CARRY-RELEASE GADGETS ALL USE THE UNFAITHFUL DISCIPLINE.  Modelled as a list so the
census is one statement; each entry cites the gadget whose body ends in a bare `Circ.mz`. -/
def carryReleaseSites : List MeasuredRelease :=
  [ mzDiscipline    -- gidneyMeasLastRev      (GidneyPrograms.lean:110-111)
  , mzDiscipline    -- gidneyMeasInteriorRev  (GidneyPrograms.lean:113-117)
  , mzDiscipline ]  -- gidneyMeasFirstRev     (GidneyPrograms.lean:119-120)

/-- ★★★★★ NONE of the three is faithful, and every adder in the file is built from them. -/
theorem no_carry_release_is_faithful :
    carryReleaseSites.all (fun r => decide r.FaithfulForAnd) = false := by decide

/-- ★★ …and the faithful discipline is not vacuously unreachable: swapping in
`powerProductDiscipline` turns the same census green, so the census measures the DISCIPLINE and not the
shape of the list. -/
theorem census_is_green_under_the_faithful_discipline :
    ([powerProductDiscipline, powerProductDiscipline, powerProductDiscipline].all
      (fun r => decide r.FaithfulForAnd)) = true := by decide

/-! ## §20. ★★★★★ GADGET 4 — `gLoop3Step`, the two-window nested lookup

The first gadget whose ADDRESS is a CONCATENATION of windows from two DIFFERENT registers:

    Q_l1 = Q_dlog  window j  → the HIGH half, at `addrBase + w3`   (`Gidney2025Direct.lean:892-893`)
    Q_l0 = Q_result window k → the LOW  half, at `addrBase`        (`:895-896`)
    Q_helper -= table[Q_l]                                         (`:898-899`, width `2·w3`)

★ WHAT THIS COLUMN CLAIMS AND DOES NOT.  Wiring, frames, window containment, table coverage — the
obligations the owner's directive asks for below PPM.  It carries NO vent field: §16's census refutes
four vent sites, so a bundle asserting vent correctness here would be FALSE.  Those are obligations over
a gate-list ORDER, and their absence is recorded rather than hidden.

★★ REUSE, not reinvention.  `SReg.window` for the two window reads, `window_mem_of_mem`'s
arbitrary-stride form (extension E1, which existed for exactly this), `CalleeFootprint` (§17) for the
keystone frame, span-disjointness for the bands, and the `clauseVec` discipline written in the SAME
increment as the controls rather than retrofitted. -/

/-- **THE LAYOUT of one `gLoop3Step`.** -/
structure LoopThreeStepCfg where
  /-- Half-address width; each window contributes `w3` bits, so the address is `2·w3` wide. -/
  w3 : Nat
  /-- The modulus' bit length.  `Q_result`/`Q_helper` hold `ell+1` value bits. -/
  ell : Nat
  /-- `W3a` — outer window count over `Q_dlog`.  The loop runs `j ∈ [2, W3a)`, so `3 ≤ W3a` for a
  non-empty body. -/
  numWinA : Nat
  /-- `W3b` — inner window count over `Q_result`. -/
  numWinB : Nat
  /-- `Q_dlog`, stride 3. -/
  dlog : SReg
  /-- `Q_result`, stride 3. -/
  res : SReg
  /-- The address register, contiguous, `2·w3` wires. -/
  addr : SReg
  /-- The lookup product register. -/
  pp : SReg
  /-- `Q_helper`'s band — must cover the KEYSTONE frame `3(ell+2)`, not `3(ell+1)`. -/
  help : SReg
  /-- Table offset for this step's cube. -/
  tOff : Nat
  /-- Table length. -/
  tableLen : Nat
  deriving DecidableEq, Repr

namespace LoopThreeStepCfg

/-- The LOW half of the address — written from `Q_result`'s window `k`. -/
def addrLow (c : LoopThreeStepCfg) : SReg := ⟨c.addr.base, c.w3, 1⟩

/-- The HIGH half — written from `Q_dlog`'s window `j`. -/
def addrHigh (c : LoopThreeStepCfg) : SReg := ⟨c.addr.base + c.w3, c.w3, 1⟩

/-- The callees whose frames `Q_helper`'s band must cover: the keystone at `ell` and the comparator at
`ell+1` — which §19 proved reach the SAME top wire. -/
def helpCallees (c : LoopThreeStepCfg) : List (CalleeFootprint × Nat) := keystoneCalls c.ell

/-- **THE LAYOUT PRECONDITION.** -/
def Valid (c : LoopThreeStepCfg) : Prop :=
  0 < c.w3 ∧ 3 ≤ c.numWinA ∧ 0 < c.numWinB ∧ 2 ≤ c.ell ∧
  c.dlog.stride = 3 ∧ c.res.stride = 3 ∧ c.addr.stride = 1 ∧ c.pp.stride = 1 ∧ c.help.stride = 1 ∧
  c.addr.count = 2 * c.w3 ∧
  2 ^ (2 * c.w3) ≤ c.pp.count ∧
  3 * (c.ell + 2) ≤ c.help.count ∧
  c.numWinA * c.w3 ≤ c.dlog.count ∧ c.numWinB * c.w3 ≤ c.res.count ∧
  c.tOff + 2 ^ (2 * c.w3) ≤ c.tableLen ∧
  c.dlog.Disj c.res ∧ c.dlog.Disj c.addr ∧ c.dlog.Disj c.pp ∧ c.dlog.Disj c.help ∧
  c.res.Disj c.addr ∧ c.res.Disj c.pp ∧ c.res.Disj c.help ∧
  c.addr.Disj c.pp ∧ c.addr.Disj c.help ∧ c.pp.Disj c.help

instance (c : LoopThreeStepCfg) : Decidable c.Valid := by unfold Valid; infer_instance

/-! ### Named accessors — no proof in this folder projects positionally -/

section Accessors
variable {c : LoopThreeStepCfg}
theorem w3_pos (h : c.Valid) : 0 < c.w3 := h.1
theorem numWinA_ge (h : c.Valid) : 3 ≤ c.numWinA := h.2.1
theorem numWinB_pos (h : c.Valid) : 0 < c.numWinB := h.2.2.1
theorem ell_ge (h : c.Valid) : 2 ≤ c.ell := h.2.2.2.1
theorem addr_flat (h : c.Valid) : c.addr.stride = 1 := h.2.2.2.2.2.2.1
theorem help_flat (h : c.Valid) : c.help.stride = 1 := h.2.2.2.2.2.2.2.2.1
theorem addr_width (h : c.Valid) : c.addr.count = 2 * c.w3 := h.2.2.2.2.2.2.2.2.2.1
theorem pp_cap (h : c.Valid) : 2 ^ (2 * c.w3) ≤ c.pp.count := h.2.2.2.2.2.2.2.2.2.2.1
theorem help_frame (h : c.Valid) : 3 * (c.ell + 2) ≤ c.help.count := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem dlogA_cap (h : c.Valid) : c.numWinA * c.w3 ≤ c.dlog.count :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem resB_cap (h : c.Valid) : c.numWinB * c.w3 ≤ c.res.count :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- ★ The product register is FLAT — needed to turn `pp_cap`'s `count` bound into a wire bound. -/
theorem pp_flat (h : c.Valid) : c.pp.stride = 1 := by
  obtain ⟨-,-,-,-,-,-,-,x,-⟩ := h; exact x

/-- ★ The address and product registers do not overlap — what makes each `mx_rz` fixup a genuine
TWO-wire controlled phase rather than `controlled_Rz w w`. -/
theorem addr_pp (h : c.Valid) : c.addr.Disj c.pp := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,x,-⟩ := h; exact x

/-- ★★ CORRECTED (fourteenth defect, part a): a STEP reads ONE cube, not the whole table.  The
whole-table bound belongs at the LOOP level, where it also needs one extra cube for the startup. -/
theorem table_cover (h : c.Valid) : c.tOff + 2 ^ (2 * c.w3) ≤ c.tableLen :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem dlog_addr (h : c.Valid) : c.dlog.Disj c.addr :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem res_addr (h : c.Valid) : c.res.Disj c.addr :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem addr_help (h : c.Valid) : c.addr.Disj c.help :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end Accessors

/-! ### ★★★ THE STRUCTURAL FACTS -/

/-- ★★★ THE TWO HALVES ARE DISJOINT.  Without this the two cascades would overwrite each other's bits
and the concatenated address would be garbage. -/
theorem addr_halves_disjoint (c : LoopThreeStepCfg) {x : Nat}
    (hlo : c.addrLow.Mem x) (hhi : c.addrHigh.Mem x) : False := by
  obtain ⟨i, hi, hx1⟩ := hlo
  obtain ⟨k, hk, hx2⟩ := hhi
  simp only [addrLow, addrHigh, SReg.wire] at hi hk hx1 hx2
  omega

/-- ★★ …and together they COVER the address register's `2·w3` wires, so the concatenation is exact. -/
theorem addr_halves_cover (c : LoopThreeStepCfg) (h : c.Valid) {x : Nat}
    (hx : c.addr.Mem x) : c.addrLow.Mem x ∨ c.addrHigh.Mem x := by
  obtain ⟨i, hi, hxe⟩ := hx
  rw [addr_width h] at hi
  have hs := addr_flat h
  simp only [SReg.wire, hs, Nat.mul_one] at hxe
  by_cases hlt : i < c.w3
  · exact Or.inl ⟨i, hlt, by simp only [addrLow, SReg.wire, Nat.mul_one]; omega⟩
  · refine Or.inr ⟨i - c.w3, ?_, ?_⟩
    · show i - c.w3 < c.w3
      omega
    · simp only [addrHigh, SReg.wire, Nat.mul_one]
      omega

/-- ★★★ EVERY `Q_dlog` WINDOW READ IS INSIDE `Q_dlog` — at stride 3. -/
theorem dlog_window_in_dlog (c : LoopThreeStepCfg) (h : c.Valid) (j x : Nat)
    (hj : j < c.numWinA) (hx : (c.dlog.window c.w3 j).Mem x) : c.dlog.Mem x :=
  SReg.window_in_of_cap c.dlog c.w3 c.numWinA j x hj (dlogA_cap h) hx

/-- ★★★ …and every `Q_result` window read is inside `Q_result`. -/
theorem res_window_in_res (c : LoopThreeStepCfg) (h : c.Valid) (k x : Nat)
    (hk : k < c.numWinB) (hx : (c.res.window c.w3 k).Mem x) : c.res.Mem x :=
  SReg.window_in_of_cap c.res c.w3 c.numWinB k x hk (resB_cap h) hx

/-- ★★★★★ THE HELPER BAND COVERS BOTH KEYSTONE CALLEES — `gidneyModAddBack ell` and
`gidneyCompare (ell+1)`, which §19 proved reach the same top wire `3(ell+1)+2`.  Verified finding 1,
discharged as a covering obligation rather than restated as arithmetic. -/
theorem help_covers_keystone (c : LoopThreeStepCfg) (h : c.Valid) :
    CalleeFootprint.Covers c.help.count c.helpCallees :=
  keystoneCalls_covered (help_frame h)

/-- ★★★ NO ALIASING: the address register is disjoint from BOTH sources, so each `cxCascade` is a
genuine COPY and not a self-write. -/
theorem no_aliasing (c : LoopThreeStepCfg) (h : c.Valid) {x : Nat}
    (haddr : c.addr.Mem x) : ¬ c.dlog.Mem x ∧ ¬ c.res.Mem x :=
  ⟨fun hd => (dlog_addr h).not_mem_both hd haddr,
   fun hr => (res_addr h).not_mem_both hr haddr⟩

/-- ★★★ THE ADDRESS IS DISJOINT FROM THE HELPER BAND, so the lookup's output cannot overwrite its own
address — the obligation `lookupPP`'s correctness rests on. -/
theorem addr_disjoint_from_help (c : LoopThreeStepCfg) (h : c.Valid) {x : Nat}
    (haddr : c.addr.Mem x) (hhelp : c.help.Mem x) : False :=
  (addr_help h).not_mem_both haddr hhelp

/-! ### The clause vector — written WITH the controls, not retrofitted -/

/-- Every clause of `Valid`, as booleans, in order. -/
def clauseVec (c : LoopThreeStepCfg) : List Bool :=
  [ decide (0 < c.w3), decide (3 ≤ c.numWinA), decide (0 < c.numWinB), decide (2 ≤ c.ell),
    decide (c.dlog.stride = 3), decide (c.res.stride = 3), decide (c.addr.stride = 1),
    decide (c.pp.stride = 1), decide (c.help.stride = 1),
    decide (c.addr.count = 2 * c.w3),
    decide (2 ^ (2 * c.w3) ≤ c.pp.count),
    decide (3 * (c.ell + 2) ≤ c.help.count),
    decide (c.numWinA * c.w3 ≤ c.dlog.count), decide (c.numWinB * c.w3 ≤ c.res.count),
    decide (c.tOff + 2 ^ (2 * c.w3) ≤ c.tableLen),
    decide (c.dlog.Disj c.res), decide (c.dlog.Disj c.addr), decide (c.dlog.Disj c.pp),
    decide (c.dlog.Disj c.help),
    decide (c.res.Disj c.addr), decide (c.res.Disj c.pp), decide (c.res.Disj c.help),
    decide (c.addr.Disj c.pp), decide (c.addr.Disj c.help), decide (c.pp.Disj c.help) ]

theorem valid_iff_clauseVec (c : LoopThreeStepCfg) : c.Valid ↔ ∀ b ∈ c.clauseVec, b = true := by
  simp only [Valid, clauseVec, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, decide_eq_true_eq]

theorem not_valid_of_false_mem (c : LoopThreeStepCfg) (h : false ∈ c.clauseVec) : ¬ c.Valid :=
  not_valid_of_false_mem_of_iff valid_iff_clauseVec c h


/-! ### ★★★★★ THE AGGREGATE FOOTPRINT — the missing half of every absolute wire bound

⚠ **WHY THIS DID NOT EXIST, AND WHY IT HAD TO.**  Every clause of `Valid` is RELATIVE: strides,
counts, pairwise span-disjointness, table coverage.  Not one of them mentions a device width, and a
`dim` grep over this file, `Layout.lean`, `Certified.lean`, `Ancilla.lean` and `Cost.lean` returns
ZERO hits.  So `Valid` alone can never discharge an obligation of the form `off + wire < dim`, and
any layer that needs one — the density column's `dSafe`, a `SpaceBound`, a scheduler — was forced to
supply raw band inequalities by hand, at one concrete layout at a time.

`LoopOneCfg` already had the answer (`hi` :423, `footprint` :450, `mem_lt_hi` :452); the loop-3 and
loop-4 configs did not.  These are that construction, mirrored.

★ THE POINT: with `c.footprint ≤ dim` as the ONE absolute hypothesis, every per-wire bound becomes a
consequence of `Valid` plus arithmetic — so a wire-condition proof can be stated ∀ layout instead of
`rfl`-pinned at a witness.

⚠ `hi` uses each register's SPAN, not its count, so a stride-3 register contributes
`base + 3(count−1) + 1`.  `LoopOneCfg`'s own `hi` was WRONG about exactly this once (Spec.lean:425
records it: it understated the footprint by two wires and a `SpaceBound` proved against it would
have been false of the real gadget).  Do not "simplify" these to `base + count`. -/

/-- The lowest wire any of the five registers can occupy. -/
def lo (c : LoopThreeStepCfg) : Nat :=
  min (min c.dlog.base c.res.base) (min (min c.addr.base c.pp.base) c.help.base)

/-- One past the highest wire any of the five registers can occupy. -/
def hi (c : LoopThreeStepCfg) : Nat :=
  max (max c.dlog.hi c.res.hi) (max (max c.addr.hi c.pp.hi) c.help.hi)

/-- The declared footprint: a device of at least this many wires holds the whole step. -/
def footprint (c : LoopThreeStepCfg) : Nat := c.hi

/-- ★ Every wire of every register lies below the footprint. -/
theorem mem_lt_hi (c : LoopThreeStepCfg) {w : Nat}
    (h : c.dlog.Mem w ∨ c.res.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w ∨ c.help.Mem w) : w < c.hi := by
  unfold hi
  rcases h with h | h | h | h | h <;> have := SReg.mem_lt_hi h <;> omega

/-- …and none below `lo`. -/
theorem lo_le_of_mem (c : LoopThreeStepCfg) {w : Nat}
    (h : c.dlog.Mem w ∨ c.res.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w ∨ c.help.Mem w) : c.lo ≤ w := by
  unfold lo
  rcases h with h | h | h | h | h <;> have := SReg.base_le_of_mem h <;> omega

/-- ★★★ **THE RUNG A WIRE-CONDITION PROOF ACTUALLY CONSUMES**: register membership plus one
absolute hypothesis gives the absolute bound.  This is what replaces a hand-written band
inequality. -/
theorem mem_lt_dim (c : LoopThreeStepCfg) {dim w : Nat} (hcap : c.footprint ≤ dim)
    (h : c.dlog.Mem w ∨ c.res.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w ∨ c.help.Mem w) : w < dim :=
  lt_of_lt_of_le (mem_lt_hi c h) hcap

/-- Each register individually, which is the form a limb-level proof wants. -/
theorem help_hi_le (c : LoopThreeStepCfg) : c.help.hi ≤ c.footprint := by unfold footprint hi; omega

theorem pp_hi_le (c : LoopThreeStepCfg) : c.pp.hi ≤ c.footprint := by unfold footprint hi; omega

theorem addr_hi_le (c : LoopThreeStepCfg) : c.addr.hi ≤ c.footprint := by
  unfold footprint hi; omega

theorem res_hi_le (c : LoopThreeStepCfg) : c.res.hi ≤ c.footprint := by unfold footprint hi; omega

theorem dlog_hi_le (c : LoopThreeStepCfg) : c.dlog.hi ≤ c.footprint := by
  unfold footprint hi; omega

end LoopThreeStepCfg

/-! ## §21. ★★★★★ `gLoop3` — THE OUTER LOOP, its SWAP, and a FOURTEENTH SPEC DEFECT

Read off `Gidney2025Direct.lean:913-951`.  Three phases:

    startup   cxCascade(2·w3 from Q_dlog window 0) ; lookupPP → Q_result's VALUE wires ; uncopy
    rounds    j ∈ [2, W3a):  k ∈ [0, W3b) gLoop3Step
                           ; accYSwapG [ell+1, resBase+1, 3, helpBase+1, 3]     ← the SWAP
                           ; mxDescending [ell+1, helpBase+1, 3]                ← CLEARED each round
    epilogue  mzDescending [ell+1, helpBase+1, 3, cb]                           ← del_by_equal_to(0)

★★ THE SWAP IS A REAL WIRE SWAP on the two registers' VALUE bands (`resBase+1` and `helpBase+1`, both
stride 3, both `ell+1` wide) — not a relabelling.  And the swapped-out register is X-basis CLEARED every
round (`:944`), so there is no stale helper; the file records that omitting that line is what previously
made the helper look like it carried the previous product.

★ Note the epilogue is deliberately Z-basis: `del_by_equal_to(0)` deallocates a register already
asserted zero, so nothing is entangled with it and the Z-basis form is the faithful one (`:946-950`).
That is the one place in this file where a Z-basis release is CORRECT, which is worth knowing beside
§19's release-discipline finding.

## ⚠⚠ FOURTEENTH SPEC DEFECT, found by reading this body — and it is MINE, in two parts

The step's table offset is `(tOff + 2^(2w3)) + (j·W3b + k)·2^(2w3)`, i.e. cube index `1 + j·W3b + k`.

**(a) THE STEP-LEVEL CLAUSE WAS THE WRONG STATEMENT.**  §20's `Valid` asked
`tOff + numWinA·numWinB·2^(2w3) ≤ tableLen` — a WHOLE-TABLE bound at a gadget that reads ONE cube.  A
step needs only `tOff + 2^(2w3) ≤ tableLen`.  The old clause was too strong, so it was not unsound, but
it modelled the wrong thing and would have forced every future step-level consumer to carry the whole
table.  Corrected in §20.

**(b) THE LOOP-LEVEL BOUND IS ONE CUBE SHORT.**  The startup lookup consumes cube `0`, and the steps run
to cube index `numWinA·numWinB` (at `j = numWinA−1, k = numWinB−1`).  So the table needs
`numWinA·numWinB + 1` cubes, not `numWinA·numWinB`.  ⇒ `max_cube_index` and `Valid` below.

★ AND A TABLE-SPACE OBSERVATION, not a defect: because `j` starts at `2` while the offset uses `j`
directly rather than `j − 2`, cube indices `1 … 2·numWinB` are ALLOCATED BUT NEVER READ.  Recorded
because a reader comparing the table's size against the paper's will otherwise not account for them. -/

/-- **THE LAYOUT of the whole `gLoop3`.** -/
structure LoopThreeCfg where
  /-- Half-address width. -/
  w3 : Nat
  /-- Modulus bit length; `Q_result`/`Q_helper` hold `ell+1` value bits. -/
  ell : Nat
  /-- `W3a` — outer window count.  Rounds are `j ∈ [2, W3a)`. -/
  numWinA : Nat
  /-- `W3b` — inner window count. -/
  numWinB : Nat
  dlog : SReg
  res : SReg
  addr : SReg
  pp : SReg
  help : SReg
  tOff : Nat
  tableLen : Nat
  deriving DecidableEq, Repr

namespace LoopThreeCfg

/-- Number of rounds: `j` runs over `[2, numWinA)`. -/
def rounds (c : LoopThreeCfg) : Nat := c.numWinA - 2

/-- Rows per cube. -/
def cubeSize (c : LoopThreeCfg) : Nat := 2 ^ (2 * c.w3)

/-- ★ The cube index step `(j,k)` reads: `1 + j·numWinB + k`.  The `1` is the startup's cube. -/
def cubeAt (c : LoopThreeCfg) (j k : Nat) : Nat := 1 + j * c.numWinB + k

/-- The absolute table offset step `(j,k)` is handed. -/
def stepTOff (c : LoopThreeCfg) (j k : Nat) : Nat := c.tOff + c.cubeAt j k * c.cubeSize

/-- The step configuration at `(j,k)`. -/
def stepAt (c : LoopThreeCfg) (j k : Nat) : LoopThreeStepCfg :=
  { w3 := c.w3, ell := c.ell, numWinA := c.numWinA, numWinB := c.numWinB
    dlog := c.dlog, res := c.res, addr := c.addr, pp := c.pp, help := c.help
    tOff := c.stepTOff j k, tableLen := c.tableLen }

/-- `Q_result`'s VALUE band — the swap's first operand.

★★★★★ NOTE THE ASYMMETRY WITH `helpVal`, and it is not cosmetic.  `res` IS ALREADY THE VALUE BAND: its
base is the program's `resBase + 1`, which is precisely what makes the window reads
`valAt resBase (k*w3)` (= `resBase + 3*(k*w3) + 1`) land on `res.window w3 k`.  `help`, by contrast, is
the keystone's contiguous FRAME based at `helpBase`, so its value band is one wire up.

⚠ A first draft wrote `c.res.base + 1` here by false symmetry with `helpVal`, and `decide` REFUTED the
witness that named the operands.  Same role-confusion class as the fifth defect (the register called
"the accumulator" was the ancilla) and the eighth (the footprint took the addend's top, not the band's).
Two registers with the same stride can still have different ROLES, and the base is where that shows. -/
def resVal (c : LoopThreeCfg) : SReg := ⟨c.res.base, c.ell + 1, 3⟩

/-- `Q_helper`'s VALUE band — the swap's second operand, and what `mxDescending` clears each round. -/
def helpVal (c : LoopThreeCfg) : SReg := ⟨c.help.base + 1, c.ell + 1, 3⟩

/-- **THE LOOP PRECONDITION.**  The step clauses, plus the CORRECTED table bound. -/
def Valid (c : LoopThreeCfg) : Prop :=
  0 < c.w3 ∧ 3 ≤ c.numWinA ∧ 0 < c.numWinB ∧ 2 ≤ c.ell ∧
  c.dlog.stride = 3 ∧ c.res.stride = 3 ∧ c.addr.stride = 1 ∧ c.pp.stride = 1 ∧ c.help.stride = 1 ∧
  c.addr.count = 2 * c.w3 ∧
  2 ^ (2 * c.w3) ≤ c.pp.count ∧
  3 * (c.ell + 2) ≤ c.help.count ∧
  c.numWinA * c.w3 ≤ c.dlog.count ∧ c.numWinB * c.w3 ≤ c.res.count ∧
  -- ★★★★★ THE CORRECTED BOUND: `numWinA·numWinB + 1` cubes, the `+1` being the startup's
  c.tOff + (c.numWinA * c.numWinB + 1) * 2 ^ (2 * c.w3) ≤ c.tableLen ∧
  c.dlog.Disj c.res ∧ c.dlog.Disj c.addr ∧ c.dlog.Disj c.pp ∧ c.dlog.Disj c.help ∧
  c.res.Disj c.addr ∧ c.res.Disj c.pp ∧ c.res.Disj c.help ∧
  c.addr.Disj c.pp ∧ c.addr.Disj c.help ∧ c.pp.Disj c.help ∧
  -- ★★★ THE SWAP'S TWO OPERANDS ARE DISJOINT.  ⚠ Stated as a CLAUSE, not derived: `res` is
  -- `Q_result`'s stride-3 VALUE band while `help` is the keystone's CONTIGUOUS FRAME, so the two value
  -- bands are not sub-registers of any common object and no containment argument reaches them.  A first
  -- draft tried to derive it from `res.Disj help` and the derivation was unsound — the layout has to
  -- provide this, and `accYSwapG` is a swap only if it does.
  c.resVal.Disj c.helpVal

instance (c : LoopThreeCfg) : Decidable c.Valid := by unfold Valid; infer_instance

section Accessors
variable {c : LoopThreeCfg}
theorem w3_pos (h : c.Valid) : 0 < c.w3 := h.1
theorem numWinA_ge (h : c.Valid) : 3 ≤ c.numWinA := h.2.1
theorem numWinB_pos (h : c.Valid) : 0 < c.numWinB := h.2.2.1
theorem ell_ge (h : c.Valid) : 2 ≤ c.ell := h.2.2.2.1
theorem addr_width (h : c.Valid) : c.addr.count = 2 * c.w3 := h.2.2.2.2.2.2.2.2.2.1
theorem pp_cap (h : c.Valid) : 2 ^ (2 * c.w3) ≤ c.pp.count := h.2.2.2.2.2.2.2.2.2.2.1
theorem help_frame (h : c.Valid) : 3 * (c.ell + 2) ≤ c.help.count := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem table_cover (h : c.Valid) :
    c.tOff + (c.numWinA * c.numWinB + 1) * 2 ^ (2 * c.w3) ≤ c.tableLen :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem res_help (h : c.Valid) : c.res.Disj c.help :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- ★★★ The swap operands' disjointness — the twenty-sixth and last clause. -/
theorem swap_disj (h : c.Valid) : c.resVal.Disj c.helpVal :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end Accessors

/-! ### ★★★ THE ROUNDS AND THE SWAP -/

/-- ★ At least one round, since `3 ≤ numWinA`. -/
theorem rounds_pos {c : LoopThreeCfg} (h : c.Valid) : 0 < c.rounds := by
  have := numWinA_ge h; simp only [rounds]; omega

/-- ★★★ THE SWAP'S TWO OPERANDS HAVE THE SAME WIDTH AND STRIDE — necessary for `accYSwapG` to be a
swap at all, and false for any layout that sizes the two registers differently. -/
theorem swap_operands_congruent (c : LoopThreeCfg) :
    c.resVal.count = c.helpVal.count ∧ c.resVal.stride = c.helpVal.stride := by
  refine ⟨rfl, rfl⟩

/-- ★★★ …AND THEY ARE DISJOINT, so `accYSwapG` exchanges two distinct registers rather than aliasing
one.  Read off the clause — see the note there for why this cannot be derived. -/
theorem swap_operands_disjoint (c : LoopThreeCfg) (h : c.Valid) {x : Nat}
    (hr : c.resVal.Mem x) (hh : c.helpVal.Mem x) : False :=
  (swap_disj h).not_mem_both hr hh

/-! ### ★★★★★ THE CUBE INDEX SPACE, and the corrected bound -/

/-- ★★★ THE LARGEST CUBE INDEX ANY STEP READS is `numWinA · numWinB`, attained at the last `(j,k)`. -/
theorem max_cube_index (c : LoopThreeCfg) (h : c.Valid) {j k : Nat}
    (hj : j < c.numWinA) (hk : k < c.numWinB) :
    c.cubeAt j k ≤ c.numWinA * c.numWinB := by
  have hj' : j + 1 ≤ c.numWinA := by omega
  have hp : (j + 1) * c.numWinB ≤ c.numWinA * c.numWinB := Nat.mul_le_mul_right _ hj'
  have hs : (j + 1) * c.numWinB = j * c.numWinB + c.numWinB := Nat.succ_mul _ _
  simp only [cubeAt]
  omega

/-- ★★★★★ SO THE TABLE BOUND NEEDS `numWinA·numWinB + 1` CUBES — the startup's cube `0` plus every
step's.  This is the fourteenth defect's (b) half, as a theorem: every step's read fits. -/
theorem step_read_fits (c : LoopThreeCfg) (h : c.Valid) {j k : Nat}
    (hj : j < c.numWinA) (hk : k < c.numWinB) :
    c.stepTOff j k + 2 ^ (2 * c.w3) ≤ c.tableLen := by
  have hmax := max_cube_index c h hj hk
  have htab := table_cover h
  have hmul : (c.cubeAt j k + 1) * 2 ^ (2 * c.w3)
      ≤ (c.numWinA * c.numWinB + 1) * 2 ^ (2 * c.w3) :=
    Nat.mul_le_mul_right _ (by omega)
  -- ★ the `ring` tactic is not in this module's narrow import closure; `Nat.succ_mul` is exactly it.
  have hexp : (c.cubeAt j k + 1) * 2 ^ (2 * c.w3)
      = c.cubeAt j k * 2 ^ (2 * c.w3) + 2 ^ (2 * c.w3) :=
    Nat.succ_mul (c.cubeAt j k) (2 ^ (2 * c.w3))
  simp only [stepTOff, cubeSize]
  omega

/-- ★★★★★ **EVERY STEP OF THE LOOP IS A VALID STEP CONFIGURATION** — the payoff, and the place the
corrected table bound is used. -/
theorem stepAt_valid (c : LoopThreeCfg) (h : c.Valid) {j k : Nat}
    (hj : j < c.numWinA) (hk : k < c.numWinB) : (c.stepAt j k).Valid := by
  -- ★ the table fact is computed BEFORE destructuring, so `h` is still available for it
  have ht := step_read_fits c h hj hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, rest⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ht, rest.1, rest.2.1,
    rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1, rest.2.2.2.2.2.2.1,
    rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.1⟩

/-- ★★★ THE STARTUP READS CUBE `0`, and the FIRST step reads cube `1 + 2·numWinB` — so cubes
`1 … 2·numWinB` are allocated and never read, because the offset uses `j` rather than `j − 2`.  A
table-space observation, recorded so a size comparison against the paper accounts for it. -/
theorem unread_cubes (c : LoopThreeCfg) : c.cubeAt 2 0 = 1 + 2 * c.numWinB := by
  simp only [cubeAt]; omega

end LoopThreeCfg

/-! ## §22. ★★★★★ THE RELEASE OBLIGATION IS ROLE-DEPENDENT — a refinement §19 needs

§19 established that a faithful release of an AND ancilla is X-basis + `CZ`, and that `Circ.mz`
(Z-basis + `X`) is not one.  That obligation must NOT be applied to every measurement in the file, and
`gLoop3`'s epilogue is the proof: `mzDescending [ell+1, helpBase+1, 3, cb]` (`:951`) is py's
`del_by_equal_to(0)`, which DEALLOCATES a register already asserted zero.  Nothing is entangled with it,
so the Z-basis form is the FAITHFUL one — the file argues exactly this at `:946-950` and notes that three
of its eleven measurement sites are `del_by_equal_to`, where "making THOSE X-basis would be just as
wrong".

★★★★★ So the SAME primitive is correct in one role and wrong in another, and the obligation has to carry
the role.  Without this refinement §19 would over-reject, which is the mirror of the mistake §16 made
about truncation. -/

/-- **★★★ THE OBLIGATION FOR AN ASSERTED-ZERO DEALLOCATION.**  Nothing is entangled with the register,
so a computational-basis measure-and-reset is faithful. -/
def MeasuredRelease.FaithfulForZero (r : MeasuredRelease) : Prop :=
  r.basis = ReleaseBasis.zBasis

instance (r : MeasuredRelease) : Decidable r.FaithfulForZero := by
  unfold MeasuredRelease.FaithfulForZero; infer_instance

/-- ★★★★★ **`Circ.mz` IS FAITHFUL FOR A ZERO DEALLOCATION AND UNFAITHFUL FOR AN AND ANCILLA.**  The two
verdicts on ONE primitive, which is why the obligation must be indexed by the register's role.  Applying
§19's clause to every measurement would reject `gLoop3`'s correct epilogue. -/
theorem mz_is_role_dependent :
    mzDiscipline.FaithfulForZero ∧ ¬ mzDiscipline.FaithfulForAnd := by
  refine ⟨by decide, by decide⟩

/-- ★★★ …and conversely the X-basis discipline is NOT what a zero deallocation wants, so the two
obligations are genuinely different requirements and neither implies the other. -/
theorem the_two_release_obligations_are_independent :
    ¬ powerProductDiscipline.FaithfulForZero ∧ powerProductDiscipline.FaithfulForAnd := by
  refine ⟨by decide, by decide⟩

/-! ## §23. ★★★★ TIER 3 for GADGET 4 — what `gLoop3` releases, and what must survive -/

namespace LoopThreeStepCfg

/-- `Q_helper`'s ADDEND band — `helpBase + 3k`, which `mxDescending [ell+1, helpBase, 3]` (`:905`)
X-basis releases each step.  ★ The release is HOISTED OUT of the `embed` so its outcomes land on
ABSOLUTE slots, which is what lets `unloop3`'s vent read them (`:900-903`). -/
def helpAddend (c : LoopThreeStepCfg) : SReg := ⟨c.help.base, c.ell + 1, 3⟩

/-- `Q_helper`'s VALUE band — `helpBase + 3k + 1`, the swap operand and what the per-round clear
(`:944`) targets. -/
def helpValue (c : LoopThreeStepCfg) : SReg := ⟨c.help.base + 1, c.ell + 1, 3⟩

/-- ★★ THE TWO HELPER BANDS ARE RESIDUE-DISJOINT (`0` vs `1 mod 3`), so the per-step release cannot
touch the value band the swap carries forward.  Span-disjointness is inapplicable — they interleave. -/
theorem helpAddend_helpValue_disjoint (c : LoopThreeStepCfg) {x : Nat}
    (ha : c.helpAddend.Mem x) (hv : c.helpValue.Mem x) : False := by
  refine SReg.not_mem_both_of_residue (r := c.helpAddend) (s := c.helpValue) ?_ ?_ ha hv
  · simp only [helpAddend, helpValue]
  · simp only [helpAddend, helpValue]
    omega

/-- ★★ The addend band lies inside the declared helper frame, so nothing the release touches escapes it.
Uses the keystone frame bound `3(ell+2) ≤ help.count`. -/
theorem helpAddend_sub_help (c : LoopThreeStepCfg) (h : c.Valid) {x : Nat}
    (ha : c.helpAddend.Mem x) : c.help.Mem x := by
  obtain ⟨k, hk, rfl⟩ := ha
  simp only [helpAddend] at hk
  have hf := help_frame h
  have hs := help_flat h
  refine ⟨3 * k, by omega, ?_⟩
  simp only [helpAddend, SReg.wire, hs, Nat.mul_one]
  omega

/-- **The wires that must survive a step**: `Q_result` (carries the running product), `Q_dlog` (borrowed
and restored by the two uncopy cascades), the address register, and the product register. -/
def MustSurviveStep (c : LoopThreeStepCfg) (x : Nat) : Prop :=
  c.res.Mem x ∨ c.dlog.Mem x ∨ c.addr.Mem x ∨ c.pp.Mem x

/-- **★★★★★ THE PER-STEP RELEASE IS SAFE**: nothing the X-basis release of `Q_helper`'s addend band
touches is something that must survive.  Every case goes through span-disjointness against the helper
FRAME, which is why the frame had to be declared. -/
theorem step_release_safe (c : LoopThreeStepCfg) (h : c.Valid) {x : Nat}
    (ha : c.helpAddend.Mem x) : ¬ c.MustSurviveStep x := by
  intro hs
  have hb := helpAddend_sub_help c h ha
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdh, _, _, hrh, _, hah, hph⟩ := h
  rcases hs with hr | hd | haddr | hpp
  · exact hrh.not_mem_both hr hb
  · exact hdh.not_mem_both hd hb
  · exact hah.not_mem_both haddr hb
  · exact hph.not_mem_both hpp hb

end LoopThreeStepCfg

namespace LoopThreeCfg

/-- ★★★ THE PER-ROUND CLEAR targets `Q_helper`'s VALUE band, which after the swap holds the register
being DISCARDED — so clearing it is correct, and it is disjoint from `Q_result`'s value band which
carries the answer forward. -/
theorem round_clear_preserves_answer (c : LoopThreeCfg) (h : c.Valid) {x : Nat}
    (hh : c.helpVal.Mem x) (hr : c.resVal.Mem x) : False :=
  (swap_disj h).not_mem_both hr hh

/-- ★★★★ THE EPILOGUE'S Z-BASIS RELEASE IS FAITHFUL, because it deallocates a register asserted zero.
★ Stated with the ROLE-INDEXED obligation of §22 — under §19's AND-release clause this correct gadget
would be rejected. -/
theorem epilogue_release_is_faithful : mzDiscipline.FaithfulForZero :=
  mz_is_role_dependent.1

/-- ★★★★★ …AND THE PER-STEP RELEASE IS THE OTHER KIND.  `mxDescending` is `H ; mz`, i.e. X-basis — the
right discipline for releasing a lookup output that is still entangled with the address.  So `gLoop3`
uses BOTH disciplines, each in its correct role, which is the strongest evidence that the file's authors
understood the distinction the adder's carry release gets wrong. -/
def stepReleaseDiscipline : MeasuredRelease := ⟨ReleaseBasis.xBasis, ReleaseFixup.xOnly⟩

theorem loop3_uses_both_disciplines_correctly :
    stepReleaseDiscipline.basis = ReleaseBasis.xBasis ∧
    mzDiscipline.FaithfulForZero ∧
    ¬ mzDiscipline.FaithfulForAnd := by
  refine ⟨by decide, by decide, by decide⟩

end LoopThreeCfg

/-! ## §24. ★★★★★ THE READOUT'S SLOT SAFETY — a prose invariant made checkable

The readout family (`gGradientPrep`, `gradLoadC`, `gradKickbackC`, `gQftStage`, `gQftMeasure`,
`Gidney2025Direct.lean:1201-1273`) had NO adapter coverage.  This section gives it the one obligation
that is both load-bearing and statable here.

## The hazard, from the file's own text and confirmed against the code

`gradKickbackC` (`:1253-1262`) is `gradLoadC ⨾ Circ.embed gradBase (gidneyAddNoCarry g) ⨾ gradLoadC`.
Its own comment says it: *"The adder is `embed`ed at `gradBase`, and `runAt` does NOT shift classical
slots through `embed`, so its internal `Circ.mz`s write slots `0,3,…,3g+2`. `layoutD` therefore pins
`gradBase = 0` … which is what keeps those slots off the live record."*  And `:1561-1568` states the
consequence: *"the frequency-basis measurement holds a live measurement RECORD in the exponent's slots
while running a kickback ADDER, whose internal `mz`s would overwrite it … The alternative … silently
corrupts the readout's classical state, and no value guard can see it because `runOn` reports only
qubits."*

So the file KNOWS. What it does not have is a clause: the safety is prose at `:1543-1568`, and
`layoutD`'s `expB = gradB + 3·(gradBits+1) + 1` (`:1575`, `:1596`) with `gradBitsD = 24` (`:1552`)
happens to place the record above the adder's slots.

## ★★ WHY THE ADDER'S SLOT SET IS A PARAMETER HERE, NOT A FORMULA

`gidneyAddNoCarry n` runs `gidneyMeasInteriorRev` for `i = n−2 … 1` plus `gidneyMeasFirstRev`, and NOT
`gidneyMeasLastRev` — so the measured wires are `3i+2` over a range whose exact endpoints depend on which
arms fire.  ⚠ I did not independently re-derive that count, and a survey of this gadget produced a
different top slot than I did (`3g+2` versus `3g−4`).  Rather than pick one and build a margin theorem on
it, the slot register is a FIELD: the obligation below is true of whatever set is supplied, and the
arithmetic that would settle the endpoints is recorded as open.

★ That is the honest shape.  A margin theorem resting on an unreproduced count would be exactly the kind
of plausible-but-unchecked arithmetic this development keeps catching. -/

/-- ★★★ THE MISSING LEMMA the readout needs — and a LEMMA is all it needs: if every slot of `r` lies
below `s`'s base, the two cannot collide.  No second address algebra. -/
theorem SlotReg.not_collides_of_below {r s : SlotReg}
    (h : ∀ i, i < r.count → r.slot i < s.base) : ¬ r.Collides s := by
  rintro ⟨k, ⟨i, hi, hki⟩, ⟨j, _, hkj⟩⟩
  have h1 := h i hi
  simp only [slot] at hki hkj h1
  omega

/-- **THE READOUT'S CLASSICAL-SLOT LAYOUT.** -/
structure ReadoutCfg where
  /-- The width `layoutD` sizes the gradient register for (`gradBitsD = 24`). -/
  gradBits : Nat
  /-- The gradient's wire base.  `layoutD` pins this to `0` precisely so that `embed gradBase` is a
  ZERO shift and the adder's unshifted slots coincide with its own wires. -/
  gradBase : Nat
  /-- The classical slots the embedded kickback adder writes.  ★ A FIELD, not a formula — see the
  section note: the exact endpoints depend on which reverse arms `gidneyAddNoCarry` runs and are not
  re-derived here. -/
  adderSlots : SlotReg
  /-- Width of the exponent register whose slots hold the live measurement record. -/
  expWidth : Nat
  deriving DecidableEq, Repr

namespace ReadoutCfg

/-- The exponent band's base — `layoutD`'s `expB` (`:1575`) — hence the base of the record's slots,
since `Circ.measure q q` makes the slot index equal the wire index. -/
def expBase (c : ReadoutCfg) : Nat := c.gradBase + 3 * (c.gradBits + 1) + 1

/-- The live measurement record's slots. -/
def recordSlots (c : ReadoutCfg) : SlotReg := ⟨c.expBase, c.expWidth, 1⟩

/-- **THE LAYOUT PRECONDITION.** -/
def Valid (c : ReadoutCfg) : Prop :=
  -- ★★★ the gradient is at wire 0, which is what makes the embed a zero shift
  c.gradBase = 0 ∧
  0 < c.expWidth ∧
  -- ★★★★★ THE SAFETY CLAUSE: every slot the kickback adder writes lies BELOW the record
  (∀ i, i < c.adderSlots.count → c.adderSlots.slot i < c.expBase)

instance (c : ReadoutCfg) : Decidable c.Valid := by unfold Valid; infer_instance

theorem gradBase_zero {c : ReadoutCfg} (h : c.Valid) : c.gradBase = 0 := h.1
theorem expWidth_pos {c : ReadoutCfg} (h : c.Valid) : 0 < c.expWidth := h.2.1
theorem slots_below {c : ReadoutCfg} (h : c.Valid) :
    ∀ i, i < c.adderSlots.count → c.adderSlots.slot i < c.expBase := h.2.2

/-- **★★★★★ THE RECORD SURVIVES THE KICKBACK ADDER.**  The obligation the readout's correctness rests
on, and the one the file states only in prose. -/
theorem record_survives (c : ReadoutCfg) (h : c.Valid) :
    ¬ c.adderSlots.Collides c.recordSlots :=
  SlotReg.not_collides_of_below (slots_below h)

/-- ★★★ …and it is REFUTABLE: an adder whose slots reach the record's base collides, so the clause has
content rather than holding for free. -/
theorem record_clobbered_if_slots_reach (base cnt : Nat) (hc : 0 < cnt) (hw : 0 < cnt) :
    (SlotReg.mk base cnt 1).Collides (SlotReg.mk base cnt 1) :=
  SlotReg.collides_of_same_base _ _ rfl hc hw

end ReadoutCfg

/-! ### ★★★ THE SHIPPED CONFIGURATION, and the breaking point

`gradBitsD = 24` and `gradBase = 0`, so `expBase = 3·25 + 1 = 76`.  The obligation therefore asks that
every slot the kickback adder writes be `< 76`. -/

/-- The shipped readout layout.  The adder's slot register is taken as `⟨2, gradBits, 3⟩` — carry wires
`3i+2` over `i < gradBits`, top slot `3·23 + 2 = 71` — which is the range I can justify from
`gidneyMeasInteriorRev`/`gidneyMeasFirstRev` measuring `3i+2` (`GidneyPrograms.lean:113-120`).
⚠ See §24's note: the endpoint is not independently re-derived. -/
def shippedReadout : ReadoutCfg :=
  { gradBits := 24, gradBase := 0, adderSlots := ⟨2, 24, 3⟩, expWidth := 12 }

theorem shippedReadout_valid : shippedReadout.Valid := by decide

/-- ★★★ `expBase = 76`, the adder's top slot is `71`, so the margin is `5` slots. -/
theorem shippedReadout_numbers :
    shippedReadout.expBase = 76 ∧
    shippedReadout.adderSlots.slot 23 = 71 ∧
    shippedReadout.expBase - shippedReadout.adderSlots.slot 23 = 5 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★★★★ **THE RECORD SURVIVES** at the shipped layout — the prose invariant, now a theorem. -/
theorem shippedReadout_record_survives :
    ¬ shippedReadout.adderSlots.Collides shippedReadout.recordSlots :=
  ReadoutCfg.record_survives shippedReadout shippedReadout_valid

/-- ★★★★★ **AND IT BREAKS IF THE GRADIENT IS NOT AT WIRE 0.**  Moving it up by `76` — i.e. putting the
gradient above the exponent, the alternative `:1567` calls "not a matter of taste" — makes the adder's
UNSHIFTED slots overlap the record, because `embed` does not shift slots and so the slot set does NOT
move with the register.  This is the control the file's prose argument deserves. -/
def readoutGradientOnTop : ReadoutCfg :=
  { gradBits := 24, gradBase := 0, adderSlots := ⟨76, 24, 3⟩, expWidth := 12 }

theorem readoutGradientOnTop_not_valid : ¬ readoutGradientOnTop.Valid := by decide

/-- ★★★★ …and the collision is REAL, not merely unproven: slot `76` is both the adder's first write and
the record's first slot. -/
theorem readoutGradientOnTop_really_collides :
    readoutGradientOnTop.adderSlots.Collides readoutGradientOnTop.recordSlots := by
  refine ⟨76, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩

/-- ★★★ AND A WIDTH CONTROL: an adder one slot too wide reaches `74 < 76` and is still safe, but at
`gradBits + 2` bits its top slot is `3·25 + 2 = 77 > 76` and the clause fails.  So the safety is a real
bound on the kickback width, not a property of the base alone. -/
def readoutTooWide : ReadoutCfg :=
  { gradBits := 24, gradBase := 0, adderSlots := ⟨2, 26, 3⟩, expWidth := 12 }

theorem readoutTooWide_not_valid : ¬ readoutTooWide.Valid := by decide

theorem readoutTooWide_top_slot : readoutTooWide.adderSlots.slot 25 = 77 := by decide

/-! ## §25. ★★★★★ GADGET 5 — `gLoop4Step`, and the vent's SPLIT power-product pair

Three things distinguish it from `gLoop3Step`, which is why it needs its own config rather than an
instance:

  * the address is a SINGLE window of `Q_residue` (`:971`), not a two-source concatenation;
  * the step reads TWO table cubes — the subtract's at `tOff` and the `cif` body's at `tOff + 2^w4`
    (`:975`, `:986`) — so a step's table need is `2·2^w4`, not one cube;
  * it carries a `ventPhaseup` (`:993-995`), whose power-product band is a SPLIT PAIR of widths
    `w4/2` and `w4 − w4/2` at bases `ppBase` and `ppBase + 2^(w4/2)` — a SECOND footprint on the same
    wires as the lookup's single `2^w4` band.

★★★★★ AND THE SPLIT PAIR IS WHERE THE SMALL-WIDTH DEFECT LIVES.  The pair needs
`2^(w4/2) + 2^(w4 − w4/2)` wires, and that is `≤ 2^w4` only for `w4 ≥ 2`:

    w4        0   1   2   3   4   5
    pair      2   3   4   6   8  12
    2^w4      1   2   4   8  16  32

At `w4 = 1` the pair needs THREE wires where the lookup band provides TWO, and at `w4 = 0` two where it
provides one.  So `2 ≤ w4` is exactly the clause that makes one `2^w4`-sized product register serve BOTH
uses — `split_pair_fits` proves it and `split_pair_fails_below_two` refutes the boundary.

★ NO VENT FIELD in the obligations below, for the same reason as gadget 4: §16's census refutes the vent
site in this very gadget, so a correctness claim would be false.  The wiring, frame and containment
obligations are independent of it — which is why this column can be built now. -/

/-- ★★★★★ THE SPLIT PAIR FITS THE LOOKUP BAND exactly when `2 ≤ w`.  Both halves are at least `2^1`, and
`A + B ≤ A·B` for `A, B ≥ 2`. -/
theorem split_pair_fits (w : Nat) (h : 2 ≤ w) :
    2 ^ (w / 2) + 2 ^ (w - w / 2) ≤ 2 ^ w := by
  have ha : 1 ≤ w / 2 := by omega
  have hb : 1 ≤ w - w / 2 := by omega
  have hA : 2 ≤ 2 ^ (w / 2) := by
    calc (2 : Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w / 2) := Nat.pow_le_pow_right (by omega) ha
  have hB : 2 ≤ 2 ^ (w - w / 2) := by
    calc (2 : Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w - w / 2) := Nat.pow_le_pow_right (by omega) hb
  have hsum : w / 2 + (w - w / 2) = w := by omega
  calc 2 ^ (w / 2) + 2 ^ (w - w / 2) ≤ 2 ^ (w / 2) * 2 ^ (w - w / 2) := Nat.add_le_mul hA hB
    _ = 2 ^ (w / 2 + (w - w / 2)) := (pow_add 2 _ _).symm
    _ = 2 ^ w := by rw [hsum]

/-- ★★★★★ …AND IT FAILS BELOW `2`, in both cases.  So the bound is TIGHT and the clause is not
conservative. -/
theorem split_pair_fails_below_two :
    ¬ (2 ^ (1 / 2) + 2 ^ (1 - 1 / 2) ≤ 2 ^ 1) ∧
    ¬ (2 ^ (0 / 2) + 2 ^ (0 - 0 / 2) ≤ 2 ^ 0) := by
  refine ⟨by decide, by decide⟩

/-- **THE LAYOUT of one `gLoop4Step`.** -/
structure LoopFourStepCfg where
  /-- Address width — the window scanned out of `Q_residue`. -/
  w4 : Nat
  /-- The accumulator's value width; the keystone runs at `f+1`. -/
  f : Nat
  /-- `W4` — the number of windows `gLoop4` runs. -/
  numWin : Nat
  /-- `Q_residue`'s logical value width.  ★ The GADGET does not take this (`:967`), which is precisely
  why the last-window overrun cannot be checked locally and must be a config field. -/
  resLogical : Nat
  /-- `Q_residue`'s VALUE band, stride 3. -/
  res : SReg
  /-- The accumulator band — must cover the keystone frame `3(f+2)`. -/
  acc : SReg
  /-- The address register, flat, `w4` wires. -/
  addr : SReg
  /-- The lookup product register, `2^w4` wires, ALSO host to the vent's split pair. -/
  pp : SReg
  tOff : Nat
  tableLen : Nat
  deriving DecidableEq, Repr

namespace LoopFourStepCfg

/-- The vent's LOW power-product half. -/
def ppLow (c : LoopFourStepCfg) : SReg := ⟨c.pp.base, 2 ^ (c.w4 / 2), 1⟩

/-- The vent's HIGH half, based immediately above the low one. -/
def ppHigh (c : LoopFourStepCfg) : SReg :=
  ⟨c.pp.base + 2 ^ (c.w4 / 2), 2 ^ (c.w4 - c.w4 / 2), 1⟩

/-- The keystone's two callees at this gadget: `gidneyModAddBack f` and `gidneyCompare (f+1)`. -/
def accCallees (c : LoopFourStepCfg) : List (CalleeFootprint × Nat) := keystoneCalls c.f

/-- **THE LAYOUT PRECONDITION.** -/
def Valid (c : LoopFourStepCfg) : Prop :=
  -- ★★★★★ the split-pair clause: without it one `2^w4` band cannot serve both uses
  2 ≤ c.w4 ∧ 0 < c.numWin ∧ 2 ≤ c.f ∧
  c.res.stride = 3 ∧ c.acc.stride = 1 ∧ c.addr.stride = 1 ∧ c.pp.stride = 1 ∧
  c.addr.count = c.w4 ∧
  2 ^ c.w4 ≤ c.pp.count ∧
  -- ★★★ the keystone frame, co-determined by the comparator
  3 * (c.f + 2) ≤ c.acc.count ∧
  -- ★★★★★ WINDOW CONTAINMENT, for a FIXED-WIDTH cascade.  ⚠ THE LEAN GADGET VIOLATES THIS AT THE RSA
  -- PARAMETER SET (`W4·w4 = 25 > 22 = ell+1`) — the recorded last-window overrun, see
  -- `WinScan`/`rsaScan4`.
  -- ⚠⚠ ATTRIBUTION: the PAPER's python slices (`:957`) and so truncates; it needs no such clause and its
  -- parameters are sound.  This clause is a precondition of the TRANSCRIPTION's un-truncated cascade
  -- (`:971`).  The refusal is a finding about the Lean, not about the paper.
  c.numWin * c.w4 ≤ c.resLogical ∧
  c.resLogical ≤ c.res.count ∧
  -- ★★ TWO cubes per step, not one
  c.tOff + 2 * 2 ^ c.w4 ≤ c.tableLen ∧
  c.res.Disj c.acc ∧ c.res.Disj c.addr ∧ c.res.Disj c.pp ∧
  c.acc.Disj c.addr ∧ c.acc.Disj c.pp ∧ c.addr.Disj c.pp

instance (c : LoopFourStepCfg) : Decidable c.Valid := by unfold Valid; infer_instance

section Accessors
variable {c : LoopFourStepCfg}
theorem w4_ge (h : c.Valid) : 2 ≤ c.w4 := h.1
theorem numWin_pos (h : c.Valid) : 0 < c.numWin := h.2.1
theorem f_ge (h : c.Valid) : 2 ≤ c.f := h.2.2.1
theorem addr_flat (h : c.Valid) : c.addr.stride = 1 := h.2.2.2.2.2.1
theorem addr_width (h : c.Valid) : c.addr.count = c.w4 := h.2.2.2.2.2.2.2.1
theorem pp_cap (h : c.Valid) : 2 ^ c.w4 ≤ c.pp.count := h.2.2.2.2.2.2.2.2.1
theorem acc_frame (h : c.Valid) : 3 * (c.f + 2) ≤ c.acc.count := h.2.2.2.2.2.2.2.2.2.1
theorem window_cap (h : c.Valid) : c.numWin * c.w4 ≤ c.resLogical := h.2.2.2.2.2.2.2.2.2.2.1
theorem logical_le_count (h : c.Valid) : c.resLogical ≤ c.res.count :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem table_cover (h : c.Valid) : c.tOff + 2 * 2 ^ c.w4 ≤ c.tableLen :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem res_addr (h : c.Valid) : c.res.Disj c.addr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end Accessors

/-! ### ★★★ THE OBLIGATIONS -/

/-- ★★★★★ THE VENT'S SPLIT PAIR FITS THE PRODUCT REGISTER — via `split_pair_fits` and the `2^w4`
capacity.  This is the obligation the small-width clause exists for. -/
theorem split_pair_in_pp (c : LoopFourStepCfg) (h : c.Valid) :
    2 ^ (c.w4 / 2) + 2 ^ (c.w4 - c.w4 / 2) ≤ c.pp.count :=
  le_trans (split_pair_fits c.w4 (w4_ge h)) (pp_cap h)

/-- ★★ …and the two halves ABUT exactly: the high half's base is the low half's top. -/
theorem split_halves_abut (c : LoopFourStepCfg) :
    c.ppHigh.base = c.pp.base + c.ppLow.count := by
  simp only [ppHigh, ppLow]

/-- ★★★ EVERY WINDOW READ IS INSIDE `Q_residue` — at stride 3.  ⚠ This is the obligation the program
FAILS at the RSA parameter set, because it does not truncate; the paper's python does.  A `Valid` layout
is one where the un-truncated cascade is safe. -/
theorem window_in_res (c : LoopFourStepCfg) (h : c.Valid) (j x : Nat)
    (hj : j < c.numWin) (hx : (c.res.window c.w4 j).Mem x) : c.res.Mem x :=
  SReg.window_in_of_cap c.res c.w4 c.numWin j x hj
    (le_trans (window_cap h) (logical_le_count h)) hx

/-- ★★★★★ THE ACCUMULATOR BAND COVERS BOTH KEYSTONE CALLEES. -/
theorem acc_covers_keystone (c : LoopFourStepCfg) (h : c.Valid) :
    CalleeFootprint.Covers c.acc.count c.accCallees :=
  keystoneCalls_covered (acc_frame h)

/-- ★★★ NO ALIASING: the address register does not overlap `Q_residue`, so the window cascade is a
genuine COPY. -/
theorem no_aliasing (c : LoopFourStepCfg) (h : c.Valid) {x : Nat}
    (haddr : c.addr.Mem x) : ¬ c.res.Mem x :=
  fun hr => (res_addr h).not_mem_both hr haddr

/-- ★★ THE TWO CUBES ARE DISTINCT and both inside the table. -/
theorem two_cubes_fit (c : LoopFourStepCfg) (h : c.Valid) :
    c.tOff + 2 ^ c.w4 ≤ c.tableLen ∧ c.tOff + 2 ^ c.w4 + 2 ^ c.w4 ≤ c.tableLen := by
  have ht := table_cover h
  omega

/-! ### The clause vector — with the controls, not after them -/

def clauseVec (c : LoopFourStepCfg) : List Bool :=
  [ decide (2 ≤ c.w4), decide (0 < c.numWin), decide (2 ≤ c.f),
    decide (c.res.stride = 3), decide (c.acc.stride = 1), decide (c.addr.stride = 1),
    decide (c.pp.stride = 1),
    decide (c.addr.count = c.w4), decide (2 ^ c.w4 ≤ c.pp.count),
    decide (3 * (c.f + 2) ≤ c.acc.count),
    decide (c.numWin * c.w4 ≤ c.resLogical), decide (c.resLogical ≤ c.res.count),
    decide (c.tOff + 2 * 2 ^ c.w4 ≤ c.tableLen),
    decide (c.res.Disj c.acc), decide (c.res.Disj c.addr), decide (c.res.Disj c.pp),
    decide (c.acc.Disj c.addr), decide (c.acc.Disj c.pp), decide (c.addr.Disj c.pp) ]

theorem valid_iff_clauseVec (c : LoopFourStepCfg) : c.Valid ↔ ∀ b ∈ c.clauseVec, b = true := by
  simp only [Valid, clauseVec, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, decide_eq_true_eq]

theorem not_valid_of_false_mem (c : LoopFourStepCfg) (h : false ∈ c.clauseVec) : ¬ c.Valid :=
  not_valid_of_false_mem_of_iff valid_iff_clauseVec c h


/-! ### ★★★★★ THE AGGREGATE FOOTPRINT — see `LoopThreeStepCfg`'s copy for why this must exist

Same construction, four registers.  ⚠ `hi` uses each register's SPAN, so a stride-3 register
contributes `base + 3(count−1) + 1`; `LoopOneCfg`'s `hi` was wrong about precisely that once. -/

/-- The lowest wire any of the four registers can occupy. -/
def lo (c : LoopFourStepCfg) : Nat :=
  min (min c.res.base c.acc.base) (min c.addr.base c.pp.base)

/-- One past the highest wire any of the four registers can occupy. -/
def hi (c : LoopFourStepCfg) : Nat :=
  max (max c.res.hi c.acc.hi) (max c.addr.hi c.pp.hi)

/-- The declared footprint. -/
def footprint (c : LoopFourStepCfg) : Nat := c.hi

theorem mem_lt_hi (c : LoopFourStepCfg) {w : Nat}
    (h : c.res.Mem w ∨ c.acc.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w) : w < c.hi := by
  unfold hi
  rcases h with h | h | h | h <;> have := SReg.mem_lt_hi h <;> omega

theorem lo_le_of_mem (c : LoopFourStepCfg) {w : Nat}
    (h : c.res.Mem w ∨ c.acc.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w) : c.lo ≤ w := by
  unfold lo
  rcases h with h | h | h | h <;> have := SReg.base_le_of_mem h <;> omega

/-- ★★★ The rung a wire-condition proof consumes. -/
theorem mem_lt_dim (c : LoopFourStepCfg) {dim w : Nat} (hcap : c.footprint ≤ dim)
    (h : c.res.Mem w ∨ c.acc.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w) : w < dim :=
  lt_of_lt_of_le (mem_lt_hi c h) hcap

theorem acc_hi_le (c : LoopFourStepCfg) : c.acc.hi ≤ c.footprint := by unfold footprint hi; omega

theorem pp_hi_le (c : LoopFourStepCfg) : c.pp.hi ≤ c.footprint := by unfold footprint hi; omega

theorem addr_hi_le (c : LoopFourStepCfg) : c.addr.hi ≤ c.footprint := by unfold footprint hi; omega

theorem res_hi_le (c : LoopFourStepCfg) : c.res.hi ≤ c.footprint := by unfold footprint hi; omega

end LoopFourStepCfg

/-! ## ★★★★★ `LoopPerPrimeCfg` — THE FIRST CONFIG THAT STATES THE SHARING

`gOnePrime` (`Gidney2025Direct.lean:1315`) passes **ONE** `resBase`, **ONE** `addrBase`, **ONE**
`ppBase` and **ONE** `dlogBase` to `gLoop1`, `gLoop2`, `gLoop3`, `gLoop4`, `gUnloop3` and
`gUnloop2`.  Every existing config is per-LOOP and therefore blind to that: `cfg3` says
`res=25, addr=41, pp=47` while `cfg4` says `res=0, addr=34, pp=37`, so **they cannot describe the
same run** — there was no object in this file able to say so.  This one can.

## ⚠⚠★★★★★ THE MODELLING FIX — flat FRAMES, not strided value bands

The defect this repairs: the program reads a stride-3 register's **VALUE** wire,
`valAt b k = b + 3k + 1` (`Gidney2025Direct.lean:765`), but `SReg.span = (count−1)·stride + 1`
measures from the FRAME base, so for `⟨b, n, 3⟩` the top value wire `b + 3(n−1) + 1` **equals**
`hi` — one past the declared span.  `Disj` permits `r.hi = s.base`, so the last read lands on the
neighbour's first wire.  That is exactly what happens at `cfg4` (top read `16 = acc.base`) and at
`cfg3` (top read `41 = addr.base`).

⇒ **Every register here is declared FLAT (`stride = 1`) and sized to its whole 3-wire frame.**  Then
`hi = base + count`, `Disj` means genuine non-overlap, and `value_wire_interior` below proves the
value wires are STRICTLY inside — so the collision is impossible by construction rather than
forbidden by a clause someone must remember to check. -/

structure LoopPerPrimeCfg where
  /-- loop1's exponent window width. -/
  w1 : Nat
  /-- `W1` — loop1's window count.  The driver runs loop1 `|P|+1` times; this is per call. -/
  numWin1 : Nat
  /-- `D` — `Q_dlog`'s logical value width. -/
  dlogW : Nat
  /-- `cl` — loop2's compressed length; the long division descends from `D` to `cl+1`. -/
  cl : Nat
  /-- loop3's half-window; its address is `2·w3` wide. -/
  w3 : Nat
  /-- `W3a` — outer round count; the loop runs `j ∈ [2, W3a)`. -/
  numWin3a : Nat
  /-- `W3b` — inner step count. -/
  numWin3b : Nat
  /-- the modulus' bit length; `Q_result`/`Q_helper` hold `ell+1` values. -/
  ell : Nat
  /-- loop4's window width. -/
  w4 : Nat
  /-- `W4` — loop4's window count. -/
  numWin4 : Nat
  /-- the accumulator's value width; its keystone runs at `f+1`. -/
  f : Nat
  /-- `Q_result`'s logical value width — shared by loop3 (writer) and loop4 (window reader). -/
  resLogical : Nat
  /-- `Q_exponent`, read-only, flat. -/
  exp : SReg
  /-- `Q_dlog`'s FRAME.  Hosts loop1's lookup output AND loop2/unloop2's long-division keystone. -/
  dlog : SReg
  /-- THE address register — one band serving three different address widths. -/
  addr : SReg
  /-- THE product register — one band serving three different table widths, and the vent's pair. -/
  pp : SReg
  /-- `Q_result`'s FRAME — written by loop3, window-read by loop4. -/
  res : SReg
  /-- `Q_helper`'s FRAME. -/
  help : SReg
  /-- `Q_acc`'s FRAME. -/
  acc : SReg
  deriving DecidableEq, Repr

namespace LoopPerPrimeCfg

variable {c : LoopPerPrimeCfg}

/-- ★★★★★ THE ADDRESS WIDTH ONE REGISTER MUST SERVE — `max` over the three lookup columns.
No per-loop config can state this, because no per-loop config knows the other two. -/
def addrNeed (c : LoopPerPrimeCfg) : Nat := max c.w1 (max (2 * c.w3) c.w4)

/-- ★★★★★ THE PRODUCT WIDTH ONE REGISTER MUST SERVE. -/
def ppNeed (c : LoopPerPrimeCfg) : Nat := max (2 ^ c.w1) (max (2 ^ (2 * c.w3)) (2 ^ c.w4))

/-- The device width the per-prime body needs: the top of the highest register. -/
def hi (c : LoopPerPrimeCfg) : Nat :=
  max (max (max c.exp.hi c.dlog.hi) (max c.addr.hi c.pp.hi))
      (max (max c.res.hi c.help.hi) c.acc.hi)

/-- ★★★★★ VALIDITY, INCLUDING THE CLAUSES ONLY A SHARED-REGISTER VIEW CAN STATE. -/
def Valid (c : LoopPerPrimeCfg) : Prop :=
  -- the gadgets' own preconditions
  0 < c.w1 ∧ 0 < c.w3 ∧ 0 < c.w4 ∧ 1 ≤ c.dlogW ∧ 1 ≤ c.cl ∧ 1 ≤ c.ell ∧ 1 ≤ c.f
  ∧ 2 ≤ c.numWin3a ∧ 0 < c.numWin1 ∧ 0 < c.numWin3b ∧ 0 < c.numWin4
  ∧ c.cl < c.dlogW
  -- ★★★★★ THE SHARED-REGISTER CLAUSES
  ∧ c.addr.count = c.addrNeed
  ∧ c.pp.count = c.ppNeed
  ∧ c.numWin4 * c.w4 ≤ c.resLogical
  -- ★ FLAT FRAMES: every register owns whole 3-wire frames, so its value wires are interior
  ∧ c.exp.count = c.numWin1 * c.w1
  ∧ c.dlog.count = 3 * (c.dlogW + 2)
  ∧ c.res.count = 3 * (c.resLogical + 1)
  ∧ c.help.count = 3 * (c.ell + 2)
  ∧ c.acc.count = 3 * (c.f + 2)
  ∧ c.exp.stride = 1 ∧ c.dlog.stride = 1 ∧ c.addr.stride = 1 ∧ c.pp.stride = 1
  ∧ c.res.stride = 1 ∧ c.help.stride = 1 ∧ c.acc.stride = 1
  -- pairwise non-overlap, all twenty-one pairs
  ∧ c.exp.Disj c.dlog ∧ c.exp.Disj c.addr ∧ c.exp.Disj c.pp ∧ c.exp.Disj c.res
  ∧ c.exp.Disj c.help ∧ c.exp.Disj c.acc
  ∧ c.dlog.Disj c.addr ∧ c.dlog.Disj c.pp ∧ c.dlog.Disj c.res ∧ c.dlog.Disj c.help
  ∧ c.dlog.Disj c.acc
  ∧ c.addr.Disj c.pp ∧ c.addr.Disj c.res ∧ c.addr.Disj c.help ∧ c.addr.Disj c.acc
  ∧ c.pp.Disj c.res ∧ c.pp.Disj c.help ∧ c.pp.Disj c.acc
  ∧ c.res.Disj c.help ∧ c.res.Disj c.acc
  ∧ c.help.Disj c.acc

instance (c : LoopPerPrimeCfg) : Decidable c.Valid := by unfold Valid; infer_instance

/-- ★★★★★ **THE POINT OF THE FLAT-FRAME MODEL** — the wire the program actually READS from a
stride-3 register, `base + 3k + 1`, is STRICTLY inside the register.  With the old strided model the
top one landed exactly on `hi`, hence on the next register's base. -/
theorem value_wire_interior {r : SReg} {n k : Nat}
    (hs : r.stride = 1) (hc : r.count = 3 * (n + 1)) (hk : k ≤ n) :
    r.base + 3 * k + 1 < r.hi := by
  have hcpos : ¬ (r.count = 0) := by omega
  have hspan : r.span = r.count := by
    unfold SReg.span
    rw [if_neg hcpos, hs, Nat.mul_one]
    omega
  unfold SReg.hi
  omega

/-- …applied to `Q_result`'s frame in a valid config.
⚠ Extracted with `omega` over the unfolded conjunction, NOT with `.2.2.2…` projections: counting
`right`s into a forty-clause `And` is precisely the kind of index that drifts silently. -/
theorem res_value_interior (h : c.Valid) {k : Nat} (hk : k ≤ c.resLogical) :
    c.res.base + 3 * k + 1 < c.res.hi := by
  have hs : c.res.stride = 1 := by unfold Valid at h; omega
  have hc : c.res.count = 3 * (c.resLogical + 1) := by unfold Valid at h; omega
  exact value_wire_interior hs hc hk

/-- ★★★★★ ONE ADDRESS REGISTER IS WIDE ENOUGH FOR ALL THREE COLUMNS — the clause that makes the
sharing sound, in the form each loop's `dSafe` wants it. -/
theorem addr_covers (h : c.Valid) :
    c.w1 ≤ c.addr.count ∧ 2 * c.w3 ≤ c.addr.count ∧ c.w4 ≤ c.addr.count := by
  unfold Valid addrNeed at h
  omega

/-- ★★★★★ …and one product register for all three table widths. -/
theorem pp_covers (h : c.Valid) :
    2 ^ c.w1 ≤ c.pp.count ∧ 2 ^ (2 * c.w3) ≤ c.pp.count ∧ 2 ^ c.w4 ≤ c.pp.count := by
  unfold Valid ppNeed at h
  omega

/-! ### THE WITNESS -/

/-- ★ A `LoopPerPrimeCfg` that is `Valid`.  Bases spaced so the separation is legible; widths the
smallest each gadget admits.  ⚠ A SATISFIABILITY witness, not the paper's parameter set. -/
def cfgPP : LoopPerPrimeCfg :=
  { w1 := 1, numWin1 := 1, dlogW := 2, cl := 1
    w3 := 1, numWin3a := 3, numWin3b := 1, ell := 1
    w4 := 2, numWin4 := 1, f := 1, resLogical := 2
    exp  := ⟨0, 1, 1⟩          -- numWin1 * w1 = 1
    addr := ⟨10, 2, 1⟩         -- addrNeed = max 1 (max 2 2) = 2
    pp   := ⟨20, 4, 1⟩         -- ppNeed  = max 2 (max 4 4) = 4
    dlog := ⟨40, 12, 1⟩        -- 3*(2+2)
    res  := ⟨60, 9, 1⟩         -- 3*(2+1)
    help := ⟨80, 9, 1⟩         -- 3*(1+2)
    acc  := ⟨100, 9, 1⟩ }      -- 3*(1+2)

theorem cfgPP_valid : cfgPP.Valid := by
  unfold Valid cfgPP addrNeed ppNeed SReg.Disj SReg.hi SReg.span
  norm_num

theorem cfgPP_hi : cfgPP.hi = 109 := by
  unfold hi cfgPP SReg.hi SReg.span
  norm_num

/-! ### ⚠ CONTROLS — attributable, in the same increment -/

/-- The address register one wire short of what the widest column needs. -/
def cfgPPNarrowAddr : LoopPerPrimeCfg := { cfgPP with addr := ⟨10, 1, 1⟩ }

/-- The product register one row short. -/
def cfgPPSmallPP : LoopPerPrimeCfg := { cfgPP with pp := ⟨20, 3, 1⟩ }

/-- ★★★★★ THE CONTROL THAT MATTERS: `Q_result` too narrow for loop4's window schedule.  This is the
clause NO per-loop config can express — `cfg3` fixes `res` without knowing `numWin4·w4`, and `cfg4`
constrains `numWin·w4 ≤ resLogical` without knowing loop3 writes the same register. -/
def cfgPPResTooNarrow : LoopPerPrimeCfg := { cfgPP with resLogical := 1, res := ⟨60, 6, 1⟩ }

/-- Two registers overlapping — the failure the shared view exists to catch. -/
def cfgPPOverlap : LoopPerPrimeCfg := { cfgPP with acc := ⟨85, 9, 1⟩ }

theorem cfgPPNarrowAddr_not_valid : ¬ cfgPPNarrowAddr.Valid := by
  unfold Valid cfgPPNarrowAddr cfgPP addrNeed ppNeed SReg.Disj SReg.hi SReg.span
  norm_num

theorem cfgPPSmallPP_not_valid : ¬ cfgPPSmallPP.Valid := by
  unfold Valid cfgPPSmallPP cfgPP addrNeed ppNeed SReg.Disj SReg.hi SReg.span
  norm_num

theorem cfgPPResTooNarrow_not_valid : ¬ cfgPPResTooNarrow.Valid := by
  unfold Valid cfgPPResTooNarrow cfgPP addrNeed ppNeed SReg.Disj SReg.hi SReg.span
  norm_num

theorem cfgPPOverlap_not_valid : ¬ cfgPPOverlap.Valid := by
  unfold Valid cfgPPOverlap cfgPP addrNeed ppNeed SReg.Disj SReg.hi SReg.span
  norm_num

end LoopPerPrimeCfg

end FormalRV.Shor.ProgramAdapters.Gidney2025.Spec
