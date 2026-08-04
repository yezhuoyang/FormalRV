/-
  FormalRV.QEC.Semantics.SympGadgetVerifier
  ─────────────────────────────────────────
  **★★★ THE BATCH-GADGET VERIFIER ON THE SYMPLECTIC REPRESENTATION.**

  A retired X-type predecessor carried targets as `BoolVec`s over the data qubits, so an honest
  `Z̄`- or `Ȳ`-type logical measurement is not merely rejected — it is INEXPRESSIBLE.  Cain–Xu's
  instruction set is `Z̄_i P̄` (main.tex:444) and the general scheme it cites (cowtan2025parallel,
  main.tex:439) covers `Ȳ` and mixed `X̄/Z̄`.

  Here a Pauli up to phase on `m` qubits is ONE vector of `2m` bits — the X-sector followed by the
  Z-sector — and commutation is the symplectic form `⟨(x₁|z₁),(x₂|z₂)⟩ = x₁·z₂ + z₁·x₂`.

  ## WHAT THE MOVE BUYS (each is a clause count, not a slogan)

  | X-type verifier | symplectic verifier |
  |---|---|
  | `dataCssOK` + `cssOK` (`mx·mzᵀ = 0`) | `dataIsotropicOK` + `mergedIsotropicOK` — ⚠ these are strictly stronger only because the CARRIER is larger: a `(mx,mz)` pair cannot REPRESENT a merged group with a mixed-type generator, so `orthogonal` is not weaker on CSS input, it is undefined off it.  A surgery seam row `Y₀X₁Z₂·X_anc` is exactly such a generator |
  | `preservesOK` + `preservesZOK` | `preservesOK` — one clause |
  | `noExtraOK` + `noExtraZOK` | `noExtraOK` — one clause, and stated ADDITIVELY so no `Nat` truncation can satisfy it |
  | `freshOK` + `independentOK` | `independentModStabOK` — one clause, and STRICTLY STRONGER (§4) |
  | `targetsAreLogicalOK` | ⚠ retained, see §6: implied by the others but not yet derivable in this repo |
  | — | `ancillaSaturatedOK` — new, and it is what makes `k_merged = k_data − t` a THEOREM |

  13 clauses → 9, with two of the survivors strictly stronger than the pair they replace.

  ## ★★★ THE LEDGER

  `k_ledger` (§3) derives `k_merged + t = k_data` from the clauses.  So the logical-count criterion
  is not a fourteenth clause to be checked — it is the CONSEQUENCE of the nine, which is the honest
  place for it: a checker that also checked `k_merged = k_data − t` would be checking its own
  theorem.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.GF2Rank
import FormalRV.QEC.CSSCode
import FormalRV.QEC.CodeDimension
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Symp

open FormalRV.QEC
open FormalRV.Framework.LDPC

/-! ## §1. THE SYMPLECTIC CARRIER. -/

/-- A phase-free Pauli on `m` qubits: `2*m` bits, the X-sector `x` followed by the Z-sector `z`.
Reusing `BoolVec` keeps every `GF2Rank` primitive (`rank`, `rowReduce`, `inRowspace`) applicable
with no adapter — the whole point of choosing one vector over a pair of matrices. -/
abbrev SPauli := BoolVec

/-- The X-sector of a `2m`-bit symplectic vector. -/
def xs (m : Nat) (v : SPauli) : BoolVec := v.take m
/-- The Z-sector. -/
def zs (m : Nat) (v : SPauli) : BoolVec := v.drop m

/-- **THE SYMPLECTIC FORM** `⟨(x₁|z₁),(x₂|z₂)⟩ = x₁·z₂ + z₁·x₂`, over GF(2).
`false` = the two Paulis commute. -/
def sympBit (m : Nat) (p q : SPauli) : Bool :=
  dotBit (xs m p) (zs m q) != dotBit (zs m p) (xs m q)

/-- The GF(2) inner product is symmetric — the missing companion to `GF2Linear.dotBit_nil_*`. -/
theorem dotBit_comm (a b : BoolVec) : dotBit a b = dotBit b a := by
  have key : ∀ u v : BoolVec,
      (u.zip v).countP (fun p => p.1 && p.2) = (v.zip u).countP (fun p => p.1 && p.2) := by
    intro u
    induction u with
    | nil => intro v; cases v <;> simp
    | cons x xs ih =>
        intro v
        cases v with
        | nil => simp
        | cons y ys => simp [List.countP_cons, ih ys, Bool.and_comm]
  simp [dotBit, key a b]

/-- The form is alternating: every Pauli commutes with itself, for free over GF(2). -/
theorem sympBit_self (m : Nat) (p : SPauli) : sympBit m p p = false := by
  simp [sympBit, dotBit_comm (xs m p) (zs m p)]

/-- **A GENERATOR SET IS ISOTROPIC** — pairwise commuting.  This is the ONE predicate that
replaces the CSS pair `orthogonal hx hz`, and it is strictly stronger: it also constrains
row/row pairs inside a sector, which `orthogonal` structurally cannot see. -/
def isotropic (m : Nat) (S : BoolMat) : Bool :=
  S.all (fun p => S.all (fun q => ! sympBit m p q))

/-- **THE LIFT.**  A `2n`-bit data Pauli, zero-padded over `a` ancilla qubits — SECTOR BY SECTOR.
⚠ This is where a naive port of `liftTarget` (`v ++ zero_vec a`) is silently wrong: appending
would shift the whole Z-sector into the ancilla's X columns. -/
def liftS (n a : Nat) (v : SPauli) : SPauli :=
  (xs n v ++ zero_vec a) ++ (zs n v ++ zero_vec a)

/-- **THE ANCILLA COLUMNS** of a `2m`-bit merged row: the ancilla X-slice and Z-slice, again
sector by sector. -/
def ancPart (n m : Nat) (r : SPauli) : SPauli := (xs m r).drop n ++ (zs m r).drop n

/-- The CSS embedding: X-rows become `(r|0)`, Z-rows become `(0|r)`.  Every existing `CSSCode` is
a symplectic generator set through this, so nothing in the repository has to be restated. -/
def ofCSS (n : Nat) (hx hz : BoolMat) : BoolMat :=
  hx.map (fun r => r ++ zero_vec n) ++ hz.map (fun r => zero_vec n ++ r)

/-- An X-type target, as a symplectic vector. -/
def xType (n : Nat) (v : BoolVec) : SPauli := v ++ zero_vec n
/-- A Z-type target — the object `BatchGadget.targets` cannot hold. -/
def zType (n : Nat) (v : BoolVec) : SPauli := zero_vec n ++ v
/-- A Y/mixed-type target, given its two sectors. -/
def xzType (x z : BoolVec) : SPauli := x ++ z

/-! ### qLDPC weight on the symplectic representation.

A row's weight is the number of qubits it acts on NON-TRIVIALLY — `x_i ∨ z_i`, not `x_i` and `z_i`
counted in two separate matrices.  For a `Ȳ`-heavy check the CSS-split count under-reports by up to
a factor 2, so this is a genuine tightening and not a re-encoding. -/

def sympRowWeight (m : Nat) (r : SPauli) : Nat :=
  (List.range m).countP (fun i => r.getD i false || r.getD (m + i) false)

def sympColWeight (m : Nat) (S : BoolMat) (i : Nat) : Nat :=
  S.countP (fun r => r.getD i false || r.getD (m + i) false)

def sympQldpc (m : Nat) (S : BoolMat) (Δ : Nat) : Bool :=
  S.all (fun r => decide (sympRowWeight m r ≤ Δ))
    && (List.range m).all (fun i => decide (sympColWeight m S i ≤ Δ))

/-! ## §2. THE GADGET AND ITS NINE CLAUSES. -/

/-- A claimed batched surgery gadget, symplectically.  Every field is implementer data. -/
structure SympGadget where
  /-- Data-code qubits. -/
  dataN : Nat
  /-- Data stabilizer generators, as `2·dataN`-bit symplectic rows. -/
  dataS : BoolMat
  /-- Ancilla qubits the gadget adds. -/
  ancillaN : Nat
  /-- Merged stabilizer generators, as `2·(dataN+ancillaN)`-bit rows. -/
  mergedS : BoolMat
  /-- The logical Paulis the gadget CLAIMS to measure — ANY type. -/
  targets : List SPauli
  /-- Declared qLDPC degree bound for the merged code. -/
  qldpcBound : Nat
  /-- **Per-ancilla DETACHMENT BASIS.**  `true` at slot `i` means ancilla qubit `i` is measured in
  the `Z` basis at step 3, `false` means `X`.  Cain–Xu's `:420` detaches in `Z`, which is right for
  an X-type merge; a Z-type merge is the dual.  A gadget must DECLARE this — a verifier free to pick
  whichever basis made the gadget pass would accept both a gadget and its broken twin. -/
  detachZ : BoolVec

namespace SympGadget

def mergedN (g : SympGadget) : Nat := g.dataN + g.ancillaN
def lift (g : SympGadget) (v : SPauli) : SPauli := liftS g.dataN g.ancillaN v
def ancillaBlock (g : SympGadget) : BoolMat :=
  g.mergedS.map (ancPart g.dataN g.mergedN)

/-- C1. Widths.  One clause where the X-type verifier needed five conjuncts. -/
def shapeOK (g : SympGadget) : Bool :=
  g.dataS.all (fun r => decide (r.length = 2 * g.dataN))
    && g.mergedS.all (fun r => decide (r.length = 2 * g.mergedN))
    && g.targets.all (fun v => decide (v.length = 2 * g.dataN))

/-- C2. The data generators pairwise commute — a stabilizer group, not a matrix pair. -/
def dataIsotropicOK (g : SympGadget) : Bool := isotropic g.dataN g.dataS

/-- C3. **THE MERGED CODE IS A STABILIZER CODE.**  Replaces `cssOK`.  On CSS input it is
equivalent; its content is that it stays MEANINGFUL on merged groups with mixed-type generators —
which every `Ȳ`-measuring seam has, and which a `(mergedHx, mergedHz)` pair cannot hold at all. -/
def mergedIsotropicOK (g : SympGadget) : Bool := isotropic g.mergedN g.mergedS

/-- **THE ANCILLA COMPONENT DETACHMENT CANNOT FIX.**  At ancilla slot `i`, measuring in `Z` leaves
the `X` component undetermined and vice versa — so this is the part that must vanish for a merged
element to be released onto the data. -/
def ancX (g : SympGadget) (r : SPauli) : BoolVec :=
  (List.range g.ancillaN).map (fun i =>
    if g.detachZ.getD i true then (xs g.mergedN r).getD (g.dataN + i) false
    else (zs g.mergedN r).getD (g.dataN + i) false)

/-- Data part of a merged row, as a symplectic vector on the data qubits. -/
def dataPart (g : SympGadget) (r : SPauli) : SPauli :=
  (xs g.mergedN r).take g.dataN ++ (zs g.mergedN r).take g.dataN

def relMat (g : SympGadget) : BoolMat := g.mergedS.map (fun r => g.ancX r ++ g.dataPart r)
def ancXMat (g : SympGadget) : BoolMat := g.mergedS.map (g.ancX)

/-- C4′. **★★★ THE SPLIT STEP — WHAT SURVIVES DETACHMENT.**

⚠ This replaces a WRONG clause.  The previous `preservesOK` asked that each data stabilizer appear
in the merged group UNDEFORMED (zero-padded over the ancilla).  Cain–Xu's merged code is
`H̃_Z = [[H_Z, f_Z], [0, H'_Z]]` (`main.tex:430-433`) — the data Z-checks are DEFORMED onto the
ancilla — and CSS orthogonality forces `f'_X H_Zᵀ = H'_X f_Zᵀ`, so for the one-to-one coupling class
the paper focuses on (`:435`) `f_Z = 0` is UNSATISFIABLE whenever every qubit meets a Z-check.  The
old clause therefore REJECTED the literature's own gadget class; `cohenSymp` in §4 is the witness.

The correct statement is Cain–Xu step 3 (`:420`): "detach `Q'` by measuring `Q'` in the `Z` basis,
followed by adaptive Pauli corrections".  That measurement can fix the sign of exactly those merged
elements whose ancilla **X**-part vanishes, so the operators recovered on the data are
`{π(g) : g ∈ ⟨S̃⟩, ancX g = 0}`, and correctness is that this set is exactly `⟨S, L⟩` — containment
plus a dimension count, the count being rank–nullity for `g ↦ (ancX g, π g)`, written ADDITIVELY so
no `Nat` subtraction can truncate. -/
def releaseOK (g : SympGadget) : Bool :=
  (g.dataS ++ g.targets).all (fun v => inRowspace g.relMat (zero_vec g.ancillaN ++ v))
    && decide (rank g.relMat = rank g.ancXMat + rank (g.dataS ++ g.targets))

/-- C5. **EVERY DECLARED TARGET IS MEASURED** — of ANY Pauli type. -/
def measuresOK (g : SympGadget) : Bool :=
  g.targets.all (fun v => inRowspace g.mergedS (g.lift v))

/-- C7. **THE TARGETS ARE `t` INDEPENDENT LOGICALS — MODULO THE STABILIZERS.**

This is `LogicalValidity.independentModStabX`'s condition (`LogicalValidity.lean:62`) at the batch,
and it strictly subsumes `freshOK && independentOK`:

* a zero target lowers the rank ⇒ rejected (the `freshOK` identity case);
* a target in `⟨S⟩` lowers the rank ⇒ rejected (the `freshOK` stabilizer case);
* a duplicated or dependent batch lowers the rank ⇒ rejected (`independentOK`);
* **and a pair whose PRODUCT is a data stabilizer lowers the rank ⇒ rejected** — which
  `freshOK && independentOK` both accept.  §4 exhibits that gadget on `[[4,2,2]]`. -/
def independentModStabOK (g : SympGadget) : Bool :=
  decide (rank (g.dataS ++ g.targets) = rank g.dataS + g.targets.length)

/-- C8′. **★★ NO GAUGE SLACK AFTER DETACHMENT.**  The ancilla-Z directions `relMat` drops are exactly
the remaining `a − rank(ancX)` ancilla degrees of freedom.  Companion to C4′: together they give the
ledger, and they close the hole `freeAncilla` exploits — a merged code carrying junk logical qubits
in unused ancilla slack, faking the right `k`.

⚠ Also written additively.  The former `ancillaSaturatedOK` (`rank ancillaBlock = ancillaN`) is the
`f_Z = 0` special case and fails on `cohenSymp` for the same reason C4 did. -/
def ancZSaturatedOK (g : SympGadget) : Bool :=
  decide (rank g.mergedS + rank g.ancXMat = rank g.relMat + g.ancillaN)

/-- C9. The merge is a merge: something is measured, through an ancilla. -/
def nontrivialOK (g : SympGadget) : Bool :=
  decide (0 < g.targets.length) && decide (0 < g.ancillaN)

/-- C10. Cain–Xu criterion (ii), on the honest per-qubit weight. -/
def qldpcOK (g : SympGadget) : Bool := sympQldpc g.mergedN g.mergedS g.qldpcBound

/-- ⚠ C11 — RETAINED.  Every target commutes with every data stabilizer.

⚠ **THE JUSTIFICATION PRINTED HERE UNTIL 2026-08-02 WAS FALSE** and is recorded so it is not
reintroduced.  It read: "implied by C3 ∧ C4 ∧ C5, since both sides land in the isotropic
`rowspace(mergedS)`".  A zero-padded data stabilizer does **not** in general lie in
`rowspace(mergedS)` — this very file proves it, at `cohenSymp_is_deformed` and
`lp15_data_check_is_deformed`: in the deformed class the data `Z`-checks are carried onto the
ancilla, which is exactly Cain–Xu's `f_Z ≠ 0`.  That justification was a survivor of the retired
`preservesOK` clause.

The clause IS derivable, but from a different route: if two merged-group elements both have
vanishing ancilla part in the declared detachment basis, the ancilla contribution to the symplectic
form cancels slot by slot, so merged isotropy descends to the data part.  `releaseOK`'s containment
half puts `dataS ++ targets` in exactly that set.  Discharging it needs `dotBit` splitting over a
concatenation plus bilinearity of `sympBit` — both now available
(`SympCommBridge.dotBit_cons`, `LogicalGenuine`) — and would retire C2 and C11 together.
Until that is written the clause is cheap and kept. -/
def targetsAreLogicalOK (g : SympGadget) : Bool :=
  g.targets.all (fun v => g.dataS.all (fun r => ! sympBit g.dataN v r))

/-- **THE VERIFIER.** -/
def verify (g : SympGadget) : Bool :=
  g.shapeOK && g.dataIsotropicOK && g.mergedIsotropicOK
    && g.measuresOK && g.releaseOK && g.ancZSaturatedOK
    && g.independentModStabOK
    && g.targetsAreLogicalOK && g.nontrivialOK && g.qldpcOK

/-! ## §3. ★★★ THE LEDGER — `k_merged + t = k_data` IS A THEOREM, NOT A CLAUSE. -/

/-- **★★★ THE LOGICAL-COUNT CRITERION, DERIVED.**

Given the defining equations of the two logical counts (`rank(S) + k = n`, which is
`k = n − rank S` written without `Nat` truncation), the three rank clauses force

    k_merged + t = k_data.

Chain, now through the SPLIT clauses: `releaseOK` gives `rank(rel) = rank(ancX) + rank⟨S,L⟩`;
`independentModStabOK` rewrites `rank⟨S,L⟩ = rank S + t`; `ancZSaturatedOK` gives
`rank S̃ + rank(ancX) = rank(rel) + a`.  Hence `rank S̃ = rank S + t + a` and
`k_m = (n+a) − rank S̃ = k_d − t`.

So a verifier that ALSO checked `k_merged = k_data − t` would be checking its own theorem — the
count belongs on the conclusion side. -/
theorem k_ledger (g : SympGadget) (kd km : Nat)
    (hkd : rank g.dataS + kd = g.dataN)
    (hkm : rank g.mergedS + km = g.mergedN)
    (hrel : g.releaseOK = true)
    (hind : g.independentModStabOK = true)
    (hsat : g.ancZSaturatedOK = true) :
    km + g.targets.length = kd := by
  have h1 : rank g.relMat = rank g.ancXMat + rank (g.dataS ++ g.targets) := by
    unfold releaseOK at hrel
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hrel).2
  have h2 : rank (g.dataS ++ g.targets) = rank g.dataS + g.targets.length :=
    of_decide_eq_true hind
  have h3 : rank g.mergedS + rank g.ancXMat = rank g.relMat + g.ancillaN :=
    of_decide_eq_true hsat
  have h4 : g.mergedN = g.dataN + g.ancillaN := rfl
  omega

/-- Acceptance supplies exactly the three hypotheses `k_ledger` consumes. -/
theorem verify_gives_ledger (g : SympGadget) (h : g.verify = true) :
    g.releaseOK = true ∧ g.independentModStabOK = true ∧ g.ancZSaturatedOK = true := by
  unfold verify at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩ <;> simp_all

/-- **★★ AND THE SAME LEDGER RUN THROUGH THE REPOSITORY'S `derivedK`.**  For a CSS-shaped gadget
the two logical counts are `CodeDimension.derivedK`, so the ledger is stated on the object every
audit already quotes rather than on a private count. -/
theorem k_ledger_verified (g : SympGadget) (kd km : Nat)
    (hkd : rank g.dataS + kd = g.dataN) (hkm : rank g.mergedS + km = g.mergedN)
    (h : g.verify = true) : km + g.targets.length = kd :=
  let ⟨h1, h2, h3⟩ := verify_gives_ledger g h
  k_ledger g kd km hkd hkm h1 h2 h3

end SympGadget

/-! ## §4. ★★★ THE CONTROLS.

Data code throughout: `[[4,2,2]]`, `S = ⟨XXXX, ZZZZ⟩`, `k_data = 2`.
Its logicals: `X̄₁ = X₀X₁`, `Z̄₁ = Z₀Z₂`, `Ȳ₁ = X̄₁Z̄₁ = Y₀X₁Z₂`. -/

open SympGadget

/-- `S = ⟨XXXX, ZZZZ⟩` on 4 qubits, symplectically. -/
def d422 : BoolMat :=
  [ [true, true, true, true, false, false, false, false]
  , [false, false, false, false, true, true, true, true] ]

/-- **★ THE X-TYPE GADGET** — an X-type merge on `[[4,2,2]]`.
Merged rows: `XXXX·I`, `ZZZZ·I`, the seam `X₀X₁·X_anc`, and `X_anc`. -/
def goodX : SympGadget :=
  { dataN := 4
    dataS := d422
    ancillaN := 1
    mergedS :=
      [ [true, true, true, true, false,  false, false, false, false, false]
      , [false, false, false, false, false, true, true, true, true, false]
      , [true, true, false, false, true,  false, false, false, false, false]
      , [false, false, false, false, true, false, false, false, false, false] ]
    targets := [ [true, true, false, false, false, false, false, false] ]
    detachZ := List.replicate 4 true

    qldpcBound := 4 }

theorem goodX_verifies : goodX.verify = true := by decide

/-- **★★★ THE Z-TYPE GADGET — THE OBJECT `BatchGadget` CANNOT EVEN HOLD.**  It measures
`Z̄₁ = Z₀Z₂`.  The seam is `X_anc·Z₀Z₂`; multiplying by the `X_anc` row leaves `Z₀Z₂` on the data.
In the X-type verifier this target would have to be written into `targets : List BoolVec` and tested
against `mergedHx`, where it means `X₀X₂` — a different operator, so the check would be not merely
weaker but WRONG. -/
def goodZ : SympGadget :=
  { dataN := 4
    dataS := d422
    ancillaN := 1
    mergedS :=
      [ [true, true, true, true, false,  false, false, false, false, false]
      , [false, false, false, false, false, true, true, true, true, false]
      , [false, false, false, false, true, true, false, true, false, false]
      , [false, false, false, false, true, false, false, false, false, false] ]
    targets := [ [false, false, false, false, true, false, true, false] ]
    detachZ := List.replicate 4 true

    qldpcBound := 4 }

theorem goodZ_verifies : goodZ.verify = true := by decide

/-- **★★★ THE `Ȳ`-TYPE GADGET.**  It measures `Ȳ₁ = Y₀X₁Z₂`, whose symplectic vector is
`(1100|1010)` — both sectors nonzero on qubit 0.  `MixedMergeCSS`'s per-block dual twist explicitly
cannot reach this (`MixedMergeCSS.lean:184`, "a product mixed WITHIN one block"), and no
`BoolVec`-of-X-supports verifier can name it. -/
def goodY : SympGadget :=
  { dataN := 4
    dataS := d422
    ancillaN := 1
    mergedS :=
      [ [true, true, true, true, false,  false, false, false, false, false]
      , [false, false, false, false, false, true, true, true, true, false]
      , [true, true, false, false, true,  true, false, true, false, false]
      , [false, false, false, false, true, false, false, false, false, false] ]
    targets := [ [true, true, false, false, true, false, true, false] ]
    detachZ := List.replicate 4 true

    qldpcBound := 4 }

theorem goodY_verifies : goodY.verify = true := by decide

/-- **★★★ THE HOLE THE X-TYPE VERIFIER LEAVES OPEN.**  Targets `X₀X₁` and `X₂X₃`: each is fresh,
the two are GF(2)-independent — and their PRODUCT is the data stabilizer `XXXX`, so the batch
measures ONE new logical while claiming two.

A verifier whose independence clause is a bare `rank L = |L|` ACCEPTS this gadget and then licenses
a resource column to quote `2` measured operators.  `independentModStabOK` rejects it, because the
rank is taken MODULO the stabilizers: `rank(S ++ L) = 2`, not `rank S + 2 = 4`. -/
def productIsAStabilizer : SympGadget :=
  { goodX with
      targets := [ [true, true, false, false, false, false, false, false]
                 , [false, false, true, true, false, false, false, false] ] }

theorem productIsAStabilizer_rejected : productIsAStabilizer.verify = false := by decide

/-- …and the rejection is attributable: freshness and plain independence BOTH pass, so this is not
a clause firing by accident. -/
theorem productIsAStabilizer_attribution :
    productIsAStabilizer.independentModStabOK = false
    ∧ productIsAStabilizer.targets.all (fun v => v.any id) = true
    ∧ productIsAStabilizer.targets.all (fun v => ! inRowspace d422 v) = true
    ∧ rank productIsAStabilizer.targets = productIsAStabilizer.targets.length := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★★★ THE GADGET THAT SEPARATES `k_merged = k_data − t` FROM `noExtraOK`.**
`measuresExtra` (it also collapses `X₀X₂`) plus one ancilla qubit no merged check touches.  The
extra ancilla logical qubit exactly cancels the destroyed data logical qubit, so the naive count
`k_merged = k_data − t` reads `1 = 2 − 1` and PASSES — while the gadget both over-measures and
leaves an unprotected free qubit.

So `k_merged = k_data − t` does NOT subsume `noExtraOK`. `noExtraOK` fails here, and so does
`ancillaSaturatedOK` (`rank(anc) = 1 ≠ 2`), which is why the ledger needs that clause as a
hypothesis rather than deriving it. -/
def freeAncilla : SympGadget :=
  { dataN := 4
    dataS := d422
    ancillaN := 2
    mergedS :=
      [ [true, true, true, true, false, false,  false, false, false, false, false, false]
      , [false, false, false, false, false, false, true, true, true, true, false, false]
      , [true, true, false, false, true, false,  false, false, false, false, false, false]
      , [false, false, false, false, true, false, false, false, false, false, false, false]
      , [true, false, true, false, false, false, false, false, false, false, false, false] ]
    targets := [ [true, true, false, false, false, false, false, false] ]
    detachZ := List.replicate 4 true

    qldpcBound := 4 }

theorem freeAncilla_rejected : freeAncilla.verify = false := by decide

theorem freeAncilla_attribution :
    freeAncilla.ancZSaturatedOK = false
    ∧ freeAncilla.measuresOK = true
    ∧ freeAncilla.mergedIsotropicOK = true
    ∧ freeAncilla.independentModStabOK = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠ **AND THE NAIVE `k` CHECK PASSES ON IT.**  `derivedK` of the data code is 2; the merged code
has `rank(mergedS) = 5` on 6 qubits, so `k_merged = 1 = 2 − 1 = k_data − t`.  This is the numeric
statement that the count criterion alone is NOT the soundness criterion. -/
theorem freeAncilla_fakes_the_count :
    freeAncilla.mergedN - rank freeAncilla.mergedS + freeAncilla.targets.length
      = freeAncilla.dataN - rank freeAncilla.dataS := by decide

/-- **★★ AN ANTICOMMUTATION NO `(mx,mz)` PAIR CAN EVEN STATE.**  Replace the ancilla row `X_anc` by
`Y_anc`: it now anticommutes with the mixed-type seam row `Y₀X₁Z₂·X_anc`.  Neither row is X-pure or
Z-pure, so neither can be a row of `mergedHx` or of `mergedHz`; `cssOK` has no reading of this
merged group at all, and `mergedIsotropicOK` rejects it. -/
def anticommutingMerge : SympGadget :=
  { goodY with
      mergedS :=
        [ [true, true, true, true, false,  false, false, false, false, false]
        , [false, false, false, false, false, true, true, true, true, false]
        , [true, true, false, false, true,  true, false, true, false, false]
        , [false, false, false, false, true, false, false, false, false, true] ] }

theorem anticommutingMerge_rejected : anticommutingMerge.verify = false := by decide

theorem anticommutingMerge_attribution :
    anticommutingMerge.mergedIsotropicOK = false
    ∧ sympBit 5 [true, true, false, false, true, true, false, true, false, false]
              [false, false, false, false, true, false, false, false, false, true] = true := by
  refine ⟨by decide, by decide⟩

/-- **★★ AN OVER-MEASURING GADGET IS STILL REJECTED** — the `⊆` half survives the port. -/
def overMeasures : SympGadget :=
  { goodX with
      mergedS := goodX.mergedS ++
        [ [true, false, true, false, false, false, false, false, false, false] ] }

theorem overMeasures_rejected : overMeasures.verify = false := by decide

theorem overMeasures_attribution :
    overMeasures.releaseOK = false
    ∧ overMeasures.measuresOK = true
    ∧ overMeasures.mergedIsotropicOK = true
    ∧ overMeasures.independentModStabOK = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★★ A GADGET THAT DROPS A DATA CHECK IS REJECTED** — and now ONE clause covers both sectors,
so the Z-side escape-by-omission — dropping the Z-checks entirely — has no separate hiding place. -/
def dropsZChecks : SympGadget := { goodX with mergedS := goodX.mergedS.eraseIdx 1 }

theorem dropsZChecks_rejected : dropsZChecks.verify = false := by decide

theorem dropsZChecks_attribution : dropsZChecks.releaseOK = false := by decide

/-! ## §5. ★★ THE LEDGER, INSTANTIATED. -/

theorem goodX_ledger : (1 : Nat) + goodX.targets.length = 2 :=
  SympGadget.k_ledger_verified goodX 2 1 (by decide) (by decide) goodX_verifies

theorem goodZ_ledger : (1 : Nat) + goodZ.targets.length = 2 :=
  SympGadget.k_ledger_verified goodZ 2 1 (by decide) (by decide) goodZ_verifies

theorem goodY_ledger : (1 : Nat) + goodY.targets.length = 2 :=
  SympGadget.k_ledger_verified goodY 2 1 (by decide) (by decide) goodY_verifies

/-- Steane as a `CSSCode`, built from `GF2Rank.steaneH` (both sectors are the Hamming matrix). -/
def steane : CSSCode := ⟨7, steaneH, steaneH⟩

/-- **★★ THE SYMPLECTIC RANK REPRODUCES `derivedK` ON THE CSS EMBEDDING.**  For a CSS code the
symplectic generator rank is `rank hx + rank hz`, so `k = n − rank(S)` is `CodeDimension.derivedK`.
Checked on Steane and `[[4,2,2]]` — the numeric validation that the representation change costs no
accounting. -/
theorem symp_rank_is_css_rank :
    rank (ofCSS 7 steane.hx steane.hz) = rank steane.hx + rank steane.hz
    ∧ rank d422 = 2
    ∧ steane.n - rank (ofCSS 7 steane.hx steane.hz) = derivedK steane
    ∧ derivedK steane = 1
    ∧ (4 : Nat) - rank d422 = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## §6. ⚠ WHAT IS STILL OPEN.

* **`targetsAreLogicalOK` is retained, not derived.**  Mathematically it follows from C3 ∧ C4 ∧ C5:
  `lift v` and `lift r` both lie in `rowspace(mergedS)`, which C3 makes isotropic, and the lift
  preserves the form.  The repository cannot yet state that: `GF2Rank.inRowspace` has NO parametric
  soundness lemma (`GF2Linearity.lean` proves the atom `dotBit_vec_xor` and lists steps 2–7 of the
  chain as the documented continuation).  Closing `dotBit_row_combination` +
  `reduceVec_sub_in_span` would let this clause be deleted rather than checked.

* **Distance is still not computed** — Cain–Xu criteria (i) `d̃ = Θ(d)` and (iii) `τ_s = Θ(d)` are
  out of scope here, by the project's own scoping.

* **Subsystem merges.**  Cain–Xu note the merged code may be a SUBSYSTEM code with gauge qubits
  from the ancilla (`main.tex:435`).  `ancillaSaturatedOK` forbids that: a gauge qubit is precisely
  an unsaturated ancilla direction.  For a gauge-carrying gadget the clause must become
  `rank(ancillaBlock) + gaugeCount = ancillaN` with `gaugeCount` declared and the ledger becoming
  `k_merged = k_data − t + gaugeCount`.  Stated, not implemented.
-/

/-! ## §7. ★★★★★ THE PAPER-FAITHFUL POSITIVE CONTROL — THE GADGET THE OLD CLAUSES REJECTED.

Every other positive control here (`goodX`, `goodZ`, `goodY`) happens to have `f_Z = 0`, i.e. an
UNDEFORMED data code.  That is why nothing caught the defect: the whole example suite lived in the
special case the wrong clause happened to accept.  This one does not. -/

/-- **★★★ A COHEN-STYLE MERGE IN CAIN–XU'S OWN BLOCK FORM.**  `[[4,2,2]]` data code, target `X₀X₁`,
one ancilla qubit, ancilla X-checks coupled ONE-TO-ONE to `q₀` and `q₁` — the class `main.tex:435`
says the paper focuses on.

CSS orthogonality then FORCES `f_Z = 1`: the data Z-check `ZZZZ` is DEFORMED to `ZZZZ·Z_a`.  With
`f_Z = 0` the merged code is not CSS at all, so this is not a modelling choice — it is the only
consistent completion. -/
def cohenSymp : SympGadget :=
  { dataN := 4
    dataS := d422
    ancillaN := 1
    mergedS :=
      [ [true,  true,  true,  true,  false,   false, false, false, false, false]
      , [true,  false, false, false, true,    false, false, false, false, false]
      , [false, true,  false, false, true,    false, false, false, false, false]
      , [false, false, false, false, false,   true,  true,  true,  true,  true ] ]
    targets := [[true, true, false, false, false, false, false, false]]
    detachZ := List.replicate 4 true

    qldpcBound := 6 }

/-- **★★★★★ IT VERIFIES.**  The clause set now accepts the literature's gadget class. -/
theorem cohenSymp_verifies : cohenSymp.verify = true := by decide

/-- **⚠★★★ AND ITS DATA CODE IS GENUINELY DEFORMED** — the undeformed `ZZZZ·I` is NOT a merged
element, so any clause demanding zero-padded survival must reject this gadget.  That is exactly what
the retired `preservesOK`/`noExtraOK`/`ancillaSaturatedOK` did. -/
theorem cohenSymp_is_deformed :
    inRowspace cohenSymp.mergedS
        [false, false, false, false, false, true, true, true, true, false] = false
    ∧ inRowspace cohenSymp.mergedS
        [false, false, false, false, false, true, true, true, true, true] = true := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND IT SATISFIES THE LEDGER**: `k_merged = 1 = k_data − t = 2 − 1`.  So the gadget the old
clauses rejected was correct by the count criterion all along — a FALSE NEGATIVE, not a catch. -/
theorem cohenSymp_ledger : (1 : Nat) + cohenSymp.targets.length = 2 :=
  cohenSymp.k_ledger_verified 2 1 (by decide) (by decide) cohenSymp_verifies

/-- **★★ THE OLD POSITIVE CONTROLS WERE ALL IN THE EASY CASE** — each has an UNDEFORMED data code,
which is why a suite of three could not see the defect.  Pinned so the suite cannot regress to it. -/
theorem old_controls_were_all_undeformed :
    inRowspace goodX.mergedS (goodX.lift (d422.getD 1 []))= true
    ∧ inRowspace cohenSymp.mergedS (cohenSymp.lift (d422.getD 1 [])) = false := by
  refine ⟨by decide, by decide⟩

/-! ## §8. THE GATE. -/

#verify_clean dotBit_comm
#verify_clean sympBit_self
#verify_clean SympGadget.k_ledger
#verify_clean SympGadget.verify_gives_ledger
#verify_clean SympGadget.k_ledger_verified
#verify_clean goodX_verifies
#verify_clean goodZ_verifies
#verify_clean goodY_verifies
#verify_clean productIsAStabilizer_rejected
#verify_clean productIsAStabilizer_attribution
#verify_clean freeAncilla_rejected
#verify_clean freeAncilla_attribution
#verify_clean freeAncilla_fakes_the_count
#verify_clean anticommutingMerge_rejected
#verify_clean anticommutingMerge_attribution
#verify_clean overMeasures_rejected
#verify_clean overMeasures_attribution
#verify_clean dropsZChecks_rejected
#verify_clean dropsZChecks_attribution
#verify_clean goodX_ledger
#verify_clean goodZ_ledger
#verify_clean goodY_ledger
#verify_clean symp_rank_is_css_rank
#verify_clean cohenSymp_verifies
#verify_clean cohenSymp_is_deformed
#verify_clean cohenSymp_ledger
#verify_clean old_controls_were_all_undeformed

/-! ## §9. ★★★★★ THE REAL CODE — THE PAPER-FAITHFUL GADGET ON `lp15`.

`[[4,2,2]]` is a toy.  This section runs the verifier on the actual small LP code the whole vanilla-
Shor stack is built on, with the gadget shape Cain–Xu specify: an ancilla graph whose vertices are
new X-checks connected ONE-TO-ONE to data qubits (`main.tex:435`).

★ `lp15` is `[[15, 3]]` with weight-3 checks, and its three logical X operators have PAIRWISE
DISJOINT supports `{2,3}`, `{0,4}`, `{1,5}` — so same-block batching is geometrically possible on
this code, which was not obvious and is not true of every code. -/

open FormalRV.QEC.Codes.LP.Basis (lp15)

/-- Indicator vector. -/
def ind (n : Nat) (js : List Nat) : BoolVec := (List.range n).map (fun i => js.contains i)

/-- `lp15`'s stabilizers in symplectic form: X-checks `(x|0)`, Z-checks `(0|z)`. -/
def lp15S : BoolMat :=
  lp15.hx.map (fun r => r ++ zero_vec 15) ++ lp15.hz.map (fun r => zero_vec 15 ++ r)

/-- **★★★★★ THE PAPER-FAITHFUL GRAPH GADGET ON `lp15`**, measuring `X̄₀ = X₂X₃`.

The ancilla graph has two vertices — new X-checks `X₂Xₐ` and `X₃Xₐ` — joined by one edge, the
ancilla qubit.  The data Z-check on `{2,3,14}` anticommutes with each new X-check, so CSS
orthogonality FORCES it to be deformed to `{2,3,14,a}`.  `f_Z ≠ 0` is not a modelling choice here;
it is the only consistent completion. -/
def lp15GraphGadget : SympGadget :=
  { dataN := 15
    dataS := lp15S
    ancillaN := 1
    mergedS :=
      lp15.hx.map (fun r => (r ++ zero_vec 1) ++ zero_vec 16)
      ++ [ (ind 15 [2] ++ [true]) ++ zero_vec 16
         , (ind 15 [3] ++ [true]) ++ zero_vec 16 ]
      ++ [ zero_vec 16 ++ (ind 15 [0,4,12] ++ [false])
         , zero_vec 16 ++ (ind 15 [1,5,13] ++ [false])
         , zero_vec 16 ++ (ind 15 [2,3,14] ++ [true])
         , zero_vec 16 ++ (ind 15 [6,10,14] ++ [false])
         , zero_vec 16 ++ (ind 15 [7,11,12] ++ [false])
         , zero_vec 16 ++ (ind 15 [8,9,13] ++ [false]) ]
    targets := [ ind 15 [2,3] ++ zero_vec 15 ]
    detachZ := List.replicate 4 true

    qldpcBound := 4 }

/-- **★★★★★ IT VERIFIES.**  The clause set accepts Cain–Xu's own gadget shape on the real LP code.

⚠ The retired zero-padding clauses REJECTED this gadget.  That was a false negative, and this
theorem is the reason they were replaced by `releaseOK`/`ancZSaturatedOK`. -/
theorem lp15GraphGadget_verifies : lp15GraphGadget.verify = true := by decide

/-- **★★★ AND IT SATISFIES THE LEDGER**: `k̃ = 2 = k − t = 3 − 1`, on the real code. -/
theorem lp15GraphGadget_ledger : (2 : Nat) + lp15GraphGadget.targets.length = 3 :=
  lp15GraphGadget.k_ledger_verified 3 2 (by decide) (by decide) lp15GraphGadget_verifies

/-- **⚠★★★★★ THE OBSTRUCTION, ON THE REAL CODE.**  The data Z-check `{2,3,14}` is genuinely
DEFORMED: the undeformed `Z₂Z₃Z₁₄·I` is NOT in the merged group, while the deformed
`Z₂Z₃Z₁₄·Zₐ` is.

So any clause demanding that data stabilizers survive ZERO-PADDED must reject this gadget.  On
`lp15` that is not a corner case: every qubit lies in a Z-check, so no single-qubit ancilla
connection — the paper's own one-to-one class — can ever satisfy it.  Shipped as a theorem so the
retired clauses cannot be reinstated by anyone reading only the docstrings. -/
theorem lp15_data_check_is_deformed :
    inRowspace lp15GraphGadget.mergedS (zero_vec 16 ++ (ind 15 [2,3,14] ++ [false])) = false
    ∧ inRowspace lp15GraphGadget.mergedS (zero_vec 16 ++ (ind 15 [2,3,14] ++ [true])) = true := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND THE MERGED CODE STAYS qLDPC AT `lp15`'S OWN WEIGHT.**  This is the property surgery
exists to preserve, and the graph shape preserves it — unlike the canonical "one merged check equal
to the whole logical" shape, whose weight grows with `|P̄|`. -/
theorem lp15GraphGadget_stays_qldpc : lp15GraphGadget.qldpcOK = true := by decide

/-! ## §10. ★★ THE CONTROL SUITE IS NO LONGER ALL-UNDEFORMED.

The defect that survived two rounds of review did so because every positive control had `f_Z = 0`.
This theorem pins that the suite now spans both cases, so the blind spot cannot silently return. -/

/-- **★★★ THE SUITE SPANS BOTH REGIMES.**  `goodX` is undeformed; `cohenSymp` and
`lp15GraphGadget` are deformed — and all three verify. -/
theorem suite_spans_deformed_and_undeformed :
    goodX.verify = true
    ∧ cohenSymp.verify = true
    ∧ lp15GraphGadget.verify = true
    ∧ inRowspace goodX.mergedS (goodX.lift (d422.getD 1 [])) = true
    ∧ inRowspace cohenSymp.mergedS (cohenSymp.lift (d422.getD 1 [])) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

#verify_clean lp15GraphGadget_verifies
#verify_clean lp15GraphGadget_ledger
#verify_clean lp15_data_check_is_deformed
#verify_clean lp15GraphGadget_stays_qldpc
#verify_clean suite_spans_deformed_and_undeformed

end FormalRV.QEC.Semantics.Symp
