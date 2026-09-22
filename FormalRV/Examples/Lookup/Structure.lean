/-
  FormalRV.Examples.Lookup.Structure — **THE STRUCTURAL AND NON-VACUITY COLUMNS OF
  `FormalRV/QParamSpec/Lookup.lean`, AND THE `A`-FROM-`S` RULE.**

  Mirrors `FormalRV/QParamSpec/MeasAdderStructure.lean` for the QROM lane, and adds two things that lane
  did not need.  What lands here, and what each is worth:

  ## ★★★★★★ 1. THE INDUCTION ON THE `unaryQROMSegCoh` RECURSION — `segCall_OKb`

  `FormalRV/QParamSpec/Lookup.lean`'s residual (a) and §11 item 1 record the obstruction as
  *"`Circ.instantiate` cannot unroll `unaryQROMSegCoh` at symbolic `d`, so `lookupElab` is not a term
  a ∀-`d` induction can see"*.  **That is true of the SEMANTIC column and false of the SYNTACTIC
  one, and the difference is now compiled.**  `segCall_OKb` is an induction on `d` over exactly that
  recursion:

      ∀ d e env a₀ … a₁₁,  a₀.eval env aenv = d →
        OKb (elabAt lookupGenv aenv (6·d + 8 + e) env (call "unaryQROMSegCoh" [a₀ … a₁₁] idM))

  where `OKb c = isGround c && c.comReady && ctrlFree c`.  The `∀ e` is not decoration — the fuel
  law is TIGHT (`FormalRV/QParamSpec/Lookup.lean` §10b measures the minimum ground fuel as `16, 22, 28` at
  `d = 1, 2, 3`, i.e. exactly `6d + 10`), so the induction step spends its two recursive calls at
  `6d+8+(e+2)` and `6d+8+e` with NO slack, and only the extra-fuel-quantified statement closes.

  ⇒ `lookupElab_OKb`: the elaborate of `FormalRV.QParamSpec.Programs.lookup` is ground, `comReady` and
  `ctrlFree` at EVERY address width, EVERY word width, EVERY layout and EVERY table.  Nothing is
  instantiated; no `#guard` is consulted.

  ## ★★★★★ 2. TWO OBLIGATION FIELDS DISCHARGED ∀-PARAMETRICALLY

  * `lookup_lowers_holds` — `GadgetSpec.lowers`, ∀ `dim`, ∀ `env`.  Real content: the program
    LOWERS into `BaseCom` and does ≥ 1 operation.  ⚠ `hw` is unused, exactly as in
    `measAdder_lowers_holds`, and that is a claim: no `LookupW` clause is needed for the lowering.
  * `lookup_loopsLive_holds` — `GadgetSpec.loopsLive`, ∀ `dim`, ∀ `env`.
    ⚠⚠ **BOOKKEEPING, NOT PROGRESS.**  `lookup_loopsLive_is_vacuous` (`Lookup.lean` §8) already
    proves this field cannot fail: `Circ.instantiate` unrolls every loop, so the elaborate has NO
    loop node and `loopsRun` returns `true` for every program.  Discharging it removes a slot from
    the ledger and asserts nothing about a trip count.  It is counted here as zero.

  ## ★★★★★ 3. `N` IS CLOSED — `lookup_N_moves_holds`

  `lookupNmoves` was the LAST open half of `lookup_N` (`lookup_N_iff_moves`, `Lookup.lean` §10a).
  It is a theorem.  ⚠⚠ **AND ITS PROOF WAS REBUILT FROM SCRATCH ON 2026-08-18 — THE OLD ROUTE NO
  LONGER EXISTS.**  It used to be one application of §10a-ter's `demoChannel_is_the_coherent_load`
  at the two indicator amplitude vectors; that theorem was WITHDRAWN upstream (`Lookup.lean`
  §10a-ter-bis) when `Circ.toBaseCom` began honouring `Circ.measure`'s record index.  The
  replacement computes the channel: `demoPre_on_branch` (the reversible prefix at one address) then
  `demoRelease_on_basis` (`H`, the RECORDING measurement, the guard) gives a TWO-BRANCH, half-weight
  mixture, and `outcomeProb_add` / `outcomeProb_half` / `outcomeProb_pureOf` read wire `2` off it.
  ⇒ `lookup_N_holds : lookup_N`, unchanged in content.  `N` survives a defect that kills `S` and `A`
  for one reason only, and it is stated: the release touches wires `1`, `3` and `4`, and `N` reads
  wire `2` (`demoOut_target_reads_the_table`).
  ⚠ `lookupNmoves` is a CLOSED proposition — it names `demoTbl`, `dim = 5` and one layout — so this
  discharges the `N_moves_holds` field of `LookupObligations d tbl` for EVERY `d` and EVERY `tbl`,
  which is a fact about how the field is stated and not about the general program.
  ⚠ The width was `dim = 4` until 2026-08-19; `LookupW.hdim` became `ctrl + 2^d ≤ dim` and the fifth
  wire is the RECORD slot.  The claim did not move — it still reads wire `2`.

  ## ⚠⚠⚠★★★★★★ 3-bis. AND THE SAME COMPUTATION REFUTES `S` AT THAT INDEX — RESTATED 2026-08-19

  ⚠⚠ **THIS ITEM USED TO READ:** *"The composed channel leaves the unary-iteration ancilla `|1⟩` in
  BOTH branches (`demoRelease_leaves_the_ancilla_dirty`), because the `X`-correction fires off the
  RECORD slot and `lookupEnv` pins `cb := 0`, which at the demo layout IS `addrBase`."*  That was
  the ALIASING, and it is repaired: `cb` has left the program's parameter list, the record base is
  the program's own qubit width `ctrl + 1 = 4`, and the ancilla comes back CLEAN
  (`demoRelease_cleans_the_ancilla`).

  What the computation shows NOW, each consequence compiled:

  * `demoCom_is_not_the_coherent_load` — the shipped lowering is not `pureOf (demoLoad 1)`.
    UNCHANGED as a statement; RE-PROVED through the RECORD wire (`demoCom_record_false_slice_is_half`)
    instead of through the ancilla, because the ancilla no longer separates them.
  * `lookupS_fails_at_the_shipped_lowering : ¬ lookupS 1 demoTbl 5 demoEnv demoCom` — NEW, and it
    is the direct form: at the indicator of address `1` the two sides of `lookupS` ARE the two
    operators above.
  * `lookupS_holds_is_refuted_at_demoTbl` — the `lookupS`-shaped `S_holds` field is UNINHABITED, so
    the `lookupSpec_fourSlotsFilled 1 demoTbl` OF 2026-08-19 was a function that could never be
    applied.  ⚠⚠ **THAT IS FIXED, 2026-08-20: THE FIELD IS `lookupS_recorded` NOW** (§A5's note).
    The theorem is kept, unchanged, as the record of the defect.
    ⚠ ITS PROOF CHANGED: it used to run item 4's `lookup_A_holds_of_S` BACKWARDS from a refutation
    of `A`; it now runs forwards from the refutation of `S` itself.  Strictly better, because the
    old reason was a layout defect and this one is structural — a RECORDING release cannot meet a
    rank-one postcondition, at ANY layout (`Lookup.lean` §4-bis).
  * ⚠⚠ **AND ONE ITEM IS GONE, NOT MOVED.**  `lookup_A_fails_at_demo : ¬ lookupA 1 demoTbl 4
    demoEnv` stood here and is WITHDRAWN; so are its two supports.  `A` at the demo point is OPEN.
    Nothing below claims it holds — `lookupA` quantifies over every amplitude vector and every clean
    surrounding state, and this file computes the channel only at the two address indicators.

  ## ★★★★★ 4. `A` IS A COROLLARY OF `S`, ∀-PARAMETRICALLY — `lookupA_pointwise`

  `Lookup.lean`'s `lookupA` docstring ARGUES that `lookupS` implies all three `A` clauses and says
  the band argument is why.  Nothing compiled it.  `lookupA_pointwise` does, at ABSTRACT `dim`, `d`,
  `W`, layout, table, amplitude vector and clean surrounding state:

  * `A1` from `loadAt_on_anc` (the ancilla band is below the target band and above the address
    band, so the ideal load never touches it) + `cleanInput`;
  * `A2` from `loadAt_on_ctrl` (`setBit … ctrl true`);
  * `A3` from `annihilated_of_labels` + `pureVec_sum_ne_zero`, whose hypothesis is the label
    injectivity `loadAt_labels_inj` — the address band still reads `k`, which is what makes the
    `2^d` branches distinguishable.  ⚠ `funbool_to_nat` is BIG-ENDIAN (`f (dim-1-j)`), and getting
    that backwards is what the explicit `hrw` step in `loadAt_labels_inj` records.

  ⇒ `lookup_A_holds_of_S`: `A_holds` is DISCHARGED given `S_holds`.  ⚠ Read this correctly — it does
  not prove `A`; it proves that `A` is not a second obligation.
  ⚠⚠ **ITS DIRECTION OF USE INVERTED ON 2026-08-18 AND INVERTED BACK ON 2026-08-19.**  It first
  ended *"`Lookup.lean`'s §5 says `A` earns its own line only because `S` is FALSE for this program;
  `S` is no longer false, and this is the compiled consequence"*.  Then, when the record band
  aliased the address wire, it read *"the implication is now run BACKWARDS: item 3-bis refutes `A`
  at the demo point and reads off `¬ S_holds` there"*.  The aliasing is gone, `A` at the demo point
  is no longer refuted, and NOTHING now runs this theorem backwards: `¬ S_holds` is read off the
  refutation of `S` directly.  ⚠ `lookup_A_holds_of_S` is therefore currently UNUSED by any
  refutation in this file — it is kept because it is the ∀-parametric statement `SPEC_NORM.md` asks
  for, not because something consumes it.

  ## ⚠ WHAT IS **NOT** HERE

  * `S_holds` — open in general, and REFUTED at `(d, tbl) = (1, demoTbl)` (item 3-bis).  ⚠ This
    entry used to read *"still open in general; `lookup_S_holds_at_demo` is one configuration"*,
    naming a theorem that no longer exists.  TWO distinct obstructions are now owed, and conflating
    them is the mistake to avoid:
    (i) the WELL-FORMEDNESS one — ✅ **CLOSED 2026-08-19, AND IT WAS NOT THE BLOCKER.**  This
        sub-item read *"the live blocker and … cheap — `LookupW` says nothing about the record band
        and `cleanInput` does not put it in `|0⟩`, so the shipped demo layout aliases the record
        onto the address wire"*.  `LookupW.hdim` is now `ctrl + 2^d ≤ dim`, `cleanInput` has a
        record-clean clause, and disjointness is structural (the record base IS the qubit width).
        ⚠ Closing it did NOT unblock `S`: obstruction (ii) is untouched and `lookupS` is refuted at
        the demo point either way.
    (ii) the SEMANTIC one, unchanged: §1's induction transports a SYNTACTIC predicate (three `Bool`
        walks) through the recursion, and the same skeleton will not carry a CHANNEL equation,
        because at `d ≥ 2` the release cells are INTERLEAVED with the reversible blocks and the
        `demoPre ; release` split of §10a-ter does not exist.  The missing rule is the one
        `CircPairRail`'s own "WHAT IS NOT HERE" names: a `dFrag` fold at pair strength.
    ⚠ And the target of (ii) is now `lookupS_recorded` (`Lookup.lean` §4-bis), not `lookupS`: a
    RECORDING release cannot meet a rank-one postcondition at all.
  * `R_holds` / `R_depth_holds` — untouched.  Both need the analogous induction over `Circ.pevalAt`
    / `Layering.opSupports`, plus a ∀-`W` identity for `tablePop`; neither is attempted here and
    neither should be read as close because §1 landed.
  * ⚠ A LEDGER CORRECTION: `Lookup.lean`'s `LookupObligations` docstring says the bundle is "EIGHT
    fields, not nine".  It has **SEVEN** (`lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_holds`,
    `R_depth_holds`, `N_moves_holds`).  The `N_refuted` deletion was right; the arithmetic was not.
    After this file THREE are owed, and `lookupSpec_fourSlotsFilled` is the slot-pin.  ⚠ "Owed" is
    the wrong word for one of the three at `(1, demoTbl)`: `S_holds` there is not owed, it is
    IMPOSSIBLE (item 3-bis).  The slot-pin is still the right object — it just cannot be applied at
    that index.  ⚠ This entry used to end *"until the record-band clause lands"*; that clause has
    landed and `S_holds` is STILL impossible there, because the reason was never the clause.

  ## ⚠ WHAT MOVED ON 2026-08-18, IN ONE LIST

  `Circ.toBaseCom` began honouring `Circ.measure`'s RECORD INDEX, and `Circ` keeps record slots and
  qubit wires in ONE index space.  Everything below that touched the demo channel moved:

  * `segNode` — the literalisation of `unaryQROMSegCoh`'s body.  The release now records into
    `cb + 2^d − 2` (it used to be written as measuring into its own wire `ancBase + d − 1`), the
    `cif` guards on that same slot, and the SECOND recursive call takes record base
    `cb + 2^(d−1) − 1` (it used to take `cb`).  `segCoh_defines` is the `rfl` that caught it.
    ⚠ **A DELTA WAS EXPECTED HERE AND IS NOT THERE.**  The record index changed the ARGUMENTS of
    `measure`/`cif`/the second `call`, not the NODE COUNT, so §1's `6d + 8 + e` and
    `lookupFuel = 6d + 10` are byte-for-byte what they were.  That is CHECKED — the induction
    re-compiles at those exact numbers — and it is a SUFFICIENCY check only: the TIGHTNESS claim
    (`Lookup.lean` §10b's measured minima `16, 22, 28`) was not re-measured by this lane.
  * `demoCom_on_branch` — restated from a pure state to a two-branch mixture.
  * `outVec_indicator` — DELETED (scaffolding for the withdrawn proof); replaced in role by
    `demoCom_is_not_the_coherent_load`.
  * `lookup_A_at_demo` — WITHDRAWN and refuted (`lookup_A_fails_at_demo`).
  * NEW: `demoCorr_on_basis`, `demoGuard_on_basis`, `demoRelease_on_basis`, `demoPre_on_branch`,
    `demoRelease_leaves_the_ancilla_dirty`, `demoCom_ancilla_false_slice_is_zero`,
    `demoOut_target_reads_the_table`, `outcomeProb_add`, `outcomeProb_half`,
    `lookupS_holds_is_refuted_at_demoTbl`.

  ## ⚠ WHAT MOVED ON 2026-08-19, IN ONE LIST

  `cb` LEFT the program's parameter list: a program's slot `c[j]` IS record wire `qubits + j`, so
  `FormalRV/Examples/Lookup/Lookup.prog` passes its own declared qubit width `ctrl + 1` and `lookupEnv`
  went from EIGHT bindings to SEVEN.  `Lookup.lean` strengthened `LookupW.hdim` to
  `ctrl + 2^d ≤ dim` and added a record-clean clause to `cleanInput`.  In THIS file:

  * every `dim = 4` became `dim = 5` — forced by `hdim` (`3 + 2^1 = 5`), not chosen.  The demo
    LAYOUT is unchanged; the fifth wire is the record slot.
  * `lookupElab_OKb` / `lookupElab_head` — the two sites that name the program's argument list
    literally.  `.var "cb"` ⟶ `.add (.var "ctrl") (.lit 1)`, and `cohBody … 0 0 0` ⟶
    `cohBody … 0 0 (c + 1)`.  ⚠ EVERYTHING ELSE IN §1 IS PARAMETRIC IN THE RECORD BASE AND DID NOT
    MOVE — `segNode`, `segBody`, `segCoh_defines`, `ecall`, `segCall_OKb`, `cohBody`,
    `unaryQROMCoh_defines`, `ecallCoh` all quantify over it as an ordinary argument.  That is the
    file's most expensive asset and it survived intact.
  * `demoRelBranch` — the guard wire `0` ⟶ `4`; `demoOutRec1` — the recorded flip `0` ⟶ `4`;
    `demoGuard_on_basis`, `demoRelease_on_basis` — the same two indices.
  * `demoRelease_leaves_the_ancilla_dirty` ⟶ `demoRelease_cleans_the_ancilla` (REFUTED, restated
    negated); `demoCom_ancilla_false_slice_is_zero` ⟶ `demoCom_record_false_slice_is_half`
    (REFUTED, replaced by the record slice).
  * `lookup_A_fails_at_demo` — WITHDRAWN, no replacement.  `A` at the demo point is OPEN.
  * `demoCom_is_not_the_coherent_load` — statement unchanged, proof rebuilt on the record slice.
  * `lookupA_pointwise` — `hdim` is no longer the strict `ctrl < dim` its three lemmas want, so it
    derives `hctrldim` from `hdim` and `0 < 2^d`.  No content change.
  * NEW: `lookupS_fails_at_the_shipped_lowering`, and `lookupS_holds_is_refuted_at_demoTbl` re-proved
    from it.
-/
import FormalRV.Examples.Lookup.GadgetSpec
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Core.Ledger
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt isGround isLitE unrollAsc unrollAsc_succ)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb trace_pureOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product smul_outer_product f_to_vec_CZ)
open FormalRV.QParamSpec (comOps loopsRun ctrlFree)
open Matrix



/-! ## The three syntactic guards, bundled -/

def OKb (c : Circ) : Bool := isGround c && c.comReady && ctrlFree c

theorem OKb_skip : OKb Circ.skip = true := rfl
theorem OKb_X (q : Nat) : OKb (Circ.X (.lit q)) = true := rfl
theorem OKb_CX (a b : Nat) : OKb (Circ.CX (.lit a) (.lit b)) = true := rfl
theorem OKb_CCX (a b c : Nat) : OKb (Circ.CCX (.lit a) (.lit b) (.lit c)) = true := rfl
theorem OKb_H (q : Nat) : OKb (Circ.H (.lit q)) = true := rfl
theorem OKb_measure (q c : Nat) : OKb (Circ.measure (.lit q) (.lit c)) = true := rfl

theorem OKb_seq {a b : Circ} (ha : OKb a = true) (hb : OKb b = true) : OKb (a ⨾ b) = true := by
  simp only [OKb, isGround, Circ.comReady, ctrlFree, Bool.and_eq_true] at *
  exact ⟨⟨⟨ha.1.1, hb.1.1⟩, ha.1.2, hb.1.2⟩, ha.2, hb.2⟩

theorem OKb_cif {c : Nat} {b : Circ} (hb : OKb b = true) : OKb (Circ.cif (.lit c) b) = true := by
  simpa only [OKb, isGround, Circ.comReady, ctrlFree, isLitE, Bool.and_eq_true, Bool.true_and,
    true_and] using hb

/-- ★ Lookup's structural column as an instance of the ONE traversal — see
    `FormalRV/QParamSpec/Core/Ledger.lean`.  Same walk as Grover's `revOK`, MeasAdder's `WirL` and the
    semantic columns; only the carrier differs (here `Unit`: a property, no value). -/
def OKbLedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (fun c => OKb c = true) rfl (fun ha hb => OKb_seq ha hb)

theorem OKb_unrollAsc {g : Nat → Circ} (hg : ∀ k, OKb (g k) = true) :
    ∀ n, OKb (unrollAsc g n) = true :=
  fun n => OKbLedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n (fun k _ => hg k)

theorem OKb_ite {p : Prop} [Decidable p] {a b : Circ} (ha : OKb a = true) (hb : OKb b = true) :
    OKb (if p then a else b) = true := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-! ## The gadget bodies, literalised -/

/-- ⚠★★★ **RESTATED 2026-08-18 — THE RECORD BASE IS NOW PART OF THE BODY.**  This literalisation
used to read `measure (nb+d-1) (nb+d-1)` and `cif (nb+d-1)` — the release measuring into ITS OWN
WIRE — and it threaded the SAME `cb` into both recursive calls.  Neither was ever the gadget's text;
both were artefacts of the lowering that discarded `Circ.measure`'s record index.  The shipped
`GidneyPrograms.unaryQROMSegCoh` records into slot `cb + 2^d − 2` and gives its SECOND sub-call the
record base `cb + 2^(d−1) − 1`, so the two subtrees own disjoint slot ranges.  `segCoh_defines`
(`rfl`) is what pins this literalisation to the frozen gadget, and it is what caught the drift. -/
def segNode (d W ab nb pb ps sl ss c b t cb : Nat) : Circ :=
  Circ.CCX (.lit c) (.add (.lit ab) (.sub (.lit d) (.lit 1)))
           (.add (.lit nb) (.sub (.lit d) (.lit 1)))
  ⨾ Circ.call "unaryQROMSegCoh"
      [.sub (.lit d) (.lit 1), .lit W, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl, .lit ss,
       .add (.lit nb) (.sub (.lit d) (.lit 1)),
       .add (.lit b) (.pow (.lit 2) (.sub (.lit d) (.lit 1))), .lit t, .lit cb] MapExpr.idM
  ⨾ Circ.CX (.lit c) (.add (.lit nb) (.sub (.lit d) (.lit 1)))
  ⨾ Circ.call "unaryQROMSegCoh"
      [.sub (.lit d) (.lit 1), .lit W, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl, .lit ss,
       .add (.lit nb) (.sub (.lit d) (.lit 1)), .lit b, .lit t,
       .sub (.add (.lit cb) (.pow (.lit 2) (.sub (.lit d) (.lit 1)))) (.lit 1)] MapExpr.idM
  ⨾ Circ.CX (.lit c) (.add (.lit nb) (.sub (.lit d) (.lit 1)))
  ⨾ Circ.H (.add (.lit nb) (.sub (.lit d) (.lit 1)))
  ⨾ Circ.measure (.add (.lit nb) (.sub (.lit d) (.lit 1)))
                 (.sub (.add (.lit cb) (.pow (.lit 2) (.lit d))) (.lit 2))
  ⨾ Circ.cif (.sub (.add (.lit cb) (.pow (.lit 2) (.lit d))) (.lit 2))
      ((Circ.H (.add (.lit ab) (.sub (.lit d) (.lit 1)))
        ⨾ Circ.CX (.lit c) (.add (.lit ab) (.sub (.lit d) (.lit 1)))
        ⨾ Circ.H (.add (.lit ab) (.sub (.lit d) (.lit 1))))
       ⨾ Circ.X (.add (.lit nb) (.sub (.lit d) (.lit 1))))

def segLeaf (W pb ps sl ss c b t : Nat) : Circ :=
  Circ.forRange "j" (.lit 0) (.lit W)
    (Circ.ite (GPred.testBit (.idx "T" (.add (.lit t) (.lit b)))
                 (.sub (.sub (.lit W) (.lit 1)) (.var "j")))
      (Circ.CX (.lit c)
        (.add (.add (.lit pb)
                    (.mul (.lit ss) (.div (.sub (.sub (.lit W) (.lit 1)) (.var "j")) (.lit sl))))
              (.mul (.lit ps) (.mod (.sub (.sub (.lit W) (.lit 1)) (.var "j")) (.lit sl)))))
      Circ.skip)

def segBody (d W ab nb pb ps sl ss c b t cb : Nat) : Circ :=
  Circ.ite (GPred.nonzero (.lit d)) (segNode d W ab nb pb ps sl ss c b t cb)
    (segLeaf W pb ps sl ss c b t)

theorem segCoh_defines (d W ab nb pb ps sl ss c b t cb : Nat) :
    ∃ g : GadgetDef, lookupGenv.find "unaryQROMSegCoh" = some g
      ∧ g.body.substE (g.params.zip
          [GExpr.lit d, .lit W, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl, .lit ss,
           .lit c, .lit b, .lit t, .lit cb])
        = segBody d W ab nb pb ps sl ss c b t cb :=
  ⟨_, rfl, rfl⟩

/-! ## The call step -/

theorem elab_segCall (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) :
    elabAt lookupGenv aenv (f + 1) env
        (Circ.call "unaryQROMSegCoh" [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11] MapExpr.idM)
      = elabAt lookupGenv aenv f env
          (segBody (a0.eval env aenv) (a1.eval env aenv) (a2.eval env aenv) (a3.eval env aenv)
            (a4.eval env aenv) (a5.eval env aenv) (a6.eval env aenv) (a7.eval env aenv)
            (a8.eval env aenv) (a9.eval env aenv) (a10.eval env aenv) (a11.eval env aenv)) := by
  obtain ⟨g, hfind, hsub⟩ := segCoh_defines (a0.eval env aenv) (a1.eval env aenv)
    (a2.eval env aenv) (a3.eval env aenv) (a4.eval env aenv) (a5.eval env aenv)
    (a6.eval env aenv) (a7.eval env aenv) (a8.eval env aenv) (a9.eval env aenv)
    (a10.eval env aenv) (a11.eval env aenv)
  rw [FormalRV.QParam.elab_call_idM lookupGenv aenv f env hfind
        [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11] rfl]
  simp only [List.map_cons, List.map_nil]
  rw [hsub]

/-! ## Fuel-peeling forms -/

section Peel
variable {aenv : ArrEnv} {env : VarEnv} {f g : Nat}

theorem eseq (h : f = g + 1) (a b : Circ) :
    elabAt lookupGenv aenv f env (a ⨾ b)
      = (elabAt lookupGenv aenv g env a ⨾ elabAt lookupGenv aenv g env b) := by
  subst h; rfl

theorem OKb_e_CCX (h : f = g + 1) (x y z : GExpr) :
    OKb (elabAt lookupGenv aenv f env (Circ.CCX x y z)) = true := by
  subst h; exact OKb_CCX _ _ _

theorem OKb_e_CX (h : f = g + 1) (x y : GExpr) :
    OKb (elabAt lookupGenv aenv f env (Circ.CX x y)) = true := by
  subst h; exact OKb_CX _ _

theorem OKb_e_X (h : f = g + 1) (x : GExpr) :
    OKb (elabAt lookupGenv aenv f env (Circ.X x)) = true := by
  subst h; exact OKb_X _

theorem OKb_e_H (h : f = g + 1) (x : GExpr) :
    OKb (elabAt lookupGenv aenv f env (Circ.H x)) = true := by
  subst h; exact OKb_H _

theorem OKb_e_measure (h : f = g + 1) (x y : GExpr) :
    OKb (elabAt lookupGenv aenv f env (Circ.measure x y)) = true := by
  subst h; exact OKb_measure _ _

theorem OKb_e_skip : OKb (elabAt lookupGenv aenv f env Circ.skip) = true := by
  cases f with
  | zero => rfl
  | succ n => rfl

theorem OKb_e_cif (h : f = g + 1) (c : GExpr) {b : Circ}
    (hb : OKb (elabAt lookupGenv aenv g env b) = true) :
    OKb (elabAt lookupGenv aenv f env (Circ.cif c b)) = true := by
  subst h
  rw [FormalRV.QParam.elab_cif]
  exact OKb_cif hb

theorem eite_true (h : f = g + 1) {p : GPred} (hp : p.eval env aenv = true) (a b : Circ) :
    elabAt lookupGenv aenv f env (Circ.ite p a b) = elabAt lookupGenv aenv g env a := by
  subst h; exact FormalRV.QParam.elab_ite_true lookupGenv aenv g env hp a b

theorem eite_false (h : f = g + 1) {p : GPred} (hp : p.eval env aenv = false) (a b : Circ) :
    elabAt lookupGenv aenv f env (Circ.ite p a b) = elabAt lookupGenv aenv g env b := by
  subst h; exact FormalRV.QParam.elab_ite_false lookupGenv aenv g env hp a b

theorem OKb_e_ite (h : f = g + 1) (p : GPred) {a b : Circ}
    (ha : OKb (elabAt lookupGenv aenv g env a) = true)
    (hb : OKb (elabAt lookupGenv aenv g env b) = true) :
    OKb (elabAt lookupGenv aenv f env (Circ.ite p a b)) = true := by
  subst h
  rw [FormalRV.QParam.elab_ite]
  exact OKb_ite ha hb

theorem eforRange (h : f = g + 1) (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt lookupGenv aenv f env (Circ.forRange v lo hi b)
      = unrollAsc (fun k => elabAt lookupGenv aenv g ((v, lo.eval env aenv + k) :: env) b)
          (hi.eval env aenv - lo.eval env aenv) := by
  subst h; exact FormalRV.QParam.elab_forRange lookupGenv aenv g env v lo hi b

theorem ecall (h : f = g + 1) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) :
    elabAt lookupGenv aenv f env
        (Circ.call "unaryQROMSegCoh" [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11] MapExpr.idM)
      = elabAt lookupGenv aenv g env
          (segBody (a0.eval env aenv) (a1.eval env aenv) (a2.eval env aenv) (a3.eval env aenv)
            (a4.eval env aenv) (a5.eval env aenv) (a6.eval env aenv) (a7.eval env aenv)
            (a8.eval env aenv) (a9.eval env aenv) (a10.eval env aenv) (a11.eval env aenv)) := by
  subst h; exact elab_segCall aenv env g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11

end Peel

/-! ## ★★★★★ THE INDUCTION ON THE RECURSION -/

theorem segCall_OKb (aenv : ArrEnv) :
    ∀ (d e : Nat) (env : VarEnv) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr),
      a0.eval env aenv = d →
      OKb (elabAt lookupGenv aenv (6 * d + 8 + e) env
        (Circ.call "unaryQROMSegCoh" [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11] MapExpr.idM))
        = true := by
  intro d
  induction d with
  | zero =>
      intro e env a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0
      rw [ecall (f := 6 * 0 + 8 + e) (g := 6 * 0 + 7 + e) (by omega)
            a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, h0, segBody,
          eite_false (f := 6 * 0 + 7 + e) (g := 6 * 0 + 6 + e) (by omega) (by rfl),
          segLeaf, eforRange (f := 6 * 0 + 6 + e) (g := 6 * 0 + 5 + e) (by omega)]
      refine OKb_unrollAsc (fun k => ?_) _
      exact OKb_e_ite (g := 6 * 0 + 4 + e) (by omega) _
        (OKb_e_CX (g := 6 * 0 + 3 + e) (by omega) _ _) OKb_e_skip
  | succ d ih =>
      intro e env a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0
      rw [ecall (f := 6 * (d + 1) + 8 + e) (g := 6 * d + e + 13) (by omega)
            a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, h0, segBody,
          eite_true (f := 6 * d + e + 13) (g := 6 * d + e + 12) (by omega) (by simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]),
          segNode,
          eseq (f := 6 * d + e + 12) (g := 6 * d + e + 11) (by omega)]
      refine OKb_seq (OKb_e_CCX (g := 6 * d + e + 10) (by omega) _ _ _) ?_
      rw [eseq (f := 6 * d + e + 11) (g := 6 * d + e + 10) (by omega)]
      refine OKb_seq ?_ ?_
      · -- the FIRST recursive call
        have hI := ih (e + 2) env
          (.sub (.lit (d + 1)) (.lit 1)) (.lit (a1.eval env aenv)) (.lit (a2.eval env aenv))
          (.lit (a3.eval env aenv)) (.lit (a4.eval env aenv)) (.lit (a5.eval env aenv))
          (.lit (a6.eval env aenv)) (.lit (a7.eval env aenv))
          (.add (.lit (a3.eval env aenv)) (.sub (.lit (d + 1)) (.lit 1)))
          (.add (.lit (a9.eval env aenv)) (.pow (.lit 2) (.sub (.lit (d + 1)) (.lit 1))))
          (.lit (a10.eval env aenv)) (.lit (a11.eval env aenv)) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
        rw [show 6 * d + e + 10 = 6 * d + 8 + (e + 2) from by omega]
        exact hI
      rw [eseq (f := 6 * d + e + 10) (g := 6 * d + e + 9) (by omega)]
      refine OKb_seq (OKb_e_CX (g := 6 * d + e + 8) (by omega) _ _) ?_
      rw [eseq (f := 6 * d + e + 9) (g := 6 * d + e + 8) (by omega)]
      refine OKb_seq ?_ ?_
      · -- the SECOND recursive call
        have hI := ih e env
          (.sub (.lit (d + 1)) (.lit 1)) (.lit (a1.eval env aenv)) (.lit (a2.eval env aenv))
          (.lit (a3.eval env aenv)) (.lit (a4.eval env aenv)) (.lit (a5.eval env aenv))
          (.lit (a6.eval env aenv)) (.lit (a7.eval env aenv))
          (.add (.lit (a3.eval env aenv)) (.sub (.lit (d + 1)) (.lit 1)))
          (.lit (a9.eval env aenv)) (.lit (a10.eval env aenv))
          (.sub (.add (.lit (a11.eval env aenv)) (.pow (.lit 2) (.sub (.lit (d + 1)) (.lit 1))))
            (.lit 1))
          (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
        rw [show 6 * d + e + 8 = 6 * d + 8 + e from by omega]
        exact hI
      rw [eseq (f := 6 * d + e + 8) (g := 6 * d + e + 7) (by omega)]
      refine OKb_seq (OKb_e_CX (g := 6 * d + e + 6) (by omega) _ _) ?_
      rw [eseq (f := 6 * d + e + 7) (g := 6 * d + e + 6) (by omega)]
      refine OKb_seq (OKb_e_H (g := 6 * d + e + 5) (by omega) _) ?_
      rw [eseq (f := 6 * d + e + 6) (g := 6 * d + e + 5) (by omega)]
      refine OKb_seq (OKb_e_measure (g := 6 * d + e + 4) (by omega) _ _) ?_
      refine OKb_e_cif (g := 6 * d + e + 4) (by omega) _ ?_
      rw [eseq (f := 6 * d + e + 4) (g := 6 * d + e + 3) (by omega)]
      refine OKb_seq ?_ (OKb_e_X (g := 6 * d + e + 2) (by omega) _)
      rw [eseq (f := 6 * d + e + 3) (g := 6 * d + e + 2) (by omega)]
      refine OKb_seq (OKb_e_H (g := 6 * d + e + 1) (by omega) _) ?_
      rw [eseq (f := 6 * d + e + 2) (g := 6 * d + e + 1) (by omega)]
      exact OKb_seq (OKb_e_CX (g := 6 * d + e) (by omega) _ _)
        (OKb_e_H (g := 6 * d + e) (by omega) _)


/-! ## The flat wrapper, and the whole program -/

def cohBody (d W ab nb pb ps c b t cb : Nat) : Circ :=
  Circ.call "unaryQROMSegCoh"
    [.lit d, .lit W, .lit ab, .lit nb, .lit pb, .lit ps, .lit W, .lit 0,
     .lit c, .lit b, .lit t, .lit cb] MapExpr.idM

theorem unaryQROMCoh_defines (d W ab nb pb ps c b t cb : Nat) :
    ∃ g : GadgetDef, lookupGenv.find "unaryQROMCoh" = some g
      ∧ g.body.substE (g.params.zip
          [GExpr.lit d, .lit W, .lit ab, .lit nb, .lit pb, .lit ps, .lit c, .lit b, .lit t,
           .lit cb])
        = cohBody d W ab nb pb ps c b t cb :=
  ⟨_, rfl, rfl⟩

theorem ecallCoh {aenv : ArrEnv} {env : VarEnv} {f g : Nat} (h : f = g + 1)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : GExpr) :
    elabAt lookupGenv aenv f env
        (Circ.call "unaryQROMCoh" [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] MapExpr.idM)
      = elabAt lookupGenv aenv g env
          (cohBody (a0.eval env aenv) (a1.eval env aenv) (a2.eval env aenv) (a3.eval env aenv)
            (a4.eval env aenv) (a5.eval env aenv) (a6.eval env aenv) (a7.eval env aenv)
            (a8.eval env aenv) (a9.eval env aenv)) := by
  subst h
  obtain ⟨gd, hfind, hsub⟩ := unaryQROMCoh_defines (a0.eval env aenv) (a1.eval env aenv)
    (a2.eval env aenv) (a3.eval env aenv) (a4.eval env aenv) (a5.eval env aenv)
    (a6.eval env aenv) (a7.eval env aenv) (a8.eval env aenv) (a9.eval env aenv)
  rw [FormalRV.QParam.elab_call_idM lookupGenv aenv g env hfind
        [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] rfl]
  simp only [List.map_cons, List.map_nil]
  rw [hsub]

/-- ★★★★★★ **THE ELABORATE IS GROUND, `comReady` AND `ctrlFree` — ∀ `d`, ∀ `W`, ∀ LAYOUT.** -/
theorem lookupElab_OKb (tbl : List Nat) (d W ab nb pb ps c : Nat) :
    OKb (lookupElab tbl d W ab nb pb ps c) = true := by
  show OKb (elabAt lookupGenv (lookupAenv tbl) (6 * d + 10) (lookupEnv d W ab nb pb ps c)
    lookupProg) = true
  rw [lookupProg_is_lookupProgOLD_with_the_coherent_release.1,
      eseq (f := 6 * d + 10) (g := 6 * d + 9) (by omega)]
  refine OKb_seq (OKb_e_X (g := 6 * d + 8) (by omega) _) ?_
  rw [ecallCoh (f := 6 * d + 9) (g := 6 * d + 8) (by omega)]
  show OKb (elabAt lookupGenv (lookupAenv tbl) (6 * d + 8) (lookupEnv d W ab nb pb ps c)
    (cohBody d W ab nb pb ps c 0 0 (c + 1))) = true
  rw [cohBody, show 6 * d + 8 = 6 * d + 8 + 0 from rfl]
  exact segCall_OKb (lookupAenv tbl) d 0 (lookupEnv d W ab nb pb ps c) _ _ _ _ _ _ _ _ _ _ _ _ rfl

theorem lookupElab_isGround (tbl : List Nat) (d W ab nb pb ps c : Nat) :
    isGround (lookupElab tbl d W ab nb pb ps c) = true := by
  have h := lookupElab_OKb tbl d W ab nb pb ps c
  simp only [OKb, Bool.and_eq_true] at h
  exact h.1.1

theorem lookupElab_comReady (tbl : List Nat) (d W ab nb pb ps c : Nat) :
    (lookupElab tbl d W ab nb pb ps c).comReady = true := by
  have h := lookupElab_OKb tbl d W ab nb pb ps c
  simp only [OKb, Bool.and_eq_true] at h
  exact h.1.2

theorem lookupElab_ctrlFree (tbl : List Nat) (d W ab nb pb ps c : Nat) :
    ctrlFree (lookupElab tbl d W ab nb pb ps c) = true := by
  have h := lookupElab_OKb tbl d W ab nb pb ps c
  simp only [OKb, Bool.and_eq_true] at h
  exact h.2


/-! ## `loopsLive` and `lowers` -/

theorem OKb_seq_right {a b : Circ} (h : OKb (a ⨾ b) = true) : OKb b = true := by
  simp only [OKb, isGround, Circ.comReady, ctrlFree, Bool.and_eq_true] at *
  exact ⟨⟨h.1.1.2, h.1.2.2⟩, h.2.2⟩

theorem lookupElab_head (tbl : List Nat) (d W ab nb pb ps c : Nat) :
    lookupElab tbl d W ab nb pb ps c
      = (Circ.X (.lit c)
         ⨾ elabAt lookupGenv (lookupAenv tbl) (6 * d + 9) (lookupEnv d W ab nb pb ps c)
             (Circ.call "unaryQROMCoh"
               [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase",
                .var "posStride", .var "ctrl", .lit 0, .lit 0,
                .add (.var "ctrl") (.lit 1)] MapExpr.idM)) := by
  show elabAt lookupGenv (lookupAenv tbl) (6 * d + 10) (lookupEnv d W ab nb pb ps c)
      lookupProg = _
  rw [lookupProg_is_lookupProgOLD_with_the_coherent_release.1,
      eseq (f := 6 * d + 10) (g := 6 * d + 9) (by omega)]
  rfl

/-- ★★★★★★ **THE PROGRAM LOWERS, AND DOES AT LEAST ONE OPERATION — ∀ `dim`, ∀ `d`, ∀ `W`,
∀ LAYOUT, ∀ TABLE.**  No `W` hypothesis is used. -/
theorem lookupLower_isSome_ops (tbl : List Nat) (dim d W ab nb pb ps c : Nat) :
    ∃ C : BaseCom dim, lookupLower tbl dim d W ab nb pb ps c = some C ∧ 0 < comOps C := by
  have hhead := lookupElab_head tbl d W ab nb pb ps c
  have hOK := lookupElab_OKb tbl d W ab nb pb ps c
  rw [hhead] at hOK
  have hR := OKb_seq_right hOK
  simp only [OKb, Bool.and_eq_true] at hR
  obtain ⟨CR, hCR⟩ := Option.isSome_iff_exists.mp
    (FormalRV.QParamSpec.toBaseCom_isSome_of_comReady_ctrlFree (dim := dim) (lookupAenv tbl) _
      hR.1.2 hR.2 (lookupEnv d W ab nb pb ps c) 0)
  refine ⟨Com.useq (Com.embedU (BaseUCom.X (0 + c))) CR, ?_, ?_⟩
  · show (lookupElab tbl d W ab nb pb ps c).toBaseCom (lookupAenv tbl) dim
        (lookupEnv d W ab nb pb ps c) 0 = _
    rw [hhead]
    exact FormalRV.QParamSpec.lower_seq_eq (lookupAenv tbl) (Ca := Com.embedU (BaseUCom.X (0 + c))) rfl hCR
  · simp only [comOps]
    omega

/-- ★★★★★ **`loopsLive` — DISCHARGED, ∀ `dim`, ∀ `env`.  ⚠ BOOKKEEPING: the elaborate has no loop
NODE at all, so this says nothing about a trip count (`lookup_loopsLive_is_vacuous`). -/
theorem lookup_loopsLive_holds (d : Nat) (tbl : List Nat) :
    ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
      FormalRV.QParamSpec.loopsRun (lookupAenv tbl) env
        (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true := by
  rintro dim env ⟨W, ab, nb, pb, ps, c, rfl, -⟩
  exact FormalRV.QParamSpec.loopsRun_of_isGround _ (lookupElab_isGround tbl d W ab nb pb ps c) _ _

/-- ★★★★★★ **`lowers` — DISCHARGED, ∀ `dim`, ∀ `env`.** -/
theorem lookup_lowers_holds (d : Nat) (tbl : List Nat) :
    ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
      ∃ C : BaseCom dim,
        (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C := by
  rintro dim env ⟨W, ab, nb, pb, ps, c, rfl, -⟩
  exact lookupLower_isSome_ops tbl dim d W ab nb pb ps c





/-- **THE BORN READ-OFF ON A BASIS STATE.** -/
theorem outcomeProb_pureOf (dim n : Nat) (hn : n < dim) (f : Nat → Bool) (b : Bool) :
    outcomeProb dim (pureOf dim f) n b = if f n = b then 1 else 0 := by
  have hcp : proj n dim b * pureOf dim f * (proj n dim b)ᴴ
      = (proj n dim b * f_to_vec dim f) * (proj n dim b * f_to_vec dim f)ᴴ :=
    conj_outer_product (proj n dim b) (f_to_vec dim f)
  show (Matrix.trace (proj n dim b * pureOf dim f * (proj n dim b)ᴴ)).re = _
  rw [hcp]
  by_cases h : f n = b
  · rw [if_pos h, f_to_vec_proj_eq dim n hn b f h]
    show (Matrix.trace (pureOf dim f)).re = 1
    rw [trace_pureOf]; simp
  · rw [if_neg h, f_to_vec_proj_neq dim n hn b f h]
    simp

/-! ## The two address branches, as basis-state channel facts -/

private theorem inVec_indicator (k : Nat) (hk : k < 2) :
    inVec 5 1 0 (fun j => if j = k then (1:ℂ) else 0) (fun _ => false)
      = f_to_vec 5 (demoIn k) := by
  show ∑ j ∈ Finset.range (2 ^ 1),
      (if j = k then (1:ℂ) else 0) • f_to_vec 5 (writeAddr 0 1 j (fun _ => false)) = _
  rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  interval_cases k <;> simp [demoIn]

-- ⚠ `outVec_indicator` (`outVec … = f_to_vec 5 (demoLoad k)`) STOOD HERE and is DELETED, not
-- withdrawn: it was true, and it was scaffolding for the one proof that used it — the withdrawn
-- pure-state `demoCom_on_branch`.  What it existed to say is now said directly, and negatively, by
-- `demoCom_is_not_the_coherent_load` below.

/-! ### ⚠⚠⚠ THE CHANNEL AT THE DEMO POINT — RECOMPUTED TWICE, AND THE ANSWER CHANGED TWICE

**(2026-08-18) `demoCom_on_branch` USED TO READ
`c_eval demoCom (pureOf 4 (demoIn k)) = pureOf 4 (demoLoad k)`, AND THAT IS FALSE.**  It is
restated below rather than deleted, and its old proof — one application of
`FormalRV/QParamSpec/Lookup.lean`'s `demoChannel_is_the_coherent_load` at the two indicator amplitude
vectors — no longer exists, because that theorem was WITHDRAWN in the same lane (`Lookup.lean`
§10a-ter-bis).  The cause is the one the whole lane turns on: `Circ.toBaseCom` now honours
`Circ.measure`'s RECORD INDEX, so the release's outcome lands on a WIRE and the output is a
rank-TWO cq state — never a `pureOf`.  **THAT HALF IS UNCHANGED AND STILL TRUE.**

⚠⚠ **(2026-08-19) THE SECOND HALF OF THAT DIAGNOSIS IS NOW FALSE, AND ITS FALSITY IS THE REPAIR.**
This block used to continue: *"AND AT THIS CONFIGURATION IT IS WORSE THAN 'rank two'.  `lookupEnv`
pins `cb := 0`, so the record slot `cb + 2^d − 2` is wire `0`, which IS `addrBase`.  The release
therefore records into the ADDRESS wire and then takes its `X`-correction decision from it, so the
correction fires on the wrong condition and **the ancilla is left DIRTY in BOTH branches**
(`demoRelease_leaves_the_ancilla_dirty`)."*

`cb` is no longer a program parameter.  The record base is the program's own qubit width
`ctrl + 1 = 4`, so the slot is wire `4`, ABOVE the whole qubit footprint `[0,3]`.  The guard now
reads the ancilla's OWN X-basis outcome, the correction fires on exactly the branch it should, and
**the ancilla comes back CLEAN in both branches** (`demoRelease_cleans_the_ancilla` — the same
statement, negated, in the same place).  ⇒ what was `lookup_A_fails_at_demo` is WITHDRAWN, and
`demoCom_is_not_the_coherent_load` survives but is re-proved through the RECORD wire instead of
the ancilla.

★ WHAT SURVIVES UNCHANGED, and it is exactly the `N` column: the release touches wires `1`, `3`
and `4` only, so the TARGET wire `2` still reads `T[k]` in both branches
(`demoOut_target_reads_the_table`) — measured through the composed channel, not asserted. -/

/-- The label the guard leaves: it reads the RECORD slot — wire `4 = ctrl + 1` at this
configuration — and on `1` applies `CZ(3,0)` (a pure phase, invisible on a density) and `X 1`.

⚠ **THE GUARD WIRE MOVED `0 ⟶ 4` ON 2026-08-19.**  Wire `0` was `addrBase`; the old definition
`if h 0 = true then …` was the aliasing, written down. -/
def demoRelBranch (h : Nat → Bool) : Nat → Bool :=
  if h 4 = true then update h 1 (!(h 1)) else h

/-- The release's record-`1` branch label (outcome `1` on the ancilla ⇒ the recording `X` fired,
on wire `4`). -/
def demoOutRec1 (k : Nat) : Nat → Bool :=
  demoRelBranch (update (update (demoLab5 (fun _ => false) k) 1 true) 4
    (!(demoLab5 (fun _ => false) k 4)))

/-- …and its record-`0` branch label. -/
def demoOutRec0 (k : Nat) : Nat → Bool :=
  demoRelBranch (update (demoLab5 (fun _ => false) k) 1 false)

/-- The `H ; CX ; H ; X` correction body of the release, as a `BaseCom` subterm of `demoCom`. -/
noncomputable def demoCorr : BaseCom 5 :=
  Com.useq
    (Com.useq (Com.embedU (BaseUCom.H 0))
      (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
    (Com.embedU (BaseUCom.X 1))

/-- A unitary that is a PURE PHASE on a basis state acts as the identity on its density. -/
private theorem c_eval_embedU_pureOf_unit {dim : Nat} (u : BaseUCom dim) (f : Nat → Bool) (z : ℂ)
    (hu : uc_eval u * f_to_vec dim f = z • f_to_vec dim f) (hz : z * star z = 1) :
    c_eval (Com.embedU u) (pureOf dim f) = pureOf dim f := by
  show uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ = _
  rw [conj_outer_product, hu, smul_outer_product, hz, one_smul]
  rfl

/-- ★ **PROVED — THE CORRECTION BODY IS `CZ(3,0)` FOLLOWED BY `X 1`, AND THE `CZ` IS INVISIBLE.**
The `H 0 ; CNOT 3 0 ; H 0` prefix is the framework's own definition of `CZ 3 0`, which is diagonal
with entries `±1`; the sign dies under `ρ ↦ UρU†`.  ⇒ on a basis label the whole correction is
`X 1`. -/
theorem demoCorr_on_basis (h : Nat → Bool) :
    c_eval demoCorr (pureOf 5 h) = pureOf 5 (update h 1 (!(h 1))) := by
  have hmerge : BaseCom.c_equiv
      (Com.useq (Com.embedU (BaseUCom.H 0 : BaseUCom 5))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
      (Com.embedU (BaseUCom.CZ 3 0 : BaseUCom 5)) :=
    BaseCom.c_equiv_trans
      (BaseCom.c_useq_congr _ _ _ _ (BaseCom.c_equiv_refl _)
        (BaseCom.c_equiv_useq_embedU_embedU _ _))
      (BaseCom.c_equiv_useq_embedU_embedU _ _)
  have hcz : c_eval (Com.embedU (BaseUCom.CZ 3 0 : BaseUCom 5)) (pureOf 5 h) = pureOf 5 h := by
    refine c_eval_embedU_pureOf_unit _ h (if h 3 && h 0 then (-1 : ℂ) else 1)
      (f_to_vec_CZ 5 3 0 (by norm_num) (by norm_num) (by norm_num) h) ?_
    by_cases hb : h 3 && h 0 <;> simp [hb]
  show c_eval (Com.embedU (BaseUCom.X 1 : BaseUCom 5))
      (c_eval (Com.useq (Com.embedU (BaseUCom.H 0 : BaseUCom 5))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0)))) (pureOf 5 h)) = _
  rw [hmerge, hcz]
  exact FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf 5 _ _ _
    (f_to_vec_X_uc_eval 5 1 (by norm_num) h)

/-- ★ **PROVED — THE GUARD READS WIRE `4`.**  ⚠ Wire `4` is `ctrl + 1`, the program's first record
slot: PRIVATE, above every qubit band.  This statement used to read *"THE GUARD READS WIRE `0`.
Wire `0` is `addrBase`, not a private record slot; that is the aliasing, stated as a channel
fact"* — the aliasing is gone, and this is the same fact at the repaired index. -/
theorem demoGuard_on_basis (h : Nat → Bool) :
    c_eval (Com.meas 4 demoCorr Com.cskip) (pureOf 5 h) = pureOf 5 (demoRelBranch h) := by
  rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf 5 4 (by norm_num)]
  by_cases hb : h 4 = true
  · rw [if_pos hb, demoCorr_on_basis, demoRelBranch, if_pos hb]
  · simp only [Bool.not_eq_true] at hb
    rw [if_neg (by simp [hb]), BaseCom.c_eval_skip, demoRelBranch, if_neg (by simp [hb])]

/-- ★★★★★ **PROVED — THE RECORDED X-BASIS RELEASE ON A BASIS LABEL: TWO HALF-WEIGHT BRANCHES.**
`H 1` splits the ancilla, the recording measurement writes the outcome onto wire `4`, and the guard
then reads wire `4`.  ⚠ Compare `RecordedRelease.ff_mxAtCell_records_and_releases`, whose `hne`
(record wire ≠ data wire) and `hclear` (record wire clean) are the two hypotheses this
configuration used to VIOLATE and now meets — `hne` structurally (`4 ∉ [0,3]`) and `hclear` by
`cleanInput`'s third clause.  ⇒ the two labels below share their DATA and differ only on wire `4`,
which is exactly that theorem's shape. -/
theorem demoRelease_on_basis (g : Nat → Bool) :
    c_eval demoRelease (pureOf 5 g)
      = ((1 : ℂ) / 2) • pureOf 5 (demoRelBranch (update (update g 1 true) 4 (!(g 4))))
        + ((1 : ℂ) / 2) • pureOf 5 (demoRelBranch (update g 1 false)) := by
  have hX : c_eval (Com.embedU (BaseUCom.X 4 : BaseUCom 5)) (pureOf 5 (update g 1 true))
      = pureOf 5 (update (update g 1 true) 4 (!(g 4))) := by
    refine FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf 5 _ _ _ ?_
    rw [f_to_vec_X_uc_eval 5 4 (by norm_num) _]
    congr 2
  have hmid : c_eval (Com.meas 1 (Com.embedU (BaseUCom.X 4 : BaseUCom 5)) Com.cskip)
        (c_eval (Com.embedU (BaseUCom.H 1 : BaseUCom 5)) (pureOf 5 g))
      = ((1 : ℂ) / 2) • pureOf 5 (update (update g 1 true) 4 (!(g 4)))
        + ((1 : ℂ) / 2) • pureOf 5 (update g 1 false) := by
    rw [BaseCom.c_eval_meas,
      FormalRV.Shor.ProgramAdapters.RecordedRelease.h_branch_density 5 1 (by norm_num) g true,
      FormalRV.Shor.ProgramAdapters.RecordedRelease.h_branch_density 5 1 (by norm_num) g false,
      BaseCom.c_eval_skip, BaseCom.c_eval_smul, hX]
  show c_eval (Com.meas 4 demoCorr Com.cskip)
      (c_eval (Com.meas 1 (Com.embedU (BaseUCom.X 4 : BaseUCom 5)) Com.cskip)
        (c_eval (Com.embedU (BaseUCom.H 1 : BaseUCom 5)) (pureOf 5 g))) = _
  rw [hmid, BaseCom.c_eval_add, BaseCom.c_eval_smul, BaseCom.c_eval_smul,
    demoGuard_on_basis, demoGuard_on_basis]

/-- **PROVED — THE REVERSIBLE PREFIX ON ONE ADDRESS BRANCH.**  `demoPrefix_transports_the_superposition`
at the indicator of `k`. -/
theorem demoPre_on_branch (k : Nat) (hk : k < 2) :
    c_eval demoPreComOLD (pureOf 5 (demoIn k)) = pureOf 5 (demoLab5 (fun _ => false) k) := by
  have hind : ∀ h : Nat → (Nat → Bool),
      demoVec h (fun j => if j = k then (1 : ℂ) else 0) = f_to_vec 5 (h k) := by
    intro h
    show ∑ j ∈ Finset.range 2, (if j = k then (1 : ℂ) else 0) • f_to_vec 5 (h j) = _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    interval_cases k <;> simp
  have h := demoPrefix_transports_the_superposition (fun j => if j = k then (1 : ℂ) else 0)
    (fun _ => false)
  rw [hind (demoLab0 (fun _ => false)), hind (demoLab5 (fun _ => false))] at h
  exact h

/-- ⚠★★★★★ **RESTATED — THE SHIPPED LOWERING SENDS EACH ADDRESS BRANCH TO A TWO-BRANCH MIXTURE.**
This claim used to be `= pureOf 5 (demoLoad k)`; see the section header for why that is now false and
where its proof went. -/
theorem demoCom_on_branch (k : Nat) (hk : k < 2) :
    c_eval demoCom (pureOf 5 (demoIn k))
      = ((1 : ℂ) / 2) • pureOf 5 (demoOutRec1 k) + ((1 : ℂ) / 2) • pureOf 5 (demoOutRec0 k) := by
  rw [demoCom_splits, demoPre_on_branch k hk, demoRelease_on_basis]
  rfl

/-- ★★★★★★ **PROVED — THE ANCILLA COMES BACK CLEAN, IN BOTH BRANCHES, AT ADDRESS `1`.**

⚠⚠⚠ **THIS THEOREM WAS `demoRelease_leaves_the_ancilla_dirty`, AND IT IS REFUTED BY THE REPAIR,
NOT MERELY RESTATED.**  It read, and PROVED,

    demoOutRec1 1 1 = true ∧ demoOutRec0 1 1 = true

with the reason: *"The `X`-correction that should release wire `1` fires off wire `0` — the record
slot, which at this layout IS the address wire — so it fires on the record-`0` branch and not on
the record-`1` branch, and wire `1` ends `|1⟩` either way."*  That was true, and it was the whole
content of `lookup_A_fails_at_demo`.

The guard now reads wire `4`, the private record slot, which carries the ancilla's OWN X-basis
outcome: on the record-`1` branch it is `true` and the correction fires (`1 ↦ ¬true = false`); on
the record-`0` branch it is `false` and the ancilla was already set `false` by the branch label.
⇒ BOTH conjuncts flip. -/
theorem demoRelease_cleans_the_ancilla :
    demoOutRec1 1 1 = false ∧ demoOutRec0 1 1 = false := by
  constructor <;>
    simp [demoOutRec1, demoOutRec0, demoRelBranch, update, demoLab5, demoLab4, demoLab3, demoLab2,
      demoLab1, demoLab0, writeAddr]

/-- ★★★★★ **PROVED — CONDITIONING THE OUTPUT ON "THE RECORD READS `|0⟩`" KEEPS HALF THE WEIGHT.**

⚠⚠ **THIS THEOREM WAS `demoCom_ancilla_false_slice_is_zero`, AND IT IS REFUTED.**  It read

    recSlice 5 1 false (c_eval demoCom (pureOf 4 (demoIn 1))) = 0

— the ANCILLA's `false` slice was `0`, because *"both half-weight branches read `true` there, so
the `false` projector annihilates the whole state"*.  With the ancilla clean in both branches
(`demoRelease_cleans_the_ancilla`) that slice is now the WHOLE state, not `0`.

What replaces it slices the RECORD wire instead, and it is the fact §4-bis says a recording release
produces: the two half-weight branches share their DATA label and differ EXACTLY on wire `4`, so
each record slice keeps one of them.  ⇒ the output is rank two on the record band and cannot be any
`pureOf`, which is what `demoCom_is_not_the_coherent_load` now runs on. -/
theorem demoCom_record_false_slice_is_half :
    FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice 5 4 false
        (c_eval demoCom (pureOf 5 (demoIn 1)))
      = ((1 : ℂ) / 2) • pureOf 5 (demoOutRec0 1) := by
  rw [demoCom_on_branch 1 (by norm_num),
    FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_add,
    FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_smul,
    FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_smul,
    FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_pureOf 5 4 (by norm_num),
    FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_pureOf 5 4 (by norm_num),
    if_neg (by
      show ¬ (demoOutRec1 1 4 = false)
      simp [demoOutRec1, demoRelBranch, update, demoLab5, demoLab4, demoLab3, demoLab2,
        demoLab1, demoLab0, writeAddr]),
    if_pos (by
      show demoOutRec0 1 4 = false
      simp [demoOutRec0, demoRelBranch, update, demoLab5, demoLab4, demoLab3, demoLab2,
        demoLab1, demoLab0, writeAddr])]
  rw [smul_zero, zero_add]

/-- ⚠★★★★★ **PROVED — THE SHIPPED LOWERING IS *NOT* THE IDEAL COHERENT LOAD, AT ONE ADDRESS.**
This is the honest negative replacement for the withdrawn pure-state `demoCom_on_branch`.

⚠ **THE STATEMENT IS UNCHANGED; THE ROUTE TO IT IS NOT.**  It used to run through the ANCILLA:
the ideal `demoLoad 1` returns wire `1` to `|0⟩` and the shipped channel did not.  That reason is
gone — the ancilla IS clean now.  The reason that remains is §4-bis's, and it is the structural
one: the release RECORDS, so the output carries the outcome on wire `4` and is rank two there,
while `demoLoad 1` leaves wire `4` at `f 4 = false`.  Slicing the record at `false` keeps weight
`½` on the left and weight `1` on the right. -/
theorem demoCom_is_not_the_coherent_load :
    c_eval demoCom (pureOf 5 (demoIn 1)) ≠ pureOf 5 (demoLoad 1) := by
  intro heq
  have h0 := demoCom_record_false_slice_is_half
  rw [heq, FormalRV.Shor.ProgramAdapters.RecordedRelease.recSlice_pureOf 5 4 (by norm_num),
    if_pos (by rfl)] at h0
  have htr := congrArg Matrix.trace h0
  rw [trace_pureOf, Matrix.trace_smul, trace_pureOf] at htr
  norm_num at htr

/-- ★★★ **PROVED — AND THE TARGET WIRE STILL READS THE TABLE.**  The release touches wires `1`, `3`
and `4` only, so wire `2` carries `T[k]` in BOTH branches — which is exactly what `lookupNmoves`
reads, and the reason `N` is untouched by everything that moved on the `S` line. -/
theorem demoOut_target_reads_the_table (k : Nat) (hk : k < 2) :
    demoOutRec1 k 2 = (k == 1) ∧ demoOutRec0 k 2 = (k == 1) := by
  interval_cases k <;>
    constructor <;>
    simp [demoOutRec1, demoOutRec0, demoRelBranch, update, demoLab5, demoLab4, demoLab3, demoLab2,
      demoLab1, demoLab0, writeAddr]

/-! ### The Born read-off is linear — needed because the output is no longer a single `pureOf` -/

theorem outcomeProb_add (dim n : Nat) (b : Bool) (ρ σ : DensityMat dim) :
    outcomeProb dim (ρ + σ) n b = outcomeProb dim ρ n b + outcomeProb dim σ n b := by
  show (Matrix.trace (proj n dim b * (ρ + σ) * (proj n dim b)ᴴ)).re = _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rfl

theorem outcomeProb_half (dim n : Nat) (b : Bool) (ρ : DensityMat dim) :
    outcomeProb dim (((1 : ℂ) / 2) • ρ) n b = outcomeProb dim ρ n b / 2 := by
  show (Matrix.trace (proj n dim b * (((1 : ℂ) / 2) • ρ) * (proj n dim b)ᴴ)).re = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  show ((1 : ℂ) / 2).re * (Matrix.trace (proj n dim b * ρ * (proj n dim b)ᴴ)).re
      - ((1 : ℂ) / 2).im * (Matrix.trace (proj n dim b * ρ * (proj n dim b)ᴴ)).im = _
  simp [outcomeProb]
  ring

/-- ★★★★★ **PROVED — `lookupNmoves`, the last open half of `lookup_N`.**  ⚠ Re-proved from scratch
on 2026-08-18: the old route went through `demoCom_on_branch`'s WITHDRAWN pure-state form.  The
claim itself has NOT moved — it reads wire `2`, which the recorded release does not touch. -/
theorem lookup_N_moves_holds : lookupNmoves := by
  refine ⟨demoCom, demoCom_is_the_lowering, ?_, ?_⟩
  · rw [demoCom_on_branch 0 (by norm_num), outcomeProb_add, outcomeProb_half, outcomeProb_half,
      outcomeProb_pureOf 5 2 (by norm_num), outcomeProb_pureOf 5 2 (by norm_num),
      if_neg (by rw [(demoOut_target_reads_the_table 0 (by norm_num)).1]; simp),
      if_neg (by rw [(demoOut_target_reads_the_table 0 (by norm_num)).2]; simp)]
    norm_num
  · rw [demoCom_on_branch 1 (by norm_num), outcomeProb_add, outcomeProb_half, outcomeProb_half,
      outcomeProb_pureOf 5 2 (by norm_num), outcomeProb_pureOf 5 2 (by norm_num),
      if_pos (by rw [(demoOut_target_reads_the_table 1 (by norm_num)).1]; simp),
      if_pos (by rw [(demoOut_target_reads_the_table 1 (by norm_num)).2]; simp)]
    norm_num

/-- ★ …and therefore `lookup_N` is CLOSED. -/
theorem lookup_N_holds : lookup_N := lookup_N_iff_moves.mpr lookup_N_moves_holds





/-! ## §A1. WHAT THE IDEAL LOAD DOES TO THE THREE BANDS -/

/-- The strided target band lies at or above `posBase`, so a wire BELOW `posBase` carries no word
bit. -/
theorem wordBitAt_none_of_lt (pb ps W w : Nat) (h : w < pb) : wordBitAt pb ps W w = none := by
  refine List.find?_eq_none.mpr (fun i _ => ?_)
  simp only [beq_iff_eq, posAt]
  omega

/-- ★ **THE ANCILLA BAND IS UNTOUCHED BY THE IDEAL LOAD.** -/
theorem loadAt_on_anc (tbl : List Nat) (d W ab nb pb ps ctrl k i : Nat)
    (hanc : ab + d ≤ nb) (hpos : nb + d ≤ pb) (hctrl : pb + ps * W ≤ ctrl) (hi : i < d)
    (f : Nat → Bool) :
    loadAt tbl d W ab pb ps ctrl k f (nb + i) = f (nb + i) := by
  have h1 : nb + i < pb := by omega
  have h2 : nb + i ≠ ctrl := by
    have : ps * W + pb ≥ pb := Nat.le_add_left _ _
    omega
  simp only [loadAt, setBit, xorWord, writeAddr, if_neg h2,
    wordBitAt_none_of_lt pb ps W (nb + i) h1]
  rw [if_neg (by omega)]

/-- ★ **THE HELD CONTROL WIRE COMES BACK `|1⟩`.** -/
theorem loadAt_on_ctrl (tbl : List Nat) (d W ab pb ps ctrl k : Nat) (f : Nat → Bool) :
    loadAt tbl d W ab pb ps ctrl k f ctrl = true := by
  simp [loadAt, setBit]

/-- ★ **THE ADDRESS BAND STILL READS `k`** — the fact that makes the branches distinguishable. -/
theorem loadAt_on_addr (tbl : List Nat) (d W ab nb pb ps ctrl k i : Nat)
    (hanc : ab + d ≤ nb) (hpos : nb + d ≤ pb) (hctrl : pb + ps * W ≤ ctrl) (hi : i < d)
    (f : Nat → Bool) :
    loadAt tbl d W ab pb ps ctrl k f (ab + i) = k.testBit i := by
  have h1 : ab + i < pb := by omega
  have h2 : ab + i ≠ ctrl := by
    have : ps * W + pb ≥ pb := Nat.le_add_left _ _
    omega
  simp only [loadAt, setBit, xorWord, writeAddr, if_neg h2,
    wordBitAt_none_of_lt pb ps W (ab + i) h1]
  rw [if_pos (by omega)]
  simp

/-! ## §A2. SUPPORT OF A SUPERPOSITION WITH A CONSTANT BIT -/

theorem supported_of_labels (dim q : Nat) (hq : q < dim) (b : Bool) (S : Finset Nat) (α : Nat → ℂ)
    (F : Nat → (Nat → Bool)) (hF : ∀ k ∈ S, F k q = b) :
    SupportedAt dim q b (pureVec dim (∑ k ∈ S, α k • f_to_vec dim (F k))) := by
  have hψ : proj q dim b * (∑ k ∈ S, α k • f_to_vec dim (F k))
      = ∑ k ∈ S, α k • f_to_vec dim (F k) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Matrix.mul_smul, f_to_vec_proj_eq dim q hq b (F k) (hF k hk)]
  show proj q dim b * ((∑ k ∈ S, α k • f_to_vec dim (F k))
      * (∑ k ∈ S, α k • f_to_vec dim (F k))ᴴ) * (proj q dim b)ᴴ = _
  rw [conj_outer_product (proj q dim b), hψ]
  rfl

theorem annihilated_of_labels (dim q : Nat) (hq : q < dim) (b : Bool) (S : Finset Nat)
    (α : Nat → ℂ) (F : Nat → (Nat → Bool)) (hF : ∀ k ∈ S, F k q ≠ b) :
    proj q dim b * (pureVec dim (∑ k ∈ S, α k • f_to_vec dim (F k))) * (proj q dim b)ᴴ = 0 := by
  have hψ : proj q dim b * (∑ k ∈ S, α k • f_to_vec dim (F k)) = 0 := by
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [Matrix.mul_smul, f_to_vec_proj_neq dim q hq b (F k) (hF k hk), smul_zero]
  show proj q dim b * ((∑ k ∈ S, α k • f_to_vec dim (F k))
      * (∑ k ∈ S, α k • f_to_vec dim (F k))ᴴ) * (proj q dim b)ᴴ = _
  rw [conj_outer_product (proj q dim b), hψ]
  simp

/-! ## §A3. THE STATE IS NOT THE ZERO MATRIX -/

/-- ★ **THE AMPLITUDE IS READ OFF THE LABEL.**  At distinct labels the superposition's entry at
`F k₀`'s index is exactly `α k₀`.  Factored out of `pureVec_sum_ne_zero` on 2026-08-20 because the
recorded reading needs the ENTRY, not just the non-vanishing — `weighted_pureVec_sum_ne_zero` takes
one summand's entry and the positivity of the rest. -/
theorem sum_labels_entry (dim : Nat) (S : Finset Nat) (α : Nat → ℂ) (F : Nat → (Nat → Bool))
    (hinj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' →
      funbool_to_nat dim (F k) ≠ funbool_to_nat dim (F k'))
    (k0 : Nat) (hk0 : k0 ∈ S) :
    (∑ k ∈ S, α k • f_to_vec dim (F k))
        (⟨funbool_to_nat dim (F k0), funbool_to_nat_lt dim (F k0)⟩ : Fin (2 ^ dim)) 0
      = α k0 := by
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single k0]
  · rw [Matrix.smul_apply, smul_eq_mul, f_to_vec_apply, if_pos rfl, mul_one]
  · intro k hk hne
    rw [Matrix.smul_apply, smul_eq_mul, f_to_vec_apply,
      if_neg (fun hEq => hinj k0 hk0 k hk (Ne.symm hne) hEq), mul_zero]
  · intro h; exact absurd hk0 h

theorem pureVec_sum_ne_zero (dim : Nat) (S : Finset Nat) (α : Nat → ℂ) (F : Nat → (Nat → Bool))
    (hinj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' →
      funbool_to_nat dim (F k) ≠ funbool_to_nat dim (F k'))
    (k0 : Nat) (hk0 : k0 ∈ S) (hα : α k0 ≠ 0) :
    pureVec dim (∑ k ∈ S, α k • f_to_vec dim (F k)) ≠ 0 := by
  set i0 : Fin (2 ^ dim) := ⟨funbool_to_nat dim (F k0), funbool_to_nat_lt dim (F k0)⟩ with hi0
  have hcomp : (∑ k ∈ S, α k • f_to_vec dim (F k)) i0 0 = α k0 := by
    rw [Matrix.sum_apply]
    rw [Finset.sum_eq_single k0]
    · rw [Matrix.smul_apply, smul_eq_mul, f_to_vec_apply, if_pos rfl, mul_one]
    · intro k hk hne
      rw [Matrix.smul_apply, smul_eq_mul, f_to_vec_apply,
        if_neg (fun hEq => hinj k0 hk0 k hk (Ne.symm hne) hEq), mul_zero]
    · intro h; exact absurd hk0 h
  intro hzero
  have hentry : (pureVec dim (∑ k ∈ S, α k • f_to_vec dim (F k))) i0 i0 = 0 := by
    rw [hzero]; rfl
  rw [show pureVec dim (∑ k ∈ S, α k • f_to_vec dim (F k))
      = (∑ k ∈ S, α k • f_to_vec dim (F k)) * (∑ k ∈ S, α k • f_to_vec dim (F k))ᴴ from rfl,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, hcomp] at hentry
  exact hα (by simpa using mul_eq_zero.mp hentry)

/-- ★ **THE `2^d` LOADED BRANCHES CARRY DISTINCT LABELS** — because the address band still reads
`k`. -/
theorem loadAt_labels_inj (tbl : List Nat) (dim d W ab nb pb ps ctrl : Nat)
    (hanc : ab + d ≤ nb) (hpos : nb + d ≤ pb) (hctrl : pb + ps * W ≤ ctrl) (hdim : ctrl < dim)
    (f : Nat → Bool) :
    ∀ k ∈ Finset.range (2 ^ d), ∀ k' ∈ Finset.range (2 ^ d), k ≠ k' →
      funbool_to_nat dim (loadAt tbl d W ab pb ps ctrl k f)
        ≠ funbool_to_nat dim (loadAt tbl d W ab pb ps ctrl k' f) := by
  intro k hk k' hk' hne hEq
  refine hne (Nat.eq_of_testBit_eq (fun i => ?_))
  by_cases hi : i < d
  · -- ⚠ `funbool_to_nat` is BIG-ENDIAN: nat bit `j` is wire `dim - 1 - j`.
    have hjlt : dim - 1 - (ab + i) < dim := by omega
    have hrw : dim - 1 - (dim - 1 - (ab + i)) = ab + i := by omega
    have e1 := FormalRV.Framework.funbool_to_nat_testBit dim
      (loadAt tbl d W ab pb ps ctrl k f) (dim - 1 - (ab + i)) hjlt
    have e2 := FormalRV.Framework.funbool_to_nat_testBit dim
      (loadAt tbl d W ab pb ps ctrl k' f) (dim - 1 - (ab + i)) hjlt
    rw [hrw, loadAt_on_addr tbl d W ab nb pb ps ctrl k i hanc hpos hctrl hi f] at e1
    rw [hrw, loadAt_on_addr tbl d W ab nb pb ps ctrl k' i hanc hpos hctrl hi f] at e2
    rw [← e1, ← e2, hEq]
  · have hb : (2:Nat) ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hb),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk') hb)]


/-! ## §A4. ★★★★★ `A` IS A COROLLARY OF `S` — at abstract `dim`, `d`, `W`, layout and table

⚠⚠★★★★★★ **THE HYPOTHESIS MOVED FROM `lookupS` TO `lookupS_recorded` ON 2026-08-20, AND THAT IS A
REPAIR OF A VACUITY, NOT A CONVENIENCE.**  `lookupS_fails_at_the_shipped_lowering` (§A5 below)
PROVES the old hypothesis FALSE at `(1, demoTbl)`, so `lookupA_pointwise` and
`lookup_A_holds_of_S` were implications with a refuted antecedent — they discharged
`GadgetSpec.A_holds` only in the sense that anything follows from `False`.

★ THE THREE ARGUMENTS SURVIVE UNCHANGED; ONLY THE PLUMBING IS NEW.  The recorded postcondition is a
FINITE POSITIVE COMBINATION of the very `pureVec (outVec …)` operators the old one was a single
copy of, so §A2's `supported_of_labels` / `annihilated_of_labels` apply SUMMAND-WISE and are lifted
by `supported_of_sum` / `annihilated_of_sum` (both one line of `Finset.mul_sum`).  Two things do
change and both are stated:

* `A1`'s band fact now reads the RECORD-PATTERNED surrounding state `writeAddr (ctrl+1) (2^d−1) r f`
  instead of `f`.  `loadAt_on_anc` is already ∀-`f`, and `writeAddr_below_base` is the one new
  ingredient: the record band starts at `ctrl + 1`, strictly above every qubit band, so the pattern
  cannot reach `ancBase + i`.  ⚠ That is `LookupW.hanc/hpos/hctrl` doing work, not an assumption.
* `A3`'s non-vanishing is no longer `pureVec_sum_ne_zero` directly: the state is a SUM of rank-one
  densities and cancellation has to be EXCLUDED.  `weighted_pureVec_sum_ne_zero` does it by
  POSITIVITY — every summand's `(i₀, i₀)` entry is `2^{−(2^d−1)}·‖·‖² ≥ 0` and the `r = 0` one is
  `> 0` — so no injectivity ACROSS record patterns is needed.  ⚠ Do not "simplify" it to a single
  entry argument: the summands are not orthogonal by any hypothesis available here. -/

/-- ★ A record pattern written at `base` cannot be read below `base`.  The one new band fact the
recorded reading needs, and it is `writeAddr`'s `if` and nothing else. -/
theorem writeAddr_below_base (base len r : Nat) (f : Nat → Bool) (w : Nat) (hw : w < base) :
    writeAddr base len r f w = f w := by
  simp only [writeAddr]
  rw [if_neg (by omega)]

/-- ★ SUPPORT IS PRESERVED BY A LINEAR COMBINATION.  `SupportedAt` is `P ρ Pᴴ = ρ`, linear in `ρ`,
so a summand-wise proof lifts. -/
theorem supported_of_sum (dim q : Nat) (b : Bool) (T : Finset Nat) (c : ℂ)
    (ρ : Nat → DensityMat dim) (h : ∀ r ∈ T, SupportedAt dim q b (ρ r)) :
    SupportedAt dim q b (∑ r ∈ T, c • ρ r) := by
  show proj q dim b * (∑ r ∈ T, c • ρ r) * (proj q dim b)ᴴ = ∑ r ∈ T, c • ρ r
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, h r hr]

/-- ★ …and so is annihilation. -/
theorem annihilated_of_sum (dim q : Nat) (b : Bool) (T : Finset Nat) (c : ℂ)
    (ρ : Nat → DensityMat dim)
    (h : ∀ r ∈ T, proj q dim b * ρ r * (proj q dim b)ᴴ = 0) :
    proj q dim b * (∑ r ∈ T, c • ρ r) * (proj q dim b)ᴴ = 0 := by
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero (fun r hr => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, h r hr, smul_zero]

/-- ★★★★★ **A UNIFORM MIXTURE OF RANK-ONE DENSITIES IS NON-ZERO IF ONE OF ITS VECTORS IS.**

⚠ THE POINT IS THAT CANCELLATION IS EXCLUDED WITHOUT ANY ORTHOGONALITY HYPOTHESIS.  The `(i₀, i₀)`
entry of `pureVec dim v` is `‖v i₀‖²`, a NON-NEGATIVE REAL, and the weights are positive; so the
real part of the sum's `(i₀, i₀)` entry is a sum of non-negatives with one positive term.  That is
what `pureVec_sum_ne_zero` does for a single ket, one level up. -/
theorem weighted_pureVec_sum_ne_zero (dim N : Nat) (T : Finset Nat)
    (v : Nat → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (i0 : Fin (2 ^ dim))
    (r0 : Nat) (hr0 : r0 ∈ T) (hv : v r0 i0 0 ≠ 0) :
    (∑ r ∈ T, ((1 : ℂ) / 2 ^ N) • pureVec dim (v r)) ≠ 0 := by
  intro h0
  have hentry : (∑ r ∈ T, ((1 : ℂ) / 2 ^ N) • pureVec dim (v r)) i0 i0 = 0 := by
    rw [h0]; rfl
  rw [Matrix.sum_apply] at hentry
  have hterm : ∀ r : Nat,
      ((((1 : ℂ) / 2 ^ N) • pureVec dim (v r)) i0 i0).re
        = (1 / 2 ^ N : ℝ) * Complex.normSq (v r i0 0) := by
    intro r
    rw [Matrix.smul_apply, smul_eq_mul]
    show (((1 : ℂ) / 2 ^ N) * ((v r * (v r)ᴴ) i0 i0)).re = _
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, show ((1 : ℂ) / 2 ^ N) = ((1 / 2 ^ N : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre := congrArg Complex.re hentry
  rw [Complex.re_sum] at hre
  simp only [hterm, Complex.zero_re] at hre
  have hpos : 0 < ∑ r ∈ T, (1 / 2 ^ N : ℝ) * Complex.normSq (v r i0 0) := by
    refine Finset.sum_pos'
      (fun r _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _)) ⟨r0, hr0, ?_⟩
    exact mul_pos (by positivity) (by simpa [Complex.normSq_pos] using hv)
  rw [hre] at hpos
  exact lt_irrefl _ hpos

/-- ★★★★★ **PROVED — THE THREE `A` CLAUSES FOLLOW FROM `S` AT ANY `W`-ADMITTED POINT.**

Nothing here is specific to a configuration: `A1` is the band argument (`loadAt_on_anc` +
`writeAddr_below_base` + `cleanInput`), `A2` is `setBit … ctrl true`, and `A3` is the annihilation
of a state whose every branch has `ctrl = |1⟩`, which is a contradiction only because the state is
NON-ZERO — and that is `weighted_pureVec_sum_ne_zero` at the label injectivity
`loadAt_labels_inj`.

⚠ `hS` is `lookupS_recorded`, NOT `lookupS`, since 2026-08-20.  See the section header. -/
theorem lookupA_pointwise (tbl : List Nat) (dim d W ab nb pb ps ctrl : Nat)
    (hW : LookupW tbl dim d W ab nb pb ps ctrl)
    (C : BaseCom dim) (hS : lookupS_recorded d tbl dim (lookupEnv d W ab nb pb ps ctrl) C)
    (α : Nat → ℂ) (f : Nat → Bool) (hclean : cleanInput d nb ctrl f) :
    (∀ i, i < d → SupportedAt dim (nb + i) false (c_eval C (pureVec dim (inVec dim d ab α f))))
      ∧ SupportedAt dim ctrl true (c_eval C (pureVec dim (inVec dim d ab α f)))
      ∧ ((∃ k, k < 2 ^ d ∧ α k ≠ 0) →
          ¬ SupportedAt dim ctrl false (c_eval C (pureVec dim (inVec dim d ab α f)))) := by
  have hslack : pb ≤ pb + ps * W := Nat.le_add_right _ _
  have hanc := hW.hanc; have hpos := hW.hpos; have hctrl := hW.hctrl; have hdim := hW.hdim
  -- ⚠ `LookupW.hdim` was `ctrl < dim` and is now `ctrl + 2 ^ d ≤ dim`; the qubit-band lemmas
  -- below still want the strict form, and `omega` cannot see `0 < 2 ^ d` on its own.
  have hpow : 0 < 2 ^ d := by positivity
  have hctrldim : ctrl < dim := by omega
  have heq := hS W ab nb pb ps ctrl rfl hW α f hclean
  -- The record-patterned surrounding state, and the fact that it agrees with `f` on every QUBIT.
  have hgq : ∀ (r w : Nat), w ≤ ctrl → writeAddr (ctrl + 1) (2 ^ d - 1) r f w = f w :=
    fun r w hw => writeAddr_below_base (ctrl + 1) (2 ^ d - 1) r f w (by omega)
  have hout : ∀ r : Nat,
      pureVec dim (outVec tbl dim d W ab pb ps ctrl α (writeAddr (ctrl + 1) (2 ^ d - 1) r f))
        = pureVec dim (∑ k ∈ Finset.range (2 ^ d),
            α k • f_to_vec dim
              (loadAt tbl d W ab pb ps ctrl k (writeAddr (ctrl + 1) (2 ^ d - 1) r f))) :=
    fun _ => rfl
  rw [heq]
  simp only [hout]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · refine supported_of_sum dim (nb + i) false _ _ _ (fun r _ => ?_)
    refine supported_of_labels dim (nb + i) (by omega) false _ α _ (fun k _ => ?_)
    rw [loadAt_on_anc tbl d W ab nb pb ps ctrl k i hanc hpos hctrl hi
        (writeAddr (ctrl + 1) (2 ^ d - 1) r f),
      hgq r (nb + i) (by omega)]
    exact hclean.1 i hi
  · refine supported_of_sum dim ctrl true _ _ _ (fun r _ => ?_)
    exact supported_of_labels dim ctrl hctrldim true _ α _
      (fun k _ => loadAt_on_ctrl tbl d W ab pb ps ctrl k
        (writeAddr (ctrl + 1) (2 ^ d - 1) r f))
  · rintro ⟨k0, hk0, hα⟩ hsup
    have hz := annihilated_of_sum dim ctrl false (Finset.range (2 ^ (2 ^ d - 1)))
      ((1 : ℂ) / 2 ^ (2 ^ d - 1))
      (fun r => pureVec dim (∑ k ∈ Finset.range (2 ^ d),
        α k • f_to_vec dim
          (loadAt tbl d W ab pb ps ctrl k (writeAddr (ctrl + 1) (2 ^ d - 1) r f))))
      (fun r _ => annihilated_of_labels dim ctrl hctrldim false (Finset.range (2 ^ d)) α
        (fun k => loadAt tbl d W ab pb ps ctrl k (writeAddr (ctrl + 1) (2 ^ d - 1) r f))
        (fun k _ => by
          show loadAt tbl d W ab pb ps ctrl k
            (writeAddr (ctrl + 1) (2 ^ d - 1) r f) ctrl ≠ false
          rw [loadAt_on_ctrl]
          exact Bool.noConfusion))
    refine weighted_pureVec_sum_ne_zero dim (2 ^ d - 1) (Finset.range (2 ^ (2 ^ d - 1)))
      (fun r => ∑ k ∈ Finset.range (2 ^ d),
        α k • f_to_vec dim
          (loadAt tbl d W ab pb ps ctrl k (writeAddr (ctrl + 1) (2 ^ d - 1) r f)))
      ⟨funbool_to_nat dim
          (loadAt tbl d W ab pb ps ctrl k0 (writeAddr (ctrl + 1) (2 ^ d - 1) 0 f)),
        funbool_to_nat_lt dim _⟩ 0
      (Finset.mem_range.mpr (by positivity)) ?_
      (hsup.symm.trans hz)
    -- ⚠ `α k0 ≠ 0` is transported through the entry lemma at the `r = 0` record pattern; the
    -- other `2^(2^d−1) − 1` patterns contribute NON-NEGATIVELY and are never inspected.
    exact fun hzero => hα
      ((sum_labels_entry dim (Finset.range (2 ^ d)) α
        (fun k => loadAt tbl d W ab pb ps ctrl k (writeAddr (ctrl + 1) (2 ^ d - 1) 0 f))
        (loadAt_labels_inj tbl dim d W ab nb pb ps ctrl hanc hpos hctrl hctrldim
          (writeAddr (ctrl + 1) (2 ^ d - 1) 0 f))
        k0 (Finset.mem_range.mpr hk0)).symm.trans hzero)

/-- ★★★★★★ **DISCHARGED — `GadgetSpec.A_holds`, GIVEN `S_holds`.**  ⚠ This does not prove `A`; it
proves that `A` is not a SECOND obligation.  `Lookup.lean` §5 argued exactly this in prose and said
`A` earns its own line "only because `S` is FALSE for this program" — and that sentence was RIGHT
about `lookupS`, which IS false for this program.  Since 2026-08-20 `hS` is `lookupS_recorded`, the
reading a recording release can meet, so this implication finally has an antecedent that is merely
UNPROVED rather than REFUTED.  ⚠ Until then it was a vacuous discharge: `A_holds` was being derived
from a hypothesis `lookupS_holds_is_refuted_at_demoTbl` proves uninhabited. -/
theorem lookup_A_holds_of_S (d : Nat) (tbl : List Nat)
    (hS : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
        (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C) :
    ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env := by
  rintro dim env hw W ab nb pb ps c henv hW'
  subst henv
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, -⟩ := lookupLower_isSome_ops tbl dim d W ab nb pb ps c
    exact ⟨C, hC⟩
  · intro C hC α f hclean
    exact lookupA_pointwise tbl dim d W ab nb pb ps c hW' C (hS dim _ hw C hC) α f hclean

/-! ### ⚠⚠⚠ TWO THEOREMS STOOD HERE.  ONE IS WITHDRAWN; THE OTHER SURVIVES BY A NEW ROUTE.

**(a) `lookup_A_at_demo : lookupA 1 demoTbl 4 demoEnv` stood here until 2026-08-18.**  It was
`lookupA_pointwise` applied to `FormalRV/QParamSpec/Lookup.lean`'s `lookup_S_holds_at_demo`, and that
theorem was WITHDRAWN in the same lane (`Lookup.lean` §10a-ter-bis).

**(b) `lookup_A_fails_at_demo : ¬ lookupA 1 demoTbl 4 demoEnv` replaced it, and IS NOW WITHDRAWN IN
ITS TURN — 2026-08-19.**  It read, and PROVED, that `A1` (ancilla returned to `|0⟩`) is FALSE at
the indicator of address `1`, *"because the composed channel's two branch labels both read `true`
on wire `1`, so the `false`-eigenspace slice of the output is `0` while the output has trace `1`"*.
Its whole content was `demoRelease_leaves_the_ancilla_dirty`, and that theorem is itself refuted:
with the record base at `ctrl + 1` the guard reads the ancilla's own outcome and the correction
fires on the right branch (`demoRelease_cleans_the_ancilla`).

⚠⚠ **SO SAY PLAINLY WHAT WAS LOST.**  The file no longer proves ANYTHING about `A` at the demo
point.  `A1` and `A2` do now hold on the two branch labels the demo channel produces, but `lookupA`
quantifies over EVERY amplitude vector and EVERY clean surrounding state, and nothing here computes
the channel at that generality — so `lookup_A_at_demo` is NOT reinstated either.  ⇒ `A` at the demo
point is OPEN, where it was previously REFUTED.  That is a real loss of a proved result, and it is
the price of the repair, not a discovery.

★ **WHAT SURVIVES, AND IT IS THE ONE THAT MATTERED.**  `lookupS_holds_is_refuted_at_demoTbl` used
to be derived from (b) by running `lookup_A_holds_of_S` backwards.  It is re-proved below DIRECTLY
from `demoCom_is_not_the_coherent_load`, i.e. from §4-bis's structural fact — a RECORDING release
cannot meet a rank-one postcondition — instead of from the aliasing.  Same statement, strictly
better reason: the old proof would have evaporated the moment the layout was fixed, and this one
does not.  ⚠ Read its scope narrowly: it refutes `lookupS`, the COHERENT rank-one reading.  It says
nothing against `lookupS_recorded` (`Lookup.lean` §4-bis), which is the reading this program could
satisfy and which no one has proved. -/

/-- ★★★★★ **PROVED — `lookupS` IS FALSE OF THE SHIPPED LOWERING AT THE DEMO POINT.**
At `α` = the indicator of address `1` and `f ≡ false`, `lookupS`'s two sides are exactly
`c_eval demoCom (pureOf 5 (demoIn 1))` and `pureOf 5 (demoLoad 1)`, and those are different
operators (`demoCom_is_not_the_coherent_load`): the left carries the release's outcome on the
record wire `4` and has record-`false` weight `½`, the right has weight `1` there. -/
theorem lookupS_fails_at_the_shipped_lowering : ¬ lookupS 1 demoTbl 5 demoEnv demoCom := by
  intro hS
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have h := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1
    (fun j => if j = 1 then (1 : ℂ) else 0) (fun _ => false) hclean
  rw [inVec_indicator 1 (by norm_num), pureVec_is_pureOf] at h
  refine demoCom_is_not_the_coherent_load (h.trans ?_)
  show pureVec 5 (∑ k ∈ Finset.range (2 ^ 1),
      (if k = 1 then (1:ℂ) else 0) • f_to_vec 5 (demoLoad k)) = _
  rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [pureVec_is_pureOf]

/-- ⚠★★★★★★ **PROVED — THE `lookupS`-SHAPED `S_holds` FIELD IS UNINHABITABLE AT
`(d, tbl) = (1, demoTbl)`.**
`lookupW 1 demoTbl 5 demoEnv` is inhabited and `demoCom` is the lowering there, so any `hS` of the
`lookupS` shape would deliver `lookupS 1 demoTbl 5 demoEnv demoCom`,
which is false.  ⇒ THAT RECORD IS NOT MERELY UNFILLED — IT IS UNFILLABLE.

⚠⚠★★★★★★ **AND THIS IS WHY THE FIELD MOVED ON 2026-08-20.**  This theorem's statement is UNCHANGED
— it still names `lookupS`, because that is the statement it refutes — but it is no longer a
statement about `LookupObligations.S_holds`, `lookup_S` or `lookupSpec_fourSlotsFilled`: all three
now carry `lookupS_recorded`.  It is retained as the RECORD OF WHAT WAS WRONG, which is the reason
`lookupS` itself is retained.  ⚠ Do not read it as refuting the current `S` field; the current
field is UNPROVED, not refuted, and `Lookup.lean`'s `lookupS_recorded_fails_at_the_old_lowering` is
the only refutation of it anywhere and is aimed at the SUPERSEDED lowering on purpose.

⚠⚠ **THE PROOF CHANGED ON 2026-08-19 AND THE REASON IS DIFFERENT IN KIND.**  It used to run
`lookup_A_holds_of_S` backwards from `lookup_A_fails_at_demo`, i.e. from the record band ALIASING
the address wire — a layout defect, repairable by moving wires.  It now runs from
`demoCom_is_not_the_coherent_load`, i.e. from the release RECORDING at all.  ⇒ this is no longer
evidence that the demo layout is wrong; it is evidence that `lookupS` is the wrong postcondition
for a recording release, which is exactly what `Lookup.lean` §4-bis says and what
`lookupS_recorded` exists to carry.  Moving the layout again will not close it. -/
theorem lookupS_holds_is_refuted_at_demoTbl :
    ¬ (∀ (dim : Nat) (env : VarEnv), lookupW 1 demoTbl dim env → ∀ C : BaseCom dim,
        (elabAt lookupGenv (lookupAenv demoTbl) (lookupFuel 1 env) env lookupProg).toBaseCom
          (lookupAenv demoTbl) dim env 0 = some C → lookupS 1 demoTbl dim env C) :=
  fun hS => lookupS_fails_at_the_shipped_lowering
    (hS 5 demoEnv lookupW_is_inhabited.2 demoCom demoCom_is_the_lowering)

/-! ## §A5. ★★★★★★ THE SLOT-PIN — FOUR OF SEVEN FIELDS SUPPLIED

The pattern of `FormalRV.Examples.MeasAdder.Spec.measAdderSpec_sixSlotsFilled`.  ⚠ The bundle has SEVEN
proof fields, not the "eight" `LookupObligations`' docstring claims; after this file THREE are
owed, and they are named in the signature.

⚠⚠⚠★★★★★★ **THE 2026-08-18 NOTE HERE IS SUPERSEDED, AND THE DEFECT IT RECORDED IS FIXED, NOT
RESTATED — 2026-08-20.**  It read: *"SINCE 2026-08-18 THE `hS` HYPOTHESIS IS KNOWN TO BE UNINHABITED
AT `(d, tbl) = (1, demoTbl)` — `lookupS_holds_is_refuted_at_demoTbl`.  This definition is therefore
still well-typed and still says what it said, but at that index it is a function that can never be
applied.  It is NOT weakened here."*  And: *"The obstruction was never the clause: `lookupS` asks a
RECORDING release for a rank-one output, and no layout repairs that.  The reading that could be
inhabited is `Lookup.lean`'s `lookupS_recorded`, and THIS SLOT-PIN DOES NOT TAKE IT."*

⇒ **IT TAKES IT NOW.**  Keeping a refuted hypothesis was not honesty, it was vacuity: every
conclusion drawn under `hS` — including `lookup_A_holds_of_S`'s discharge of `GadgetSpec.A_holds`
— was true for free.  `hS` is `lookupS_recorded`, so the slot-pin is a function that CAN be applied
once someone proves the record-sliced load.  ⚠ Nothing below claims anyone has: `lookupS_recorded`
is UNPROVED at every point.  ⚠ And it is not vacuous either —
`Lookup.lean`'s `lookupS_recorded_fails_at_the_old_lowering` refutes it of the SUPERSEDED release at
`d = 1`, at a configuration `lookupW_is_inhabited` admits. -/

noncomputable def lookupSpec_fourSlotsFilled (d : Nat) (tbl : List Nat)
    (hS : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
        (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C)
    (hR : ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
        lookupProg) = some ce ∧ lookupRcount d tbl ce)
    (hRdepth : lookupRdepth d tbl) : GadgetSpec :=
  lookupSpec d tbl
    { lowers        := lookup_lowers_holds d tbl
    , loopsLive     := lookup_loopsLive_holds d tbl
    , S_holds       := hS
    , A_holds       := lookup_A_holds_of_S d tbl hS
    , R_holds       := hR
    , R_depth_holds := hRdepth
    , N_moves_holds := lookup_N_moves_holds }

/-- ★ The slot-pinned record is about the SAME circuit, table and fuel. -/
theorem lookupSpec_fourSlotsFilled_prog (d : Nat) (tbl : List Nat) (hS : _) (hR : _)
    (hRdepth : lookupRdepth d tbl) :
    (lookupSpec_fourSlotsFilled d tbl hS hR hRdepth).prog = FormalRV.QParamSpec.Programs.lookup
      ∧ (lookupSpec_fourSlotsFilled d tbl hS hR hRdepth).aenv = lookupAenv tbl
      ∧ (lookupSpec_fourSlotsFilled d tbl hS hR hRdepth).fuel [] = 6 * d + 10 :=
  ⟨rfl, rfl, rfl⟩

/-! ## §A6. VERIFIER GATE -/

#print axioms segCall_OKb
#print axioms lookupElab_OKb
#print axioms lookup_lowers_holds
#print axioms lookup_loopsLive_holds
#print axioms lookup_N_moves_holds
#print axioms lookup_N_holds
#print axioms lookupA_pointwise
#print axioms lookup_A_holds_of_S
#print axioms lookupS_fails_at_the_shipped_lowering
#print axioms lookupS_holds_is_refuted_at_demoTbl
#print axioms lookupSpec_fourSlotsFilled

#verify_clean FormalRV.Examples.Lookup.Spec.segCall_OKb
#verify_clean FormalRV.Examples.Lookup.Spec.lookupElab_OKb
#verify_clean FormalRV.Examples.Lookup.Spec.lookupElab_isGround
#verify_clean FormalRV.Examples.Lookup.Spec.lookupLower_isSome_ops
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_lowers_holds
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_loopsLive_holds
#verify_clean FormalRV.Examples.Lookup.Spec.outcomeProb_pureOf
#verify_clean FormalRV.Examples.Lookup.Spec.outcomeProb_add
#verify_clean FormalRV.Examples.Lookup.Spec.outcomeProb_half
#verify_clean FormalRV.Examples.Lookup.Spec.demoCorr_on_basis
#verify_clean FormalRV.Examples.Lookup.Spec.demoGuard_on_basis
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_on_basis
#verify_clean FormalRV.Examples.Lookup.Spec.demoPre_on_branch
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_on_branch
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_cleans_the_ancilla
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_record_false_slice_is_half
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_is_not_the_coherent_load
#verify_clean FormalRV.Examples.Lookup.Spec.demoOut_target_reads_the_table
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_moves_holds
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_holds
#verify_clean FormalRV.Examples.Lookup.Spec.loadAt_on_anc
#verify_clean FormalRV.Examples.Lookup.Spec.loadAt_on_ctrl
#verify_clean FormalRV.Examples.Lookup.Spec.loadAt_on_addr
#verify_clean FormalRV.Examples.Lookup.Spec.loadAt_labels_inj
#verify_clean FormalRV.Examples.Lookup.Spec.pureVec_sum_ne_zero
-- ★ THE FOUR LEMMAS THE RECORD-SLICED `S` NEEDED (2026-08-20).
#verify_clean FormalRV.Examples.Lookup.Spec.sum_labels_entry
#verify_clean FormalRV.Examples.Lookup.Spec.writeAddr_below_base
#verify_clean FormalRV.Examples.Lookup.Spec.supported_of_sum
#verify_clean FormalRV.Examples.Lookup.Spec.annihilated_of_sum
#verify_clean FormalRV.Examples.Lookup.Spec.weighted_pureVec_sum_ne_zero
#verify_clean FormalRV.Examples.Lookup.Spec.lookupA_pointwise
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_A_holds_of_S
#verify_clean FormalRV.Examples.Lookup.Spec.lookupS_fails_at_the_shipped_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.lookupS_holds_is_refuted_at_demoTbl
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_fourSlotsFilled_prog

end FormalRV.Examples.Lookup.Spec

