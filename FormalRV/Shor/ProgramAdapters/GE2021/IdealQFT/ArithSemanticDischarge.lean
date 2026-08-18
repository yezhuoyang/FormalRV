/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge
  ══════════════════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  **M14 — the arithmetic column's SEMANTIC discharges, BY TRANSPORT.**

  A census of the ideal-QFT program's reachable gadgets found twelve carrying a `_meets_`
  (schedule / shape) certificate and no `*_discharged` semantic theorem.  This module closes the
  ones that can be closed HONESTLY and records, as theorems, what blocks the rest.

  ## ⚠ WHAT WAS ACTUALLY MISSING — and it was not arithmetic

  `CertInstances` §49–§54 already proves the coset arithmetic tier: `addConstInto` adds `c`,
  `ctrlAddConst` adds `c` iff its control is set, **`mulAccConst` multiplies**
  (`mulAccX_multiplies`), `mulInPlaceConst` multiplies in place, `cosetPrepFromZero` prepares the
  coset point.  Those are real `decodeReg` theorems on real expanded circuits.

  But §51 builds its subject term BY HAND, and says so:

  > "the objects below are built the way `instantiate` builds them: the constants are computed in
  >  **Lean** and embedded as `.lit`, and the loop is the same left fold of `.seq` from `.skip`
  >  that `Circ.instantiate`'s `.forRange` arm emits."

  That sentence is a claim about the COMPILER, and it was not a theorem.  Without it,
  `mulAccX_multiplies` is a theorem about a term this repo wrote, not about the term the frozen
  library emits — exactly the failure mode [[spec-must-carry-the-circuit-as-a-field]] names.  §29
  makes the gap sharp rather than pedantic: the `expand` rail is **not capture-safe at this very
  gadget**, so "obviously the same circuit" is not available as an argument here.

  **§2–§5 below close it.**  `mulAccConst_instantiate_multiplies` is stated about

      Circ.instantiate gidneyGadgets aenv fuel env (.call "mulAccConst" [.lit …])

  — the frozen library, inlined by the capture-safe compiler — and its right-hand side is the
  product `acc + c·src mod 2^n`.  Nothing about the arithmetic is re-derived: the whole chain lands
  on `CertInstances.mulAccX_partial` in one `rw`.

  ## The route, and why each rung exists

  | rung | theorem | what it transports |
  |---|---|---|
  | 0 | `applyNat_instantiate_leaf` | `CircGround`'s two halves, composed: on a call-free, table-free, basis-defined leaf the instantiated circuit acts at ANY environment as the parametric leaf acts at the one it was compiled under |
  | 1 | `majCall_inst` / `umaCall_inst` / `prepMaskedCall_inst` | `Coset/Anchor`'s `toGate` results and `Coset/Functional`'s action results, at a CALL SITE |
  | 2 | `majCellL_inst_action` / `umaCellL_inst_action` | `RelocatedTransport`'s `relocate_carry`/`_augend`/`_addend` index algebra — unchanged, only the cell's spelling differs |
  | 3 | `relocAdder_inst_action` | `Equiv.foldl_range_stride2` and `Anchor.uma_desc_fold`, verbatim |
  | 4 | `ctrlAddConst_inst_action` | the three-factor decomposition |
  | 5 | `mulAccConst_inst_is_the_cell_fold` | ★ the shipped loop IS `CertInstances.mulAccCellX`'s fold |
  | 6 | `mulAccConst_instantiate_multiplies` | ★★ the discharge |

  ⚠ **FUEL IS PART OF THE STATEMENT.**  Every theorem here is stated at `fuel + k` for the exact
  `k` the gadget's nesting needs, because `Circ.instantiate` at insufficient fuel returns its input
  UNCHANGED — silently, and with a `.call` still in it, on which `applyNat` is the identity
  ([[expand-vs-instantiate-fuel-disciplines]]).  A theorem quantified over a bare `fuel` would be
  satisfied by the identity circuit at `fuel = 0`.

  ## The measured gadgets — §7, and what the census got wrong about them

  `powerProductRelease`, `unaryQROMSegCoh`, `ge2021Unlookup`, `gExpAllMeasure` and everything that
  reaches them (`gLaRunwayAt`, `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`)
  contain `.measure` / `.cif` / `.H`, and `Circ.applyNat` is BLIND to all three
  (`GateLang.lean:243-246`) — the repo already records that per gadget
  (`Fold/Channel.lean:127-129`, `CertInstances.gExpAllMeasure_value_rail_is_dead`).  So the value
  rail is the wrong rail for them, and none of §2–§5 applies.

  ⚠ **THREE OF THE TWELVE CENSUS ENTRIES ARE ALREADY DISCHARGED, ON THE DENSITY RAIL.**  Checked
  before writing anything: `gExpAllMeasure` has `CertInstances.gExpAllMeasure_lowers` (an explicit
  `Com.useq` fold, one cell per exponent wire) and `_every_cell_clears`; `unaryQROMSegCoh` has
  `QROM/CoherentReader.qromXCoh_channel_parametric` and `CertInstances`
  `qromCoh_coherenceTransparency_repaired`.  A census that keys on the NAME `*_discharged` misses
  them.

  §7's one real addition is `powerProductRelease`: `LoopLeafSemantics.ppRelease_cell_channel` was
  stated under two undischarged hypotheses about the CZ correction's lowering, and
  `ReadCellLowering.CZ_toBaseCom` — in this directory, written for the ideal read — discharges both.
  §6 records the one structural defect the census turned up, in `gModExpIdealLoaded`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircGround
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge

open FormalRV.Framework (Gate)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies
open FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor
open FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (prepMasked)
open FormalRV.Shor.ProgramAdapters.CircGround (depth applyNat_instantiate_ite
  applyNat_instantiate_forRange)
open FormalRV.Shor.ProgramAdapters.CircGateBridge (applyNat_eq_of_toGate_eq)
open FormalRV.Shor.ProgramAdapters.Equiv (foldl_range_stride2)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances (mulAccCellX mulAccX_partial)

set_option autoImplicit false

/-! ## §1. ★★★★★ THE LEAF BRIDGE — `CircGround`'s two halves, composed

Neither half is new.  `ground_instantiate` says `instantiate`'s image is literal-ground;
`applyNat_env_congr` says `applyNat` cannot see the environment on a ground term;
`applyNat_instantiate_eq` says instantiation preserves `applyNat` on the basis-defined, array-free
fragment.  Together they give the form every rung below actually uses — with the OBSERVING
environment `E` completely free, which is what lets a call site quote a body-level theorem. -/

/-- ★★★★★ **The instantiated leaf acts, at ANY environment, as the parametric leaf acts at the
environment it was compiled under.** -/
theorem applyNat_instantiate_leaf (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (c : Circ)
    (hb : c.basisDefined = true) (ha : c.arrSyms = []) (hd : depth c < fuel)
    (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv fuel env c) f = Circ.applyNat env c f := by
  rw [FormalRV.Shor.ProgramAdapters.CircGround.applyNat_env_congr _
        (FormalRV.Shor.ProgramAdapters.CircGround.ground_instantiate genv aenv fuel c
          (FormalRV.Shor.ProgramAdapters.CircGround.basisDefined_hasCall c hb) hd env) E env]
  exact FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_eq genv aenv fuel c hb ha hd
    env f

/-! ## §2. THE THREE LEAF CALL SITES — `cuccaroMAJ`, `cuccaroUMA`, `cPrepMasked`

Each is: inline one level (`rfl`, because the callee's body is a leaf), apply §1, then quote the
existing action theorem.  ⚠ The arguments are ARBITRARY `GExpr`s: `instantiate` evaluates them to
literals at the call site before substituting, which is precisely why no `noVar` side condition
appears here and why the `expand` rail's capture hazard (§29) is absent. -/

theorem majCall_inst (aenv : ArrEnv) (fuel : Nat) (e1 e2 e3 : GExpr) (env E : VarEnv)
    (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+4) env
        (.call "cuccaroMAJ" [e1, e2, e3] MapExpr.idM)) f
      = Gate.applyNat (cuccaro_MAJ (e1.eval env aenv) (e2.eval env aenv) (e3.eval env aenv)) f := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+3) env
      (majBody (.lit (e1.eval env aenv)) (.lit (e2.eval env aenv)) (.lit (e3.eval env aenv)))) f = _
  rw [applyNat_instantiate_leaf gidneyGadgets aenv (fuel+3)
        (majBody (.lit (e1.eval env aenv)) (.lit (e2.eval env aenv)) (.lit (e3.eval env aenv)))
        rfl rfl (by change (2:Nat) < fuel + 3; omega) env E f]
  exact applyNat_eq_of_toGate_eq rfl rfl rfl
    (majBody_toGate env (.lit (e1.eval env aenv)) (.lit (e2.eval env aenv))
      (.lit (e3.eval env aenv))) f

theorem umaCall_inst (aenv : ArrEnv) (fuel : Nat) (e1 e2 e3 : GExpr) (env E : VarEnv)
    (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+4) env
        (.call "cuccaroUMA" [e1, e2, e3] MapExpr.idM)) f
      = Gate.applyNat (cuccaro_UMA (e1.eval env aenv) (e2.eval env aenv) (e3.eval env aenv)) f := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+3) env
      (umaBody (.lit (e1.eval env aenv)) (.lit (e2.eval env aenv)) (.lit (e3.eval env aenv)))) f = _
  rw [applyNat_instantiate_leaf gidneyGadgets aenv (fuel+3)
        (umaBody (.lit (e1.eval env aenv)) (.lit (e2.eval env aenv)) (.lit (e3.eval env aenv)))
        rfl rfl (by change (2:Nat) < fuel + 3; omega) env E f]
  exact applyNat_eq_of_toGate_eq rfl rfl rfl
    (umaBody_toGate env (.lit (e1.eval env aenv)) (.lit (e2.eval env aenv))
      (.lit (e3.eval env aenv))) f

theorem prepMaskedCall_inst (aenv : ArrEnv) (fuel : Nat) (ctrlE addE cE nE : GExpr)
    (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+4) env
        (.call "cPrepMasked" [ctrlE, addE, cE, nE] MapExpr.idM)) f
      = Gate.applyNat (prepMasked (ctrlE.eval env aenv) (addE.eval env aenv) (cE.eval env aenv)
          (nE.eval env aenv)) f := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+3) env
      (prepMaskedBody (.lit (ctrlE.eval env aenv)) (.lit (addE.eval env aenv))
        (.lit (cE.eval env aenv)) (.lit (nE.eval env aenv)))) f = _
  rw [applyNat_instantiate_leaf gidneyGadgets aenv (fuel+3)
        (prepMaskedBody (.lit (ctrlE.eval env aenv)) (.lit (addE.eval env aenv))
          (.lit (cE.eval env aenv)) (.lit (nE.eval env aenv)))
        rfl rfl (by change (2:Nat) < fuel + 3; omega) env E f]
  exact FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMaskedBody_applyNat env
    (.lit (ctrlE.eval env aenv)) (.lit (addE.eval env aenv)) (.lit (cE.eval env aenv))
    (.lit (nE.eval env aenv)) _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f

/-! ## §3. ★★★★★ THE RELOCATED ADDER, AT A CALL SITE

`Coset/Anchor`'s `relocAdder_represents` is about `relocX = Circ.expand … (.call "relocAdder"
[.var "n", …])`.  That is sound (the adder's binder is `"k"` and its arguments name only outer
parameters, so §29's capture hazard does not touch it) but it is the WRONG STAGE for a consumer
that has instantiated: `mulAccConst` reaches `relocAdder` through `ctrlAddConst`, and the whole
point of §29 is that that path must be taken on `instantiate`.

So the two chain actions are re-derived HERE at the instantiate stage — but only their SPELLING is
new.  The index algebra (`relocate_carry` / `_augend` / `_addend`), the ascending fold engine
(`Equiv.foldl_range_stride2`) and the descending one (`Anchor.uma_desc_fold`) are quoted verbatim. -/

/-- `relocMajChain`'s cell, as `instantiate` sees it after the arguments are literalised. -/
def majCellL (n a d : Nat) : Circ :=
  Circ.ite (GPred.nonzero (.var "k"))
    (Circ.call "cuccaroMAJ"
      [.add (.lit d) (.sub (.var "k") (.lit 1)), .add (.lit a) (.var "k"),
       .add (.lit d) (.var "k")] MapExpr.idM)
    (Circ.call "cuccaroMAJ" [.add (.lit d) (.lit n), .lit a, .lit d] MapExpr.idM)

/-- `relocUmaChainRev`'s cell, likewise. -/
def umaCellL (n a d : Nat) : Circ :=
  Circ.ite (GPred.nonzero (.sub (.sub (.lit n) (.lit 1)) (.var "k")))
    (Circ.call "cuccaroUMA"
      [.add (.lit d) (.sub (.sub (.sub (.lit n) (.lit 1)) (.var "k")) (.lit 1)),
       .add (.lit a) (.sub (.sub (.lit n) (.lit 1)) (.var "k")),
       .add (.lit d) (.sub (.sub (.lit n) (.lit 1)) (.var "k"))] MapExpr.idM)
    (Circ.call "cuccaroUMA" [.add (.lit d) (.lit n), .lit a, .lit d] MapExpr.idM)

/-- ★ **ANCHOR** — the two cells above are the SHIPPED bodies at literal parameters, by `rfl`.
Editing either gadget breaks this line, which is the binding check. -/
theorem relocChainBodies_at_lits (n a d : Nat) :
    relocMajBody (.lit n) (.lit a) (.lit d)
        = Circ.forRange "k" (.lit 0) (.lit n) (majCellL n a d)
      ∧ relocUmaBody (.lit n) (.lit a) (.lit d)
        = Circ.forRange "k" (.lit 0) (.lit n) (umaCellL n a d) :=
  ⟨rfl, rfl⟩

theorem majCellL_inst_action (aenv : ArrEnv) (n a d k fuel : Nat) (hk : k < n)
    (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+5) (("k", (0:Nat)+k) :: env)
        (majCellL n a d)) f
      = Gate.applyNat (majCell a d n (a + 2*k)) f := by
  rw [majCell_explicit]
  simp only [majCellL]
  rw [applyNat_instantiate_ite]
  rcases Nat.eq_zero_or_pos k with hk0 | hkp
  · subst hk0
    have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", (0:Nat)+0) :: env) aenv = false := rfl
    rw [hp, if_neg (by simp)]
    have e1 : relocate a d n (a + 2*0) = d + n := by simpa using relocate_carry a d n
    have e2 : relocate a d n (a + 2*0 + 1) = a := by simpa using relocate_augend a d n 0 hk
    have e3 : relocate a d n (a + 2*0 + 2) = d := by simpa using relocate_addend a d n 0 hk
    rw [e1, e2, e3]
    exact majCall_inst aenv fuel (.add (.lit d) (.lit n)) (.lit a) (.lit d)
      (("k", (0:Nat)+0) :: env) E f
  · have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", (0:Nat)+k) :: env) aenv = true := by
      show (((0:Nat)+k) != 0) = true
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [hp, if_pos rfl]
    have e1 : relocate a d n (a + 2*k) = d + (k-1) := by
      have hkk : a + 2*k = a + 2*(k-1) + 2 := by omega
      rw [hkk, relocate_addend a d n (k-1) (by omega)]
    have e2 : relocate a d n (a + 2*k + 1) = a + k := relocate_augend a d n k hk
    have e3 : relocate a d n (a + 2*k + 2) = d + k := relocate_addend a d n k hk
    rw [e1, e2, e3]
    rw [majCall_inst aenv fuel (.add (.lit d) (.sub (.var "k") (.lit 1)))
      (.add (.lit a) (.var "k")) (.add (.lit d) (.var "k")) (("k", (0:Nat)+k) :: env) E f]
    show Gate.applyNat
      (cuccaro_MAJ (d + (((0:Nat)+k) - 1)) (a + ((0:Nat)+k)) (d + ((0:Nat)+k))) f = _
    rw [Nat.zero_add]

theorem umaCellL_inst_action (aenv : ArrEnv) (n a d k fuel : Nat) (hk : k < n)
    (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+5) (("k", (0:Nat)+k) :: env)
        (umaCellL n a d)) f
      = Gate.applyNat (umaCell a d n (a + 2*(n-1-k))) f := by
  rw [umaCell_explicit]
  simp only [umaCellL]
  rw [applyNat_instantiate_ite]
  rcases Nat.eq_zero_or_pos (n-1-k) with hj0 | hjp
  · have hp : (GPred.nonzero (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1))
        (GExpr.var "k"))).eval (("k", (0:Nat)+k) :: env) aenv = false := by
      show ((n - 1 - ((0:Nat)+k)) != 0) = false
      simp only [bne_eq_false_iff_eq]
      omega
    rw [hp, if_neg (by simp)]
    have e1 : relocate a d n (a + 2*(n-1-k)) = d + n := by
      rw [hj0]; simpa using relocate_carry a d n
    have e2 : relocate a d n (a + 2*(n-1-k) + 1) = a := by
      rw [hj0]; simpa using relocate_augend a d n 0 (by omega)
    have e3 : relocate a d n (a + 2*(n-1-k) + 2) = d := by
      rw [hj0]; simpa using relocate_addend a d n 0 (by omega)
    rw [e1, e2, e3]
    exact umaCall_inst aenv fuel (.add (.lit d) (.lit n)) (.lit a) (.lit d)
      (("k", (0:Nat)+k) :: env) E f
  · have hp : (GPred.nonzero (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1))
        (GExpr.var "k"))).eval (("k", (0:Nat)+k) :: env) aenv = true := by
      show ((n - 1 - ((0:Nat)+k)) != 0) = true
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [hp, if_pos rfl]
    have e1 : relocate a d n (a + 2*(n-1-k)) = d + ((n-1-k)-1) := by
      have hkk : a + 2*(n-1-k) = a + 2*((n-1-k)-1) + 2 := by omega
      rw [hkk, relocate_addend a d n ((n-1-k)-1) (by omega)]
    have e2 : relocate a d n (a + 2*(n-1-k) + 1) = a + (n-1-k) :=
      relocate_augend a d n (n-1-k) (by omega)
    have e3 : relocate a d n (a + 2*(n-1-k) + 2) = d + (n-1-k) :=
      relocate_addend a d n (n-1-k) (by omega)
    rw [e1, e2, e3]
    rw [umaCall_inst aenv fuel
      (.add (.lit d) (.sub (.sub (.sub (.lit n) (.lit 1)) (.var "k")) (.lit 1)))
      (.add (.lit a) (.sub (.sub (.lit n) (.lit 1)) (.var "k")))
      (.add (.lit d) (.sub (.sub (.lit n) (.lit 1)) (.var "k"))) (("k", (0:Nat)+k) :: env) E f]
    show Gate.applyNat (cuccaro_UMA (d + ((n - 1 - ((0:Nat)+k)) - 1)) (a + (n - 1 - ((0:Nat)+k)))
      (d + (n - 1 - ((0:Nat)+k)))) f = _
    rw [Nat.zero_add]

theorem relocMajChain_inst_action (aenv : ArrEnv) (n a d fuel : Nat) (env E : VarEnv)
    (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+7) env
        (.call "relocMajChain" [.lit n, .lit a, .lit d] MapExpr.idM)) f
      = Gate.applyNat (majRec a d n n a) f := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+6) env
      (Circ.forRange "k" (.lit 0) (.lit n) (majCellL n a d))) f = _
  rw [applyNat_instantiate_forRange]
  show (List.range n).foldl
      (fun st k => Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+5)
        (("k", (0:Nat)+k) :: env) (majCellL n a d)) st) f = _
  rw [foldl_congr_mem (List.range n) _
      (fun acc k => Gate.applyNat (majCell a d n (a + 2*k)) acc) f
      (fun x hx acc => majCellL_inst_action aenv n a d x fuel (List.mem_range.mp hx) env E acc)]
  exact foldl_range_stride2
    (fun q g => Gate.applyNat (majCell a d n q) g)
    (majCell a d n) (majRec a d n)
    (fun q => majRec0 a d n q) (fun m q => majRecS a d n m q)
    (fun _ _ => rfl) n a f

theorem relocUmaChain_inst_action (aenv : ArrEnv) (n a d fuel : Nat) (env E : VarEnv)
    (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+7) env
        (.call "relocUmaChainRev" [.lit n, .lit a, .lit d] MapExpr.idM)) f
      = Gate.applyNat (umaRec a d n n a) f := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+6) env
      (Circ.forRange "k" (.lit 0) (.lit n) (umaCellL n a d))) f = _
  rw [applyNat_instantiate_forRange]
  show (List.range n).foldl
      (fun st k => Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+5)
        (("k", (0:Nat)+k) :: env) (umaCellL n a d)) st) f = _
  rw [foldl_congr_mem (List.range n) _
      (fun acc k => Gate.applyNat (umaCell a d n (a + 2*(n-1-k))) acc) f
      (fun x hx acc => umaCellL_inst_action aenv n a d x fuel (List.mem_range.mp hx) env E acc)]
  exact uma_desc_fold a d n n a f

/-- ★★★ **THE INSTANTIATED `relocAdder` IS THE VERIFIED `relocatedAdderCircuit`.**

This is `Anchor.relocAdder_represents` moved across the `expand → instantiate` seam.  Every
`RelocatedTransport` obligation — `relocated_sumCorrect`, `_addendRestored`, `_ancRestored`,
`_gap_frame` — is stated about the right-hand side, so all four become quotable about the compiled
program at a stroke. -/
theorem relocAdder_inst_action (aenv : ArrEnv) (n a d fuel : Nat) (env E : VarEnv)
    (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+9) env
        (.call "relocAdder" [.lit n, .lit a, .lit d] MapExpr.idM)) f
      = Gate.applyNat (relocatedAdderCircuit a d n) f := by
  rw [relocatedAdderCircuit_split]
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+7) env
        (.call "relocUmaChainRev" [.lit n, .lit a, .lit d] MapExpr.idM))
      (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+7) env
        (.call "relocMajChain" [.lit n, .lit a, .lit d] MapExpr.idM)) f) = _
  rw [relocMajChain_inst_action, relocUmaChain_inst_action]
  rfl

/-! ## §4. `ctrlAddConst` AT A CALL SITE — the three-factor decomposition

⚠ Note the fuel bookkeeping: `instantiate`'s `.seq` arm spends one unit per NESTING level, and
`ctrlAddConstBody` is `A ⨾ (B ⨾ C)`, so `A` is compiled at one more unit than `B` and `C`.  Getting
that wrong does not produce a false theorem — it produces an unprovable `show`. -/

theorem ctrlAddConst_inst_action (aenv : ArrEnv) (fuel : Nat) (bE cE ctrlE accE addE : GExpr)
    (env E : VarEnv) (g : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+12) env
        (.call "ctrlAddConst" [bE, cE, ctrlE, accE, addE] MapExpr.idM)) g
      = Gate.applyNat (prepMasked (ctrlE.eval env aenv) (addE.eval env aenv) (cE.eval env aenv)
            (bE.eval env aenv))
          (Gate.applyNat (relocatedAdderCircuit (accE.eval env aenv) (addE.eval env aenv)
              (bE.eval env aenv))
            (Gate.applyNat (prepMasked (ctrlE.eval env aenv) (addE.eval env aenv)
              (cE.eval env aenv) (bE.eval env aenv)) g)) := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+9) env
        (.call "cPrepMasked" [.lit (ctrlE.eval env aenv), .lit (addE.eval env aenv),
          .lit (cE.eval env aenv), .lit (bE.eval env aenv)] MapExpr.idM))
      (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+9) env
        (.call "relocAdder" [.lit (bE.eval env aenv), .lit (accE.eval env aenv),
          .lit (addE.eval env aenv)] MapExpr.idM))
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+10) env
          (.call "cPrepMasked" [.lit (ctrlE.eval env aenv), .lit (addE.eval env aenv),
            .lit (cE.eval env aenv), .lit (bE.eval env aenv)] MapExpr.idM)) g)) = _
  rw [prepMaskedCall_inst aenv (fuel+6), prepMaskedCall_inst aenv (fuel+5),
    relocAdder_inst_action aenv _ _ _ fuel]
  rfl

/-! ## §5. ★★★★★★ `mulAccConst` — THE DISCHARGE

`CertInstances.mulAccCellX` is the cell §51 built by hand.  §5a shows the compiled cell has the
same ACTION; §5b shows the compiled loop is the same FOLD; §5c is the value theorem, which is then
`CertInstances.mulAccX_partial` applied unchanged. -/

/-- The hand-built cell's action, as a composite of verified `Gate`s. -/
theorem mulAccCellX_gate_action (n a d s c i : Nat) (g : Nat → Bool) :
    Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g
      = Gate.applyNat (prepMasked (s+i) d ((c * 2 ^ i) % 2 ^ n) n)
          (Gate.applyNat (relocatedAdderCircuit a d n)
            (Gate.applyNat (prepMasked (s+i) d ((c * 2 ^ i) % 2 ^ n) n) g)) := by
  show Circ.applyNat (rEnv n a d)
      (prepMaskedBody (.lit (s+i)) (.var "addBase") (.lit ((c * 2 ^ i) % 2 ^ n)) (.var "n"))
      (Circ.applyNat (rEnv n a d) relocX
        (Circ.applyNat (rEnv n a d)
          (prepMaskedBody (.lit (s+i)) (.var "addBase") (.lit ((c * 2 ^ i) % 2 ^ n))
            (.var "n")) g)) = _
  rw [FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMaskedBody_applyNat (rEnv n a d)
        (.lit (s+i)) (.var "addBase") (.lit ((c * 2 ^ i) % 2 ^ n)) (.var "n") (s+i) d
        ((c * 2 ^ i) % 2 ^ n) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g,
      relocAdder_represents n a d,
      FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMaskedBody_applyNat (rEnv n a d)
        (.lit (s+i)) (.var "addBase") (.lit ((c * 2 ^ i) % 2 ^ n)) (.var "n") (s+i) d
        ((c * 2 ^ i) % 2 ^ n) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _]
  rfl

/-- ★★ **THE COMPILED CELL AND THE HAND-BUILT CELL HAVE THE SAME ACTION**, at every basis state.

⚠ This is the step §51 could only assert.  The compiled cell's masked constant is
`(c · 2^(0+i)) mod 2^n` — computed by `instantiate` from the loop binder at the CALL BOUNDARY, so
`cPrepMasked`'s own `"i"` never sees it.  That is the capture-safety of `instantiate` showing up as
an equation. -/
theorem mulAccConst_compiled_cell_matches (aenv : ArrEnv) (n a d s c i fuel : Nat)
    (env E : VarEnv) (g : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+12) (("i", (0:Nat)+i) :: env)
        (.call "ctrlAddConst"
          [.lit n, .mod (.mul (.lit c) (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.lit n)),
           .add (.lit s) (.var "i"), .lit a, .lit d] MapExpr.idM)) g
      = Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g := by
  rw [ctrlAddConst_inst_action aenv fuel (.lit n)
      (.mod (.mul (.lit c) (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.lit n)))
      (.add (.lit s) (.var "i")) (.lit a) (.lit d) (("i", (0:Nat)+i) :: env) E g,
    mulAccCellX_gate_action]
  show Gate.applyNat (prepMasked (s + ((0:Nat)+i)) d ((c * 2 ^ ((0:Nat)+i)) % 2 ^ n) n)
      (Gate.applyNat (relocatedAdderCircuit a d n)
        (Gate.applyNat (prepMasked (s + ((0:Nat)+i)) d ((c * 2 ^ ((0:Nat)+i)) % 2 ^ n) n) g)) = _
  rw [Nat.zero_add]

/-- ★★★ **THE COMPILED LOOP IS THE HAND-BUILT FOLD.**

The frozen `mulAccConst`, inlined by `Circ.instantiate` from the frozen `gidneyGadgets`, acts
exactly as `CertInstances`' `List.range n`-fold of `mulAccCellX`.  This is the anchor §51 was
missing. -/
theorem mulAccConst_inst_is_the_cell_fold (aenv : ArrEnv) (n a d s c fuel : Nat)
    (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f
      = (List.range n).foldl
          (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f := by
  show Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+13) env
      (Circ.forRange "i" (.lit 0) (.lit n)
        (Circ.call "ctrlAddConst"
          [.lit n, .mod (.mul (.lit c) (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.lit n)),
           .add (.lit s) (.var "i"), .lit a, .lit d] MapExpr.idM))) f = _
  rw [applyNat_instantiate_forRange]
  show (List.range n).foldl
      (fun st i => Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+12)
        (("i", (0:Nat)+i) :: env)
        (Circ.call "ctrlAddConst"
          [.lit n, .mod (.mul (.lit c) (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.lit n)),
           .add (.lit s) (.var "i"), .lit a, .lit d] MapExpr.idM)) st) f = _
  exact foldl_congr_mem (List.range n) _
    (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f
    (fun x _ acc => mulAccConst_compiled_cell_matches aenv n a d s c x fuel env E acc)

/-- ★★★★★★ **`mulAccConst` MULTIPLIES — ON THE COMPILED FROZEN GADGET.**

    decodeReg acc n (applyNat E (instantiate gidneyGadgets aenv fuel env
                                  (.call "mulAccConst" [n, c, src, acc, add])) f)
      = (decodeReg acc n f + c · decodeReg src n f) % 2^n

⇒ The subject is the frozen library entry, inlined by the capture-safe compiler, at an ARBITRARY
observing environment `E`, array environment `aenv` and surrounding environment `env`.  The
right-hand side is a genuine product of two register contents.

⚠⚠ **THE THREE LAYOUT HYPOTHESES ARE A CHOSEN ORDER, NOT A FORCED ONE — AND THE SHIPPED PROGRAM
DOES NOT MEET THEM.**  An earlier version of this docstring called them "forced, not chosen"; that
is false, and the correction matters because it bounds what this theorem reaches.

`CertInstances.lean:5419-5422` says it accurately: the hypotheses "pin three blocks into a FIXED
ORDER" — i.e. a choice.  Only `hsrc` has the stated justification (`cPrepMasked`'s unbounded side
condition admits no control wire at or above the addend block); `hgap` does not follow from it.

⇒ TRACE THE SHIPPED CALL.  `ge2021IdealQFTFullShor` (`GE2021IdealQFT.lean:212-216`) calls
`cosetPrepFromZero [bits, cm, N, Ninv, 1, pBase, accBase, addBase]`; that gadget
(`GidneyPrograms.lean:1087-1091`) forwards `regBase` into `mulInPlaceConst`, which forwards it as
`srcBase` into `mulAccConst` (`:1080-1081`).  At `idealEnvG = GE2021Paper.fullEnvG`
(`GE2021Paper.lean:1234-1259`): `bits = 6`, `pBase = 0`, `wBase = 20`, `accBase = 320`,
`addBase = 340`.  So the shipped call is `n = 6`, `a = 320`, `s = 0` (and `s = 20` for the second
prep), `d = 340`, giving

    hv  : a + n ≤ d  =  326 ≤ 340   ✓
    hsrc: s + n ≤ d  =    6 ≤ 340   ✓
    hgap: a + n ≤ s  =  326 ≤   0   ✗   — FALSE, for BOTH coset-prep calls

The bundle pins `accumulator < source < addend`; the program ships `source < accumulator < addend`.

⇒ **This theorem is true and non-vacuous (witnessed below at `n=2, a=0, s=2, d=4`), but it has NO
instance at the ideal-QFT program's own instantiation.**  Reaching the shipped program needs the
hypothesis bundle re-derived at the shipped layout — a real, named residue, not a formality.

`hclean`/`hcarry` say the workspace starts clean — `mulAccX_workspaceRestored` says it ends clean,
which is what lets two of these compose inside `mulInPlaceConst`. -/
theorem mulAccConst_instantiate_multiplies (aenv : ArrEnv) (n a d s c fuel : Nat)
    (env E : VarEnv) (f : Nat → Bool)
    (hv : a + n ≤ d) (hgap : a + n ≤ s) (hsrc : s + n ≤ d)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    decodeReg (fun j => a + j) n
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
          (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f)
      = (decodeReg (fun j => a + j) n f + c * decodeReg (fun j => s + j) n f) % 2 ^ n := by
  rw [mulAccConst_inst_is_the_cell_fold]
  exact (mulAccX_partial n a d s c hv hgap hsrc f hclean hcarry n (le_refl n)).1

/-- ★★★★★ **…and the compiled gadget RESTORES ITS WORKSPACE**, so it composes.

Same transport, applied to the other three conclusions of `mulAccX_partial`. -/
theorem mulAccConst_instantiate_workspaceRestored (aenv : ArrEnv) (n a d s c fuel : Nat)
    (env E : VarEnv) (f : Nat → Bool)
    (hv : a + n ≤ d) (hgap : a + n ≤ s) (hsrc : s + n ≤ d)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    (∀ j, j < n → Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f (d + j) = false)
    ∧ (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f (d + n) = false)
    ∧ (∀ j, j < n → Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f (s + j)
          = f (s + j)) := by
  obtain ⟨_, h2, h3, h4⟩ := mulAccX_partial n a d s c hv hgap hsrc f hclean hcarry n (le_refl n)
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [mulAccConst_inst_is_the_cell_fold]; exact h2 j hj
  · rw [mulAccConst_inst_is_the_cell_fold]; exact h3
  · rw [mulAccConst_inst_is_the_cell_fold]; exact h4 j hj

/-! ### §5c-bis. ⚠ THE LITERAL ARGUMENTS ARE NOT A RESTRICTION

A self-audit question: the discharge is stated at a call site whose arguments are `.lit`s, so does
it cover the call sites the program actually contains — where the arguments are `.var`s and
arithmetic?  **Yes, and it is one `rfl`.**  `Circ.instantiate`'s `.call` arm maps every argument to
`GExpr.lit (e.eval env aenv)` BEFORE substituting (`GateLang.lean:1171`), so a call at arbitrary
arguments and the call at their literalisation compile to the SAME circuit, at the same fuel. -/

/-- ★ **Any `mulAccConst` call site IS its own literalisation**, by `rfl` — the capture-safety
step of `instantiate`, stated as an equation. -/
theorem mulAccConst_call_is_its_literalisation (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (bE cE sE aE dE : GExpr) :
    Circ.instantiate gidneyGadgets aenv (fuel+1) env (.call "mulAccConst" [bE, cE, sE, aE, dE] MapExpr.idM)
      = Circ.instantiate gidneyGadgets aenv (fuel+1) env
          (.call "mulAccConst"
            [.lit (bE.eval env aenv), .lit (cE.eval env aenv), .lit (sE.eval env aenv),
             .lit (aE.eval env aenv), .lit (dE.eval env aenv)] MapExpr.idM) := rfl

/-- ★★★★★★ **THE DISCHARGE AT AN ARBITRARY CALL SITE.**  Same statement as
`mulAccConst_instantiate_multiplies`, with the five arguments arbitrary `GExpr`s evaluated at the
compiling environment — which is the form a consumer inside the program meets. -/
theorem mulAccConst_instantiate_multiplies_at_any_arguments (aenv : ArrEnv) (fuel : Nat)
    (bE cE sE aE dE : GExpr) (env E : VarEnv) (f : Nat → Bool)
    (hv : aE.eval env aenv + bE.eval env aenv ≤ dE.eval env aenv)
    (hgap : aE.eval env aenv + bE.eval env aenv ≤ sE.eval env aenv)
    (hsrc : sE.eval env aenv + bE.eval env aenv ≤ dE.eval env aenv)
    (hclean : ∀ j, j < bE.eval env aenv → f (dE.eval env aenv + j) = false)
    (hcarry : f (dE.eval env aenv + bE.eval env aenv) = false) :
    decodeReg (fun j => aE.eval env aenv + j) (bE.eval env aenv)
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
          (.call "mulAccConst" [bE, cE, sE, aE, dE] MapExpr.idM)) f)
      = (decodeReg (fun j => aE.eval env aenv + j) (bE.eval env aenv) f
          + cE.eval env aenv
            * decodeReg (fun j => sE.eval env aenv + j) (bE.eval env aenv) f) % 2 ^ bE.eval env aenv := by
  rw [mulAccConst_call_is_its_literalisation aenv (fuel+13) env bE cE sE aE dE]
  exact mulAccConst_instantiate_multiplies aenv (bE.eval env aenv) (aE.eval env aenv)
    (dE.eval env aenv) (sE.eval env aenv) (cE.eval env aenv) fuel env E f hv hgap hsrc hclean hcarry

/-! ### §5d. ⚠ ANTI-VACUITY — the statement is not about the identity circuit

Two ways this could have been hollow, both closed:

* **the fuel could be too small**, leaving a `.call` in place — on which `applyNat` is the identity
  and the theorem would say `decodeReg acc n f = (decodeReg acc n f + c·src) % 2^n`, true only when
  the product vanishes.  `mulAccConst_at_low_fuel_is_the_identity` exhibits that failure mode
  explicitly, which is why every theorem above names its fuel;
* **the layout bundle could be unsatisfiable.**  `CertInstances.mulAccX_layout_is_satisfiable`
  already witnesses `hv`/`hgap`/`hsrc` jointly at `n = 2, a = 0, s = 2, d = 4`; here the SAME
  numbers are shown to make the conclusion non-trivial, with the accumulator's final value
  differing from its initial one. -/

/-- ⚠★★★★★ **AT FUEL `0` THE COMPILED GADGET IS THE IDENTITY** — a `.call` survives, and
`Circ.applyNat` sends `.call` to the identity (`GateLang.lean:249`).

⇒ Every theorem in this module names its fuel for this reason.  A `∀ fuel` statement would be
satisfied vacuously at `fuel = 0`, and no gate count would reveal it. -/
theorem mulAccConst_at_low_fuel_is_the_identity (aenv : ArrEnv) (n a d s c : Nat)
    (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate gidneyGadgets aenv 0 env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f = f := rfl

/-- ⚠★★★★★ **AND THE DISCHARGED EQUATION IS NOT AN IDENTITY** at the witnessed layout.

At `n = 2`, `a = 0`, `s = 2`, `d = 4`, source `= 3` and `c = 3`, the accumulator moves from `0`
to `(0 + 3·3) mod 4 = 1`.  So the theorem above is incompatible with a gadget that adds nothing —
which `mulAccConst_at_low_fuel_is_the_identity` shows is a REACHABLE reading of a careless
statement. -/
theorem mulAccConst_discharge_is_not_an_identity (aenv : ArrEnv) (fuel : Nat) (env E : VarEnv) :
    decodeReg (fun j => 0 + j) 2
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel+14) env
          (.call "mulAccConst" [.lit 2, .lit 3, .lit 2, .lit 0, .lit 4] MapExpr.idM))
          (fun p => decide (p = 2 ∨ p = 3)))
      = 1
    ∧ decodeReg (fun j => 0 + j) 2 (fun p => decide (p = 2 ∨ p = 3)) = 0 := by
  constructor
  · rw [mulAccConst_instantiate_multiplies aenv 2 0 4 2 3 fuel env E _ (by omega) (by omega)
      (by omega) (fun j hj => by simp only [decide_eq_false_iff_not]; omega)
      (by simp only [decide_eq_false_iff_not]; omega)]
    rfl
  · rfl

/-! ## §6. ⚠★★★★★★ `gModExpIdealLoaded` — TWO PARAMETERS THE CIRCUIT CANNOT SEE

The census asked for a semantic discharge of `gModExpIdealLoaded`.  Before writing one, note what
the gadget's own body does with its parameter list.

`GE2021IdealQFT.lean:184-195` declares eighteen parameters and the body reads sixteen of them.
`recBase` (position 10) and `nA` (position 17) are **declared and never used** by the body.

⚠ UPDATED 2026-08-13 (`numWinMul` SPLIT): the list grew from seventeen to eighteen entries, with
`numWinMul` inserted at index `13` (between `numWin` and `tSize`) — see
`CertInstances.the_modexp_limb_param_lists_are_the_split_ones` and
`CertInstances.the_modexp_limb_arities_are_18_18_17_18`, which pin BOTH the names and the index.
The insertion sits AFTER `recBase` and BEFORE `nA`, so `recBase` stays at `10` while `nA` moves
from `16` to `17`; the dead-parameter finding below is unchanged in substance, only in index.

⚠ CORRECTION TO AN EARLIER DRAFT OF THIS NOTE: it said the body "passes `v "m"` where
`gMultiplicationRwLoaded` expects the record base".  That is FALSE and must not be acted on.
`gMultiplicationRwLoaded` HAS NO RECORD-BASE PARAMETER — its params (`GE2021Paper.lean:425-426`)
are `[wExp, wMul, W, bits, gSep, pieceLen, pBase, wBase, addrZone, eBase, eWin, m, numWin,
numWinMul, tSize, ctrl, cb]`, so slot 10 is `eWin` (the exponent-WINDOW index) and slot 11 is `m`
— the `numWinMul` split inserted at index 13 moves neither.  The ideal program
passing `expWire, m, m` there rather than the frozen sibling's `expWire, n0, m` is the DOCUMENTED,
DELIBERATE diff: `GE2021IdealQFT.lean:180-181` states "`eWin` is `m` rather than `0`, so window `m`
addresses `expWire + m·wExp + i`".  Nothing is misrouted; slot 11 is `m` in both programs.

⚠ Nor are the two unused parameters an accident: `GE2021IdealQFT.lean:183-184` records that "the
parameter list is kept identical to `gModExpRwLoaded`'s so the two are diffable side by side".

⇒ **Any specification for this gadget that names `recBase` or `nA` describes something the circuit
cannot see.**  That is not a small thing here: `nA` is the Ekerå–Håstad block boundary, and the
ideal read's own cross-block repair (`gIdealIQFTRead`) is stated in terms of it.  The modexp stage
is simply not where that parameter acts.

Both facts are recorded as theorems, with the anchor that makes them about the shipped gadget. -/

/-- ★ **ANCHOR** — the shipped body, by `rfl`. -/
theorem gModExpIdealLoaded_body_is_library :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gModExpIdealLoaded").map (·.body))
      = some (Circ.forRange "m" (.lit 0) (.var "numMults")
          (Circ.call "gMultiplicationRwLoaded"
            [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
             .var "pBase", .var "wBase", .var "addrZone", .var "expWire", .var "m", .var "m",
             .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", .var "cb"] MapExpr.idM)) := rfl

/-- ★ …and the declared parameter list, by `rfl`: `recBase` at 10, `numWinMul` at 13, `nA` at 17. -/
theorem gModExpIdealLoaded_params_declare_recBase_and_nA :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gModExpIdealLoaded").map (·.params))
      = some ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","expWire",
              "recBase","numMults","numWin","numWinMul","tSize","ctrl","cb","nA"] := rfl

/-- ⚠★★★★★★ **THE COMPILED GADGET IS INDEPENDENT OF `recBase` AND `nA`**, at every fuel,
environment and array environment: two call sites differing ONLY at positions 10 and 17 compile to
the SAME circuit.

⇒ A `gModExpIdealLoaded` spec mentioning either parameter cannot be discharged AND cannot be
refuted by the circuit — it is unconstrained.  This is the honest answer to "discharge
`gModExpIdealLoaded`": first fix the interface.

⚠ The argument list is EIGHTEEN long, matching the shipped call site at
`GE2021IdealQFT.lean:229-232` slot for slot.  That is load-bearing: `GadgetDef.params.zip args`
TRUNCATES, so a seventeen-argument statement here would silently bind `numWinMul := tSize` and
`nA₁`/`nA₂` would land on `cb` — making this a theorem about the WRONG parameter. -/
theorem gModExpIdealLoaded_compiles_independently_of_recBase_and_nA
    (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 a12 a13 a14 a15 a16 : GExpr)
    (rec₁ rec₂ nA₁ nA₂ : GExpr) :
    Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv (fuel+1) env
        (.call "gModExpIdealLoaded"
          [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,rec₁,a11,a12,a13,a14,a15,a16,nA₁] MapExpr.idM)
      = Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv (fuel+1) env
        (.call "gModExpIdealLoaded"
          [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,rec₂,a11,a12,a13,a14,a15,a16,nA₂] MapExpr.idM) := rfl

/-- ⚠★★★★★ **AND THE ATTRIBUTABLE CONTROL** — the compiled term EXHIBITS the other sixteen
arguments, so the independence above is a fact about `recBase`/`nA` and not about `instantiate`
being blind to everything.

At fuel `1` the compilation is exactly the substituted body.  Read the right-hand side: `w9`
(`expWire`) is there, `w0`–`w8`, `w11`–`w16` are there, and `w10` (`recBase`) and `w17` (`nA`) do
not occur at all.  Positions 10 and 11 of the CALLEE's argument list are `.var "m"` — the loop
binder.  Slot 10 is the callee's `eWin` and slot 11 its `m`; passing `m` to BOTH is the deliberate
non-recycled-exponent choice, not a misrouted record base (see §6's correction).

⚠ RENAMED FROM `…_exhibits_the_other_fifteen` 2026-08-13: the `numWinMul` split made the caller's
list eighteen long and the callee's seventeen, so `w13` (`numWinMul`) joined the exhibited
arguments — sixteen of eighteen, still exactly the two dead slots short. -/
theorem gModExpIdealLoaded_compiled_body_exhibits_the_other_sixteen
    (aenv : ArrEnv) (env : VarEnv)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : Nat) :
    Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv 1 env
        (.call "gModExpIdealLoaded"
          [.lit w0, .lit w1, .lit w2, .lit w3, .lit w4, .lit w5, .lit w6, .lit w7, .lit w8,
           .lit w9, .lit w10, .lit w11, .lit w12, .lit w13, .lit w14, .lit w15, .lit w16,
           .lit w17] MapExpr.idM)
      = Circ.forRange "m" (.lit 0) (.lit w11)
          (Circ.call "gMultiplicationRwLoaded"
            [.lit w0, .lit w1, .lit w2, .lit w3, .lit w4, .lit w5, .lit w6, .lit w7, .lit w8,
             .lit w9, .var "m", .var "m", .lit w12, .lit w13, .lit w14, .lit w15,
             .lit w16] MapExpr.idM) := rfl

/-- ⚠★★★★★ …and therefore two call sites differing ONLY at `expWire` compile to DIFFERENT
circuits.  Contrast `gModExpIdealLoaded_compiles_independently_of_recBase_and_nA`: same shape, and
it holds there. -/
theorem gModExpIdealLoaded_does_read_expWire (aenv : ArrEnv) (env : VarEnv) (x y : Nat)
    (hxy : x ≠ y)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w10 w11 w12 w13 w14 w15 w16 w17 : Nat) :
    Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv 1 env
        (.call "gModExpIdealLoaded"
          [.lit w0, .lit w1, .lit w2, .lit w3, .lit w4, .lit w5, .lit w6, .lit w7, .lit w8,
           .lit x, .lit w10, .lit w11, .lit w12, .lit w13, .lit w14, .lit w15, .lit w16,
           .lit w17] MapExpr.idM)
      ≠ Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv 1 env
        (.call "gModExpIdealLoaded"
          [.lit w0, .lit w1, .lit w2, .lit w3, .lit w4, .lit w5, .lit w6, .lit w7, .lit w8,
           .lit y, .lit w10, .lit w11, .lit w12, .lit w13, .lit w14, .lit w15, .lit w16,
           .lit w17] MapExpr.idM) := by
  rw [gModExpIdealLoaded_compiled_body_exhibits_the_other_sixteen,
    gModExpIdealLoaded_compiled_body_exhibits_the_other_sixteen]
  intro h
  simp only [Circ.forRange.injEq, Circ.call.injEq, List.cons.injEq, GExpr.lit.injEq,
    true_and, and_true] at h
  exact hxy h

/-! ## §7. ★★★★★★ `powerProductRelease` — THE CHANNEL DISCHARGE, UNCONDITIONALLY

`GE2021/LoopLeafSemantics.lean` §5 already proves the two halves that matter:

* `ppRelease_is_a_measStep_sweep` — the frozen gadget IS a descending sweep of ascending sweeps of
  `MeasuredRelease.measStep`, by `rfl` against `gidneyGadgets`;
* `ppRelease_cell_channel` — each such cell's channel IS Gidney's `measBitUncompute`.

But the second carries TWO HYPOTHESES it never discharges, and its own docstring says why:

> "The correction is written `Circ.CZ`, which lowers to a five-gate `controlled_Rz` at `λ = -π`
>  rather than to `BaseUCom.CZ` syntactically.  §5b therefore takes the correction's lowering as a
>  HYPOTHESIS (`hb`/`hBP`) instead of naming it."

⚠★★★★★★ **THE MISSING PIECE ALREADY EXISTED, IN THIS DIRECTORY.**  `ReadCellLowering.CZ_toBaseCom`
(written for the ideal read's phase ladder, and general) is exactly `hb`, and once `hb` names the
lowering explicitly the `B` it produces IS a `Com.embedU`, so `hBP` is `c_equiv_refl`.  The two
hypotheses were never a gap in the theory — they were an import that had not been made.

⇒ `ppRelease_cell_channel_unconditional` below has **no hypotheses at all**: at every dimension,
array environment, variable environment and offset, the shipped release cell's channel is the
measured uncompute the coherence theory (`MeasuredANDUncompute.measANDUncompute_perfect`) is stated
about.  ⚠ The correcting unitary is `controlled_Rz … (-(π/2^0))`, i.e. `λ = -π` — that is what the
program language's `Circ.CZ` means, and naming it is the whole content of the discharge. -/

/-- ★★★★★★ **`powerProductRelease`'s CELL IS A MEASURED-UNCOMPUTE CHANNEL — no hypotheses.**

Composed with `LoopLeafSemantics.ppRelease_is_a_measStep_sweep` (the `rfl` anchor to the frozen
library) this says: GE2021's paper-faithful measured release is, cell by cell, Gidney's
`measBitUncompute` at the released wire, with the CZ correction as its unitary.

⚠ The wire is `ppBase + S + 2^i` and the correction pairs `ppBase + S` with `addrBase + i` — the
gadget's own per-iteration indices, read off `ppReleaseWire` / `ppReleaseFixup`, not re-derived. -/
theorem ppRelease_cell_channel_unconditional (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) :
    ∃ C : FormalRV.Framework.BaseCom dim,
      (FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep
          FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire
          FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup).toBaseCom
          aenv dim env off = some C
      ∧ FormalRV.Framework.BaseCom.c_equiv C
          (FormalRV.Shor.MeasuredLookupUncompute.measBitUncompute dim
            (off + FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire.eval
              env aenv)
            (FormalRV.SQIRPort.controlled_Rz
              (off + (GExpr.add (.var "ppBase") (.var "S")).eval env aenv)
              (off + (GExpr.add (.var "addrBase") (.var "i")).eval env aenv)
              (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) :=
  FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppRelease_cell_channel aenv dim env off _ _
    (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.CZ_toBaseCom aenv dim env off
      (.add (.var "ppBase") (.var "S")) (.add (.var "addrBase") (.var "i")))
    (FormalRV.Framework.BaseCom.c_equiv_refl _)

/-- ⚠★★★★★ **AND THE CHANNEL IS NOT THE IDENTITY** — the correction really is a five-gate term
whose head is an `Rz` on the CONTROL wire, so `ppRelease_cell_channel_unconditional` is not a
statement about `Com.cskip` wearing a name.

This is `ReadCellLowering`'s own named-gate discriminant, instantiated at the release's fixup —
per this repo's rule that a `≠ cskip` test or a `useq` head proves nothing. -/
theorem ppRelease_fixup_is_a_named_gate (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) :
    ∃ rest : FormalRV.Framework.BaseUCom dim,
      FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup.toBaseCom
          aenv dim env off
        = some (FormalRV.Framework.Com.embedU (FormalRV.Framework.UCom.seq
            (FormalRV.Framework.BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2)
              (off + (GExpr.add (.var "ppBase") (.var "S")).eval env aenv)) rest)) :=
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.cphase_lowering_head_is_Rz_on_the_control
    aenv dim env off (.add (.var "ppBase") (.var "S")) (.add (.var "addrBase") (.var "i")) (.lit 0)

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.applyNat_instantiate_leaf
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.majCall_inst
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.umaCall_inst
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.prepMaskedCall_inst
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.relocChainBodies_at_lits
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.majCellL_inst_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.umaCellL_inst_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.relocMajChain_inst_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.relocUmaChain_inst_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.relocAdder_inst_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.ctrlAddConst_inst_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccCellX_gate_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_compiled_cell_matches
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_instantiate_multiplies
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_instantiate_workspaceRestored
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_call_is_its_literalisation
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_instantiate_multiplies_at_any_arguments
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_at_low_fuel_is_the_identity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.mulAccConst_discharge_is_not_an_identity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.gModExpIdealLoaded_body_is_library
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.gModExpIdealLoaded_params_declare_recBase_and_nA
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.gModExpIdealLoaded_compiles_independently_of_recBase_and_nA
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.gModExpIdealLoaded_compiled_body_exhibits_the_other_sixteen
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.gModExpIdealLoaded_does_read_expWire
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.ppRelease_cell_channel_unconditional
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge.ppRelease_fixup_is_a_named_gate
