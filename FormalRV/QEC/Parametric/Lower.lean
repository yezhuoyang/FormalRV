/-
  FormalRV.QEC.Parametric.Lower
  ─────────────────────────────
  **THE PPM → SURFACE-CODE LOWERING THAT DEPENDS ON THE STATEMENT.**

  `QEC/LogicalLayout/StimDriver.lean:60` (`compilePPM`) reads each statement ONLY through the
  Bool `isPhysicalStmt` (:44) and then appends the identical `boardExtraction blocks 0 rounds`.
  So `useT q` and `measure c P` compile to LITERALLY the same `PhysCircuit`: the Pauli product,
  the qubit indices, the basis and the useT/measure distinction are all discarded.  Every
  resource theorem proved against it is true and about nothing.

  This module replaces that map with one that dispatches on ALL EIGHT `PPMStmt` constructors and
  whose output varies with the Pauli support.  **Definitions only** — every theorem lives in the
  sibling `Separation.lean` / `Resource.lean` (house rule: spec ⟂ proof).

  ## The physical content is REAL, not a token

  Each measured logical operator becomes ONE lattice-surgery merge on the WHOLE-BOARD composite
  code, and the merge's circuit is `d` rounds of the merged-code syndrome extraction:

      mergeCircuit blocks supp d bound
        = (mergeGadget blocks supp d bound).extractionCircuit          MagicMerge.lean:68-70
        = (List.replicate tau_s (extractionBlocks merged_n hx hz)).flatMap Round.ops
                                                                SyndromeExtraction.lean:96-98

  bottoming out in genuine `prep`/`cx`/`meas` over virtual qubits (`CheckBlock.ops`,
  PhysCircuit.lean:252-259), with `tau_s = d` by `rfl` (`mergeGadget_rounds`, MagicMerge.lean:80).

  ## Why the WHOLE board, and not per-statement two-patch merges

  `boardExtraction` (PhysicalCompile.lean:153-156) shifts each patch by
  `patchPhysQubits = n + |hx| + |hz|`, INTERLEAVING each patch's data with its own ancillas, while
  `compositeOf` (MagicMerge.lean:44-46) lays all data consecutively.  The two layouts cannot
  coexist on one index space, so a `physShift`-ed per-statement merge would name qubits that the
  rest of the program does not.  Every statement therefore merges over the same composite.

  ⚠ CONSEQUENCE, STATED NOT HIDDEN: `MagicMerge.useTCircuit` (:118) / `useCCZCircuit` (:139) build
  their own TWO-patch and six-patch composites.  Those are a DIFFERENT index space from the
  whole-board one, so this module does NOT call them and does NOT claim to equal them.  They
  remain unwired.  See `Separation.lean` for what is proved instead.

  ## Unlimited virtual ancillas

  Everything here is virtual, so magic states are supplied on their own reserved patches appended
  to the board — one fresh patch per `useT`, three per `useCCZ`.  Reserving them IN THE BOARD (as
  opposed to allocating them past `compositeOf`'s end) is what keeps the magic data qubits from
  landing on top of the merge's syndrome ancillas.
-/
import FormalRV.QEC.LogicalLayout.MagicMerge
import FormalRV.QEC.LogicalLayout.Labeling

namespace FormalRV.QEC.Parametric

open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.QEC.LogicalLayout
open FormalRV.PPM.Prog
open FormalRV.Framework.LDPC

/-! ## §1. Why a statement can fail to lower.

A CSS lattice surgery measures a product of logical `X`s or a product of logical `Z`s.  Three
things put a `PPMStmt` outside that: a `Y` factor, a wire with no patch, and a block in which the
product acts with BOTH kinds.  `addrOf` (GlobalIndex.lean:42-48) is TOTAL — an off-board wire
silently returns `⟨blocks.length, _⟩` — so the off-board case must be checked explicitly or it
lowers to a merge whose target is the identity. -/

/-- Why one PPM statement could not be lowered to a CSS lattice surgery. -/
inductive LowerFail where
  /-- The wire has no patch on this board (`addrOf` would wrap silently). -/
  | offBoard (wire : Nat)
  /-- A `Y` factor: not a CSS surgery axis. -/
  | yFactor (wire : Nat)
  /-- The product acts with both `X` and `Z` inside one block. -/
  | mixedKindInBlock (blk : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## §2. Reading a Pauli product against the board. -/

/-- The first `Y` factor, if any. -/
def firstY (P : PauliProduct) : Option Nat :=
  (P.find? (fun f => f.kind == PKind.y)).map PFactor.qubit

/-- The first factor whose wire names no patch, or names a slot past that patch's `k`. -/
def firstOffBoard (blocks : List CodeBlock) (P : PauliProduct) : Option Nat :=
  (P.find? (fun f =>
    let a := addrOf blocks f.qubit
    match blocks[a.block]? with
    | none => true
    | some blk => !(decide (a.idx < blk.k)))).map PFactor.qubit

/-- The first block in which `P` acts with both kinds. -/
def firstMixedBlock (blocks : List CodeBlock) (P : PauliProduct) : Option Nat :=
  (blocksTouched blocks P).find? (fun b =>
    let ks := (slotsInBlock blocks P b).map Prod.snd
    !(ks.all (fun k => k == PKind.x) || ks.all (fun k => k == PKind.z)))

/-- **Block `b`'s contribution to the joint support**: the GF(2) sum, over EVERY slot of `P`
inside block `b`, of that slot's addressed logical operator (`lx` for an `X` factor, `lz` for a
`Z` factor).

⚠ The fold runs over ALL slots.  Taking only the head would silently lower a joint in-block
operator `Z̄₀Z̄₁` to `Z̄₀` while every well-formedness check still passed. -/
def blockSupp (blocks : List CodeBlock) (P : PauliProduct) (b : Nat) : BoolVec :=
  match blocks[b]? with
  | none => []
  | some blk =>
      (slotsInBlock blocks P b).foldr
        (fun s acc =>
          if hk : s.1 < blk.k then
            match s.2 with
            | PKind.x => vec_xor (blk.basis.lx ⟨s.1, hk⟩) acc
            | PKind.z => vec_xor (blk.basis.lz ⟨s.1, hk⟩) acc
            | PKind.y => acc
          else acc)
        (zero_vec blk.code.n)

/-- **The board-wide joint support of `P`** — the vector the surgery targets, laid out on the
composite code's consecutive data qubits.  Reuses `MagicMerge.jointSupport` (:90). -/
def boardSupp (blocks : List CodeBlock) (P : PauliProduct) : BoolVec :=
  jointSupport blocks (fun i => blockSupp blocks P i)

/-! ## §3. The lowered statement.

One `PPMStmt` becomes one `QecStmt`.  The physical content is the list of joint supports that get
merged; the classical content (outcome slots, selectors, frame updates) is retained so the printed
program shows it and so a later layer can connect selectors to the measurements they read. -/

/-- The lowered form of ONE PPM statement.

`dst` and the selector lists are RETAINED: they are the only thing that could ever connect a later
`measureSel`'s selector to the earlier measurement whose outcome it reads.  Dropping them would
make that residue permanently undischargeable rather than merely open. -/
inductive QecStmt where
  /-- `c<dst> = Measure P` — one joint logical measurement, `d` rounds. -/
  | meas (dst : CVar) (supp : BoolVec)
  /-- Selective destruction: the measured axis is chosen by the XOR-parity of `sel`. -/
  | measSel (dst : CVar) (sel : List CVar) (suppThen suppElse : BoolVec)
  /-- Four-way selective destruction, chosen by two parities. -/
  | measSel2 (dst : CVar) (sel1 sel2 : List CVar) (s00 s01 s10 s11 : BoolVec)
  /-- `useT q` — gate teleportation: a joint `Z̄⊗Z̄` measurement against a fresh magic patch. -/
  | magicT (q magic : Nat) (supp : BoolVec)
  /-- `useCCZ a b c` — three joint measurements, one per data/magic pair. -/
  | magicCCZ (a b c : Nat) (suppA suppB suppC : BoolVec)
  /-- `frame P` — a Pauli-frame update: ZERO physical operations. -/
  | frameUpd (P : PauliProduct)
  /-- Conditional frame update on an XOR-parity: ZERO physical operations. -/
  | condFrame (parity : List CVar) (thn els : PauliProduct)
  /-- Conditional frame update on an XOR of AND-monomials: ZERO physical operations. -/
  | condFrameQ (mons : List (List CVar)) (thn els : PauliProduct)
  /-- `c<dst> := p<src>` — export a PPM outcome into the higher program's record register:
  ZERO physical operations.  ★ It is carried rather than dropped because it is the only statement
  that says where an ALGORITHM'S ANSWER lives; a lowering that discarded it would hand the QEC
  layer a program whose result is anonymous again. -/
  | record (dst : Nat) (src : CVar)
  /-- The statement is outside the CSS-surgery fragment. -/
  | failed (why : LowerFail)
  deriving DecidableEq, Repr, Inhabited

/-- A lowered program. -/
abbrev QecProg := List QecStmt

/-! ## §4. The lowering.

The magic counter `m` is threaded so each `useT` gets its OWN patch and each `useCCZ` three of its
own — unlimited virtual ancillas, so no reuse and no scheduling constraint. -/

/-- The board wire of the `j`-th magic patch: magic patches are appended to the board after the
`magicBase` data slots. -/
def magicWire (magicBase j : Nat) : Nat := magicBase + j

/-- The guarded joint support of a measured product: `none` when the product is outside the CSS
surgery fragment, with the reason. -/
def suppOrFail (blocks : List CodeBlock) (P : PauliProduct) : LowerFail ⊕ BoolVec :=
  match firstY P with
  | some w => Sum.inl (.yFactor w)
  | none =>
    match firstOffBoard blocks P with
    | some w => Sum.inl (.offBoard w)
    | none =>
      match firstMixedBlock blocks P with
      | some b => Sum.inl (.mixedKindInBlock b)
      | none => Sum.inr (boardSupp blocks P)

/-- **THE STATEMENT-DEPENDENT LOWERING.**  Returns the lowered statement and the advanced magic
counter.  Contrast `compilePPM` (StimDriver.lean:60), which returns the same circuit for every
constructor it calls physical. -/
def lowerStmt (blocks : List CodeBlock) (magicBase : Nat) :
    PPMStmt → Nat → QecStmt × Nat
  | .measure dst P, m =>
      (match suppOrFail blocks P with
       | Sum.inl e => .failed e
       | Sum.inr s => .meas dst s, m)
  | .measureSel sel dst Pt Pe, m =>
      (match suppOrFail blocks Pt, suppOrFail blocks Pe with
       | Sum.inl e, _ => .failed e
       | _, Sum.inl e => .failed e
       | Sum.inr st, Sum.inr se => .measSel dst sel st se, m)
  | .measureSel2 s1 s2 dst P00 P01 P10 P11, m =>
      (match suppOrFail blocks P00, suppOrFail blocks P01,
             suppOrFail blocks P10, suppOrFail blocks P11 with
       | Sum.inl e, _, _, _ => .failed e
       | _, Sum.inl e, _, _ => .failed e
       | _, _, Sum.inl e, _ => .failed e
       | _, _, _, Sum.inl e => .failed e
       | Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d => .measSel2 dst s1 s2 a b c d, m)
  | .record d s, m => (.record d s, m)
  | .frame P, m => (.frameUpd P, m)
  | .correct par thn els, m => (.condFrame par thn els, m)
  | .correctQ mons thn els, m => (.condFrameQ mons thn els, m)
  | .useT q, m =>
      (match suppOrFail blocks [⟨q, PKind.z⟩, ⟨magicWire magicBase m, PKind.z⟩] with
       | Sum.inl e => .failed e
       | Sum.inr s => .magicT q (magicWire magicBase m) s, m + 1)
  | .useCCZ a b c, m =>
      (match suppOrFail blocks [⟨a, PKind.z⟩, ⟨magicWire magicBase m, PKind.z⟩],
             suppOrFail blocks [⟨b, PKind.z⟩, ⟨magicWire magicBase (m + 1), PKind.z⟩],
             suppOrFail blocks [⟨c, PKind.z⟩, ⟨magicWire magicBase (m + 2), PKind.z⟩] with
       | Sum.inl e, _, _ => .failed e
       | _, Sum.inl e, _ => .failed e
       | _, _, Sum.inl e => .failed e
       | Sum.inr sa, Sum.inr sb, Sum.inr sc => .magicCCZ a b c sa sb sc, m + 3)

/-- Lower a whole program, threading the magic counter. -/
def lowerProg (blocks : List CodeBlock) (magicBase : Nat) :
    PPMProg → Nat → QecProg
  | [], _ => []
  | st :: rest, m =>
      let (s, m') := lowerStmt blocks magicBase st m
      s :: lowerProg blocks magicBase rest m'

/-! ## §5. Expansion to the physical circuit.

`PhysOp` has exactly three constructors `prep | cx | meas` over bare `Nat` (PhysCircuit.lean:56-61)
and `toStim` emits only `R/RX/CX/M/MX` — **there is no classical control at the physical layer**.
The adaptive constructors are therefore resolved ONE LEVEL UP, here, against an outcome oracle;
`PhysOp` is left untouched, so every existing counter and `toStim` applies verbatim. -/

/-- XOR-parity of the listed outcome slots. -/
def parityOf (outs : CVar → Bool) (sel : List CVar) : Bool :=
  sel.foldr (fun c acc => xor (outs c) acc) false

/-- The joint supports this statement actually merges, given the classical outcomes.  Frame
updates contribute NOTHING — a Pauli-frame update is classical bookkeeping, not a physical gate. -/
def QecStmt.selected (outs : CVar → Bool) : QecStmt → List BoolVec
  | .meas _ s => [s]
  | .measSel _ sel st se => [if parityOf outs sel then st else se]
  | .measSel2 _ s1 s2 a b c d =>
      [match parityOf outs s1, parityOf outs s2 with
       | false, false => a
       | false, true  => b
       | true,  false => c
       | true,  true  => d]
  | .magicT _ _ s => [s]
  | .magicCCZ _ _ _ a b c => [a, b, c]
  | .frameUpd _ => []
  | .condFrame _ _ _ => []
  | .condFrameQ _ _ _ => []
  -- ★ a record merges nothing: it names an outcome, it does not measure one.
  | .record _ _ => []
  | .failed _ => []

/-- **THE PHYSICAL CIRCUIT OF ONE LOWERED STATEMENT** — each merged support becomes `d` rounds of
merged-code syndrome extraction over the whole-board composite. -/
def expandStmt (blocks : List CodeBlock) (d bound : Nat) (outs : CVar → Bool)
    (s : QecStmt) : PhysCircuit :=
  (s.selected outs).flatMap (fun supp => mergeCircuit blocks supp d bound)

/-- **THE PHYSICAL CIRCUIT OF A LOWERED PROGRAM.** -/
def expandProg (blocks : List CodeBlock) (d bound : Nat) (outs : CVar → Bool)
    (p : QecProg) : PhysCircuit :=
  p.flatMap (expandStmt blocks d bound outs)

/-- The end-to-end map a caller uses: PPM program in, physical circuit out. -/
def compileToPhysical (blocks : List CodeBlock) (magicBase d bound : Nat)
    (outs : CVar → Bool) (p : PPMProg) : PhysCircuit :=
  expandProg blocks d bound outs (lowerProg blocks magicBase p 0)

end FormalRV.QEC.Parametric
