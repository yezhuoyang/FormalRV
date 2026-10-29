import FormalRV.QEC.LogicalLayout.MagicMerge
import FormalRV.QEC.LogicalLayout.Labeling

/-!
# Statement-dependent lowering of PPM programs to surface-code surgery

This module lowers a PPM program over declared code blocks to a surface-code program that dispatches
on every `PPMStmt` constructor and depends on the Pauli support of each statement. `lowerStmt` and
`lowerProg` map each statement to one `QecStmt`, threading a magic-patch counter, and a statement
that cannot be lowered records its `LowerFail` (an off-board wire, a `Y` factor, or a block on which
the product acts with both `X` and `Z`), found by `firstOffBoard`, `firstY` and `firstMixedBlock`.
`expandProg` and `compileToPhysical` turn each measured support (`boardSupp`) into one
lattice-surgery merge on the whole-board composite code (`mergeCircuit`), `d` rounds of merged-code
syndrome extraction, so that all statements share one qubit index space. Magic states sit on
reserved patches appended to the board (`magicWire`), one per `useT` and three per `useCCZ`; the
module holds definitions only.

## Physical content

`mergeCircuit blocks supp d bound` is the extraction circuit of `mergeGadget`, `tau_s = d` rounds
(`mergeGadget_rounds`) of merged-code syndrome extraction, which bottoms out in `prep`/`cx`/`meas`
over virtual qubits.

## Why the whole board

`boardExtraction` gives each patch its own range of `patchPhysQubits` qubits, its data followed by
its own syndrome ancillas, while `compositeOf` lays all data qubits out consecutively. The two
layouts cannot share one index space, so a shifted per-statement merge would name qubits the rest
of the program does not; every statement therefore merges over the same composite. For the same
reason this module does not call `useTCircuit` or `useCCZCircuit` of `MagicMerge`, which build
their own two-patch and six-patch composites in a different index space, and claims no equality
with them.
Reserving the magic patches inside the board, rather than allocating them past the end of
`compositeOf`, keeps their data qubits off the merge's syndrome ancillas.
-/

namespace FormalRV.QEC.Parametric

open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.QEC.LogicalLayout
open FormalRV.PPM.Prog
open FormalRV.Framework.LDPC

/-! ## §1. Why a statement can fail to lower.

A CSS lattice surgery measures a product of logical `X`s or a product of logical `Z`s.  Three
things put a `PPMStmt` outside that: a `Y` factor, a wire with no patch, and a block in which the
product acts with BOTH kinds.  `addrOf` (`FormalRV/QEC/LogicalLayout/GlobalIndex.lean`) is TOTAL — an off-board wire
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

The fold runs over ALL slots.  Taking only the head would silently lower a joint in-block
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
  ZERO physical operations.  It is carried rather than dropped because it is the only statement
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
counter.  Contrast `compilePPM` (`FormalRV/QParamSpecPPM/Surface/PPMCompileNorm.lean`), which returns the same circuit for every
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

`PhysOp` has exactly three constructors `prep | cx | meas` over bare `Nat` (`FormalRV/QEC/Circuit/PhysCircuit.lean`)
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
  -- a record merges nothing: it names an outcome, it does not measure one.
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
