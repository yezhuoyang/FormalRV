/-
  FormalRV.Arithmetic.BabbushQROM
  ────────────────────────────────
  Babbush's QROM read gadget — the shared unary-iteration selection tree
  (babbush2018 §3A; Gidney "unary iteration", arXiv:1812.00954), encoded as
  concrete `Gate` data over the Framework IR.  GENERIC in the classical table
  `T` and the widths `nAddr`, `nWord` — no GE2021 / EH specifics.

  Import this umbrella to get the whole verified read (definition + Toffoli
  count + well-typedness + word-register correctness) as the single public
  entry point.  Mirrors the Cuccaro / MeasuredAdder folder+shim convention.

  Headline results (all `#verify_clean`, axioms ⊆ {propext, Classical.choice,
  Quot.sound}):

    • `babbushQROMRead`            — the gate (shared depth-`nAddr` tree).
    • `babbushQROMRead_toffoliCount : toffoliCount (babbushQROMRead …) = 2^nAddr − 1`
        — the PRIMARY count that welds to babbush2018's `2^nAddr` Toffoli;
          bridges to `Gate.tcount` via the shared `WindowedCircuit.toffoliCount`.
    • `babbushQROMRead_wellTyped`  — `Gate.WellTyped` at the gadget dimension
          (from a `Layout` bundling the wire disjointness).
    • `babbushQROMRead_word_action`— on a clean input with the root control held
          `true` and address value `a < 2^nAddr` on the address wires, each word
          wire `word J` receives `f (word J) XOR (T a).testBit J`, i.e. the read
          XORs `T[address]` into the word register.

  PART B — the lookup-ADDITION composition (`BabbushQROM/BabbushQROMLookupAdd.lean`):

    • `babbushLookupAdd`          — read `T[address]` into a temp register ; add it
          into the target via the repo's Cuccaro adder ; uncompute the read.
    • `babbushLookupAdd_toffoliCount : … = 2·(2^nAddr − 1) + 2·addWidth`
          — GE2021's per-window cost (main.tex:706): `2·addWidth = 2n` Cuccaro
          addition + `2·(2^nAddr − 1)` shared Babbush read+uncompute.
    • `babbush_read_uncompute_le_perEntry` — the Babbush read+uncompute
          `2·(2^w − 1) ≤ 4·w·2^w` beats the repo's per-entry windowed-multiplier
          read cost (`WindowedCircuit.windowedMulCircuit_toffoli`) by the factor `2·w`.

  Wire layout: `addr i` (address bit i, LSB-first, preserved), `word j` (output,
  XOR target), `anc s` (`s < ancCount nAddr = 2^(nAddr+1) − 2` select ancillas,
  LEFT SET on the selected root→leaf path — reversible uncompute = the gate's
  reverse, or a measurement-based release), `root` (root select control, held
  `true`, preserved).  See `BabbushQROM/BabbushQROMDef.lean` for the full doc.
-/
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMDef
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMResource
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMCorrect
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMLookupAdd
