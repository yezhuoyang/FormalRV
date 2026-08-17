/-
################################################################################
#   THE GIDNEY-2025 SPECIFICATION BACKBONE — ONE FILE, READ THIS FIRST         #
################################################################################

  This file says WHAT THE PROGRAM IS FOR, stage by stage, instruction by instruction, parameter by
  parameter — before any proof exists.  It is written for someone who has never seen this codebase.

  Nothing in a well-designed quantum circuit is arbitrary.  Every gate, register and parameter is
  there for a reason, and the reason is nearly always in the paper.  Where it is, it is quoted.
  Where it is not, this file says so rather than inventing one.

  ## THE STANDARD EVERY ENTRY MUST MEET

  A specification says what a gadget is FOR.  The canonical shape, using the program's own first
  instruction — a band of Hadamards across the exponent register:

      PURPOSE   Put the exponent register into a uniform superposition, so every later stage
                computes on all exponents at once.  Without it there is no interference to measure
                and the machine is an expensive way to do one modular exponentiation.
      PRE       The exponent register holds all zeros.
      POST      It holds the uniform superposition over all 2^m basis states.
      OBLIGE    H on |0⟩ gives |+⟩; the band is a tensor product of those.

  ⚠ WHAT DOES **NOT** COUNT.  "The output is whatever the semantics computes" is true of any
  circuit.  So is "the circuit agrees with a model I wrote to match the circuit" — that is the same
  emptiness with one extra step.  Hence:

  ★ EVERY LIMB OWES **TWO** ARROWS, GRADED SEPARATELY:
        (1)  CIRCUIT → MODEL   the frozen gadget computes the reference model, and
        (2)  MODEL  → PURPOSE  the model is the quantity the author wanted.
    Arrow (1) alone proves nothing about Shor's algorithm.  §9 grades them in separate columns
    because the first draft of this file conflated them and the ledger read as a proof backlog
    rather than a specification.

  ## HOW TO USE THIS FILE
    * Proving something?  Find its §, prove the POST as written — not the model equation.
    * Changing the program?  If your change falsifies an entry, argue with the entry first.
    * Want to know what is left?  §9.  Want to know what is NOT covered?  §1.0 says so explicitly.

  ## SOURCES
    PAPER = `Library/2505.15917/source/main.tex`               cited main.tex:NNN
    PY    = `.../assets/gen/detailed_example_code.py`          cited py:NNN
    ⚠ A COMMENT IN OUR OWN LEAN IS A CLAIM, NOT EVIDENCE.  Several have been found stale; two are
      corrected in this file (§3.4 and §6.1) and both had been copied from repo comments that cited
      the paper for something the paper does not say.

################################################################################
  §0.  THE ALGORITHM ON ONE PAGE
################################################################################

  GOAL.  Factor an n-bit RSA integer N = p·q.

  This is EKERÅ–HÅSTAD period finding, not Shor's (main.tex:826-827).  It is specialised to the
  two-similar-primes case and buys a much smaller input register: n/2 + n/s qubits instead of 2n.

  ONE SHOT (main.tex:830-836):
    1. classical `g` random in Z_N*, and `h = g^(N-1) mod N`;
    2. register x (n/2 + ⌈n/2s⌉ qubits) prepared uniform;
    3. register y (⌈n/2s⌉ qubits) prepared uniform;
    4. `g^x·h^y mod N` computed under superposition — AND DISCARDED;
    5. x and y measured IN THE FREQUENCY BASIS, giving one data point (x', y').

  ★ THE SHOT RETURNS (x', y').  The modexp value is thrown away.  Its only job is to COLLAPSE the
    input registers into a superposition of periodic signals.

  AFTER ≥ s+1 SHOTS classical lattice post-processing recovers `d = dlog_g(h)`, with high
  probability `p + q − 2` (main.tex:837-839); the factors follow from `p·(d − p + 2) = N`
  (main.tex:846).  ⚠ The post-processing is classical and OUT OF SCOPE here.

  WHY THE MODEXP IS APPROXIMATE.  It is never computed exactly.  main.tex:393: it is *"approximated
  into an f-bit dot product between the bits of the residues and a table of classically
  precomputable constants"*.  Everything in §5 exists to produce those residues, one prime at a
  time, and §5.4 is the dot product that turns them back into the answer.

  SUCCESS AND FAILURE.  The common, DETECTABLE failure is sampling the zero frequency
  (main.tex:735, :858).  A logical gate error is SILENT — it shows up as post-processing failing
  after s+1 shots (main.tex:859-860).  Per-shot deviance ≤ S + ε/S with S = √ε (main.tex:799-814).
  ⚠ PAPER DEFECT on record: `eq:max-infidelity` as printed is false; the constant is 2ε/S.

################################################################################
  §1.  ORIENTATION — inventory, vocabulary, and the wire picture
################################################################################

  §1.0  ⚠ WHAT THIS FILE COVERS, STATED SO OMISSIONS ARE DISCOVERABLE.

  The gadget environment is a THREE-WAY append: the program's own gadgets, a shared vocabulary, and
  a library of Gidney adder/lookup primitives — about 140 definitions in total.  **46 are reachable
  from the top level.**  Three vocabulary entries and the entire paper-gadget group are dead code.

  This file gives a PURPOSE/PRE/POST entry to every one of the 46 reachable gadgets: §3 the six
  top-level statements, §4 the modexp routine and its tail, §5 the six per-prime limbs and their
  step bodies, §6 the arithmetic and lookup vocabulary, §7 the adder internals.  Where a gadget is
  a thin wrapper its entry says so rather than padding.

  §1.1  ⚠ THE SAME NAME MEANS DIFFERENT THINGS IN THE PAPER, THE PYTHON, AND OUR LEAN.

  Get one of these backwards and every downstream pre/post names the wrong register.

    "Q_result" is TWO registers.  In the outer routine it is the f+1-bit OUTPUT ACCUMULATOR.
      Inside the exponentiation loop it is a local ℓ+1-bit register that is RETURNED AS the
      residue.  Our band named `Q_result` is the OUTER one — the exponentiation loop never
      touches it.  Our band named `Q_residue` is the loop-local one.

    "Q_dlog" is our band holding the discrete-log accumulator.  ⚠ The compression stage does NOT
      move it elsewhere: it REDUCES THE VALUE IN PLACE and the next stage reads the low `cl` bits
      of the same band.  (An earlier draft of this file described the compressed value as living in
      a different register.  It does not.)

    "P" is TWO things in the paper: the SET of primes of the residue system (and |P| its size), and
      the PERIOD of the function being period-found.  Our environment key "P" is the COUNT.

    lowercase w1/w3/w4 are window WIDTHS in bits; uppercase W1/W3a/W3b/W4 are NUMBERS of windows.
      ⚠ The paper carries a single W3; we split it because the exponentiation loop iterates two
      different registers, one over dlog windows and one over residue windows.

  §1.2  THE WIRE PICTURE — and why registers look like three interleaved bands.

  Registers that get ADDED INTO are laid out for a measured ripple-carry adder.  For value bit `i`
  of a register based at `B`:

        B + 3i      the ADDEND band  — where the number being added is staged
        B + 3i + 1  the VALUE  band  — where the register's actual value lives
        B + 3i + 2  the CARRY  band  — the adder's temporary AND ancilla

  So "the register holds v" always means THE VALUE BAND holds v.  A table lookup does not write
  into the register; it writes into the ADDEND band, and an addition then folds that word into the
  value band.  This is why every address copy is a stride-3 read and every address scratch is a
  stride-1 write.

  ⚠ NOT EVERY BAND IS STRIDE-3.  The exponent register is CONTIGUOUS — the opening Hadamard band
    writes consecutive wires, and the window copies read it with stride 1.  Address scratch is
    contiguous too.  Only the registers that are arithmetic targets carry the 3-wire frame.
    (An earlier draft of this file asserted stride-3 universally.  That was wrong.)

  §1.3  QUBITS ARE NOT CLASSICAL SLOTS.  The machine has two disjoint arrays: qubits, and a
  classical record of measurement outcomes.  A recorded measurement outcome costs NO QUBIT.
  ⚠ Our static wire analysis conflates them by default; there is a qubit-only variant for when the
    question is "how many qubits".

################################################################################
  §2.  THE PARAMETERS — what each is for, and what breaks if it is wrong
################################################################################

  Values below are the paper's own n=2048 row (main.tex:1165) and our toy configuration.

  THE PROBLEM
    N     the number to factor.  Must be a product of two similar-sized primes — Ekerå–Håstad
          requires it, and the final quadratic `p·(d−p+2)=N` depends on it.
          ⚠ Not a circuit parameter: it enters only through classical table data.
    n     bit size of N.  2048.
    s     the Ekerå–Håstad tradeoff parameter.  Fixes the x/y split and the shot budget s+1.  8.
    m     number of input qubits, ⌈n/2 + n/s⌉.  1280 (toy: 12).  Larger s means fewer input qubits
          but more shots — that is the trade s exists to expose.
    mx,my how m splits between the two input registers.

  THE RESIDUE SYSTEM — why the algorithm computes residues at all
    P     the list of small primes.  Working modulo a 2048-bit N would mean 2048-bit modular
          multiplications; working modulo a 21-bit prime means 21-bit arithmetic.  The answer is
          reassembled from residues at the very end.
          ⚠ |P| ≈ 20806 is a DERIVED ESTIMATE, not a value printed in the paper; our own count at
            the shipped instance is 21640.  Do not quote 20806 as the paper's.
    L     the product of the primes, required ≥ N^m so the residue system can represent the answer.
    ell   bit width of each prime.  21.
    f     accumulator width.  33.  This is the approximation budget: more bits, less error.
    t     the truncation.  The accumulator works modulo N ≫ t rather than modulo N, because the low
          bits of the answer are never needed and carrying them would cost width everywhere.
    trunc the truncated modulus itself, `N ≫ t`, as an arithmetic operand of the accumulator loop.
          (Toy: 733.)  ⚠ This IS a circuit parameter, unlike N.

  THE WINDOWS — every one is a time/space trade, and the trade is the same each time
    Reading `w` qubits as the ADDRESS of a classical table replaces `w` separate arithmetic steps
    with ONE lookup.  A lookup costs about 2^w Toffolis (main.tex:996); the arithmetic it replaces
    costs `w` full-width additions.  So `w` is chosen where those meet — around log2 of the
    register width (main.tex:1032).  main.tex:931-934 states the trade for the dlog loop, and
    main.tex:936-937 adds that a bigger window shrinks the residue system too, so the win compounds.

    w1,W1     dlog-accumulation windows.  W1 = ⌈m/w1⌉ (main.tex:1035).  w1=6, W1=214.
              ⚠ 6 does not divide 1280, so THE LAST WINDOW IS SHORT.  That is normal, not an edge
                case, and the address copy must be truncated to match.
    w3,W3a,W3b exponentiation windows over the dlog and over the running residue.  w3=3.
    w4,W4     accumulator windows over the residue.  w4=5.
    maskBits  width of the accumulator's superposition mask.  ⚠ NOT stated in the paper; it lives
              only in the reference code.  Derivable from S=√ε to ≈26, which is what we use — but
              that is a derivation, and it is labelled as one.

  REGISTER WIDTHS AND POSITIONS
    D     width of the dlog accumulator, ℓ + len m = 32.  Wide enough for the UNREDUCED sum, whose
          value is below m·p.
    cl    the compressed length the dlog is reduced to before exponentiating — the bit length of
          the prime.
    gradBits  width of the phase-gradient register.  The paper leaves this free and gives a
          constraint instead: shot failure ≲ n·π/2^g (main.tex:1613-1615).
          ⚠ Our chosen 24 is NOT justified anywhere in the repo or the paper.  Open question.
    the band bases    assigned by the layout function; `top` is the first wire above everything.
          ★ The gradient sits at wire 0 DELIBERATELY.  Embedding a gadget at base 0 is a zero
            shift, so the kickback adder's classical slots coincide with its own wires and the
            measurement record survives the readout.  Putting the gradient on top silently
            corrupts that record, and no value-level check can see it.
    cb    ⚠ VESTIGIAL.  Declared by most gadgets and threaded through every call, but the only body
          that consumes it is unreachable from the top level.  Nobody has written down what it was
          for.  It should be removed or given a purpose; leaving it is a standing trap because it
          occupies an argument position.

################################################################################
  §3.  THE TOP LEVEL — six statements
################################################################################

  ⚠ GLOBAL PRE, stated once because three separate entries below depend on it and none establishes
  it: THE MACHINE STARTS WITH EVERY QUBIT IN |0⟩.

  ── §3.1  THE EXPONENT HADAMARD BAND ──────────────────────────────────────────
  PURPOSE  Put the exponent register into a uniform superposition so every later stage computes on
           all exponents at once.  This is the interference the whole algorithm exploits.
  PRE      Exponent register all zeros.  POST  Uniform superposition over 2^m states.
  OBLIGE   (1) — (2) H on |0⟩ is |+⟩, and the band is their tensor product.  One arrow only: there
           is no model indirection here.
  ⚠ The exponent band is CONTIGUOUS, unlike the arithmetic registers.

  ── §3.2  THE APPROXIMATE MODULAR EXPONENTIATION ──────────────────────────────
  PURPOSE  Compute the approximate residue into the accumulator.  Detailed in §4.
  PRE      Exponent uniform; accumulator ALL ZEROS; every scratch band zero.
           ⚠ NOT "accumulator scattered" — the scatter is this routine's OWN first instruction.
             (The first draft required the accumulator to be both scattered and zero on entry.)
  POST     Accumulator holds `mask + Ṽ(e)`, entangled with the exponent.
  OBLIGE   (1) the six limbs compute the reference fold;  (2) the fold IS the paper's Ṽ.
           ⚠ ARROW (2) IS NOT SUPPLIED BY ARROW (1), and the mask makes this concrete: the
             reference fold starts the accumulator at ZERO — the mask is a band of Hadamards, which
             a bit-value model reads as the identity.  So no amount of circuit→model work produces
             this POST.  The mask must be threaded separately.

  ── §3.3  MEASURE THE WHOLE ACCUMULATOR ───────────────────────────────────────
  PURPOSE  Collapse the exponent register into a superposition of periodic signals — and throw the
           value away.
  ★ WHY THE WHOLE REGISTER, AND WHY THIS IS THE ALGORITHM'S BIGGEST SAVING (main.tex:437-459).
    The approximation error must not be measured, or period finding fails outright.  Truncating the
    measurement would fix that but leaves the unmeasured part entangled, forcing the modexp to be
    RUN BACKWARDS to clean it up — doubling the dominant cost.  Superposition masking avoids both:
    add a uniform random mask, measure everything, and learn only the sum.  Because the accumulator
    is ONLY EVER ADDED INTO, the mask can be pre-loaded at the start.
    ⇒ THE MODULAR EXPONENTIATION IS NEVER UNCOMPUTED.  That is what the mask buys.
  PRE      Accumulator holds `mask + Ṽ(e)`.
  POST     Accumulator all zeros; the exponent register left supported on the set of exponents
           `e < P` whose approximate value lands within the mask window of the measured total.
           ⚠ The `e < P` conjunct is part of the paper's own definition (main.tex:523, :528) and an
             earlier draft dropped it; without it the surviving set is not the periodic one.
  OBLIGE   the Born rule for this measurement, and that the surviving set is periodic.
  ⚠ This measurement is Z-BASIS on an entangled register and that is CORRECT — see §6.1.

  ── §3.4  PREPARE THE PHASE GRADIENT ──────────────────────────────────────────
  PURPOSE  Build the state that makes the frequency-basis readout possible.  A phase gradient is a
           register whose amplitudes carry evenly-spaced phases; adding a classical constant into
           it kicks that constant back as a PHASE on the controlling qubit.  That is what turns a
           rotation into an addition.
  PRE      Gradient register all zeros.  POST  It holds the g-qubit phase gradient.
  OBLIGE   the prepared state is the gradient — and, separately, that it is an EIGENVECTOR of the
           constant adder (§3.5 depends on this and nothing else supplies it).
  ⚠ CORRECTION.  An earlier draft claimed "gridsynth is invoked exactly once, not per rotation",
    citing the paper.  THE PAPER DOES NOT SAY THAT, and the claim came from one of our own
    comments.  What the paper says: single-qubit Clifford+T sequences are used (main.tex:1648,
    plural, per qubit); the FIRST 11 qubits take 159 T gates in total and further qubits are
    approximated by |+⟩ (main.tex:1659-1661); and the sequences were found by MEET-IN-THE-MIDDLE
    SEARCH, not gridsynth (main.tex:1702).  Our own guard had already retired the numeric form of
    this claim as circular; this file must not reintroduce it.

  ── §3.5-3.6  FREQUENCY-BASIS READOUT OF x AND OF y ───────────────────────────
  PURPOSE  Read each input register in the frequency basis, producing the pair (x', y') that IS the
           shot's return value.
  ★ THE MERGE (main.tex:1598, :1615).  A textbook QFT has quadratically many controlled rotations.
    Deferred measurement lets all the rotations destined for one qubit be SUMMED into a single
    angle, computed classically from the outcomes already in hand — so `n−1` rotations suffice.
  ★ AND EACH ROTATION IS AN ADDITION (main.tex:1600, :1610).  Adding a classical constant into the
    gradient register, controlled by a qubit, phases that qubit by the constant over 2^g.  So the
    rotations are ordinary reversible arithmetic, not synthesised gates.
  ★ ⚠ WHY THAT WORKS AT ALL — THE POINT THE FIRST DRAFT OMITTED.  A controlled addition is phase
    kickback ONLY because the gradient state is an EIGENVECTOR of the adder.  With any other state
    in that register the "controlled addition" is not a rotation at all; it entangles.  This is an
    obligation, not a remark.
  PRE      the register carries the post-collapse periodic superposition; gradient prepared.
  POST     for each qubit, a recorded outcome bit, such that the recorded word IS the frequency-
           basis sample of that register — and THE GRADIENT IS LEFT AS IT WAS FOUND, so the second
           readout can reuse it.
           ⚠ An earlier draft's POST was "a classical outcome per qubit", which is true of any
             circuit that measures each qubit once and therefore specifies nothing.
  OBLIGE   (1) the emitted rotations implement the merged QFT;  (2) the merged QFT is the frequency
           transform.  Plus the gradient-restoration property, which the code achieves by loading
           the constant, adding, and unloading with the same self-inverse load.
  ⚠ MODELLING LIMIT, stated not hidden: the constant is chosen at run time from the measurement
    record, which our static tables cannot express.  The COST is exact; the ADAPTIVITY is
    represented by a table read.

################################################################################
  §4.  THE APPROXIMATE MODEXP ROUTINE — five statements, not two
################################################################################

  ── §4.1  THE ACCUMULATOR SCATTER ─────────────────────────────────────────────
  PURPOSE  Two jobs in one band of Hadamards.  It is the uniform mask that hides the approximation
           error from §3.3's measurement, and it is what makes the whole modexp one-way.
  PRE      Accumulator all zeros.  POST  low value wires hold a uniform superposition over a
           power-of-two range.
  ⚠ The accumulator is f+1 qubits, not f.  The extra top qubit is the UNDERFLOW DETECTOR (§6.2).

  ── §4.2  THE LOOP OVER PRIMES ────────────────────────────────────────────────
  PURPOSE  For each prime, produce that prime's residue and fold its contribution into the answer.
  ★ INVARIANT (a loop invariant must mention EVERY register the loop carries, not just the obvious
    one — an earlier draft named only the accumulator, which made it unfalsifiable by any dlog
    defect):  after iteration i,
       · the accumulator holds mask + the partial dot product over primes 0..i;
       · the dlog register holds THIS prime's uncompressed dlog (it is allocated once, outside the
         loop, and carries across iterations — that is why §5.1 offsets rather than computes, and
         why §5.6 must undo the compression);
       · the residue and helper registers are back to zero;
       · every phase debt incurred so far is either paid or recorded in a named vent.

  ── §4.3  ONE MORE OFFSET PASS ────────────────────────────────────────────────
  PURPOSE  After the last prime the dlog register still holds that prime's dlog.  One more offset
           pass — against a difference table with no successor — drives it back to ZERO.
  ⚠ THIS IS WHAT MAKES §5.1's "OFFSET" STORY SOUND.  An earlier draft stated the premise (that each
    pass offsets from the previous prime) and omitted this discharge.

  ── §4.4  CLEAR THE DLOG REGISTER ─────────────────────────────────────────────
  PURPOSE  Deallocate the dlog register by measuring it in the Z basis.
  ★ THIS IS AN ASSERTION, NOT A COMPUTATION.  §4.3 has driven the register to zero, so it is in a
    product state with everything else and there is nothing to collapse.  Z is the faithful reading
    (§6.1 case ii).  ⚠ IF §4.3 DID NOT ACTUALLY ZERO IT, this instruction would measure a register
    still entangled with the exponent and destroy the computation — silently, since no value-level
    check would notice.  §4.3's POST is therefore the most load-bearing unstated obligation in the
    original draft.
  OBLIGE   the dlog register is exactly zero here.

  ── §4.5  THE CLOSING PHASE PAYOFF ────────────────────────────────────────────
  PURPOSE  Pay, in one band, ALL of the phase debt that every dlog-window lookup deferred across
           every prime.  The debts were accumulated into a shared vent table precisely so they
           could be settled once instead of per lookup (main.tex:1305-1310).
  OBLIGE   the payment cancels exactly the accumulated debt — no more, no less.

################################################################################
  §5.  THE SIX PER-PRIME LIMBS
################################################################################

  ★ WHY THIS SHAPE.  Limbs 1-3 exist ONLY to produce, for this prime, one small integer: the
    residue.  Limb 4 is the ONLY place the answer is built.  Limbs 5-6 give the scratch back so the
    next prime can reuse it.

  ── §5.1  DISCRETE-LOG ACCUMULATION ───────────────────────────────────────────
  PURPOSE  Move the dlog register from the PREVIOUS prime's discrete log to THIS prime's.
  ★ WHY A DISCRETE LOG AT ALL (main.tex:879, optimization 1).  Computing a residue directly means m
    controlled modular MULTIPLICATIONS.  But each prime is small, so a generator exists and the
    discrete log of each multiplier can be precomputed CLASSICALLY.  In the exponent, multiplying
    becomes ADDING.  The dlog register is where "multiply by M_k" has become "add D_{p,k}".
  ★ WHY OFFSET RATHER THAN COMPUTE (main.tex:947-958, optimization 3).  Uncomputing the previous
    prime's dlog and computing this one's are driven by THE SAME exponent controls, so they merge:
    add the DIFFERENCE table.  One pass costs what the uncompute alone would have.
  ★ WHY WINDOWED (main.tex:931-934, optimization 2).  See §2's window trade.
  ★ WHY THE ADDRESS IS COPIED, NOT MOVED.  The exponent carries the superposition the algorithm
    depends on and must be left untouched, so window bits are copied into scratch and copied back.
    Copying is free of Toffolis because these bits act as classical-basis controls of a lookup.
  PRE      exponent uniform and read-only; dlog holds the previous prime's value (zero at the
           first); address, power-product and addend bands clean.
  POST     dlog holds this prime's `Σ_k D_{p,k}·e_k`; all scratch back to zero; each lookup's
           release debt recorded in the shared vent.
  OBLIGE   (1) circuit computes the windowed sum;  (2) the windowed sum is the dlog.
  ★ WINDOW-LOOP INVARIANT: after window j, the dlog holds the contribution of exponent bits below
    j·w1, and the address scratch is clean.
  ⚠ The last window is SHORT whenever w1 does not divide m, and the address copy is truncated to
    match.  A configuration where the windows tile exactly cannot exercise this.

  ── §5.2  COMPRESSION ─────────────────────────────────────────────────────────
  PURPOSE  Reduce the dlog modulo p−1 before exponentiating.
  ★ WHY IT IS SOUND, AND WHY IT PAYS (main.tex:922).  The generator has known order p−1, so raising
    to `S` and to `S mod (p−1)` give the same result.  The exponentiation loop is quadratic in its
    register width, so shrinking the exponent from `ℓ + len m` bits to `ℓ` bits pays many times.
  ★ HOW LONG DIVISION LOOKS AS A CIRCUIT.  Classically you compare then conditionally subtract.
    Quantumly a comparator costs an extra addition AND somewhere to put its answer.  So do it the
    other way: SUBTRACT UNCONDITIONALLY, THEN REPAIR.  Give the register one spare wire on top;
    subtract the shifted modulus; if the value was too small the subtraction underflows and the
    spare wire flips; adding the modulus back to the wires BELOW it restores the original exactly.
    ★ THE BORROW IS THE COMPARISON.  No comparator is ever built.
  ⚠ WHY THE TWO WIDTHS DIFFER.  The spare wire must be INSIDE the subtraction, so the borrow lands
    on it, and OUTSIDE the add-back, so the add-back does not disturb the quotient bit just
    deposited.  That is the whole reason one is n+1 wires and the other n.
  PRE      dlog holds the unreduced sum.  POST  dlog holds it reduced mod p−1, in cl bits.
  OBLIGE   (1) circuit computes the reduction;  (2) reducing mod p−1 preserves the power.

  ── §5.3  MODULAR EXPONENTIATION ──────────────────────────────────────────────
  PURPOSE  Raise the generator to the compressed dlog, modulo this prime, giving the residue.
  ★ WHY TWO REGISTERS THAT SWAP.  A partial product cannot be updated in place: the new value is
    computed into a fresh register while the old one is still needed as input.  So the loop
    ping-pongs between a current and a helper register and SWAPS them each round, which costs
    nothing because a swap of register ROLES is just a relabelling of which base the next round
    reads.  The helper is zero at the start of every round.
  ⚠ Each register is ℓ+1 qubits — the extra wire is the underflow detector again, not padding.
  PRE      dlog holds the compressed exponent; the running register holds the round's partial
           product; helper zero.
  POST     the residue register holds `g^dlog mod p`; helper zero; debts vented or pushed.
  OBLIGE   (1) circuit computes the windowed exponentiation;  (2) that is the residue.
  ★ TWO-LEVEL LOOP INVARIANT: after (dlog-window j, residue-window k) the running register holds
    the partial product for exponent bits below j·w3, the helper is zero, and the pushed wrap-bit
    record for this (j,k) is exactly the one the uncompute will pop.

  ── §5.4  THE ACCUMULATION — WHERE THE ANSWER IS BUILT ────────────────────────
  PURPOSE  Add this prime's contribution to the running approximate answer.
  ★ THE CRT PICTURE (main.tex:264-268, :389, :396).  For each prime there is a magic constant that
    is 1 modulo that prime and 0 modulo every other one.  Multiply each residue by its constant,
    sum, and you recover the number — that is the Chinese Remainder Theorem, run backwards.  The
    paper pre-shifts and pre-truncates those constants per BIT of the residue, so the whole
    reassembly becomes a dot product between residue BITS and a classical table.
    ⚠ THE TABLE IS DOUBLY INDEXED — by prime AND by bit.  A table indexed only by bit computes
      |P| copies of one prime's contribution, which is not the CRT sum.
  ★ THE FOUR STATEMENTS PER WINDOW, AND WHAT EACH BUYS (main.tex:972-978, optimization 5).
    A modular addition is turned into a SUBTRACTION so the wrap is detectable: subtract the
    complement table entry; the top wire flips exactly on underflow; add the modulus back under
    that wire; then uncompute the wire by measurement, which needs a phase correction half the
    time.  That decomposes the paper's "2.5 additions and 1.5 lookups per window" exactly:
    two additions for subtract and add-back, half an addition for the conditional comparison, one
    lookup for the table, half a lookup for the conditional second table.
    ★ The gated add-back is a two-entry lookup on one address qubit, which the paper does not count
      as a lookup at all (main.tex:1312-1316) — it is a layer of lattice surgery.
  PRE      residue register holds this prime's residue; accumulator holds mask + partial sum.
  POST     accumulator holds mask + partial sum including this prime, modulo the truncated modulus.
  OBLIGE   (1) circuit computes the windowed dot product;  (2) the dot product is the CRT sum.
  ⚠ ARROW (2) IS BLOCKED ON OUR SIDE: our specification-side readout sums a term that ignores the
    prime index, so it computes |P| copies of one prime's contribution.  The frozen program is
    correct here; the SPECIFICATION is wrong, and the defect is proved and gated in the build.
  ★ THE CONDITIONAL COMPARISON IS A PHASE, NOT A VALUE (main.tex:1298).  It changes no bit — which
    is exactly why no value-level check can tell whether it is right, and why phase obligations
    need gate-level oracles.

  ── §5.5  UNDO THE EXPONENTIATION ─────────────────────────────────────────────
  PURPOSE  Return the residue and helper registers to zero for the next prime, AND settle the phase
           debts the exponentiation deferred.
  ★ WHY AN UNCOMPUTE NEEDS A DIFFERENT TABLE.  It is not the forward circuit reversed gate by gate;
    it is a forward circuit against the complementary table, which is cheaper and is what makes the
    merge below possible.
  ★ TWO PASSES, AND WHY THE SECOND ONE'S GUARD IS AN XOR.  The first pass corrects on its own
    measured wrap bit.  The second pass corrects on the XOR of its own wrap bit with the one the
    FORWARD loop recorded and pushed.  That XOR IS optimization 5's merge: the forward loop paid
    nothing, and because the correction is self-inverse, one application under the combined
    condition settles both.  ⇒ DROPPING THE XOR DOES NOT WEAKEN A GUARD; IT DROPS THE FORWARD
    LOOP'S ENTIRE DEFERRED DEBT.
  PRE      residue holds the value, already consumed by §5.4.
  POST     residue and helper zero; every deferred phase of this prime paid exactly once.

  ── §5.6  UNDO THE COMPRESSION ────────────────────────────────────────────────
  PURPOSE  Restore the dlog register to its uncompressed form, because it is allocated ONCE and
           carries across the whole prime loop — the next prime's offset pass expects the
           uncompressed value.
  PRE      dlog holds the reduced value.  POST  dlog holds the unreduced value.
  OBLIGE   (1) the circuit inverts the compression;  (2) that restores the invariant §4.2 needs.
  ⚠ This is NOT the compression's steps run in reverse order — that was an earlier error in this
    codebase.  The step bodies differ.

################################################################################
  §6.  THE VOCABULARY — the ideas the limbs are built from
################################################################################

  ── §6.1  ⚠ WHEN TO MEASURE IN WHICH BASIS — the rule, corrected ──────────────
  An earlier draft of this file said "a Z-basis measurement of an entangled register collapses the
  data and is fatal".  THAT RULE IS WRONG, and this program is its own counterexample: the
  frequency-basis readout is Z-basis on a register entangled with everything, and collapsing it is
  the answer.

  ★ ENTANGLEMENT IS NOT THE DISCRIMINATOR.  TIME IS.

      Measure in the X basis exactly when a LATER instruction still needs the coherence of a
      register whose value this measurement would reveal.  Otherwise Z is right.

  Three cases, and the program contains all three:

    (i) UNCOMPUTATION BY MEASUREMENT — X basis, and the debt must be paid.
        The register holds a nontrivial function of data still in superposition (a lookup output, a
        wrap flag, a stale partial product) and the circuit continues.  Z would reveal the value,
        hence the address, hence collapse the exponent.  X reveals nothing about the value; the
        residue is a PHASE, which must be recorded and later paid — the paper requires all
        registers AND kickback phases uncomputed before finishing (main.tex:1293).
        ⚠ X-basis is NOT a free default; it trades a value-collapse for a phase debt.

    (ii) DEALLOCATING AN ASSERTED-ZERO REGISTER — Z basis, and X would be wrong.
        Reversible arithmetic has already driven the register to zero, so it is in a product state
        with the rest of the machine and there is nothing to collapse.  Z is the faithful reading.
        §4.4 is this case — and it is only sound because §4.3 really does zero the register.

    (iii) THE FINAL READOUT — Z basis, and collapse is the POINT.
        §3.3 and §3.5-3.6.  Nothing later needs the coherence being destroyed.

  ★ Note that `H` followed by a Z-basis measure IS an X-basis measurement — so the frequency-basis
    readout and the release discipline are THE SAME PRIMITIVE used for different purposes, not two
    unrelated topics.

  ── §6.2  MODULAR ARITHMETIC WITHOUT COMPARATORS ──────────────────────────────
  Adding modulo p normally needs a comparison to know whether to reduce.  Instead: SUBTRACT, and
  let the underflow tell you.  Give the register one wire above its value; subtracting a number
  bigger than the value flips that wire; add the modulus back under its control.  The wrap wire is
  then uncomputed by measurement, needing a phase correction about half the time — and that
  correction is what optimization 5 defers and merges.  Every "+1 wire" in this program is this
  wire.  ★ A gated add-back is a two-entry lookup, which the paper does not count as a lookup.

  ── §6.3  TABLE LOOKUP, AND WHY IT COSTS WHAT IT COSTS ────────────────────────
  A lookup reads an address register and XORs the addressed table row into an output register.
  Built as a tree of controlled operations it costs about 2^(address width) Toffolis
  (main.tex:996).  That is why window widths sit near log2 of the register width: the lookup's
  exponential cost and the arithmetic it replaces cross there.

  ── §6.4  ⚠ THE VENT — the subtlest idea in the program ───────────────────────
  When a lookup's output is released by X-basis measurement, the outcomes leave behind a PHASE that
  depends on the address that was read.  Those phases are XOR-linear in the measurement outcomes,
  which is exactly what makes them batchable: many deferred corrections can be summed and paid by
  ONE later operation.  "Venting into" a table means recording a lookup's debt there; a "phaseup"
  is the operation that later pays it (main.tex:1305-1310).  When the same address is read during
  both a computation and its uncomputation, the two debts are merged instead of paid twice
  (main.tex:1308-1310).
  ★ THE GLOBAL INVARIANT THIS CREATES — and it is a proof obligation, not a remark:
        EVERY DEFERRED PHASE IS PAID EXACTLY ONCE.
    Paying twice is as wrong as never paying, and neither is visible to any value-level check.
    Debts are incurred at every lookup release (§5.1, §5.3, §5.4, §5.5) and discharged at the
    per-step vents, the per-prime correction in §5.5, and the closing band in §4.5.

  ── §6.5  ADDRESSES ARE COPIED, NEVER MOVED ───────────────────────────────────
  Every address copy in this program is mirrored by an uncopy.  The source is live data that must
  survive; the scratch must be clean for the next iteration.  The copy is Toffoli-free because the
  bits are being used as classical-basis controls.

################################################################################
  §7.  THE ADDER INTERNALS — Gidney's measured ripple-carry adder
################################################################################

  A ripple-carry adder computes each output bit from two input bits and a carry, and passes a new
  carry along.  Computing a carry is an AND, which on a quantum computer needs a Toffoli and a
  temporary ancilla to hold the result.  A naive adder would then have to UNDO every one of those
  ANDs, doubling the Toffoli count.

  ★ THE KEY IDEA.  You do not have to undo an AND ancilla with a Toffoli.  You can MEASURE it in
    the X basis: the measurement costs no Toffoli, and the only residue is a known phase error that
    a classically-controlled Clifford repairs.  So the reverse sweep is nearly free, and the adder
    costs about n Toffolis instead of 2n.  This is why the forward and reverse sweeps are separate
    gadgets and why the reverse one is named for measurement rather than for arithmetic.

  ★ WHY THE STRIDE-3 FRAME.  Each value bit needs a neighbour for the number being added and a
    neighbour for the carry ancilla it will consume.  Reserving both next to the value bit keeps
    every adder step LOCAL, which is what makes the layout implementable in lattice surgery.

  The family: a copy cascade for addresses; a first/interior/last carry cell trio; a forward
  propagation sweep; a final fix-up cascade; and the measured reverse sweep with its own
  first/interior/last cells.  ⚠ "No carry" in a gadget name means the carry OUT is discarded, which
  is exactly right when the arithmetic is modulo a power of two.

################################################################################
  §8.  WHAT A PROOF OF AN ENTRY MUST DO
################################################################################

  (a) ITS SUBJECT MUST BE THE FULLY INLINED PROGRAM.  ⚠ Saying "expanded" is not enough: expansion
      with zero fuel is the identity, so an unexpanded call satisfies that phrasing while denoting
      nothing — the bit-value semantics sends an uninlined call to the identity.  The property
      required is that the term CONTAINS NO CALLS.  ⚠ And note the program's shipped inliner is the
      one that EVALUATES arguments in the caller's environment, not the one that substitutes them
      textually; all of the program's own checks use the former.  A proof about the other one is
      about a different term.
  (b) IT MUST STATE THE POST AS WRITTEN — not the model equation.  A model equation is arrow (1)
      only, and arrow (1) alone says nothing about Shor's algorithm.
  (c) IT MUST BE INSTANTIABLE AT A SHIPPED CONFIGURATION, not only at a hypothetical one.
  (d) IT MUST COME WITH AN ATTRIBUTABLE CONTROL: something that FAILS before the property holds and
      PASSES after, and that fails FOR THIS REASON rather than for an unrelated one.
  (e) FOR ANY PHASE-ONLY PROPERTY the control must be on the EMITTED GATES — how many, on which
      wires, under which classical controls.  Value-level agreement is not evidence about phases;
      this codebase has twice certified an exact identity that changed nothing.

################################################################################
  §9.  THE LEDGER — two arrows per limb, graded separately
################################################################################

  Legend: ✅ closed at the frozen program · 🟡 exists elsewhere, needs transport · ⬜ nothing
          ⚠ blocked · (v) vacuity risk

  TOP LEVEL                                     arrow(1) circuit→model   arrow(2) model→purpose
    §3.1  exponent superposition                     —  (no model)            ⬜
    §3.2  modexp routine POST                        ⬜                       ⬜  ⚠ mask absent
    §3.3  Born rule + periodic surviving set         ⬜                       ⬜
    §3.4  gradient prepared / is an eigenvector      ⬜                       ⬜
    §3.5  readout is the frequency transform         ⬜                       ⬜
    §3.6  gradient restored between readouts         ⬜                       ⬜
    §0    per-shot deviance ≤ 2√ε                    —                        ⬜  ⚠ paper defect

  THE MODEXP ROUTINE
    §4.1  scatter gives the uniform mask             ⬜                       ⬜
    §4.2  prime-loop invariant (all four registers)  🟡 conditional           ⬜
    §4.3  final offset zeroes the dlog               ⬜                       ⬜
    §4.4  dlog is zero at the clear                  ⬜                       ⬜  ★ load-bearing
    §4.5  closing payoff settles exactly the debt    ⬜                       ⬜

  THE SIX LIMBS
    §5.1  dlog accumulation                          ⬜  ⚠ see below          ⬜
    §5.2  compression                                🟡 LIVE at smallD*       ✅ closed†
    §5.3  exponentiation                             ⬜                       ⬜
    §5.4  accumulation                               ⬜                       ⚠ BLOCKED (see §5.4)
    §5.5  uncompute + phases paid once               ⬜                       ⬜
    §5.6  uncompression                              ⬜                       ⬜
    the six compose to the reference fold            (v) ⚠ inhabited only at zero primes

  CROSS-CUTTING
    the phase ledger: every debt paid exactly once   ⬜  ★ nothing tracks this globally today
    named coherence across the loops                 ⬜  (the pair rail's factor is existential)
    a value-carrying feed-forward semantics          ⬜  ★ THE BLOCKER — see below
    the five deviation bounds                        (v) ⚠ ASSUMED everywhere, at every object
    Ekerå-2023 Thm 1                                 assumed (permitted)

    * ⚠⚠ CORRECTED, AND THE OLD WORDING UNDERSTATED IT.  This entry read: *"§5.2's arrow (1) is
      proved at the frozen syntax but its hypotheses are not dischargeable at either shipped
      configuration, so it does not yet compose."*  "Not dischargeable" reads as unfinished work.
      The truth is worse and is now machine-checked in `Audit/Gidney2025/CompressionShippedGap.lean`:

        THE HYPOTHESES ARE UNSATISFIABLE AT BOTH SHIPPED CONFIGURATIONS, SO THE THEOREM IS VACUOUS
        THERE.

      `gLoop2_least_residue_at_shipped_args` — and its consumers `MainTheorem.
      shipped_circuit_computes_the_model` and `EndToEndSemantics.gLoop2_limb_value`, the latter
      advertised as *"M2a — THE `gLoop2` LIMB'S VALUE ARROW, DISCHARGED"* — carry BOTH
      `hmm : 0 < mm` and `hm0 : (GExpr.var "modulus").eval env = mm`.  An unbound `.var` evaluates
      to `0` (`GateLang.lean:57`), and NEITHER `smallD` (`Gidney2025Direct.lean:1698`) NOR `rsaD`
      (`:1812`) NOR `layoutD` (`:1650`) binds `"modulus"`.  So `hm0` forces `mm = 0` and contradicts
      `hmm`.  ⇒ §8(c) — "instantiable at a shipped configuration" — is FAILED, not merely pending.

      ⚠ AND THE DEFECT WAS INTRODUCED BY A REPAIR.  `Loop2/StepAtBinder.lean` §7 records a DIFFERENT
      obstruction (the array index `idx "Pm1" i` is invisible to the `applyNat` sub-rail) and says
      its repair (2) "IS NOW BUILT".  It is, and it works — but routing the shipped argument through
      a `var "modulus"` waypoint bought `ArrEnv`-freedom at the price of an environment binding no
      shipped environment supplies.  Nothing in the tree recorded that until now.

      ★★ **AND THE REPAIR IS NOW BUILT** — `Loop2/LitCallSite.lean`.  The chain needed the modulus
      argument to be `ArrEnv`-FREE; `GExpr.lit mm` is `ArrEnv`-free too, with
      `(GExpr.lit mm).eval env = mm` true by `rfl` at EVERY environment, `AvoidsVar` at every binder,
      and `arrSyms = []`.  So `StepAtBinder` §§1–6 re-run at it and `hm0`/`hmod` DISAPPEAR from the
      statement.  The `var "modulus"` waypoint was a free choice, not a forced one.

      ⇒ `gLoop2_least_residue_at_smallD` is the shipped call (`idx "Pm1" 0` and all) at
      `env := smallD`, `aenv := arrsD`, `D = 20`, `cl = 16`, `mm = 35596`, with **no hypothesis that
      is unsatisfiable there**; `hypotheses_jointly_satisfied_at_smallD` discharges the set.  The
      control `var_waypoint_has_no_instance_at_smallD` shows the OLD bridge hypothesis `hmod` has no
      instance at the same environment — so the repair is attributable, and it is a NEW fact:
      `hm0` and `hmod` are independently unsatisfiable at `smallD`.

      ⚠ **WHAT IS STILL OWED, AND IT IS NOT A FORMALITY.**  One hypothesis survives and is not an
      environment fact: `hs0 : BandInv d D cl 0 s x0` — the claim that the dlog band ENTERS holding
      `x0`.  That is `gLoop1`'s postcondition, i.e. **§5.1 arrow (1), which is OPEN**.
      `bandWitness_satisfies` exhibits a state satisfying it (making the theorem non-vacuous, and
      `gLoop2_least_residue_at_smallD_unconditional` instantiates there), but a constructed witness
      is NOT the state `gLoop1` leaves.  Those are different claims.  ⇒ §5.2 arrow (1) is LIVE at a
      shipped configuration and COMPOSES only once §5.1 arrow (1) supplies the entry band.

      ⚠ The two consumers — `MainTheorem.shipped_circuit_computes_the_model` and
      `EndToEndSemantics.gLoop2_limb_value` — still quote the VACUOUS `var "modulus"` arrow.
      Repointing them at the `lit` form is a strict strengthening and is the obvious next step.

    † §5.2's arrow (2) is CLOSED, and it never needed the circuit plumbing: `pow_eq_of_modEq_sub_one`
      consumes the compression's OWN conclusion (`pyLoop2_correct`'s congruence conjunct) and
      `RealModexpAssembly.dlog_fermat_collapse`, giving `g^C ≡ g^S [MOD p]` at the program's own
      modulus `pAt i - 1`.  Primality comes from the spec record, coprimality from `gpAt_bounds`, so
      no number-theoretic hypothesis survives.  Three controls refute the three ways to get it wrong,
      the sharpest being that the modulus must be `p-1` and NOT `p` — main.tex:922's actual claim.
      ⚠ Arrow (2) is BLIND to the historical `Pm1`-unbound (modulus `0`) defect: at modulus 0 the
      compression is the identity and `g^C = g^S` holds trivially.  That one is arrow (1)'s job.

  ★★ THE ONE BLOCKER EVERYTHING ELSE SITS ON.  Four of the six limbs — accumulation, exponentiation,
  the answer, and the uncompute — ACQUIRE SUPERPOSITION.  The bit-value semantics is blind to that
  by construction, so NO value theorem is admissible for any of them, and this is machine-checked,
  not a matter of effort.  Every row above them funnels through the same missing object.
  ⇒ THE REMAINING WORK IS NOT ARITHMETIC.  It is building a semantics that carries phase through
    measurement, feed-forward and calls.  Until that exists, arrow (1) for those four limbs cannot
    even be STATED, and the ledger's other rows are downstream of it.

  ⚠ AND THE STANDING GAP IN THE SPEC COLUMN: the arithmetic instance record has 39 fields and NOT
  ONE names a circuit, so no field of it can be falsified by editing the program.

################################################################################
  §11.  ⚠⚠ THE DENSITY COLUMN NO LONGER COVERS THE PER-PRIME BODY  (2026-08-13)
################################################################################

  §9's "🟡 exists elsewhere, needs transport" for the channel column was true when written.  It is
  no longer, and the reason is worth more than the row.

  WHAT HAPPENED.  The `gidneyCompare` Z-basis release repair added `gidneyModAddBackRec` as limb 6
  of `gLoop3Step` (`Gidney2025Direct.lean:943`).  Its tail is

      H q  ⨾  Circ.measure q rslot  ⨾  Circ.cif rslot (Circ.X q)        with `rslot ≠ q`

  — an X-basis release that KEEPS its outcome, because `gUnloop3Step`'s XOR guard reads it (`:1115`).
  That XOR *is* the paper's fifth optimization, so the record is load-bearing.

  ★ WHY `dFrag` REFUSES IT.  `Circ.toBaseCom` DISCARDS the `measure` slot
  (`GateLangLower.lean:78`) and lowers `cif c` to a measurement of the *quantum wire* `c` (`:80-83`).
  So at `rslot ≠ q` the reset is conditioned on an unrelated qubit and the wire is not released.
  `dFrag` is right to refuse: on THAT lowering the cell is genuinely mis-modelled.

  ⚠⚠ **A RETRACTED OVERCLAIM, LEFT IN PLACE AS A WARNING.**  An earlier draft of this section
  concluded from the above that the cell is *unrepresentable* — "neither form satisfies both rails",
  "the obstruction is in the LANGUAGE".  **That was FALSE**, and the error is instructive:

    (1) it treated "the target I happened to use has no classical memory" as "no target can";
    (2) it computed a rank by MARGINALISING OVER THE RECORD — which this program never discards,
        since `gUnloop3Step` reads slot `rslot` to form the XOR guard.  Throwing the record away and
        then observing that the result is mixed is an error of the reader, not of the circuit.

  ★★ THE STATE, FROM FIRST PRINCIPLES.  The machine holds a CLASSICAL RECORD (slot → bit, written by
  `measure`, read by `cif`, never erased, never superposed) and a QUANTUM REGISTER.  The honest state
  is the CORRELATION between them — a classical–quantum state: for each record `r`, a subnormalised
  quantum state `σ(r)`, with no coherence BETWEEN records and full coherence WITHIN each.  Then
    · unitary `U`   : `σ'(r) = U σ(r) U†` on every branch;
    · `measure q c` : each branch splits, `σ'(r[c↦b]) = P_b^(q) σ(r)`;
    · `cif c body`  : apply `body` only where `r(c) = 1`.

  Run the disputed cell on a basis input `f` and it is completely ordinary:

      branch m=0 : record `s↦0`, state `(1/√2)·|f with q:=0⟩`
      branch m=1 : record `s↦1`, state `(1/√2)·(−1)^(f q)·|f with q:=0⟩`

  Wire `q` is released to `|0⟩` in BOTH branches; EACH BRANCH IS PURE; they differ by a KNOWN SIGN
  `(−1)^(f q)` on the branch the record marks.  ⇒ **That sign IS the deferred phase debt, and the
  record is the receipt.**  This is measurement-based uncomputation exactly as the paper describes
  it, and it is why the vent exists at all.

  ⇒ There is no language gap.  What was missing was a USE of the right rail:
  `CircBaseComFF.toBaseComFF`, whose `.measure q c` writes and whose `.cif c` reads the SAME index
  `recBase + c.eval`, together with its record-indexed assertion language
  `RecPred := (Nat → Bool) → DensityMat dim → Prop`, `HTripleRec` and `BranchOnRecord` — all of
  which already existed while the overclaim above was being written.

  WHAT WAS RETRACTED (all machine-checked as FALSE, not merely unproved):
    `gLoop3StepOn_dFrag/_dSafe/_channel`, `gUnloop3StepOn_*`, `gLoop3On_*`, `gUnloop3On_*`,
    `gOnePrimeOn_dFrag/_dSafe/_channel`, `gOnePrimeOn_pair_channel`, `gApproxModexpOn_superposition`.
  ⇒ Two of the four pieces the handoff lists as reusable — the ∀-layout channel for the per-prime
    body, and the top-level superposition lemma — are GONE until the FF rail lands.

  ★ WHAT SURVIVES, and it is the reusable half: every OTHER limb's ∀-layout lemma, every `_factors`
  assembly (so the split re-closes the moment limb 6 has a rail), and — new — the shipped tail
  splits as `tailPrimeLoop ⨾ tailAfterPrimes` by `rfl`, with `dFrag tailAfterPrimes = true` and
  `dFrag tailPrimeLoop = false`.  The loss is LOCALISED and attributable to one construct.

  ⚠⚠ A NEW VACUITY CLASS THIS CREATED, recorded because it is easy to walk into.  `dSafe`'s
  catch-all is `False` on a bare `.H`/`.measure`, so `dSafe` is now UNSATISFIABLE on those gadgets —
  which makes every `dSafe X → P X` about them VACUOUSLY provable.  Several such theorems could have
  been "kept compiling" that way; they were retracted instead.  Related: a negative control that
  fires at EVERY width attributes nothing, so `dSafe`-refusal controls that used to pin an exact
  width no longer pin anything.

  ★★★★★★ **AND THE RETRACTION IS NOW REVERSED AT THE STEP LEVEL** (`RecordFragment.lean`,
  `RecordedStepFragment.lean`).  The record-aware column exists:

    · `dSemR` — the carrier, generalised from `dSem`'s POINT map to a weighted list
      `RDist := List (ℝ × (Nat → Bool))`.  ⚠ THAT is why the limbs left: a recorded release BRANCHES,
      and a point map cannot hold two weighted labels.  It was never the physics.
    · `dFragR` / `dSafeR` / `dFragR_channel_dSemR` — the guard, the wire conditions, and the
      soundness theorem on `toBaseComFF`, covering 14 of 18 `Circ` arms (the other four `dFragR`
      REFUSES, so nothing is vacuous on them).
    · TWO recognisers, proved pairwise DISJOINT ∀ `c`: `isMxAtS` (bare reset) and `isMxRzAtS`
      (phase fixup, gated on `dPhase P`).  Both compare the measure slot, the cif slot AND the reset
      wire — the earlier `isMxAt` was a shape probe that compared none of them.
    · **`gLoop3StepOn_dFragR` and `gUnloop3StepOn_dFragR`, ∀ ARGUMENT EXPRESSIONS.**

  ★ THE BRIDGE THAT MADE IT CHEAP: `dFrag_le_dFragR : ∀ c, dFrag c = true → dFragR c = true`, with NO
  side condition — so every ∀-layout `_dFrag` lemma the adapter already had transfers for free, and
  only the two refused constructs needed new work.

  ⚠ **WHAT IS STILL OWED, so this is not read as more than it is.**  `dFragR` is the GUARD; the
  channel also needs `dSafeR` AT THE REAL LAYOUT, which is NOT proved and cannot be transferred —
  `dSafe` has no record band, so there is no `dSafe → dSafeR`.  Four obligations, two of them new:
  the record wire must exist (`recBase + c < dim`), `cif` bounds `recBase + c` not `off + c`, each
  release needs `off + q ≠ recBase + s`, and each PHASE-FIXUP release additionally needs
  `pSafe dim off P`.  ⇒ the limbs are back INSIDE the fragment; the channel instance still needs the
  wire column built.

  ⚠ AND EVERYTHING HERE IS DIAGONAL.  `pureOf → rMass` throughout, and the fixup is absorbed exactly
  because `ffPhase_channel_id` fixes `pureOf`.  The NAMED sign of the two branches
  (`RecordedRelease.mxAt_named_sign`, an explicit `if f j then -1 else 1` — the project's standing
  "coherence factor is EXISTENTIAL" blocker, closed for this cell) lives at the VECTOR level and is
  invisible to every theorem in the fragment.  So `gOnePrimeOn_pair_channel` needs an OFF-DIAGONAL
  analogue of `rMass`; whether that is the only remaining gap there is NOT established.
-/
import FormalRV.Shor.Program.Gidney2025Direct

namespace FormalRV.Shor.Program.Gidney2025Backbone

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct

/-! ## §10. MACHINE-CHECKED ANCHORS

Prose rots.  These pin the structural facts the prose above depends on, so a change to the program
breaks THIS FILE and not only a downstream proof. -/

/-- §5's claim that the per-prime body has exactly these six limbs, in this order. -/
def limbNames : List String :=
  ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"]

/-- §3.1's claim that the program opens with the exponent Hadamard band. -/
def opensWithHadamardBand : Bool :=
  match gShor with
  | Circ.seq (Circ.forRange _ _ _ (Circ.H _)) _ => true
  | _ => false

#guard opensWithHadamardBand

-- ⚠ …and the check DISCRIMINATES: a program not opening with a Hadamard band fails it.
#guard !(match (Circ.skip : Circ) with
         | Circ.seq (Circ.forRange _ _ _ (Circ.H _)) _ => true
         | _ => false)

/-- §1.2's claim that the exponent band is CONTIGUOUS, not stride-3: the opening band writes
    `expBase + b` for consecutive `b`.  ⚠ An earlier draft asserted stride-3 universally. -/
def exponentBandIsContiguous : Bool :=
  match gShor with
  | Circ.seq (Circ.forRange _ _ _ (Circ.H (GExpr.add (GExpr.var "expBase") (GExpr.var _)))) _ => true
  | _ => false

#guard exponentBandIsContiguous

end FormalRV.Shor.Program.Gidney2025Backbone
