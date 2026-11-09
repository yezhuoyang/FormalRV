# Source records: a read waits for the write before it

[Documentation guide](../README.md) · [Record readiness (fix R)](VM_RECORD_READINESS.md) · [Frame table and factory supply](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md) · issue #37

Status: **candidate v12 on the branch `closure/vm-source-order-v2` (`resource_vm.ml` sha1 `3e1d8ee4…`; v11 was `c5b941ba…`, v10 `19bfa1e3…`, v9 `2fc9112c…`, v8 `c231f0a0…`, v7 `8d1fa972…`, v6 `f84a6761…`, v5 `ebc1707b…`, v4 `7fca6773…`, v3 `2844248c…`, v2 `6f6151d0…`, the first candidate `2657a0fd…`), waiting for an independent adversarial review and the gate.** v12 is v11 with the two narrow fixes of the twelfth review ("The twelfth review, and v12" below): a child in an arm taken in place leaves its needs not firm, and trip tags are shared, not copied; v11 had the fixes of the eleventh review: tags follow a call's substitution, reads in arms taken in place are not firm; v10 made a write whose trips are not known not exact; v9 fixed the trip tags of the ninth review; v8 rebuilt v7 on one principle after the eighth review: refuse only what is shown exactly, report every approximation. v5 brought the owner's decision on reads of cells no write meets ("Initial values: the owner's decision" below): they are admitted and reported, and a read before a later write of its cells stays refused. It is the candidate of `closure/vm-source-order` (three reviews, below) plus the follow-up the third review asked for: U1 credits a read only with writes before it in the listing's order, frame by frame and trip by trip, and refuses a read no such write may meet; U2 keeps the order of writes across a loop's trips ("Version 2" below). v3 adds the fixes of the fourth review ("The fourth review" below) and the step-loop placement of issue #34 ([VM_STEP_TRIP_PLACEMENT.md](VM_STEP_TRIP_PLACEMENT.md)), so that both land as one edit. The owner's decisions of 4 November 2026: fix the compiler, on by default (f0391c323); add a VM rule that refuses such reads; land it gated. Each lane runs its stored rows and closure recipes on the candidate, compiled with f0391c323. If none is falsely refused, the candidate becomes the VM of record, and every stored verdict is rerun once. Its gaps are listed under "Not covered", and each verdict reports the reads it cannot decide.

## What was unsound

A source record cell (`source c[i]`, `source m[i]`) is classical memory in source coordinates (`Sys_ast.CSrc`). A store writes it: `c[a:b] -> parity ... -> source c[i]`, printed from the `.qec`'s `source c[i] <- <selector>`. Guards, frame updates and parities read it. The VM checks a record read against its producers (VM_RECORD_READINESS.md), and two cases were not covered.

**U1. A read with no write.** A read of a cell that no statement writes was admitted. That is the convention fix R kept ("A read of a bit that is never written anywhere stays admitted"). The finding `read_unwritten` only reported it. Until f0391c323, R1's reset read left out its store, and the guard after it read a cell nothing wrote. The System compiler then had no write to order the guard after, and placed it before its own measurement.

Witness: GidneyEkera2021's small point (8 bits, a lookup of depth 4), closure recipe without `software-frames`, compiler 1afe10375. In `unaryQROMSegCoh__r1..r3` the conditional CZ of the uncomputation runs 0.10, 0.34 and 0.83 ms before the X measurement it is conditioned on. VM `070b95d3`, strict, gives `RESOURCE_VALIDATED`, with `read_unwritten` `source c` 26. With the store, the runtime is 22.6% longer.

**U2. A read before a store that precedes it in the listing.** The frame check takes a producer as the read's possible producer only when it is issued by the read's last time ("a producer issued after a read cannot be that read's producer", fix R's rule 2). The clock's order is not the program's. A store written before a guard in the listing, but laid after it on the clock, was therefore not compared, and the guard was admitted (`070b95d3`: `RESOURCE_VALIDATED`). That holds whether the store is the cell's only write or a second one, in which case the guard reads a stale value.

## The rule (`source` registers only)

The `c` and `syndrome` registers keep fix R unchanged.

1. **U1, a write before every read.** A read's cells that no write covers leave the frame as a need. That is the `read_unwritten` bookkeeping: a write covers a read when it is of another statement or child, of the same register and address shape, issued by the read's last time and complete by its first. A need on a `source` register carries three facts (v2):
   - **read**: its cells hold a cell a statement reads. A statement's read is read, every cell. A hull of reads (a loop's trips with gaps, more than 256 needs united) holds its members' cells. A piece cut from a hull by a cover may hold only cells between reads, so it is not read; a piece cut from a dense need is.
   - **dense**: every cell is read. A strided loop read is not, unless its stride is at most its width; such a need of at most 64 trips leaves trip by trip instead, each piece dense.
   - **firm**: no write that comes before the read in the listing's order may meet its cells, in any frame it has left. In a frame: no write of an earlier owner (a statement, or a call's, loop's, guard's or arm's port) may meet the need after its covers are cut out. Across a loop's trips (`pf_repeat`): no write of the body on an earlier trip, k − j for 1 ≤ j < the trips the need leaves on, may meet trip k's cells. Same shape and stride: decided by arithmetic on j (as fix R's rule 3). Another shape: the whole-loop hull of the write must be apart from the need's hull. A hull of needs is firm when one of its members is read and firm (that member's cells are the witness; the enclosing frames compare the whole hull, which holds them). A need of a parity that may not read every cell it names (a member whose mask is not a constant, a family not read member by member) is never firm. A need of an alternative (a case arm, a residue class) is never firm or dense: the arm may not run, and the other arms' writes are not ordered before it.
   - **Refused** (`SOURCE_RECORD_UNWRITTEN`, naming the first reading statement), at program scope, before the program's needs are united: a need that is read and firm ("read before every write of them in the listing's order"), or read and met by no write of the program, a statement's or a child's port ("no write of the program meets them"). The first catches the defect of issue #37 when the store exists but is laid after the guard in the listing, or in a later trip; the second when the store is missing.
   - **Reported, not refused:** a need that is not shown firm and whose cells meet some write. The verdict field `source_record_reads` gives the bits ("not shown written: at most N bits ..."); a listing with none says "checked".
   - **Why a need may stay reported:** coverage compares one address shape. Gidney2025's semiclassical QFT reads, on trip `u`, `source c[cb + u − d]`, written by the `gQftStage` calls of earlier trips through a formal of another shape. The earlier trips' writes may meet the read, so the need is not firm, and a write of the program meets it: it is reported. An exact credit across trips of different shapes would need the loop partition of fix R for needs, which is not built (that walk costs a trip-by-trip walk of the loop; it is not used for a report).
2. **U2, program order in a frame.** A read of a `source` register, a statement's own or a child's port, means the last write before it in the listing. Every write of an earlier owner of the frame that may meet the read's cells must be complete by the read's first time, wherever the clock issues it. The earlier owner may be a statement, or a call's, loop's, guard's or case arm's port. Otherwise the read is refused with `RECORD_NOT_READY`.
   - This is fix R's frame test over another set of producers: those written before the read, not those issued by its last time.
   - Shapes are told apart as fix R tells them: by the bounds, or under an obligation on the parameters, checked where they are numbers.
   - The producers come from the frame's write index (`index_overlapping`), not a scan.
   - **The writes keep the listing's order too.** A write of an earlier owner that may meet a later owner's write must be complete by the later write's issue; a port's issue is its statement's start. Otherwise a read after both sees the earlier-listed value (`RECORD_NOT_READY`).
   - **Across a loop's trips (v2, `repeat_record_check`).** A write of trip k is listed before every write of trip k + j. Where the two may meet, it must be complete by trip k + j's start, origin + j·period, before which nothing of that trip is issued (a port's issue, as in the frame). A body write complete by the next trip's start is in order for every j; a loop whose trips do not overlap needs nothing. Same shape and stride: the least j at which w1(k) meets w2(k + j) decides (`RECORD_NOT_READY`). Another shape: when the whole-loop hulls are not apart, shapes that differ through a parameter are assumed apart under an obligation, checked where the parameters are numbers; otherwise the loop is partitioned, down to single trips, which the frame's write order compares (more than 4,096 trips: `LOOP_RECORD_NOT_READY`).
   - It catches the stale reads U1 cannot see: a second store laid after the read, in a statement, a call, a loop, a guard or an arm, and a read inside a call or a loop.
3. **Precision.** A parity reads its family member by member. A member whose mask is not a constant (a table bit, a loop index) is taken as read. Before, the VM gave up on such a mask and read the hull printed before `->`. The members' cells are united where they touch (`merge_sites`), so a family over consecutive cells stays one site. Without this, Gidney2025's `gLoop4Step` parity is held as the hull `source c[0 : 4·qecParam20 + …]` and refused for 8,369 bits nothing writes, although its 14 members are single cells, each covered by a store of its own shape. This also narrows parity reads of the `c` register. That is sound: every member is still read, at the parity's time.

4. **Where it is not applied.**
   - **A part of the program** (`--statement`, `--inner`, `--root`): the part may read cells its rest stores. U1 is not applied, and the verdict says so in `source_record_reads`, as the record checks across parts are not made either. CainXu2026's stored verdict is built from such parts.
   - **Dropped record ports** (`untracked_ports` > 0) in a listing that reads a source record: the reads cannot all be shown written, so the listing is refused (`SOURCE_RECORD_UNTRACKED`). No stored verdict has a dropped port.

## Evidence

Fixtures (`ftq_vm/ocaml/test/fixtures/src_*.sysprog`, `expected.tsv`):

| Fixture | `070b95d3` | This rule |
|---|---|---|
| a store, then the guard | validated | validated |
| a guard with no store | validated | `SOURCE_RECORD_UNWRITTEN` |
| the store laid after the guard | validated | `RECORD_NOT_READY` (U2) |
| a second store laid after the guard | validated | `RECORD_NOT_READY` (U2) |
| a parity over two stored cells, mask a loop index | validated, 2 bits reported (the hull) | validated, 0 |
| the same, one member's cell never written | validated | `SOURCE_RECORD_UNWRITTEN`, 1 bit |

Added with v2 (the column `2657a0fd` is the first candidate):

| Fixture | `2657a0fd` | v2 |
|---|---|---|
| `src_read_before_store.v`: a guard, then the store of its cell (a1) | validated, 1 bit reported | `SOURCE_RECORD_UNWRITTEN` |
| `src_loop_read_before_store.v`: each trip reads its cell, then stores it (a2) | validated, 3 bits | `SOURCE_RECORD_UNWRITTEN` |
| `src_trip_read_before_write.v`: trip k reads the cell trip k + 1 stores (a4) | validated, 3 bits | `SOURCE_RECORD_UNWRITTEN` |
| `src_callee_read_before_call.v`: a callee's guard, then another call's store (a5) | validated, 1 bit | `SOURCE_RECORD_UNWRITTEN` |
| `src_gadget_guard_before_measure.v`: a gadget's guard before its own measurement (a6b; issue #37's pattern with the store present) | validated, 1 bit | `SOURCE_RECORD_UNWRITTEN` |
| `src_trip_writes_out_of_order.v`: trip 0's store of a cell lands after trip 1's (wh1b) | validated | `RECORD_NOT_READY` |
| `src_strided_read_stored.c`: a loop reads `source c[2k]`, each cell stored before (c7) | `SOURCE_RECORD_UNWRITTEN` (false) | validated, 0 |
| `src_loop_carried.c`: trip k reads what trip k − 1 stores, trip 0 what the program stored (h6) | validated | validated |
| `src_trip_shapes_report.c`: Gidney2025's pattern, trip u reads `source c[d + u − 1]`, stored by an earlier trip's call through another formal | validated, 3 bits | validated, 3 bits reported |

Small points, closure recipes, compiler f0391c323 (`compiler/_scratch/recursion-overlap-2026-11-04/vmcheck.sh` on the Mac):
- GidneyEkera2021, Jacinto2026, Zhou2025, Beverland2022 and Gidney2025 are validated at their runtimes on `070b95d3`.
- The listings from the compiler before the fix are refused.

## At the paper size (4 November 2026, the Mac)

- **Gidney2025's C and A listings** (the closure recipe at the raised machine, `r7-g25 s13/Cr2`, `Ar2`; unchanged by f0391c323) were refused by the first, full U1: "at most 777,430 bits", first by `gQftMeasure`'s guard `source c[qecParam3 + qecSpecial68 − qecSpecial70]`. Every such cell is stored, by `gQftStage__Cold`'s `source c[mb] <- …` in an earlier trip, so the refusal was false. With U1 as written above, both are `RESOURCE_VALIDATED` at their stored figures: C 487,662,731,234,294 ns and A 230,201,992,095,578 ns, with `source_record_reads` "not shown written: at most 777,430 bits" (1,632 and 1,525 CPU-s).
- **Jacinto2026's C**, compiled with f0391c323 and `software-frames`, is refused by VM `070b95d3` and by this VM alike. The refusal is fix R's `RECORD_NOT_READY` by 2 ns in `jcRecycled`'s readout loop, not one of these rules. The stores make its guards' reads checked, and #34's 1-ns gaps of `software-frames` read as slack in step loops with symbolic trip spans (Beverland2022's `bvRecycled`, #34). Without `software-frames` and with f0391c323, C is `RESOURCE_VALIDATED`: 1,728,288,411,095,918 ns (20.00 d per run) and 22,790,265 qubits, with 3,773 bits not shown written (1,070 s, 13.3 GB). Before, the figure was 19.53 d, which rested on those guards being unchecked.

## The first review (4 November 2026)

An independent adversarial review ran 54 listings on both VMs (`compiler/_scratch/recursion-overlap-2026-11-04/review/` on the Mac).

**Two holes in the first version**, both stale reads that both VMs admitted:
- a store or read in a call, a loop, a guard or a case arm;
- a store of another address shape.

U2 as written above closes them: all 16 such listings are now refused. Six are fixtures: `src_shape_stale`, `src_call_store_stale`, `src_callee_read_stale`, `src_guarded_store_stale`, `src_loop_read_stale` and `src_loop_store_stale`.

**Other findings:**
- **The parts of a program were refused:** now not checked, as above.
- **U2 cost** O(reads × stores) per frame (45 s at 32k of each): it now uses the index, 0.08 s at 8k.
- **Dropped ports** passed U1 silently: now refused.
- **No wrong relaxation was found in rule 3.** A late member is still refused; a late cell of the hull that no member reads is now admitted, which is correct.

## The second review (4 November 2026)

Thirty more listings (`review2/`).
- **One hole:** two earlier writes of a cell landing out of the listing's order, with the read after both. It covered statements, calls, siblings, a loop body, a gadget's grandchild and `source m`, and both VMs admitted all six. The write-order part of U2 closes it (`src_writes_out_of_order`, `src_writes_out_of_order_calls`).
- **Refused, as they should be:** every other attempt — a grandchild's store or parity, a `step` loop's read or store, a frame update in a child's loop under a guard on `source m`.
- **`defer_overlap` is sound for U2.** A deferral is a claim that two sites are apart, checked once the formals are numbers, whatever the times. `g(q,q)` and `g(0,0)` are refused; `g(q,q+1)` and `g(0,1)` are validated.
- **Correct listings that stay admitted:** overlapping calls on different cells (`src_overlapping_calls`), case arms, and guards on other cells.

## What it refuses that is in fact fine

Each is from the review, verified on both VMs:
- **A strided loop read** (`c7`) was refused by the first candidate: the hull over the trips left the cells between as needs nothing writes. v2 admits it: such a need of at most 64 trips leaves trip by trip, and a piece cut from a hull is not counted as read. Above 64 trips the hull's cut pieces are reported, not refused.
- **More than 256 needs in a frame, and formals that alias** (`c6`, `c5`): no longer refused, since the cells meet a write. They are reported in `source_record_reads`.
- **An earlier store of a cell that lands after the read**, although a later store, complete by then, is the one the read sees (`c1`). The two writes are out of the listing's order, so the write-order part refuses it, as it must when the read comes after both.
- **A port's hull against an earlier or later write** (U2, the second review): a loop reading `source c[2k]` beside a second store of an odd cell (`f1`, `f1b`); a callee's write hull `source c[2i]` beside a read of an odd cell (`f4`); more than 16 covered reads in a callee, which leave as at most 16 runs per shape (`f3`; with 15 it is admitted).
- **A guarded store** is taken as run, as today. A read that only a store under an untaken guard would cover is admitted, not refused.

The hull cases are measured at the paper points (Jacinto2026 and Gidney2025 on the Mac, lane big's on theirs) before the rule lands.

## Cost

The cross-trip write order of v2 compares every pair of a body's source write pieces: quadratic up to the 4,096-piece clustering (review 4, finding 5).

No new walk. Rule 1 reads the needs the findings already keep. Rule 2 asks the frame's write index once per source-register read. Rule 3 makes more read sites for a parity whose mask is not a constant, at most 4,096 members, united where they touch. The small points run in the same time.

At paper size (Jacinto2026's C, `j26nosf/C.sysprog`), v11 with timers (`vm_v11_prof.exe`) ran alone at load about 3.3. It took 1,306.5 CPU-s against 1,082.6 on 2657a0fd (1.21×), with the same walk (410,080 nodes), the same 13.3 GB peak, and the same verdict (1,728,288,411,095,918 ns).

| Rule | CPU-s | Calls |
|---|---|---|
| `check_records`, in all | 164.3 | 19,267 |
| `out_gaps` | 4.69 | 19,267 |
| `pf_repeat` | 1.84 | 12,532 |
| `pf_map` | 0.20 | 23,398 |
| `covers` | 0.16 | 20,825 |
| `met` | 0.11 | 21,391 |
| `pf_join` | 0.10 | 182 |
| `pf_conditional` | 0.09 | 3,933 |
| `firm` | 0.03 | 21,391 |

v10's 3,843 CPU-s on the same listing was machine contention: three paper compiles ran beside it. It was not the rules.

## The third review (4 November 2026)

The listings are in `review3/`.
- **Holes:**
  - **A read before its only write**, where the write is later in the listing or later on the clock in the same child. Such a read is admitted with only the report, because the narrowed U1 counts any write that meets the cells (a1 to a6). That includes the issue #37 pattern when the store exists but is laid after the guard in the same gadget.
  - **Write order across loop trips** (`wh1b`): trip k's store of a cell lands after trip k+1's, and a read after the loop sees the earlier one.
- **False refusals by the write-order part:**
  - a call that starts while a statement before it stores a cell, and stores the same cell later in order (`wc1`; `wc7b` with a guard body);
  - a loop's write hull against a later statement's store of a cell the loop has already passed (`wc2`);
  - interleaved strided stores of two overlapping calls (`wc3`).
- **Root-frame query:** no false refusal was found in "no write of the program meets the need".
- **What closing the holes needs:** both need a loop's trips credited exactly, for needs and for write order, instead of their hulls. That is the follow-up project. Without it, a1 to a6 cannot be refused without refusing Gidney2025's semiclassical QFT, whose covering stores are earlier trips of the same loop.

## Version 2 (4 November 2026): program-order credit

The follow-up of the third review. Code: `pf_need`'s fields `nread`, `ndense`, `nfirm`; `left`, `firm` and `need` in `check_records`; `pf_compact`, `pf_join`, `pf_repeat`; the root's `pf_source_open`; the cross-trip write order in `repeat_record_check`. The rule is written above (U1, the last bullet of U2).

**The claim a refusal rests on.** U1 refuses a need that is read and firm. Invariant, for a need N leaving a frame F: some cell x of N is read by a read r inside F that runs (guards taken, as everywhere in the VM), and no write inside F that comes before r in the listing's order may write x. When N is dense, this holds for every cell of N. Each step keeps it:
- created at a statement's read: x is any cell; the frame's earlier owners are compared (`firm`);
- a cover cut out: a dense need's pieces are dense; a hull's pieces lose `nread`;
- leaving a call (`pf_map`, `instantiate`, reuse by translation): the sites move affinely, x with them; a translation keeps distinct formals' regions apart, so writes shown apart stay apart;
- leaving a loop: trip k's witness is checked against the body's writes of earlier trips, by arithmetic on the need's own cells (same shape and stride) or by whole-loop hulls;
- united (`pf_compact`): a member that is read and firm is the witness; the enclosing frames compare the whole hull, a superset of its cells;
- an alternative (`pf_join`): never firm;
- (v3) a write shown apart from x only on a condition on gadget formals: the pair is carried (`nunless`, moved with the sites), and x's claim holds only once every pair is shown apart where the formals are numbers;
- (v3, v4) a cover is a write of a lower rank (listed before r, or an earlier region of the same charged loop), complete by r on the clock, less the cells its own piece spans without writing (`gw`); a write under a guard or in one alternative covers nothing: a cover never takes x's cell from a write that does not write it;
- (v4) against firmness a write counts with the cells it writes when its gaps are exact, else with all its cells;
- (v4) a loop whose trips may not all run leaves its needs as not read: no witness x comes out of it.

At program scope there is no enclosing frame, so no write before r may write x: the read has no value. A need with a pair still open there is not refused.

**What it does not claim.** A need that is not firm is reported, as before. In particular: a need whose earlier writes are of another address shape, and not shown apart; a need that leaves a loop whose body writes the register in another shape; a parity whose masks are not constants; a case arm.

**Results.**
- **Review listings** (98 listings of `review/`, `review2/` and `review3/`, against `2657a0fd`): a1, a2, a3, a4, a5, a6 and a6b are now `SOURCE_RECORD_UNWRITTEN`; wh1b is `RECORD_NOT_READY`; c7 is validated. The other 89 are unchanged. wc1, wc2, wc3, wc7b, f1, f1b, f3 and f4 stay refused (below).
- **Small points** (`compiler/_scratch/vm2-loop-credit-2026-11-04/small.sh` on the Mac; the listings of `recursion-overlap-2026-11-04/papers`, `_a` compiled before f0391c323, `_b` with it): all 22 have `2657a0fd`'s verdicts and runtimes. GidneyEkera2021, Gidney2025, Jacinto2026, Zhou2025 and Beverland2022 with the store are validated at their runtimes. The listings without the store of GidneyEkera2021 and Zhou2025 are refused as before, now as read before every write of them (firm at program scope through the lookup's recursion); Jacinto2026's as before, as met by no write.
- **VM suite:** `dune test` in `ftq_vm/ocaml`, 3,725 rows and cases, 0 failures (the nine fixtures above added).

**False refusals left by v2.** wc1, wc7b and wc3 come from a port's issue being its statement's start: a call or guard that starts while an earlier store is in flight, and stores the cell itself later, is taken as storing it at its start. wc2 comes from a loop's write port being a hull with the last trip's completion. f1, f1b, f4 and f3 come from read and write port hulls in U2. Each needs per-piece issue times or per-trip completions in the ports, a change to every port transformation (13 places), left as its own edit. The same convention makes the cross-trip write order treat a later trip's write as issued at that trip's start.

## The fourth review (4 November 2026), and v3

The listings and logs are in `review4/` (`l/`, `out/`). Each finding, and what v3 does (v3 verdicts on all 39 listings: `compiler/_scratch/vm2-loop-credit-2026-11-04/r4_v3e.txt`):

1. **False refusal, new in v2: the regions of a split loop whose period is charged.** They are absorbed with one owner (`region_owner`), so that the frame does not compare them at their lowered starts. U1 therefore did not count an earlier region's store as a cover or as an earlier write, and refused a later region's read as read before every write (cp01, cp03: `SOURCE_RECORD_UNWRITTEN`). **Fixed:** such a shared owner is recorded (`pf_shared`). For rule U1 its writes count as listed before a read of the same owner: as covers (on the clock, which a later region cannot meet, since the regions never overlap and a read is taken at its lowered time) and against firmness. cp01 and cp03 are validated; the controls cp00, cp02 and cp04 too. Fix R's and U2's comparisons keep the one owner.
2. **Hole: a strided loop's write port is a hull.** `repeat_ports` gives a body write of stride a and width w < |a| the hull over the trips, which covered the cells between trips (h01, h01b, h02, h03, h04, h04s, h05b: validated, "checked"). **Fixed as reported, not refused.** The findings ports carry `gw`, the cells a source write port spans and does not write. That is the cells between two trips of one trip's writes of one shape, united where they touch (at most 64 trips; of more, the whole hull), and the cells a write port clustered above 4,096 pieces spans without a piece. A cover is the write's cells less the gaps of its own port (the child that has them; inside `pf_repeat`, the body's). These reads are now reported (h01b: 1 bit; h03: 3; f04: exactly `c[5]`, which nothing writes). Refusing them needs the stride carried with the write, so that firmness can show a cell of another residue unwritten; it is not built ("Not covered").
3. **Hole: one constant store in a gadget hid issue #37's pattern.** A gadget is walked with symbolic formals, so `source c[0]` cannot be shown apart from `source c[q]`, and the guard on `c[q]` before the gadget's own store of it was only reported (h06, h06b, h07, h07b). **Fixed:** a write that may meet a firm need only through gadget formals (`has_param`, shapes that differ) leaves the need firm on the condition that the two are apart (`nunless`, at most 16 pairs). Each enclosing frame decides the pairs it can: apart, the pair is dropped; met, the need is not firm. A loop ranges both sides over the trips the need leaves on (apart as hulls, apart on every trip). At program scope a need with a pair left open is not firm. h06, h06b, h07 and h07b are refused, like h07c.
4. **`--no-record-order` also disabled U1's listing order** (n01: a read covered on the clock only by a store listed after it was "checked"). **Fixed:** a cover of a need on a source register is a write listed before the read, with or without the option. n01 is `RECORD_REWRITTEN` by default and `SOURCE_RECORD_UNWRITTEN` with the option. With the record order on, nothing else moves: a same-shape write listed later and complete by the read is refused as `RECORD_REWRITTEN` already, unless a write listed earlier covers the cell too.
5. **Cost of the cross-trip write order.** It compares every pair of the body's source write pieces, quadratic up to the 4,096-piece clustering. The review measured 1.8× the first candidate's time on a body of 4,000 writes (`perf_w4000_t4`). v3 runs the five perf listings (200 to 6,000 writes a trip) in 5 to 6 s each. Documented under "Cost".

Held by the review, unchanged in v3: f01 to f10, the f04 partition, r01 and r02, u01, owner numbering elsewhere, the step-fit skip. The listings whose verdict v3 changes against v2 are cases of `ftq_vm/ocaml/test/cases/source_record_order.cases`.

v3 against v2, besides these: the 98 listings of the first three reviews have v2's verdicts and `source_record_reads`; the 22 small points have v2's verdicts and runtimes; on the fixture corpus (`vm_equiv`, 170 pairs) only `step_lead_read.c` and `step_lead_read_late.v` differ, the #34 rule's own fixtures. VM suite: 3,739 rows and cases, 0 failures.

## Initial values: the owner's decision (4 November 2026), v5

**The decision ("Admit, report").** A source record cell that no write of the program meets reads its initial value, 0. Such a read has no write to wait for. It is **admitted**, and counted in the verdict. A read before a later write of the same cell, in the listing's order, stays **refused**.

**Why.** v3 and v4 refused Gidney2025's installed stored listing at the paper point: "source record bits (at most 776,224) are read before every write of them in the listing's order, the first at 22,214,928,006 ns by `source c[qecParam29 + rOff]`".
- **The cell:** `gUnloop3HalfA` reads `source c[recBase + 37·i + 35]` in every call, in each of the 5 rounds of every prime. The block's stores (`gLoop3` → `gLoop3Step` → `gidneyModAddBackRec`) fill slots 0 to 34.
- **The specs make slot 35 a zero cell on purpose.** `Gidney2025.prog`:
  - `gUnloop3HalfA`'s spec has `⊗ |0⟩_q[recBase + (W3a-2)*W3b]` in its assumes and its ensures (lines 1250 and 1262);
  - `gUnloop3Step`'s spec is `∀ m < 2 . … ⊗ |m⟩_q[cb+rOff]` (lines 1172, 1202, 1214);
  - `HalfA` calls it with that cell, so m = 0 and the guard on it never fires. The 37-cell block reserves slot 35 for this.
- **The rule was not the program's semantics.** The program reads a cell it means to be 0 and never stores, which it may. v2 and the VMs before it admitted the read only because the prime loop's write hull spanned the cell.

**What it gives up.** Issue #37's original defect, a store the compiler dropped so that a guard reads a cell nothing writes, is now visible only in the report ("read at their initial value"), not refused. The compiler fix f0391c323 (R1's reset read always stores) is what prevents that defect; the VM shows such reads in every verdict. A read before a store of its cell listed later, the defect when the store exists but is laid after the guard, stays refused.

**The rule at program scope** (`check_records`, the program frame, on its needs before they are united):
- **Initial values.** A need no write of the program meets is admitted.
  - **Meets:** with the cells a write writes, a piece less its exact gaps, so a later write's hull that only spans the cell does not meet it (review 3's a3: validated).
  - **When the VM cannot tell:** gaps not exact, shapes not shown apart. The write meets with all its cells: the conservative side, so the read is refused if it is firm (a loop of 65 trips: refused).
- **Refused:** a need every cell of which is read (dense) and that is firm, with no pair open, and that some write meets: necessarily a write listed after it. `SOURCE_RECORD_UNWRITTEN`, "source record bits (at most N) are read before every write of them in the listing's order, the first at T ns by `text`". A firm hull (a strided range, more than 256 needs united) is not refused, since the write that meets it may meet cells that are not read; it is reported.
- **Reported:** the rest, as before.

**The verdict field `source_record_reads`:**
- "read at their initial value: at most N bits (no write of the program meets them), the first at T ns by `text`", for the admitted initial-value reads;
- "not shown written: at most M bits of source records meet a write the VM cannot show covers them or comes after them (rule U1 refuses only reads before a write of their cells listed later)", for the rest;
- both parts, joined by "; ", when both occur;
- "checked: every read of a source record is covered by a write before it" only when both counts are 0.

**Flips against v4** (every one a read of cells no write of the program meets):
- the fixtures `src_guard_unwritten.v` and `src_parity_member_unwritten.v`, renamed `src_guard_initial_value.c` and `src_parity_member_initial_value.c`;
- review 1's h10b; review 3's a3;
- review 4's f04, h01b, h02, h03, h04, h04s, h05, h05b;
- review 5's b01, b02b, b03, b04, b04b, b04c, b07, b07b, b08, b08b, b08c, b10b;
- the small points compiled without the store (before f0391c323): GidneyEkera2021's, Jacinto2026's and Zhou2025's `_a` listings and the `p0` and `mut_no_store` reproducers now validate, with their unstored guards reported as read at their initial value. GidneyEkera2021's closure listing without the store runs in 14,578,528 ns against 14,644,678 ns with it: the defect is cheaper, and only the report shows it. The listings with the store are unchanged.

Tests: VM suite 3,751 rows and cases, 0 failures (the two boundary cases `read_in_gap_of_later_loop` and `read_in_gap_of_later_long_loop` added). `vm_equiv` v4 against v5 on the fixtures differs only on the two renamed fixtures and on `src_trip_shapes_report.c`'s report wording.

Kept refused, each a read before a later write of its cells: review 3's a1, a2, a4, a5, a6, a6b; review 4's h01, h06, h06b, h07, h07b, h07c; review 5's a01, a02, a02b, a03, a04 and a05 (under `--no-record-order`), a04c, a05c, a06, a07, a09, a09c, c01, c03, c04, c07, c08_16, c08_17, c09_17, c09b, c10; and the `src_read_before_store` family.

## The twelfth review (5 November 2026), and v12

The listings and logs are in `review12/`, with a fourth fuzzer (`fuzz4.sh`, 4,110 listings, ground truth beside the kept ones). v12 makes only two narrow fixes.

1. **False refusal (since v10): a child's needs inside an arm taken in place kept the child's firmness** (a1: a call, a2: a loop, a3: a guard, and seven fuzz listings). v11 loosened only a statement's read there. **Fixed:** a child whose rank is in an arm taken in place leaves its needs neither firm nor dense. a1, a2 and a3 are reported. The control a1c is reported too: its later store is in the same arm as the call, and the principle does not let a child in an arm taken in place refuse.
2. **Memory, new in v11: `pf_map_tag` copied every `Trips` list on every map** (cost_tagf_n4000_p40_m400: 2.38 s, 1,580 MB). **Fixed:**
   - A map that leaves the tag's symbol in place returns the tag itself.
   - A shift is kept as an offset beside the shared list (`Trips (v, trips, offset)`).
   - cost_tagf_n4000_p40_m400 now takes 0.41 s and 96 MB (v10: 0.42 s, 94 MB; 070b95d3: 0.044 s).

**v12 against v11.** a1, a1c, a2 and a3 move from refused to reported; nothing else moves.
- Reviews 1 to 11 and the 22 small points have v11's verdicts.
- The fuzzers show no false refusal, no false "checked" and no false initial value: review 11's 5,743 listings, and the 4,110 that `fuzz4.sh` writes under the Mac's `/bin/bash`, which seeds `RANDOM` differently from the review's shell. 44 of those are refused by `NONUNIFORM_LOOP`, an older loop rule, as on v11.
- The seven kept fuzz listings of finding 1 agree with their truth.

Tests:
- `vm_equiv` of v11 against v12 on the fixtures: 170 pairs, no difference; machine points: 472 checks, 0 failures.
- VM suite: 3,790 rows and cases, 0 failures. Two review-12 cases are added.

## The eleventh review (5 November 2026), and v11

The listings and logs are in `review11/`, with three brute-force fuzzers (`fuzz*.sh`) that give each listing's ground truth. v11 verdicts: `compiler/_scratch/vm2-loop-credit-2026-11-04/r11_v11.txt` and `fuzz_v11_*.txt`.

1. **D1: a tag's symbol was not substituted at a call** (b1, b1w, b3: refused; correct is initial value). **Fixed:**
   - Instantiation maps a piece's tag, and an `nlater` cell's, with its sites (`pf_map_tag`). A formal taken to a loop symbol plus a constant keeps its trips, shifted. Taken to a constant, the arm runs or not. Taken to any other form, the tag becomes `Unknown` with the symbols it reads.
   - The root refuses only on `nlater` cells whose trips are resolved (no tag): never on an `Unknown` tag.
   - b1, b1w and b3 are reported. The control b1c is reported too (v10 refused it), and so is review 6's g02 (the input selector `N[0]`, refused from v6 to v10).
2. **D2: a read inside an arm taken in place was created read, dense and firm** (c1, c2, c4, and 14 fuzz listings). **Fixed:** such a read is neither firm nor dense, as an arm's read of a join is. c1 and c2 are reported, and c4 reads its initial value.
   - Jacinto2026's `jcUnlookup__s2` reads in such a skip arm (`case 1 - (1 - (t + 1)%(2*2^k))`), so this path is taken there. The J26 small points stay validated.
3. **D3: a flat `case k:` of N storing arms in a loop of N trips was quadratic.** **Fixed:** the selector is evaluated once per value and the values are put in buckets by label. many_n4000 takes 0.86 s (v10: 2.28 s; 070b95d3: 0.19 s). What remains is the N arms' pieces and their join.
4. **Imprecisions, documented:** a1, d1, f1, e0, e1, many_n*; arm_n4000_c50's count and named first read include the other class's cells; sc_n8_w2 names a read that never runs.
5. **`met` gathers `nlater` for firm needs only**, which spares a pass over a frame's writes for every hull need.
6. **Jacinto2026's C at paper size: 3,843 CPU-s on v10 against 1,083 on 2657a0fd**, with the same walk (410,080 summary nodes, 3,290 cached instances, 5,082 cache hits) and the same 13.3 GB. The difference is per-node work in the rules added since 2657a0fd: rank covers, `firm`, `met`, `out_gaps` and the gaps table, `cells`, U1's `pf_repeat`, `pf_map` of gap lists, the joins.
   - Not found at small size. The J26 small points take the same CPU on both VMs, with identical partition, walk and per-gadget CPU counters. On a timed build at the small point, all of these together take under 0.1 s of 28 s.
   - Scaling the loop counts or the window sizes changes nothing either: the walk memoizes them.
   - A timed build (`vm_v11_prof.exe` in the scratch folder: v11 with CPU timers around each of these, printed as `U1TIME` lines on stderr) was then run at paper size, alone. v11 is 1.21× 2657a0fd (1,306.5 against 1,082.6 CPU-s), and v10's 3.5× was machine contention ("Cost" above). No cost fix was needed.

**v11 against v10.** In review 11:
- reported, v10 refused: b1, b1w, b1c, b3, c1, c2;
- initial value, v10 refused: c4.

The 5,743 fuzz listings show no false refusal, no false "checked" and no false initial value (v10: 14 false refusals). Review 6's g02 moves from refused to reported. Reviews 1 to 5 and 7 to 10, and the 22 small points, have v10's verdicts; the J26 small points stay validated.

Tests:
- `vm_equiv` of v10 against v11 on the fixtures: 170 pairs, no difference; machine points: 472 checks, 0 failures.
- VM suite: 3,788 rows and cases, 0 failures. Three review-11 cases are added.

## The tenth review (5 November 2026), and v10

The listings and logs are in `review10/`. v10 verdicts: `compiler/_scratch/vm2-loop-credit-2026-11-04/r10_v10b.txt`.

**Root cause of D1 to D3** (false refusals older than v9): an untagged write meant both "runs on every trip" and "its trips are not known". v10 tells them apart. A write whose trips are not known has meets that are not exact: it may meet its whole hull on every trip, and it never enters `nlater`. Only a write known to run on every trip is exact and untagged.

1. **D1: writes in an arm taken in place** (ip1, ip1s, ip3; v8, v9 refused). **Fixed:** `exact` and `out_gaps` take such a write as not exact. ip1, ip1s and ip3 are reported. The control ip1c is now reported too (v9 refused it), and ip1w reads its initial value.
2. **D2: an arm of a loop of more than 4,096 trips was left untagged, as if on every trip** (big_arm_4097: 4,096 bits refused). **Fixed:**
   - An arm whose trips are not listed is tagged `Unknown` with the symbols its selector reads, or with none known. That covers more symbols, no bounds, 4,096 values or more, a selector not evaluated, or not exact (a table, a floor).
   - A loop over one of those symbols takes the arm's meets as not exact and drops its `nlater` cells.
   - Where no loop varies the selector (an input, as in review 6's g02), the arm's store is a later write, run or not (decision 4 of review 9), and refuses.
   - big_arm_4097 is reported; g02 stays refused.
3. **D3: a loop that may not run all its trips** (an inner count that varies with the outer index, `every_trip` false) **had exact meets** (vc1, vc2). **Fixed:** its meets are not exact. Each now has 1 bit at its initial value and 2 bits reported. This is the shape of Jacinto2026's and Beverland2022's semiclassical readouts (`for 1 <= d < i - (i - 1) + 1`), so their paper listings should be run on v10.
4. **D4: cost of the offset walk, new in v9** (cw_n4000_r128_w1000_m4000: 18.2 s). **Fixed:**
   - Whether a piece of some trips meets is decided by arithmetic: a trip it runs on among [0, trips − 1 + j] for j < 0, and [j, min (trips − 1 + j, count − 1)] for j > 0, united over the offsets.
   - `gather` looks at at most 64 offsets, jumping from an offset with no trip to the next one that may have one.
   - cw_n4000_r128_w1000_m4000 takes 0.31 s (070b95d3: 0.093, v7: 0.20, v9: 19.4, under the same load).
5. **Wording, not changed:** n3d's refusal names the hull's first read (100 ns), not the refused cell's (40,100 ns). The `nlater` cells do not keep their read times.
6. **Imprecisions, reported as before:** f1, f1i, ip1n, ip2, ip3n, big_arm_4096, n3b, n3c, n3e, ng1c, ng2c, ng3c.

**v10 against v9.** In review 10:
- reported, v9 refused: ip1, ip1c, ip1s, ip3, big_arm_4097;
- initial value (1 bit) and 2 bits reported, v9 refused: vc1, vc2.

Tests:
- `vm_equiv` of v9 against v10 on the fixtures: 170 pairs, no difference; machine points: 472 checks, 0 failures.
- VM suite: 3,785 rows and cases, 0 failures. Four review-10 cases are added to `source_record_order.cases`.

Reviews 1 to 9 and the 22 small points have v9's verdicts. Every review-10 listing v10 refuses (f1c, n3a, n3d, ng1, ng2, ng3) was admitted by 070b95d3 and is a read before an exact later write.

## The ninth review (5 November 2026), and v9

The listings and logs are in `review9/`. v9 verdicts: `compiler/_scratch/vm2-loop-credit-2026-11-04/r9_v9b.txt`. The defects all came from the trip tags. v9 keeps v8's principle: a tag feeds an exact claim or a refusal only where it is resolved exactly; otherwise the write may meet its whole hull on every trip, is not in `nlater`, and the read is reported.

1. **False refusal, new in v8: a write tagged with an enclosing loop's trips counted on every trip of an inner loop** (a1, a1r, a1d). **Fixed:**
   - An `nlater` cell carries the trips of the enclosing loop its write runs on. That loop resolves them: the cell holds on the first trip the need leaves on where the write runs, and on no other. At the root only resolved cells refuse.
   - a1, a1r and a1d are reported: in the inner loop, the tagged write may meet on every trip, so there is no initial value (v7 said initial value).
   - The control a1c, whose arm writes on the trip whose read it meets, is refused. a1w and a1dw read their initial values.
2. **`out_gaps` gave a write only the piece of its first cell** (p1, p2, p2r, p3). **Fixed:**
   - A write meets every piece of its shape whose cells it shares. The pieces are sorted by start with the greatest end so far, and searched by bisection.
   - A piece of writes of different trips, or of some trips and every trip, is untagged. It covers what its writes of every trip cover, and its meets are not exact. A piece no write meets is not exact either.
   - p1 reads its initial value. p2 and p2r are "checked", and p2s too (v8 reported it). p3 is reported (v7 and v8 refused it), as is p3c.
3. **Cost, new in v8** (cost_t181_*). **Fixed:**
   - A tag's trips are found by residue arithmetic or bisection in its sorted trips (the next trip it runs on).
   - `nlater` is gathered for firm dense needs only.
   - A write is passed over once the need is met and `nlater` is full or not wanted.

   | Listing | 070b95d3 | v7 | v8 | v9 |
   |---|---|---|---|---|
   | cost_t181_r64_w500_0 | 0.012 | 0.021 | 4.39 | 0.032 |
   | cost_t181_r128_w1000_0 | 0.027 | 0.057 | 18.2 | 0.098 |
   | cost_t181_r256_w2000_0 | 0.080 | 0.19 | 73.2 | 0.36, 79 MB |
4. **Decision (the coordinator's, applying the owner's rule):** a later write that may run (a guard, an arm, a loop that may stop early) and whose cells are known exactly counts as a later write. g1 stays refused. The wording above is now "the exactly known cells of a later write, run or not".
5. **Not fixed, reported:**
   - t3: `nmet` is set inside `g` with symbolic q and r and not looked at again where they are numbers (v7: initial value).
   - t1: the formals coincide only at the call, as n11 (v7 refused).
   - cost_t4_r2_w4_0: a later write on the same trip in an arm.
6. **m1: the case join's memo key did not hold the bounds that the arms' trip tags come from.** **Fixed:** the key holds the selector's symbols with their bounds. m1 and m1n are reported, as before.

**v9 against v8.** In review 9:
- reported, v8 refused: a1, a1r, a1d, p3;
- initial value, v8 refused: p1;
- checked, v8 refused: p2r;
- checked, v8 said initial value: p2;
- checked, v8 reported: p2s.

Reviews 1 to 8 and the 22 small points have v8's verdicts and reports. Every review-9 listing v9 refuses (a1c, g1, h1a, h1c) was admitted by 070b95d3 and is a read before an exact later write.

Tests:
- `vm_equiv` of v8 against v9 on the fixtures: 170 pairs, no difference; machine points: 472 checks, 0 failures.
- VM suite: 3,781 rows and cases, 0 failures. Five review-9 cases are added to `source_record_order.cases`.

## The eighth review (5 November 2026), and v8

The listings and logs are in `review8/`. v8 verdicts: `compiler/_scratch/vm2-loop-credit-2026-11-04/r8_v8d.txt`.

v8 applies one principle (the coordinator's, from the owner's rule) everywhere:
- **Refused** only when the VM shows exactly that a write listed later writes a read cell that no earlier write may meet.
- **Read at their initial value** only when it shows that no write at all meets the cell, the statement's own writes on other trips included.
- **Checked** only when the covers are exact.
- **Every approximation is reported.** That covers caps, hulls, gadget formals not told apart, lost trip tags, and writes whose cells are not known exactly. An approximation never refuses and never makes a stronger claim.

To that end v7's own-cell set (`nself`), which the root subtracted from a child's writes, is gone. A need instead carries two facts, computed in every frame it leaves:
- `nmet`: a write of another rank than the need's may meet it. In `pf_repeat` this includes any body write on another trip k + j (j ≠ 0) of the trips that exist. Only the reading statement's own write on its own trip (j = 0, after its read) is never compared.
- `nlater`: the exactly known cells of a write listed later (a higher rank, or a later trip), run or not. Its cells must be known exactly and of the need's address shape, and the need must be dense. On the trips these cells are kept as a dense hull, or else as the first trip that holds them; at most `later_cap` (16) sites, and fewer is the reporting side.

At the root, a need without `nmet` reads its initial value. A dense, firm need with no pair left open that holds an `nlater` cell is refused. The rest is reported. A gap entry's meet set now says whether it is exact. Three kinds are not exact:
- a piece past the cap, which may meet every cell;
- a piece whose trips were merged with another piece of other trips (`Mixed`), which meets as if on every trip and covers nothing;
- a loop of more than 64 trips that does not write its whole hull.

A write that is not exact never gives `nlater`; v9 resolves the trips of a write that runs on some of them (review 9). The may-meet sets keep v7's initial values on residue-class gaps (review 5's b06, review 6's g04), but they are not as precise as v7's everywhere (review 9, t3).

1. **Hole: the merged own cells hid another trip's own write** (h1a, h1b, h1d, h1f, h1g, h1i, n04). **Fixed:** another trip's write of a read cell is compared like any other write: `nmet`, and `nlater` when it is later and exact. All seven are refused. The controls h1e (65 trips, by arithmetic, no enumeration) and h1h are refused too.
2. **Cost: per-trip own cells multiplied level by level.** **Fixed:** there are no per-trip sets. A need meets another trip's writes by the same-shape arithmetic over the offsets j, and gives at most 16 `nlater` sites. k1_own_nest_d4_t64 takes 0.001 s (v7: killed at 2 GB); k4 0.003 s (v7: killed); k3 0.001 s (v7: 5.7 s). All read at their initial value.
3. **The 4,096-run cap refused.** **Fixed:** a capped piece meets as `None`, so it is never exact. A read near it is reported (cap1, cap3_17), never refused, and never at its initial value. The same holds at any trip count, Gidney2025's prime loop of 20,980 trips included. cap3_16 (exact, 4,096 runs) stays refused.
4. **Reads in a single-arm case join** (r1, r1b, r1d) **stay reported:** a read in an arm is never firm. r1c (the read outside the arm) is refused.
5. **Cost: one tagged arm turned on a per-piece lookup.** **Fixed:** each write is placed in its piece by binary search over its shape's sorted pieces. A piece's tag, and whether its meets are exact, come from the writes in it, and differing tags make it `Mixed`. tag2shape_n4000_1 takes 7.99 s against 7.76 s for _0 (v7: 11.9 s against 7.8 s; 070b95d3: 0.18 s). What remains is finding 6 of review 7.
6. **Misstatements** (h1c, review 7's n03: "initial value", although an earlier trip writes the cells). **Fixed by 1:** both are reported.
7. **Old false refusals.**
   - f1b: the need leaves on trip 0 only, and the trips compared are the ones that exist. It reads its initial value.
   - n11c (`g(q, r)`'s own parity on c[q], then a store of c[r], called g(2, 3)): the store meets the read only if the formals coincide, which is not exact, so the read is reported.
   - n11 (called g(2, 2)) is reported too: the pair is not carried to the call site (see "Not covered").
   - f1e (65 trips) reads its initial value (v7 refused it).
   - f1a and f1c stay refused: a later round's write of c[k] meets round 0's read, an exact read before a later write.

A trip tag of this loop is now honoured for covers too: a piece that runs on some trips only covers nothing on the others, and gives no loop-carried credit.

Costs, in CPU seconds with peak footprint, from `review7/fastcap.sh` and `review8/fastcap.sh`. Footprint is sampled about once a second, so 0 MB means a run shorter than that.

| Listing | 070b95d3 | v7 | v8 |
|---|---|---|---|
| k1_own_nest_d4_t64 | 0.001 | killed at 2.9 GB | 0.001, 0 MB |
| k4_own_nest_split_twice_4x64x64x64 | 0.001 | killed at 2 GB | 0.002, 1 MB |
| k3_own_nest_d3_t64_outer_strided | 0.001 | 5.7 | 0.001, 1 MB |
| nest_d4_t64 (review 7) | 0.001 | 0.010 | 0.011, 0 MB |
| guardnest_n4000_d8 | 0.064 | 0.198 | 0.21, 0 MB |
| guard2shape_n4000 | 0.13 | 4.17 | 3.8, 0 MB |
| pa_w400_t64_n32000 | 5.46 | 7.71 | 7.2, 113 MB |
| tag2shape_n4000_1 | 0.18 | 11.9 | 7.1, 111 MB |
| twoshape_rw_n4000 | 0.17 | 12.5 | 12.3, 108 MB |

**v8 against v7.** The verdicts below move; nothing else does.

In review 8:
- refused, v7 admitted: h1a, h1b, h1d, h1f, h1g, h1i;
- reported, v7 refused: cap1, n11, n11c;
- reported, v7 said "initial value": h1c;
- initial value, v7 refused: f1b, f1e;
- k1_own_nest_d4_t64 and k4 are at their initial value (v7 ran out of memory).

In review 7: n03 moves from initial value to reported, and n04 from initial value to refused.

Reviews 1 to 6 have v7's verdicts and reports, and the 22 small points have v7's verdicts and runtimes. Every listing of reviews 4 to 8 that v8 refuses was admitted by 070b95d3, and each is a read before an exact later write: a later statement, a later trip's write (its own statement's included), or a later call's.

Tests:
- The fixture corpus (`vm_equiv` of v7 against v8, 170 pairs) shows no difference; machine points: 472 checks, 0 failures.
- VM suite: 3,776 rows and cases, 0 failures. Eight review-8 cases are added to `source_record_order.cases`.
- `read_in_gap_of_later_long_loop` (65 strided trips, refused from v3 to v7 on the conservative side) is now reported.

## The seventh review (5 November 2026), and v7

The listings and logs are in `review7/`. v7 verdicts: `compiler/_scratch/vm2-loop-credit-2026-11-04/r7_v7c.txt`.

1. **Cost: nested loops' gap lists grew with the product of their trip counts.** **Fixed:** a piece keeps at most `gap_cap` (4,096) runs of gaps. Past it, or when a loop of at most 64 trips would enumerate more, the piece may leave every cell unwritten (covers) and may write every cell (meets), the refusing side. Frames' output pieces are capped the same way. A read that only exact gaps would admit is then refused or reported: e01, e02, e03, e04 and e06 are reported, e05 refused.
2. **Cost: `pf_conditional` looked up gaps by list scan.** **Fixed:** one hash table per call.
3. **False refusal: a statement reading and writing its own cell in a loop of more than one trip** (n01, n05). **Fixed:** the cells it writes stay its own on each trip while no write of the body on another trip may meet them, by the same-shape arithmetic over j ≠ 0, or whole-loop hulls apart. They are then kept trip by trip (at most 64 trips; more: dropped, the refusing side). n01 and n05 read at their initial value; n08 (reads trip k + 1's cell) stays refused.
4. **False refusal: a residue class's writes met on every trip** (r01, r02). **Fixed:** a write piece carries a trip tag (`wtag`):
   - a residue class's is its loop symbol, modulus and class, set by `rename_summary`;
   - a case arm's, where its exact selector reads one loop index, is the trips on which the selector takes its label;
   - a frame's output piece keeps a tag only when every write in it has that tag;
   - `pf_repeat` counts the piece's cells only on those trips, and keeps the tag of another loop's symbol.
   r01 and r02 read at their initial value; r01c (the cell written later) stays refused.
5. **Hole: a case with one arm on the join path counted its arm as always run.** **Fixed:** every case join is conditional and loose (`pf_join ~case:true`), one arm or several: its writes cover nothing outside it, and its reads are never firm. With the trip tags of 4, the arm's writes meet only on its trips. So a02, a07, a08, a09, a12 and a14 are refused (no write before them may meet the cell, and a later one does); a01 reads at its initial value; a11 (a false refusal before) is reported; a06 and a10 are reported.
6. **Cost of two address shapes compared pairwise: not changed, documented.** When two parametric shapes of one register meet, the index cannot prune by number. U2's write order and U1's queries then compare a write with every write of the other shape (twoshape_rw_n4000 12.5 s against 0.17 s on 070b95d3; twoshape_noguard_n4000 2.1 s against 0.19 s). v7 adds nothing to it: its new per-piece tag lookup in `out_gaps` is skipped where no piece of the frame is tagged.

Costs (CPU-s and peak footprint on the Mac, `review7/fastcap.sh`, the three VMs one after another):

| Listing | 070b95d3 | v6 | v7 |
|---|---|---|---|
| nest_d3_t64 | 0.001, 0 MB | 0.79, 250 MB | 0.011, 0 MB |
| nest_d4_t32 | 0.001, 1 MB | 3.96, 855 MB | 0.003, 1 MB |
| nest_d4_t64 | 0.001, 1 MB | killed at 2 GB | 0.010, 0 MB |
| cost_calls4_nest_d3_t64 | 0.001, 1 MB | 3.41, 989 MB | 0.010, 0 MB |
| guard_n4000_g1 | 0.035 | 0.44 | 0.062 |
| guardnest_n4000_d8 | 0.064 | 3.51 | 0.198 |
| guard2shape_n4000 | 0.13 | 6.18 (review) | 4.17 |
| residue_body_n4000 | 0.083 | 0.91 | 0.15 |
| pa_w400_t64_n32000 | 5.46 | 7.49 | 7.71 |
| twoshape_noguard_n4000 | 0.19 | 2.14 | 2.14 |
| twoshape_rw_n4000 | 0.17 | 13.1 (review) | 12.5 |

**v7 against v6, besides these:**
- reviews 1 to 4 and 6 and the 22 small points have v6's verdicts and reports;
- review 5's a08 (a case writing one residue class, a read of the other) moves from reported to initial value, by the trip tags of 4;
- the fixture corpus (`vm_equiv`, 170 pairs) shows no difference; machine points: 472 checks, 0 failures;
- VM suite: 3,768 rows and cases, 0 failures (eight review-7 cases added to `source_record_order.cases`).

## The sixth review (4 November 2026), and v6

The listings and logs are in `review6/` (`l/`, `out/`, `r6_verdicts.txt`). v6 verdicts: `compiler/_scratch/vm2-loop-credit-2026-11-04/r6_v6b.txt`.

1. **Hole, new in v5 (rooted in v4): gaps keyed by rank and site.** Two pieces of one child with one site, after `repeat_ports`' hulls or an instantiation, shared one entry. A strided piece's gaps were then applied to a dense piece of the same site. In h01, h02 and h02b, `meets` said no write meets, and in h03 a false refusal followed. **Fixed:** a gap entry carries its piece's time as the port gives it, and is keyed by rank, piece and time, which is the index entry's own completion. Every source piece of a port is listed, a dense one with empty gaps. Entries of one key keep only the cells all of them leave (`pf_inter`), so a dense piece wins. h01, h02 and h02b are refused; h03 and h03b are "checked" (the read is covered by the dense piece); the controls h01c, h01d and h02c are refused.
2. **Hole on all VMs: a loop whose trips may not all run covered later reads** (o01, o02, op01: "checked"). **Fixed as reported:** the loop's source pieces leave every cell unwritten for covers (`pf_repeat ~every_trip`); they still meet and still keep a later read from being firm. o01 (both inputs), o01b, o02 and op01 are reported.
3. **Hole on all VMs: case arms walked in place** (a bounded case with one reachable arm, a skip-arm case) **counted their stores as covers** (sk01, sk02, sk05: "checked"). **Fixed as reported:** a statement or child walked inside such an arm records the arms that hold it (`pf_ctx`, innermost first). Its write covers only a read inside the same arms, and to the enclosing frame it leaves its cells as not written for certain (`out_gaps`). The sk-listings are reported; sk04 (a guarded store), via its guard's port, too. Jacinto2026's `jcUnlookup__s2` (the sk06 shape) stores and then reads inside one arm: covered, as before.
   - **Not refused, in 2 and 3.** Refusing sk01 or o01 needs firmness to discount a write that may not run. That is sound only when no other write on a complementary condition (a second arm, a negated guard) writes the same cell in every execution, and the conditions' correlation is not tracked. Such writes keep a read from being firm, as before; the read is reported.
4. **False refusal in v5: conditional writes dropped their exact gaps** (g03, g04: refused). **Fixed:** a gap entry has two sets: the cells a piece may leave unwritten (for covers; every cell of a conditional piece) and the cells it writes in no execution (for a write that may meet a read; a conditional piece keeps its exact gaps, `pf_conditional`). g03 and g04 are admitted at their initial value.
5. **Decision (applying the owner's rule): a statement that reads and writes the same cell** (f01: `source c[1] -> parity … -> source c[1]`, no other write) reads the value before its own write. Its own write is not a later write in the listing's order. The need keeps the cells its statement writes (`nself`), as long as no write of another rank meets them in a frame it leaves, and only on one trip of a loop. At program scope, the reading child's own write of those cells is not counted against it. f01 and f01b are admitted at their initial value; a later-listed write of the cell would still refuse.
6. **Cost (since v4, and `meets` in v5).** **Fixed:** each piece's written cells, for covers and for meets, are computed once per frame (by rank, piece and time), kept as a sorted array, and queried by binary search for the cells near a read (`cells`, `near`).

   | Listing | 070b95d3 | v4 / v5 | v6 |
   |---|---|---|---|
   | pa_w400_t64_n8000 | 1.46 s | 62.8 s | 1.95 s |
   | pa_w400_t64_n2000 | 0.35 s | 15.7 s | 0.55 s |
   | pb_w400_t64_n8000 | — | 0.88 s (v4), 5.38 s (v5) | 1.38 s |

**v6 against v5, besides these:**
- reviews 1 to 4 and the 22 small points have v5's verdicts and reports, Jacinto2026's (the sk06 shape) among them;
- review 5's b05 and b06 move from reported to initial value: a guarded or case strided write keeps its exact gaps for meeting, and the read is of a gap cell;
- the fixture corpus (`vm_equiv`, 170 pairs) shows no difference;
- VM suite: 3,760 rows and cases, 0 failures (nine review-6 cases added to `source_record_order.cases`).

## The fifth review (4 November 2026), and v4

The listings and logs are in `review5/` (`l/`, `out/`); with them the #34 review's `s34-review-2026-11-04/L/e12_ok`. v4 verdicts on all of them: `compiler/_scratch/vm2-loop-credit-2026-11-04/r5_v4b.txt` (review 4: `r4_v4.txt`). No false refusal came from v3's changes.

1. **Hole, new in v3: a loop whose step reads a bounded table.** Its regions share one owner, and v3 counted that owner's own writes as earlier, so the loop's own later-listed store hid the read (a01, a02, a02b, a06, a09: validated with bits reported). **Fixed:** a record event carries a rank for U1 (`rrank`), its owner except in a region of such a loop, which takes a rank of its own, after the regions before it (`absorb`). U1 keeps its own index of the frame's source writes by rank: a cover or an earlier write is one of a lower rank, so a region's own writes are never earlier, and an earlier region's are. Fix R and U2 compare the regions as one owner, as before. The v3 mechanism (`pf_shared`) is gone. All five are refused, as their `every` controls (a03, a07, a09c) are.
2. **The same under `--no-record-order`** (a04, a05: validated). **Fixed by 1:** refused, as a04c and a05c are.
3. **Precision: a cover lost the gaps of every write of its owner** (b10, pg_w20_t8_n20: reported). **Fixed:** `gw` is per write piece: `(piece, its gaps, exact)`. A cover is that piece less its own gaps. A frame's output gaps are computed once from the cells its writes do write (`out_gaps`): the pieces of its write port less the union of every write's written cells. That also takes in the runs clustered above 4,096 pieces, so the separate clustering rule of v3 is gone. A loop's piece over its trips: of at most 64 trips, trip by trip, its body piece less its own gaps on each trip (`pf_repeat`); of more, a piece that leaves cells between trips, or has gaps, is taken as writing none of them for certain (not exact). b10 and pg_w20 are "checked".
4. **Cost, ~cubic in v3** (pg_w200_t64_n200: 63.5 s against v2's 0.02 s). **Fixed:** a piece's written cells are computed once per frame and kept (`real`, by rank and piece), and the output gaps from one table. pg_w100_t64_n100 runs in 0.11 CPU-s, pg_w200_t64_n200 in 0.49, pp_w2000_n2000 in 0.92 (v2: 0.31).
5. **The 16-pair cap counted index entries, not cells** (c08_17, c09_17 escaped). **Fixed:** the earlier writes' cells are united where they touch, and only the runs not shown apart are counted. Above 16, the runs are taken as one hull per address shape, so a pair is decided against the hull. Both are refused, as c08_16 and c09b are.
6. **Older holes on all VMs.**
   - **a08**, a store in one class of a residue case: v4 does not say "checked". A write under a guard or in one of several alternatives (case arms, residue classes) may not run. None of its cells counts as written for a cover, and it may write any of them against firmness (`pf_conditional`). The read of c[1] is reported. Correct listings with guarded or alternative stores that cover a read are now reported, not "checked" (review 4's f05 and r01).
   - **c05**, a pair that meets only on trip 0: documented ("Not covered"), unchanged.
7. **False refusal on all VMs: a monus-bounded inner loop** (e12_ok, the shape of Jacinto2026's and Beverland2022's semiclassical readouts). **Fixed:** a loop whose trips may not all run reads nothing for certain. That covers a step loop whose trip count varies over the region, and an `every` loop of a count that may be 0 or of a count charged at its upper end (`repeat_ports ~every_trip`). Its needs leave as not read: reported, never refused. e12_ok is validated with 1 bit reported. Its written-out form is "checked": crediting such a loop per outer trip needs the loop cut where the count changes, which is not built.

Also refused by v4, as they should be, that v3 only reported: review 4's strided-hull listings h01, h01b, h02, h03, h04, h04s, h05, h05b and f04, and review 5's b01, b02b, b03, b04, b04b, b04c, b07, b07b, b08, b08b, b08c and b10b. The gaps of a strided write are now exact, so firmness counts only the cells a write writes. Reviews 1 to 3: v4 has v3's verdicts and reports on all 98. The 22 small points: v3's verdicts and runtimes; Gidney2025's two now report 37 bits (cells stored under a guard, `when source c[qecParam20 + 14]: call …`, and read by `gLoop4Step`'s parity), where v3 said "checked". The fixture corpus (`vm_equiv`, 170 pairs): no difference. VM suite: 3,749 rows and cases, 0 failures (the review-5 listings that change verdict are cases of `source_record_order.cases`).

## Not covered

- The `c` and `syndrome` registers keep fix R's convention: a read of a cell never written is admitted.
- A source read of a cell no write of the program meets is admitted at its initial value 0 (the owner's decision above). A store the compiler drops shows only in the report.
- A firm need that is a hull (a strided range of more than 64 trips, more than 256 needs united) and that a later write meets is reported, not refused.
- A read that only a write that may not run precedes (under a guard, in an arm taken in place or of several, in a loop whose trips may not all run) is reported, not refused, even with a later write of its cell: the correlation of conditions is not tracked (review 6, findings 2 and 3).
- A piece's gaps are kept to 4,096 runs. Past that, and for loops of more than 64 trips that do not write their whole hull, its meets are not known exactly: it may meet any of its cells and covers none. A read near it is reported, never refused and never at its initial value.
- Two parametric address shapes of one register are compared pairwise (review 7, finding 6).
- A write in an arm taken in place is not exact, in a loop or not: a read before it is reported, even where decision 4 of review 9 would count it as a later write (no listing of the reviews has that shape outside a loop).
- A later write that meets a read only where gadget formals coincide is not exact: the read is reported, also when the call's numbers make them coincide (review 8, n11). The pair is not carried to the call site.
- A body write on another trip of a different address shape or stride from the read's meets it when the whole-loop hulls are not apart, the statement's own write on its own trip included: the read is reported, never at its initial value.
- `nlater` keeps at most 16 sites, a strided family as its first trip: a read whose later-written cells are all covered at an enclosing frame, except on later trips, is reported.
- A source read is refused when it is dense and firm and a write listed later, run or not, has one of its cells among its exactly known cells. A need that is not shown firm and meets a write is admitted and reported in `source_record_reads`. That covers:
  - writes before it of another address shape not shown apart by the bounds or, once numbers, by gadget formals (Gidney2025's QFT);
  - a loop body writing the register in another shape;
  - parities with masks that are not constants;
  - case arms and residue classes;
  - strided reads of more than 64 trips cut by a cover.
- A loop's write over more than 64 trips that leaves cells between its trips, or has gaps, writes none of its cells for covers and may write all of them against firmness: a read of a gap cell is reported (review 5, b02).
- A write under a guard or in one alternative (a case arm, a residue class) covers nothing and may write any of its cells. A read that only such a write would cover is reported, and so is a read of a gap of such a write (b05, b06).
- A pair (`nunless`) whose sides vary with a loop index is taken over the trips as hulls: one that meets only on some trips makes the need not firm for every trip (review 5, c05: `for k < 4: call g(k)`, trips 1 to 3 read c[k] before their own store; reported).
- A loop whose trips may not all run reads nothing for certain: its reads are reported, never refused, even on the trips that do run (e12_ok's written-out form is "checked", the loop form reported).
- The cross-trip write order takes a later trip's write as issued at that trip's start, as the frame takes a port's write at its statement's start (wc1, wc3, wc7b, and their loop analogues are refused although in order).
- A port's times are per piece: the earliest read and the latest write of each piece. A piece that unites cells written at different times compares at its latest write.
- `SOURCE_RECORD_UNTRACKED` counts dropped ports of every register, and the count is not restored after an abandoned attempt of the walk (a speculative widening, a retry). Both make it broader than U1 needs. No case is known, and no stored verdict has a dropped port.
