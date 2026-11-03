# VM rule proposal: a program's round of a block is that block's maintenance round

[Documentation guide](../README.md) · [Code map](../codemap/README.md)

Status: **installed for data blocks on the owner's approval ("Approve all", 2 November 2026), as one VM edit with rules 3b, 4 and the record case; patches are not credited (below).** No stored verdict uses it. The compiler side is the opt-in System option `merge-maintenance` (`Sysc_schedule.call_services`, `compiler/test/merge_maintenance.ml`); a listing compiled with it is refused by today's VM.

## Why

The VM charges every maintained block its `spec maintenance` load: each data block over the whole run, each `patch` allocation while it is live. A program that runs a block's own round, for instance the extraction rounds of a merge (`seam-rounds`) or a patch's rounds before its readout, is charged that round as well. So for the duration of the round the block's checks are paid for twice, once by the reservation and once by the program.

Pinnacle's `jonesFourT` with `seam-rounds`: each merge's trip runs four blocks' rounds at once. With the double charge no start fits: 2,032 of the 3,872 qubits/µs of routing and 5,080 of the 6,635 qubits/µs of ancilla bandwidth that the reservation of 158 blocks leaves. With `merge-maintenance` the compiler places it (contract 21,799,740 ns, against 22,478,240 ns without `seam-rounds`). The VM then refuses it with `CAPACITY_NOT_ADMITTED`: an ancilla bandwidth reservation of 208,420 against 207,295 qubits/µs. This is the guide's Pinnacle F20, the parallel extraction of the merged code.

## The rule (rule 4, opt-in)

Field `round_credit: 1 total` on `spec maintenance` (or on each `maintenance@<Code>` contract). Without the field, nothing changes.

With it, take each call of the contract's `round_body` gadget g (for a phase, that phase's round body) whose block argument names exactly one maintained block B:

- B is either a data block j, the argument literally `j * block_qubits` at the point, or a live `patch` allocation of the patch contract whose base the argument names exactly.
- Over the call's window [t, t + span(g)), B's maintenance load is not charged in the rates of a round: gates, classical data bandwidth, qubit routing bandwidth and ancilla bandwidth.
- B's decoders, factories, routes, block qubits and measure qubits stay charged.

A block is credited at most once at any instant, however many such calls overlap on it. These calls get no credit:

- a call of any other gadget;
- a call whose block argument is symbolic over more than one block, or does not start a block;
- a call on a patch outside its allocation's live interval.

## Soundness

The reservation keeps every maintained block's checks measured once per round, at its declared load. A call of the round body over B measures every check of B: the VM measures the round body against the contract, so the body is that round. Over the call's window B's checks are therefore measured by the program, and a background round of B there would measure the same checks again. B needs none, so B's maintenance in the rates of a round is not needed over that window.

The call's own use of every service is still charged, in the program's profile. At every instant the use is at most:

> the program's use, plus the load of each maintained block that no credited call covers at that instant.

That bound is what the rule charges. So no service peak the rule admits is below what the run uses.

What is not credited, and why:

- **Decoders.** The block's last background batch, from rounds before t, may still be decoding into the window. The program's decodes are charged as the program's.
- **Qubits.** The background round's measure qubits are reserved per block for the whole run, and the program's round uses ancillas of its own. Nothing claims they are shared.
- **A different code or phase.** It measures other checks, so it is not B's round.

## Cases to add with the rule (expected outcomes)

Each case is a listing as in `test/cases/idle_cadence.cases`: blocks of 2 data qubits, round 200 ns, `round_body rb(0)`, with the machine's ancilla bandwidth set one block's load below what double charging needs.

| Case | Listing | Expected |
|---|---|---|
| `credit_off` | the program calls `rb(0)` while block 0 is maintained, no `round_credit` | `CAPACITY_NOT_ADMITTED` (today's verdict) |
| `credit_on` | the same with `round_credit: 1 total` | `RESOURCE_VALIDATED`; the ancilla peak is one block's load lower |
| `credit_other_gadget` | the program calls a gadget other than `rb` with the same body over block 0 | `CAPACITY_NOT_ADMITTED` |
| `credit_symbolic_block` | `rb(2*k)` inside `for k < 2`, with k unbound at the call's window | `CAPACITY_NOT_ADMITTED` |
| `credit_unaligned` | `rb(1)`, which straddles blocks 0 and 1 | `CAPACITY_NOT_ADMITTED` |
| `credit_once` | two overlapping `rb(0)` calls | credited once: `CAPACITY_NOT_ADMITTED` where two credits would admit |
| `credit_decoders_kept` | decoders set one below what double charging needs | `CAPACITY_NOT_ADMITTED` (decoders are not credited) |
| `credit_qubits_kept` | qubits set one below the peak | `CAPACITY_NOT_ADMITTED` |
| `credit_patch_live` | a `patch` allocation, then `rb(base)` inside its live interval | `RESOURCE_VALIDATED` with the credit |
| `credit_patch_released` | `rb(base)` after the patch's release | refused as today (`USE_AFTER_RELEASE`); no credit |
| `credit_phase` | a phase contract's round body called for the base contract | no credit for the base contract |

## Cost

Like every VM edit, it changes `resource_vm.ml`, whose hash is pinned in every stored verdict, so every machine point goes through the VM again (about a CPU day). It is opt-in per listing, so no stored row changes unless its listing declares `round_credit`.

## As installed (2 November 2026)

- `round_credit: 1 total` on `spec maintenance` of one code without phases, whose blocks tile the data register; anything else is refused (`MAINTENANCE`; on another contract `SPEC_FIELD`). It is a switch the VM applies, not a model input.
- A call of the contract's `round_body` gadget whose one argument is the number j·block_qubits, j a data block, at a frame with no moved base and no charged period, is credited over its window on data[j·block_qubits] (the block's first qubit), not its whole span: that qubit is the call's alone over the window (the qubit checker), so a block is credited at most once at any instant, also between calls in different frames. A call that does not hold that qubit gets nothing.
- The credit of each of gates, classical data, routing and ancilla bandwidth is min(the block's load, the call's own charge), taken off the calling frame's profile over the window. The call's charge is held flat over its span, so the frame's demand never falls below what it was without the call, and the run is charged at least max(load, the call's use) for the block.
- Not credited: decoders, factories, qubits; a symbolic, unaligned or out-of-register block; another gadget; patches.
- **Patches are not credited**, so Pinnacle's fused merges (`seam-rounds` + `merge-maintenance`) are still refused: their patch rounds call `surfaceRoundLogicalAncilla__PinnacleGB254`, not the contract's round body, on symbolic bases, and Pinnacle's patches are maintained by `maintenance@PinnacleGB254`. Crediting them soundly needs claims carried up through summaries to the frame whose patch allocation contains them, a larger design, not built. Pinnacle F20 stays blocked.
- Cases: `ftq_vm/ocaml/test/cases/round_credit.cases` (credit on and off, another gadget, a symbolic and an unaligned block, a loop on one block, overlapping calls refused, two blocks at once, a guarded call, decoders and qubits kept, the cap by the call's charge, the field's own refusals).

## After the first independent review (2 November 2026)

- With `round_credit`, every data operand of every line of the round body must name its one formal; a round body that names a fixed data address is refused (`MAINTENANCE`), since a call would then not be the round of the block its argument names (`rv_round_body_fixed_address`).
- At a credited call, the call's data sites, merged, are exactly [j·block_qubits, (j+1)·block_qubits).

## Patch rounds (Pinnacle F20): what is missing

Pinnacle maintains its patches by `maintenance@PinnacleGB254` (`logical_ancilla: 1 total`), whose round body is the data round `surfaceRound__PinnacleGB254`; the program's patch rounds call `surfaceRoundLogicalAncilla__PinnacleGB254(dbase, abase, cbase)` on bases symbolic in the merge trips' indices, inside gadgets below the frame that requests the patch. A sound credit needs: (1) a declared patch round gadget measured against the patch contract, as the round body is against the data contract, so that a call is known to measure every check of the patch; (2) a claim, like rule 4's, carried up through calls and loops from the call (its site in the ancilla register, its window on the patch's first qubit, the load) to the frame whose `request_ancilla ... patch` allocation contains the site for every value of the indices (`contains_site` over the bounds), and applied there as the negative events, only while the allocation is live; (3) rule 4b's code for `maintenance@<Code>` contracts with patches. None of the three is built, so Pinnacle F20 stays blocked.

## The machine premise (second independent review, 2 November 2026)

The VM charges background maintenance as a constant rate per block, not as a schedule of rounds, so it cannot see a background round in flight. A credited call relies on a premise of the machine's maintenance controller, which `round_credit` declares and the VM does not check: the controller runs no background round of a block while a program round holds the block's first qubit, and a background round in flight when that window opens is stopped or done by then. Without that premise, a background round started just before the program's round would overlap it for up to one round, at one block's load more than the credited profile.

The tightening that needs no premise, starting each credit one round after the window opens, makes the rule inert: the only credited call is the round body itself, whose window is at most one round. It was tried and withdrawn. A rule that credits a run of consecutive program rounds on one block, less its first round, would need the run's rounds seen together across frames, and is not built.

