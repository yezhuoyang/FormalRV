# VM rule 4: the expected time of a reactive run

[Documentation guide](../README.md) · [Code map](../codemap/README.md)

Status: installed in `ftq_vm/ocaml/resource_vm.ml` on the owner's approval ("Approve all", 2 November 2026), with the record case, rule 3b and rule 4b, as one edit; it invalidates every stored verdict, as every VM edit does. Opt-in by `--reactive-uniform`; the verdict's `reactive_expected_runtime.bands` names the bands the premise was given for. No stored row uses it.

## What it is for

A listing is a static schedule. A `when` block is reserved in full, whether its guard is taken or not ("every guarded branch reserved as taken"). The papers price outcome-dependent fix-ups at their expectation:

- Jacinto2026 F09: a correction after an injection is needed half the time, 1.5 CNOTs per Toffoli expected.
- Gidney2025 F32: the adder's phase fix-up runs half the time.
- Pinnacle F06 and F07: conditional lookups count at probability one half.

Rule 4 gives an upper bound on the **expected** time of a run on a controller that skips a block whose guard is not taken and starts what follows earlier. The worst-case verdict is unchanged; the bound is an extra field.

## The option and the field

`--reactive-uniform "c[LO:HI], m[LO:HI], ..."` declares record bands whose bits are independent fair coins, independent of the other records. This is the premise of a measured uncomputation's outcome, and of an injection's correction. It is the caller's premise, stated as an input, like a machine value.

The verdict then adds `reactive_expected_runtime`:

| Field | Meaning |
|---|---|
| `upper_bound_ns` | `T − Σ Δ_g / 2`: an upper bound on the expected time of a run |
| `saving_ns` | `Σ Δ_g / 2`, over the counted guards |
| `skipped_span_squares_ns2` | `Σ Δ_g²` |
| `tail_ns_at_1e-6` | `sqrt(Σ Δ_g² · ln 10⁶ / 2)`: with independent coins, a run exceeds `upper_bound_ns` by more than this with probability at most `10⁻⁶` (Hoeffding) |
| `guards_counted` | guards at cuts whose bit is a number in a declared band |
| `guards_at_cuts` | guards at cuts, counted or not |
| `off` | `true` when the listing declares a factory supply (see below) |

Here `T` is the verdict's `runtime_upper_bound_ns`, and `Δ_g` is the laid span of the counted guard `g`.

## Which guards count

A guard `g` counts when all of these hold:

1. **One record band.** It reads the parity of one band (`when c[a:b]:` or `when ¬c[a:b]:`, inclusive). Every bit of the band is a number once the call's arguments are substituted, and lies in a declared band. The parity of independent fair coins is a fair coin, so the guard fires with probability exactly 1/2.
2. **What a skip frees.** A skip frees the block's end `e` less the latest end of another span of its frame that starts before `e` (that span does not move, so nothing after it can). The credited spans of a frame are taken in order of start, passing over one that overlaps a span already taken, and their claims share what each frees in order. A span overlapped to its end frees nothing. The spans are every statement the frame lays: leaf operations by `interval`, and calls, loops and guards by `absorb`, from the earliest event a box charges.
3. **Laid relations that hold.** The frame has no inexact end and no slack. Statements laid from a moved or inherited base keep their order, overlaps and gaps exact (the CHAIN rule refuses one declared from an older base that could run past a newer one), so two spans' laid relation is their relation at every point of the region. The guard's own span is a number (`exact = None`): a varying span could be shorter than laid, and it would then save less.
4. **A cut all the way up.** Every enclosing frame takes it upward only through one of these, itself a cut of that frame:
   - a call statement;
   - a trip of an `every` loop walked trip by trip;
   - an `every` loop read symbolically whose trips fit its period (one region, no residue classes, no gap base, no period charged at its upper end, no slack).

   The last carries one claim per guard: the site's hull over the index, which covers every trip's bit, counted once per trip. `case` arms and the other loop forms carry no credit.

A credit is a list of `(record sites, Δ, runs)`. [`instantiate`] substitutes the sites. A claim is counted at the top only once its sites are numbers lying inside one declared band, and it saves `runs · Δ / 2`.

## Why the bound holds

**Lemma (one cut).** Let `W` occupy `[s, e)` in a valid static schedule, with every other span ending by `s` or starting at `e` or later. Move every span that starts at `e` or later earlier by `Δ = e − s`, and drop `W`. The result is a valid schedule of the run in which `W` is skipped, and it ends at `T − Δ`.

Every resource in it, at any instant `τ`, is a subset of the original's at some instant:

- Before `s`, nothing has moved.
- From `s` on, the set is the original's at `τ + Δ`, which is at least `e`. By then every span before `W` has ended, and `W`'s own events are gone.

The same argument covers each of these:

- qubits held across `W`: a block allocated before `s` and released after `e` is live at `τ` exactly when it was live at `τ + Δ`;
- gates, decoders and bandwidths, each an instantaneous reservation;
- background maintenance, a constant load over a shorter run;
- idle cadence: fewer rounds.

Order is kept. A record written before `s` is complete by `s`, which is at or before any moved read. A moved read of a record that `W` writes finds no writer. The frame table reads only earlier updates. The guard is decided at `s`, so the controller knows whether `W` is skipped before anything moves.

**Relaxed.** Other spans may overlap `W`. Let `M` be the latest end of the spans other than `W` that start before `e`, or `s` if that is later. Moving every span that starts at `e` or later earlier by `e − M` is again valid, by the same argument: what is not moved has ended by `M`, and what is moved starts at `M` or later. The run then ends at most at `T − (e − M)`. Above `W`'s frame, a span `X` that carries a claim frees the tail `[e_X − Δ, e_X)`, and its frame applies the same rule to it. The claims of one span share what it frees, in order, so the total freed for any set of skipped claims is at most the minimum of their sum and what the span frees. The expectation stays a sum.

**Several cuts.** Counted cuts are disjoint, since each is a cut of the others. Taken in order, skipping one leaves the later ones cuts of the moved schedule with the same `Δ`, because what follows moves rigidly. So for every pattern of outcomes, `T(outcome) = T − Σ_{g skipped} Δ_g`.

**Expectation.** `E[T] = T − Σ_g Pr[g skipped] · Δ_g = T − Σ_g Δ_g / 2`. Only each guard's marginal enters, so the expectation needs no independence. Guards that do not count are reserved as before, so the bound only gets looser.

**Tail.** With the coins independent, `T − E[T] = Σ_g (1/2 − X_g) Δ_g` for independent Bernoulli(1/2) `X_g`. Hoeffding's inequality gives the field `tail_ns_at_1e-6`.

**Symbolic loops.** Trips that fit the period never overlap, so a guard that is a cut of its trip is a cut of the loop's span. Skipping it in trip `k` moves the rest of trip `k` and every later trip earlier by `Δ`, by the lemma, so the loop's trips compose like the cuts above. The claim's hull lies inside the band only when every trip's bit does.

**Loops walked trip by trip.** Under the option, an `every` loop with these properties is walked trip by trip, each trip with its index bound to a number:
- numeric bounds;
- at most 4,096 trips;
- in a frame at fixed times;
- every trip no longer than the period.

This is the step loop's address fallback, `per_trip`, and it runs every check. Each trip is a span of the parent at `offset + start`. Any refusal, or a trip longer than the period, restores the frame and the loop is read as before, with no credit. The worst-case `runtime_upper_bound_ns` of a run with the option comes from this walk, so it can differ from the default verdict's.

**Factory supply.** A supply contract's slot windows are not kept by the shift: a request moved earlier could find no slot. A listing that declares one gets no credit (`off: true`). Rule 2's own lemma would have to be re-proved for a shifted schedule first.

## What it does not claim

- **The premise is the caller's.** That a declared band's bits are fair coins is not checked. Under the stochastic fault model an outcome can be biased, by at most the faults' budget; that is not charged here.
- **No other policy.** The bound is for this controller: skip, then shift by the cut. A controller that also starts work into gaps that are not cuts could do better, and is not covered.
- **Shapes with no credit:** calls walked in a widened region, guards inside loops read symbolically, and guards on several records. All are charged worst case.
- **No Lean proof.** The lemma above is argued here and tested in `ftq_vm/ocaml/test/cases/reactive_time.cases` (15 cases).

## As installed after the first independent review (2 November 2026)

The review found eight holes and two false refusals; each listing is a case in `ftq_vm/ocaml/test/cases/review_r5.cases`.

- **A pass of its own.** `--reactive-uniform` never changes the verdict. The VM computes the verdict exactly as without the option (the bands are set aside), then runs itself again with the internal `--reactive-pass T`, T the verdict's runtime, and that run prints only the `reactive_expected_runtime` object: `status` COMPUTED (`upper_bound_ns`, at most T; `saving_ns` against T; `second_pass_runtime_ns`; the counts; `bands`), REFUSED (the second walk's own refusal, with its code: the verdict stands and no bound is given) or NOT_COMPUTED. The two walks share no state. This removes the verdict changes the review found (a trip-by-trip walk that ignored a charged period, a walk that validated `rb(2*k)` with a credit, a flat-lifetime refusal under the option).
- **Charged periods.** An `every` loop whose period is charged at its upper end is never walked trip by trip.
- **Where the freed region starts.** A claim carries the offset at which the region its skip frees starts in its frame (0 at the guard; carried through calls, symbolic loops, whose earliest trip it keeps, and walked trips). A frame keeps a claim of span X only if every other span that starts before X ends has ended by X's start plus that offset, and every record event of another owner issued before X ends (write, decode or read) is complete by then; what a skip moves can then meet nothing of a sibling still open.
- **Surely written bits.** A guard claims only when its bits are written by a statement of its own frame and by no child of it (a guarded or called writer may not run, or may write again): a bit that a skipped guard did not write is no coin.
- **No tail figure.** `tail_ns_at_1e-6` is dropped: guards on shared bits are not independent.

## After the second independent review (2 November 2026)

A guard's bits count as surely written only by a statement of its own frame that no arm a run may skip encloses (a one-arm or skip-arm `case` over a table the VM knows by its bounds, inside a loop or not), and whose write completes by the guard's start; a write after the guard's read, or one inside such an arm, gives no claim (`review_r5b.cases`: `rv2_write_after_read`, `rv2_skiparm_writer`, `rv2_onearm_writer`, `rv2_loop_writer`).
