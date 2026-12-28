# Upper and lower bounds on the runtime

A runtime stated for a system program can mean two things. An upper bound $`U`$ says that some legal schedule
finishes within $`U`$. A lower bound $`L`$ says that no legal schedule finishes before $`L`$. This page states
what each kind of claim needs, and which Lean modules of [QParamSpecSys](../../QParamSpecSys/README.md) prove
one.

## The two statements

For a program $`P`$, a machine $`M`$ and parameter values $`p`$:

| Bound | Statement | Evidence |
|---|---|---|
| Upper | There is a legal schedule $`\sigma`$ with completion time at most $`U`$ | One listing that the checker accepts |
| Lower | Every legal schedule $`\sigma`$ has completion time at least $`L`$ | A theorem about all schedules |

The best completion time lies between $`L`$ and $`U`$. If the two are equal, the schedule is optimal, provided
that both speak about the same program, machine, gadget contracts and parameters. A check of one listing never
gives a lower bound. Nor does the fact that no single operation can start earlier, because moving several
operations can still help.

For example, $`n`$ gates of 100 ns that depend on each other need at least $`100\,n`$ ns, and placing them one
after the other reaches this time. Two independent gates on a machine with two gate slots finish in 100 ns.
Their order in the file does not give a lower bound of 200 ns.

## What the modules prove

| Module or command | Kind | Statement |
|---|---|---|
| `sys_certify_resources` | Upper | The listing is legal at its printed start times. No start time is changed |
| `sys_certify_scheduled_resources` | Upper | The same after the operations are sorted by time. Start times and dependencies are kept |
| [TextResourceAudit](../../QParamSpecSys/Certificate/TextResourceAudit.lean) | Exact | The peak and the completion time of the certified schedule (`ScheduledMatches`) |
| `TextResourceAudit` | Lower | For all schedules of the same instructions: the longest operation bounds the time (`retiming_duration_floor`), and the largest single allocation bounds the qubits (`retiming_opening_floor`) |
| [ProgramResourceBounds](../../QParamSpecSys/Certificate/ProgramResourceBounds.lean) | Lower | The total work on each service is at most capacity times completion time (`every_schedule_work_floor`) |
| [Bounds](../../QParamSpecSys/Core/Bounds.lean), [BoundsProofs](../../QParamSpecSys/Core/BoundsProofs.lean) | Lower | The longest chain of dependent tasks, and work divided by capacity, bound every feasible schedule of the same tasks (`lowerBound_le_achieved`, `lowerBound_retime`) |

The lower bounds of `TextResourceAudit` and `ProgramResourceBounds` hold for every listing with the same
instructions at other start times. They use no dependencies, so they can be far below the best time.
`BoundsProofs.optimal_certificate` says that a schedule that reaches `lowerBound` is the shortest one for its
tasks.

## Loops, branches and gadgets

A lower bound for a program with loops, branches and calls has to respect these rules:

| Construct | Rule |
|---|---|
| Loop | It runs `max(hi - lo, 0)` times. Only a dependency from one trip to the next justifies adding up the trips. The printed period of a loop is a choice of the schedule |
| Branch | A bound for all executions has to hold when the body is skipped. The longest branch gives the worst case, which is another statement |
| Gadget | A runtime budget is an upper bound. It is not a minimum duration of the call |
| Reservation | A cautious reservation is safe for an upper bound. In a lower bound it counts only if every schedule has to make it |

`Schedule.Task` ([Schedule.lean](../../QParamSpecSys/Core/Schedule.lean)) does not follow these rules, because
it describes a given listing. `loopTask` takes the number of trips (at least one) times the printed period,
`callTask` takes the declared duration of the call, and `guardTask` reserves the body as if it ran. The theorems
of `BoundsProofs` are therefore about schedules of these fixed tasks.

## How it is checked

```sh
lake env lean FormalRV/QParamSpecSys/Core/BoundsProofs.lean
lake build FormalRV.QParamSpecSys.Certificate.TextResourceAudit
```

The [listings of this folder](README.md) have peaks and completion times worked out by hand.

## Limits

- No theorem says that every legal schedule of a program with loops, guards and calls corresponds to a schedule
  of its tasks. For such a program `lowerBound` is a bound for the task model, not for the program.
- `Schedule` counts five resources: gates, routes, decoders, factories and one bandwidth. The certificates count
  six services, with classical data, routing and ancilla preparation apart.
- The lower bounds are for one listing at one parameter point. There is no lower bound with free parameters.
