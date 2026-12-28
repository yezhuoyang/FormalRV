# One semantics for `Circ`

`Circ` is the parametric circuit syntax of a `.prog` program. A program has one meaning: the state, matrix or
channel that its canonical path computes. A second function from `Circ` to a quantum object is a second
meaning, and a theorem about one of the two says nothing about the other. This document states the rule that
keeps the meaning unique and describes the checker that enforces it.

The two meanings can differ. `Circ.denote` erases `H` and `Rz`, and `dSem_denote_diverge_at_cif`
([TwoSemanticsBridge.lean](../Audit/Gidney2025/Semantic/Composition/TwoSemanticsBridge.lean)) proves that two
evaluators in the tree disagree on a classically controlled gate. The rule is therefore: if two evaluators
disagree, that is a defect to close, not a distinction to maintain.

## 1. The canonical path

| Step | Function | From, to |
|---|---|---|
| Elaboration | `elabAt`, equal to `Circ.instantiate` | `Circ` with parameters to ground `Circ` |
| Lowering | `Circ.toBaseCom` | ground `Circ` to `Option (BaseCom dim)` |
| Unitary fragment | `comUnitary` | `BaseCom dim` to `Option (BaseUCom dim)` |
| State | `c_eval`, `uc_eval`, `nd_eval` | density channel, matrix, branch-wise relation of the target |

[CANONICAL.md](CANONICAL.md) describes each step and its theorems. The order is fixed: `Circ.toBaseCom`
refuses `.call` and `.prim`, so elaboration runs before lowering.

The evaluators outside this path are recorded in the lists of section 5. One of them, `Circ.denote`, acts on
basis states and erases `H` and `Rz`: it maps both, and also `.prim` and `.call`, to the identity. It cannot
state a phase or a superposition.

## 2. The rule

A theorem about a program is stated about `Circ.toBaseCom` applied to the elaborated program. Its proof uses
the rules of `FormalRV/QParam/Elab.lean` and facts about the target. No other function goes from `Circ` to
something quantum: a state, a matrix, a density operator, a channel, a probability, a bit function
`Nat → Bool`, or another circuit language (`BaseUCom`, `Gate`, `EGate`, and so on).

Two classes of functions are exempt, because their results carry no state:

- static analyses: `cost?`, `wires`, `footprint`, `freeVars`, `hasCall`, `callsWellFormed`, `wireBound`;
- transformations from `Circ` to `Circ`: `instantiate`, `expand`, `substE`, `reverse`, `elimCtrl`.

## 3. The merge rule

Anything the path cannot reach is a merge to be made, never a second rail. In order of preference:

1. prove a new rule in `FormalRV/QParam/Elab.lean`;
2. extend `Circ.toBaseCom`, or prove a lemma about one of its arms;
3. add the missing function on the target side and use it from the path, as `comUnitary` does.

The same holds for an analysis. A private count or census with no theorem that links it to the shared one is
the pattern this rule forbids.

## 4. Names

- Rules about elaboration are named `elab_*`, rules about lowering `lower_*`.
- Gadget theorems are named `<gadget>_<property>`.
- A module that needs an object of the path re-exports the same constant. It does not copy the definition and
  does not give the constant a second name. Two rails under one name are as harmful as two names for one rail.

## 5. The allowlists

Functions that exist outside the rule are recorded in a list per carrier type:

| Carrier | List | Tags |
|---|---|---|
| `Circ` | [SEMANTICS_ALLOWLIST.txt](SEMANTICS_ALLOWLIST.txt) | `CANONICAL`, `CANONICAL-HELPER`, `LEGACY`, `RECORDED` |
| `QParamPPMAST` | [../QParamPPM/SEMANTICS_ALLOWLIST.txt](../QParamPPM/SEMANTICS_ALLOWLIST.txt) | `CANDIDATE`, `RECORDED`, `BUDGET` |

A list can shrink but not grow unnoticed. An entry that names no existing function is an error, so a deleted
function takes its line with it. The number of entries has a budget in the `CARRIERS` table of the checker, so
a new entry needs an edit in a second file.

## 6. The checker

```
python3 scripts/checks/check_semantics_rails.py          # exit 1 on a function that is not in the list
python3 scripts/checks/check_semantics_rails.py --list   # print every hit, listed ones included
```

| Rule | Reports |
|---|---|
| A | a `def`, `abbrev` or `instance` that takes a circuit and returns a semantic object |
| B | the same type as a field of a structure |
| C | an untyped alias of a listed function, compared on its qualified name |

The script tests its own rules on fixed samples before each run and exits with 2 when a sample gives the wrong
answer. `scripts/check_duplication.py` runs it together with the other duplication guards, in the job
`duplication-guards` of `.github/workflows/lean_action_ci.yml`. It needs no Lean build.

## Limits

- The checker reads text, not elaborated Lean. An untyped `def` whose body is an expression over a listed
  function, not a plain alias, is not reported.
- A module is in scope only when it imports the module that defines the carrier, directly or indirectly. The
  files under `scripts/` are not scanned.
- Entries tagged `RECORDED` are in use and not yet classified.
- The checker finds second meanings. It does not prove that two listed functions agree; the theorems named in
  [CANONICAL.md](CANONICAL.md) do that where they exist.
