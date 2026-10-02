# Concrete application of the canonical GE source contract

`GidneyEkera2021/HoareSourceWitness.lean` connects the existing constructive N = 437
fixture to `HoareSourceSemantic.canonical_program_semantic_row`. It reuses
`TableContractRegression.params`, `context`, `arrays`, `truthAt`, `phaseAt`, and the
checked proof of the actual parsed top requirement. There is no copied requirement,
replacement truth/phase table, or independent execution model.

The binding lemmas prove that `ctxOf` and the actual circuit's `GExpr.eval` read the
same scalar values. Array presence and all array reads agree on both sides. The
physical record origin comes from the parsed `q: ctrl + 1` declaration through `ctxOf`:
it is 412. The source variable `recBase` is 403 and names the distinct quantum copy band.
Both values are checked explicitly to prevent these two coordinate systems from being
confused again.

`canonical_437_semantic_row` exhibits the actual canonical `geProgC` lowering at elaboration
fuel 47 and dimension 5853, with its complete parsed semantic contract, retaining the
actual binders through `underBinders`, evaluated at fuel 64. The previous per-context
`canonical_437_semantic` helper remains available. The proof instantiates the maintained
source theorem with F = 58, rather than evaluating
the enormous quantum matrix. `physical_input_exists` constructs a valid normalized
all-zero state satisfying the exact parsed assumption. `canonical_437_nonvacuous` combines
the inhabited numeric requirement, inhabited physical input assertion, and actual source
lowering with the complete contract. Thus this is a concrete application of the source
correctness proof, beyond a standalone input-table certificate.

Ordinary integration passed in `hoare-source-witness-cain-build.log` (4,077 jobs),
including all thirteen witness gates and the three public source-interface gates.
Every dependency uses only the permitted standard
axioms (`propext`, `Quot.sound`, `Classical.choice`); the declaration-width pin needs none.
No `.prog`, grammar, `.qppm`, or compiler file changed in this adapter task.
