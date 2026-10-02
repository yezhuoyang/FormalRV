# Power-product and release coherent row migration

This is preparation outside the frozen fourth-loop aggregate. The current source rows are
unchanged. The helper checks below do not implement a new parsed row and do not add a
checkpoint or an implementation-census count.

The current `powerProduct` clause quantifies a fixed address and a selected output bit. Its
lowered command has a checked coherent action, but that alone does not make the source row
usable on the fourth loop's arbitrary amplitude family. The `powerProductRelease` source
clause likewise fixes one address. Neither missing coherent contract is a paper-circuit bug.
The migration is a strengthening of the authored state contracts; no body, requirement,
resource column or outcome bound should be removed or weakened.

## Families and scope

`HoareProductFamily` models the two sums using the existing assertion semantics. Its index
is `(z, a)` and its amplitude index is `z + 2^scope * a`. The spectator writer comes first,
then the address writer, then the product writer. The latter writes either zero or the
existing source expression `Σ S < 2^k . ppSpec(k, a, S)*2^S`. The word is the complete tree of
selected-bit monomials, including its constant-one root; it is not a one-hot encoding.

For preparation use `scope = dim`: arbitrary spectators on every physical wire are retained.
The proposed source columns, after source migration and refresh, are:

```
∀α .
  requires  0 < k ∧ addrBase + k ≤ ppBase ∧ ppBase + 2^k ≤ dim
  assumes   {{ Σ z < 2^dim . (Σ a < 2^k . α(z + 2^dim*a) *
                 (|z⟩_q[0, dim) ⊗ |a⟩_q[addrBase, addrBase + k)
                  ⊗ |0⟩_q[ppBase, ppBase + 2^k))) }}
  ensures   {{ Σ z < 2^dim . (Σ a < 2^k . α(z + 2^dim*a) *
                 (|z⟩_q[0, dim) ⊗ |a⟩_q[addrBase, addrBase + k)
                  ⊗ |(Σ S < 2^k . ppSpec(k, a, S)*2^S)⟩_q[ppBase, ppBase + 2^k))) }}
  outcomes  none
```

For release use `scope = cb`. The input additionally names the fresh physical record band;
the output omits it. A full `dim` spectator band on output would name the measured records
and wrongly demand their restoration. Spectators above the local footprint must instead be
handled by the maintained local Block rule. The proposed columns are:

```
∀α .
  requires  addrBase + k ≤ ppBase ∧ ppBase + 2^k ≤ cb
            ∧ cb + (2^k - k - 1) ≤ dim
  assumes   {{ Σ z < 2^cb . (Σ a < 2^k . α(z + 2^cb*a) *
                 (|z⟩_q[0, cb) ⊗ |a⟩_q[addrBase, addrBase + k)
                  ⊗ |(Σ S < 2^k . ppSpec(k, a, S)*2^S)⟩_q[ppBase, ppBase + 2^k)
                  ⊗ |0⟩_q[cb, cb + (2^k - k - 1)))) }}
  ensures   {{ Σ z < 2^cb . (Σ a < 2^k . α(z + 2^cb*a) *
                 (|z⟩_q[0, cb) ⊗ |a⟩_q[addrBase, addrBase + k)
                  ⊗ |0⟩_q[ppBase, ppBase + 2^k))) }}
  outcomes  none
```

These are proposed source text, not installed or parser-validated clauses. The release
continues to support `k = 0`. No input normalization or nonzero-amplitude assumption is added.
The family labels can repeat because later writers overwrite parts of `z`; caller adapters
must use fiber amplitudes, as the checked lookup and masked-phase consumers do.

## Proof and integration boundaries

`HoareProductFamilyChannels.compute_prepared` applies the existing lowered preparation
channel to the finite writer family. Its release counterpart first preserves the exact
normalized record mixture and only then forgets a list containing all release records.
`HoareProductReleaseFamily` makes the fresh-record assertion explicit and connects the
release's pre/post writer families to that marginal. These lemmas use the existing `c_eval`,
`Ket.toVec`, `basisOf`, record mixture and reset-based `forgetRest`.

Source binding, Block/locality wrappers, callee consumers and actual fourth-step use remain
to be proved. In particular, a new row proof cannot merely cite these raw channel lemmas at
the parent level; the parent must consume supplied callee Blocks through a separate adapter.

The current literal cross-paper equality
`TransplantedLeafSpecs.powerProduct_matches_ge2021` pins the old per-bit assertions. Changing
only Gidney's row will invalidate that equality and its old `powerProduct_transport` proof.
`HoareLeafContracts` and `Audit.HoarePowerProductContracts` must be migrated together, and
CainXu's old basis proof must continue to use its own actual parsed row. Recover the older
fixed-address/per-bit support consequences from the coherent family where they are needed;
do not keep a stale equality or count a theorem of the old row as the new implementation.
Alternatively migrate the shared paper rows together with all their source-bound wrappers.

After any actual `.prog` edit, run the source-aware refresh for every affected paper before
an aggregate build. Freeze and rehash the new complete import closure, rerun actual bindings
and the implementation/consumption census, then update the ledger and gap map. The current
aggregate build and the queued normal helper build retain priority and must not overlap any
new cache-mutating build. No source edit or refresh is performed by this design note.

## Product and release writer families checked (2026-09-16)

`HoareProductFamily`, `HoareProductFamilyChannels` and `HoareProductReleaseFamily` pass
21 clean checks and five dependency gates with zero missing gates. The preparation channel
maps the arbitrary spectator/amplitude family from a zero product band to its full monomial
word. The release family explicitly names fresh records, preserves its corrected record
mixture, and forgets those records only at the marginal boundary. Width zero and arbitrary,
including zero, amplitudes remain supported. No normalization premise is added.

Evidence: `tmp/product-family-preparation-validation.json`; all three source files and 705
immutable imports match the read-only check. These modules are outside the aggregate and
are preparation lemmas, not new parsed source rows or recursive-use edges. They reuse the
existing assertion semantics and lowered channels. The `.prog` rows, source binding,
Block/locality wrappers, basis consequences and caller consumers still need migration.
See `GidneyProductCoherentMigration_2026_09_16.md`, which records the required spectator ranges
and the old cross-paper field-equality wrappers that cannot remain unchanged after migration.

The draft errors were proof engineering: constant-zero writers use a fold distinct from
`writeBits 0`, one equality was reversed, and an arithmetic tactic needed the existing
positivity of `2^k` made explicit. They required no assertion weakening or new axiom. These
are not paper bugs. The normal helper batch now queues 36 modules, 179 clean checks,
52 dependency gates and 48 use gates behind the live aggregate build in session 23494.
The queue runner remains session 99453; do not start a second helper build. No new source
row, parser edit, outcome change, census count or checkpoint is claimed.

## Product and release local row templates checked (2026-09-16)

The five product-family modules now pass 32 clean checks and eight dependency gates, with
zero missing gates. `HoareProductFamilyFootprint` proves the exact assertion footprints.
`HoareProductFamilyRows` lifts both prepared channel results to local `BlockAt` templates
using the maintained reset-frame rule. Preparation names the complete physical spectator
range. Release names its fresh records only on input and proves the command avoids every
unnamed input wire. Its output names no additional wires. The proofs preserve arbitrary
surrounding states and width-zero release, without a normalization assumption.

These templates take a `SpecBlock` and its pre/post field equalities as hypotheses. They do
not manufacture a specification or implement a new parsed row. The actual `.prog` upgrades,
field bindings, source guards/binders, basis consequences and caller consumption still
remain. Evidence: `tmp/product-local-rows-validation.json`; all five sources and 705 immutable
imports match. They remain outside the frozen aggregate. The normal helper queue now has
38 modules, 190 clean checks, 55 dependency gates and 48 use gates; its build is still
sequenced after the aggregate. No implementation-census count or checkpoint changes here.

The footprint fixes only reconcile the existing complex-valued sum ranges with natural
indices, Boolean association and numeric evaluation. They require no new source premise,
axiom or circuit change and are proof-engineering fixes rather than paper bugs.

## Product-row consumer templates and future-record retention checked (2026-09-16)

`HoareProductFamilyConsume` uses a supplied local row at each amplitude instantiation to
determine its output on arbitrary finite coherent families. Fiber amplitudes preserve
interference between repeated labels. The preparation conclusion is a full channel equality;
the release conclusion initially forgets every wire at or above the record base.

`HoareProductReleaseConsume` shrinks that release discard set to the actual record band.
It applies the existing `marginal_pair_retain_spectators` rule: later wires are initially
and finally zero in the represented family, and the actual command avoids them. The
structural avoidance proof uses the existing lowered release footprint. It does not use
the release channel implementation to infer the output. Contract-use gates check all three
consumer endpoints use their supplied row. Dependency gates exclude the raw preparation
and release channels and their prepared-row implementation theorems.

The six-module read-only check passes 37 clean checks, ten dependency gates and three use
gates, with zero missing gates. Evidence: `tmp/product-consumer-preparation-validation.json`;
all six source inputs and 705 immutable imports match. The separately checked local-row
implementation templates remain recorded in `tmp/product-local-rows-validation.json`.

These consumers still take source field equalities and instantiated `BlockAt` rows as
hypotheses. The actual `.prog` migration, guard/binder discharge, parsed-call binding and
fourth-loop instantiation remain open. No new parsed implementation or parent-consumption
census edge is claimed. The normal helper queue has 40 modules, 199 clean checks,
59 dependency gates and 51 use gates, sequenced after the current aggregate build.
No circuit, success bound, parser or canonical `.prog` bytes changed in this preparation.

## Complete candidate source rows checked, not installed (2026-09-16)

`tmp/product-source-draft/Gidney2025.txt` is a complete uninstalled candidate of the canonical
program. Only the two product spec blocks change. The maintained source loader and parsers
read this candidate directly; `qparmspec_def`, `qparmspec_defs` and `prog_env` produce the
obligations, definition environment and gadget environment used by `ProductSourceRows.lean`.
The coherent product and release Blocks discharge their own parsed amplitude binders and
guards, and both endpoint theorems bind the actual candidate gadget call. No separate table
or guard-law hypothesis is left in these candidate row endpoints.

The combined check passes 44 clean checks and ten dependency gates, with zero missing gates.
Six source modules, the candidate text and all 705 immutable imports match their frozen
hashes. Parsed equalities confirm both original guards, outcomes, resources and declared
widths are unchanged; the complete parsed definition and gadget environments also agree.
Evidence: `tmp/product-source-draft/validation.json`. This is a candidate proof, not an
installed canonical row, aggregate checkpoint or implementation-census claim.

Installation is not ready. The current product family imports the release source-row module
for numeric support. Before replacing that module with its coherent row, move the reusable
numeric writer/cell/width/lowering facts to a support module while retaining their namespace
and proof gates, then point the family at that support module. Replace the obsolete
`powerProduct_matches_ge2021`, `g25_powerProduct_row` and `powerProduct_transport` basis-field
wrappers together with their callers. Keep every actual parsed row implementation covered.

CainXu has two affected dependencies: its prepared product wrapper and its universal release
wrapper. `CainXu2026.HoarePowerProductRelease.parsed_block` currently transports the entire
older Gidney release row by field equality. It cannot remain unchanged after Gidney's coherent
migration. A separate uninstalled CainXu basis adapter is being checked from the numeric
lowered leaf, using CainXu's own parsed clause; it must not depend on the migrated Gidney row.
The canonical `.prog` files remain unchanged. Install all wrappers together, run source-aware
refresh, and revalidate the complete aggregate/bindings/census before claiming migration.

## CainXu release-row migration adapter checked (2026-09-16)

The uninstalled `tmp/product-source-draft/CainReleaseBasis.lean` proves CainXu's existing
canonical release row and its actual parsed call independently of Gidney's release state
row. It uses the already checked numeric lowered leaf, its writer facts, and agreement of
the reachable definitions. All eight clean checks and the dependency gate pass. That gate
excludes Gidney's release Block, prepared local-row implementation and source-bound guard
theorem. The candidate parses CainXu's own `CainXu2026.prog` clause directly.

Evidence: `tmp/product-source-draft/cain-release-validation.json`; the source draft, canonical
CainXu source and 705 immutable imports match. This preserves an existing basis contract
during Gidney migration; it does not establish complete coherent recursion for CainXu and
does not change a census count. The live wrapper remains unchanged until coordinated install.

## Numeric support extraction checked (2026-09-17)

The uninstalled release support module retains the original numeric writer, width, cell and
lowering proof bodies in their original namespace. Its six clean checks and dependency gate
pass, with unchanged frozen imports and source inputs. Evidence:
`tmp/product-source-draft/support-validation.json`. It will break the potential import cycle
between the product family and the new coherent release row. No canonical row changed here.

A fresh caller search also resolves the CainXu product dependency: its prepared product
adapter has no external proof callers. CainXu already has its own universal parsed product
Block in `Audit.HoarePowerProductContracts`, derived directly from GE2021's actual row.
During migration, retire the unused old prepared adapter while retaining CainXu's source
bindings, definition agreement and universal Block. Its release wrapper still needs the
separately checked independent adapter. Both canonical CainXu rows remain implemented;
these wrapper changes must be installed together and confirmed by a new aggregate census.

## Coordinated product migration and source consumers checked (2026-09-17)

The complete candidate now passes a combined check of 16 modules: 84 clean
checks, 22 dependency gates and 7 contract-use
gates, with no missing gate and unchanged inputs and 523 frozen imports.
The 12-file migration includes both coherent Gidney source rows, numeric-support extraction,
obsolete basis-field transport removal and both affected CainXu wrappers. The existing
CainXu universal product proof and its independently proved release row remain attached to
their own unchanged source clauses. The candidate's import graph is acyclic (539 modules).

`HoareProductSuperpositionConsume` embeds arbitrary finite caller families, preserving repeated
label interference. `HoareProductSourceConsume` consumes the actual parsed candidate rows at
their amplitude binders and proves their own unchanged requires clauses from the layout.
Its dependency gates exclude the row implementation and raw channel theorems; both row
arguments pass contract-use checks. Release keeps the actual record band and requires the
explicit future-record cleanliness used by its checked marginal-retention rule.

Evidence: `tmp/product-source-draft/integration-validation.json`. This is a source-bound
candidate check, not a canonical migration or an aggregate/census milestone. Installation
must copy the coordinated replacements together, refresh all source readers and run the
aggregate, fresh bindings/census and final live rehash. The fourth-step parent still needs
instantiation of these product consumers and composition of their release marginals.
The conditional-ensures extension and A2 remain uninstalled. No success bound was weakened.

The first candidate check exposed a fresh-constant unfolding issue in the CainXu wrapper
and a private helper collision in the combined driver. Both were repaired before this pass.
These were proof/module engineering issues; they do not establish a paper bug.

## Product action adapters checked; caller specialization drafted (2026-09-17)

`HoareProductActionConsume` consumes the actual coherent source rows and presents their
specified outputs in the existing caller action notation. Four clean checks, two dependency
gates and two contract-use gates pass with 523 immutable imports and unchanged inputs.
The gates exclude raw product/release channel proofs and the source-row implementations.
Evidence: `tmp/product-source-draft/action-consume-validation.json`. This helper is outside
the aggregate; it does not yet establish a new parent-consumption census edge.

Four further modules draft the fourth-step specializations and tail composition. They have
not yet compiled. Their release consumer uses the specified marginal, then commutes record
forgetting through commands that avoid those records; it does not infer a full record mixture
from a marginal row. Future wires must be zero for the checked retention rule. The actual
prepared fourth-step family has spectator words bounded by `2^cb`, supplying exactly that
fact. The general old channel helper allows arbitrary future spectators, so the new source
wrapper must use the bounded prepared family and then its existing local frame. No future-zero
guard is to be added to the parsed source. This is a caller-proof scope issue, not a paper bug.

The canonical coherent product/release source migration is installed and its source-aware
aggregate pipeline is running in session 42051 (`tmp/product-integrated-run.log`). The prior
phase integration passed 4731 jobs and its fresh census and root/snapshot rehash; Gidney's
consumed count is 19/48. Product migration has no aggregate milestone until its new pipeline
passes. A guarded recorder is ready at `tmp/record_product_migration.py`.

The conditional-ensures candidate is being checked with the complete AST-dependent source
closure (45 modules), read-only and outside the installed framework. Its parser, source-owned
row judgments and full judgment remain uninstalled. The census classifier now rejects malformed
JSON records and missing row inventory, and its seven classification fixtures pass; this is
not an actual conditional implementation census. The user-selected route remains conditional
ensures. Repair A2 is still unapplied, `.qppm` is untouched and success bounds are unchanged.

**Current validated continuation of checkpoint eleven (2026-09-17):** the two
Gidney product rows now quantify arbitrary spectator amplitudes, and their actual parsed
calls have checked implementations. Both affected CainXu rows still have implementations
bound to their own unchanged source clauses. Guards, gadget bodies, resources and outcomes
are unchanged. The source-aware aggregate and extra source-consumer target passed
4741 jobs over 1315 frozen inputs (1311 aggregate),
with 84 clean checks, 22 dependency gates and
7 use gates in the migration modules; none is missing.
Fresh bindings/census and live/snapshot rehashes passed. Gidney has 49 rows,
48 with implementations, 34
call-bound and 19/48 consumed. Its only row without
an implementation theorem is `gApproxModexp`. These counts do not establish complete recursive
adequacy or final outcomes. The fourth-step product/release caller adapters remain outside
the aggregate; conditional third-loop rows, readouts and repair A2 remain open.
Evidence: `tmp/product-integrated-validation.json`, the fresh implementation census and
post-census rehash. No `.qppm` edit or success-bound weakening occurred.

**Current validated continuation of checkpoint eleven (2026-09-17):** the actual
parsed fourth-step proof now consumes the coherent product and release rows for both halves,
in addition to its arithmetic and masked-phase rows. The fourth-loop parent still consumes
the coherent step. Release rows compose through their marginals, and the parsed prepared
spectator family supplies the clean future wires without any new source guard.
The aggregate passed 4748 jobs over 1322 frozen inputs, with
33 clean checks, 15 dependency gates and
9 use gates in the eight integration modules; none is missing.
Fresh bindings/census and live/snapshot hashes passed. Gidney has 49 rows,
48 with implementation theorems,
34 call-bound and 21/48
consumed. The census confirms `gLoop4Step` consumes `powerProduct` and `powerProductRelease`.
Its only row without an implementation theorem is `gApproxModexp`; these presence counts
do not establish full semantic adequacy. Readout consumption, conditional third-loop rows,
repair A2 and final outcomes remain open. No source clause, circuit, success bound or `.qppm`
changed in this caller integration. Evidence: `tmp/l4product-callers-integrated-validation.json`,
the fresh census and post-census rehash.
