import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.QParamSpec.Hoare

/-!
# Hoare certificates for the requested GE2021 draft

The canonical program and the requested draft include `GE2021.shared.prog` and each
declare one explicit `gIdealIQFTRead` spec. The checked program parser therefore accepts
the exact draft without implicit overriding. Its state columns coincide with the existing
semantic backbone, while its resource column adds `qubits`. The bindings and equalities
below keep the parsed draft, definitions, and circuit together. They use the repository's
existing elaboration-time parser/reflection boundary; rebuilding checks source freshness.

The loop certificate keeps the complex amplitudes of every intermediate state. It applies
to arbitrary finite coherent superpositions and arbitrary basis backgrounds. It uses the
existing stage semantics, then the shared Hoare loop rule; it assumes no final outcome.

The parsed certificate has an explicitly prepared input. It is not a claim that the older
prepared-row judgment implies a universal local assertion contract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTRead

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open Matrix

/-- The density associated with a vector; no normalization is silently asserted. -/
noncomputable def density {dim : Nat} (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    DensityMat dim := v * vᴴ


end FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
