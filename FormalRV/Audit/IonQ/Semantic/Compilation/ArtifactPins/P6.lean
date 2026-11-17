import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 60 to 69: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_60 : compiledAt false .plainOpen iqInlinedGadgets 60 = iqArtifact.gadgets[60]? := by
  qppm_kernel_rfl

theorem pin_61 : compiledAt false .plainOpen iqInlinedGadgets 61 = iqArtifact.gadgets[61]? := by
  qppm_kernel_rfl

theorem pin_62 : compiledAt false .plainOpen iqInlinedGadgets 62 = iqArtifact.gadgets[62]? := by
  qppm_kernel_rfl

theorem pin_63 : compiledAt false .plainOpen iqInlinedGadgets 63 = iqArtifact.gadgets[63]? := by
  qppm_kernel_rfl

theorem pin_64 : compiledAt false .plainOpen iqInlinedGadgets 64 = iqArtifact.gadgets[64]? := by
  qppm_kernel_rfl

theorem pin_65 : compiledAt false .plainOpen iqInlinedGadgets 65 = iqArtifact.gadgets[65]? := by
  qppm_kernel_rfl

theorem pin_66 : compiledAt false .plainOpen iqInlinedGadgets 66 = iqArtifact.gadgets[66]? := by
  qppm_kernel_rfl

theorem pin_67 : compiledAt false .plainOpen iqInlinedGadgets 67 = iqArtifact.gadgets[67]? := by
  qppm_kernel_rfl

theorem pin_68 : compiledAt false .plainOpen iqInlinedGadgets 68 = iqArtifact.gadgets[68]? := by
  qppm_kernel_rfl

theorem pin_69 : compiledAt false .plainOpen iqInlinedGadgets 69 = iqArtifact.gadgets[69]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
