import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 30 to 39: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_30 : compiledAt false .plainOpen iqInlinedGadgets 30 = iqArtifact.gadgets[30]? := by
  qppm_kernel_rfl

theorem pin_31 : compiledAt false .plainOpen iqInlinedGadgets 31 = iqArtifact.gadgets[31]? := by
  qppm_kernel_rfl

theorem pin_32 : compiledAt false .plainOpen iqInlinedGadgets 32 = iqArtifact.gadgets[32]? := by
  qppm_kernel_rfl

theorem pin_33 : compiledAt false .plainOpen iqInlinedGadgets 33 = iqArtifact.gadgets[33]? := by
  qppm_kernel_rfl

theorem pin_34 : compiledAt false .plainOpen iqInlinedGadgets 34 = iqArtifact.gadgets[34]? := by
  qppm_kernel_rfl

theorem pin_35 : compiledAt false .plainOpen iqInlinedGadgets 35 = iqArtifact.gadgets[35]? := by
  qppm_kernel_rfl

theorem pin_36 : compiledAt false .plainOpen iqInlinedGadgets 36 = iqArtifact.gadgets[36]? := by
  qppm_kernel_rfl

theorem pin_37 : compiledAt false .plainOpen iqInlinedGadgets 37 = iqArtifact.gadgets[37]? := by
  qppm_kernel_rfl

theorem pin_38 : compiledAt false .plainOpen iqInlinedGadgets 38 = iqArtifact.gadgets[38]? := by
  qppm_kernel_rfl

theorem pin_39 : compiledAt false .plainOpen iqInlinedGadgets 39 = iqArtifact.gadgets[39]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
