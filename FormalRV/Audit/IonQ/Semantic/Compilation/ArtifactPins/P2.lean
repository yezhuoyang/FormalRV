import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 20 to 29: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_20 : compiledAt false .plainOpen iqInlinedGadgets 20 = iqArtifact.gadgets[20]? := by
  qppm_kernel_rfl

theorem pin_21 : compiledAt false .plainOpen iqInlinedGadgets 21 = iqArtifact.gadgets[21]? := by
  qppm_kernel_rfl

theorem pin_22 : compiledAt false .plainOpen iqInlinedGadgets 22 = iqArtifact.gadgets[22]? := by
  qppm_kernel_rfl

theorem pin_23 : compiledAt false .plainOpen iqInlinedGadgets 23 = iqArtifact.gadgets[23]? := by
  qppm_kernel_rfl

theorem pin_24 : compiledAt false .plainOpen iqInlinedGadgets 24 = iqArtifact.gadgets[24]? := by
  qppm_kernel_rfl

theorem pin_25 : compiledAt false .plainOpen iqInlinedGadgets 25 = iqArtifact.gadgets[25]? := by
  qppm_kernel_rfl

theorem pin_26 : compiledAt false .plainOpen iqInlinedGadgets 26 = iqArtifact.gadgets[26]? := by
  qppm_kernel_rfl

theorem pin_27 : compiledAt false .plainOpen iqInlinedGadgets 27 = iqArtifact.gadgets[27]? := by
  qppm_kernel_rfl

theorem pin_28 : compiledAt false .plainOpen iqInlinedGadgets 28 = iqArtifact.gadgets[28]? := by
  qppm_kernel_rfl

theorem pin_29 : compiledAt false .plainOpen iqInlinedGadgets 29 = iqArtifact.gadgets[29]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
