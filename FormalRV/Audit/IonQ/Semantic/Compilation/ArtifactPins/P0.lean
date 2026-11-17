import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 0 to 9: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_0 : compiledAt false .plainOpen iqInlinedGadgets 0 = iqArtifact.gadgets[0]? := by
  qppm_kernel_rfl

theorem pin_1 : compiledAt false .plainOpen iqInlinedGadgets 1 = iqArtifact.gadgets[1]? := by
  qppm_kernel_rfl

theorem pin_2 : compiledAt false .plainOpen iqInlinedGadgets 2 = iqArtifact.gadgets[2]? := by
  qppm_kernel_rfl

theorem pin_3 : compiledAt false .plainOpen iqInlinedGadgets 3 = iqArtifact.gadgets[3]? := by
  qppm_kernel_rfl

theorem pin_4 : compiledAt false .plainOpen iqInlinedGadgets 4 = iqArtifact.gadgets[4]? := by
  qppm_kernel_rfl

theorem pin_5 : compiledAt false .plainOpen iqInlinedGadgets 5 = iqArtifact.gadgets[5]? := by
  qppm_kernel_rfl

theorem pin_6 : compiledAt false .plainOpen iqInlinedGadgets 6 = iqArtifact.gadgets[6]? := by
  qppm_kernel_rfl

theorem pin_7 : compiledAt false .plainOpen iqInlinedGadgets 7 = iqArtifact.gadgets[7]? := by
  qppm_kernel_rfl

theorem pin_8 : compiledAt false .plainOpen iqInlinedGadgets 8 = iqArtifact.gadgets[8]? := by
  qppm_kernel_rfl

theorem pin_9 : compiledAt false .plainOpen iqInlinedGadgets 9 = iqArtifact.gadgets[9]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
