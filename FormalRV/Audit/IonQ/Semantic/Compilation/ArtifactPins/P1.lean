import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 10 to 19: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_10 : compiledAt false .plainOpen iqInlinedGadgets 10 = iqArtifact.gadgets[10]? := by
  qppm_kernel_rfl

theorem pin_11 : compiledAt false .plainOpen iqInlinedGadgets 11 = iqArtifact.gadgets[11]? := by
  qppm_kernel_rfl

theorem pin_12 : compiledAt false .plainOpen iqInlinedGadgets 12 = iqArtifact.gadgets[12]? := by
  qppm_kernel_rfl

theorem pin_13 : compiledAt false .plainOpen iqInlinedGadgets 13 = iqArtifact.gadgets[13]? := by
  qppm_kernel_rfl

theorem pin_14 : compiledAt false .plainOpen iqInlinedGadgets 14 = iqArtifact.gadgets[14]? := by
  qppm_kernel_rfl

theorem pin_15 : compiledAt false .plainOpen iqInlinedGadgets 15 = iqArtifact.gadgets[15]? := by
  qppm_kernel_rfl

theorem pin_16 : compiledAt false .plainOpen iqInlinedGadgets 16 = iqArtifact.gadgets[16]? := by
  qppm_kernel_rfl

theorem pin_17 : compiledAt false .plainOpen iqInlinedGadgets 17 = iqArtifact.gadgets[17]? := by
  qppm_kernel_rfl

theorem pin_18 : compiledAt false .plainOpen iqInlinedGadgets 18 = iqArtifact.gadgets[18]? := by
  qppm_kernel_rfl

theorem pin_19 : compiledAt false .plainOpen iqInlinedGadgets 19 = iqArtifact.gadgets[19]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
