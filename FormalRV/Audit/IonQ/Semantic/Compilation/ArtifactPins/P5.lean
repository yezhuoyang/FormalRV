import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 50 to 59: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_50 : compiledAt false .plainOpen iqInlinedGadgets 50 = iqArtifact.gadgets[50]? := by
  qppm_kernel_rfl

theorem pin_51 : compiledAt false .plainOpen iqInlinedGadgets 51 = iqArtifact.gadgets[51]? := by
  qppm_kernel_rfl

theorem pin_52 : compiledAt false .plainOpen iqInlinedGadgets 52 = iqArtifact.gadgets[52]? := by
  qppm_kernel_rfl

theorem pin_53 : compiledAt false .plainOpen iqInlinedGadgets 53 = iqArtifact.gadgets[53]? := by
  qppm_kernel_rfl

theorem pin_54 : compiledAt false .plainOpen iqInlinedGadgets 54 = iqArtifact.gadgets[54]? := by
  qppm_kernel_rfl

theorem pin_55 : compiledAt false .plainOpen iqInlinedGadgets 55 = iqArtifact.gadgets[55]? := by
  qppm_kernel_rfl

theorem pin_56 : compiledAt false .plainOpen iqInlinedGadgets 56 = iqArtifact.gadgets[56]? := by
  qppm_kernel_rfl

theorem pin_57 : compiledAt false .plainOpen iqInlinedGadgets 57 = iqArtifact.gadgets[57]? := by
  qppm_kernel_rfl

theorem pin_58 : compiledAt false .plainOpen iqInlinedGadgets 58 = iqArtifact.gadgets[58]? := by
  qppm_kernel_rfl

theorem pin_59 : compiledAt false .plainOpen iqInlinedGadgets 59 = iqArtifact.gadgets[59]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
