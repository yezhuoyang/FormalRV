import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 40 to 49: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_40 : compiledAt false .plainOpen iqInlinedGadgets 40 = iqArtifact.gadgets[40]? := by
  qppm_kernel_rfl

theorem pin_41 : compiledAt false .plainOpen iqInlinedGadgets 41 = iqArtifact.gadgets[41]? := by
  qppm_kernel_rfl

theorem pin_42 : compiledAt false .plainOpen iqInlinedGadgets 42 = iqArtifact.gadgets[42]? := by
  qppm_kernel_rfl

theorem pin_43 : compiledAt false .plainOpen iqInlinedGadgets 43 = iqArtifact.gadgets[43]? := by
  qppm_kernel_rfl

theorem pin_44 : compiledAt false .plainOpen iqInlinedGadgets 44 = iqArtifact.gadgets[44]? := by
  qppm_kernel_rfl

theorem pin_45 : compiledAt false .plainOpen iqInlinedGadgets 45 = iqArtifact.gadgets[45]? := by
  qppm_kernel_rfl

theorem pin_46 : compiledAt false .plainOpen iqInlinedGadgets 46 = iqArtifact.gadgets[46]? := by
  qppm_kernel_rfl

theorem pin_47 : compiledAt false .plainOpen iqInlinedGadgets 47 = iqArtifact.gadgets[47]? := by
  qppm_kernel_rfl

theorem pin_48 : compiledAt false .plainOpen iqInlinedGadgets 48 = iqArtifact.gadgets[48]? := by
  qppm_kernel_rfl

theorem pin_49 : compiledAt false .plainOpen iqInlinedGadgets 49 = iqArtifact.gadgets[49]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
