import FormalRV.Audit.IonQ.Semantic.Compilation.Artifact

/-!
# `IonQ.qppm`, gadgets 70 to 79: each is the compilation of the inlined source gadget

One kernel check a gadget (`compiledAt`: the pass chain with the plain-CCZ form and its open
windows on the inlined body, printed, against the stored gadget at the same position).  The pins
are spread over files of ten because a worker keeps what each check allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

theorem pin_70 : compiledAt false .plainOpen iqInlinedGadgets 70 = iqArtifact.gadgets[70]? := by
  qppm_kernel_rfl

theorem pin_71 : compiledAt false .plainOpen iqInlinedGadgets 71 = iqArtifact.gadgets[71]? := by
  qppm_kernel_rfl

theorem pin_72 : compiledAt false .plainOpen iqInlinedGadgets 72 = iqArtifact.gadgets[72]? := by
  qppm_kernel_rfl

theorem pin_73 : compiledAt false .plainOpen iqInlinedGadgets 73 = iqArtifact.gadgets[73]? := by
  qppm_kernel_rfl

theorem pin_74 : compiledAt false .plainOpen iqInlinedGadgets 74 = iqArtifact.gadgets[74]? := by
  qppm_kernel_rfl

theorem pin_75 : compiledAt false .plainOpen iqInlinedGadgets 75 = iqArtifact.gadgets[75]? := by
  qppm_kernel_rfl

theorem pin_76 : compiledAt false .plainOpen iqInlinedGadgets 76 = iqArtifact.gadgets[76]? := by
  qppm_kernel_rfl

theorem pin_77 : compiledAt false .plainOpen iqInlinedGadgets 77 = iqArtifact.gadgets[77]? := by
  qppm_kernel_rfl

theorem pin_78 : compiledAt false .plainOpen iqInlinedGadgets 78 = iqArtifact.gadgets[78]? := by
  qppm_kernel_rfl

theorem pin_79 : compiledAt false .plainOpen iqInlinedGadgets 79 = iqArtifact.gadgets[79]? := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
