import FormalRV.Examples.SplitBinding.split1000

namespace FormalRV.Examples.SplitBinding.Controls
open FormalRV.Compile FormalRV.System.SysProg split1000
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem wrong_name_refused : QecSplitBinding.close (some binding)
    (some { protocol.split with sblk := "Other" }) = none := by decide +kernel

theorem wrong_yields_refused : QecSplitBinding.close (some binding)
    (some { protocol.split with yields := [] }) = none := by decide +kernel

theorem wrong_axis_refused : QecSplitBinding.close (some binding)
    (some { protocol.split with
      yields := protocol.split.yields.map (fun f ↦ { f with lkind := .x }) }) = none := by
  decide +kernel

theorem split_is_linear : QecSplitBinding.close (α := Site) none (some protocol.split) = none :=
  QecSplitBinding.no_second_close split_binding (some protocol.split)

theorem changed_carrier_refused : QecSplitBinding.join (some binding)
    (some { binding with payload := Site.ancAt (.lit 7) }) = none := by decide +kernel

/-- The source name alone cannot preserve a binding whose physical contract changed. -/
theorem changed_payload_continuation_refused : QecSplitBinding.close
    (QecSplitBinding.join (some binding) (some { binding with payload := Site.ancAt (.lit 7) }))
    (some protocol.split) = none := by decide +kernel

/-- This local caller proof is independent of the number of identical branch summaries. -/
theorem any_number_of_unchanged_paths (n : Nat) :
    (List.replicate n (some binding)).foldl QecSplitBinding.join (some binding) =
      some binding :=
  QecSplitBinding.joined_complete binding _ (fun _ member ↦ List.eq_of_mem_replicate member)

#verify_clean wrong_name_refused
#verify_clean wrong_yields_refused
#verify_clean wrong_axis_refused
#verify_clean split_is_linear
#verify_clean changed_carrier_refused
#verify_clean changed_payload_continuation_refused
#verify_clean any_number_of_unchanged_paths
end FormalRV.Examples.SplitBinding.Controls
