(* `merge-maintenance` (Sysc_schedule.call_services; off by default; Pinnacle F20).

   A call of a block's round helper measures every check of that block, so while it runs it is the block's
   maintenance round: the maintenance already held for the block (a data block's background reserve, a live
   patch's `patch-loads` charge) is not charged again.  Checked on the services the scheduler reserves for a
   call: a round helper's contract less one block's load in the rates of a round (gates, classical data,
   routing, ancilla bandwidth), never below 0; its decoders, factories and routes kept; any other gadget, the option off
   or no maintained block load, unchanged.  The VM's own rule for this is a draft awaiting the owner
   (r4-fan-vm.patch), so a listing compiled with the option is not yet admitted. *)
open Formalrv_compile

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let () =
  let contract = [| 232; 900; 1; 630; 508; 1270; 2 |] and load = [| 232; 0; 1; 630; 300; 1000; 0 |] in
  Hashtbl.replace Sysc_schedule.contract_services "surfaceRound" contract;
  Hashtbl.replace Sysc_schedule.contract_services "surfaceRoundLogicalAncilla" contract;
  Hashtbl.replace Sysc_schedule.contract_services "jonesFourT" contract;
  Sysc_schedule.patch_maintenance := Some (254, load);
  check "off: a round helper keeps its contract" (Sysc_schedule.call_services "surfaceRound" = Some contract);
  Sysc_schedule.merge_maintenance := true;
  let credited = [| 0; 900; 1; 0; 208; 270; 2 |] in
  check "on: a data block's round helper less one block's load, its decoders, factories and routes kept"
    (Sysc_schedule.call_services "surfaceRound" = Some credited);
  check "on: a patch's round helper the same" (Sysc_schedule.call_services "surfaceRoundLogicalAncilla" = Some credited);
  check "on: any other gadget unchanged" (Sysc_schedule.call_services "jonesFourT" = Some contract);
  Sysc_schedule.patch_maintenance := Some (254, [| 500; 0; 5; 0; 0; 0; 0 |]);
  check "on: a load above the contract leaves 0, never a negative service; decoders kept"
    ((Option.get (Sysc_schedule.call_services "surfaceRound")).(0) = 0
     && (Option.get (Sysc_schedule.call_services "surfaceRound")).(2) = 1);
  Sysc_schedule.patch_maintenance := None;
  check "on: no maintained block load, unchanged" (Sysc_schedule.call_services "surfaceRound" = Some contract);
  Sysc_schedule.reset ();
  check "reset: the option is off again" (not !Sysc_schedule.merge_maintenance);
  if !fails > 0 then exit 1
