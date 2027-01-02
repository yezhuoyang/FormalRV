(* The certificate of a whole surgery, given the certificates of the parts that it binds. *)

open Qec_ast

(* Gives the part of each slot, and the products as (slot, `gives` index). *)
let check_system (parts : (string * Surgery_parts.part_view) list) (s : surgery_system) :
    (int * string) list * (int * (int * int) list) list =
  let slots = System_slots.read parts s in
  System_commutation.check_fluxes slots;
  System_commutation.check_bridges_cancel slots;
  let h = Measured_space.of_slots slots in
  Measured_space.check_exact h;
  System_frames.check_complete h (System_frames.check_rows slots);
  (slots.slots, slots.products)
