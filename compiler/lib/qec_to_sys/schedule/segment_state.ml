(* A segment while it is placed: what the placement of one item leaves for the next. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Service_load
open Derived_contract
open Packed_items
open Body_scope

type t =
  { scope : Body_scope.t
  ; live0 : int option                     (* the ancillas live at its start *)
  ; routes : Route_licences.t
  ; finish : int ref                       (* its end so far *)
    (* item, start, duration, route, services, live: last first; an item that holds ancillas of its own has a second
       entry, of no duration, where it gives them back *)
  ; infos : (item * int * int * int option * int array * int) list ref
  ; held_at : (idx, int array) Hashtbl.t   (* `patch-loads`: the load of each block it requested *)
  ; carried : int ref }                    (* `patch-loads`: the blocks held when it starts, as C6 counts them *)

let create (scope : Body_scope.t) : t =
  reset_segment ();
  live_events := [];
  live_profile := IM.empty;
  let carried = match !(scope.held_patches), !patch_maintenance with
    | Some h, Some _ when !patch_loads -> h
    | _ -> 0 in
  (match !patch_maintenance with
   | Some (_, load) when carried > 0 -> open_load (Array.map (fun v -> v * carried) load) 0 1
   | _ -> ());
  { scope; live0 = !(scope.live); routes = Route_licences.create (); finish = ref 0; infos = ref []
  ; held_at = Hashtbl.create 8; carried = ref carried }

(* a packed item over its window, and the ancillas it holds there given back at its end *)
let add_window { finish; infos; _ } it t dur d n =
  if n > 0 then (note_live t n; note_live (t + dur) (- n));
  let given_back = if n > 0 then [ (it, t + dur, 0, None, M.zero_services (), - n) ] else [] in
  infos := given_back @ ((it, t, dur, None, d, n) :: !infos);
  finish := max !finish (t + dur)
