(* The scheduling of one body (a unit's, a loop's, an arm's): what it carries from statement to statement. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Derived_contract
open Footprints
open Packed_items
open Loop_windows
open Conflicts
open Pipelining

type t =
  { ctx : ctx
  ; budget : int option                    (* the private ancillas the body may hold at once *)
  ; out : S.prog list ref                  (* what is scheduled, last first *)
  ; base : idx ref                         (* the start of the open segment *)
  ; seg : item list ref                    (* its items, last first *)
    (* The live count is unknown while a request of symbolic size is outstanding.  `shadow` counts the literal
       requests and releases throughout, so when every symbolic request has been released (the same number of
       symbolic releases) the count is known again. *)
  ; live : int option ref
  ; shadow : int option ref
  ; sym_open : int ref
  ; restore : bool ref
  ; patch : int option ref                 (* `derive-contracts`: the patch qubits held now *)
    (* `reserve-maintenance`: the `patch` blocks held when a segment starts (None once a patch's size is no number) *)
  ; held_patches : int option ref
  ; barriers : int ref
  ; segments : placed list list ref
  ; schedule : ctx -> budget:int option -> live0:int option -> idx -> prog -> S.prog * idx * int option }

let make ctx ~(budget : int option) ~(live0 : int option) ~schedule (base : idx) : t =
  { ctx; budget; schedule; out = ref []; base = ref base; seg = ref []; live = ref live0; shadow = ref live0
  ; sym_open = ref 0; restore = ref false; patch = ref (Some 0); held_patches = ref (Some 0); barriers = ref 0
  ; segments = ref [] }

let request_sym { live; sym_open; _ } ?(what = "") ?size () =
  if what <> "" && Sys.getenv_opt "SYSC_PEAK_TRACE" <> None then
    Printf.eprintf "[peak] %s: a request of symbolic size %s\n%!" !current_unit what;
  match (match size with Some n when !bounded_peaks -> sym_term n | _ -> None) with
  | Some t -> unit_sym_sizes := t :: !unit_sym_sizes
  | None -> incr sym_open; live := None

(* under `bounded-peaks` a symbolic release keeps the literal count: an upper bound *)
let release_sym { live; sym_open; restore; shadow; _ } =
  if !bounded_peaks && !sym_open = 0 then ()
  else if !sym_open > 0 then (decr sym_open; if !sym_open = 0 then restore := true)
  else (live := None; shadow := None)
(* `derive-contracts`: the patch qubits this scope holds now *)
let never (count : idx) = !derive_contracts && Sysc_box.upper (loop_env ()) (fold count) = Some 0
(* `derive-contracts` (C1.4): a loop as the VM charges it: [k] trips in flight and never more
   than the loop runs at a called instance, each at one trip's printed peaks [d] and its
   patch qubits [pt] *)
let printed_trips { patch; _ } ~(count : idx) (k : int) (d : int array) (pt : int option) =
  if !derive_contracts then begin
    let k = match Sysc_box.upper (loop_env ()) (fold count) with Some c -> min k c | None -> k in
    raise_printed (Array.map (fun x -> k * x) d);
    note_patch (match !patch, pt with Some l, Some x -> Some (l + k * x) | _ -> None)
  end

let inner_budget { budget; live; _ } = match budget, !live with Some b, Some l -> Some (b - l) | _ -> None

(* a body scheduled within the open one, from [base] on *)
let nested ({ ctx; live; patch; _ } as scope : t) (base : idx) (body : prog) : S.prog * idx * int option =
  let saved = !live_offset in
  (match !live with Some l -> live_offset := saved + l | None -> unit_live_peak := None);
  let ptsaved = !patch_offset in
  if !derive_contracts then
    (match !patch with Some l -> patch_offset := ptsaved + l | None -> unit_patch_peak := None);
  let r = scope.schedule ctx ~budget:(inner_budget scope) ~live0:(Some 0) base body in
  live_offset := saved; patch_offset := ptsaved; r
