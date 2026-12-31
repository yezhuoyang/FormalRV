(* The record frames (`frame-order`, C4c) and the facts P6 reads of a unit's frames, each proved at every call. *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_job

type records = {
  extents : (string * (idx * idx)) list (* each unit's `.qec` record extents: syndrome, c *);
  checked : Sysc_check.record_frames option;
}
(* `frame-order` *)

(* the program's `.qec` record extents *)
let program_extents (r : records) : idx * idx = List.assoc "program" r.extents

let refuse_unproved (bad : string list) =
  if bad <> [] then begin
    if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
      List.iter (fun m -> Printf.eprintf "[sysc] C4 record frames, not proved: %s\n%!" m) bad;
    refuse "C4 (record frames, `frame-order`) refused, %d not proved: %s%s" (List.length bad)
      (String.concat "; " (List.filteri (fun i _ -> i < 6) bad))
      (if List.length bad > 6 then "; ..." else "")
  end

(* `frame-order`, C4c before allocation: every `.qec` band, every band of a compiler-added unit
   and every `.qec` frame handed to a gadget inside its unit's extent or an invented group *)
let records (job : t) (vsc : unit_ list) : records =
  let extents = timed "record extents" (fun () -> Sysc_expand.qec_extents job.f) in
  let checked =
    if not (has job "frame-order") then None
    else
      Some
        (timed "C4 record frames" (fun () ->
             let r =
               Sysc_check.record_frames ~extents
                 ~requires:(Hashtbl.find_opt Expand_env.unit_requires)
                 ~decide:(fun e -> Unit_rewrites.decide_presences e)
                 ~round_helper:Expand_env.is_round_helper
                 ~base_var:(fun v ->
                   if Expand_env.is_base_var v then Some (Expand_env.group_of_base_var v) else None)
                 ~syn_frame:Expand_env.qec_syn_frame ~rec_frame:Expand_env.qec_rec_frame vsc
             in
             refuse_unproved r.Sysc_check.rf_unproved;
             r))
  in
  (* each unit's invented frames lie above its `.qec` frames' extents (P6's frame facts) *)
  Hashtbl.reset Pipelining.frame_facts;
  List.iter
    (fun (name, (syn, rc)) ->
      Hashtbl.replace Pipelining.frame_facts name
        [
          (Sysc_alloc.frame_is, Expand_env.qec_syn_frame, syn);
          (Sysc_alloc.frame_ic, Expand_env.qec_rec_frame, rc);
        ])
    extents;
  { extents; checked }

(* `frame-order`, C4c after allocation: every callee's invented frames at or above its caller's,
   and above the callee's own `.qec` frame where the caller hosts that in an invented group;
   then the rule is in force for P6, K6, C6 and the listing checks (`Address_separation.frame_apart`) *)
let check_cursors (records : records) (al : Sysc_alloc.result) : int * int =
  let unit_formals name =
    Option.map
      (fun (x : unit_) -> x.uformals)
      (List.find_opt (fun (x : unit_) -> x.uname = name) al.Sysc_alloc.aunits)
  in
  let qec_syn, qec_rec = program_extents records in
  match records.checked with
  | None -> (0, 0)
  | Some r ->
      let counts =
        List.fold_left
          (fun (n, h) (u : unit_) ->
            let bases =
              if u.uprogram then (qec_syn, qec_rec) else (Var Sysc_alloc.frame_is, Var Sysc_alloc.frame_ic)
            in
            let k, hk, bad =
              Sysc_check.frame_cursors ~formals:unit_formals ~extents:r.Sysc_check.rf_extents
                ~requires:(Hashtbl.find_opt Expand_env.unit_requires)
                ~syn_frame:Expand_env.qec_syn_frame ~rec_frame:Expand_env.qec_rec_frame
                ~inv_syn:Sysc_alloc.frame_is ~inv_rec:Sysc_alloc.frame_ic ~bases
                ~program_hosts:r.Sysc_check.rf_program_hosts u
            in
            refuse_unproved bad;
            (n + k, h + hk))
          (0, 0) al.Sysc_alloc.aunits
      in
      Address_separation.frame_atoms :=
        [ (Expand_env.qec_rec_frame, Sysc_alloc.frame_ic); (Expand_env.qec_syn_frame, Sysc_alloc.frame_is) ];
      counts

(* the window round units' frame facts (Expand_windows.window_unit), each proved at every call as
   placed (after C4c, whose rule can show an invented band above a `.qec` one); then P6 and C6
   read them.  Without them P6 serialized every row touching the window
   band against every check qubit (LP24 window0, 1.09 ms a round).  A port block's order against
   the band is the one every call has (none when the calls disagree: slower, never unsound). *)
let window_units (al : Sysc_alloc.result) : unit =
  let unit_calls = Hashtbl.create 8 in
  (* each call with the ranges of the loops around it (lo <= v and v + 1 <= hi: inside the body the loop has
     a trip, which `v <= hi - 1` with a truncated subtraction does not say where hi may be 0), as its prover
     context *)
  let rec walk (caller : string) (ranges : (idx * idx) list) (p : prog) =
    match p with
    | Seq _ -> List.iter (walk caller ranges) (Sysc_ir.items p)
    | For (v, lo, hi, b) -> walk caller ((Var v, lo) :: (hi, fold (Add (Var v, Lit 1))) :: ranges) b
    | Guard (_, b) | GuardNot (_, b) -> walk caller ranges b
    | Cases (_, alts) -> List.iter (fun (_, b) -> walk caller ranges b) alts
    | Call (name, args) when Expand_windows.is_window_unit name ->
        let callee =
          match List.find_opt (fun (c : unit_) -> c.uname = name) al.Sysc_alloc.aunits with
          | Some c -> c
          | None -> refuse "a call of the window unit `%s`, which the allocator (P5) did not place" name
        in
        let bound =
          try List.combine callee.uformals args
          with Invalid_argument _ ->
            refuse "the call of `%s` in `%s` has %d arguments for %d formals" name caller (List.length args)
              (List.length callee.uformals)
        in
        Hashtbl.replace unit_calls name
          ((caller, bound, ranges) :: Option.value ~default:[] (Hashtbl.find_opt unit_calls name))
    | _ -> ()
  in
  List.iter (fun (u : unit_) -> walk u.uname [] u.ubody) al.Sysc_alloc.aunits;
  Hashtbl.iter
    (fun name (wu : Expand_windows.window_unit) ->
      let calls = Option.value ~default:[] (Hashtbl.find_opt unit_calls name) in
      let holds (a, b, k) =
        List.for_all
          (fun (caller, bound, ranges) ->
            let arg f =
              match List.assoc_opt f bound with
              | Some x -> x
              | None -> refuse "the call of `%s` in `%s` passes no `%s`" name caller f
            in
            let c0 = Sysc_prove.empty () in
            let ctx =
              List.fold_left
                (fun c (x, y) ->
                  Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
                c0 ranges
            in
            Sysc_prove.geq ~ctx ~retry:true (arg a) (fold (Add (arg b, k)))
            || Address_separation.frame_above (arg a) (arg b))
          calls
      in
      (* the frame above the window band, and above a port block *)
      let facts =
        (Sysc_alloc.frame_anc, "wtop", Lit 0)
        ::
        (if wu.Expand_windows.wu_port then [ (Sysc_alloc.frame_anc, "dbase", Lit wu.Expand_windows.wu_n) ]
         else [])
        @ wu.Expand_windows.wu_facts
      in
      let optional = List.filter holds wu.Expand_windows.wu_optional in
      List.iter
        (fun ((a, b, k) as fact) ->
          if not (holds fact) then
            refuse "allocator (P5): a call of `%s` does not establish its fact %s >= %s + %s" name a b (pp k))
        facts;
      let order =
        if not wu.Expand_windows.wu_port then []
        else
          let above = [ ("dbase", "wtop", Lit 0) ]
          and below =
            ("pbase", "dbase", Lit wu.Expand_windows.wu_n)
            ::
            (if wu.Expand_windows.wu_bqbase <> None then [ ("bqbase", "dbase", Lit wu.Expand_windows.wu_n) ]
             else
               List.init wu.Expand_windows.wu_bridges (fun j ->
                   (Expand_windows.bq_formal j, "dbase", Lit wu.Expand_windows.wu_n)))
          in
          if List.for_all holds above then above else if List.for_all holds below then below else []
      in
      Hashtbl.replace Pipelining.frame_facts name (facts @ optional @ order))
    Expand_windows.window_units
