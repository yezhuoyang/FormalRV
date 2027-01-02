(* C4c after allocation, for the calls of one unit U (Frame_extents states the judgement).

   Every call hands its callee invented frames at or above U's own. And where a callee's `.qec` frame is not
   handed inside U's `.qec` frame (it does not read U's `.qec` frame formal; for the program: the program hands a
   `.qec` frame inside an invented group somewhere), the callee's invented frame is proved at or above the end of
   its `.qec` frame, with the callee's extent at the call's arguments. *)

open Sysc_ir

(* One record register: the formals of a unit's `.qec` frame and invented frame, the base of U's own invented
   frame, and the register's part of an extent. *)
type register = {
  frame : string;
  invented : string;
  base : Gexpr.idx;
  part : Gexpr.idx * Gexpr.idx -> Gexpr.idx;
}

type found = { mutable proved : int; mutable hosted : int; mutable unproved : string list }

let check_call found ~where ~extents ~(inside_own : string -> Gexpr.idx -> bool) name env r =
  let fail fmt = Printf.ksprintf (fun why -> found.unproved <- (where ^ ": " ^ why) :: found.unproved) fmt in
  let show e = Gexpr.pp (Gexpr.fold e) in
  match List.assoc_opt r.invented env with
  | None -> ()
  | Some invented -> (
      if Loop_bounds.at_least invented r.base then found.proved <- found.proved + 1
      else
        fail "the call of `%s` passes `%s` = %s, not proved at or above %s" name r.invented (show invented)
          (show r.base);
      match (List.assoc_opt r.frame env, List.assoc_opt name extents) with
      | None, _ -> ()
      | Some _, None -> fail "`%s` takes a `.qec` frame and has no `.qec` extent" name
      | Some frame, Some _ when inside_own r.frame frame -> ()
      | Some frame, Some extent ->
          let top = Gexpr.Add (frame, Gexpr.subst_idx env (r.part extent)) in
          if Loop_bounds.at_least invented top then found.hosted <- found.hosted + 1
          else
            fail
              "the call of `%s` hosts its `.qec` frame `%s` = %s outside this unit's; its invented frame \
               `%s` = %s is not proved at or above the frame's end %s"
              name r.frame (show frame) r.invented (show invented) (show top))

(* [bases]: U's invented frame bases, syndrome then record: its frame formals, or for the program the extents its
   invented frames start at (a unit with no invented frame hands none on, which P5's formals show).
   [program_hosts] and [extents]: Frame_extents.t. Returns the frames proved at or above the caller's, the hosted
   frames proved below their callee's invented frame, and what was not proved. *)
let check ~(formals : string -> string list option) ~extents ~(requires : string -> Requires.t option)
    ~syn_frame ~rec_frame ~inv_syn ~inv_rec ~bases:(syn_base, rec_base) ~program_hosts (u : unit_) :
    int * int * string list =
  let where = if u.uprogram then "program" else u.uname in
  let registers =
    [
      { frame = syn_frame; invented = inv_syn; base = syn_base; part = fst };
      { frame = rec_frame; invented = inv_rec; base = rec_base; part = snd };
    ]
  in
  let inside_own formal frame = if u.uprogram then not program_hosts else Loop_bounds.reads formal frame in
  let found = { proved = 0; hosted = 0; unproved = [] } in
  let call () = function
    | Call (name, arguments) -> (
        match formals name with
        | Some formals when List.length formals = List.length arguments ->
            let env = List.combine formals arguments in
            List.iter (check_call found ~where ~extents ~inside_own name env) registers
        | _ -> ())
    | _ -> ()
  in
  Linear_bounds.under_requires (requires where) (fun () -> fold_prog call () u.ubody);
  (found.proved, found.hosted, List.rev found.unproved)
