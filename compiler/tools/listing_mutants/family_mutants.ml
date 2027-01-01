(* `--family`: the faults of family merges with dispatched members (design 4.6a, S1).  In each loop whose body calls a
   representative helper: the call dropped, its selector moved to the next representative, and the loop's period cut to
   1 ns (members on one block then overlap in time).  Each is refused, the last one refused or listed as `C6 trips
   unverified` (C6 refuses a definite conflict only; design 4.6a, `fuse-fanout` over shared blocks).  A member loop with
   inline ladders (a family of one-block members) gets one member more, and its mask dropped; each is refused. *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

let is_dispatch n = Expand_env.is_dispatch_helper n && not (Expand_env.has_prefix Expand_env.frame_prefix n)

let rec calls_dispatch (p : S.prog) =
  match p with
  | S.Call (n, _, _) -> is_dispatch n
  | S.Seq (a, b) -> calls_dispatch a || calls_dispatch b
  | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> calls_dispatch b
  | S.Case (_, arms) -> List.exists (fun (_, b) -> calls_dispatch b) arms
  | _ -> false

(* a loop of at most one trip that is there or not *)
let is_presence hi = match fold hi with Mod (_, Lit 2) | Sub (Lit 1, _) -> true | _ -> false

let run session =
  let tally = tally () in
  each_authored_unit session (fun name body ->
      List.iteri
        (fun k node ->
          let plant ?listed place what repl =
            attempt ?listed tally session
              (Printf.sprintf "%s, %s: %s" name place what)
              (with_body session name (at_node k repl body))
          in
          match node with
          (* the members, or the rounds around them *)
          | S.ForRange (v, lo, hi, _, b) when calls_dispatch b && not (is_presence hi) ->
              plant ~listed:"C6 trips unverified" ("loop over " ^ v) "period cut to 1 ns"
                (S.ForRange (v, lo, hi, Lit 1, b))
          (* a member loop with its ladders inline: one member more, and every member present *)
          | S.ForRange (v, lo, hi, per, b)
            when String.starts_with ~prefix:"rv_fan" v && not (calls_dispatch b) -> (
              let plant = plant ("member loop over " ^ v) in
              plant "one member more" (S.ForRange (v, lo, fold (Add (hi, Lit 1)), per, b));
              match b with
              | S.ForRange (c, clo, chi, cper, cb) when fold clo = Lit 0 && fold chi <> Lit 1 ->
                  plant "mask dropped" (S.ForRange (v, lo, hi, per, S.ForRange (c, clo, Lit 1, cper, cb)))
              | _ -> ())
          | S.Call (n, args, at) when is_dispatch n -> (
              let plant = plant ("call of " ^ n) in
              plant "dropped" S.Skip;
              match args with
              | sel :: rest ->
                  plant "selector moved to the next representative"
                    (S.Call (n, fold (Add (sel, Lit 1)) :: rest, at))
              | [] -> ())
          | _ -> ())
        (nodes_of body));
  Printf.printf "family controls: %d mutants, %d refused or listed, %d accepted\n" tally.planted
    (refused tally) tally.accepted;
  passed tally
