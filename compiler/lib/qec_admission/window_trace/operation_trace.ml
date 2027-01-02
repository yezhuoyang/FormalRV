(* The logical operations of a gadget's stage in program order, every loop expanded.

   Entry point: [enumerate]. *)

open Gexpr
open Qec_ast
open Qec_shift
open Logical_operation
open Trace_state

(* A call as it is compared: its arguments but the four frame bases, which are [hidden] when the file is at hand
   (Qec_window_trace.compare_files), and else the last four. *)
let call_text env ~(hidden : int list option) name args : string =
  let n = List.length args in
  let shown i = match hidden with Some hidden -> not (List.mem i hidden) | None -> i < n - 4 in
  let args = List.filteri (fun i _ -> shown i) args in
  Printf.sprintf "%s(%s)" name (String.concat ", " (List.map (fun a -> pp (folded env a)) args))

let rec walk (t : t) ~(frame_bases : string -> int list option) ~conds env (p : prog) : unit =
  let walk = walk t ~frame_bases in
  match p with
  | Skip -> ()
  | Stmt s -> Trace_statements.stmt t ~conds env s
  | Seq (a, b) ->
      walk ~conds env a;
      walk ~conds env b
  | Guard (selectors, b) -> walk ~conds:(conds @ List.map (read t env) selectors) env b
  | ForRange (v, lo, hi, b) -> (
      let outer = List.remove_assoc v env in
      match (lit_of env lo, lit_of env hi, folded env hi) with
      | Some 0, None, (Mod (_, Lit 2) as bound) ->
          (* at most one trip, taken when the bound is 1: the body under that condition *)
          walk ~conds:(conds @ [ (RIn (text env bound), false) ]) ((v, Lit 0) :: outer) b
      | _ ->
          let l = need "a loop bound" env lo in
          let h = need "a loop bound" env hi in
          for x = l to h - 1 do
            walk ~conds ((v, Lit x) :: outer) b
          done)
  | Call (name, args) ->
      t.calls <- call_text env ~hidden:(frame_bases name) name args :: t.calls;
      t.ncalls <- t.ncalls + 1

let enumerate ?(frame_bases : string -> int list option = fun _ -> None) ~(residual : (string * int) list)
    (body : prog) : run =
  let t = Trace_state.create ~residual in
  walk t ~frame_bases ~conds:[] [ (data_base_formal, Lit 0) ] body;
  if t.stores > 0 && t.open_parities > 0 then
    unsupported "a record parity over a symbolic range in a unit that stores into the source register";
  let ops = Array.of_list (List.rev t.operations) in
  Fresh_conditions.apply ops ~guarded:t.guarded;
  {
    ops_ = Array.to_list ops;
    creations = List.rev t.creations;
    calls = List.rev t.calls;
    windows = t.windows;
    products = t.products;
    idle_fresh = Hashtbl.fold (fun c () acc -> c :: acc) t.idle_creation [];
  }
