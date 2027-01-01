(* The cadences at which a listing repeats each round gadget on one block (docs/design/STIM_LER_EXPORT.md,
   "What to simulate").

   A round's logical error depends on its own circuit and on how long its block idles before the next
   round; the circuit is the gadget's, so the noise context of a call is the interval, start to start,
   until the listing calls the gadget on the same block again. Idle noise composes (a longer interval is
   the shorter one followed by more idle noise), so per gadget the longest interval is the worst
   context, and simulating it bounds every other one under the premise that the logical error rate does
   not fall when noise is added (checked on the sampled points, not proved).

   Read from the listing alone, without unrolling: a call's interval is the period of the innermost
   enclosing loop with more than one trip whose variable the call's block argument (its first) does not
   mention. A loop whose variable the block argument mentions calls other blocks on its trips (a spatial
   fan-out), and the search continues outwards. When that loop's body calls the gadget on the same block
   more than once, the interval is the longest gap between those calls. A call that no loop repeats has
   an interval set by its callers (`Single`); background maintenance repeats its round body every
   declared `round:` of the `spec maintenance` block.

   Entry point: [census]. *)

open Gexpr
module A = Sys_ast

type interval =
  | Every of int (* start-to-start ns between two calls on one block *)
  | Symbolic of string (* a period that is not a number under the listing's witness *)
  | Single (* not repeated here: the callers set the interval *)

type context = {
  gadget : string;
  span_ns : int option;
  interval : interval;
  caller : string; (* the gadget whose loop repeats the call, "program" or "maintenance" *)
  sites : int; (* call sites with this context *)
}

let lit env e =
  match fold e with
  | Lit n -> Some n
  | e -> ( try Some (idx_eval (fun v -> List.assoc v env) e) with _ -> None)

(* the calls of [name] on [block] directly in [p] (not under a loop or another call), with their
   start offsets *)
let rec direct_calls name block (p : A.prog) : idx list =
  match p with
  | A.Call (n, a :: _, at) when n = name && fold a = fold block -> [ at ]
  | A.Seq (a, b) -> direct_calls name block a @ direct_calls name block b
  | A.Case (_, arms) -> List.concat_map (fun (_, b) -> direct_calls name block b) arms
  | A.Guard (_, b) | A.GuardNot (_, b) -> direct_calls name block b
  | _ -> []

(* [maintenance_round raw]: the round body and round of the `spec maintenance` block, if any *)
let maintenance_round (raw : string) : (string * int) option =
  let lines = List.map String.trim (String.split_on_char '\n' raw) in
  let rec after_spec = function
    | l :: rest when l = "spec maintenance:" -> Some rest
    | _ :: rest -> after_spec rest
    | [] -> None
  in
  let field key l =
    match String.index_opt l '{' with
    | None -> None
    | Some _ ->
        let parts = List.map String.trim (String.split_on_char ',' l) in
        List.find_map
          (fun p ->
            let k = key ^ ": " in
            let p =
              if String.length p > 0 && p.[0] = '{' then String.trim (String.sub p 1 (String.length p - 1))
              else p
            in
            if String.length p > String.length k && String.sub p 0 (String.length k) = k then
              int_of_string_opt
                (List.hd
                   (String.split_on_char ' '
                      (String.sub p (String.length k) (String.length p - String.length k))))
            else None)
          parts
  in
  match after_spec lines with
  | None -> None
  | Some rest -> (
      let rec scan round body = function
        | l :: tl when String.length l > 11 && String.sub l 0 11 = "round_body " ->
            let b = String.sub l 11 (String.length l - 11) in
            let name = match String.index_opt b '(' with Some i -> String.sub b 0 i | None -> b in
            scan round (Some (String.trim name)) tl
        | l :: tl when String.length l > 9 && String.sub l 0 9 = "resource " ->
            scan (match field "round" l with Some r -> Some r | None -> round) body tl
        | l :: _ when String.length l > 5 && String.sub l 0 5 = "spec " -> (round, body)
        | _ :: tl -> scan round body tl
        | [] -> (round, body)
      in
      match scan None None rest with Some r, Some b -> Some (b, r) | _ -> None)

let census ?(env = []) (file : A.sys_file) ~(raw : string) ~(units : string -> bool) : context list =
  let span name =
    match List.find_opt (fun (g : A.gadget) -> g.A.gname = name) file.A.gadgets with
    | Some g -> lit env g.A.gspan
    | None -> None
  in
  let tbl : (string * interval * string, int) Hashtbl.t = Hashtbl.create 64 in
  let add g iv caller =
    Hashtbl.replace tbl (g, iv, caller) (1 + Option.value ~default:0 (Hashtbl.find_opt tbl (g, iv, caller)))
  in
  let rec walk caller loops (p : A.prog) =
    match p with
    | A.Skip | A.Op _ -> ()
    | A.Seq (a, b) ->
        walk caller loops a;
        walk caller loops b
    | A.ForRange (v, lo, hi, per, b) -> walk caller ((v, lo, hi, per, b) :: loops) b
    | A.Case (_, arms) -> List.iter (fun (_, b) -> walk caller loops b) arms
    | A.Guard (_, b) | A.GuardNot (_, b) -> walk caller loops b
    | A.Call (name, args, _) when units name ->
        let block = match args with a :: _ -> a | [] -> Lit 0 in
        let rec find = function
          | [] -> Single
          | (v, lo, hi, per, body) :: rest -> (
              let trips = match (lit env lo, lit env hi) with Some l, Some h -> Some (h - l) | _ -> None in
              if mentions v block || match trips with Some t -> t <= 1 | None -> false then find rest
              else
                match lit env per with
                | None -> Symbolic (pp per)
                | Some period -> (
                    let ats = List.sort compare (List.filter_map (lit env) (direct_calls name block body)) in
                    match ats with
                    | first :: (_ :: _ as more) ->
                        let rec gaps = function a :: (b :: _ as tl) -> (b - a) :: gaps tl | _ -> [] in
                        let last = List.nth ats (List.length ats - 1) in
                        Every (List.fold_left max (period - (last - first)) (gaps (first :: more)))
                    | _ -> Every period))
        in
        add name (find loops) caller
    | A.Call _ -> ()
  in
  List.iter (fun (g : A.gadget) -> walk g.A.gname [] g.A.gbody) file.A.gadgets;
  walk "program" [] file.A.body;
  (match maintenance_round raw with
  | Some (body, round) when units body -> add body (Every round) "maintenance"
  | _ -> ());
  let all =
    Hashtbl.fold
      (fun (gadget, interval, caller) sites acc ->
        { gadget; span_ns = span gadget; interval; caller; sites } :: acc)
      tbl []
  in
  let key c = (c.gadget, (match c.interval with Every n -> -n | Symbolic _ -> 1 | Single -> 2), c.caller) in
  List.sort (fun a b -> compare (key a) (key b)) all

(* Per gadget, the longest numeric interval (the worst context), if any. *)
let worst (cs : context list) : (string * int) list =
  let t = Hashtbl.create 8 in
  List.iter
    (fun c ->
      match c.interval with
      | Every n -> Hashtbl.replace t c.gadget (max n (Option.value ~default:n (Hashtbl.find_opt t c.gadget)))
      | _ -> ())
    cs;
  List.sort compare (Hashtbl.fold (fun g n acc -> (g, n) :: acc) t [])
