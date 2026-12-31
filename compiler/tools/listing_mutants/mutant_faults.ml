(* The single faults that `sysc_listing_mutants` plants in a listing: the places a fault can take, and the replacements
   of the node there. *)

open Formalrv_compile
open Gexpr
module S = Sys_ast

(* The nodes a fault can replace, in listing order: operations, calls and loops. *)
let nodes_of (p : S.prog) : S.prog list =
  let rec go acc = function
    | S.Skip -> acc
    | (S.Op _ | S.Call _) as n -> n :: acc
    | S.Seq (a, b) -> go (go acc a) b
    | S.ForRange (_, _, _, _, b) as n -> go (n :: acc) b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go acc b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> go acc b) acc arms
  in
  List.rev (go [] p)

(* Per node of `nodes_of`: the dispatch arm it lies in (0 outside any; nested arms numbered in
   order) and whether it lies in a loop of no trip (dead: a fault there changes nothing). *)
let node_info (p : S.prog) : (int * bool) array =
  let acc = ref [] and arms = ref 0 in
  let rec go arm dead = function
    | S.Skip -> ()
    | S.Op _ | S.Call _ -> acc := (arm, dead) :: !acc
    | S.Seq (a, b) ->
        go arm dead a;
        go arm dead b
    | S.ForRange (_, lo, hi, _, b) ->
        acc := (arm, dead) :: !acc;
        let empty = match (fold lo, fold hi) with Lit l, Lit h -> h <= l | _ -> false in
        go arm (dead || empty) b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go arm dead b
    | S.Case (_, cases) ->
        List.iter
          (fun (_, b) ->
            incr arms;
            go !arms dead b)
          cases
  in
  go 0 false p;
  Array.of_list (List.rev !acc)

(* Replace node number k by `repl`. *)
let at_node (k : int) (repl : S.prog) (p : S.prog) : S.prog =
  let n = ref (-1) in
  let rec go = function
    | S.Skip -> S.Skip
    | (S.Op _ | S.Call _) as x ->
        incr n;
        if !n = k then repl else x
    | S.Seq (a, b) ->
        let a = go a in
        let b = go b in
        S.Seq (a, b)
    | S.ForRange (v, lo, hi, per, b) ->
        incr n;
        if !n = k then repl else S.ForRange (v, lo, hi, per, go b)
    | S.Guard (bs, b) -> S.Guard (bs, go b)
    | S.GuardNot (bs, b) -> S.GuardNot (bs, go b)
    | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, go b)) arms)
  in
  go p

let shift_index (s : S.site) : S.site = { s with S.sidx = fold (Add (s.S.sidx, Lit 1)) }

(* The single faults of operation k of a helper: (name, replacement). *)
let helper_faults ?(arm : int array option) (ops : S.prog array) (k : int) : (string * S.prog) list =
  match ops.(k) with
  | S.Op o -> (
      (* Two operations on one qubit at once: this one starts when the latest earlier
         operation naming one of its operands starts.  A release takes no time, so it is not
         such a predecessor. *)
      let plain (s : S.site) = { s with S.spauli = None } in
      let overlap =
        let mine = List.map plain o.S.sites in
        let best = ref None in
        Array.iteri
          (fun i n ->
            match n with
            | S.Op p when i <> k && match arm with Some a -> a.(i) = a.(k) | None -> true -> (
                match (fold p.S.at, fold o.S.at, p.S.kind) with
                | _, _, S.ReleaseAncilla _ -> ()
                | Lit tp, Lit t, _ when tp < t && List.exists (fun s -> List.mem (plain s) mine) p.S.sites
                  -> (
                    match !best with Some b when b >= tp -> () | _ -> best := Some tp)
                | _ -> ())
            | _ -> ())
          ops;
        match !best with
        | Some tp ->
            [ ("starts with the previous operation on one of its qubits", S.Op { o with S.at = Lit tp }) ]
        | None -> []
      in
      [ ("dropped", S.Skip) ]
      @
      match (o.S.kind, o.S.sites) with
      | S.Gate2q g, [ a; b ] ->
          (if g = "CZ" then [] else [ ("operands swapped", S.Op { o with S.sites = [ b; a ] }) ])
          @ [
              ("second operand moved to the next qubit", S.Op { o with S.sites = [ a; shift_index b ] });
              ("first operand moved to the next qubit", S.Op { o with S.sites = [ shift_index a; b ] });
              ("gate changed", S.Op { o with S.kind = S.Gate2q (if g = "CZ" then "CNOT" else "CZ") });
            ]
          @ overlap
      | S.Gate1q g, _ ->
          [ ("gate changed", S.Op { o with S.kind = S.Gate1q (if g = "H" then "S" else "H") }) ] @ overlap
      | S.Measure b, _ ->
          [
            ("basis flipped", S.Op { o with S.kind = S.Measure (if b = S.BX then S.BZ else S.BX) });
            ( "outcome written one bit further",
              S.Op
                {
                  o with
                  S.writes =
                    List.map
                      (fun (w : S.rec_band) -> { w with S.rbase = fold (Add (w.S.rbase, Lit 1)) })
                      o.S.writes;
                } );
          ]
          @ overlap
      | (S.Route | S.ReleaseAncilla _ | S.RequestAncilla _), _ -> overlap
      | S.PauliFrameUpdate, s :: rest ->
          [
            ("first site moved to the next qubit", S.Op { o with S.sites = shift_index s :: rest });
            ( "axis of the first site changed",
              S.Op
                {
                  o with
                  S.sites =
                    { s with S.spauli = Some (if s.S.spauli = Some S.PaX then S.PaZ else S.PaX) } :: rest;
                } );
            ( "condition moved one bit further",
              S.Op
                {
                  o with
                  S.reads =
                    List.map
                      (fun (r : S.rec_band) -> { r with S.rbase = fold (Add (r.S.rbase, Lit 1)) })
                      o.S.reads;
                } );
            ("condition dropped", S.Op { o with S.reads = [] });
          ]
      | _ -> [])
  | _ -> []

let is_decode (o : S.op) =
  match o.S.kind with S.DecodeSyndrome _ | S.DecodeSyndromeInput _ -> true | _ -> false

(* Does the body hold work the .qec demands (a call, a decode, a magic request)? *)
let rec demanded (p : S.prog) : bool =
  match p with
  | S.Skip -> false
  | S.Call (n, _, _) -> not (Expand_env.is_derived_helper n)
  | S.Op o -> ( is_decode o || match o.S.kind with S.RequestMagic _ -> true | _ -> false)
  | S.Seq (a, b) -> demanded a || demanded b
  | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> demanded b
  | S.Case (_, arms) -> List.exists (fun (_, b) -> demanded b) arms

(* The faults of a node of an authored unit against the demand: (name, replacement). *)
let demand_faults (node : S.prog) : (string * S.prog) list =
  (* the node run only when a record bit is set: demanded work moved under a guard *)
  let guarded =
    ("moved under a guard", S.Guard ([ { S.rreg = S.CRec; rbase = Lit 0; rlen = Lit 1 } ], node))
  in
  match node with
  | S.Call (n, _, _) when not (Expand_env.is_derived_helper n) -> [ ("call dropped", S.Skip); guarded ]
  | S.ForRange (v, lo, hi, per, b) when demanded b && fold (Sub (hi, lo)) <> Lit 0 ->
      [ ("loop one trip short", S.ForRange (v, lo, fold (Sub (hi, Lit 1)), per, b)) ]
  | S.Op o when is_decode o ->
      [
        ("decode dropped", S.Skip);
        guarded;
        ( "decode one bit short",
          S.Op
            {
              o with
              S.reads =
                List.mapi
                  (fun i (r : S.rec_band) ->
                    if i = 0 then { r with S.rlen = fold (Sub (r.S.rlen, Lit 1)) } else r)
                  o.S.reads;
            } );
      ]
  | S.Op { S.kind = S.RequestMagic _; _ } -> [ ("magic request dropped", S.Skip); guarded ]
  | _ -> []

(* The faults of a node of an authored unit against the record discipline. *)
let record_faults (node : S.prog) : (string * S.prog) list =
  let further (r : S.rec_band) = { r with S.rbase = fold (Add (r.S.rbase, Lit 1)) } in
  match node with
  | S.Op o when is_decode o ->
      [
        ("decode band moved one bit further", S.Op { o with S.reads = List.map further o.S.reads });
        ("decode starts at time 0", S.Op { o with S.at = Lit 0 });
      ]
  | S.Op ({ S.kind = S.Measure _; _ } as o)
    when List.exists (fun (w : S.rec_band) -> w.S.rreg = S.CSyn) o.S.writes ->
      [
        ("syndrome measurement dropped", S.Skip);
        ("syndrome outcome written one bit further", S.Op { o with S.writes = List.map further o.S.writes });
      ]
  | S.Call (n, args, at) when Expand_env.is_round_helper n -> (
      match args with
      | [ d; a; c ] ->
          [ ("round writes its syndrome one bit further", S.Call (n, [ d; a; fold (Add (c, Lit 1)) ], at)) ]
      | _ -> [])
  | _ -> []

(* Faults outside what the listing checkers claim so far. *)
let gap_faults (node : S.prog) : (string * S.prog) list =
  match node with
  | S.Op { S.kind = S.Gate1q _ | S.Gate2q _; _ } -> [ ("gate dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.Measure _; _ } -> [ ("measurement dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.Route; _ } -> [ ("route dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.RequestAncilla _; _ } -> [ ("request dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.PauliFrameUpdate; _ } -> [ ("frame update dropped (authored unit)", S.Skip) ]
  | _ -> []

(* The loops around each node of `nodes_of`, innermost first: (binder, lo, hi, period). *)
let scopes_of (p : S.prog) : (string * idx * idx * idx) list array =
  let acc = ref [] in
  let rec go loops = function
    | S.Skip -> ()
    | S.Op _ | S.Call _ -> acc := loops :: !acc
    | S.Seq (a, b) ->
        go loops a;
        go loops b
    | S.ForRange (v, lo, hi, per, b) ->
        acc := loops :: !acc;
        go ((v, lo, hi, per) :: loops) b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go loops b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> go loops b) arms
  in
  go [] p;
  Array.of_list (List.rev !acc)

(* a copy that shares no node with its original *)
let unshared (x : 'a) : 'a = Marshal.from_string (Marshal.to_string x []) 0

(* Operation k of a VSC body (in walk order) replaced by `f k op`. *)
let ir_map_ops (f : int -> Sysc_ir.op -> Sysc_ir.prog) (p : Sysc_ir.prog) : Sysc_ir.prog =
  let n = ref (-1) in
  let rec go = function
    | Sysc_ir.Op o ->
        incr n;
        f !n o
    | Sysc_ir.Seq (a, b) ->
        let a = go a in
        let b = go b in
        Sysc_ir.Seq (a, b)
    | Sysc_ir.For (v, lo, hi, b) -> Sysc_ir.For (v, lo, hi, go b)
    | Sysc_ir.Guard (bs, b) -> Sysc_ir.Guard (bs, go b)
    | Sysc_ir.Cases (sel, alts) -> Sysc_ir.Cases (sel, List.map (fun (j, b) -> (j, go b)) alts)
    | x -> x
  in
  go p

(* at most [limit] of the items, spread over the list *)
let sample limit items =
  let n = List.length items in
  let count = min limit n in
  let picks = List.init count (fun i -> if count = 1 then 0 else i * (n - 1) / (count - 1)) in
  List.filteri (fun i _ -> List.mem i picks) items
