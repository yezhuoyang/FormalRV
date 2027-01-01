(* `prefetch-magic` (.qec -> .qec, optional; design in
   docs/design/QEC_TO_SYS_PASSES.md): a gadget whose body opens with its magic request receives the
   state from its caller instead, so the caller's request can start before the call.

   Base case only (the Lean delivery law is not proved yet): a gadget is rewritten when the
   statements before its first `magic` are `alloc`s (no-ops in the .qec semantics), and that magic
   delivers one state of |T> or |CCZ> into a band it allocated.  Then
   - the gadget loses that `alloc LogicalAncilla[lo, hi)` and the magic, and gains the header clause
     `magic_in |K> -> LogicalAncilla[lo, hi)`;
   - every call of it is preceded by `alloc LogicalAncilla[base + lo, base + hi)` and
     `1 magic |K> -> LogicalAncilla[base + lo, base + hi)` in the caller (base = the call's
     `rv_logicalancillabase` argument): the straight-line shape, the same blocks the callee
     named, delivered right before the call.  No statement moves across another, so the base case
     needs no commutation law: `alloc` is a no-op and the bands coincide (Lean `enter_logical`).
   The result is checked by the authoritative `Qec_magic_in.validate`; a candidate it refuses is
   left as it was, and the refusal is reported.  The argument above does not depend on the state's
   kind. *)
open Qec_ast
open Qec_shift
open Gexpr

let enabled () = !(Optional_passes.prefetch_magic.cell)

(* `prefetch-requests`: `split_request` below *)
let requests () = !(Optional_passes.prefetch_requests.cell)
let any_enabled () = enabled () || requests ()

(* the statements of a body in order (sequencing flattened) *)
let rec flatten = function Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]
let rebuild = function [] -> Skip | x :: r -> List.fold_left (fun a b -> Seq (a, b)) x r
let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0

(* A candidate: (kind, band, the body without the alloc and the magic). *)
let leading (g : gadget) : (magic_kind * band * prog) option =
  let items = flatten g.gbody in
  let rec split acc = function
    | (Stmt (Alloc _) as a) :: rest -> split (a :: acc) rest
    | Stmt (Magic (k, count, Some b)) :: rest when fold count = Lit 1 ->
        (* the band it writes is one the prefix allocated exactly *)
        let allocs = List.rev acc in
        let is_band = function
          | Stmt (Alloc (ALogical, b')) -> same b'.lo b.lo && same b'.hi b.hi
          | _ -> false
        in
        if List.exists is_band allocs then
          Some (k, b, rebuild (List.filter (fun x -> not (is_band x)) allocs @ rest))
        else None
    | _ -> None
  in
  split [] items

(* `prefetch-requests`: the first `alloc LogicalAncilla[lo, hi); 1 magic |K> -> LogicalAncilla[lo, hi)` among the
   statements of a list.  Every `alloc` is a fresh group, so nothing before this one names these blocks
   (`Expand_operands.port_of` refuses a block with no allocation), and a state delivered earlier is the same channel on
   them.  Not proved in Lean: the delivery half of the locality law (docs/design/QEC_TO_SYS_PASSES.md). *)
let split_request (items : prog list) : (magic_kind * band * prog list) option =
  let literal (b : band) = match fold (Sub (b.hi, b.lo)) with Lit w -> w > 0 | _ -> false in
  let rec go acc = function
    | Stmt (Alloc (ALogical, a)) :: Stmt (Magic (k, count, Some b)) :: rest
      when fold count = Lit 1 && same a.lo b.lo && same a.hi b.hi && literal b ->
        let others = List.rev_append acc rest in
        let overlaps = function
          | Stmt (Alloc (ALogical, o)) | Stmt (Magic (_, _, Some o)) ->
              not (Qec_magic_in.le o.hi b.lo || Qec_magic_in.le b.hi o.lo)
          | _ -> false
        in
        if List.exists overlaps others then None else Some (k, b, List.rev_append acc rest)
    | x :: rest -> go (x :: acc) rest
    | [] -> None
  in
  go [] items

let candidate (g : gadget) : (magic_kind * band * prog) option =
  if g.gmagic_in <> [] then None
  else
    match leading g with
    (* a leading request already overlaps what runs before the call: its data work starts a factory latency in,
       which the pipeliner reads off the callee (the delivery shape gives a longer pitch) *)
    | Some c -> if enabled () then Some c else None
    | None when requests () ->
        Option.map (fun (k, b, rest) -> (k, b, rebuild rest)) (split_request (flatten g.gbody))
    | None -> None

(* the logical-ancilla base argument of a call *)
let lanc_base (formals : formal list) (args : idx list) : idx option =
  match Qec_call_arguments.project_identity formals args with
  | Ok b -> List.assoc_opt lanc_base_formal b
  | Error _ -> None

(* Insert the delivery before every call of a rewritten gadget. *)
let rec deliver (table : (string * (formal list * magic_kind * band)) list) (p : prog) : prog =
  match p with
  | Call (name, args) -> (
      match List.assoc_opt name table with
      | None -> p
      | Some (formals, k, b) -> (
          match lanc_base formals args with
          | None -> p
          | Some base ->
              let band = { lo = fold (Add (base, b.lo)); hi = fold (Add (base, b.hi)) } in
              rebuild [ Stmt (Alloc (ALogical, band)); Stmt (Magic (k, Lit 1, Some band)); p ]))
  | Seq (a, b) -> Seq (deliver table a, deliver table b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, deliver table b)
  | Guard (sels, b) -> Guard (sels, deliver table b)
  | Skip | Stmt _ -> p

(* `prefetch-requests`: a delivery moves up its straight-line block, past the statements since the block's last call.
   Its band is fresh (`split_request`), so they do not touch it; the schedule then lets the request overlap them. *)
let rec hoist (table : (string * (formal list * magic_kind * band)) list) (p : prog) : prog =
  match p with
  | Seq _ ->
      let rec up acc = function
        | (Stmt (Alloc (ALogical, a)) as al)
          :: (Stmt (Magic (_, _, Some b)) as m)
          :: (Call (n, _) as c)
          :: rest
          when List.mem_assoc n table && same a.lo b.lo && same a.hi b.hi ->
            (* acc is reversed: the statements since the last call stay after the delivery *)
            let rec split since = function
              | (Call _ :: _ | []) as before -> (since, before)
              | x :: before -> split (x :: since) before
            in
            let since, before = split [] acc in
            up (c :: List.rev_append since (m :: al :: before)) rest
        | x :: rest -> up (hoist table x :: acc) rest
        | [] -> List.rev acc
      in
      rebuild (up [] (flatten p))
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, hoist table b)
  | Guard (sels, b) -> Guard (sels, hoist table b)
  | Skip | Stmt _ | Call _ -> p

(* the names a program calls (`Call` statements) *)
let rec called acc = function
  | Call (name, _) -> name :: acc
  | Seq (a, b) -> called (called acc a) b
  | ForRange (_, _, _, b) | Guard (_, b) -> called acc b
  | Skip | Stmt _ -> acc

let rewrite (f : qec_file) (chosen : string list) : qec_file =
  let cands =
    List.filter_map
      (fun g ->
        if List.mem g.gname chosen then Option.map (fun (k, b, body) -> (g, k, b, body)) (candidate g)
        else None)
      f.gadgets
  in
  let table = List.map (fun (g, k, b, _) -> (g.gname, (g.gformals, k, b))) cands in
  let up p = if requests () then hoist table p else p in
  let gadgets =
    List.map
      (fun g ->
        let g =
          match List.find_opt (fun (c, _, _, _) -> c.gname = g.gname) cands with
          | Some (_, k, b, body) -> { g with gbody = body; gmagic_in = [ (k, b) ] }
          | None -> g
        in
        { g with gbody = up (deliver table g.gbody) })
      f.gadgets
  in
  { f with gadgets; body = up (deliver table f.body) }

(* Rewrite every candidate the authoritative check accepts; the names left out, with why. *)
let apply (f : qec_file) : qec_file * (string * string) list =
  let rec go chosen dropped =
    let f' = rewrite f chosen in
    match Qec_magic_in.validate f' with
    | Ok () -> (f', dropped)
    | Error m -> (
        (* drop the candidate the refusal names, else every one *)
        let named =
          List.filter
            (fun n ->
              let k = "`" ^ n ^ "`" in
              let lk = String.length k and lm = String.length m in
              let rec has i = i + lk <= lm && (String.sub m i lk = k || has (i + 1)) in
              has 0)
            chosen
        in
        match named with
        | n :: _ -> go (List.filter (( <> ) n) chosen) ((n, m) :: dropped)
        | [] -> (f, List.map (fun n -> (n, m)) chosen @ dropped))
  in
  (* only a gadget the .qec itself calls: a gadget invoked otherwise (the rotation items, which the
     staged compiler's word walk calls; Expand_rotations `synthItem`) would lose its request with no
     delivery in its place, and the validator sees no call to check *)
  let calls = List.fold_left (fun acc g -> called acc g.gbody) (called [] f.body) f.gadgets in
  let all =
    List.filter_map
      (fun g ->
        if
          candidate g <> None
          && List.mem g.gname calls
          && not (String.length g.gname >= 9 && String.sub g.gname 0 9 = "synthItem")
        then Some g.gname
        else None)
      f.gadgets
  in
  if all = [] then (f, []) else go all []
