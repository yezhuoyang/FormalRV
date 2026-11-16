(* Scratch: small analyses of `.qec` bodies shared by optimization passes. *)

open Gexpr
open Qec_ast

let formal_name = function FIdx v -> v | FFam (_, _, v) -> v

let depends v e = fold (subst_idx [ v, Lit 0 ] e) <> fold e

(* The formals among [formals] that a body uses in a patch address (the blocks
   it operates on), directly or by passing them to a callee's block formal.
   [lookup] gives a callee's formals and body; calls it cannot resolve, and
   recursive calls still being analysed, contribute nothing. *)
let block_formals ?(lookup : string -> (formal list * prog) option = fun _ -> None)
    (formals : string list) (body : prog) : string list =
  let memo : (string, string list) Hashtbl.t = Hashtbl.create 8 in
  let rec blocks_of (formals : string list) (body : prog) : string list =
    let used = Hashtbl.create 8 in
    let mark e = List.iter (fun v -> if depends v e then Hashtbl.replace used v ()) formals in
    let see (f : lfactor) = mark f.patch in
    let rec go = function
      | Skip -> ()
      | Call (nm, args) ->
          (match callee nm with
           | Some (cformals, cblocks) when List.length cformals = List.length args ->
               List.iter2 (fun f a -> if List.mem (formal_name f) cblocks then mark a) cformals args
           | _ -> ())
      | Seq (x, y) -> go x; go y
      | ForRange (_, _, _, b) | Guard (_, b) -> go b
      | Stmt s -> (match s with
          | MergeOp (t, Some { mfan = Some fn; _ }) -> List.iter see (t @ [ fn.ffactor ])
          | MergeOp (t, _) | Frame t | CondFrame (_, t) -> List.iter see t
          | MergeBatch (ts, _) -> List.iter (List.iter see) ts
          | Extract (_, Some si) -> Option.iter (List.iter see) si.eparents
          | Split (Some s) -> List.iter see s.yields
          | MeasLogical (f, _) | PrepState (_, PLogical f) -> see f
          | Transversal x -> List.iter see x.tblocks
          | TransversalFan x -> see x.ucover
          | _ -> ()) in
    go body;
    List.filter (Hashtbl.mem used) formals
  and callee nm =
    match Hashtbl.find_opt memo nm with
    | Some bs -> Option.map (fun (fs, _) -> (fs, bs)) (lookup nm)
    | None -> match lookup nm with
      | None -> None
      | Some (fs, b) ->
          Hashtbl.replace memo nm [];
          let bs = blocks_of (List.map formal_name fs) b in
          Hashtbl.replace memo nm bs;
          Some (fs, bs) in
  blocks_of formals body

(* Whether every patch address a call reaches depends on [v]: the body of
   [callee], with its formals bound to [args] (expressions in the caller's
   scope), and every callee it calls in turn.  A recursive call, an unknown
   callee or an argument-count mismatch answers false. *)
let addresses_depend ?(lookup : string -> (formal list * prog) option = fun _ -> None)
    (v : string) (callee : string) (args : idx list) : bool =
  let rec call stack nm args =
    if List.mem nm stack then false else
    match lookup nm with
    | None -> false
    | Some (formals, body) ->
        if List.length formals <> List.length args then false else
        let env = List.map2 (fun f a -> (formal_name f, a)) formals args in
        let sub e = fold (subst_idx env e) in
        (* Logical-ancilla blocks are frame-local: the per-trip logical-ancilla
           base, checked by the caller, places them. *)
        let ok (f : lfactor) = is_lanc f.lfam || depends v (sub f.patch) in
        let rec go = function
          | Skip -> true
          | Call (n, a) -> call (nm :: stack) n (List.map sub a)
          | Seq (x, y) -> go x && go y
          | ForRange (_, _, _, b) | Guard (_, b) -> go b
          | Stmt s -> (match s with
              | MergeOp (t, Some { mfan = Some fn; _ }) -> List.for_all ok (t @ [ fn.ffactor ])
              | MergeOp (t, _) | Frame t | CondFrame (_, t) -> List.for_all ok t
              | Extract (_, Some si) -> (match si.eparents with Some ps -> List.for_all ok ps | None -> true)
              | Split (Some s) -> List.for_all ok s.yields
              | MeasLogical (f, _) | PrepState (_, PLogical f) -> ok f
              | Transversal x -> List.for_all ok x.tblocks
              | TransversalFan x -> ok x.ucover
              | _ -> true) in
        go body in
  call [] callee args

(* The literal coefficient of [v] in [e] when [e] is exactly [e(v:=0) + c·v]
   (c may be negative), or None. *)
let coefficient v e =
  let e0 = fold (subst_idx [ v, Lit 0 ] e) and e1 = fold (subst_idx [ v, Lit 1 ] e) in
  let c = match fold (Sub (e1, e0)), fold (Sub (e0, e1)) with
    | Lit a, Lit 0 -> Some a
    | Lit 0, Lit a -> Some (-a)
    | _ -> None in
  match c with
  | None -> None
  | Some c ->
      let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0 in
      let exact = if c >= 0 then same (fold e) (fold (Add (e0, Mul (Lit c, Var v))))
        else same (fold (Add (e, Mul (Lit (-c), Var v)))) e0 in
      if exact then Some c else None

(* Whether the trips of a loop over [v] whose body calls [callee] with [args]
   touch pairwise disjoint data blocks.  Sufficient condition, checked over
   every patch address a trip reaches (callees included, with their loops):
   each address is base + c·v + δ with ONE literal stride c <> 0 and ONE base,
   δ literal, a callee-loop binder over a literal range widening δ to an
   interval; and one trip's offsets span less than |c|.  Trip j's blocks then
   lie in [base + c·j + min, base + c·j + max], which no other trip's window
   meets.  Anything else (a symbolic offset, a nonlinear or monus address, an
   unknown or recursive callee) answers false.  Logical-ancilla blocks are
   frame-local and placed by the per-trip logical-ancilla base. *)
let trips_disjoint ?(lookup : string -> (formal list * prog) option = fun _ -> None)
    (v : string) (callee : string) (args : idx list) : bool =
  let exception No in
  let stride = ref None and base = ref None and lo = ref 0 and hi = ref 0 in
  let visit (inner : (string * idx * idx) list) (e : idx) =
    let c = match coefficient v e with Some c when c <> 0 -> c | _ -> raise No in
    (match !stride with None -> stride := Some c | Some s -> if s <> c then raise No);
    (* Inner binders: literal coefficient, literal range; evaluated at their low end. *)
    let widen = List.map (fun (b, blo, bhi) ->
      let d = match coefficient b e with Some d -> d | None -> raise No in
      match fold blo, fold bhi with
      | Lit l, Lit h when h > l -> (b, l, h - 1, d)
      | _ -> if d = 0 then (b, 0, 0, 0) else raise No) inner in
    let at_low = fold (subst_idx ((v, Lit 0) :: List.map (fun (b, l, _, _) -> (b, Lit l)) widen) e) in
    let delta = match !base with
      | None -> base := Some at_low; 0
      | Some b -> (match fold (Sub (at_low, b)), fold (Sub (b, at_low)) with
                   | Lit a, Lit 0 -> a | Lit 0, Lit a -> -a | _ -> raise No) in
    let span = List.fold_left (fun (mn, mx) (_, l, h, d) ->
      let b = d * (h - l) in (mn + min 0 b, mx + max 0 b)) (0, 0) widen in
    lo := min !lo (delta + fst span); hi := max !hi (delta + snd span) in
  (* Every loop binder is renamed on entry, so a callee's binder never meets an
     outer binder of the same name that reaches it through the arguments. *)
  let counter = ref 0 in
  let rec call stack inner nm args =
    if List.mem nm stack then raise No;
    match lookup nm with
    | None -> raise No
    | Some (formals, body) ->
        if List.length formals <> List.length args then raise No;
        let rec go env inner p =
          let sub e = fold (subst_idx env e) in
          let see (f : lfactor) = if not (is_lanc f.lfam) then visit inner (sub f.patch) in
          match p with
          | Skip -> ()
          | Call (n, a) -> call (nm :: stack) inner n (List.map sub a)
          | Seq (x, y) -> go env inner x; go env inner y
          | ForRange (b, l, h, body) ->
              incr counter;
              let fresh = Printf.sprintf "%s#%d" b !counter in
              go ((b, Var fresh) :: env) ((fresh, sub l, sub h) :: inner) body
          | Guard (_, b) -> go env inner b
          | Stmt s -> (match s with
              | MergeOp (_, Some { mfan = Some _; _ }) -> raise No
              | MergeOp (t, _) | Frame t | CondFrame (_, t) -> List.iter see t
              | Extract (_, Some si) -> Option.iter (List.iter see) si.eparents
              | Split (Some s) -> List.iter see s.yields
              | MeasLogical (f, _) | PrepState (_, PLogical f) -> see f
              | Transversal x -> List.iter see x.tblocks
              | TransversalFan x -> see x.ucover
              | _ -> ()) in
        go (List.map2 (fun f a -> (formal_name f, a)) formals args) inner body in
  match (try call [] [] callee args; true with No -> false) with
  | false -> false
  | true -> (match !stride with
             | Some c -> !hi - !lo < abs c
             | None -> false)
