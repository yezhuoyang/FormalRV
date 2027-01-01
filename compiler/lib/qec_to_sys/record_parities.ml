(* Record parities that a listing cannot state as the `.qec` writes them.

   `parity c[b] <- ⊕ v < n . (bands ∧ mask)` is one operation of the listing, which reads one record at
   least and no record twice.  Two shapes break this, and each has an equal one that does not:

   - `n` can be zero, as in `for i < k: when ⊕ v < i . c[v]`: the empty sum takes one term, under a
     mask of zero;
   - no band names `v`, so that every term reads the same records: one term, under the parity of the
     masks.

   Whether `n` can be zero is decided at the parameter point, by the range of every scalar over the
   calls and the loops around it.  A range that is not known changes nothing. *)
open Gexpr
open Qec_ast

let mentions = mention_test

let rec names v = function
  | SelBits (_, b, _) -> mentions v b.lo || mentions v b.hi
  | SelSrc (_, i) -> mentions v i
  | SelNot s -> names v s
  | SelSeam -> false

(* the parity of the masks of [n] terms *)
let mask_parity v n mask =
  let total =
    match n with
    | _ when not (mentions v mask) -> Mul (n, mask)
    | Lit k when k <= 4096 ->
        List.fold_left (fun sum j -> Add (sum, subst_idx [ (v, Lit j) ] mask)) (Lit 0) (List.init k Fun.id)
    | _ -> Sum (v, n, mask)
  in
  fold (Mod (total, Lit 2))

let statement env = function
  | ParityRec (v, n, mask, sels, b) when fold n <> Lit 1 && not (List.exists (names v) sels) ->
      ParityRec (v, Lit 1, mask_parity v (fold n) mask, sels, b)
  | ParityRec (v, n, mask, sels, b) as s -> (
      match Index_range.range env n with
      | Some (0, _) ->
          let some_term = fold (Add (n, Sub (Lit 1, n)))
          and counted = Sub (Lit 1, Sub (Add (Var v, Lit 1), n)) in
          ParityRec (v, some_term, fold (Mul (mask, counted)), sels, b)
      | _ -> s)
  | s -> s

(** The file with every such parity in its equal shape, at the values [point] gives the parameters. *)
let normalize ~(point : (string * int) list) (file : qec_file) : qec_file =
  let formals : (string * string, Index_range.t) Hashtbl.t = Hashtbl.create 64 in
  let gadgets = Hashtbl.create 64 in
  List.iter (fun g -> Hashtbl.replace gadgets g.gname g) file.gadgets;
  let parameter v = Option.map (fun n -> (n, n)) (List.assoc_opt v (point @ file.witness)) in
  let called caller env name args =
    match
      Option.map
        (fun g -> Qec_call_arguments.project_identity g.gformals args)
        (Hashtbl.find_opt gadgets name)
    with
    | Some (Ok bindings) ->
        List.iter
          (fun (formal, arg) ->
            let key = (name, formal) in
            let given = if name = caller then None else Index_range.range env arg in
            Hashtbl.replace formals key
              (match Hashtbl.find_opt formals key with
              | Some known -> Index_range.join known given
              | None -> given))
          bindings
    | _ -> ()
  in
  let rec body caller env p =
    match p with
    | Skip -> p
    | Stmt s -> Stmt (statement env s)
    | Seq (a, b) ->
        let a = body caller env a in
        Seq (a, body caller env b)
    | Guard (sels, b) -> Guard (sels, body caller env b)
    | Call (name, args) ->
        called caller env name args;
        p
    | ForRange (v, lo, hi, b) ->
        let trips = Index_range.(trips (range env lo) (range env hi)) in
        ForRange (v, lo, hi, body caller (fun x -> if x = v then trips else env x) b)
  in
  let program = body "" parameter file.body in
  (* a gadget is declared after those it calls: its own callers come first here *)
  let unit_ g =
    let env v = match Hashtbl.find_opt formals (g.gname, v) with Some r -> r | None -> parameter v in
    { g with gbody = body g.gname env g.gbody }
  in
  { file with body = program; gadgets = List.rev (List.map unit_ (List.rev file.gadgets)) }
