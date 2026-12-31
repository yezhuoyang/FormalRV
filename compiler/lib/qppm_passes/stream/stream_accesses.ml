(* `stream-z`, what a body does to the data wires. *)

open Gexpr
open Qppm_ast

type report = {
  mutable rewritten : int;
  mutable calls : int; (* of which call windows *)
  mutable kept : int;
  mutable records : gexpr list (* the record count each rewritten read added *);
  mutable obligations : string list (* facts carried as requires, reversed *);
  mutable log : string list (* reversed while running *);
}

let enabled () = !(Optional_passes.stream_z.cell)
let fail fmt = Printf.ksprintf (fun m -> failwith ("stream-z: " ^ m)) fmt

(* Substitution over the whole expression language (`subst_g` is the index sublanguage and
   refuses a conditional or a bounded sum: a call argument may be either), and a fold that keeps
   what the index language cannot read. *)
let rec subst_g (env : (string * gexpr) list) (e : gexpr) : gexpr =
  let s = subst_g env in
  match e with
  | Var x -> ( match List.assoc_opt x env with Some r -> r | None -> e)
  | Lit _ -> e
  | Add (a, b) -> Add (s a, s b)
  | Sub (a, b) -> Sub (s a, s b)
  | Mul (a, b) -> Mul (s a, s b)
  | Pow (a, b) -> Pow (s a, s b)
  | Div (a, b) -> Div (s a, s b)
  | Mod (a, b) -> Mod (s a, s b)
  | Arr (n, x) -> Arr (n, s x)
  | TableMax (n, x) -> TableMax (n, s x)
  | IfLt (a, b, c, d) -> IfLt (s a, s b, s c, s d)
  | RecBand (a, b, c) -> RecBand (s a, s b, s c)
  | Sum (x, n, body) -> Sum (x, s n, subst_g (List.remove_assoc x env) body)

let fold e = try Gexpr.fold e with Refused _ -> e

(* Free variables, over the whole expression language (`Gexpr.mentions` and `Code_layout.free_vars`
   do not read inside a conditional). *)
let rec free_vars_g (acc : string list) (e : gexpr) : string list =
  match e with
  | Var x -> if List.mem x acc then acc else acc @ [ x ]
  | Lit _ -> acc
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      free_vars_g (free_vars_g acc a) b
  | Arr (_, x) | TableMax (_, x) -> free_vars_g acc x
  | IfLt (a, b, c, d) -> List.fold_left free_vars_g acc [ a; b; c; d ]
  | RecBand (a, b, c) -> List.fold_left free_vars_g acc [ a; b; c ]
  | Sum (x, n, body) ->
      let inner = List.filter (fun v -> v <> x) (free_vars_g [] body) in
      List.fold_left (fun acc v -> if List.mem v acc then acc else acc @ [ v ]) (free_vars_g acc n) inner

let mentions v e = List.mem v (free_vars_g [] e)

(* A sound upper bound of an expression without conditionals, for the bound of a loop: a
   conditional is at most the larger of its two values, and `if a < b then a else b` (a minimum)
   is at most a. *)
let rec upper (e : gexpr) : gexpr =
  match e with
  | IfLt (a, b, x, y) when x = a && y = b -> upper a
  | IfLt (_, _, x, y) -> Add (upper x, upper y)
  | Add (a, b) -> Add (upper a, upper b)
  | Mul (a, b) -> Mul (upper a, upper b)
  | Div (a, b) -> Div (upper a, b)
  | Sub (a, b) -> Sub (upper a, b)
  | e -> e

let rec has_cond (e : gexpr) =
  match e with
  | IfLt _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> has_cond a || has_cond b
  | Arr (_, x) | TableMax (_, x) -> has_cond x
  | _ -> false

(* The index-language image of an expression: a conditional becomes its Iverson bracket form.  The
   record indices and the header's record count are index expressions. *)
let idx (e : gexpr) : gexpr = try Gexpr.fold (Gexpr.of_gexpr e) with Refused _ -> e

(* `pp` does not print a conditional (it has no index image); the log does. *)
let rec pp (e : gexpr) : string =
  match Gexpr.pp e with
  | text -> text
  | exception _ -> (
      match e with
      | IfLt (a, b, x, y) -> Printf.sprintf "(if %s < %s then %s else %s)" (pp a) (pp b) (pp x) (pp y)
      | Add (a, b) -> Printf.sprintf "(%s + %s)" (pp a) (pp b)
      | Sub (a, b) -> Printf.sprintf "(%s - %s)" (pp a) (pp b)
      | Mul (a, b) -> Printf.sprintf "(%s * %s)" (pp a) (pp b)
      | Div (a, b) -> Printf.sprintf "(%s / %s)" (pp a) (pp b)
      | Mod (a, b) -> Printf.sprintf "(%s %% %s)" (pp a) (pp b)
      | Pow (a, b) -> Printf.sprintf "(%s ^ %s)" (pp a) (pp b)
      | RecBand _ -> "<record band>"
      | Sum _ -> "<sum>"
      | _ -> "<expression>")

(* Statements and their data factors. *)

let rec pure = function
  | Nop | MeasP _ | Meas _ | FrameP _ | PpmRot _ | PrepMagic _ -> true
  | App (a, b) -> pure a && pure b
  | Cond (_, b) -> pure b
  | _ -> false

(* The data-register factors of a pure statement; a `Meas q` reads `Z q`. *)
let rec factors = function
  | MeasP (fs, _) | FrameP fs -> List.filter (fun f -> f.reg = Q) fs
  | PpmRot r -> List.filter (fun f -> f.reg = Q) r.paxis
  | Meas (q, _) -> [ { reg = Q; kind = Z; qubit = q; sel = None } ]
  | App (a, b) -> factors a @ factors b
  | Cond (_, b) -> factors b
  | _ -> []

let rec flatten = function Nop -> [] | App (a, b) -> flatten a @ flatten b | p -> [ p ]

(* Every expression position of a statement tree, once each. *)
let rec iter_exprs (f : gexpr -> unit) (p : ast) : unit =
  let factor (x : pfactor) =
    f x.qubit;
    Option.iter (fun (s : csite) -> f s.cidx) x.sel
  in
  let pred = function
    | PIsZero e | PNonzero e -> f e
    | PTestBit (a, b) ->
        f a;
        f b
  in
  match p with
  | Nop -> ()
  | App (a, b) ->
      iter_exprs f a;
      iter_exprs f b
  | ForRange (_, lo, hi, b) | ForRangeH (_, lo, hi, b) ->
      f lo;
      f hi;
      iter_exprs f b
  | ForRangeDown (_, hi, b) ->
      f hi;
      iter_exprs f b
  | Ite (q, a, b) ->
      pred q;
      iter_exprs f a;
      iter_exprs f b
  | Cond (c, b) ->
      f c.cidx;
      iter_exprs f b
  | CondNot (c, b) ->
      f c.cidx;
      iter_exprs f b
  | Embed (e, b) ->
      f e;
      iter_exprs f b
  | Call (_, args, m) -> (
      List.iter f args;
      match m with MapId -> () | MapShift e -> f e)
  | MeasP (fs, d) ->
      List.iter factor fs;
      f d.cidx
  | ParityC (_, n, src, q, dst) ->
      f n;
      f src.cidx;
      pred q;
      f dst.cidx
  | Meas (q, c) ->
      f q;
      f c
  | PrepMagic (_, e) -> f e
  | PpmRot r ->
      List.iter factor r.paxis;
      List.iter f [ r.pexp; r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ]
  | FrameP fs | FrameC fs -> List.iter factor fs
  | Gate (GateX a) -> f a
  | Gate (GateCX (a, b)) ->
      f a;
      f b
  | Gate (GateCCX (a, b, c)) ->
      f a;
      f b;
      f c
  | Rot r ->
      f r.rexp;
      List.iter factor r.raxis

(* Accesses: what a body does to the data wires. *)

type access = { wire : gexpr; binders : (string * gexpr * gexpr) list; kind : pkind }

exception Unsummarizable of string

let unsum fmt = Printf.ksprintf (fun m -> raise (Unsummarizable m)) fmt

type sums = {
  table : (string, gadget) Hashtbl.t;
  memo : (string, (access list, string) result) Hashtbl.t;
  bases : (string * string, bool) Hashtbl.t;
  mutable gensym : int;
}

let sums_of (gs : gadget list) =
  let table = Hashtbl.create 16 in
  List.iter (fun g -> if not (Hashtbl.mem table g.gname) then Hashtbl.replace table g.gname g) gs;
  { table; memo = Hashtbl.create 16; bases = Hashtbl.create 16; gensym = 0 }

let shift_by off e = if fold off = Lit 0 then fold e else fold (Add (off, e))

(* Rename the binders of an access to fresh names (outermost first; inner ranges may mention
   outer binders). *)
let rename_binders sm (a : access) : access =
  let outer = List.rev a.binders in
  let env = ref [] and renamed = ref [] in
  List.iter
    (fun (v, lo, hi) ->
      sm.gensym <- sm.gensym + 1;
      let v' = Printf.sprintf "%s__%d" v sm.gensym in
      renamed := (v', fold (subst_g !env lo), fold (subst_g !env hi)) :: !renamed;
      env := (v, Var v') :: !env)
    outer;
  { a with wire = fold (subst_g !env a.wire); binders = !renamed }

(* The accesses of a body, in the body's own formals, its loops' binders innermost first. *)
let rec collect sm stack off binders (p : ast) (out : access list ref) : unit =
  let go b q = collect sm stack off b q out in
  let add k (q : gexpr) = out := { wire = shift_by off q; binders; kind = k } :: !out in
  let factor (f : pfactor) = if f.reg = Q then add f.kind f.qubit in
  match p with
  | Nop | PrepMagic _ | ParityC _ -> ()
  | App (a, b) ->
      go binders a;
      go binders b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> go ((v, lo, hi) :: binders) b
  | ForRangeDown (v, hi, b) -> go ((v, Lit 0, hi) :: binders) b
  | Ite (_, a, b) ->
      go binders a;
      go binders b
  | Cond (_, b) -> go binders b
  | CondNot (_, b) -> go binders b
  | Embed (e, b) -> collect sm stack (shift_by off e) binders b out
  | MeasP (fs, _) | FrameP fs -> List.iter factor fs
  | FrameC fs -> List.iter (fun (f : pfactor) -> if f.reg = Q then add X f.qubit) fs
  | PpmRot r -> List.iter factor r.paxis
  | Rot r -> List.iter factor r.raxis
  | Meas (q, _) -> add Z q
  | Gate (GateX a) -> add X a
  | Gate (GateCX (a, b)) ->
      add X a;
      add X b
  | Gate (GateCCX (a, b, c)) ->
      add X a;
      add X b;
      add X c
  | Call (h, args, m) ->
      let off' = match m with MapId -> off | MapShift e -> shift_by off e in
      let callee =
        match Hashtbl.find_opt sm.table h with Some g -> g | None -> unsum "gadget `%s` is not declared" h
      in
      if List.length callee.gparams <> List.length args then unsum "call `%s` has the wrong arity" h;
      let accs = summary sm stack h in
      let env = List.combine callee.gparams args in
      List.iter
        (fun a ->
          let a = rename_binders sm a in
          out :=
            {
              wire = shift_by off' (subst_g env a.wire);
              binders =
                List.map (fun (v, lo, hi) -> (v, fold (subst_g env lo), fold (subst_g env hi))) a.binders
                @ binders;
              kind = a.kind;
            }
            :: !out)
        accs

and summary sm stack name : access list =
  match Hashtbl.find_opt sm.memo name with
  | Some (Ok l) -> l
  | Some (Error m) -> raise (Unsummarizable m)
  | None -> (
      if List.mem name stack then unsum "gadget `%s` is recursive" name;
      let g = Hashtbl.find sm.table name in
      let out = ref [] in
      match collect sm (name :: stack) (Lit 0) [] g.gbody out with
      | () ->
          let l = List.rev !out in
          Hashtbl.replace sm.memo name (Ok l);
          l
      | exception Unsummarizable m ->
          Hashtbl.replace sm.memo name (Error m);
          raise (Unsummarizable m))

(* [p] occurs in e as an additive base: e[p := p + t] = e + t. *)
let additive p e =
  let t = "rv_sz_t" in
  mentions p e
  &&
  try Code_layout.same (fold (subst_g [ (p, Add (Var p, Var t)) ] e)) (fold (Add (e, Var t)))
  with _ -> false

(* A formal that occurs in g's body only as the additive base of data wires (directly, or as the
   argument of a nested call's base formal). *)
let rec base_only sm stack name p : bool =
  match Hashtbl.find_opt sm.bases (name, p) with
  | Some r -> r
  | None ->
      if List.mem (name, p) stack then false
      else begin
        let g = Hashtbl.find sm.table name in
        let total = ref 0 and good = ref 0 in
        iter_exprs (fun e -> if mentions p e then incr total) g.gbody;
        let factor (f : pfactor) = if f.reg = Q && additive p f.qubit then incr good in
        let rec walk = function
          | Nop | PrepMagic _ | ParityC _ | FrameC _ | Gate _ -> ()
          | App (a, b) ->
              walk a;
              walk b
          | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) -> walk b
          | Ite (_, a, b) ->
              walk a;
              walk b
          | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> walk b
          | MeasP (fs, _) | FrameP fs -> List.iter factor fs
          | PpmRot r -> List.iter factor r.paxis
          | Rot r -> List.iter factor r.raxis
          | Meas (q, _) -> if additive p q then incr good
          | Call (h, args, MapId) -> (
              match Hashtbl.find_opt sm.table h with
              | Some callee when List.length callee.gparams = List.length args ->
                  List.iter2
                    (fun q a ->
                      if mentions p a && additive p a && base_only sm ((name, p) :: stack) h q then incr good)
                    callee.gparams args
              | _ -> ())
          | Call (_, _, MapShift _) -> ()
        in
        walk g.gbody;
        let r = !total > 0 && !total = !good in
        if stack = [] then Hashtbl.replace sm.bases (name, p) r;
        r
      end
