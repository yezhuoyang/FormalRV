(* Index expressions, substitution and the occurrence of a variable. *)

open Index_expr
open Index_memo
open Index_fold

(* Cache negative occurrence answers as well as positive ones: an absent loop
   binder otherwise traverses every represented leaf of a shared clock. *)
let mention_test v =
  let memo =
    match !active_mentions with
    | None -> IndexNodes.create 32
    | Some by_variable -> (
        match Hashtbl.find_opt by_variable v with
        | Some memo ->
            (* Clear between queries, never inside a single DAG traversal. *)
            if IndexNodes.length memo > 262144 then IndexNodes.clear memo;
            memo
        | None ->
            if Hashtbl.length by_variable >= 32 then Hashtbl.clear by_variable;
            let memo = IndexNodes.create 32 in
            Hashtbl.add by_variable v memo;
            memo)
  in
  let rec go x =
    match IndexNodes.find_opt memo x with
    | Some answer -> answer
    | None ->
        let answer =
          match x with
          | Var u -> String.equal u v
          | Lit _ -> false
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> go a || go b
          | Arr (_, e) | TableMax (_, e) -> go e
          | Sum (w, n, b) -> go n || ((not (String.equal w v)) && go b)
          | IfLt _ | RecBand _ -> no_index_image x
        in
        IndexNodes.add memo x answer;
        answer
  in
  go

(** Does [v] occur free in [x]? One copy, next to the one substitution. A loop rule that lays trips out as
    `base + (v - lo) * W` is sound only when `W` does not mention `v`; this is the question it asks before it
    commits. *)
let mentions (v : string) (x : idx) : bool = mention_test v x

(* Simultaneous substitution of index variables.

   One copy, shared by every rail, so that no rail is without it.  Without the
   substitution the R1 call arm advances the caller's cursors by the callee's widths
   in the callee's formal names: `nparH(m, …)` leaves the program's syndrome cursor
   at `n*144`, which the grounded walk then reads at the default `n=3` (a witness the
   artifact never declares) and reports an overlap between `/j=0` and `/nparH/i=3`
   that does not exist.

   Simultaneous, not sequential.  A formal is replaced by its argument as one
   step; the argument itself is not re-substituted.  `f(n, base)` called from a
   body whose own formal is `n` must map the callee's `n` to the caller's `n` and
   stop — re-scanning would chase `n ↦ n ↦ …`.  Names absent from `env` stay
   free, which is exactly what a caller's own formals should do. *)

module SubstitutionSyntax = Hashtbl.Make (struct
  type t = idx

  let equal = equal_shared
  let hash = index_node_hash
end)

(* An explicitly shared memo belongs to one fixed substitution environment. *)
let rec subst_env (env : (string * idx) list) (x : idx) : idx = subst_idx env x

and subst_idx ?(memo = IndexNodes.create 32) (env : (string * idx) list) (x : idx) : idx =
  (* This memo is local to this exact environment. Equal syntax has equal
     substituted syntax even when lowering constructed independent copies. *)
  let syntax = SubstitutionSyntax.create 32 in
  let rec go x =
    match SubstitutionSyntax.find_opt syntax x with
    | Some result -> result
    | None ->
        let result =
          match IndexNodes.find_opt memo x with
          | Some result -> result
          | None ->
              let result = step x in
              IndexNodes.add memo x result;
              result
        in
        SubstitutionSyntax.add syntax x result;
        result
  and step x =
    let binary make a b =
      let left = go a and right = go b in
      if left == a && right == b then x else make left right
    in
    let unary make a =
      let child = go a in
      if child == a then x else make child
    in
    match x with
    | Var v -> ( match List.assoc_opt v env with Some e -> e | None -> x)
    | Lit _ -> x
    | Add (a, b) -> binary (fun a b -> Add (a, b)) a b
    | Sub (a, b) -> binary (fun a b -> Sub (a, b)) a b
    | Mul (a, b) -> binary (fun a b -> Mul (a, b)) a b
    | Pow (a, b) -> binary (fun a b -> Pow (a, b)) a b
    | Div (a, b) -> binary (fun a b -> Div (a, b)) a b
    | Mod (a, b) -> binary (fun a b -> Mod (a, b)) a b
    | Arr (n, a) -> unary (fun a -> Arr (n, a)) a
    | TableMax (n, a) -> unary (fun a -> TableMax (n, a)) a
    (* The binder shadows, so its own entry leaves the environment; and it captures nothing, so it takes another
       name where a value that enters the body reads a variable of this name. *)
    | Sum (w, n, b) ->
        let inner = List.filter (fun (name, _) -> name <> w) env in
        let entering = List.filter (fun (name, _) -> mentions name b) inner in
        let read v = List.exists (fun (_, value) -> mentions v value) entering in
        let rec fresh v = if read v || mentions v b then fresh ("rv_" ^ v) else v in
        let bound = go n in
        if read w then
          let v = fresh ("rv_" ^ w) in
          Sum (v, bound, subst_env ((w, Var v) :: inner) b)
        else
          let body = if List.mem_assoc w env then subst_env inner b else go b in
          if bound == n && body == b then x else Sum (w, bound, body)
    | IfLt _ | RecBand _ -> no_index_image x
  in
  go x
