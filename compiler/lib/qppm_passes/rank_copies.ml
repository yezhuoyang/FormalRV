(* `rank-copies` (.qppm -> .qppm, optional, with --point): a recursion whose rank is a number at the
   parameter point becomes one gadget per level.

     gadget g(d, W, x): if d != 0: ...; g(d-1, W, x+1); ...  else: leaf
       with a call g(3, 22, 0) becomes
     gadget g__r0(d, W, x): leaf
     gadget g__r1(d, W, x): ...; g__r0(0, W, x+1); ...
     ...
     gadget g__r3(d, W, x): ...; g__r2(2, W, x+1); ...

   A self-recursive gadget compiles once with one contract, so a call of it is a barrier and its
   children cannot overlap its work (GE21 F24, the lookup tree).  A copy per level is an ordinary call
   chain: the scheduler sees each level's span and contract, and `call-windows` overlaps a node with
   its children.

   A formal is also substituted in a copy when its value is one number: every call from outside the
   recursion passes it that value and the recursion passes it through unchanged (`W`), or every call
   of that copy from the copy above passes one expression of such formals (a node's control,
   `ancBase + d - 1`).  A
   level's span must be a number to be packed, and a child's blocks must be told apart from its
   parent's.  The copies keep the source's formals and spec
   (`Code_layout.clone_origin`), as `Split_residues` and `Clone_by_family` copies do, and a copy's
   `requires` also states the numbers it was made for (`Code_layout.clone_values`), as
   `Shape_copies`' do: without them the carried `requires` cannot tell a level's control from its
   address bit (`reset-read` at GidneyEkera2021's paper point).  A copy's lowered summary would
   double per level, since each node calls the level below twice; with the pass on, a summary keeps
   only the newest writer of a literal record slot (`Gadget_lowering.shadowing_writer`).

   Soundness: substituting the value every caller passes and taking the branch a literal decides.
   A call whose rank is not a number at the point keeps the source gadget, which is kept then. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.rank_copies.cell)
let point : (string * int) list ref = ref []
let max_rank = 16

let rec iter_calls (f : string -> expr list -> unit) : ast -> unit = function
  | Call (nm, args, _) -> f nm args
  | App (a, b) | Ite (_, a, b) ->
      iter_calls f a;
      iter_calls f b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      iter_calls f b
  | _ -> ()

let rec map_calls (f : string -> expr list -> map_expr -> ast) : ast -> ast = function
  | Call (nm, args, m) -> f nm args m
  | App (a, b) -> App (map_calls f a, map_calls f b)
  | Ite (p, a, b) -> Ite (p, map_calls f a, map_calls f b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, map_calls f b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, map_calls f b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, map_calls f b)
  | Cond (c, b) -> Cond (c, map_calls f b)
  | CondNot (c, b) -> CondNot (c, map_calls f b)
  | Embed (o, b) -> Embed (o, map_calls f b)
  | x -> x

(* the branch a literal decides *)
let rec decide : ast -> ast = function
  | Ite (p, a, b) -> (
      let a = decide a and b = decide b in
      match p with
      | PIsZero e -> ( match Gexpr.fold e with Lit 0 -> a | Lit _ -> b | _ -> Ite (p, a, b))
      | PNonzero e -> ( match Gexpr.fold e with Lit 0 -> b | Lit _ -> a | _ -> Ite (p, a, b))
      | PTestBit _ -> Ite (p, a, b))
  | App (a, b) -> App (decide a, decide b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, decide b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, decide b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, decide b)
  | Cond (c, b) -> Cond (c, decide b)
  | CondNot (c, b) -> CondNot (c, decide b)
  | Embed (o, b) -> Embed (o, decide b)
  | x -> x

let index_of (x : string) (l : string list) : int option =
  let rec go i = function [] -> None | y :: r -> if y = x then Some i else go (i + 1) r in
  go 0 l

(* the position of the rank: a formal every self call passes as itself less one *)
let rank_of (g : gadget) : int option =
  let selfs = ref [] in
  iter_calls (fun nm args -> if nm = g.gname then selfs := args :: !selfs) g.gbody;
  if !selfs = [] then None
  else
    let down i (args : expr list) =
      match (List.nth_opt args i, List.nth_opt g.gparams i) with
      | Some a, Some f -> Gexpr.fold a = Gexpr.fold (Sub (Var f, Lit 1))
      | _ -> false
    in
    let rec find i =
      if i >= List.length g.gparams then None
      else if List.for_all (down i) !selfs then Some i
      else find (i + 1)
    in
    find 0

let apply (file : qppm_file) : qppm_file * string list =
  let log = ref [] in
  let say fmt = Printf.ksprintf (fun s -> log := s :: !log) fmt in
  let env0 = List.map (fun (x, n) -> (x, Lit n)) !point in
  let formals = Hashtbl.create 64 in
  List.iter (fun g -> Hashtbl.replace formals g.gname g.gparams) file.gadgets;
  let recursions =
    List.filter_map (fun g -> Option.map (fun r -> (g.gname, (g, r))) (rank_of g)) file.gadgets
  in
  if recursions = [] then (file, [])
  else begin
    (* each formal's value when every outside call passes one value *)
    let single : (string * string, int option) Hashtbl.t = Hashtbl.create 64 in
    let value_env name =
      List.filter_map
        (fun f -> match Hashtbl.find_opt single (name, f) with Some (Some v) -> Some (f, Lit v) | _ -> None)
        (Option.value ~default:[] (Hashtbl.find_opt formals name))
    in
    let eval env e =
      match Gexpr.fold (subst_idx env e) with Lit n -> Some n | _ -> None | exception _ -> None
    in
    let scan caller env body =
      iter_calls
        (fun nm args ->
          if nm <> caller then
            match Hashtbl.find_opt formals nm with
            | Some fs when List.length fs = List.length args ->
                List.iter2
                  (fun f a ->
                    let v = eval env a in
                    match Hashtbl.find_opt single (nm, f) with
                    | None -> Hashtbl.replace single (nm, f) v
                    | Some old when old <> v -> Hashtbl.replace single (nm, f) None
                    | Some _ -> ())
                  fs args
            | _ -> ())
        body
    in
    (* a file lists callees first: from the program down, every caller is settled before its callees *)
    (match file.prog_body with Some b -> scan "" env0 b | None -> ());
    List.iter (fun g -> scan g.gname (value_env g.gname @ env0) g.gbody) (List.rev file.gadgets);
    let copies = Hashtbl.create 16 in
    let copy_name g k = Printf.sprintf "%s__r%d" g k in
    let rec need name k =
      if not (Hashtbl.mem copies (name, k)) then begin
        Hashtbl.replace copies (name, k) ();
        if k > 0 then need name (k - 1)
      end
    in
    let source_kept = Hashtbl.create 8 and entries = Hashtbl.create 8 in
    let rewrite env body =
      map_calls
        (fun nm args m ->
          match List.assoc_opt nm recursions with
          | Some (_, r) -> (
              match eval env (List.nth args r) with
              | Some k when k >= 0 && k <= max_rank ->
                  need nm k;
                  Hashtbl.replace entries (nm, k) ();
                  Call (copy_name nm k, args, m)
              | _ ->
                  Hashtbl.replace source_kept nm ();
                  Call (nm, args, m))
          | None -> Call (nm, args, m))
        body
    in
    let outside =
      List.map
        (fun g ->
          if List.mem_assoc g.gname recursions then g
          else { g with gbody = rewrite (value_env g.gname @ env0) g.gbody })
        file.gadgets
    in
    let prog_body = Option.map (rewrite env0) file.prog_body in
    (* a copy's formals at numbers: [above] is the copy of the rank above, when only it calls this one *)
    let copy_of (g : gadget) (r : int) (k : int) (above : gadget option) : gadget =
      let rank = List.nth g.gparams r in
      (* formals the recursion passes through unchanged, at their one value *)
      let through f =
        let i = Option.get (index_of f g.gparams) in
        let ok = ref true in
        iter_calls
          (fun nm args -> if nm = g.gname && Gexpr.fold (List.nth args i) <> Var f then ok := false)
          g.gbody;
        !ok
      in
      let fixed =
        List.filter_map
          (fun f ->
            match Hashtbl.find_opt single (g.gname, f) with
            | Some (Some v) when f <> rank && through f -> Some (f, Lit v)
            | _ -> None)
          g.gparams
      in
      let from_above =
        match above with
        | None -> []
        | Some up ->
            let sites = ref [] in
            iter_calls (fun nm args -> if nm = copy_name g.gname k then sites := args :: !sites) up.gbody;
            List.concat
              (List.mapi
                 (fun i f ->
                   if i = r || List.mem_assoc f fixed || !sites = [] then []
                   else
                     match List.sort_uniq compare (List.map (fun a -> Gexpr.fold (List.nth a i)) !sites) with
                     | [ e ]
                       when List.for_all (fun v -> List.mem v g.gparams && through v) (Sysc_ir.expr_vars e) ->
                         [ (f, e) ]
                     | _ -> [])
                 g.gparams)
      in
      let env = ((rank, Lit k) :: fixed) @ from_above in
      let body = decide (map_exprs (fun e -> Gexpr.fold (subst_idx env e)) g.gbody) in
      let body =
        map_calls
          (fun nm args m ->
            if nm <> g.gname then Call (nm, args, m)
            else
              match Gexpr.fold (List.nth args r) with
              | Lit j when j >= 0 && j < k -> Call (copy_name g.gname j, args, m)
              | _ ->
                  failwith
                    (Printf.sprintf "rank-copies: `%s` at rank %d: a self call of no lower rank" g.gname k))
          body
      in
      let n = copy_name g.gname k in
      Code_layout.pre_clone_origin := (n, Code_layout.origin_of_pre g.gname) :: !Code_layout.pre_clone_origin;
      Code_layout.clone_origin := (n, Code_layout.origin_of_pre g.gname) :: !Code_layout.clone_origin;
      (* the numbers travel with the copy, as `Shape_copies`' do: every call of it passes the rank k and
         each fixed formal its one value, so its `requires` gains `f = v` (`Qec_requires`) *)
      let values = List.filter_map (fun (f, e) -> match e with Lit v -> Some (f, v) | _ -> None) env in
      Code_layout.clone_values :=
        (n, values @ Option.value ~default:[] (List.assoc_opt g.gname !Code_layout.clone_values))
        :: !Code_layout.clone_values;
      { g with gname = n; gbody = body }
    in
    let gadgets =
      List.concat_map
        (fun g ->
          match List.assoc_opt g.gname recursions with
          | None -> [ g ]
          | Some (src, r) ->
              let ks =
                List.sort compare
                  (Hashtbl.fold (fun (nm, k) () acc -> if nm = g.gname then k :: acc else acc) copies [])
              in
              if ks <> [] then
                say "%s: a copy per rank, %d to %d" g.gname (List.hd ks) (List.nth ks (List.length ks - 1));
              (* from the top down: a copy's formals read the calls of the copy above it *)
              let made =
                List.fold_left
                  (fun acc k ->
                    let above =
                      match acc with
                      | up :: _ when not (Hashtbl.mem entries (g.gname, k)) -> Some up
                      | _ -> None
                    in
                    copy_of src r k above :: acc)
                  [] (List.rev ks)
              in
              made @ if Hashtbl.mem source_kept g.gname || ks = [] then [ g ] else [])
        outside
    in
    ({ file with gadgets; prog_body }, List.rev !log)
  end
