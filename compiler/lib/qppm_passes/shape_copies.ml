(* `shape-copies` (.qppm -> .qppm, optional, with --point): a gadget whose formal shapes its time (a
   loop bound) gets a copy per value that formal has at the point.

     gadget look(a, W, t): for S < 2^a: for j < W: ...
       with calls look(5, 34, t0), look(6, 22, t1) becomes
     gadget look__s5_34(a, W, t): for S < 32: for j < 34: ...
     gadget look__s6_22(a, W, t): for S < 64: for j < 22: ...

   The scheduler overlaps what it can time: an item must span a number (a call or a `case` of a span
   in W stays a barrier, and a loop of such a body a serial loop).  An address formal is left alone: it
   does not change the time, and copying by it multiplies the copies for nothing.

   The copies keep the source's formals and spec (`Code_layout.clone_origin`), as `Rank_copies` does; a
   copy's `requires` also states the values it was made for (`Code_layout.clone_values`, read by
   `Qec_requires`): `n = 6`, and the source's clauses with 6 for n.
   A call whose shaping arguments are not numbers at the point keeps the source gadget.
   Soundness: substituting the value the call passes; a gadget is a function of its formals. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.shape_copies.cell)
let point : (string * int) list ref = ref []
let max_copies = 256

(* the names read by the loop bounds of a body *)
let rec bound_names (b : ast) : string list =
  let of_expr e = Sysc_ir.expr_vars e in
  match b with
  | App (a, c) | Ite (_, a, c) -> bound_names a @ bound_names c
  | ForRange (v, lo, hi, x) | ForRangeH (v, lo, hi, x) ->
      List.filter (fun n -> n <> v) (of_expr lo @ of_expr hi @ bound_names x)
  | ForRangeDown (v, hi, x) -> List.filter (fun n -> n <> v) (of_expr hi @ bound_names x)
  | Cond (_, x) | CondNot (_, x) | Embed (_, x) -> bound_names x
  | _ -> []

let apply (file : qppm_file) : qppm_file * string list =
  let by_name = Hashtbl.create 64 in
  List.iter (fun g -> Hashtbl.replace by_name g.gname g) file.gadgets;
  (* the formals that shape a gadget: its own loop bounds, and what it passes to a shaping formal *)
  let shaping = Hashtbl.create 64 in
  let get n = Option.value ~default:[] (Hashtbl.find_opt shaping n) in
  List.iter
    (fun g ->
      Hashtbl.replace shaping g.gname (List.filter (fun f -> List.mem f (bound_names g.gbody)) g.gparams))
    file.gadgets;
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun g ->
        let extra = ref [] in
        Rank_copies.iter_calls
          (fun nm args ->
            match Hashtbl.find_opt by_name nm with
            | Some callee when List.length callee.gparams = List.length args ->
                List.iter2
                  (fun f a ->
                    if List.mem f (get nm) then
                      List.iter
                        (fun x ->
                          if
                            List.mem x g.gparams
                            && (not (List.mem x (get g.gname)))
                            && not (List.mem x !extra)
                          then extra := x :: !extra)
                        (Sysc_ir.expr_vars a))
                  callee.gparams args
            | _ -> ())
          g.gbody;
        if !extra <> [] then (
          changed := true;
          Hashtbl.replace shaping g.gname (!extra @ get g.gname)))
      file.gadgets
  done;
  let log = ref [] in
  let env0 = List.map (fun (x, n) -> (x, Lit n)) !point in
  let eval env e =
    match Gexpr.fold (subst_idx env e) with Lit n -> Some n | _ -> None | exception _ -> None
  in
  let copies = Hashtbl.create 16 and source_of = Hashtbl.create 16 and made = ref [] in
  (* a body under its formals' values: each call to the copy of its shaping values *)
  let rec rewrite (env : (string * expr) list) (b : ast) : ast =
    Rank_copies.map_calls
      (fun nm args m ->
        match Hashtbl.find_opt by_name nm with
        | Some callee when get nm <> [] && List.length callee.gparams = List.length args ->
            let values =
              List.concat
                (List.map2
                   (fun f a ->
                     if List.mem f (get nm) then match eval env a with Some v -> [ (f, v) ] | None -> []
                     else [])
                   callee.gparams args)
            in
            if values = [] || List.length values <> List.length (get nm) then Call (nm, args, m)
            else Call (copy_of callee values, args, m)
        | _ -> Call (nm, args, m))
      b
  and copy_of (g : gadget) (values : (string * int) list) : string =
    let key = (g.gname, List.sort compare values) in
    let sub = List.map (fun (f, v) -> (f, Lit v)) values in
    let why = ref "" in
    match Hashtbl.find_opt copies key with
    | Some n -> n
    | None
      when try
             ignore (map_exprs (fun e -> Gexpr.fold (subst_idx sub e)) g.gbody);
             false
           with Gexpr.Refused r ->
             why := r;
             true ->
        (* a value that makes a term of the body leave the native integers (2^n at n = 2048), or a body
           term the index language cannot hold (a conditional, `IfLt`), has no copy: the call keeps its
           gadget, which means the same *)
        Hashtbl.replace copies key g.gname;
        log :=
          Printf.sprintf "%s: no copy at %s (%s)" g.gname
            (String.concat ", " (List.map (fun (f, v) -> Printf.sprintf "%s = %d" f v) values))
            !why
          :: !log;
        g.gname
    | None ->
        if Hashtbl.length copies >= max_copies then
          failwith (Printf.sprintf "shape-copies: more than %d copies; last asked: %s" max_copies g.gname);
        let n =
          g.gname ^ "__s"
          ^ String.concat "_" (List.map (fun (_, v) -> string_of_int v) (List.sort compare values))
        in
        Hashtbl.replace copies key n;
        Code_layout.pre_clone_origin :=
          (n, Code_layout.origin_of_pre g.gname) :: !Code_layout.pre_clone_origin;
        Code_layout.clone_origin := (n, Code_layout.origin_of_pre g.gname) :: !Code_layout.clone_origin;
        (* the values travel with the copy: its `requires` gains `f = v` and reads v for f *)
        Code_layout.clone_values :=
          (n, values @ Option.value ~default:[] (List.assoc_opt g.gname !Code_layout.clone_values))
          :: !Code_layout.clone_values;
        let body = Rank_copies.decide (map_exprs (fun e -> Gexpr.fold (subst_idx sub e)) g.gbody) in
        let body = rewrite (sub @ env0) body in
        Hashtbl.replace source_of n g.gname;
        made := { g with gname = n; gbody = body } :: !made;
        log :=
          Printf.sprintf "%s: a copy at %s" g.gname
            (String.concat ", " (List.map (fun (f, v) -> Printf.sprintf "%s = %d" f v) values))
          :: !log;
        n
  in
  let prog_body = Option.map (rewrite env0) file.prog_body in
  (* a gadget reached without values: its own calls may still be numbers *)
  let reached = Hashtbl.create 16 in
  let rec reach b =
    Rank_copies.iter_calls
      (fun nm _ ->
        if not (Hashtbl.mem reached nm) then begin
          Hashtbl.replace reached nm ();
          match Hashtbl.find_opt by_name nm with Some g -> reach g.gbody | None -> ()
        end)
      b
  in
  Option.iter reach prog_body;
  (* a gadget the source program never calls is a root of its own (rotation synthesis's `synthItem*`, which
     the System compiler names, not a call): it stays; only a gadget the copies replaced is dropped *)
  let called = Hashtbl.create 16 in
  let rec reach0 b =
    Rank_copies.iter_calls
      (fun nm _ ->
        if not (Hashtbl.mem called nm) then begin
          Hashtbl.replace called nm ();
          match Hashtbl.find_opt by_name nm with Some g -> reach0 g.gbody | None -> ()
        end)
      b
  in
  Option.iter reach0 file.prog_body;
  let live (g : gadget) = Hashtbl.mem reached g.gname || not (Hashtbl.mem called g.gname) in
  let kept =
    List.filter_map
      (fun g -> if live g then Some { g with gbody = rewrite env0 g.gbody } else None)
      file.gadgets
  in
  (* the rewrite of a kept gadget can ask for more copies, which reach further gadgets *)
  List.iter (fun g -> reach g.gbody) !made;
  List.iter (fun g -> reach g.gbody) kept;
  let kept =
    List.filter_map
      (fun g -> if live g then Some { g with gbody = rewrite env0 g.gbody } else None)
      file.gadgets
  in
  if !made = [] then (file, [])
  else begin
    (* a file lists callees first: a copy where its source stood; a copy made while another was made
       (its callee) comes first *)
    let copies_of src = List.filter (fun g -> Hashtbl.find_opt source_of g.gname = Some src) !made in
    let gadgets =
      List.concat_map
        (fun g ->
          let cs = copies_of g.gname in
          let keep = List.filter (fun k -> k.gname = g.gname) kept in
          List.rev cs @ keep)
        file.gadgets
    in
    ({ file with gadgets; prog_body }, List.rev !log)
  end
