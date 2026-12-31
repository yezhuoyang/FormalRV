(* Admission of `cat` declarations and `catmeasure` statements
   (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A), from the declared codes alone.

   A declaration (`cat NAME on CODE weight=W verify=M:` with rows `gives[g] L[l].. = [-] P[q]..`):
     A-C0  CODE is a declared code; the rows are numbered from 0 in order; no two rows give the same
           logical product;
     A-C1  each representative is the product of the declared logical rows it names times an element
           of the group the checks of CODE generate, sign included;
     A-C2  its weight is at most W.
   A statement (`CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[..) rounds=R -> c[..) ..`, or on
   two blocks `CATF+CATG W = catmeasure .. on F[e], G[e'] stitch=K with ..`):
     A-T1  one declared cat a block, one block or two, two blocks not the same; every factor is a
           logical row of one of the blocks and carries no record selector; a product names a logical
           qubit of a block once;
     A-T2  the part of a product on a block, when its logical qubits are literal, is a row of that
           block's declaration;
     A-C3  the rows of the literal parts on one block have pairwise-disjoint supports (the products
           then commute);
     A-T3  the ancilla band holds, for each product, 2 W qubits for every block it is on and 2 K for
           its stitch, and the outcome band one bit a product and one more for each product on both
           blocks, where their widths are numbers;
     A-T4  `stitch=K` is written exactly when a product is on both blocks;
     A-T5  the bit of a product on both blocks is read, later in the statement's sequence, by a frame
           update of the product's part on the first block (the stitches' known flip).
   A run-time Clifford frame (`frame clifford on F[b] [-]P`):
     A-F1  P has a factor, every factor on one block of a data family (not a logical ancilla), none
           under a record selector, no logical qubit named twice.
   What depends on the point (a symbolic logical qubit, the code of the block's family in a file of
   several codes) is decided by the staged compiler's expansion, which runs the same checks on every
   case (`Sysc_expand`). Algebra: `Cat_measure_certificate`.

   Entry points: [check_decl], [row_of], [oper_of_row], [check_together], [validate]. *)
open Qec_ast
module C = Cat_measure_certificate

exception Invalid of string

let invalid fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt
let same_name a b = String.lowercase_ascii a = String.lowercase_ascii b

let oper_of_row (r : cat_row) : Code.oper =
  {
    Code.negative = r.cgnegative;
    sites = List.map (fun (l, q) -> (q, Surgery_algebra.code_pauli l)) r.cgphysical;
  }

let key (product : (Qppm_ast.pkind * int) list) = List.sort compare product

(** The row that gives a product of literal logical qubits. *)
let row_of (d : cat_decl) (product : (Qppm_ast.pkind * int) list) : cat_row option =
  List.find_opt (fun r -> key r.cglogical = key product) d.crows

(* A declaration is checked once for a code value. *)
let checked : (string * string, Code.block) Hashtbl.t = Hashtbl.create 8

(** A-C0, A-C1 and A-C2. Raises [Invalid]. *)
let check_decl (codes : Code.block list) (d : cat_decl) : Code.block =
  let code =
    match List.find_opt (fun (c : Code.block) -> same_name c.Code.name d.ccode) codes with
    | Some c -> c
    | None -> invalid "cat `%s` names the code `%s`, which the file does not declare" d.cname d.ccode
  in
  match Hashtbl.find_opt checked (d.cname, code.Code.name) with
  | Some c when c == code -> code
  | _ ->
      List.iteri
        (fun i r ->
          if r.cgindex <> i then
            invalid "cat `%s`: row %d is numbered gives[%d]; rows are numbered from 0 in order" d.cname i
              r.cgindex)
        d.crows;
      let keys = List.map (fun r -> key r.cglogical) d.crows in
      if List.length (List.sort_uniq compare keys) <> List.length keys then
        invalid "cat `%s` gives one logical product by two rows" d.cname;
      let g = C.group_of code in
      List.iter
        (fun r ->
          match
            C.check_gives code g ~weight:d.cweight { C.product = r.cglogical; physical = oper_of_row r }
          with
          | Ok () -> ()
          | Error m -> invalid "cat `%s`, gives[%d]: %s" d.cname r.cgindex m)
        d.crows;
      Hashtbl.replace checked (d.cname, code.Code.name) code;
      code

(** A-C3 for rows measured together. Raises [Invalid]. Disjoint representatives commute, and so do the
    products they stand for. *)
let check_together ~(where : string) (rows : cat_row list) : unit =
  match C.check_disjoint (List.map oper_of_row rows) with Ok () -> () | Error m -> invalid "%s: %s" where m

let literal (x : Gexpr.idx) : int option = match Gexpr.fold x with Gexpr.Lit n -> Some n | _ -> None

(* the part of a product on a block: its factors there, the block named as the statement names it *)
let on_block ((fam, patch) : string * Gexpr.idx) (f : lfactor) =
  f.lfam = fam && Gexpr.fold f.patch = Gexpr.fold patch

(** A-T1 to A-T4 for one statement. Returns, for each product on both blocks, its bit and its part on the
    first block (A-T5 is checked on the sequence, [check_sequence]). *)
let check_statement ~(unit_name : string) (codes : Code.block list) (decls : cat_decl list) (s : stmt) :
    (band * ltarget) list =
  match s with
  | CatMeasure c ->
      let where = Printf.sprintf "%s: catmeasure `%s`" unit_name c.cmname in
      (match c.cmblocks with
      | [ _ ] -> ()
      | [ (fa, pa); (fb, pb) ] ->
          if
            fa = fb
            && Gexpr.fold (Gexpr.Sub (pa, pb)) = Gexpr.Lit 0
            && Gexpr.fold (Gexpr.Sub (pb, pa)) = Gexpr.Lit 0
          then invalid "%s names one block twice" where
      | _ -> invalid "%s measures on one block or on two" where);
      if List.length c.cmcats <> List.length c.cmblocks then
        invalid "%s names %d cats for %d blocks" where (List.length c.cmcats) (List.length c.cmblocks);
      let sides =
        List.map2
          (fun cat block ->
            let d =
              match List.find_opt (fun d -> d.cname = cat) decls with
              | Some d -> d
              | None -> invalid "%s names the cat `%s`, which the file does not declare" where cat
            in
            ignore (check_decl codes d);
            (block, d))
          c.cmcats c.cmblocks
      in
      if c.cmproducts = [] then invalid "%s measures no product" where;
      List.iter
        (fun (t : ltarget) ->
          if t = [] then invalid "%s has an empty product" where;
          List.iter
            (fun (f : lfactor) ->
              if f.lsel <> None then invalid "%s: a factor under a record selector" where;
              if not (List.exists (fun (b, _) -> on_block b f) sides) then
                invalid "%s: a factor outside the measured blocks" where)
            t;
          List.iter
            (fun (b, _) ->
              let logicals =
                List.map (fun (f : lfactor) -> Gexpr.fold f.logical) (List.filter (on_block b) t)
              in
              if List.length (List.sort_uniq compare logicals) <> List.length logicals then
                invalid "%s: a product names a logical qubit twice" where)
            sides)
        c.cmproducts;
      (* the literal rows on each block *)
      List.iter
        (fun (b, d) ->
          let rows =
            List.filter_map
              (fun (t : ltarget) ->
                match List.filter (on_block b) t with
                | [] -> None
                | part -> (
                    let lits =
                      List.map
                        (fun (f : lfactor) -> Option.map (fun j -> (f.lkind, j)) (literal f.logical))
                        part
                    in
                    if List.exists Option.is_none lits then None
                    else
                      let product = List.map Option.get lits in
                      match row_of d product with
                      | Some r -> Some r
                      | None ->
                          invalid "%s: the cat `%s` gives no representative of `%s`" where d.cname
                            (C.product_pretty product)))
              c.cmproducts
          in
          check_together ~where rows)
        sides;
      let blocks_of (t : ltarget) = List.filter (fun (b, _) -> List.exists (on_block b) t) sides in
      let two = List.filter (fun t -> List.length (blocks_of t) = 2) c.cmproducts in
      if two <> [] && c.cmstitch < 1 then invalid "%s: a product on two blocks needs `stitch=K`" where;
      if two = [] && c.cmstitch <> 0 then invalid "%s: `stitch=` without a product on two blocks" where;
      let products = List.length c.cmproducts in
      let room =
        List.fold_left
          (fun n t ->
            let bs = blocks_of t in
            List.fold_left (fun n (_, d) -> n + (2 * d.cweight)) n bs
            + if List.length bs = 2 then 2 * c.cmstitch else 0)
          0 c.cmproducts
      in
      let width (b : band) = literal (Gexpr.Sub (b.hi, b.lo)) in
      (match width c.cmanc with
      | Some w when w <> room ->
          invalid "%s: the ancilla band holds %d qubits; the cat states of its %d products take %d" where w
            products room
      | _ -> ());
      (match width c.cmout with
      | Some w when w <> products + List.length two ->
          invalid "%s: the outcome band holds %d bits; %d products, %d of them on two blocks, take %d" where w
            products (List.length two)
            (products + List.length two)
      | _ -> ());
      let first = fst (List.hd sides) in
      List.mapi
        (fun i t ->
          let at = Gexpr.fold (Gexpr.Add (c.cmout.lo, Gexpr.Lit (products + i))) in
          ({ lo = at; hi = Gexpr.fold (Gexpr.Add (at, Gexpr.Lit 1)) }, List.filter (on_block first) t))
        two
  | CliffordFrame { cfaxis; _ } ->
      (match cfaxis with
      | [] -> invalid "%s: a Clifford frame on no factor" unit_name
      | f :: _ ->
          let where =
            Printf.sprintf "%s: frame clifford on %s[%s]" unit_name f.lfam (Gexpr.pp (Gexpr.fold f.patch))
          in
          if f.lfam = "LogicalAncilla" then invalid "%s is on a logical ancilla" where;
          List.iter
            (fun (g : lfactor) ->
              if not (on_block (f.lfam, f.patch) g) then invalid "%s has a factor on another block" where;
              if g.lsel <> None then invalid "%s has a factor under a record selector" where)
            cfaxis;
          let qs = List.map (fun (g : lfactor) -> Gexpr.fold g.logical) cfaxis in
          if List.length (List.sort_uniq compare qs) <> List.length qs then
            invalid "%s names a logical qubit twice" where);
      []
  | _ -> []

(* A-T5 on one sequence of statements. *)
let check_sequence ~(unit_name : string) (check : stmt -> (band * ltarget) list) (items : prog list) : unit =
  let same_band (a : band) (b : band) =
    Gexpr.fold a.lo = Gexpr.fold b.lo && Gexpr.fold a.hi = Gexpr.fold b.hi
  in
  let same_factor (a : lfactor) (b : lfactor) =
    a.lfam = b.lfam && a.lkind = b.lkind
    && Gexpr.fold a.patch = Gexpr.fold b.patch
    && Gexpr.fold a.logical = Gexpr.fold b.logical
  in
  let rec go = function
    | [] -> ()
    | Stmt s :: rest ->
        List.iter
          (fun (bit, part) ->
            let reads = function
              | Stmt (CondFrame ([ SelBits (CRec, b, _) ], t)) ->
                  same_band b bit && List.length t = List.length part && List.for_all2 same_factor t part
              | _ -> false
            in
            if not (List.exists reads rest) then
              invalid
                "%s: no frame update on c[%s] of the part on the first block follows a catmeasure of a \
                 product on two blocks"
                unit_name (Gexpr.pp bit.lo))
          (check s);
        go rest
    | _ :: rest -> go rest
  in
  go items

let rec flatten = function Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]

let rec walk ~unit_name (check : stmt -> (band * ltarget) list) (p : prog) : unit =
  let items = flatten p in
  check_sequence ~unit_name check items;
  List.iter (function ForRange (_, _, _, b) | Guard (_, b) -> walk ~unit_name check b | _ -> ()) items

(** Every declaration and every statement of a file. *)
let validate (f : qec_file) : (unit, string) result =
  try
    let decls = List.filter_map (function SCat d -> Some d | _ -> None) f.fsurgery in
    let names = List.map (fun d -> d.cname) decls in
    if List.length (List.sort_uniq compare names) <> List.length names then
      invalid "two cat declarations of one name";
    List.iter (fun d -> ignore (check_decl f.codes d)) decls;
    walk ~unit_name:"program" (check_statement ~unit_name:"program" f.codes decls) f.body;
    List.iter
      (fun g -> walk ~unit_name:g.gname (check_statement ~unit_name:g.gname f.codes decls) g.gbody)
      f.gadgets;
    Ok ()
  with Invalid m -> Error m
