(* Admission of high-rate surgery stated at the .qec layer.

   This is the certificate the generator is checked against; it never trusts the generator.  For the ideal
   circuit (fault tolerance is out of scope) it checks, per `part` against its declared code:
     A-S1  well-formed: sites in range, ancilla ranges tile [0, ancilla), indices exist, a `base` entry of a
           `gives` row is a kept check;
     A-S2  every merged row (kept, deformed, new) commutes with every new row;
     A-S3  each `gives[g]`: the product of the named new and kept checks is the declared logical string, with
           no ancilla support, sign included (Z4 phase);
     A-S4  exactness: the data-only part of the merged group, together with the base checks, spans exactly the
           base checks and the declared products: the window measures nothing else;
     A-S5  `sites=`, `ancilla=`, `cokernel=` equal the recomputed values;
     A-S6  every `by` row is right (z . d(q) = f_R(q) at every new check, R commutes with the products), and the
           `by` rows are complete: for every operator v in the label span of the declared rows that commutes with
           the products (products of rows included), f_v lies in the span of the `by` rows' f.
   and, per `system` and statement: slots tile, products are well-formed (A-S1); statement products equal the
   system's under the `on` binding (A-T1); band widths (A-T3: the window's ancilla, outcome and readout bands;
   the extraction's check band = the merged rows of one round, disjoint from the window's ancilla, and its
   syndrome band = rounds x rows); order surgery, extract, decode of exactly the extraction's syndrome band over
   its rounds, split (A-T4); bound
   blocks distinct (A-T6); a product under a record selector can be left out (A-T7, below).  A-Y1: a declared code symmetry is an automorphism of the declared form (checks and
   orbit rows, as operators); a part declared with it is checked to be invariant and A-S2 then runs on one new
   check per orbit.  Per system, at the level of logical classes: bridge rows well-formed, the bridge
   support of every product cancels (A-S3), exactness of the whole system (A-S4: the parts' kernels with zero
   bridge parity span exactly the products' classes), `bridges=` (A-S5), and the system frame rows: right on
   every new check of every slot, commuting with the products, complete on the cross-slot commutant (A-S6). *)

open Qec_ast
open Gexpr
open Surgery_algebra
open Surgery_parts
open Surgery_system

(* A block index as a linear form: its constant, and its terms (an expression and its literal coefficient,
   sorted, none zero). Sums and products by a literal are multiplied out; any other expression (a variable, a
   truncated subtraction, a quotient) is a term of its own. Two indices with the same terms differ by the
   difference of their constants, whatever the terms' values. *)
let block_form (e : idx) : int * (idx * int) list =
  let rec go k (e : idx) (c, terms) =
    match e with
    | Lit n -> (c + (k * n), terms)
    | Add (a, b) -> go k a (go k b (c, terms))
    | Mul (Lit m, a) | Mul (a, Lit m) -> go (k * m) a (c, terms)
    | e -> (c, (e, k) :: terms)
  in
  let c, terms = go 1 (fold e) (0, []) in
  let sorted = List.sort (fun (a, _) (b, _) -> compare a b) terms in
  let rec merge = function
    | (a, x) :: (b, y) :: rest when a = b -> merge ((a, x + y) :: rest)
    | (_, 0) :: rest -> merge rest
    | t :: rest -> t :: merge rest
    | [] -> []
  in
  (c, merge sorted)

(* A-T7: a product whose factors carry one record selector is measured when the selector is 1 and left out when
   it is 0.  Left out means that its switch rows are not measured: the new checks of its slots whose data letter
   anticommutes with the declared X or Z row of one of its labels.  Every other row of the window commutes with
   those declared rows (a kept or deformed check is a stabilizer times ancilla, a flux row is on ancilla alone),
   so with the switch rows left out the product's logical qubits are untouched.  The window still measures every
   other product when
   - the product has a switch row;
   - no switch row is among the checks another product's outcome is read from (its `gives`), so the other
     outcomes are the same parities;
   - a bridge qubit on a switch row is on switch rows of the same product alone, so it stays in its initial
     state and the frame row read from it is the identity.
   The frame rows stay right: each names a string that commutes with every new check, a fortiori with those
   that remain.  The outcome bit of a product that is left out is not an outcome; a reader is under the selector
   (Qec_window_trace compares the readers).  Returns, per product, its switch rows as (slot, new check). *)
let switch_rows (parts : (string * part_view) list) (sys : surgery_system)
    ((slots : (int * string) list), (products : (int * (int * int) list) list)) : (int * int) list array =
  let view sl = List.assoc (List.assoc sl slots) parts in
  let gives sl g =
    List.find_map
      (function PrGives (g', _, ops, ns, _) when g' = g -> Some (ops, ns) | _ -> None)
      (view sl).part.prows
  in
  let rows =
    Array.of_list
      (List.map
         (fun (j, l) ->
           List.sort_uniq compare
             (List.concat_map
                (fun (sl, g) ->
                  let v = view sl in
                  let k = v.code.Code.k and nnew = Array.length v.newsv in
                  match gives sl g with
                  | None -> refuse "system `%s`: product %d names an undeclared gives" sys.sname j
                  | Some (ops, _) ->
                      List.concat_map
                        (fun (_, li) ->
                          List.filter_map
                            (fun c ->
                              if get v.f_row.(li) c || get v.f_row.(k + li) c then Some (sl, c) else None)
                            (List.init nnew Fun.id))
                        ops)
                l))
         products)
  in
  rows

let check_switch (parts : (string * part_view) list) (sys : surgery_system)
    ((slots : (int * string) list), (products : (int * (int * int) list) list))
    (rows : (int * int) list array) (j : int) =
  let view sl = List.assoc (List.assoc sl slots) parts in
  let mine = Hashtbl.create 16 in
  List.iter (fun r -> Hashtbl.replace mine r ()) rows.(j);
  if rows.(j) = [] then refuse "system `%s`: product %d has no switch row: it cannot be left out" sys.sname j;
  List.iteri
    (fun i (_, l) ->
      if i <> j then
        List.iter
          (fun (sl, g) ->
            List.iter
              (function
                | PrGives (g', _, _, ns, _) when g' = g ->
                    List.iter
                      (fun c ->
                        if Hashtbl.mem mine (sl, c) then
                          refuse
                            "system `%s`: the outcome of product %d is read from a switch row of product %d"
                            sys.sname i j)
                      ns
                | _ -> ())
              (view sl).part.prows)
          l)
    products;
  List.iter
    (function
      | SrBridge (b, l) ->
          if List.exists (fun r -> Hashtbl.mem mine r) l && not (List.for_all (fun r -> Hashtbl.mem mine r) l)
          then
            refuse "system `%s`: bridge qubit %d is on a switch row of product %d and on another row"
              sys.sname b j
      | _ -> ())
    sys.srows

let check_statements ?(syms = [])
    (systems : (string * (surgery_system * ((int * string) list * (int * (int * int) list) list))) list)
    (parts : (string * part_view) list) (body : prog) =
  let open_ = Hashtbl.create 4 and geom = Hashtbl.create 4 and extracted = Hashtbl.create 4 in
  let rec walk = function
    | Skip -> ()
    | Seq (a, b) ->
        walk a;
        walk b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk b
    | Call _ -> ()
    | Stmt (Surgery x) ->
        let sys, (slots, products) =
          match List.assoc_opt x.sys systems with
          | Some v -> v
          | None -> refuse "surgery `%s` names unknown system `%s`" x.wname x.sys
        in
        (* the statement's blocks and products with their families expanded; arrays and hash tables keep A-T1 and
           A-T6 linear in the window's size *)
        let xblocks =
          Array.of_list
            (try surgery_blocks ~blocks:x.blocks ~bfam:x.bfam
             with Refused m -> refuse "surgery `%s`: %s" x.wname m)
        in
        let xproducts =
          Array.of_list
            (try surgery_products ~products:x.products ~pfam:x.pfam
             with Refused m -> refuse "surgery `%s`: %s" x.wname m)
        in
        let slot_part = Hashtbl.create 16 in
        List.iter (fun (sl, p) -> Hashtbl.replace slot_part sl p) slots;
        if Array.length xblocks <> List.length slots then
          refuse "surgery `%s`: %d bound blocks for %d slots" x.wname (Array.length xblocks)
            (List.length slots);
        (* A-T6: distinct blocks. Two blocks of one family are different when they are a literal apart that is not
           zero: literal blocks by their values, the blocks of a statement in a loop (a run of blocks written as
           one loop) by their offsets from the family's first block, which are the same in every trip. A block that
           is not a literal away from the first is refused: two expressions that print differently may still be
           one block at some trip. *)
        let first = Hashtbl.create 4 and seen = Hashtbl.create (Array.length xblocks) in
        Array.iteri
          (fun i (f, b) ->
            let c, terms = block_form b in
            let off =
              match Hashtbl.find_opt first f with
              | None ->
                  Hashtbl.replace first f (i, c, terms, b);
                  0
              | Some (_, c0, terms0, _) when terms = terms0 -> c - c0
              | Some (i0, _, _, b0) ->
                  refuse "surgery `%s`: slots %d and %d are not a literal apart (%s[%s] and %s[%s])" x.wname
                    i0 i f
                    (Gexpr.pp (fold b0))
                    f
                    (Gexpr.pp (fold b))
            in
            match Hashtbl.find_opt seen (f, off) with
            | Some j -> refuse "surgery `%s`: slots %d and %d bound to one block" x.wname j i
            | None -> Hashtbl.replace seen (f, off) i)
          xblocks;
        (* A-T1: the statement's products are the system's under the binding *)
        let products = Array.of_list products in
        if Array.length xproducts <> Array.length products then
          refuse "surgery `%s`: %d products for a system that measures %d" x.wname (Array.length xproducts)
            (Array.length products);
        (* each part's `gives` rows by index, built once per part *)
        let gives_of = Hashtbl.create 8 in
        let gives pname g =
          let tbl =
            match Hashtbl.find_opt gives_of pname with
            | Some t -> t
            | None ->
                let t = Hashtbl.create 64 in
                List.iter
                  (function PrGives (g', _, ops, _, _) -> Hashtbl.replace t g' ops | _ -> ())
                  (List.assoc pname parts).part.prows;
                Hashtbl.replace gives_of pname t;
                t
          in
          Hashtbl.find tbl g
        in
        Array.iteri
          (fun j (tgt : ltarget) ->
            let _, l = products.(j) in
            let want =
              List.concat_map
                (fun (sl, g) ->
                  let f, blk = xblocks.(sl) in
                  List.map (fun (lt, li) -> (f, fold blk, li, lt)) (gives (Hashtbl.find slot_part sl) g))
                l
            in
            let have =
              List.map
                (fun (f : lfactor) ->
                  ( f.lfam,
                    fold f.patch,
                    (match fold f.logical with
                    | Lit v -> v
                    | _ -> refuse "surgery `%s`: a symbolic logical index (option O1 is literal)" x.wname),
                    f.lkind ))
                tgt
            in
            if List.sort compare want <> List.sort compare have then
              refuse "surgery `%s`: product %d is not the system's product[%d] under the `on` binding" x.wname
                j j)
          xproducts;
        (* A-T7: a product under a selector: one selector on every factor, and its switch rows can be left out *)
        let selected =
          List.filter
            (fun j -> List.exists (fun (f : lfactor) -> f.lsel <> None) xproducts.(j))
            (List.init (Array.length xproducts) Fun.id)
        in
        if selected <> [] then begin
          let shape = (slots, Array.to_list products) in
          let rows = switch_rows parts sys shape in
          List.iter
            (fun j ->
              (match xproducts.(j) with
              | f :: rest when f.lsel <> None && List.for_all (fun (g : lfactor) -> g.lsel = f.lsel) rest ->
                  ()
              | _ ->
                  refuse
                    "surgery `%s`: product %d has a factor under a selector and a factor under another or \
                     none"
                    x.wname j);
              check_switch parts sys shape rows j)
            selected
        end;
        (* A-T3 *)
        let anc =
          List.fold_left (fun acc (_, p) -> acc + (List.assoc p parts).part.pancilla) sys.sbridges slots
        in
        let width (b : band) = fold (Sub (b.hi, b.lo)) in
        if width x.sanc <> Lit anc then
          refuse "surgery `%s`: ancilla band width is not the system's %d qubits" x.wname anc;
        if width x.sout <> Lit sys.smeasures then
          refuse "surgery `%s`: outcome band width is not %d" x.wname sys.smeasures;
        (* the merged rows of one round: every slot's base checks (kept or deformed) and new checks; the
           bridged new checks are rows like the others *)
        let rows =
          List.fold_left
            (fun acc (_, p) ->
              let v = List.assoc p parts in
              acc + List.length v.code.stabs + Array.length v.newsv
              + List.length (List.filter (function PrFlux _ -> true | _ -> false) v.part.prows))
            0 slots
        in
        let rows = rows + List.length (List.filter (function SrFlux _ -> true | _ -> false) sys.srows) in
        let slot_views = List.map (fun (_, p) -> List.assoc p parts) slots in
        Hashtbl.replace geom x.wname (x.sanc, rows, sys, slot_views);
        Hashtbl.replace open_ x.wname (Array.to_list xproducts, anc, `Open)
    | Stmt (ExtractSurgery (w, rounds, using, syn)) -> (
        match Hashtbl.find_opt open_ w with
        | Some (ps, anc, `Open) ->
            (* A-T3, extraction: one check qubit per merged row, disjoint from the window's ancilla band, and
                one syndrome bit per merged row per round *)
            let sanc, baseline, sys, slot_views = Hashtbl.find geom w in
            let width (b : band) = fold (Sub (b.hi, b.lo)) in
            let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0 in
            let le a b = fold (Sub (a, b)) = Lit 0 in
            let rows =
              match width using with
              | Lit rows ->
                  ignore
                    (select_graph_protocol ~syms
                       ~codes:(List.map (fun v -> v.code) slot_views)
                       ~parts:(List.map (fun v -> v.part) slot_views)
                       ~system:sys ~check_rows:rows ());
                  rows
              | actual ->
                  refuse "extract surgery `%s`: the check band is %s qubits, the window has %d legacy rows" w
                    (Gexpr.pp actual) baseline
            in
            if not (le using.hi sanc.lo || le sanc.hi using.lo) then
              refuse
                "extract surgery `%s`: the check band is not provably disjoint from the window's ancilla band"
                w;
            if not (same (width syn) (Mul (rounds, Lit rows))) then
              refuse "extract surgery `%s`: the syndrome band is not rounds x %d merged rows" w rows;
            Hashtbl.replace extracted w (rounds, syn);
            Hashtbl.replace open_ w (ps, anc, `Extracted)
        | _ -> refuse "extract surgery `%s` without an open surgery of that name" w)
    | Stmt (Decode (r, Some (CSyn, b))) ->
        (* A-T4: the outcome parities read decoded values, so the window's syndrome band is decoded, over the
           extraction's rounds, between the extraction and the split *)
        let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0 in
        Hashtbl.iter
          (fun w (rounds, syn) ->
            match Hashtbl.find_opt open_ w with
            | Some (ps, anc, `Extracted) when same b.lo syn.lo && same b.hi syn.hi ->
                if not (same r rounds) then
                  refuse "decode of `%s`'s syndrome over %s rounds, the extraction has %s" w
                    (Gexpr.pp (fold r))
                    (Gexpr.pp (fold rounds));
                Hashtbl.replace open_ w (ps, anc, `Decoded)
            | _ -> ())
          extracted
    | Stmt (SplitSurgery (ps, pf, w, b)) -> (
        let ps =
          try surgery_products ~products:ps ~pfam:pf with Refused m -> refuse "split of `%s`: %s" w m
        in
        match Hashtbl.find_opt open_ w with
        | Some (_, _, `Extracted) -> refuse "split of `%s` before the decode of its syndrome band" w
        | Some (want, anc, `Decoded) ->
            if ps <> want then refuse "split of `%s` does not return its surgery's products" w;
            if fold (Sub (b.hi, b.lo)) <> Lit anc then
              refuse "split of `%s`: readout band width is not %d" w anc;
            Hashtbl.remove open_ w
        | Some (_, _, `Open) -> refuse "split of `%s` before its extraction" w
        | _ -> refuse "split of `%s` without an open surgery" w)
    | Stmt _ -> ()
  in
  walk body;
  Hashtbl.iter (fun w _ -> refuse "surgery `%s` is never split" w) open_

let validate (f : qec_file) : (unit, string) result =
  try
    let syms = List.filter_map (function SSym y -> Some y | _ -> None) f.fsurgery in
    List.iter (fun y -> timed ("symmetry " ^ y.yname) (fun () -> check_symmetry f.codes y)) syms;
    let parts =
      List.filter_map
        (function
          | SPart p -> Some (p.pname, timed ("part " ^ p.pname) (fun () -> check_part ~syms f.codes p))
          | _ -> None)
        f.fsurgery
    in
    let systems =
      List.filter_map
        (function
          | SSystem s -> Some (s.sname, (s, timed ("system " ^ s.sname) (fun () -> check_system parts s)))
          | _ -> None)
        f.fsurgery
    in
    timed "statements" (fun () ->
        check_statements ~syms systems parts f.body;
        List.iter (fun g -> check_statements ~syms systems parts g.gbody) f.gadgets);
    Ok ()
  with Invalid m -> Error m
