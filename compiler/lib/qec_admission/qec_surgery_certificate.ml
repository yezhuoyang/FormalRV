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

exception Invalid of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Invalid m)) fmt

open Surgery_algebra

(* does the string r anticommute with the one-qubit Pauli l at q: read off r's letter at q *)
let anti_at (r : ps) (l : Qppm_ast.pkind) q =
  let x = get r.x q and z = get r.z q in
  match l with Qppm_ast.X -> z | Qppm_ast.Z -> x | Qppm_ast.Y -> x <> z

(* FORMALRV_SURGERY_PROFILE=1: the CPU time of each check on stderr *)
let timed what f =
  if Sys.getenv_opt "FORMALRV_SURGERY_PROFILE" = None then f ()
  else
    let t = Sys.time () in
    let r = f () in
    Printf.eprintf "[surgery certificate] %s %.2f s\n%!" what (Sys.time () -. t);
    r

(* FORMALRV_SURGERY_PROFILE=1: time accumulated in named sub-steps, printed by [acc_report] *)
let acc_on = Sys.getenv_opt "FORMALRV_SURGERY_PROFILE" <> None
let acc_tbl : (string, float) Hashtbl.t = Hashtbl.create 16

let acc what f =
  if not acc_on then f ()
  else
    let t = Sys.time () in
    let r = f () in
    Hashtbl.replace acc_tbl what (Sys.time () -. t +. Option.value ~default:0. (Hashtbl.find_opt acc_tbl what));
    r

let acc_report what =
  if acc_on then begin
    Hashtbl.iter (fun k v -> Printf.eprintf "[surgery certificate]     %s: %s %.2f s\n%!" what k v) acc_tbl;
    Hashtbl.reset acc_tbl
  end

(* One part against its code *)
type part_view = {
  part : surgery_part;
  code : Code.block;
  gives : (int * ps) list;
  nq : int; (* data qubits + part ancilla: the width of the strings below *)
  newsv : (Qppm_ast.pkind * int) option array; (* the data site of each new check *)
  ancv : int list array; (* the part ancilla of each new check *)
  f_row : Bytes.t array; (* per declared row (X rows, then Z rows): the new checks it flips *)
  lrows : ps array; (* the declared rows *)
  by_f : Bytes.t list; (* the flip patterns of the part's `by` operators *)
  gcls : (int * Bytes.t) list; (* per gives: the declared rows (X then Z) its string anticommutes with *)
}

(* Per code, the declared logical rows (X rows, then Z rows) on its data qubits, and for each declared row the
   declared rows it anticommutes with.  A string that is a product of declared rows anticommutes with a declared
   row exactly when an odd number of its factors do, so a `gives` string's class is the XOR of its factors'
   columns: computed once per code, not once per part and per system (a part of LP24 compared each of its 1,456
   `gives` strings with all 2,960 declared rows, three times over).  Keyed by the code value itself. *)
let decl_cache : (string, Code.block * ps array * Bytes.t option array) Hashtbl.t = Hashtbl.create 4

let decl_of (code : Code.block) =
  match Hashtbl.find_opt decl_cache code.name with
  | Some (c, rows, cols) when c == code -> (rows, cols)
  | _ ->
      let k = code.k in
      let rows =
        Array.init (2 * k) (fun j ->
            product_of_rows code.n code
              [ ((if j < k then Qppm_ast.X else Qppm_ast.Z), if j < k then j else j - k) ])
      in
      let cols = Array.make (2 * k) None in
      Hashtbl.replace decl_cache code.name (code, rows, cols);
      (rows, cols)

let anti_col (code : Code.block) (j : int) : Bytes.t =
  let rows, cols = decl_of code in
  match cols.(j) with
  | Some b -> b
  | None ->
      let b = bv (Array.length rows) in
      Array.iteri (fun j' r -> if not (commute r rows.(j)) then flip b j') rows;
      cols.(j) <- Some b;
      b

(* the declared rows the product of [ops] anticommutes with *)
let class_of (code : Code.block) (ops : (Qppm_ast.pkind * int) list) : Bytes.t =
  let k = code.k in
  let b = bv (2 * k) in
  List.iter
    (fun (l, i) ->
      if i < 0 || i >= k then
        refuse "logical row %s[%d] is not declared by code `%s`" (Qppm_ast.pkind_pretty l) i code.name;
      let js = match l with Qppm_ast.X -> [ i ] | Qppm_ast.Z -> [ k + i ] | Qppm_ast.Y -> [ i; k + i ] in
      List.iter (fun j -> xor_into b (anti_col code j)) js)
    ops;
  b

(* A-Y1 : a declared symmetry is a code automorphism of the declared form, exactly:
   every check maps to the check of the shifted index and every orbit row to the row of the shifted label, as
   operators (sign included). *)
let check_symmetry (codes : Code.block list) (y : code_symmetry) =
  let code =
    match List.find_opt (fun (c : Code.block) -> c.name = y.ycode) codes with
    | Some c -> c
    | None -> refuse "symmetry `%s` names undeclared code `%s`" y.yname y.ycode
  in
  let n = code.n and m = y.yorder in
  if n mod m <> 0 then refuse "symmetry `%s`: %d qubits are not whole blocks of %d" y.yname n m;
  let st = Array.of_list code.stabs in
  if Array.length st mod m <> 0 then
    refuse "symmetry `%s`: %d checks are not whole blocks of %d" y.yname (Array.length st) m;
  let shifted (o : Code.oper) =
    of_oper n { o with sites = List.map (fun (q, l) -> (sym_cyc m q 1, l)) o.sites }
  in
  Array.iteri
    (fun i o ->
      if not (equal (shifted o) (of_oper n st.(sym_cyc m i 1))) then
        refuse "symmetry `%s`: check %d is not mapped to check %d" y.yname i (sym_cyc m i 1))
    st;
  if y.ystride * m > code.k then
    refuse "symmetry `%s`: %d orbit labels exceed k = %d" y.yname (y.ystride * m) code.k;
  List.iter
    (fun (name, rows) ->
      let r = Array.of_list rows in
      for i = 0 to (y.ystride * m) - 1 do
        let j = sym_label y.ystride m i 1 in
        if not (equal (shifted r.(i)) (of_oper n r.(j))) then
          refuse "symmetry `%s`: log%s[%d] is not mapped to log%s[%d]" y.yname name i name j
      done)
    [ ("X", code.log_x); ("Z", code.log_z) ]

let check_part ?(syms : code_symmetry list = []) (codes : Code.block list) (pt : surgery_part) : part_view =
  let code =
    match List.find_opt (fun (c : Code.block) -> c.name = pt.pcode) codes with
    | Some c -> c
    | None -> refuse "part `%s` names undeclared code `%s`" pt.pname pt.pcode
  in
  let n = code.n and a = pt.pancilla in
  let nq = n + a in
  let nstab = List.length code.stabs in
  (* A-S1 *)
  let inits = List.filter_map (function PrInit (lo, hi) -> Some (lo, hi) | _ -> None) pt.prows
  and reads = List.filter_map (function PrRead (lo, hi) -> Some (lo, hi) | _ -> None) pt.prows in
  let tiles name rs =
    let cover = Array.make a 0 in
    List.iter
      (fun (lo, hi) ->
        if lo > hi || hi > a then refuse "part `%s`: %s range [%d,%d) outside [0,%d)" pt.pname name lo hi a;
        for k = lo to hi - 1 do
          cover.(k) <- cover.(k) + 1
        done)
      rs;
    Array.iteri
      (fun k c ->
        if c <> 1 then
          refuse "part `%s`: ancilla a.%d is %s %d times (exactly once required)" pt.pname k name c)
      cover
  in
  tiles "initialised" inits;
  tiles "read" reads;
  let news =
    List.filter_map (function PrNew (neg, site, anc) -> Some (neg, site, anc) | _ -> None) pt.prows
  in
  let deforms = List.filter_map (function PrDeform (i, k) -> Some (i, k) | _ -> None) pt.prows in
  let grouped =
    try group_deformations ~checks:nstab ~ancilla:a deforms
    with Invalid_argument m -> refuse "part `%s`: %s" pt.pname m
  in
  let deformed i = i >= 0 && i < nstab && grouped.(i) <> [] in
  let def_groups =
    Array.to_list (Array.mapi (fun i ks -> (i, ks)) grouped) |> List.filter (fun (_, ks) -> ks <> [])
  in
  List.iter
    (fun (_, site, anc) ->
      (match site with
      | Some (_, q) when q >= n -> refuse "part `%s`: data site %d outside the code's %d qubits" pt.pname q n
      | _ -> ());
      List.iter (fun k -> if k >= a then refuse "part `%s`: X[a.%d] outside the ancilla" pt.pname k) anc)
    news;
  (* the rows *)
  let new_rows =
    List.map
      (fun (neg, site, anc) ->
        let p = mk nq in
        (match site with Some (l, q) -> add_letter p q (code_pauli l) | None -> ());
        List.iter (fun k -> add_letter p (n + k) Code.PX) anc;
        if neg then p.e <- (p.e + 2) land 3;
        p)
      news
  in
  let base = List.map (of_oper nq) code.stabs in
  let deformed_rows =
    List.map
      (fun (i, ks) ->
        let p = copy (List.nth base i) in
        List.iter (fun k -> add_letter p (n + k) Code.PZ) ks;
        p)
      def_groups
  in
  let kept = List.filteri (fun i _ -> not (deformed i)) base in
  (* A-S2. With a declared symmetry (O6, step 3) the merged rows are first checked to be invariant, positionally:
     the new check at the shifted index is the image of the new check, and every deformed check maps to a
     deformed check. The symmetry is a code automorphism (A-Y1), so it then maps merged rows to merged rows and
     keeps commutation, and one new check per orbit is checked against all rows. *)
  let reps =
    match pt.pfamily with
    | None -> None
    | Some (yn, a_cyc, _) ->
        let y =
          match List.find_opt (fun y -> y.yname = yn) syms with
          | Some y -> y
          | None -> refuse "part `%s`: undeclared symmetry `%s`" pt.pname yn
        in
        if y.ycode <> pt.pcode then
          refuse "part `%s`: symmetry `%s` is of code `%s`, not `%s`" pt.pname yn y.ycode pt.pcode;
        let m = y.yorder in
        if a_cyc > a || a_cyc mod m <> 0 then
          refuse "part `%s`: cyclic=%d is not whole blocks inside the ancilla" pt.pname a_cyc;
        let na = Array.of_list news in
        if Array.length na mod m <> 0 then
          refuse "part `%s`: %d new checks are not whole blocks of %d" pt.pname (Array.length na) m;
        let row (neg, site, anc) = PrNew (neg, site, List.sort compare anc) in
        let ex r = expand_part_row ~m ~c:y.ystride ~a_cyc ~g_cyc:0 r 1 in
        Array.iteri
          (fun i nw ->
            if ex (row nw) <> row na.(sym_cyc m i 1) then
              refuse "part `%s`: not invariant under `%s`: new check %d does not map to new check %d" pt.pname
                yn i (sym_cyc m i 1))
          na;
        List.iter
          (fun (i, k) ->
            if not (List.mem (sym_cyc m i 1, sym_below a_cyc m k 1) deforms) then
              refuse "part `%s`: not invariant under `%s`: deformed check %d has no image" pt.pname yn i)
          deforms;
        Some (List.filter (fun i -> i mod m = 0) (List.init (Array.length na) (fun i -> i)))
  in
  let new_arr = Array.of_list new_rows in
  (* Rows with disjoint supports commute, so a new check is compared only with the rows that touch one of its
     qubits (its data site and its ancilla): an index from each qubit to the rows on it. *)
  let kept_arr = Array.of_list kept and def_arr = Array.of_list deformed_rows in
  let on_qubit = Array.make nq [] in
  let note q r = on_qubit.(q) <- r :: on_qubit.(q) in
  let kept_base = List.filteri (fun i _ -> not (deformed i)) (List.mapi (fun i o -> (i, o)) code.stabs) in
  List.iteri (fun j (_, (o : Code.oper)) -> List.iter (fun (q, _) -> note q (`Kept j)) o.sites) kept_base;
  List.iteri
    (fun j (i, ks) ->
      List.iter (fun (q, _) -> note q (`Def j)) (List.nth code.stabs i).sites;
      List.iter (fun k -> note (n + k) (`Def j)) ks)
    def_groups;
  List.iteri
    (fun j (_, site, anc) ->
      (match site with Some (_, q) -> note q (`New j) | None -> ());
      List.iter (fun k -> note (n + k) (`New j)) anc)
    news;
  let news_arr = Array.of_list news in
  let check_new i r all_pairs =
    let seen = Hashtbl.create 16 in
    let qubits =
      match news_arr.(i) with
      | _, Some (_, q), anc -> q :: List.map (fun k -> n + k) anc
      | _, None, anc -> List.map (fun k -> n + k) anc
    in
    List.iter
      (fun q ->
        List.iter
          (fun row ->
            if not (Hashtbl.mem seen row) then begin
              Hashtbl.replace seen row ();
              match row with
              | `Kept j ->
                  if not (commute r kept_arr.(j)) then
                    refuse "part `%s`: new check %d anticommutes with kept check %d" pt.pname i j
              | `Def j ->
                  if not (commute r def_arr.(j)) then
                    refuse "part `%s`: new check %d anticommutes with deformed check %d" pt.pname i j
              | `New j ->
                  if (if all_pairs then i <> j else i < j) && not (commute r new_arr.(j)) then
                    refuse "part `%s`: new checks %d and %d anticommute" pt.pname i j
            end)
          on_qubit.(q))
      qubits
  in
  (match reps with
  | None -> Array.iteri (fun i r -> check_new i r false) new_arr
  | Some rs -> List.iter (fun i -> check_new i new_arr.(i) true) rs);
  (* Flux rows (ancilla-only Z checks): well formed (A-S1), and each meets the ancilla of every new check evenly
     (A-S2). They commute with the kept and deformed checks, whose ancilla letters are Z too. Being Z on qubits
     prepared in |0> and commuting with every other row, they add nothing to what the window measures (A-S4). *)
  let fluxes = List.filter_map (function PrFlux ks -> Some ks | _ -> None) pt.prows in
  if fluxes <> [] && pt.pfamily <> None then
    refuse "part `%s`: flux rows in a part declared with a symmetry are not supported" pt.pname;
  let news_on = Array.make a [] in
  List.iteri (fun i (_, _, anc) -> List.iter (fun k -> news_on.(k) <- i :: news_on.(k)) anc) news;
  List.iteri
    (fun fi ks ->
      if ks = [] then refuse "part `%s`: flux row %d is empty" pt.pname fi;
      if List.length (List.sort_uniq compare ks) <> List.length ks then
        refuse "part `%s`: flux row %d repeats an ancilla" pt.pname fi;
      List.iter
        (fun k ->
          if k < 0 || k >= a then
            refuse "part `%s`: flux row %d names Z[a.%d] outside the ancilla" pt.pname fi k)
        ks;
      let odd = Hashtbl.create 16 in
      List.iter
        (fun k ->
          List.iter
            (fun i -> if Hashtbl.mem odd i then Hashtbl.remove odd i else Hashtbl.replace odd i ())
            news_on.(k))
        ks;
      Hashtbl.iter
        (fun i () -> refuse "part `%s`: flux row %d anticommutes with new check %d" pt.pname fi i)
        odd)
    fluxes;
  (* A-S3 *)
  let nnew = List.length new_rows in
  let new_a = Array.of_list new_rows and base_a = Array.of_list base in
  let gives =
    acc "part: gives" @@ fun () ->
    List.filter_map
      (function
        | PrGives (g, neg, ops, ns, bs) ->
            let p = mk nq in
            List.iter
              (fun i ->
                if i < 0 || i >= nnew then refuse "part `%s`: gives[%d] names new[%d] of %d" pt.pname g i nnew;
                mul_into p new_a.(i))
              ns;
            List.iter
              (fun i ->
                if i < 0 || i >= nstab then
                  refuse "part `%s`: gives[%d] names base %d of %d" pt.pname g i nstab;
                if deformed i then
                  refuse "part `%s`: gives[%d] names deformed base check %d (a kept check is required)"
                    pt.pname g i;
                mul_into p base_a.(i))
              bs;
            if not (zero_on p n nq) then refuse "part `%s`: gives[%d] has ancilla support" pt.pname g;
            let want = product_of_rows nq code ops in
            if neg then want.e <- (want.e + 2) land 3;
            if not (Bytes.equal p.x want.x && Bytes.equal p.z want.z) then
              refuse
                "part `%s`: gives[%d]: the product of the named checks is not the declared logical string"
                pt.pname g;
            if p.e <> want.e then
              refuse "part `%s`: gives[%d]: right string, wrong sign (phase i^%d, declared i^%d)" pt.pname g
                p.e want.e;
            Some (g, want)
        | _ -> None)
      pt.prows
  in
  List.iteri
    (fun i (g, _) ->
      List.iteri
        (fun j (g', _) -> if i < j && g = g' then refuse "part `%s`: gives[%d] twice" pt.pname g)
        gives)
    gives;
  (* A-S5 *)
  let sites = List.sort_uniq compare (List.filter_map (fun (_, s, _) -> Option.map snd s) news) in
  if List.length sites <> pt.psites then
    refuse "part `%s`: sites=%d, recomputed %d" pt.pname pt.psites (List.length sites);
  let inc =
    List.map
      (fun (_, _, anc) ->
        let b = Bytes.make ((a + 7) / 8) '\000' in
        List.iter (fun k -> flip b k) anc;
        b)
      news
  in
  let cok = a - rank inc a in
  if cok <> pt.pcokernel then refuse "part `%s`: cokernel=%d, recomputed %d" pt.pname pt.pcokernel cok;
  (* A-S6: by rows *)
  let flipped (r : ps) =
    (* f_R(q) per new check with a data site: a one-qubit anticommutation, read off r at q *)
    List.map
      (fun (_, site, anc) -> match site with None -> (false, anc) | Some (l, q) -> (anti_at r l q, anc))
      news
  in
  let bys = List.filter_map (function PrBy (ops, bits) -> Some (ops, bits) | _ -> None) pt.prows in
  let anc_sets = Array.of_list inc in
  List.iter
    (fun (ops, bits) ->
      let r = product_of_rows nq code ops in
      let zs = Bytes.make ((a + 7) / 8) '\000' in
      List.iter (fun k -> if k < a then flip zs k) bits;
      List.iteri
        (fun i (f, _) ->
          let z = popcount_and anc_sets.(i) zs land 1 = 1 in
          if z <> f then
            refuse "part `%s`: frame row `by` %s is wrong at new check %d" pt.pname
              (String.concat ""
                 (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) i) ops))
              i)
        (flipped r))
    bys;
  (* every `by` operator commutes with every product *)
  List.iter
    (fun (ops, _) ->
      let r = product_of_rows nq code ops in
      List.iter
        (fun (g, p) ->
          if not (commute r p) then
            refuse "part `%s`: frame row `by` %s anticommutes with gives[%d]" pt.pname
              (String.concat ""
                 (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) i) ops))
              g)
        gives)
    bys;
  (* completeness on labels (revision 3, 2.4 item 3): C is the set of label vectors over the 2k declared rows
     (X rows then Z rows) whose operator commutes with every product; f is linear on labels; every f(v), v in C,
     must lie in the span of the f of the `by` operators.  Products of rows count, not single rows only. *)
  let k = code.k in
  let fbits f =
    let b = Bytes.make ((nnew + 7) / 8) '\000' in
    List.iteri (fun i (x, _) -> if x then flip b i) f;
    b
  in
  let lrows =
    acc "part: logical rows" @@ fun () ->
    Array.of_list
      (List.map
         (fun li -> product_of_rows nq code [ li ])
         (List.init k (fun i -> (Qppm_ast.X, i)) @ List.init k (fun i -> (Qppm_ast.Z, i))))
  in
  let f_row = acc "part: f rows" @@ fun () -> Array.map (fun r -> fbits (flipped r)) lrows in
  (* the classes of the gives' strings, from their declared factors (class_of) *)
  let gives_ops =
    List.filter_map (function PrGives (g, _, ops, _, _) -> Some (g, ops) | _ -> None) pt.prows
  in
  let gcls =
    acc "part: classes" @@ fun () ->
    List.map (fun (g, _) -> (g, class_of code (List.assoc g gives_ops))) gives
  in
  let eqs = List.map snd gcls in
  let by_f = List.map (fun (ops, _) -> fbits (flipped (product_of_rows nq code ops))) bys in
  (* A-S4: the data-only part of the merged group, with the base checks, spans exactly the base checks and the
     products. By the row shapes (a new check is one data letter times X on ancilla, a deformed check is a base
     check times one Z on ancilla) the data-only part is the kept checks times { L(u) : u in the kernel of the
     ancilla incidence }, and after A-S2 every L(u) commutes with every base check. So the statement holds on
     logical classes: the classes of the L(u) (anticommutation with the 2k declared rows) span exactly the
     products' classes. Same verdict as the rank over 2 (n + a) columns, at the size of the incidence. *)
  let nl = Array.length lrows in
  let anc_rows =
    List.init a (fun k ->
        let r = Bytes.make ((nnew + 7) / 8) '\000' in
        List.iteri (fun i (_, _, anc) -> if List.mem k anc then flip r i) news;
        r)
  in
  let qcls =
    Array.init nnew (fun i ->
        let c = Bytes.make ((nl + 7) / 8) '\000' in
        Array.iteri (fun j f -> if get f i then flip c j) f_row;
        c)
  in
  let data_cls =
    List.map
      (fun u ->
        let c = Bytes.make ((nl + 7) / 8) '\000' in
        List.iter (fun i -> xor_into c qcls.(i)) (ones nnew u);
        c)
      (null_space nnew anc_rows)
  in
  let prod_cls = eqs in
  let r1, r2, r12 =
    acc "part: ranks" @@ fun () -> (rank data_cls nl, rank prod_cls nl, rank (data_cls @ prod_cls) nl)
  in
  if r1 <> r12 || r2 <> r12 then
    refuse "part `%s`: not exact: the merged code measures %s than the declared products (ranks %d, %d, %d)"
      pt.pname
      (if r1 > r2 then "more" else "less")
      r1 r2 r12;
  let basis = ref [] in
  let reduce v =
    List.iter (fun (w, c) -> if get v c then xor_into v w) !basis;
    v
  in
  let first_one v =
    let rec go i = if i >= 8 * Bytes.length v then None else if get v i then Some i else go (i + 1) in
    go 0
  in
  List.iter
    (fun f ->
      let v = reduce (Bytes.copy f) in
      match first_one v with Some c -> basis := !basis @ [ (v, c) ] | None -> ())
    by_f;
  acc "part: completeness" @@ fun () ->
  List.iter
    (fun u ->
      let fv = Bytes.make ((nnew + 7) / 8) '\000' in
      List.iter (fun j -> xor_into fv f_row.(j)) (ones (2 * k) u);
      if first_one (reduce fv) <> None then
        refuse
          "part `%s`: frame rows incomplete: the preserved operator %s is flipped by the window and no `by` \
           row covers it"
          pt.pname
          (String.concat ""
             (List.map
                (fun j -> if j < k then Printf.sprintf "X[%d]" j else Printf.sprintf "Z[%d]" (j - k))
                (ones (2 * k) u))))
    (null_space (2 * k) eqs);
  acc_report ("part " ^ pt.pname);
  {
    part = pt;
    code;
    gives;
    nq;
    newsv = Array.of_list (List.map (fun (_, site, _) -> site) news);
    ancv = Array.of_list (List.map (fun (_, _, anc) -> anc) news);
    f_row;
    lrows;
    by_f;
    gcls;
  }

(* The optional graph protocol is selected by its larger, serialized extraction
   check band, never by a code/part name. Legacy base+new widths keep their old
   protocol. This first slice covers one connected, positive graph measurement
   with distinct data vertices and no system bridges. *)
type graph_descriptor = {
  gd_base : Code.oper array;
  gd_new : Code.oper array;
  gd_cycles : Code.oper array;
  gd_recovery : Code.oper array;
}

let graph_of_part ?(syms = []) codes (pt : surgery_part) =
  if
    pt.pfamily <> None || pt.pcokernel <= 0 || List.exists (function PrFlux _ -> true | _ -> false) pt.prows
  then None
  else
    let v = check_part ~syms codes pt in
    let code = v.code and a = pt.pancilla in
    let n = code.n and width = Array.length v.newsv in
    try
      if width < 2 then raise Exit;
      let vertex_data =
        Array.map (function Some (l, q) -> Code.uniform (code_pauli l) [ q ] | None -> raise Exit) v.newsv
      in
      let sites = Array.to_list (Array.map (fun (o : Code.oper) -> fst (List.hd o.sites)) vertex_data) in
      if List.length (List.sort_uniq compare sites) <> width then raise Exit;
      let news = List.filter_map (function PrNew (neg, _, _) -> Some neg | _ -> None) pt.prows in
      if List.exists Fun.id news then raise Exit;
      Array.iter
        (fun ks -> if List.length ks <> List.length (List.sort_uniq compare ks) then raise Exit)
        v.ancv;
      let gives =
        List.filter_map
          (function PrGives (g, neg, ops, ns, bs) -> Some (g, neg, ops, ns, bs) | _ -> None)
          pt.prows
      in
      let target =
        match gives with
        | [ (_, false, ops, ns, []) ] when List.sort compare ns = List.init width Fun.id ->
            oper_of_ps n (product_of_rows n code ops)
        | _ -> raise Exit
      in
      let edges =
        List.init a (fun k ->
            match List.init width Fun.id |> List.filter (fun i -> List.mem k v.ancv.(i)) with
            | [ x; y ] -> (x, y)
            | _ -> raise Exit)
      in
      let frame =
        try graph_frame ~code ~target ~vertex_data ~edges with
        | Invalid_argument m when m = "disconnected graph recovery" -> raise Exit
        | Invalid_argument m -> refuse "part `%s`: %s" pt.pname m
      in
      let grouped =
        group_deformations ~checks:(List.length code.stabs) ~ancilla:a
          (List.filter_map (function PrDeform (i, k) -> Some (i, k) | _ -> None) pt.prows)
      in
      let gd_base =
        Array.of_list
          (List.mapi
             (fun i (o : Code.oper) ->
               {
                 o with
                 sites = List.sort compare (o.sites @ List.map (fun k -> (n + k, Code.PZ)) grouped.(i));
               })
             code.stabs)
      in
      let gd_new =
        Array.mapi
          (fun i (o : Code.oper) ->
            { o with sites = List.sort compare (o.sites @ List.map (fun k -> (n + k, Code.PX)) v.ancv.(i)) })
          vertex_data
      in
      let incidence = Array.to_list (Array.map (bits_of a) v.ancv) in
      let gd_cycles =
        Array.of_list
          (List.map (fun b -> Code.uniform Code.PZ (List.map (( + ) n) (ones a b))) (null_space a incidence))
      in
      if Array.length gd_cycles <> pt.pcokernel then refuse "part `%s`: graph cycle count mismatch" pt.pname;
      let checks = Array.to_list gd_base @ Array.to_list gd_new @ Array.to_list gd_cycles in
      let merged_rank, consistent = Code.symplectic_analysis (n + a) checks in
      if (not consistent) || merged_rank <> n + a - code.k + 1 then
        refuse "part `%s`: graph merged rank or signs are invalid" pt.pname;
      let checks = List.map (of_oper (n + a)) checks in
      Array.iter
        (fun op ->
          let p = of_oper (n + a) op in
          if not (List.for_all (commute p) checks) then
            refuse "part `%s`: graph cycle does not commute" pt.pname)
        gd_cycles;
      if List.length frame.preserved <> (2 * code.k) - 1 then
        refuse "part `%s`: graph target is not one logical measurement" pt.pname;
      let parent = List.map (of_oper n) code.stabs in
      let full_rank = rank (List.map (row_bits n) (parent @ frame.preserved)) (2 * n) in
      if full_rank <> n + code.k - 1 then refuse "part `%s`: graph logical centralizer is incomplete" pt.pname;
      List.iter2
        (fun row mask ->
          let lift = of_oper (n + a) (oper_of_ps n row) in
          List.iter (fun k -> add_letter lift (n + k) Code.PZ) mask;
          if not (List.for_all (commute lift) checks) then
            refuse "part `%s`: graph logical lift does not commute" pt.pname)
        frame.preserved frame.readout_masks;
      let target = of_oper n target in
      List.iter
        (fun correction ->
          if not (commute target correction) then
            refuse "part `%s`: graph recovery flips measured target" pt.pname)
        frame.corrections;
      (* Incidence generators span every cycle-compatible edge-readout word.
       Check restored parent signs and every surviving logical sign on them. *)
      Array.iteri
        (fun i op ->
          let word = v.ancv.(i) in
          let correction = mk n in
          List.iter (fun k -> mul_into correction (List.nth frame.corrections k)) word;
          let letter = of_oper n op in
          if not (List.for_all (fun p -> commute correction p = commute letter p) parent) then
            refuse "part `%s`: graph recovery does not restore parent signs" pt.pname;
          List.iter2
            (fun row mask ->
              let sign = List.fold_left (fun b k -> b <> List.mem k mask) false word in
              if (not (commute row correction)) <> sign then
                refuse "part `%s`: graph recovery has the wrong logical sign" pt.pname)
            frame.preserved frame.readout_masks)
        vertex_data;
      Some
        {
          gd_base;
          gd_new;
          gd_cycles;
          gd_recovery = Array.of_list (List.map (oper_of_ps n) frame.corrections);
        }
    with Exit -> None

let select_graph_protocol ?(syms = []) ~codes ~parts ~(system : surgery_system) ~check_rows () =
  let baseline =
    List.fold_left
      (fun sum (p : surgery_part) ->
        let c =
          match List.find_opt (fun (c : Code.block) -> c.name = p.pcode) codes with
          | Some c -> c
          | None -> refuse "graph protocol names undeclared code `%s`" p.pcode
        in
        sum + List.length c.stabs
        + List.length (List.filter (function PrNew _ | PrFlux _ -> true | _ -> false) p.prows))
      0 parts
    + List.length (List.filter (function SrFlux _ -> true | _ -> false) system.srows)
  in
  if check_rows = baseline then None
  else
    let bad () =
      refuse "system `%s`: check width %d selects neither legacy rows nor a supported graph protocol"
        system.sname check_rows
    in
    match parts with
    | [ p ] when system.sbridges = 0 && system.smeasures = 1 && system.sfamily = None -> (
        let rows = List.sort compare system.srows in
        let supported =
          List.exists
            (function
              | PrGives (g, _, _, _, _) ->
                  rows = List.sort compare [ SrSlot (0, 1, p.pname); SrProduct (0, [ (0, g) ]) ]
              | _ -> false)
            p.prows
        in
        if not supported then bad ()
        else
          match graph_of_part ~syms codes p with
          | Some graph when check_rows = baseline + Array.length graph.gd_cycles -> Some graph
          | _ -> bad ())
    | _ -> bad ()

(* Systems and statements *)
(* echelon bases over GF(2): [add] keeps a vector if it is independent, [reduce] clears every pivot *)
let first_one v =
  let rec go i = if i >= 8 * Bytes.length v then None else if get v i then Some i else go (i + 1) in
  go 0

let echelon () =
  let basis = ref [] in
  let reduce v =
    List.iter (fun (w, c) -> if get v c then xor_into v w) !basis;
    v
  in
  let add v =
    let v = reduce (Bytes.copy v) in
    match first_one v with Some c -> basis := !basis @ [ (v, c) ] | None -> ()
  in
  (reduce, add)

let zbits m = Bytes.make ((m + 7) / 8) (Char.chr 0)

(* the flip pattern of a string over a part's new checks *)
let flips_of (v : part_view) (g : ps) =
  let b = zbits (Array.length v.newsv) in
  Array.iteri
    (fun i site -> match site with Some (l, q) -> if anti_at g l q then flip b i | None -> ())
    v.newsv;
  b

(* The system checks work in H, one coordinate per (slot, gives) of the bound parts, never over the labels of all
   slots together: their size is linear in the window (a two-body window binds one data block and up to 1,456
   port blocks of LP24). The reduction is exact, given the part-level checks every bound part passed:
   - A-S4. Every kernel class of a part lies in the span of its gives' classes (part-level A-S4), so it is
     Phi(coordinates), Phi the map from H to the classes over the labels of every slot. Phi is block diagonal
     and its kernel is spanned by the relations among each part's gives' classes, so two subspaces have equal
     images under Phi exactly when they agree modulo the relations: the data-only rows (bridge columns
     eliminated) and the products are compared in H with the relations added to both.
   - A-S6 completeness. With Psi(v) = (<v_s, class of gives g of slot s>), the operators of the label span that
     commute with every product are the lifts of Y = { y in H* : y vanishes on the products and the relations }
     plus ker Psi; ker Psi is a sum of single-slot operators each in its part's commutant, which the part's own
     rows cover (part-level A-S6). So one lift per basis vector of Y is checked against the system rows.
   - A frame row is checked on the slots it touches (its operator, its slot bits, the sites of its bridge bits);
     on every other slot both sides of z . d(q) = f(q) are zero. *)
type part_sys = {
  gpos : (int, int) Hashtbl.t; (* gives index -> position *)
  gnews : Bytes.t array; (* per gives position: the new checks it names *)
  gstr : ps array; (* per gives position: the declared logical string *)
  ncls : int; (* 2k *)
  kernel : (Bytes.t * Bytes.t) list;
      (* kernel basis of the part's incidence, with the coordinates of its class *)
  rels : Bytes.t list; (* relations among the gives' classes, over the positions *)
  lift : int list -> Bytes.t option; (* a label vector pairing to 1 exactly with the given gives positions *)
}

let part_sys (v : part_view) : part_sys =
  let nnew = Array.length v.newsv and nl = Array.length v.lrows in
  let gl = List.filter_map (function PrGives (g, _, _, ns, _) -> Some (g, ns) | _ -> None) v.part.prows in
  let m = List.length gl in
  let gpos = Hashtbl.create (max 1 m) in
  List.iteri (fun i (g, _) -> Hashtbl.replace gpos g i) gl;
  let gnews = Array.of_list (List.map (fun (_, ns) -> bits_of nnew ns) gl) in
  let gcls = Array.of_list (List.map (fun (g, _) -> List.assoc g v.gcls) gl) in
  let piv, zero = rref nl (Array.to_list gcls) in
  (* the class of each new check's letter, then of each kernel vector, as coordinates in the gives *)
  let qcls = Array.init nnew (fun _ -> bv nl) in
  Array.iteri (fun j f -> List.iter (fun i -> flip qcls.(i) j) (ones nnew f)) v.f_row;
  let inc =
    List.init v.part.pancilla (fun k ->
        let r = bv nnew in
        Array.iteri (fun i anc -> if List.mem k anc then flip r i) v.ancv;
        r)
  in
  let kernel =
    List.map
      (fun u ->
        let c = bv nl in
        List.iter (fun i -> xor_into c qcls.(i)) (ones nnew u);
        let co = bv m in
        List.iter
          (fun (r, comb, col) ->
            if get c col then (
              xor_into c r;
              xor_into co comb))
          piv;
        if ones nl c <> [] then
          refuse "part `%s`: a kernel class outside its products (internal: the part-level A-S4 holds)"
            v.part.pname;
        (u, co))
      (null_space nnew inc)
  in
  let sol = solver nl (Array.to_list gcls) in
  (* the solver's answer is verified: it pairs to 1 exactly with [want] *)
  let lift want =
    match sol.solve want with
    | None -> None
    | Some x ->
        if
          List.for_all (fun i -> dot x gcls.(i) = if List.mem i want then 1 else 0) (List.init m (fun i -> i))
        then Some x
        else None
  in
  {
    gpos;
    gnews;
    gstr = Array.of_list (List.map (fun (g, _) -> List.assoc g v.gives) gl);
    ncls = nl;
    kernel;
    rels = zero;
    lift;
  }

(* sparse vectors over the new checks of all slots: (slot, bits) sorted by slot, no all-zero bits *)
let sp_first (v : (int * Bytes.t) list) =
  match v with [] -> None | (sl, b) :: _ -> Option.map (fun i -> (sl, i)) (first_one b)

let sp_xor (a : (int * Bytes.t) list) (b : (int * Bytes.t) list) =
  let rec go a b =
    match (a, b) with
    | [], r | r, [] -> r
    | (sa, xa) :: ra, (sb, xb) :: rb ->
        if sa < sb then (sa, xa) :: go ra b
        else if sb < sa then (sb, xb) :: go a rb
        else
          let x = Bytes.copy xa in
          xor_into x xb;
          if first_one x <> None then (sa, x) :: go ra rb else go ra rb
  in
  go a b

(* the first set bit of b at or after position i *)
let first_from (b : Bytes.t) i =
  let n = Bytes.length b in
  let rec byte k =
    if k >= n then None
    else
      let c = Char.code (Bytes.get b k) in
      if c = 0 then byte (k + 1)
      else
        let rec bit j =
          if j >= 8 then byte (k + 1) else if c land (1 lsl j) <> 0 then Some ((8 * k) + j) else bit (j + 1)
        in
        bit 0
  in
  if i >= 8 * n then None
  else
    let k = i / 8 in
    let c = Char.code (Bytes.get b k) in
    let rec bit j =
      if j >= 8 then byte (k + 1) else if c land (1 lsl j) <> 0 then Some ((8 * k) + j) else bit (j + 1)
    in
    bit (i mod 8)

(* the first set position of a sparse vector at or after (sl, i) *)
let rec sp_next (v : (int * Bytes.t) list) (sl, i) =
  match v with
  | [] -> None
  | (s, b) :: rest -> (
      if s < sl then sp_next rest (sl, i)
      else
        match first_from b (if s = sl then i else 0) with
        | Some j -> Some (s, j)
        | None -> sp_next rest (sl, i))

(* an echelon basis whose rows lead at distinct (slot, bit) positions; [reduce] clears every leading position of a
   vector in one forward scan (the row leading at p changes no position before p) *)
let sp_echelon () =
  let lead = Hashtbl.create 64 in
  let reduce v =
    let rec go v cur =
      match sp_next v cur with
      | None -> v
      | Some ((sl, i) as p) -> (
          match Hashtbl.find_opt lead p with Some r -> go (sp_xor v r) (sl, i + 1) | None -> go v (sl, i + 1))
    in
    go v (min_int, 0)
  in
  let add v =
    let v = reduce v in
    match sp_first v with Some p -> Hashtbl.replace lead p v | None -> ()
  in
  (reduce, add)

let check_system (parts : (string * part_view) list) (s : surgery_system) =
  let slots =
    List.concat_map
      (function
        | SrSlot (lo, hi, p) ->
            if not (List.mem_assoc p parts) then refuse "system `%s`: slot names unknown part `%s`" s.sname p;
            List.init (hi - lo) (fun i -> (lo + i, p))
        | _ -> [])
      s.srows
  in
  let nslots = List.length slots in
  let pname = Array.make nslots "" and seen = Array.make nslots false in
  List.iter
    (fun (j, p) ->
      if j < 0 || j >= nslots || seen.(j) then refuse "system `%s`: slots do not tile [0,%d)" s.sname nslots;
      seen.(j) <- true;
      pname.(j) <- p)
    slots;
  let view = Array.map (fun p -> List.assoc p parts) pname in
  let nnew sl = Array.length view.(sl).newsv in
  let psys = Hashtbl.create 4 in
  let ps_of sl =
    match Hashtbl.find_opt psys pname.(sl) with
    | Some d -> d
    | None ->
        let d = part_sys view.(sl) in
        Hashtbl.replace psys pname.(sl) d;
        d
  in
  let products = List.filter_map (function SrProduct (j, l) -> Some (j, l) | _ -> None) s.srows in
  if List.length products <> s.smeasures then
    refuse "system `%s`: measures=%d but %d products" s.sname s.smeasures (List.length products);
  List.iteri
    (fun i (j, l) ->
      if j <> i then refuse "system `%s`: product[%d] out of order (expected %d)" s.sname j i;
      if l = [] then refuse "system `%s`: product[%d] is empty" s.sname j;
      List.iter
        (fun (sl, g) ->
          if sl < 0 || sl >= nslots then
            refuse "system `%s`: product[%d] names slot %d of %d" s.sname j sl nslots;
          if not (Hashtbl.mem (ps_of sl).gpos g) then
            refuse "system `%s`: product[%d] names %d.gives[%d], which part `%s` does not declare" s.sname j
              sl g pname.(sl))
        l)
    products;
  let gp sl g = Hashtbl.find (ps_of sl).gpos g in
  let prods_on = Array.make nslots [] in
  List.iter (fun (j, l) -> List.iter (fun (sl, g) -> prods_on.(sl) <- (j, g) :: prods_on.(sl)) l) products;
  (* bridge rows (A-S1, A-S5): the sites of each bridge per slot *)
  let nb = s.sbridges in
  let bridges = List.filter_map (function SrBridge (b, l) -> Some (b, l) | _ -> None) s.srows in
  if List.length bridges <> nb then
    refuse "system `%s`: bridges=%d but %d bridge rows" s.sname nb (List.length bridges);
  let bsites = Array.make nb [] in
  List.iteri
    (fun i (b, l) ->
      if b <> i then refuse "system `%s`: bridge[%d] out of order (expected %d)" s.sname b i;
      if l = [] then refuse "system `%s`: bridge[%d] has no site" s.sname b;
      let per = Hashtbl.create 4 in
      List.iter
        (fun (sl, k) ->
          if sl < 0 || sl >= nslots then
            refuse "system `%s`: bridge[%d] names slot %d of %d" s.sname b sl nslots;
          if k < 0 || k >= nnew sl then
            refuse "system `%s`: bridge[%d] names %d.new[%d] of %d" s.sname b sl k (nnew sl);
          (* a thickened part (one with flux rows) is bridged in every layer, so also on its checks without a data site *)
          if
            view.(sl).newsv.(k) = None
            && not (List.exists (function PrFlux _ -> true | _ -> false) view.(sl).part.prows)
          then refuse "system `%s`: bridge[%d] on %d.new[%d], a check without a data site" s.sname b sl k;
          let bits =
            match Hashtbl.find_opt per sl with
            | Some x -> x
            | None ->
                let x = bv (nnew sl) in
                Hashtbl.replace per sl x;
                x
          in
          if get bits k then refuse "system `%s`: bridge[%d] names %d.new[%d] twice" s.sname b sl k;
          flip bits k)
        l;
      bsites.(b) <- List.sort compare (Hashtbl.fold (fun sl x acc -> (sl, x) :: acc) per []))
    bridges;
  let touch = Array.make nslots [] in
  Array.iteri (fun b l -> List.iter (fun (sl, x) -> touch.(sl) <- (b, x) :: touch.(sl)) l) bsites;
  (* A-S2 holds for bridges by form where no flux row names one: a bridge qubit then carries X only, and only in
     new checks. A system flux row (Z on part ancilla of its slot and on bridges) is checked against every new
     check: the ancilla and bridge qubits the two share are even in number. It commutes with the kept, deformed
     and flux rows of the parts, which carry Z or nothing there. *)
  let news_on = Hashtbl.create 4 in
  let on_of sl =
    match Hashtbl.find_opt news_on pname.(sl) with
    | Some t -> t
    | None ->
        let t = Array.make (max 1 view.(sl).part.pancilla) [] in
        Array.iteri (fun i anc -> List.iter (fun k -> t.(k) <- i :: t.(k)) anc) view.(sl).ancv;
        Hashtbl.replace news_on pname.(sl) t;
        t
  in
  List.iteri
    (fun fi -> function
      | SrFlux (o, ancs, bs) ->
          if o < 0 || o >= nslots then
            refuse "system `%s`: flux row %d names slot %d of %d" s.sname fi o nslots;
          if ancs = [] && bs = [] then refuse "system `%s`: flux row %d is empty" s.sname fi;
          if
            List.length (List.sort_uniq compare ancs) <> List.length ancs
            || List.length (List.sort_uniq compare bs) <> List.length bs
          then refuse "system `%s`: flux row %d repeats a qubit" s.sname fi;
          List.iter
            (fun k ->
              if k < 0 || k >= view.(o).part.pancilla then
                refuse "system `%s`: flux row %d names %d.a[%d] outside the part's ancilla" s.sname fi o k)
            ancs;
          List.iter
            (fun b ->
              if b < 0 || b >= nb then
                refuse "system `%s`: flux row %d names bridge[%d] of %d" s.sname fi b nb)
            bs;
          let odd = Hashtbl.create 16 in
          let toggle key =
            if Hashtbl.mem odd key then Hashtbl.remove odd key else Hashtbl.replace odd key ()
          in
          let t = on_of o in
          List.iter (fun k -> List.iter (fun i -> toggle (o, i)) t.(k)) ancs;
          List.iter
            (fun b ->
              List.iter (fun (sl, x) -> List.iter (fun i -> toggle (sl, i)) (ones (nnew sl) x)) bsites.(b))
            bs;
          Hashtbl.iter
            (fun (sl, i) () -> refuse "system `%s`: flux row %d anticommutes with %d.new[%d]" s.sname fi sl i)
            odd
      | _ -> ())
    s.srows;
  (* A-S3, system: the bridge support of every product cancels *)
  timed "  A-S3" @@ fun () ->
  List.iter
    (fun (j, l) ->
      let odd = Hashtbl.create 4 in
      List.iter
        (fun (sl, g) ->
          let gn = (ps_of sl).gnews.(gp sl g) in
          List.iter
            (fun (b, x) ->
              if popcount_and x gn land 1 = 1 then
                Hashtbl.replace odd b (not (Option.value ~default:false (Hashtbl.find_opt odd b))))
            touch.(sl))
        l;
      Hashtbl.iter
        (fun b o -> if o then refuse "system `%s`: product[%d] has support on bridge[%d]" s.sname j b)
        odd)
    products;
  ignore (timed "  part data" (fun () -> Array.iteri (fun sl _ -> ignore (ps_of sl)) view));
  (* H *)
  let hoff = Array.make (nslots + 1) 0 in
  Array.iteri (fun sl _ -> hoff.(sl + 1) <- hoff.(sl) + Hashtbl.length (ps_of sl).gpos) view;
  let ht = hoff.(nslots) in
  let width = ht + nb in
  let shifted sl (x : Bytes.t) w =
    let r = bv w in
    List.iter (fun i -> flip r (hoff.(sl) + i)) (ones (Hashtbl.length (ps_of sl).gpos) x);
    r
  in
  let pvecs w =
    List.map
      (fun (_, l) ->
        let r = bv w in
        List.iter (fun (sl, g) -> flip r (hoff.(sl) + gp sl g)) l;
        r)
      products
  in
  let rels w =
    List.concat (List.init nslots (fun sl -> List.map (fun x -> shifted sl x w) (ps_of sl).rels))
  in
  (* A-S4, system (design 3.4): the data-only part of the merged group is { L(u) : u in the kernel of every part's
     incidence, with zero bridge parity }, times kept checks; its classes must span exactly the products' classes.
     Part-level A-S4 does not imply this: halves on different slots are measured separately without bridges. *)
  let rows =
    timed "  A-S4 rows" @@ fun () ->
    List.concat
      (List.init nslots (fun sl ->
           List.map
             (fun (u, co) ->
               let r = shifted sl co width in
               List.iter (fun (b, x) -> if popcount_and u x land 1 = 1 then flip r (ht + b)) touch.(sl);
               r)
             (ps_of sl).kernel))
  in
  let data_only = timed "  A-S4 eliminate" (fun () -> eliminate_on rows (List.init nb (fun b -> ht + b))) in
  let rl = rels width and pv = pvecs width in
  let r1, r2, r12 =
    timed
      (Printf.sprintf "  A-S4 ranks (%d rows)" (List.length data_only))
      (fun () -> (rank (data_only @ rl) width, rank (pv @ rl) width, rank (data_only @ pv @ rl) width))
  in
  if r1 <> r12 || r2 <> r12 then
    refuse "system `%s`: not exact: the merged system measures %s than its products (ranks %d, %d, %d)"
      s.sname
      (if r1 > r2 then "more" else "less")
      r1 r2 r12;
  (* A-S6, system frame rows, on the slots each touches *)
  let bys = List.filter_map (function SrBy (ops, bits) -> Some (ops, bits) | _ -> None) s.srows in
  if nb = 0 && bys <> [] then refuse "system `%s`: frame rows of a system need bridges > 0" s.sname;
  let part_red = Hashtbl.create 4 in
  let red_of sl =
    match Hashtbl.find_opt part_red pname.(sl) with
    | Some r -> r
    | None ->
        let red, add = echelon () in
        List.iter add view.(sl).by_f;
        Hashtbl.replace part_red pname.(sl) red;
        red
  in
  (* The system echelon eliminates slot by slot in the order of [rank]: the slots fewest frame rows touch first, so a
     slot every row shares (the data block of a two-body window) is eliminated last.  Membership in a span does not
     depend on the order; in slot order a window of 1,456 ports pivoted on the data slot first and every reduction
     filled in across the ports. *)
  let tcount = Array.make nslots 0 in
  List.iter
    (fun (ops, bits) ->
      let sls =
        List.concat_map
          (function
            | SbAnc (sl, _) -> [ sl ] | SbBridge b -> if b >= 0 && b < nb then List.map fst bsites.(b) else [])
          bits
        @ List.map (fun (sl, _, _) -> sl) ops
      in
      List.iter
        (fun sl -> if sl >= 0 && sl < nslots then tcount.(sl) <- tcount.(sl) + 1)
        (List.sort_uniq compare sls))
    bys;
  let rank = Array.make nslots 0 in
  List.iteri
    (fun r sl -> rank.(sl) <- r)
    (List.sort (fun a b -> compare (tcount.(a), a) (tcount.(b), b)) (List.init nslots (fun sl -> sl)));
  let project (per : (int * Bytes.t) list) =
    List.sort
      (fun (a, _) (b, _) -> compare a b)
      (List.filter_map
         (fun (sl, b) ->
           let x = red_of sl (Bytes.copy b) in
           if first_one x = None then None else Some (rank.(sl), x))
         per)
  in
  let sys_reduce, sys_add = sp_echelon () in
  timed "  A-S6 rows" @@ fun () ->
  List.iter
    (fun (ops, bits) ->
      let za = Hashtbl.create 4 and zb = ref [] in
      List.iter
        (function
          | SbAnc (sl, k) ->
              if sl < 0 || sl >= nslots || k < 0 || k >= view.(sl).part.pancilla then
                refuse "system `%s`: frame bit %d.a[%d] out of range" s.sname sl k;
              Hashtbl.replace za sl (k :: Option.value ~default:[] (Hashtbl.find_opt za sl))
          | SbBridge b ->
              if b < 0 || b >= nb then refuse "system `%s`: frame bit bridge[%d] of %d" s.sname b nb;
              zb := b :: !zb)
        bits;
      List.iter
        (fun (sl, _, _) ->
          if sl < 0 || sl >= nslots then refuse "system `%s`: frame row names slot %d of %d" s.sname sl nslots)
        ops;
      let touched =
        List.sort_uniq compare
          (List.map (fun (sl, _, _) -> sl) ops
          @ Hashtbl.fold (fun sl _ acc -> sl :: acc) za []
          @ List.concat_map (fun b -> List.map fst bsites.(b)) !zb)
      in
      let g = Hashtbl.create 4 in
      acc "rows: operators" (fun () ->
          List.iter (fun sl -> Hashtbl.replace g sl (mk view.(sl).nq)) touched;
          List.iter
            (fun (sl, l, i) ->
              mul_into (Hashtbl.find g sl) (product_of_rows view.(sl).nq view.(sl).code [ (l, i) ]))
            ops);
      (* the row commutes with every product (only a product on a touched slot can anticommute with it) *)
      let odd = Hashtbl.create 16 in
      acc "rows: commute with products" (fun () ->
          List.iter
            (fun sl ->
              let gs = Hashtbl.find g sl in
              List.iter
                (fun (j, gi) ->
                  if not (commute gs (ps_of sl).gstr.(gp sl gi)) then
                    Hashtbl.replace odd j (not (Option.value ~default:false (Hashtbl.find_opt odd j))))
                prods_on.(sl))
            touched);
      Hashtbl.iter
        (fun j o -> if o then refuse "system `%s`: a frame row anticommutes with product[%d]" s.sname j)
        odd;
      let fl =
        acc "rows: flips" (fun () ->
            List.map
              (fun sl ->
                let v = view.(sl) in
                let f = flips_of v (Hashtbl.find g sl) in
                let ks = bv v.part.pancilla in
                List.iter (fun k -> flip ks k) (Option.value ~default:[] (Hashtbl.find_opt za sl));
                let bs = List.filter_map (fun b -> List.assoc_opt sl bsites.(b)) !zb in
                Array.iteri
                  (fun i anc ->
                    let lhs =
                      (List.length (List.filter (fun k -> get ks k) anc)
                      + List.length (List.filter (fun x -> get x i) bs))
                      land 1
                      = 1
                    in
                    if lhs <> get f i then
                      refuse "system `%s`: a frame row is wrong at %d.new[%d]" s.sname sl i)
                  v.ancv;
                (sl, f))
              touched)
      in
      acc "rows: echelon" (fun () -> sys_add (project fl)))
    bys;
  acc_report "A-S6 rows";
  (* completeness: one lift per basis vector of Y = { y : y vanishes on the products and the relations } *)
  let ys = acc "completeness: commutant" (fun () -> null_space ht (pvecs ht @ rels ht)) in
  timed "  A-S6 completeness" @@ fun () ->
  List.iteri
    (fun yi y ->
      let per =
        acc "completeness: lifts" (fun () ->
            List.filter_map
              (fun sl ->
                let d = ps_of sl in
                let m = Hashtbl.length d.gpos in
                let want = List.filter (fun i -> get y (hoff.(sl) + i)) (List.init m (fun i -> i)) in
                if want = [] then None
                else
                  match d.lift want with
                  | None ->
                      refuse
                        "system `%s`: no operator with the pairings of commutant vector %d on slot %d \
                         (internal: it vanishes on the relations)"
                        s.sname yi sl
                  | Some x ->
                      let f = bv (nnew sl) in
                      List.iter (fun j -> xor_into f view.(sl).f_row.(j)) (ones d.ncls x);
                      Some (sl, f))
              (List.init nslots (fun sl -> sl)))
      in
      if acc "completeness: reduce" (fun () -> sp_first (sys_reduce (project per))) <> None then
        refuse
          "system `%s`: frame rows incomplete: a preserved operator across slots (commutant vector %d) is \
           flipped and no `by` row covers it"
          s.sname yi)
    ys;
  acc_report "A-S6 completeness";
  (slots, products)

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
