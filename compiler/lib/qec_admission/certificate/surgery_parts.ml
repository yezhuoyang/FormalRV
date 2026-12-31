(* The certificate of one part of a surgery: its checks, its graph and the protocol of the graph. *)

open Qec_ast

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
