(* Admission of high-rate surgery stated at the .qec layer (owner decisions 2026-10-06; design
   FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery, revision 4, section 3.4).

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
   blocks distinct (A-T6).  A-Y1: a declared code symmetry is an automorphism of the declared form (checks and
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

(* the positions of the ones of a bit row over m positions, and a basis of { u : r . u = 0 for every row r } *)
let ones_of m b = List.filter (fun i -> get b i) (List.init m (fun i -> i))
(* does the string r anticommute with the one-qubit Pauli l at q: read off r's letter at q *)
let anti_at (r : ps) (l : Qppm_ast.pkind) q =
  let x = get r.x q and z = get r.z q in
  match l with Qppm_ast.X -> z | Qppm_ast.Z -> x | Qppm_ast.Y -> x <> z
let null_space_of m (rows : Bytes.t list) : Bytes.t list =
  let rows = ref (List.map Bytes.copy rows) and piv = ref [] in
  for c = 0 to m - 1 do
    match List.partition (fun r -> get r c) !rows with
    | [], _ -> ()
    | pr :: others, rest ->
        List.iter (fun r -> xor_into r pr) others;
        List.iter (fun (r, _) -> if get r c then xor_into r pr) !piv;
        piv := (pr, c) :: !piv; rows := others @ rest
  done;
  let pcols = List.map snd !piv in
  List.filter_map (fun f ->
      if List.mem f pcols then None
      else begin
        let u = Bytes.make ((m + 7) / 8) '\000' in
        flip u f;
        List.iter (fun (r, c) -> if get r f then flip u c) !piv;
        Some u
      end) (List.init m (fun i -> i))

(* ---- one part against its code ---- *)
type part_view = {
  part : surgery_part; code : Code.block; gives : (int * ps) list;
  nq : int;                               (* data qubits + part ancilla: the width of the strings below *)
  newsv : (Qppm_ast.pkind * int) option array;  (* the data site of each new check *)
  ancv : int list array;                  (* the part ancilla of each new check *)
  f_row : Bytes.t array;                  (* per declared row (X rows, then Z rows): the new checks it flips *)
  lrows : ps array;                       (* the declared rows *)
  by_f : Bytes.t list;                    (* the flip patterns of the part's `by` operators *)
}

(* A-Y1 (adoption design O6, step 3): a declared symmetry is a code automorphism of the declared form, exactly:
   every check maps to the check of the shifted index and every orbit row to the row of the shifted label, as
   operators (sign included). *)
let check_symmetry (codes : Code.block list) (y : code_symmetry) =
  let code = match List.find_opt (fun (c : Code.block) -> c.name = y.ycode) codes with
    | Some c -> c | None -> refuse "symmetry `%s` names undeclared code `%s`" y.yname y.ycode in
  let n = code.n and m = y.yorder in
  if n mod m <> 0 then refuse "symmetry `%s`: %d qubits are not whole blocks of %d" y.yname n m;
  let st = Array.of_list code.stabs in
  if Array.length st mod m <> 0 then refuse "symmetry `%s`: %d checks are not whole blocks of %d" y.yname (Array.length st) m;
  let shifted (o : Code.oper) = of_oper n { o with sites = List.map (fun (q, l) -> (sym_cyc m q 1, l)) o.sites } in
  Array.iteri (fun i o -> if not (equal (shifted o) (of_oper n st.(sym_cyc m i 1))) then
                  refuse "symmetry `%s`: check %d is not mapped to check %d" y.yname i (sym_cyc m i 1)) st;
  if y.ystride * m > code.k then refuse "symmetry `%s`: %d orbit labels exceed k = %d" y.yname (y.ystride * m) code.k;
  List.iter (fun (name, rows) ->
      let r = Array.of_list rows in
      for i = 0 to y.ystride * m - 1 do
        let j = sym_label y.ystride m i 1 in
        if not (equal (shifted r.(i)) (of_oper n r.(j))) then
          refuse "symmetry `%s`: log%s[%d] is not mapped to log%s[%d]" y.yname name i name j
      done) [ ("X", code.log_x); ("Z", code.log_z) ]

let check_part ?(syms : code_symmetry list = []) (codes : Code.block list) (pt : surgery_part) : part_view =
  let code = match List.find_opt (fun (c : Code.block) -> c.name = pt.pcode) codes with
    | Some c -> c | None -> refuse "part `%s` names undeclared code `%s`" pt.pname pt.pcode in
  let n = code.n and a = pt.pancilla in
  let nq = n + a in
  let nstab = List.length code.stabs in
  (* A-S1 *)
  let inits = List.filter_map (function PrInit (lo, hi) -> Some (lo, hi) | _ -> None) pt.prows
  and reads = List.filter_map (function PrRead (lo, hi) -> Some (lo, hi) | _ -> None) pt.prows in
  let tiles name rs =
    let cover = Array.make a 0 in
    List.iter (fun (lo, hi) -> if lo > hi || hi > a then refuse "part `%s`: %s range [%d,%d) outside [0,%d)" pt.pname name lo hi a;
                for k = lo to hi - 1 do cover.(k) <- cover.(k) + 1 done) rs;
    Array.iteri (fun k c -> if c <> 1 then refuse "part `%s`: ancilla a.%d is %s %d times (exactly once required)" pt.pname k name c) cover in
  tiles "initialised" inits; tiles "read" reads;
  let news = List.filter_map (function PrNew (neg, site, anc) -> Some (neg, site, anc) | _ -> None) pt.prows in
  let deforms = List.filter_map (function PrDeform (i, k) -> Some (i, k) | _ -> None) pt.prows in
  List.iter (fun (i, k) ->
      if i >= nstab then refuse "part `%s`: deform %d, but code `%s` has %d checks" pt.pname i code.name nstab;
      if k >= a then refuse "part `%s`: deform %d Z[a.%d] outside the ancilla" pt.pname i k) deforms;
  let deformed i = List.exists (fun (j, _) -> j = i) deforms in
  List.iteri (fun i (j, _) -> List.iteri (fun i' (j', _) -> if i < i' && j = j' then
      refuse "part `%s`: base check %d deformed twice" pt.pname j) deforms) deforms;
  List.iter (fun (_, site, anc) ->
      (match site with Some (_, q) when q >= n -> refuse "part `%s`: data site %d outside the code's %d qubits" pt.pname q n | _ -> ());
      List.iter (fun k -> if k >= a then refuse "part `%s`: X[a.%d] outside the ancilla" pt.pname k) anc) news;
  (* the rows *)
  let new_rows = List.map (fun (neg, site, anc) ->
      let p = mk nq in
      (match site with Some (l, q) -> add_letter p q (code_pauli l) | None -> ());
      List.iter (fun k -> add_letter p (n + k) Code.PX) anc;
      if neg then p.e <- (p.e + 2) land 3; p) news in
  let base = List.map (of_oper nq) code.stabs in
  let deformed_rows = List.map (fun (i, k) -> let p = copy (List.nth base i) in add_letter p (n + k) Code.PZ; p) deforms in
  let kept = List.filteri (fun i _ -> not (deformed i)) base in
  (* A-S2. With a declared symmetry (O6, step 3) the merged rows are first checked to be invariant, positionally:
     the new check at the shifted index is the image of the new check, and every deformed check maps to a
     deformed check. The symmetry is a code automorphism (A-Y1), so it then maps merged rows to merged rows and
     keeps commutation, and one new check per orbit is checked against all rows. *)
  let reps = match pt.pfamily with
    | None -> None
    | Some (yn, a_cyc, _) ->
        let y = match List.find_opt (fun y -> y.yname = yn) syms with
          | Some y -> y | None -> refuse "part `%s`: undeclared symmetry `%s`" pt.pname yn in
        if y.ycode <> pt.pcode then refuse "part `%s`: symmetry `%s` is of code `%s`, not `%s`" pt.pname yn y.ycode pt.pcode;
        let m = y.yorder in
        if a_cyc > a || a_cyc mod m <> 0 then refuse "part `%s`: cyclic=%d is not whole blocks inside the ancilla" pt.pname a_cyc;
        let na = Array.of_list news in
        if Array.length na mod m <> 0 then refuse "part `%s`: %d new checks are not whole blocks of %d" pt.pname (Array.length na) m;
        let row (neg, site, anc) = PrNew (neg, site, List.sort compare anc) in
        let ex r = expand_part_row ~m ~c:y.ystride ~a_cyc ~g_cyc:0 r 1 in
        Array.iteri (fun i nw -> if ex (row nw) <> row na.(sym_cyc m i 1) then
                        refuse "part `%s`: not invariant under `%s`: new check %d does not map to new check %d" pt.pname yn i (sym_cyc m i 1)) na;
        List.iter (fun (i, k) -> if not (List.mem (sym_cyc m i 1, sym_below a_cyc m k 1) deforms) then
                      refuse "part `%s`: not invariant under `%s`: deformed check %d has no image" pt.pname yn i) deforms;
        Some (List.filter (fun i -> i mod m = 0) (List.init (Array.length na) (fun i -> i))) in
  let new_arr = Array.of_list new_rows in
  (* Rows with disjoint supports commute, so a new check is compared only with the rows that touch one of its
     qubits (its data site and its ancilla): an index from each qubit to the rows on it. *)
  let kept_arr = Array.of_list kept and def_arr = Array.of_list deformed_rows in
  let on_qubit = Array.make nq [] in
  let note q r = on_qubit.(q) <- r :: on_qubit.(q) in
  let kept_base = List.filteri (fun i _ -> not (deformed i)) (List.mapi (fun i o -> (i, o)) code.stabs) in
  List.iteri (fun j (_, (o : Code.oper)) -> List.iter (fun (q, _) -> note q (`Kept j)) o.sites) kept_base;
  List.iteri (fun j (i, k) -> List.iter (fun (q, _) -> note q (`Def j)) (List.nth code.stabs i).sites; note (n + k) (`Def j)) deforms;
  List.iteri (fun j (_, site, anc) ->
      (match site with Some (_, q) -> note q (`New j) | None -> ());
      List.iter (fun k -> note (n + k) (`New j)) anc) news;
  let news_arr = Array.of_list news in
  let check_new i r all_pairs =
    let seen = Hashtbl.create 16 in
    let qubits = (match news_arr.(i) with (_, Some (_, q), anc) -> q :: List.map (fun k -> n + k) anc
                                         | (_, None, anc) -> List.map (fun k -> n + k) anc) in
    List.iter (fun q -> List.iter (fun row ->
        if not (Hashtbl.mem seen row) then begin
          Hashtbl.replace seen row ();
          match row with
          | `Kept j -> if not (commute r kept_arr.(j)) then refuse "part `%s`: new check %d anticommutes with kept check %d" pt.pname i j
          | `Def j -> if not (commute r def_arr.(j)) then refuse "part `%s`: new check %d anticommutes with deformed check %d" pt.pname i j
          | `New j -> if (if all_pairs then i <> j else i < j) && not (commute r new_arr.(j)) then
                refuse "part `%s`: new checks %d and %d anticommute" pt.pname i j
        end) on_qubit.(q)) qubits in
  (match reps with
   | None -> Array.iteri (fun i r -> check_new i r false) new_arr
   | Some rs -> List.iter (fun i -> check_new i new_arr.(i) true) rs);
  (* A-S3 *)
  let nnew = List.length new_rows in
  let gives = List.filter_map (function
      | PrGives (g, neg, ops, ns, bs) ->
          let p = mk nq in
          List.iter (fun i -> if i >= nnew then refuse "part `%s`: gives[%d] names new[%d] of %d" pt.pname g i nnew;
                      mul_into p (List.nth new_rows i)) ns;
          List.iter (fun i -> if i >= nstab then refuse "part `%s`: gives[%d] names base %d of %d" pt.pname g i nstab;
                      if deformed i then refuse "part `%s`: gives[%d] names deformed base check %d (a kept check is required)" pt.pname g i;
                      mul_into p (List.nth base i)) bs;
          if not (zero_on p n nq) then refuse "part `%s`: gives[%d] has ancilla support" pt.pname g;
          let want = product_of_rows nq code ops in
          if neg then want.e <- (want.e + 2) land 3;
          if not (Bytes.equal p.x want.x && Bytes.equal p.z want.z) then
            refuse "part `%s`: gives[%d]: the product of the named checks is not the declared logical string" pt.pname g;
          if p.e <> want.e then refuse "part `%s`: gives[%d]: right string, wrong sign (phase i^%d, declared i^%d)" pt.pname g p.e want.e;
          Some (g, want)
      | _ -> None) pt.prows in
  List.iteri (fun i (g, _) -> List.iteri (fun j (g', _) -> if i < j && g = g' then refuse "part `%s`: gives[%d] twice" pt.pname g) gives) gives;
  (* A-S5 *)
  let sites = List.sort_uniq compare (List.filter_map (fun (_, s, _) -> Option.map snd s) news) in
  if List.length sites <> pt.psites then refuse "part `%s`: sites=%d, recomputed %d" pt.pname pt.psites (List.length sites);
  let inc = List.map (fun (_, _, anc) -> let b = Bytes.make ((a + 7) / 8) '\000' in List.iter (fun k -> flip b k) anc; b) news in
  let cok = a - rank inc a in
  if cok <> pt.pcokernel then refuse "part `%s`: cokernel=%d, recomputed %d" pt.pname pt.pcokernel cok;
  (* A-S6: by rows *)
  let flipped (r : ps) = (* f_R(q) per new check with a data site: a one-qubit anticommutation, read off r at q *)
    List.map (fun (_, site, anc) -> match site with
        | None -> (false, anc)
        | Some (l, q) -> (anti_at r l q, anc)) news in
  let bys = List.filter_map (function PrBy (ops, bits) -> Some (ops, bits) | _ -> None) pt.prows in
  let anc_sets = Array.of_list inc in
  List.iter (fun (ops, bits) ->
      let r = product_of_rows nq code ops in
      let zs = Bytes.make ((a + 7) / 8) '\000' in
      List.iter (fun k -> if k < a then flip zs k) bits;
      List.iteri (fun i (f, _) ->
          let z = popcount_and anc_sets.(i) zs land 1 = 1 in
          if z <> f then refuse "part `%s`: frame row `by` %s is wrong at new check %d" pt.pname
              (String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) i) ops)) i)
        (flipped r)) bys;
  (* every `by` operator commutes with every product *)
  List.iter (fun (ops, _) ->
      let r = product_of_rows nq code ops in
      List.iter (fun (g, p) -> if not (commute r p) then
          refuse "part `%s`: frame row `by` %s anticommutes with gives[%d]" pt.pname
            (String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) i) ops)) g) gives) bys;
  (* completeness on labels (revision 3, 2.4 item 3): C is the set of label vectors over the 2k declared rows
     (X rows then Z rows) whose operator commutes with every product; f is linear on labels; every f(v), v in C,
     must lie in the span of the f of the `by` operators.  Products of rows count, not single rows only. *)
  let k = code.k in
  let fbits f = let b = Bytes.make ((nnew + 7) / 8) '\000' in List.iteri (fun i (x, _) -> if x then flip b i) f; b in
  let lrows = Array.of_list (List.map (fun li -> product_of_rows nq code [ li ])
                               (List.init k (fun i -> (Qppm_ast.X, i)) @ List.init k (fun i -> (Qppm_ast.Z, i)))) in
  let f_row = Array.map (fun r -> fbits (flipped r)) lrows in
  let eqs = List.map (fun (_, p) ->
      let b = Bytes.make ((2 * k + 7) / 8) '\000' in
      Array.iteri (fun j r -> if not (commute r p) then flip b j) lrows; b) gives in
  let by_f = List.map (fun (ops, _) -> fbits (flipped (product_of_rows nq code ops))) bys in
  (* A-S4: the data-only part of the merged group, with the base checks, spans exactly the base checks and the
     products. By the row shapes (a new check is one data letter times X on ancilla, a deformed check is a base
     check times one Z on ancilla) the data-only part is the kept checks times { L(u) : u in the kernel of the
     ancilla incidence }, and after A-S2 every L(u) commutes with every base check. So the statement holds on
     logical classes: the classes of the L(u) (anticommutation with the 2k declared rows) span exactly the
     products' classes. Same verdict as the rank over 2 (n + a) columns, at the size of the incidence. *)
  let nl = Array.length lrows in
  let anc_rows = List.init a (fun k ->
      let r = Bytes.make ((nnew + 7) / 8) '\000' in
      List.iteri (fun i (_, _, anc) -> if List.mem k anc then flip r i) news; r) in
  let qcls = Array.init nnew (fun i ->
      let c = Bytes.make ((nl + 7) / 8) '\000' in
      Array.iteri (fun j f -> if get f i then flip c j) f_row; c) in
  let data_cls = List.map (fun u ->
      let c = Bytes.make ((nl + 7) / 8) '\000' in
      List.iter (fun i -> xor_into c qcls.(i)) (ones_of nnew u); c) (null_space_of nnew anc_rows) in
  let prod_cls = List.map (fun (_, p) ->
      let c = Bytes.make ((nl + 7) / 8) '\000' in
      Array.iteri (fun j r -> if not (commute r p) then flip c j) lrows; c) gives in
  let r1 = rank data_cls nl and r2 = rank prod_cls nl and r12 = rank (data_cls @ prod_cls) nl in
  if r1 <> r12 || r2 <> r12 then
    refuse "part `%s`: not exact: the merged code measures %s than the declared products (ranks %d, %d, %d)"
      pt.pname (if r1 > r2 then "more" else "less") r1 r2 r12;
  let basis = ref [] in
  let reduce v = List.iter (fun (w, c) -> if get v c then xor_into v w) !basis; v in
  let first_one v = let rec go i = if i >= 8 * Bytes.length v then None else if get v i then Some i else go (i + 1) in go 0 in
  List.iter (fun f -> let v = reduce (Bytes.copy f) in
              match first_one v with Some c -> basis := !basis @ [ (v, c) ] | None -> ()) by_f;
  List.iter (fun u ->
      let fv = Bytes.make ((nnew + 7) / 8) '\000' in
      List.iter (fun j -> xor_into fv f_row.(j)) (ones_of (2 * k) u);
      if first_one (reduce fv) <> None then
        refuse "part `%s`: frame rows incomplete: the preserved operator %s is flipped by the window and no `by` row covers it"
          pt.pname (String.concat "" (List.map (fun j -> if j < k then Printf.sprintf "X[%d]" j else Printf.sprintf "Z[%d]" (j - k))
                                        (ones_of (2 * k) u))))
    (null_space_of (2 * k) eqs);
  { part = pt; code; gives; nq; newsv = Array.of_list (List.map (fun (_, site, _) -> site) news)
  ; ancv = Array.of_list (List.map (fun (_, _, anc) -> anc) news); f_row; lrows; by_f }

(* ---- systems and statements ---- *)
(* echelon bases over GF(2): [add] keeps a vector if it is independent, [reduce] clears every pivot *)
let first_one v = let rec go i = if i >= 8 * Bytes.length v then None else if get v i then Some i else go (i + 1) in go 0
let echelon () =
  let basis = ref [] in
  let reduce v = List.iter (fun (w, c) -> if get v c then xor_into v w) !basis; v in
  let add v = let v = reduce (Bytes.copy v) in
    match first_one v with Some c -> basis := !basis @ [ (v, c) ] | None -> () in
  (reduce, add)
let zbits m = Bytes.make ((m + 7) / 8) (Char.chr 0)
(* the flip pattern of a string over a part's new checks *)
let flips_of (v : part_view) (g : ps) =
  let b = zbits (Array.length v.newsv) in
  Array.iteri (fun i site -> match site with
      | Some (l, q) -> if anti_at g l q then flip b i
      | None -> ()) v.newsv; b

let check_system (parts : (string * part_view) list) (s : surgery_system) =
  let slots = List.concat_map (function
      | SrSlot (lo, hi, p) ->
          if not (List.mem_assoc p parts) then refuse "system `%s`: slot names unknown part `%s`" s.sname p;
          List.init (hi - lo) (fun i -> (lo + i, p))
      | _ -> []) s.srows in
  let nslots = List.length slots in
  List.iteri (fun i (j, _) -> if not (List.mem_assoc i slots) || j >= nslots then
      refuse "system `%s`: slots do not tile [0,%d)" s.sname nslots) slots;
  let products = List.filter_map (function SrProduct (j, l) -> Some (j, l) | _ -> None) s.srows in
  if List.length products <> s.smeasures then refuse "system `%s`: measures=%d but %d products" s.sname s.smeasures (List.length products);
  List.iteri (fun i (j, l) ->
      if j <> i then refuse "system `%s`: product[%d] out of order (expected %d)" s.sname j i;
      if l = [] then refuse "system `%s`: product[%d] is empty" s.sname j;
      List.iter (fun (sl, g) ->
          match List.assoc_opt sl slots with
          | None -> refuse "system `%s`: product[%d] names slot %d of %d" s.sname j sl nslots
          | Some p -> if not (List.mem_assoc g (List.assoc p parts).gives) then
                refuse "system `%s`: product[%d] names %d.gives[%d], which part `%s` does not declare" s.sname j sl g p) l)
    products;
  let view = Array.init nslots (fun sl -> List.assoc (List.assoc sl slots) parts) in
  let nnew sl = Array.length view.(sl).newsv in
  let gives_string sl g = List.assoc g view.(sl).gives in
  let gives_news sl g =
    match List.find_map (function PrGives (g', _, _, ns, _) when g' = g -> Some ns | _ -> None) view.(sl).part.prows with
    | Some ns -> ns | None -> [] in
  (* bridge rows (A-S1, A-S5) *)
  let nb = s.sbridges in
  let bridges = List.filter_map (function SrBridge (b, l) -> Some (b, l) | _ -> None) s.srows in
  if List.length bridges <> nb then refuse "system `%s`: bridges=%d but %d bridge rows" s.sname nb (List.length bridges);
  let bset = Array.init nb (fun _ -> Array.init nslots (fun sl -> zbits (nnew sl))) in
  List.iteri (fun i (b, l) ->
      if b <> i then refuse "system `%s`: bridge[%d] out of order (expected %d)" s.sname b i;
      if l = [] then refuse "system `%s`: bridge[%d] has no site" s.sname b;
      List.iter (fun (sl, k) ->
          if sl >= nslots then refuse "system `%s`: bridge[%d] names slot %d of %d" s.sname b sl nslots;
          if k >= nnew sl then refuse "system `%s`: bridge[%d] names %d.new[%d] of %d" s.sname b sl k (nnew sl);
          if view.(sl).newsv.(k) = None then
            refuse "system `%s`: bridge[%d] on %d.new[%d], a check without a data site" s.sname b sl k;
          if get bset.(b).(sl) k then refuse "system `%s`: bridge[%d] names %d.new[%d] twice" s.sname b sl k;
          flip bset.(b).(sl) k) l)
    bridges;
  (* A-S2 holds for bridges by form: a bridge qubit carries X only, and only in new checks. *)
  (* A-S3, system: the bridge support of every product cancels *)
  List.iter (fun (j, l) ->
      for b = 0 to nb - 1 do
        let odd = List.fold_left (fun acc (sl, g) ->
            acc <> (List.length (List.filter (fun k -> get bset.(b).(sl) k) (gives_news sl g)) land 1 = 1)) false l in
        if odd then refuse "system `%s`: product[%d] has support on bridge[%d]" s.sname j b
      done) products;
  (* classes over the joint labels: the 2k declared rows of every slot *)
  let loff = Array.make (nslots + 1) 0 in
  Array.iteri (fun sl v -> loff.(sl + 1) <- loff.(sl) + Array.length v.lrows) view;
  let lt = loff.(nslots) in
  let cls_string sl g = let c = zbits (lt + nb) in
    Array.iteri (fun j r -> if not (commute r g) then flip c (loff.(sl) + j)) view.(sl).lrows; c in
  let pvecs = List.map (fun (_, l) -> let c = zbits (lt + nb) in
                         List.iter (fun (sl, g) -> xor_into c (cls_string sl (gives_string sl g))) l; c) products in
  (* A-S4, system (design 3.4): the data-only part of the merged group is { L(u) : u in the kernel of every part's
     incidence, with zero bridge parity }, times kept checks; its classes must span exactly the products' classes.
     Part-level A-S4 does not imply this: halves on different slots are measured separately without bridges. *)
  let rows = List.concat (Array.to_list (Array.mapi (fun sl v ->
      let m = nnew sl in
      let inc = List.init v.part.pancilla (fun k ->
          let r = zbits m in Array.iteri (fun i anc -> if List.mem k anc then flip r i) v.ancv; r) in
      List.map (fun u ->
          let c = zbits (lt + nb) in
          List.iter (fun i -> Array.iteri (fun j f -> if get f i then flip c (loff.(sl) + j)) v.f_row) (ones_of m u);
          for b = 0 to nb - 1 do if popcount_and u bset.(b).(sl) land 1 = 1 then flip c (lt + b) done;
          c) (null_space_of m inc)) view)) in
  let data_only = eliminate_on rows (List.init nb (fun b -> lt + b)) in
  let r1 = rank data_only (lt + nb) and r2 = rank pvecs (lt + nb) and r12 = rank (data_only @ pvecs) (lt + nb) in
  if r1 <> r12 || r2 <> r12 then
    refuse "system `%s`: not exact: the merged system measures %s than its products (ranks %d, %d, %d)"
      s.sname (if r1 > r2 then "more" else "less") r1 r2 r12;
  (* A-S6, system frame rows *)
  let qoff = Array.make (nslots + 1) 0 in
  Array.iteri (fun sl _ -> qoff.(sl + 1) <- qoff.(sl) + nnew sl) view;
  let qt = qoff.(nslots) in
  let bys = List.filter_map (function SrBy (ops, bits) -> Some (ops, bits) | _ -> None) s.srows in
  if nb = 0 && bys <> [] then refuse "system `%s`: frame rows of a system need bridges > 0" s.sname;
  let joint_flips (per_slot : Bytes.t array) = let f = zbits qt in
    Array.iteri (fun sl b -> List.iter (fun i -> flip f (qoff.(sl) + i)) (ones_of (nnew sl) b)) per_slot; f in
  let sys_f = List.map (fun (ops, bits) ->
      let g = Array.map (fun v -> mk v.nq) view in
      List.iter (fun (sl, l, i) ->
          if sl >= nslots then refuse "system `%s`: frame row names slot %d of %d" s.sname sl nslots;
          mul_into g.(sl) (product_of_rows view.(sl).nq view.(sl).code [ (l, i) ])) ops;
      List.iter (fun (j, l) ->
          let odd = List.fold_left (fun acc (sl, gi) -> acc <> not (commute g.(sl) (gives_string sl gi))) false l in
          if odd then refuse "system `%s`: a frame row anticommutes with product[%d]" s.sname j) products;
      let za = Array.make nslots [] and zb = ref [] in
      List.iter (function
          | SbAnc (sl, k) ->
              if sl >= nslots || k >= view.(sl).part.pancilla then
                refuse "system `%s`: frame bit %d.a[%d] out of range" s.sname sl k;
              za.(sl) <- k :: za.(sl)
          | SbBridge b -> if b >= nb then refuse "system `%s`: frame bit bridge[%d] of %d" s.sname b nb; zb := b :: !zb) bits;
      let fl = Array.mapi (fun sl v -> flips_of v g.(sl)) view in
      Array.iteri (fun sl v -> Array.iteri (fun i anc ->
          let lhs = (List.length (List.filter (fun k -> List.mem k za.(sl)) anc)
                     + List.length (List.filter (fun b -> get bset.(b).(sl) i) !zb)) land 1 = 1 in
          if lhs <> get fl.(sl) i then refuse "system `%s`: a frame row is wrong at %d.new[%d]" s.sname sl i) v.ancv) view;
      fl) bys in
  (* completeness: every operator of the joint commutant that spans several slots is covered modulo the parts'
     own rows; a single-slot operator of the joint commutant lies in that part's commutant (covered by its A-S6) *)
  let part_red = Array.map (fun v -> let red, add = echelon () in List.iter add v.by_f; red) view in
  let project (per_slot : Bytes.t array) = joint_flips (Array.mapi (fun sl b -> part_red.(sl) (Bytes.copy b)) per_slot) in
  let sys_red, sys_add = echelon () in
  List.iter (fun fl -> sys_add (project fl)) sys_f;
  let piv = ref [] and rest = ref (List.map (fun c -> let e = zbits lt in
                                                for j = 0 to lt - 1 do if get c j then flip e j done; e) pvecs) in
  for c = 0 to lt - 1 do
    match List.partition (fun r -> get r c) !rest with
    | [], _ -> ()
    | pr :: others, others' ->
        List.iter (fun r -> xor_into r pr) others;
        List.iter (fun (r, _) -> if get r c then xor_into r pr) !piv;
        piv := (pr, c) :: !piv; rest := others @ others'
  done;
  let slot_of l = let rec go sl = if l < loff.(sl + 1) then sl else go (sl + 1) in go 0 in
  for f = 0 to lt - 1 do
    if not (List.exists (fun (_, c) -> c = f) !piv) && List.exists (fun (r, _) -> get r f) !piv then begin
      let ls = f :: List.filter_map (fun (r, c) -> if get r f then Some c else None) !piv in
      if List.length (List.sort_uniq compare (List.map slot_of ls)) > 1 then begin
        let per = Array.init nslots (fun sl -> zbits (nnew sl)) in
        List.iter (fun l -> let sl = slot_of l in xor_into per.(sl) view.(sl).f_row.(l - loff.(sl))) ls;
        if first_one (sys_red (project per)) <> None then
          refuse "system `%s`: frame rows incomplete: a preserved operator across slots (label %d) is flipped and no `by` row covers it" s.sname f
      end
    end
  done;
  (slots, products)

let check_statements (systems : (string * (surgery_system * ((int * string) list * (int * (int * int) list) list))) list)
    (parts : (string * part_view) list) (body : prog) =
  let open_ = Hashtbl.create 4 and geom = Hashtbl.create 4 and extracted = Hashtbl.create 4 in
  let rec walk = function
    | Skip -> ()
    | Seq (a, b) -> walk a; walk b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk b
    | Call _ -> ()
    | Stmt (Surgery x) ->
        let sys, (slots, products) = match List.assoc_opt x.sys systems with
          | Some v -> v | None -> refuse "surgery `%s` names unknown system `%s`" x.wname x.sys in
        (* the statement's blocks and products with their families expanded; arrays and hash tables keep A-T1 and
           A-T6 linear in the window's size *)
        let xblocks = Array.of_list (try surgery_blocks ~blocks:x.blocks ~bfam:x.bfam
                                     with Refused m -> refuse "surgery `%s`: %s" x.wname m) in
        let xproducts = Array.of_list (try surgery_products ~products:x.products ~pfam:x.pfam
                                       with Refused m -> refuse "surgery `%s`: %s" x.wname m) in
        let slot_part = Hashtbl.create 16 in
        List.iter (fun (sl, p) -> Hashtbl.replace slot_part sl p) slots;
        if Array.length xblocks <> List.length slots then
          refuse "surgery `%s`: %d bound blocks for %d slots" x.wname (Array.length xblocks) (List.length slots);
        (* A-T6: distinct literal blocks *)
        let seen = Hashtbl.create (Array.length xblocks) in
        Array.iteri (fun i (f, b) ->
            let key = (f, Gexpr.pp (fold b)) in
            (match Hashtbl.find_opt seen key with
             | Some j -> refuse "surgery `%s`: slots %d and %d bound to one block" x.wname j i
             | None -> Hashtbl.replace seen key i)) xblocks;
        (* A-T1: the statement's products are the system's under the binding *)
        let products = Array.of_list products in
        if Array.length xproducts <> Array.length products then
          refuse "surgery `%s`: %d products for a system that measures %d" x.wname (Array.length xproducts) (Array.length products);
        (* each part's `gives` rows by index, built once per part *)
        let gives_of = Hashtbl.create 8 in
        let gives pname g =
          let tbl = match Hashtbl.find_opt gives_of pname with
            | Some t -> t
            | None ->
                let t = Hashtbl.create 64 in
                List.iter (function PrGives (g', _, ops, _, _) -> Hashtbl.replace t g' ops | _ -> ()) (List.assoc pname parts).part.prows;
                Hashtbl.replace gives_of pname t; t in
          Hashtbl.find tbl g in
        Array.iteri (fun j (tgt : ltarget) ->
            let _, l = products.(j) in
            let want = List.concat_map (fun (sl, g) ->
                let f, blk = xblocks.(sl) in
                List.map (fun (lt, li) -> (f, fold blk, li, lt)) (gives (Hashtbl.find slot_part sl) g)) l in
            let have = List.map (fun (f : lfactor) ->
                (f.lfam, fold f.patch, (match fold f.logical with Lit v -> v | _ -> refuse "surgery `%s`: a symbolic logical index (option O1 is literal)" x.wname), f.lkind)) tgt in
            if List.sort compare want <> List.sort compare have then
              refuse "surgery `%s`: product %d is not the system's product[%d] under the `on` binding" x.wname j j)
          xproducts;
        (* A-T3 *)
        let anc = List.fold_left (fun acc (_, p) -> acc + (List.assoc p parts).part.pancilla) sys.sbridges slots in
        let width (b : band) = fold (Sub (b.hi, b.lo)) in
        if width x.sanc <> Lit anc then refuse "surgery `%s`: ancilla band width is not the system's %d qubits" x.wname anc;
        if width x.sout <> Lit sys.smeasures then refuse "surgery `%s`: outcome band width is not %d" x.wname sys.smeasures;
        (* the merged rows of one round: every slot's base checks (kept or deformed) and new checks; the
           bridged new checks are rows like the others *)
        let rows = List.fold_left (fun acc (_, p) -> let v = List.assoc p parts in
                                    acc + List.length v.code.stabs + Array.length v.newsv) 0 slots in
        Hashtbl.replace geom x.wname (x.sanc, rows);
        Hashtbl.replace open_ x.wname (Array.to_list xproducts, anc, `Open)
    | Stmt (ExtractSurgery (w, rounds, using, syn)) ->
        (match Hashtbl.find_opt open_ w with
         | Some (ps, anc, `Open) ->
             (* A-T3, extraction: one check qubit per merged row, disjoint from the window's ancilla band, and
                one syndrome bit per merged row per round *)
             let sanc, rows = Hashtbl.find geom w in
             let width (b : band) = fold (Sub (b.hi, b.lo)) in
             let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0 in
             let le a b = fold (Sub (a, b)) = Lit 0 in
             if width using <> Lit rows then
               refuse "extract surgery `%s`: the check band is %s qubits, the window has %d merged rows" w (Gexpr.pp (width using)) rows;
             if not (le using.hi sanc.lo || le sanc.hi using.lo) then
               refuse "extract surgery `%s`: the check band is not provably disjoint from the window's ancilla band" w;
             if not (same (width syn) (Mul (rounds, Lit rows))) then
               refuse "extract surgery `%s`: the syndrome band is not rounds x %d merged rows" w rows;
             Hashtbl.replace extracted w (rounds, syn);
             Hashtbl.replace open_ w (ps, anc, `Extracted)
         | _ -> refuse "extract surgery `%s` without an open surgery of that name" w)
    | Stmt (Decode (r, Some (CSyn, b))) ->
        (* A-T4: the outcome parities read decoded values, so the window's syndrome band is decoded, over the
           extraction's rounds, between the extraction and the split *)
        let same a b = fold (Sub (a, b)) = Lit 0 && fold (Sub (b, a)) = Lit 0 in
        Hashtbl.iter (fun w (rounds, syn) ->
            match Hashtbl.find_opt open_ w with
            | Some (ps, anc, `Extracted) when same b.lo syn.lo && same b.hi syn.hi ->
                if not (same r rounds) then
                  refuse "decode of `%s`'s syndrome over %s rounds, the extraction has %s" w (Gexpr.pp (fold r)) (Gexpr.pp (fold rounds));
                Hashtbl.replace open_ w (ps, anc, `Decoded)
            | _ -> ()) extracted
    | Stmt (SplitSurgery (ps, pf, w, b)) ->
        let ps = try surgery_products ~products:ps ~pfam:pf with Refused m -> refuse "split of `%s`: %s" w m in
        (match Hashtbl.find_opt open_ w with
         | Some (_, _, `Extracted) -> refuse "split of `%s` before the decode of its syndrome band" w
         | Some (want, anc, `Decoded) ->
             if ps <> want then refuse "split of `%s` does not return its surgery's products" w;
             if fold (Sub (b.hi, b.lo)) <> Lit anc then refuse "split of `%s`: readout band width is not %d" w anc;
             Hashtbl.remove open_ w
         | Some (_, _, `Open) -> refuse "split of `%s` before its extraction" w
         | _ -> refuse "split of `%s` without an open surgery" w)
    | Stmt _ -> () in
  walk body;
  Hashtbl.iter (fun w _ -> refuse "surgery `%s` is never split" w) open_

let validate (f : qec_file) : (unit, string) result =
  try
    let syms = List.filter_map (function SSym y -> Some y | _ -> None) f.fsurgery in
    List.iter (check_symmetry f.codes) syms;
    let parts = List.filter_map (function SPart p -> Some (p.pname, check_part ~syms f.codes p) | _ -> None) f.fsurgery in
    let systems = List.filter_map (function SSystem s -> Some (s.sname, (s, check_system parts s)) | _ -> None) f.fsurgery in
    check_statements systems parts f.body;
    List.iter (fun g -> check_statements systems parts g.gbody) f.gadgets;
    Ok ()
  with Invalid m -> Error m
