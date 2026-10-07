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
     A-S6  every `by` row is right (z . d(q) = f_R(q) at every new check), and the `by` rows are complete: every
           declared logical row that commutes with the products and is flipped by the window is in the label
           span of the `by` operators, the unflipped rows and the products.
   and, per `system` and statement: slots tile, products are well-formed (A-S1); statement products equal the
   system's under the `on` binding (A-T1); band widths (A-T3); order surgery, extract, split (A-T4); bound
   blocks distinct (A-T6).  Bridged systems (`bridges` > 0) are refused by name in this first version. *)
open Qec_ast
open Gexpr

exception Invalid of string
let refuse fmt = Printf.ksprintf (fun m -> raise (Invalid m)) fmt

(* ---- Pauli strings over nq qubits: i^e X^x Z^z ---- *)
type ps = { x : Bytes.t; z : Bytes.t; mutable e : int }
let mk nq = { x = Bytes.make ((nq + 7) / 8) '\000'; z = Bytes.make ((nq + 7) / 8) '\000'; e = 0 }
let get b i = (Char.code (Bytes.get b (i / 8)) lsr (i mod 8)) land 1 = 1
let flip b i = Bytes.set b (i / 8) (Char.chr (Char.code (Bytes.get b (i / 8)) lxor (1 lsl (i mod 8))))
let popcount_and a b =
  let c = ref 0 in
  for i = 0 to Bytes.length a - 1 do
    let v = ref (Char.code (Bytes.get a i) land Char.code (Bytes.get b i)) in
    while !v <> 0 do incr c; v := !v land (!v - 1) done
  done; !c
let copy p = { x = Bytes.copy p.x; z = Bytes.copy p.z; e = p.e }
(* p := p * q *)
let mul_into p q =
  p.e <- (p.e + q.e + 2 * popcount_and p.z q.x) land 3;
  for i = 0 to Bytes.length p.x - 1 do
    Bytes.set p.x i (Char.chr (Char.code (Bytes.get p.x i) lxor Char.code (Bytes.get q.x i)));
    Bytes.set p.z i (Char.chr (Char.code (Bytes.get p.z i) lxor Char.code (Bytes.get q.z i)))
  done
let commute p q = (popcount_and p.x q.z + popcount_and p.z q.x) land 1 = 0
let add_letter p q (l : Code.pauli) =
  (* multiply on the right by the single-qubit Pauli l at q *)
  let s = mk (8 * Bytes.length p.x) in
  (match l with
   | Code.PX -> flip s.x q
   | Code.PZ -> flip s.z q
   | Code.PY -> flip s.x q; flip s.z q; s.e <- 1);
  mul_into p s
let of_oper nq (o : Code.oper) =
  let p = mk nq in
  List.iter (fun (q, l) -> add_letter p q l) o.sites;
  if o.negative then p.e <- (p.e + 2) land 3; p
let code_pauli = function Qppm_ast.X -> Code.PX | Qppm_ast.Y -> Code.PY | Qppm_ast.Z -> Code.PZ
let equal p q = p.e = q.e && Bytes.equal p.x q.x && Bytes.equal p.z q.z
let zero_on p lo hi =
  let ok = ref true in for i = lo to hi - 1 do if get p.x i || get p.z i then ok := false done; !ok

(* ---- GF(2) rank of bit rows (x then z), optionally eliminating chosen columns first ---- *)
let row_bits nq p =
  let b = Bytes.make ((2 * nq + 7) / 8) '\000' in
  for i = 0 to nq - 1 do if get p.x i then flip b i; if get p.z i then flip b (nq + i) done; b
let xor_into a b = for i = 0 to Bytes.length a - 1 do
    Bytes.set a i (Char.chr (Char.code (Bytes.get a i) lxor Char.code (Bytes.get b i))) done
(* rows that remain after eliminating every pivot found in [cols]: the subspace zero on [cols] *)
let eliminate_on (rows : Bytes.t list) (cols : int list) : Bytes.t list =
  let rows = ref (List.map Bytes.copy rows) in
  List.iter (fun c ->
      match List.partition (fun r -> get r c) !rows with
      | [], _ -> ()
      | piv :: others, rest ->
          List.iter (fun r -> xor_into r piv) others;
          rows := others @ rest)
    cols;
  !rows
let rank (rows : Bytes.t list) (ncols : int) : int =
  let rows = ref (List.map Bytes.copy rows) and r = ref 0 in
  for c = 0 to ncols - 1 do
    match List.partition (fun row -> get row c) !rows with
    | [], _ -> ()
    | piv :: others, rest -> List.iter (fun row -> xor_into row piv) others; rows := others @ rest; incr r
  done; !r

(* ---- one part against its code ---- *)
type part_view = { part : surgery_part; code : Code.block; gives : (int * ps) list }

let logical_row (code : Code.block) (l : Qppm_ast.pkind) (i : int) =
  let rows = match l with Qppm_ast.X -> code.log_x | _ -> code.log_z in
  if i >= List.length rows then refuse "logical row %s[%d] is not declared by code `%s`" (Qppm_ast.pkind_pretty l) i code.name;
  List.nth rows i

let product_of_rows nq code ops =
  let p = mk nq in
  List.iter (fun (l, i) ->
      match l with
      | Qppm_ast.Y ->
          (* Y_i = i X_i Z_i on the logical level *)
          mul_into p (of_oper nq (logical_row code Qppm_ast.X i));
          mul_into p (of_oper nq (logical_row code Qppm_ast.Z i));
          p.e <- (p.e + 1) land 3
      | l -> mul_into p (of_oper nq (logical_row code l i)))
    ops; p

let check_part (codes : Code.block list) (pt : surgery_part) : part_view =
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
  (* A-S2 *)
  List.iteri (fun i r ->
      List.iteri (fun j (s : ps) -> if not (commute r s) then refuse "part `%s`: new check %d anticommutes with kept check %d" pt.pname i j) kept;
      List.iteri (fun j s -> if not (commute r s) then refuse "part `%s`: new check %d anticommutes with deformed check %d" pt.pname i j) deformed_rows;
      List.iteri (fun j s -> if i < j && not (commute r s) then refuse "part `%s`: new checks %d and %d anticommute" pt.pname i j) new_rows)
    new_rows;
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
  (* A-S4: data-only part of the merged group, with the base checks, spans exactly base checks + products *)
  let anc_cols = List.concat_map (fun k -> [ n + k; nq + n + k ]) (List.init a (fun k -> k)) in
  let merged = List.map (row_bits nq) (kept @ deformed_rows @ new_rows) in
  let data_only = eliminate_on merged anc_cols in
  let base_bits = List.map (row_bits nq) base in
  let prod_bits = List.map (fun (_, p) -> row_bits nq p) gives in
  let r1 = rank (data_only @ base_bits) (2 * nq) and r2 = rank (base_bits @ prod_bits) (2 * nq) in
  let r12 = rank (data_only @ base_bits @ prod_bits) (2 * nq) in
  if r1 <> r12 || r2 <> r12 then
    refuse "part `%s`: not exact: the merged code measures %s than the declared products (ranks %d, %d, %d)"
      pt.pname (if r1 > r2 then "more" else "less") r1 r2 r12;
  (* A-S5 *)
  let sites = List.sort_uniq compare (List.filter_map (fun (_, s, _) -> Option.map snd s) news) in
  if List.length sites <> pt.psites then refuse "part `%s`: sites=%d, recomputed %d" pt.pname pt.psites (List.length sites);
  let inc = List.map (fun (_, _, anc) -> let b = Bytes.make ((a + 7) / 8) '\000' in List.iter (fun k -> flip b k) anc; b) news in
  let cok = a - rank inc a in
  if cok <> pt.pcokernel then refuse "part `%s`: cokernel=%d, recomputed %d" pt.pname pt.pcokernel cok;
  (* A-S6: by rows *)
  let flipped (r : ps) = (* f_R(q) per new check with a data site *)
    List.map (fun (_, site, anc) -> match site with
        | None -> (false, anc)
        | Some (l, q) ->
            let s = mk nq in add_letter s q (code_pauli l);
            (not (commute r s), anc)) news in
  let bys = List.filter_map (function PrBy (ops, bits) -> Some (ops, bits) | _ -> None) pt.prows in
  List.iter (fun (ops, bits) ->
      let r = product_of_rows nq code ops in
      List.iteri (fun i (f, anc) ->
          let z = List.length (List.filter (fun k -> List.mem k bits) anc) land 1 = 1 in
          if z <> f then refuse "part `%s`: frame row `by` %s is wrong at new check %d" pt.pname
              (String.concat "" (List.map (fun (l, i) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) i) ops)) i)
        (flipped r)) bys;
  (* completeness on labels: 2k labels, X rows then Z rows *)
  let k = code.k in
  let label (l, i) = match l with Qppm_ast.X -> [ i ] | Qppm_ast.Z -> [ k + i ] | Qppm_ast.Y -> [ i; k + i ] in
  let lab_bits ops = let b = Bytes.make ((2 * k + 7) / 8) '\000' in
    List.iter (fun li -> List.iter (fun c -> flip b c) (label li)) ops; b in
  let prod_labels = List.filter_map (function PrGives (_, _, ops, _, _) -> Some (lab_bits ops) | _ -> None) pt.prows in
  let by_labels = List.map (fun (ops, _) -> lab_bits ops) bys in
  let candidates = List.init k (fun i -> (Qppm_ast.X, i)) @ List.init k (fun i -> (Qppm_ast.Z, i)) in
  let unflipped = ref [] and need = ref [] in
  List.iter (fun li ->
      let r = product_of_rows nq code [ li ] in
      if List.for_all (fun (_, p) -> commute r p) gives then
        if List.exists fst (flipped r) then need := li :: !need else unflipped := lab_bits [ li ] :: !unflipped)
    candidates;
  let span = by_labels @ !unflipped @ prod_labels in
  let rs = rank span (2 * k) in
  List.iter (fun li ->
      if rank (lab_bits [ li ] :: span) (2 * k) <> rs then
        refuse "part `%s`: frame rows incomplete: logical %s[%d] is flipped by the window and no `by` row covers it"
          pt.pname (Qppm_ast.pkind_pretty (fst li)) (snd li))
    !need;
  { part = pt; code; gives }

(* ---- systems and statements ---- *)
let check_system (parts : (string * part_view) list) (s : surgery_system) =
  if s.sbridges > 0 then
    refuse "system `%s`: bridged systems are not checked yet (this first version checks unbridged windows)" s.sname;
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
  List.iter (function
      | SrBridge _ | SrBy _ -> refuse "system `%s`: bridge and frame rows need bridges > 0" s.sname
      | _ -> ()) s.srows;
  (slots, products)

let check_statements (systems : (string * (surgery_system * ((int * string) list * (int * (int * int) list) list))) list)
    (parts : (string * part_view) list) (body : prog) =
  let open_ = Hashtbl.create 4 in
  let rec walk = function
    | Skip -> ()
    | Seq (a, b) -> walk a; walk b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk b
    | Call _ -> ()
    | Stmt (Surgery x) ->
        let sys, (slots, products) = match List.assoc_opt x.sys systems with
          | Some v -> v | None -> refuse "surgery `%s` names unknown system `%s`" x.wname x.sys in
        if List.length x.blocks <> List.length slots then
          refuse "surgery `%s`: %d bound blocks for %d slots" x.wname (List.length x.blocks) (List.length slots);
        (* A-T6: distinct literal blocks *)
        List.iteri (fun i (f, b) -> List.iteri (fun j (f', b') ->
            if i < j && f = f' && fold b = fold b' then refuse "surgery `%s`: slots %d and %d bound to one block" x.wname i j) x.blocks)
          x.blocks;
        (* A-T1: the statement's products are the system's under the binding *)
        if List.length x.products <> List.length products then
          refuse "surgery `%s`: %d products for a system that measures %d" x.wname (List.length x.products) (List.length products);
        List.iteri (fun j (tgt : ltarget) ->
            let _, l = List.nth products j in
            let want = List.concat_map (fun (sl, g) ->
                let f, blk = List.nth x.blocks sl in
                let pv = List.assoc (List.assoc sl slots) parts in
                let ops = List.find_map (function PrGives (g', _, ops, _, _) when g' = g -> Some ops | _ -> None) pv.part.prows in
                List.map (fun (lt, li) -> (f, fold blk, li, lt)) (Option.get ops)) l in
            let have = List.map (fun (f : lfactor) ->
                (f.lfam, fold f.patch, (match fold f.logical with Lit v -> v | _ -> refuse "surgery `%s`: a symbolic logical index (option O1 is literal)" x.wname), f.lkind)) tgt in
            if List.sort compare want <> List.sort compare have then
              refuse "surgery `%s`: product %d is not the system's product[%d] under the `on` binding" x.wname j j)
          x.products;
        (* A-T3 *)
        let anc = List.fold_left (fun acc (_, p) -> acc + (List.assoc p parts).part.pancilla) 0 slots in
        let width (b : band) = fold (Sub (b.hi, b.lo)) in
        if width x.sanc <> Lit anc then refuse "surgery `%s`: ancilla band width is not the system's %d qubits" x.wname anc;
        if width x.sout <> Lit sys.smeasures then refuse "surgery `%s`: outcome band width is not %d" x.wname sys.smeasures;
        Hashtbl.replace open_ x.wname (x.products, anc, `Open)
    | Stmt (ExtractSurgery (w, _, _, _)) ->
        (match Hashtbl.find_opt open_ w with
         | Some (ps, anc, `Open) -> Hashtbl.replace open_ w (ps, anc, `Extracted)
         | _ -> refuse "extract surgery `%s` without an open surgery of that name" w)
    | Stmt (SplitSurgery (ps, w, b)) ->
        (match Hashtbl.find_opt open_ w with
         | Some (want, anc, `Extracted) ->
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
    let parts = List.filter_map (function SPart p -> Some (p.pname, check_part f.codes p) | _ -> None) f.fsurgery in
    let systems = List.filter_map (function SSystem s -> Some (s.sname, (s, check_system parts s)) | _ -> None) f.fsurgery in
    check_statements systems parts f.body;
    List.iter (fun g -> check_statements systems parts g.gbody) f.gadgets;
    Ok ()
  with Invalid m -> Error m
