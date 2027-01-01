(* `transversal CX` between a block and a logical product of a block of another code
   (docs/design/COVER_ACCESS_PROPOSAL.md): the certificate `Sysc_transversal.realise_cover`, and the
   protocols built on the gate, run on the stabilizer simulator with every logical qubit of the
   covered block in a Bell pair with a reference qubit.

   Checked: on a toy block of the paper's LDPC-cat family, every row and several products with a
   chain of its length or longer; refused are a shorter chain, a cover with two logical
   qubits, a cover whose checks do not hold a check's image, a row named twice, a row that is not
   declared, a product of Y rows and a product of both letters' covers swapped.  On the rotated
   surface code a logical X row is covered by a chain with Z links and a logical Z row by a chain
   with X links, and neither by the other chain.  The channel: the measurement of a row and of a
   product, under a chain of the support's length and under a longer one (the readout parity is the product's value, the references hold it, every other logical
   qubit keeps both correlations, a check ends at the parity of the links it faces), the CX from
   one control and from the parity of several onto the rows (the Bell pairs end as that CX leaves
   them, under the frames X on the rows by the merge's outcome and Z on the controls by the
   readout's), and the measurement of a logical Z row through a chain with X links.  The headline
   block of the Alice & Bob audit, read from its catalog, passes the certificate on rows of both
   weights and the channel on one. *)
open Formalrv_compile
module S = Sysc_stab
module T = Sysc_transversal

let checked = ref 0

let check name ok =
  if not ok then failwith ("cover gates: " ^ name);
  incr checked

let toy_text =
  {|codes:
  CatLDPC11 [[11,6,2]]:
    stab    Z[1]Z[3]Z[6]
    stab    Z[0]Z[2]Z[4]Z[7]
    stab    Z[1]Z[5]Z[8]
    stab    Z[0]Z[9]
    stab    Z[2]Z[10]
    logX[0] X[0]X[7]X[9]
    logX[1] X[3]X[6]
    logX[2] X[1]X[6]X[8]
    logX[3] X[4]X[7]
    logX[4] X[2]X[7]X[10]
    logX[5] X[5]X[8]
    logZ[0] Z[0]
    logZ[1] Z[3]
    logZ[2] Z[1]
    logZ[3] Z[4]
    logZ[4] Z[2]
    logZ[5] Z[5]
|}

let z q = (q, Code.PZ)
and x q = (q, Code.PX)

let is0 = function Some (a : S.aff) -> (not a.S.c) && a.S.vs = [] | None -> false
let eq (a : S.aff option) (b : S.aff) = match a with Some a -> a = b | None -> false
let xor_all = List.fold_left S.axor (S.aconst false)

(* Data on [0, n), the cover on [n, n + m), reference l on n + m + l, then [extra] qubits.  The
   data block is projected onto its code and every logical qubit put in a Bell pair with its
   reference: X_ref X̄_l = Z_ref Z̄_l = +1. *)
type run = { t : S.t; data : Code.block; m : int; pairs : (int * int) list; letter : Code.pauli }

let cover_q (r : run) i = r.data.Code.n + i
let ref_q (r : run) l = r.data.Code.n + r.m + l

let start ?pairs (data : Code.block) (cover : Code.block) letter labels extra : run =
  let pairs =
    match pairs with
    | Some p -> p
    | None -> ( match T.realise_cover cover data letter labels with Ok p -> p | Error e -> failwith e)
  in
  let m = cover.Code.n in
  let t = S.create (data.Code.n + m + data.Code.k + extra) in
  List.iter (fun (c : Code.oper) -> ignore (S.measure t c.Code.sites)) data.Code.stabs;
  let r = { t; data; m; pairs; letter } in
  List.iteri
    (fun l (o : Code.oper) ->
      (* |0..0> has Z̄_l = +1 on a code whose logical Z rows are Z-type: the X̄_l controlled on the reference *)
      S.h t (ref_q r l);
      List.iter
        (fun (q, p) ->
          match p with
          | Code.PX -> S.cnot t (ref_q r l) q
          | _ -> failwith "the test's blocks have X-type logical X rows")
        o.Code.sites)
    data.Code.log_x;
  r

let bell_x (r : run) l = x (ref_q r l) :: (List.nth r.data.Code.log_x l).Code.sites
let bell_z (r : run) l = z (ref_q r l) :: (List.nth r.data.Code.log_z l).Code.sites

(* the cover prepared and the certified layer; then [n] rounds of the cover's checks and the block's,
   giving the last round's cover outcomes *)
let couple ?(only = fun (_ : int) -> true) (r : run) =
  for i = 0 to r.m - 1 do
    if r.letter = Code.PX then S.h r.t (cover_q r i)
  done;
  List.iter
    (fun (i, s) ->
      if only s then if r.letter = Code.PX then S.cnot r.t (cover_q r i) s else S.cnot r.t s (cover_q r i))
    r.pairs

let rounds (r : run) (cover : Code.block) n : S.aff array =
  let last = ref [||] in
  for _ = 1 to n do
    last :=
      Array.of_list
        (List.map
           (fun (c : Code.oper) -> S.measure r.t (List.map (fun (q, p) -> (cover_q r q, p)) c.Code.sites))
           cover.Code.stabs);
    List.iter (fun (c : Code.oper) -> ignore (S.measure r.t c.Code.sites)) r.data.Code.stabs
  done;
  !last

let read (r : run) : S.aff = xor_all (List.init r.m (fun i -> S.measure r.t [ (cover_q r i, r.letter) ]))

(* the parity of the chain's link outcomes between the cover qubits paired with two data qubits *)
let between (r : run) (link : S.aff array) q1 q2 : S.aff =
  let pos q = fst (List.find (fun (_, s) -> s = q) r.pairs) in
  let a = min (pos q1) (pos q2) and e = max (pos q1) (pos q2) in
  xor_all (List.init (e - a) (fun d -> link.(a + d)))

let tip (data : Code.block) l =
  match (List.nth data.Code.log_z l).Code.sites with
  | [ (q, _) ] -> q
  | _ -> failwith "the test's blocks have logical Z rows of weight one"

let product_sites (data : Code.block) letter labels =
  match T.product_support data letter labels with
  | Ok s -> List.map (fun q -> (q, letter)) s
  | Error e -> failwith e

(* the measurement of the product of the X rows [labels], the qubits kept (the lowering L1) *)
let measure_product ?(surplus = 0) name (data : Code.block) labels =
  let m = List.length (product_sites data Code.PX labels) + surplus in
  let cover = T.chain_cover Code.PX m in
  let r = start data cover Code.PX labels 0 in
  couple r;
  let link = rounds r cover 2 in
  let o = read r in
  check
    (name ^ ": the readout parity is the product's value")
    (eq (S.sign_of r.t (product_sites data Code.PX labels)) o);
  check (name ^ ": the references hold it") (eq (S.sign_of r.t (List.map (fun l -> x (ref_q r l)) labels)) o);
  List.iteri
    (fun l _ ->
      if not (List.mem l labels) then
        check
          (Printf.sprintf "%s: logical %d keeps both correlations" name l)
          (is0 (S.sign_of r.t (bell_x r l)) && is0 (S.sign_of r.t (bell_z r l)))
      else if List.length labels = 1 then
        check
          (Printf.sprintf "%s: the measured qubit's Z is not determined" name)
          (S.sign_of r.t (bell_z r l) = None))
    data.Code.log_x;
  (match labels with
  | l1 :: rest ->
      List.iter
        (fun l2 ->
          check
            (Printf.sprintf "%s: Z̄_%d Z̄_%d is kept, up to the links between the tips" name l1 l2)
            (eq (S.sign_of r.t (bell_z r l1 @ bell_z r l2)) (between r link (tip data l1) (tip data l2))))
        rest
  | [] -> ());
  List.iteri
    (fun a (c : Code.oper) ->
      let facing =
        List.sort compare
          (List.filter_map
             (fun (q, _) -> Option.map fst (List.find_opt (fun (_, s) -> s = q) r.pairs))
             c.Code.sites)
      in
      let rec pairs = function
        | i :: j :: rest -> List.init (j - i) (fun d -> link.(i + d)) @ pairs rest
        | _ -> []
      in
      check
        (Printf.sprintf "%s: check %d ends at the parity of the links it faces" name a)
        (eq (S.sign_of r.t c.Code.sites) (xor_all (pairs facing))))
    data.Code.stabs

(* the CX from the parity of [controls] outside qubits onto the rows [labels] (the lowering L2):
   the cover joined to the controls by the product Z_cover Z_u1 .., then read *)
let cx_onto ?(surplus = 0) name (data : Code.block) labels controls =
  let m = List.length (product_sites data Code.PX labels) + surplus in
  let cover = T.chain_cover Code.PX m in
  let r = start data cover Code.PX labels (2 * controls) in
  let u i = data.Code.n + m + data.Code.k + i and ru i = data.Code.n + m + data.Code.k + controls + i in
  for i = 0 to controls - 1 do
    S.h r.t (ru i);
    S.cnot r.t (ru i) (u i)
  done;
  couple r;
  let r1 = S.measure r.t (z (cover_q r 0) :: List.init controls (fun i -> z (u i))) in
  let link = rounds r cover 2 in
  let r2 = read r in
  (* the frames: X on a row under the merge's outcome and the links between the merge's cover qubit and
     the row's tip, which are the cover's own frame; Z on every control under the readout's parity *)
  List.iter
    (fun l ->
      let f = S.axor r1 (between r link (snd (List.hd r.pairs)) (tip data l)) in
      List.iter (fun (q, _) -> S.apply_pauli_if r.t q Code.PX f) (List.nth data.Code.log_x l).Code.sites)
    labels;
  for i = 0 to controls - 1 do
    S.apply_pauli_if r.t (u i) Code.PZ r2
  done;
  let rows = product_sites data Code.PX labels in
  for i = 0 to controls - 1 do
    check
      (Printf.sprintf "%s: X of control %d is copied onto the rows" name i)
      (is0 (S.sign_of r.t (x (ru i) :: x (u i) :: rows)));
    check (Printf.sprintf "%s: Z of control %d is kept" name i) (is0 (S.sign_of r.t [ z (ru i); z (u i) ]))
  done;
  List.iteri
    (fun l _ ->
      check (Printf.sprintf "%s: X̄_%d is kept" name l) (is0 (S.sign_of r.t (bell_x r l)));
      check
        (Printf.sprintf "%s: Z̄_%d takes the controls' Z exactly when it is a target" name l)
        (is0
           (S.sign_of r.t
              (bell_z r l @ if List.mem l labels then List.init controls (fun i -> z (u i)) else []))))
    data.Code.log_x

(* A covering block laid over the union of the X rows [family] (the lowering of a table-selected
   fan-out, D): the pairs are the union's, the CNOT of a pair runs when an odd number of the rows
   [selected] hold its data qubit.  Then as [cx_onto] from one control: the frames are those of the
   selected rows.  With no row selected the block and the control are as they were. *)
let cx_family name (data : Code.block) family selected =
  let union = match T.union_support data Code.PX family with Ok u -> u | Error e -> failwith e in
  let cover = T.chain_cover Code.PX (List.length union) in
  let pairs =
    match T.realise_cover_union cover data Code.PX family with Ok p -> p | Error e -> failwith e
  in
  check
    (name ^ ": the pairs are the union's qubits in increasing order")
    (pairs = List.mapi (fun i q -> (i, q)) union);
  let r = start ~pairs data cover Code.PX family 2 in
  let m = cover.Code.n in
  let u = data.Code.n + m + data.Code.k and ru = data.Code.n + m + data.Code.k + 1 in
  S.h r.t ru;
  S.cnot r.t ru u;
  let holders q =
    List.length
      (List.filter
         (fun l -> List.exists (fun (s, _) -> s = q) (List.nth data.Code.log_x l).Code.sites)
         selected)
  in
  couple ~only:(fun q -> holders q mod 2 = 1) r;
  let r1 = S.measure r.t [ z (cover_q r 0); z u ] in
  let link = rounds r cover 2 in
  let r2 = read r in
  List.iter
    (fun l ->
      let f = S.axor r1 (between r link (snd (List.hd r.pairs)) (tip data l)) in
      List.iter (fun (q, _) -> S.apply_pauli_if r.t q Code.PX f) (List.nth data.Code.log_x l).Code.sites)
    selected;
  S.apply_pauli_if r.t u Code.PZ r2;
  let rows = if selected = [] then [] else product_sites data Code.PX selected in
  check
    (name ^ ": X of the control is copied onto the selected rows")
    (is0 (S.sign_of r.t (x ru :: x u :: rows)));
  check (name ^ ": Z of the control is kept") (is0 (S.sign_of r.t [ z ru; z u ]));
  List.iteri
    (fun l _ ->
      check (Printf.sprintf "%s: X̄_%d is kept" name l) (is0 (S.sign_of r.t (bell_x r l)));
      check
        (Printf.sprintf "%s: Z̄_%d takes the control's Z exactly when its row is selected" name l)
        (is0 (S.sign_of r.t (bell_z r l @ if List.mem l selected then [ z u ] else []))))
    data.Code.log_x

let () =
  T.reset ();
  let toy =
    match fst (Qec_text_input.parse_catalog toy_text) with [ b ] -> b | _ -> failwith "toy catalog"
  in
  check "the toy block is a well-formed code" (Code.check_wf toy).Code.wf_ok;
  let admits cover data letter labels =
    match T.realise_cover cover data letter labels with Ok _ -> true | Error _ -> false
  in
  let chain = T.chain_cover Code.PX in
  (* ---- the certificate ---- *)
  check "a chain is a well-formed code with one logical qubit"
    (List.for_all
       (fun m ->
         let c = chain m in
         (Code.check_wf c).Code.wf_ok && c.Code.k = 1)
       [ 2; 3; 4; 17 ]
    && (Code.check_wf (T.chain_cover Code.PZ 3)).Code.wf_ok);
  List.iteri
    (fun l (o : Code.oper) ->
      check
        (Printf.sprintf "row %d of the toy block is covered by the chain of its weight" l)
        (admits (chain (List.length o.Code.sites)) toy Code.PX [ l ]))
    toy.Code.log_x;
  check "the pairs follow the support in increasing order"
    (T.realise_cover (chain 3) toy Code.PX [ 0 ] = Ok [ (0, 0); (1, 7); (2, 9) ]);
  check "two rows that share a qubit: the shared qubit is in no pair"
    (T.realise_cover (chain 4) toy Code.PX [ 0; 4 ] = Ok [ (0, 0); (1, 2); (2, 9); (3, 10) ]);
  check "two disjoint rows" (admits (chain 6) toy Code.PX [ 0; 2 ]);
  check "four rows"
    (admits (chain (List.length (product_sites toy Code.PX [ 0; 1; 2; 3 ]))) toy Code.PX [ 0; 1; 2; 3 ]);
  let refused name cover data letter labels needle =
    match T.realise_cover cover data letter labels with
    | Ok _ -> check ("refused: " ^ name) false
    | Error m ->
        let has =
          let n = String.length needle in
          let rec go i = i + n <= String.length m && (String.sub m i n = needle || go (i + 1)) in
          go 0
        in
        check (Printf.sprintf "refused: %s (%s)" name m) has
  in
  refused "a chain shorter than the support" (chain 2) toy Code.PX [ 0 ] "3 qubits and the covering code 2";
  check "a chain longer than the support: its last qubit is in no pair"
    (T.realise_cover (chain 4) toy Code.PX [ 0 ] = Ok [ (0, 0); (1, 7); (2, 9) ]);
  refused "a cover with two logical qubits"
    {
      (chain 3) with
      Code.name = "TwoLogicals";
      k = 2;
      stabs = [ Code.uniform Code.PZ [ 0; 1 ] ];
      log_x = [ Code.uniform Code.PX [ 0; 1 ]; Code.uniform Code.PX [ 2 ] ];
      log_z = [ Code.uniform Code.PZ [ 0 ]; Code.uniform Code.PZ [ 2 ] ];
    }
    toy Code.PX [ 0 ] "2 logical qubits";
  (* three qubits, one logical qubit, but qubit 2 is not linked: the image Z[0] Z[2] of the check Z[0]Z[9]
     is not a product of its checks *)
  refused "a cover whose checks do not hold a check's image"
    {
      (chain 3) with
      Code.name = "Unlinked";
      stabs = [ Code.uniform Code.PZ [ 0; 1 ]; Code.uniform Code.PX [ 2 ] ];
      log_x = [ Code.uniform Code.PX [ 0; 1 ] ];
    }
    toy Code.PX [ 0 ] "does not preserve the checks";
  refused "a row named twice" (chain 3) toy Code.PX [ 0; 0 ] "twice";
  refused "a row that is not declared" (chain 3) toy Code.PX [ 6 ] "no logical X row 6";
  refused "a product of Y rows" (chain 3) toy Code.PY [ 0 ] "letter X or Z";
  refused "a chain with X links under an X product" (T.chain_cover Code.PZ 3) toy Code.PX [ 0 ] "does not";
  (* a CSS code with both check types: its logical X row under a chain with Z links, its logical Z row
     under a chain with X links *)
  let s3 = Code.rotated_surface 3 in
  let weight l = List.length (List.hd l).Code.sites in
  check "the surface code's logical X row is covered by a chain with Z links"
    (admits (T.chain_cover Code.PX (weight s3.Code.log_x)) s3 Code.PX [ 0 ]);
  check "its logical Z row by a chain with X links"
    (admits (T.chain_cover Code.PZ (weight s3.Code.log_z)) s3 Code.PZ [ 0 ]);
  refused "its logical Z row under a chain with Z links"
    (T.chain_cover Code.PX (weight s3.Code.log_z))
    s3 Code.PZ [ 0 ] "does not";
  check "the Steane code's logical X row"
    (admits (T.chain_cover Code.PX (weight Code.steane.Code.log_x)) Code.steane Code.PX [ 0 ]);
  (* ---- the channel ---- *)
  List.iteri (fun l _ -> measure_product (Printf.sprintf "toy row %d" l) toy [ l ]) toy.Code.log_x;
  measure_product "toy rows 0 and 4" toy [ 0; 4 ];
  measure_product "toy rows 0 and 2" toy [ 0; 2 ];
  measure_product "toy rows 0 to 3" toy [ 0; 1; 2; 3 ];
  (* a chain longer than the row: every row of the toy block under the chain of the longest *)
  List.iteri
    (fun l (o : Code.oper) ->
      measure_product
        ~surplus:(3 - List.length o.Code.sites)
        (Printf.sprintf "toy row %d under the chain of 3" l)
        toy [ l ])
    toy.Code.log_x;
  measure_product ~surplus:2 "toy rows 0 and 4 under the chain of 6" toy [ 0; 4 ];
  cx_onto ~surplus:1 "toy, one control onto row 1 under the chain of 3" toy [ 1 ] 1;
  cx_onto ~surplus:1 "toy, the parity of two controls onto row 3 under the chain of 3" toy [ 3 ] 2;
  cx_onto "toy, one control onto row 0" toy [ 0 ] 1;
  cx_onto "toy, one control onto rows 0 and 4" toy [ 0; 4 ] 1;
  cx_onto "toy, one control onto rows 1, 3 and 5" toy [ 1; 3; 5 ] 1;
  cx_onto "toy, the parity of three controls onto row 0" toy [ 0 ] 3;
  cx_onto "toy, the parity of two controls onto rows 1 and 4" toy [ 1; 4 ] 2;
  (* a logical Z row measured through a chain with X links: the cover in |0>, CNOT from the row onto it,
     its readout in Z *)
  (let m = weight s3.Code.log_z in
   let cover = T.chain_cover Code.PZ m in
   let pairs = match T.realise_cover cover s3 Code.PZ [ 0 ] with Ok p -> p | Error e -> failwith e in
   let n = s3.Code.n in
   let t = S.create (n + m + 1) in
   List.iter (fun (c : Code.oper) -> ignore (S.measure t c.Code.sites)) s3.Code.stabs;
   (* the logical qubit in a Bell pair with the reference n + m *)
   S.h t (n + m);
   List.iter (fun (q, _) -> S.cnot t (n + m) q) (List.hd s3.Code.log_x).Code.sites;
   List.iter (fun (i, s) -> S.cnot t s (n + i)) pairs;
   for _ = 1 to 2 do
     List.iter
       (fun (c : Code.oper) -> ignore (S.measure t (List.map (fun (q, p) -> (n + q, p)) c.Code.sites)))
       cover.Code.stabs;
     List.iter (fun (c : Code.oper) -> ignore (S.measure t c.Code.sites)) s3.Code.stabs
   done;
   let o = xor_all (List.init m (fun i -> S.measure t [ z (n + i) ])) in
   check "surface code: the Z readout parity of the chain is the logical Z"
     (eq (S.sign_of t (List.hd s3.Code.log_z).Code.sites) o);
   check "surface code: the reference holds it" (eq (S.sign_of t [ z (n + m) ]) o);
   List.iter
     (fun (c : Code.oper) ->
       check "surface code: every check is determined again" (S.sign_of t c.Code.sites <> None))
     s3.Code.stabs);
  (* ---- a block laid over the union of a family's rows ---- *)
  check "the union of rows 0, 2 and 4 of the toy block has eight qubits"
    (T.union_support toy Code.PX [ 0; 2; 4 ] = Ok [ 0; 1; 2; 6; 7; 8; 9; 10 ]);
  check "the chain of eight is certified for the three rows"
    (T.realise_cover_union (chain 8) toy Code.PX [ 0; 2; 4 ]
    = Ok (List.mapi (fun i q -> (i, q)) [ 0; 1; 2; 6; 7; 8; 9; 10 ]));
  let union_refused name cover letter labels needle =
    match T.realise_cover_union cover toy letter labels with
    | Ok _ -> check ("union refused: " ^ name) false
    | Error m ->
        let has =
          let n = String.length needle in
          let rec go i = i + n <= String.length m && (String.sub m i n = needle || go (i + 1)) in
          go 0
        in
        check (Printf.sprintf "union refused: %s (%s)" name m) has
  in
  union_refused "a chain shorter than the union" (chain 7) Code.PX [ 0; 2; 4 ] "8 qubits";
  union_refused "a row twice" (chain 8) Code.PX [ 0; 0; 4 ] "twice";
  union_refused "Z rows" (T.chain_cover Code.PZ 8) Code.PZ [ 0; 2; 4 ] "X rows";
  union_refused "a chain with X links" (T.chain_cover Code.PZ 8) Code.PX [ 0; 2; 4 ] "row 0";
  (* every selection of the three rows, the empty one among them, and of the six rows of the block *)
  let subsets l = List.fold_right (fun x acc -> acc @ List.map (fun s -> x :: s) acc) l [ [] ] in
  List.iter
    (fun sel ->
      cx_family
        (Printf.sprintf "toy family 0,2,4 selecting {%s}" (String.concat "," (List.map string_of_int sel)))
        toy [ 0; 2; 4 ] sel)
    (subsets [ 0; 2; 4 ]);
  List.iter
    (fun sel ->
      cx_family
        (Printf.sprintf "toy family of six selecting {%s}" (String.concat "," (List.map string_of_int sel)))
        toy [ 0; 1; 2; 3; 4; 5 ] sel)
    (subsets [ 0; 1; 2; 3; 4; 5 ]);
  (* ---- the headline block of the Alice & Bob audit, from its catalog ---- *)
  let catalog = Test_support.repo "FormalRV/Audit/AliceBob/Resource/Inputs/LdpcCat.codes" in
  let block =
    match fst (Qec_text_input.parse_catalog (Artifact_io.read_file catalog)) with
    | [ b ] -> b
    | _ -> failwith "LdpcCat.codes holds one block"
  in
  check "the catalog's block is [[5045, 1434, 16]]" (block.Code.n = 5045 && block.Code.k = 1434);
  List.iter
    (fun l ->
      let w = List.length (List.nth block.Code.log_x l).Code.sites in
      check
        (Printf.sprintf "row %d of the block (weight %d) is covered by the chain of its weight" l w)
        ((w = 16 || w = 17) && admits (chain w) block Code.PX [ l ]))
    [ 0; 1; 600; 601; 1432; 1433 ];
  check "two rows of the block that share qubits"
    (admits (chain (List.length (product_sites block Code.PX [ 600; 606 ]))) block Code.PX [ 600; 606 ]);
  refused "a row of weight 17 under the chain of 16" (chain 16) block Code.PX [ 600 ]
    "17 qubits and the covering code 16";
  check "a row of weight 16 under the chain of 17" (admits (chain 17) block Code.PX [ 601 ]);
  measure_product "the block's row 600" block [ 600 ];
  measure_product ~surplus:1 "the block's row 601 under the chain of 17" block [ 601 ];
  (* the register a lookup of the audit's program writes: 31 rows, every third logical qubit from 1280 *)
  let register = List.init 31 (fun j -> 1280 + (3 * j)) in
  let union = match T.union_support block Code.PX register with Ok u -> u | Error e -> failwith e in
  Printf.printf "cover gates: the union of the block's 31 register rows has %d qubits\n" (List.length union);
  check "the chain over the register's union is certified for its 31 rows"
    (match T.realise_cover_union (chain (List.length union)) block Code.PX register with
    | Ok _ -> true
    | Error _ -> false);
  cx_family "the block's register, every other row selected" block register
    (List.filteri (fun j _ -> j mod 2 = 0) register);
  Printf.printf "cover gates: %d checks pass\n" !checked
