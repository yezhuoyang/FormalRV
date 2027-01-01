(* Tests of Lp_surgery: the thickened hypergraph-surgery windows of a canonical lifted-product code against the
   paper's resource table (arXiv:2607.28605v2, Table high-rate-two-body-addressable), the admission certificate on
   their rows, the fault-distance obligations, the controls each must refuse, and an exhaustive distance check of
   the merged code on the paper's toy code. *)
open Formalrv_compile
open Qec_ast

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)
  else Printf.printf "ok   %s\n%!" name

let canonical ?pivots nm =
  match Lp_canonical.canonical ?pivots (Lp_canonical.find_named nm) with Ok c -> c | Error m -> failwith m

let admitted code pt =
  try
    ignore (Surgery_parts.check_part [ code ] pt);
    None
  with Surgery_parts.Invalid m -> Some m

let refused_with code pt word =
  let has s sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
    go 0
  in
  match admitted code pt with
  | Some m ->
      has m word
      ||
      (Printf.printf "     (refused with: %s)\n" m;
       false)
  | None -> false

let holds (r : Lp_surgery.report) word =
  let has s sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
    go 0
  in
  List.for_all
    (fun (o : Lp_surgery.obligation) -> (not (has o.Lp_surgery.oname word)) || o.Lp_surgery.holds)
    r.Lp_surgery.obligations

let z i = (Qppm_ast.Z, i)
and x i = (Qppm_ast.X, i)

(* ---- exhaustive distance of a CSS code given as supports: no logical operator of weight below [d] ---- *)
(* [same]: the checks of the operator's own type; [other]: the checks it must commute with. *)
let no_light_logical ~n ~d (same : int list list) (other : int list list) : bool =
  let open Surgery_algebra in
  let no = List.length other in
  let col = Array.init n (fun _ -> bv no) in
  List.iteri (fun i r -> List.iter (fun q -> flip col.(q) i) r) other;
  let reduce, add, _ = Lp_canonical.echelon n in
  List.iter (fun r -> ignore (add (bits_of n r))) same;
  let zero v = Lp_canonical.weight no v = 0 in
  let ok = ref true in
  let test qs =
    if !ok then begin
      let s = bv no in
      List.iter (fun q -> xor_into s col.(q)) qs;
      if zero s && Lp_canonical.weight n (reduce (bits_of n qs)) <> 0 then ok := false
    end
  in
  let rec choose k start acc =
    if !ok then begin
      if acc <> [] then test acc;
      if k > 0 then
        for q = start to n - 1 do
          choose (k - 1) (q + 1) (q :: acc)
        done
    end
  in
  choose (d - 1) 0 [];
  !ok

(* the merged code of a part whose data letters are all Z, as a CSS code: Hadamard on the ancilla turns the new
   checks into Z rows and the deformed checks and flux rows into X rows *)
let merged_css (code : Code.block) (pt : surgery_part) : int * int list list * int list list =
  let n = code.Code.n in
  let deforms = List.filter_map (function PrDeform (i, k) -> Some (i, k) | _ -> None) pt.prows in
  let zs = ref [] and xs = ref [] in
  List.iteri
    (fun i (o : Code.oper) ->
      let supp = Code.support o in
      match Code.uniform_kind o with
      | Some Code.PZ -> zs := supp :: !zs
      | _ ->
          xs := (supp @ List.filter_map (fun (j, k) -> if j = i then Some (n + k) else None) deforms) :: !xs)
    code.Code.stabs;
  List.iter
    (function
      | PrNew (_, site, anc) ->
          zs := ((match site with Some (_, q) -> [ q ] | None -> []) @ List.map (fun k -> n + k) anc) :: !zs
      | PrFlux ks -> xs := List.map (fun k -> n + k) ks :: !xs
      | _ -> ())
    pt.prows;
  (n + pt.pancilla, !zs, !xs)

let () =
  (* the [[468, 36, 20]] code: the three rows of the paper's table for it, at m = gamma_A = 4 and t = 5 *)
  let c36 = canonical ~pivots:[ 0; 1 ] "C36" in
  let b36 = Lp_canonical.block ~name:"LP36" ~d:20 c36 in
  let window ?(layers = 4) ?(copies = 5) products =
    Lp_merged_codes.build ~name:"W" ~layers ~copies b36 products
  in
  List.iter
    (fun (what, products, v, e, c) ->
      let w = window products in
      let r = Lp_surgery.certify ~d:20 c36 b36 w.Lp_merged_codes.part in
      check
        (Printf.sprintf "C36 %s: %d vertex checks, %d ancilla qubits, %d flux checks (the paper's table)" what
           v e c)
        (r.Lp_surgery.vertex_checks = v && r.Lp_surgery.ancilla_qubits = e && r.Lp_surgery.flux_checks = c);
      check
        (Printf.sprintf "C36 %s: admitted by the surgery certificate" what)
        (admitted b36 w.Lp_merged_codes.part = None);
      check (Printf.sprintf "C36 %s: every obligation holds" what) (Lp_surgery.all_hold r);
      (* the printed rows read back as the same part *)
      let text =
        String.concat "\n"
          (("codes:" :: Qec_print.code_lines b36)
          @ Qec_print.surgery_decl_lines (SPart w.Lp_merged_codes.part)
          @ [ ""; "program[LogicData: 1, c: 0, ancilla: 0] (LP36[1] LogicData):"; "  skip"; "" ])
      in
      let back =
        List.find_map (function SPart p -> Some p | _ -> None) (Qec_text_input.parse text).fsurgery
      in
      check
        (Printf.sprintf "C36 %s: the part prints and parses to itself" what)
        (back = Some w.Lp_merged_codes.part))
    [
      ("36 single-body Z", List.init 36 (fun i -> [ z i ]), 432, 612, 216);
      ("18 ZZ pairs", List.init 18 (fun i -> [ z (2 * i); z ((2 * i) + 1) ]), 432, 972, 774);
      ("18 XZ pairs", List.init 18 (fun i -> [ x (2 * i); z ((2 * i) + 1) ]), 720, 1476, 990);
    ];
  (* a three-body product and single bodies together *)
  let w3 = window [ [ z 0; z 7; x 9 ]; [ x 1 ]; [ z 2 ] ] in
  check "C36 Z0 Z7 X9, X1, Z2: admitted, obligations hold"
    (admitted b36 w3.Lp_merged_codes.part = None
    && Lp_surgery.all_hold (Lp_surgery.certify ~d:20 c36 b36 w3.Lp_merged_codes.part));

  (* controls on the generator *)
  let refuses products =
    try
      ignore (window products);
      false
    with Lp_merged_codes.Refused _ -> true
  in
  check "a label in two products is refused" (refuses [ [ z 0; z 1 ]; [ x 1 ] ]);
  check "a Y factor is refused" (refuses [ [ (Qppm_ast.Y, 0) ] ]);
  check "a label outside the code is refused" (refuses [ [ z 36 ] ]);

  (* controls on the certificate and the obligations: one altered row each *)
  let pairs = window (List.init 18 (fun i -> [ z (2 * i); z ((2 * i) + 1) ])) in
  let pt = pairs.Lp_merged_codes.part in
  let alter f = { pt with prows = f pt.prows } in
  let certify p = Lp_surgery.certify ~d:20 c36 b36 p in
  let rec drop_first pred = function
    | [] -> []
    | r :: rest -> if pred r then rest else r :: drop_first pred rest
  in
  let is_face = function PrFlux ks -> List.length ks > 2 | _ -> false
  and is_cycle = function PrFlux [ _; _ ] -> true | _ -> false in
  let no_face = alter (drop_first is_face) in
  check "a face removed: still admitted (ideal circuit), the thickening and ancilla-logical obligations fail"
    (admitted b36 no_face = None
    && (not (holds (certify no_face) "thickening"))
    && not (holds (certify no_face) "no logical operator on the ancilla"));
  let no_cycle = alter (drop_first is_cycle) in
  check
    "one cycle of parallel copies removed: the structure obligation fails; no ancilla logical appears (the \
     cycle is a product of faces and the cycle a layer up)"
    ((not (holds (certify no_cycle) "augmentation"))
    && holds (certify no_cycle) "no logical operator on the ancilla");
  (* the cycles between the first two copies of the first pair, in every layer: the layers hold the same two ancilla
     indices shifted by the layer's width *)
  let per = (pt.pancilla - (3 * 108)) / 4 in
  let first_cycle =
    List.find_map (function PrFlux [ a; b ] -> Some (a mod per, b mod per) | _ -> None) pt.prows
  in
  let no_cycles =
    alter
      (List.filter (function
        | PrFlux [ a; b ] when a < 4 * per -> Some (a mod per, b mod per) <> first_cycle
        | _ -> true))
  in
  check "the cycles of two parallel copies removed in every layer: a logical operator appears on the ancilla"
    (admitted b36 no_cycles = None && not (holds (certify no_cycles) "no logical operator on the ancilla"));
  let bad_flux =
    alter
      (List.map (function
        | PrFlux (k :: rest) when List.length rest > 1 ->
            PrFlux (((k + 1) mod pt.pancilla) :: List.filter (( <> ) ((k + 1) mod pt.pancilla)) rest)
        | r -> r))
  in
  check "a face on a wrong ancilla is refused by the certificate (A-S2)"
    (refused_with b36 bad_flux "flux row");
  let first_deform = List.find_map (function PrDeform (i, _) -> Some i | _ -> None) pt.prows in
  let bad_deform =
    alter (List.map (function PrDeform (i, k) when Some i = first_deform -> PrDeform (i, k + 1) | r -> r))
  in
  check "a deformation on another edge is refused" (admitted b36 bad_deform <> None);
  let bad_gives =
    alter (List.map (function PrGives (0, n, ops, _ :: ns, bs) -> PrGives (0, n, ops, ns, bs) | r -> r))
  in
  check "a product missing one of its checks is refused" (admitted b36 bad_gives <> None);
  let no_by = alter (drop_first (function PrBy _ -> true | _ -> false)) in
  check "a missing frame row is refused" (refused_with b36 no_by "frame rows incomplete");
  let thin = window ~layers:3 (List.init 36 (fun i -> [ z i ])) in
  check "three layers (below gamma_A = 4): admitted, the theorem's hypothesis fails"
    (admitted b36 thin.Lp_merged_codes.part = None
    && not (Lp_surgery.all_hold (certify thin.Lp_merged_codes.part)));
  let few = window ~copies:4 (List.init 18 (fun i -> [ z (2 * i); z ((2 * i) + 1) ])) in
  check "four parallel copies (m t = 16 < d = 20): admitted, the theorem's hypothesis fails"
    (admitted b36 few.Lp_merged_codes.part = None
    && not (Lp_surgery.all_hold (certify few.Lp_merged_codes.part)));
  let flat = window ~layers:1 ~copies:1 (List.init 36 (fun i -> [ z i ])) in
  check "the unthickened skeleton: admitted, not distance preserving by the theorem"
    (admitted b36 flat.Lp_merged_codes.part = None
    && not (Lp_surgery.all_hold (certify flat.Lp_merged_codes.part)));

  (* the paper's toy code [[100, 26, 4]] (monomial seed, least syndrome weight 2): the merged code of a window
     thickened to m = d / 2 = 2 layers has no logical operator of weight below 4, by exhaustion *)
  let toy = canonical ~pivots:[ 2; 3 ] "toy" in
  let bt = Lp_canonical.block ~name:"Toy" ~d:4 toy in
  let hx =
    List.filter_map
      (fun (o : Code.oper) -> if Code.uniform_kind o = Some Code.PX then Some (Code.support o) else None)
      bt.Code.stabs
  and hz =
    List.filter_map
      (fun (o : Code.oper) -> if Code.uniform_kind o = Some Code.PZ then Some (Code.support o) else None)
      bt.Code.stabs
  in
  check "toy: the code has no logical operator of weight below 4 (exhaustive)"
    (no_light_logical ~n:100 ~d:4 hz hx && no_light_logical ~n:100 ~d:4 hx hz);
  List.iter
    (fun (what, products, copies) ->
      let w = Lp_merged_codes.build ~kc:20 ~name:"T" ~layers:2 ~copies bt products in
      let r = Lp_surgery.certify ~d:4 toy bt w.Lp_merged_codes.part in
      check
        (Printf.sprintf "toy %s: admitted, obligations hold (least syndrome weight 2, m = 2)" what)
        (admitted bt w.Lp_merged_codes.part = None && Lp_surgery.all_hold r);
      let n, zs, xs = merged_css bt w.Lp_merged_codes.part in
      check
        (Printf.sprintf
           "toy %s: the merged code on %d qubits has no logical operator of weight below 4 (exhaustive)" what
           n)
        (no_light_logical ~n ~d:4 zs xs && no_light_logical ~n ~d:4 xs zs))
    [
      ("Z0, Z5", [ [ z 0 ]; [ z 5 ] ], 2);
      ("Z0 Z4", [ [ z 0; z 4 ] ], 2);
      ("Z1 Z6 Z11", [ [ z 1; z 6; z 11 ] ], 2);
    ];
  (* the same window without thickening has a lighter logical operator: the search separates the two *)
  let w1 = Lp_merged_codes.build ~kc:20 ~name:"T1" ~layers:1 ~copies:1 bt [ [ z 0; z 4 ] ] in
  let n1, zs1, xs1 = merged_css bt w1.Lp_merged_codes.part in
  check "toy Z0 Z4 without thickening: a logical operator of weight below 4 exists"
    (not (no_light_logical ~n:n1 ~d:4 zs1 xs1 && no_light_logical ~n:n1 ~d:4 xs1 zs1));

  (* ---- windows over several blocks: a factor on a data block times a factor on the product's own port block ---- *)
  let sys_admitted code (st : Lp_merged_codes.star) =
    try
      let views =
        List.map
          (fun (p : surgery_part) -> (p.pname, Surgery_parts.check_part [ code ] p))
          st.Lp_merged_codes.parts
      in
      ignore (Surgery_system.check_system views st.Lp_merged_codes.ssystem);
      None
    with Surgery_parts.Invalid m -> Some m
  in
  let whole code can ~d slots st =
    let jc, jp = Lp_surgery.joint (Array.make slots code) st in
    (jc, jp, Lp_surgery.certify ~blocks:slots ~d can jc jp)
  in
  (* the three legs of one Toffoli: Z, Z and X of three data labels, each with Z of a port block's label 0 *)
  let legs = [ (z 0, z 0); (z 1, z 0); (x 2, z 0) ] in
  let star = Lp_merged_codes.build_star ~kc:36 ~port_kc:36 ~name:"S" ~layers:4 ~copies:5 b36 b36 legs in
  let _, _, rs = whole b36 c36 ~d:20 4 star in
  check "C36 star of three products: its parts and its system are admitted" (sys_admitted b36 star = None);
  check
    "C36 star of three products: every obligation of the whole window holds; the four blocks keep 4 * 36 - 3 \
     logical qubits"
    (Lp_surgery.all_hold rs && rs.Lp_surgery.merged_logicals = 141 && star.Lp_merged_codes.sextra = []);
  let text =
    String.concat "\n"
      (("codes:" :: Qec_print.code_lines b36)
      @ List.concat_map (fun p -> Qec_print.surgery_decl_lines (SPart p)) star.Lp_merged_codes.parts
      @ Qec_print.surgery_decl_lines (SSystem star.Lp_merged_codes.ssystem)
      @ [ ""; "program[LogicData: 1, c: 0, ancilla: 0] (LP36[1] LogicData):"; "  skip"; "" ])
  in
  check "C36 star: the system with its flux rows prints and parses to itself"
    (List.find_map (function SSystem y -> Some y | _ -> None) (Qec_text_input.parse text).fsurgery
    = Some star.Lp_merged_codes.ssystem);
  let salter f =
    {
      star with
      Lp_merged_codes.ssystem =
        { star.Lp_merged_codes.ssystem with srows = f star.Lp_merged_codes.ssystem.srows };
    }
  in
  let is_bridge_face = function SrFlux (_, [], [ _; _; _; _ ]) -> true | _ -> false in
  let no_bface = salter (drop_first is_bridge_face) in
  let _, _, rf = whole b36 c36 ~d:20 4 no_bface in
  check
    "C36 star, a face of one bridge copy removed: still admitted (ideal circuit), the thickening obligation \
     fails; no ancilla logical appears (the face is a product of its neighbour and two cycles)"
    (sys_admitted b36 no_bface = None
    && (not (holds rf "thickening"))
    && holds rf "no logical operator on the ancilla");
  (* the faces of every copy of the first bridge between its first two layers: the first five bridge faces *)
  let rec drop_n n pred l = if n = 0 then l else drop_n (n - 1) pred (drop_first pred l) in
  let no_bfaces = salter (drop_n 5 is_bridge_face) in
  let _, _, rff = whole b36 c36 ~d:20 4 no_bfaces in
  check
    "C36 star, the faces of all five copies of a bridge between two layers removed: a logical operator \
     appears on the ancilla"
    (sys_admitted b36 no_bfaces = None && not (holds rff "no logical operator on the ancilla"));
  let wrong_bridge =
    salter
      (List.map (function
        | SrFlux (o, [], [ a; b; c; d ]) when a = 0 || b = 0 || c = 0 || d = 0 ->
            SrFlux
              ( o,
                [],
                List.sort_uniq compare
                  (List.map (fun v -> if v = 0 then star.Lp_merged_codes.bridges - 1 else v) [ a; b; c; d ])
              )
        | r -> r))
  in
  check "C36 star, a flux row on another bridge qubit is refused by the system certificate (A-S2)"
    (sys_admitted b36 wrong_bridge <> None);
  let no_frame = salter (drop_first (function SrBy _ -> true | _ -> false)) in
  check "C36 star, a missing frame row across slots is refused" (sys_admitted b36 no_frame <> None);
  let few = Lp_merged_codes.build_star ~kc:36 ~port_kc:36 ~name:"S4" ~layers:4 ~copies:4 b36 b36 legs in
  let _, _, r4 = whole b36 c36 ~d:20 4 few in
  check "C36 star with four bridge copies (m t = 16 < d = 20): admitted, the theorem's hypothesis fails"
    (sys_admitted b36 few = None && not (Lp_surgery.all_hold r4));
  (* on a code with residual pairs each slot's window also measures the residual rows on its column: the system
     lists them as products of that slot alone *)
  let ts =
    Lp_merged_codes.build_star ~kc:20 ~port_kc:20 ~name:"TS" ~layers:2 ~copies:2 bt bt [ (z 0, z 0) ]
  in
  let tjc, tjp, tr = whole bt toy ~d:4 2 ts in
  let nres = List.length ts.Lp_merged_codes.sextra in
  check "toy star Z0 * Z0: each slot also measures residual rows, listed as products of the system"
    (nres > 0
    && ts.Lp_merged_codes.ssystem.smeasures = 1 + nres
    && List.for_all (fun (_, (_, s)) -> s >= 20) ts.Lp_merged_codes.sextra
    && List.exists (fun (sl, _) -> sl = 0) ts.Lp_merged_codes.sextra
    && List.exists (fun (sl, _) -> sl = 1) ts.Lp_merged_codes.sextra);
  check "toy star Z0 * Z0: admitted, every obligation of the whole window holds"
    (sys_admitted bt ts = None
    && Lp_surgery.all_hold tr
    && tr.Lp_surgery.merged_logicals = (2 * 26) - 1 - nres);
  let tn, tzs, txs = merged_css tjc tjp in
  check
    (Printf.sprintf
       "toy star Z0 * Z0: the merged code of both blocks on %d qubits has no logical operator of weight \
        below 4 (exhaustive)"
       tn)
    (no_light_logical ~n:tn ~d:4 tzs txs && no_light_logical ~n:tn ~d:4 txs tzs);
  let unlisted =
    {
      ts with
      Lp_merged_codes.ssystem =
        {
          ts.Lp_merged_codes.ssystem with
          smeasures = nres;
          srows =
            drop_first
              (function SrProduct (j, [ _ ]) -> j = nres | _ -> false)
              ts.Lp_merged_codes.ssystem.srows;
        };
    }
  in
  check "toy star with one residual row not listed among the products is refused"
    (sys_admitted bt unlisted <> None);

  (* ---- a port block with the factors of several products: the ancillas of three fix-ups in one block and a
     fourth product's in a second ---- *)
  let shared = [ (z 4, (0, z 0)); (z 9, (0, z 1)); (x 17, (0, z 2)); (z 30, (1, z 0)) ] in
  let ports = Lp_merged_codes.build_ports ~kc:36 ~port_kc:36 ~name:"M" ~layers:2 ~copies:2 b36 b36 shared in
  let _, _, rp = whole b36 c36 ~d:20 3 ports in
  check
    "C36, four products with two port blocks: three parts (the data's, one port block's three labels, the \
     other's one), admitted"
    (List.length ports.Lp_merged_codes.parts = 3 && sys_admitted b36 ports = None);
  check
    "C36, four products with two port blocks: the three blocks keep 3 * 36 - 4 logical qubits, no logical \
     operator on the ancilla"
    (rp.Lp_surgery.merged_logicals = 104
    && holds rp "no logical operator on the ancilla"
    && ports.Lp_merged_codes.sextra = []);
  check
    "C36, four products with two port blocks: product 2 is the third factor of port block 0, product 3 the \
     first of port block 1"
    (List.mem (SrProduct (2, [ (0, 2); (1, 2) ])) ports.Lp_merged_codes.ssystem.srows
    && List.mem (SrProduct (3, [ (0, 3); (2, 0) ])) ports.Lp_merged_codes.ssystem.srows);
  let flat = Lp_merged_codes.build_ports ~kc:36 ~port_kc:36 ~name:"M1" ~layers:1 ~copies:1 b36 b36 shared in
  check "C36, four products with two port blocks, unthickened: four bridge qubits, no flux row, admitted"
    (flat.Lp_merged_codes.bridges = 4
    && (not (List.exists (function SrFlux _ -> true | _ -> false) flat.Lp_merged_codes.ssystem.srows))
    && sys_admitted b36 flat = None);
  let crossed =
    {
      flat with
      Lp_merged_codes.ssystem =
        {
          flat.Lp_merged_codes.ssystem with
          srows =
            List.map
              (function SrProduct (2, [ d; (1, 2) ]) -> SrProduct (2, [ d; (1, 1) ]) | r -> r)
              flat.Lp_merged_codes.ssystem.srows;
        };
    }
  in
  check "a product that names another label of its port block is refused by the system certificate"
    (sys_admitted b36 crossed <> None);
  check "a port label in two products is refused"
    (match
       Lp_merged_codes.build_ports ~kc:36 ~port_kc:36 ~name:"M2" ~layers:1 ~copies:1 b36 b36
         [ (z 4, (0, z 0)); (z 9, (0, z 0)) ]
     with
    | _ -> false
    | exception Lp_merged_codes.Refused _ -> true);

  if !failures > 0 then (
    Printf.printf "%d failure(s)\n" !failures;
    exit 1)
  else print_endline "lp_surgery: all checks passed"
