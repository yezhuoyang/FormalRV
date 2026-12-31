(* Tests of Lp_extractor: the canonical extractor of a canonical lifted-product code against the paper's figures
   (arXiv:2607.28605v2, Example LP-column-canonical-extractor-C36 and Table LP-canonical-extractor-numerics), its
   certificate, the masked rows as Pauli operators at sampled masks, and the controls the certificate must refuse. *)
open Formalrv_compile

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)
  else Printf.printf "ok   %s\n%!" name

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let block ?pivots ~d nm =
  let c =
    match Lp_canonical.canonical ?pivots (Lp_canonical.find_named nm) with Ok c -> c | Error m -> failwith m
  in
  (c, Lp_canonical.block ~name:nm ~d c)

(* The merged code at a mask, as Pauli operators on the data and the edges: every two rows commute, and the product
   of the vertex checks is the product of the selected logicals on the data and nothing on the edges. *)
let merged_ok (x : Lp_extractor.t) (mask : bool array) : bool =
  let open Surgery_algebra in
  let n = x.Lp_extractor.code.Code.n in
  let nq = n + Array.length x.Lp_extractor.edges in
  let base, vertex, flux = Lp_extractor.rows x in
  let ps a = Array.map (fun r -> of_oper nq (Lp_extractor.resolved x mask r)) a in
  let base = ps base and vertex = ps vertex and flux = ps flux in
  let all = Array.concat [ base; vertex; flux ] in
  let commuting = ref true in
  Array.iteri
    (fun i a ->
      for j = i + 1 to Array.length all - 1 do
        if not (commute a all.(j)) then commuting := false
      done)
    all;
  let product = mk nq in
  Array.iter (fun v -> mul_into product v) vertex;
  let want = mk nq in
  let lrow =
    Array.of_list
      (match x.Lp_extractor.letter with
      | Qppm_ast.X -> x.Lp_extractor.code.Code.log_x
      | _ -> x.Lp_extractor.code.Code.log_z)
  in
  Array.iteri (fun i on -> if on then mul_into want (of_oper nq lrow.(i))) mask;
  (* what is kept through the merge: the conjugate of a label that is not selected as it is, the conjugates of two
     selected labels with Z on the edges of the paths from a root to their vertices *)
  let conj =
    Array.of_list
      (match x.Lp_extractor.letter with
      | Qppm_ast.X -> x.Lp_extractor.code.Code.log_z
      | _ -> x.Lp_extractor.code.Code.log_x)
  in
  let sites = Lp_extractor.conjugate_sites x and paths = Lp_extractor.paths x ~root:0 in
  let value = Lp_extractor.guard_values x mask in
  let connected i = List.filter (fun (_, g) -> value.(g)) sites.(i) in
  let dressed i =
    let p = of_oper nq conj.(i) in
    List.iter
      (fun (v, _) ->
        List.iter
          (fun e -> mul_into p (of_oper nq { Code.negative = false; sites = [ (n + e, Code.PZ) ] }))
          paths.(v))
      (connected i);
    p
  in
  let kept p = Array.for_all (fun r -> commute p r) all in
  let logicals = List.init (Array.length conj) Fun.id in
  let odd, even = List.partition (fun i -> List.length (connected i) mod 2 = 1) logicals in
  (* a canonical label meets its own site alone, under its own selection bit *)
  let canonical =
    List.for_all
      (fun i -> match sites.(i) with [ (_, g) ] -> x.Lp_extractor.guards.(g) = [ i ] | _ -> false)
      (List.init (Array.length mask) Fun.id)
  in
  let pairs =
    match odd with
    | [] | [ _ ] -> true
    | first :: rest ->
        List.for_all
          (fun i ->
            let p = dressed first in
            mul_into p (dressed i);
            kept p)
          rest
  in
  let others = List.for_all (fun i -> kept (dressed i)) even in
  !commuting && Bytes.equal product.x want.x && Bytes.equal product.z want.z && canonical && pairs && others

let masks labels count =
  let st = Random.State.make [| 20261113 |] in
  List.init count (fun _ -> Array.init labels (fun _ -> Random.State.bool st))

let () =
  (* ---- [[468, 36, 20]]: the paper's explicit column extractor has (|V|, |E|, |C|) = (108, 360, 324), graph
     degree 10; its full extractor adds 360 qubits, 108 checks of one letter and 324 of the other ---- *)
  let _, c36 = block ~pivots:[ 0; 1 ] ~d:20 "C36" in
  List.iter
    (fun letter ->
      let nm = "[[468,36,20]] " ^ Qppm_ast.pkind_pretty letter in
      let x = Lp_extractor.build ~lift:36 ~labels:36 c36 letter in
      let f = Lp_extractor.figures x in
      Printf.printf
        "     %s: %d vertices, %d edges, %d flux rows (%d orbits), %d guards; degree %d, vertex check %d, \
         check %d (+%d, the paper's +%d), cycle %d, guard of %d labels\n"
        nm f.Lp_extractor.fvertices f.fedges f.fflux f.forbits f.fguards f.fdegree f.fvertex_weight
        f.fcheck_weight f.fcheck_added f.fcheck_paper f.fflux_weight f.fguard_labels;
      check
        (nm ^ ": 108 vertices, 360 edges, graph degree 10, as the paper's")
        (f.fvertices = 108 && f.fedges = 360 && f.fdegree = 10);
      check
        (nm ^ ": one line, the 72 checks on it")
        (Array.length x.Lp_extractor.lines = 1 && Array.length x.Lp_extractor.checks = 72);
      check (nm ^ ": the flux rows are whole orbits of the shift") (f.fflux = 36 * f.forbits && f.forbits >= 8);
      check
        (nm ^ ": a check takes at most 4 edges, the paper's matching 2")
        (f.fcheck_added = 4 && f.fcheck_paper = 2);
      check (nm ^ ": certified") (Lp_extractor.certify x = Ok ());
      check (nm ^ ": the merged code at 40 sampled masks") (List.for_all (merged_ok x) (masks 36 40));
      (* controls *)
      let refused what y word =
        check
          (nm ^ ": " ^ what ^ " is refused")
          (match Lp_extractor.certify y with
          | Error m ->
              has m word
              ||
              (Printf.printf "     (refused with: %s)\n" m;
               false)
          | Ok () -> false)
      in
      let c0 = x.Lp_extractor.checks.(0) in
      let j =
        let rec first j = if c0.Lp_extractor.cguards.(j) >= 0 then j else first (j + 1) in
        first 0
      in
      refused "a check that loses an edge of its matching"
        {
          x with
          Lp_extractor.checks =
            Array.mapi
              (fun i c ->
                if i <> 0 then c
                else
                  {
                    c with
                    Lp_extractor.cguards =
                      Array.mapi (fun j' g -> if j' = j then -1 else g) c.Lp_extractor.cguards;
                  })
              x.Lp_extractor.checks;
        }
        "anticommutes";
      let k0 =
        let rec first v = if x.Lp_extractor.site_guard.(0).(v) >= 0 then v else first (v + 1) in
        first 0
      in
      refused "a data site left unconnected"
        {
          x with
          Lp_extractor.site_guard =
            [| Array.mapi (fun v g -> if v = k0 then -1 else g) x.Lp_extractor.site_guard.(0) |];
        }
        "support";
      refused "a missing flux row"
        {
          x with
          Lp_extractor.flux =
            Array.sub x.Lp_extractor.flux 0 (Array.length x.Lp_extractor.flux - (36 * (f.forbits - 2)));
        }
        "rank";
      refused "a flux row that is not a cycle"
        {
          x with
          Lp_extractor.flux = Array.mapi (fun i es -> if i = 0 then List.tl es else es) x.Lp_extractor.flux;
        }
        "not a cycle")
    [ Qppm_ast.X; Qppm_ast.Z ];
  (* ---- the toy code [[100, 26, 4]]: two information columns, so two lines on one graph; 20 canonical labels ---- *)
  let _, toy = block ~pivots:[ 2; 3 ] ~d:4 "toy" in
  List.iter
    (fun letter ->
      let nm = "[[100,26,4]] " ^ Qppm_ast.pkind_pretty letter in
      let x = Lp_extractor.build ~lift:5 ~labels:20 toy letter in
      let f = Lp_extractor.figures x in
      Printf.printf
        "     %s: %d vertices, %d edges, %d flux rows (%d orbits), %d guards; degree %d, vertex check %d, \
         check %d, cycle %d\n"
        nm f.Lp_extractor.fvertices f.fedges f.fflux f.forbits f.fguards f.fdegree f.fvertex_weight
        f.fcheck_weight f.fflux_weight;
      check (nm ^ ": 20 vertices, the 40 edges of the two rows' cycles") (f.fvertices = 20 && f.fedges = 40);
      check
        (nm ^ ": two lines, 10 checks on each")
        (Array.length x.Lp_extractor.lines = 2 && Array.length x.Lp_extractor.checks = 20);
      check (nm ^ ": certified") (Lp_extractor.certify x = Ok ());
      check (nm ^ ": the merged code at 40 sampled masks") (List.for_all (merged_ok x) (masks 20 40)))
    [ Qppm_ast.X; Qppm_ast.Z ];
  (* the residual labels are no product of the extractor's *)
  check "[[100,26,4]]: a residual label is refused"
    (match Lp_extractor.build ~lift:5 ~labels:26 toy Qppm_ast.X with
    | exception Lp_extractor.Refused _ -> true
    | _ -> false);
  check "a lift size that does not divide the code is refused"
    (match Lp_extractor.build ~lift:7 ~labels:20 toy Qppm_ast.X with
    | exception Lp_extractor.Refused _ -> true
    | _ -> false);
  if !failures > 0 then (
    Printf.printf "%d failed\n" !failures;
    exit 1)
  else print_endline "lp_extractor: all checks passed"
