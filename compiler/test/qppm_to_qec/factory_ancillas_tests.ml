(* `factory-ancillas` (Factory_ancillas): a fix-up's fresh |+> logical ancilla becomes a block of the magic state its
   teleport has read in X, with a frame Z on that outcome.  Checked on CainXu2026's own `cuccaroMAJ` (its Toffoli by
   CCZ teleport and three CNOT fix-ups), read from the stored stage: the rewrite count, the shape, and the .qec run as Pauli measurements on a
   state vector before and after, from random inputs and the same outcomes. *)
open Formalrv_compile
open Qec_ast
module SV = Qppm_statevector

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

(* the stored stage, as the stored recipe lowered it (`Resource/Tools/Reproduce/reproduce.sh`) *)
let lowered () =
  let text = Artifact_io.read_file (Test_support.repo "FormalRV/Audit/CainXu2026/CainXu2026.qec") in
  let text =
    String.split_on_char '\n' text
    |> List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
    |> String.concat "\n"
  in
  Qec_text_input.parse text

let body (f : qec_file) = List.find (fun (g : gadget) -> g.gname = "cuccaroMAJ") f.gadgets

(* --- the .qec as Pauli measurements: a merge measures its product, its outcome is the last bit of its band --- *)
let run seed (g : gadget) =
  let st = SV.create seed in
  let env =
    List.filter_map
      (function
        | FIdx "a" -> Some ("a", Gexpr.Lit 0)
        | FIdx "b" -> Some ("b", Gexpr.Lit 1)
        | FIdx "cin" -> Some ("cin", Gexpr.Lit 2)
        | FIdx v -> Some (v, Gexpr.Lit 0)
        | FFam _ -> None)
      g.gformals
  in
  let num env e =
    match Gexpr.fold (Gexpr.subst_idx env e) with
    | Gexpr.Lit n -> n
    | _ -> failwith "factory_ancillas test: a symbolic index"
  in
  let site env (f : lfactor) =
    if f.lfam = areg_pretty ALogical then (Qppm_ast.Anc, 100 + num env f.patch)
    else (Qppm_ast.Q, (num env f.patch * 1480) + num env f.logical)
  in
  let rec_bits = Hashtbl.create 64 in
  let write env (b : band) r =
    for i = num env b.lo to num env b.hi - 2 do
      Hashtbl.replace rec_bits i false
    done;
    Hashtbl.replace rec_bits (num env b.hi - 1) r
  in
  let rec parity env = function
    | SelBits (CRec, b, _) ->
        let p = ref false in
        for i = num env b.lo to num env b.hi - 1 do
          if Option.value (Hashtbl.find_opt rec_bits i) ~default:false then p := not !p
        done;
        !p
    | SelNot s -> not (parity env s)
    | _ -> failwith "factory_ancillas test: a selector it does not read"
  in
  let paulis env t = List.map (fun (f : lfactor) -> (site env f, f.lkind)) t in
  let plus = (SV.re (sqrt 0.5), SV.re (sqrt 0.5)) in
  let blocks env (b : band) =
    List.init (num env b.hi - num env b.lo) (fun i -> (Qppm_ast.Anc, 100 + num env b.lo + i))
  in
  let stmt env = function
    | Alloc _ | PrepPlus _ | Extract _ | Decode _ | Split _ | Request _ | Release -> ()
    | PrepState (PSPlus, PFresh b) -> List.iter (fun s -> Hashtbl.replace st.SV.product s plus) (blocks env b)
    | Magic (MCczState, _, Some b) ->
        SV.insert st (blocks env b) (fun v ->
            SV.scale (sqrt (1. /. 8.)) (if v = 7 then SV.re (-1.) else Complex.one))
    | MergeOp (t, Some m) -> write env m.mout (SV.measure st (paulis env t))
    | MeasLogical (f, b) -> write env b (SV.measure st (paulis env [ f ]))
    | Frame t -> SV.apply_pauli st (paulis env t)
    | CondFrame (sels, t) -> if List.for_all (parity env) sels then SV.apply_pauli st (paulis env t)
    | _ -> failwith "factory_ancillas test: a statement it does not run"
  in
  let rec go env = function
    | Skip -> ()
    | Stmt s -> stmt env s
    | Seq (a, b) ->
        go env a;
        go env b
    | Guard (sels, b) -> if List.for_all (parity env) sels then go env b
    | ForRange (v, lo, hi, b) ->
        for i = num env lo to num env hi - 1 do
          go ((v, Gexpr.Lit i) :: env) b
        done
    | Call _ -> failwith "factory_ancillas test: a call"
  in
  let data = [ (Qppm_ast.Q, 0); (Qppm_ast.Q, 1); (Qppm_ast.Q, 2) ] in
  SV.seed_inputs st data;
  go env g.gbody;
  SV.reduced st data

let rec guards_alloc = function
  | Seq (a, b) -> guards_alloc a || guards_alloc b
  | ForRange (_, _, _, b) -> guards_alloc b
  | Guard (_, b) ->
      let rec allocs = function
        | Seq (a, b) -> allocs a || allocs b
        | ForRange (_, _, _, b) | Guard (_, b) -> allocs b
        | Stmt (Alloc (ALogical, _)) -> true
        | _ -> false
      in
      allocs b
  | _ -> false

let rec guard_heads = function
  | Seq (a, b) -> guard_heads a @ guard_heads b
  | Guard (_, b) -> (
      let rec head = function Seq (a, _) -> head a | p -> p in
      match head b with Stmt (CondFrame (_, [ f ])) when f.lfam = areg_pretty ALogical -> [ f ] | _ -> [])
  | _ -> []

let () =
  let all = lowered () in
  let _, total = Factory_ancillas.apply all in
  check (Printf.sprintf "the stored program: fix-ups that take a block (%d)" total) (total > 3);
  let f = { all with gadgets = [ body all ]; body = Skip } in
  let f', n = Factory_ancillas.apply f in
  check (Printf.sprintf "cuccaroMAJ: three fix-ups take a block of the |CCZ> (%d)" n) (n = 3);
  check "before: the fix-ups allocate their ancillas" (guards_alloc (body f).gbody);
  check "after: no fix-up allocates a logical ancilla" (not (guards_alloc (body f').gbody));
  let used = List.map (fun (x : lfactor) -> Gexpr.fold x.patch) (guard_heads (body f').gbody) in
  check "after: each fix-up starts with a frame Z on its own block of the |CCZ>"
    (List.length used = 3 && List.length (List.sort_uniq compare used) = 3);
  (* the same outcomes from the same seed, since the rewritten ancilla is |+> again after its frame *)
  let agree =
    List.for_all (fun seed -> SV.close (run seed (body f)) (run seed (body f'))) (List.init 24 Fun.id)
  in
  check "state vector: the data after cuccaroMAJ agree on 24 runs" agree;
  (* the pass is idempotent: nothing is left to take *)
  let _, n2 = Factory_ancillas.apply f' in
  check "a second run rewrites nothing" (n2 = 0);
  (* a block named between its readout and the fix-up is not taken *)
  let g = body f in
  let rec touch_after_split = function
    | Seq (a, b) -> Seq (touch_after_split a, touch_after_split b)
    | Stmt (Split (Some { yields = [ y ]; _ })) as s
      when y.lfam = areg_pretty ALogical && y.lkind = Qppm_ast.X ->
        Seq (s, Stmt (Frame [ { y with lkind = Qppm_ast.Z } ]))
    | p -> p
  in
  let touched = { f with gadgets = [ { g with gbody = touch_after_split g.gbody } ] } in
  let _, n3 = Factory_ancillas.apply touched in
  check (Printf.sprintf "a block named after its readout is not taken (%d)" n3) (n3 = 0);
  (* a fix-up that names another logical of its fresh block keeps it *)
  let rec mark = function
    | Seq (a, b) -> Seq (mark a, mark b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, mark b)
    | Guard (s, b) -> Guard (s, mark b)
    | Stmt (PrepState (PSPlus, PFresh bd)) as p ->
        Seq
          ( p,
            Stmt
              (Frame
                 [
                   {
                     (block_factor (areg_pretty ALogical) bd.lo) with
                     logical = Gexpr.Lit 1;
                     lkind = Qppm_ast.X;
                   };
                 ]) )
    | p -> p
  in
  let rec other_logical = function
    | Seq (a, b) -> Seq (other_logical a, other_logical b)
    | Guard (s, b) -> Guard (s, mark b)
    | p -> p
  in
  let other = { f with gadgets = [ { g with gbody = other_logical g.gbody } ] } in
  let _, n4 = Factory_ancillas.apply other in
  check (Printf.sprintf "a fix-up naming logical 1 of its block keeps it (%d)" n4) (n4 = 0);
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
