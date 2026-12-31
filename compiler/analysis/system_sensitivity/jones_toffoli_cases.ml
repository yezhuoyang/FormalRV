open Formalrv_compile
open Gexpr
open Prog

let require label ok = if not ok then failwith ("Jones four-T: " ^ label)
let gates = Jones_toffoli.body ~a:(Lit 0) ~b:(Lit 1) ~target:(Lit 2) ~scratch:(Lit 3) ~record:(Lit 0)

let rec drop_correction = function
  | CCif (_, CCtrl _) -> CSkip
  | CSeq (a, b) -> CSeq (drop_correction a, drop_correction b)
  | c -> c

let () =
  (* Every Kraus column on all three data qubits, in both outcomes, has the
     same scalar. This checks coherence, not just computational probabilities. *)
  let scale = { Complex.re = sqrt 0.5; im = 0. } in
  for outcome = 0 to 1 do
    for input = 0 to 7 do
      let expected = if input land 3 = 3 then input lxor 4 else input in
      require
        (Printf.sprintf "coherent column %d/%d and scratch reset" outcome input)
        (Source_branch.agrees (Source_branch.branch ~qubits:4 ~input ~outcome gates) expected scale)
    done
  done;
  require "missing outcome correction rejected"
    (not
       (Source_branch.agrees
          (Source_branch.branch ~qubits:4 ~input:3 ~outcome:1 (drop_correction gates))
          7 scale));
  let counts = Ppmc.fold_counts (Ppmc.counts_with [] (Passes.to_ppm gates)) in
  require "exactly four magic T states" (fold_e counts.magic_t = Lit 4);
  let first =
    Jones_toffoli.reset_body ~scratch:(Lit 3) ~reset:(Lit 4) ~record:(Lit 5) ~a:(Lit 0) ~b:(Lit 1)
      ~target:(Lit 2)
  in
  let second =
    Jones_toffoli.reset_body ~scratch:(Lit 3) ~reset:(Lit 6) ~record:(Lit 7) ~a:(Lit 0) ~b:(Lit 1)
      ~target:(Lit 2)
  in
  for input = 0 to 15 do
    for outcome = 0 to 15 do
      let allowed = outcome land 1 = input lsr 3 && outcome land 4 = 0 in
      let expected_scale = { Complex.re = (if allowed then 0.5 else 0.); im = 0. } in
      require "reset plus two Toffolis compose on every branch"
        (Source_branch.agrees
           (Source_branch.branch ~qubits:4 ~input ~outcome (CSeq (first, second)))
           (input land 7) expected_scale)
    done
  done;
  let helper, foot = Jones_toffoli.helper () in
  let open Qppm_ast in
  let counts = Ppmc.fold_counts (Ppmc.counts_with [] helper.gbody) in
  require "scoped helper uses four T states" (fold_e counts.magic_t = Lit 4);
  let data = [ Var "jA"; Var "jB"; Var "jTarget" ] in
  let check_factor (f : pfactor) =
    require "private scratch does not escape as data"
      (match f.reg with
      | Q -> List.mem f.qubit data
      | Anc -> closed_e f.qubit && eval0 f.qubit >= 0 && eval0 f.qubit < eval0 foot.anc)
  in
  let check_record (s : csite) =
    require "all helper records are private M slots"
      (s.creg = M && closed_e s.cidx && eval0 s.cidx >= 0 && eval0 s.cidx < eval0 foot.recd)
  in
  let writes = Hashtbl.create 128 in
  let rec check = function
    | App (a, b) ->
        check a;
        check b
    | Cond (s, b) | CondNot (s, b) ->
        check_record s;
        require "every guard follows its measurement" (Hashtbl.mem writes (eval0 s.cidx));
        check b
    | MeasP (fs, s) ->
        List.iter check_factor fs;
        check_record s;
        require "no repeated helper record" (not (Hashtbl.mem writes (eval0 s.cidx)));
        Hashtbl.add writes (eval0 s.cidx) ()
    | FrameP fs | FrameC fs -> List.iter check_factor fs
    | PrepMagic (_, q) ->
        require "preparation inside helper allocation" (closed_e q && eval0 q >= 0 && eval0 q < eval0 foot.anc)
    | Nop -> ()
    | _ -> failwith "unexpected helper constructor"
  in
  check helper.gbody;
  require "scratch has explicit stabilizer preparation"
    (match helper.gbody with App (PrepMagic (YPlus, Lit 0), _) -> true | _ -> false);
  let source =
    Prog.parse_file
      "program example[q: 3, c: 1]:\n  CCX(0, 1, 2)\n  measure 2 -> c[0]\n  when c[0]:\n    X(0)\n"
    |> Progc.elaborate
  in
  let p = List.hd source.fprograms in
  let replaced = Jones_toffoli.calls p.pbody in
  let gs = [ Progc.{ qname = helper.gname; qparams = helper.gparams; qbody = helper.gbody } ] in
  let text = Progc.assemble source [] gs (Passes.to_ppm replaced) p.pqubits p.precords p.pname in
  let parsed = Qppm_parse.parse_file text in
  require "source quantum width unchanged" (parsed.prog_qubits = Some (Lit 3));
  require "source record extent unchanged" (parsed.prog_bits = Some (Lit 4));
  require "program retains helper call rather than inlining"
    (Qppm_call_scope.Names.mem helper.gname (Qppm_call_scope.callees (Option.get parsed.prog_body)));
  Printf.printf
    "Jones four-T: 16 coherent columns, 256 reset/composition branches, scoped 4-T helper, private \
     allocation and negative control pass.\n\
     %!"
