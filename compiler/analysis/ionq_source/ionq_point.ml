(* The `requires` of the source at a parameter point. *)

open Ionq_fields
open Ionq_inplace
open Ionq_statistics

(* 7. The top specification's `requires`, every conjunct, at the paper's parameters (or at the
   record's parameters `g` of another point, named by `point`): secp256k1's
   field and group order, windows of 16 bits after a first lookup of 18, 28 point additions, the
   record budgets at the least values the clause admits, and the outcome clause's bound at the
   paper's mean over the masks, 553/1000. A clause that the reader cannot read is a failure. *)
(* The program's scalars at a point: windows of 16 bits after a first lookup of 18 and 28 point
   additions, the record budgets at the least values the top `requires` admits, the group order and
   the outcome clause's bound. *)
let point_env f g =
  let n = f.n and w = 16 and w0 = 18 and windows = 28 in
  let b_rec = n + 1 + (3 * g.ng * (n + 2 + g.tr))
  and b_rpl = 3 * g.ng * (n + (2 * f.kap) + f.del + f.tau - 2) in
  let b_sq = 3 * n * n in
  let b_aff =
    (3 * (1 lsl w))
    + (7 * (n + (3 * f.kap) + f.del))
    + (4 * b_rec) + (2 * b_rpl) + b_sq + (5 * n)
    + (((1 lsl (w - 1)) + 1) * w)
  in
  let dim = (3 * n) + 10 + (2 * g.m) + (2 * w0) + (1 lsl w0) + (windows * b_aff) + w0 + (windows * w) in
  [
    ("nb", z n);
    ("cc", f.c);
    ("kappa", z f.kap);
    ("delta", z f.del);
    ("rho", z f.rho);
    ("tauz", z f.tau);
    ("gwid", z f.gw);
    ("hwid", z f.hw);
    ("gPad", z g.pad);
    ("gTr", z g.tr);
    ("gM", z g.m);
    ("gG", z g.ng);
    ("gFix", z g.nfix);
    ("wWin", z w);
    ("w0", z w0);
    ("nWin", z windows);
    ("bSq", z b_sq);
    ("bRec", z b_rec);
    ("bRpl", z b_rpl);
    ("bAff", z b_aff);
    ("dim", z dim);
    ("ordR", Z.of_string "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");
    ("dlog", z 1);
    ("pGoodNum", z 553);
    ("pGoodDen", z 1000);
  ]
  @ List.concat
      (List.mapi (fun i (d, e) -> [ (Printf.sprintf "tcD%d" i, z d); (Printf.sprintf "tcE%d" i, z e) ]) f.tc)

(* The declared parameters of IonQ.qppm a compile of the stages is specialised at, in the order
   of the instance files (`dim` and `ordR` are read by the top `requires` only). *)
let point_parameters =
  [
    "nb";
    "cc";
    "kappa";
    "delta";
    "rho";
    "tauz";
    "tcD0";
    "tcD1";
    "tcD2";
    "tcD3";
    "tcD4";
    "tcE0";
    "tcE1";
    "tcE2";
    "tcE3";
    "tcE4";
    "gwid";
    "hwid";
    "gPad";
    "gTr";
    "gM";
    "gG";
    "gFix";
    "wWin";
    "w0";
    "nWin";
    "bSq";
    "bRec";
    "bRpl";
    "bAff";
    "dlog";
    "pGoodNum";
    "pGoodDen";
  ]

(* `--point-inputs [TABLES]`: the point as `NAME=VALUE` lines, then the rotation tables `tSynth`,
   `synthAnc` and `synthBits` of tables (an instance file of another audit, Gidney2025's), each
   padded with zeros to the readout's largest depth, `nb + 1`: the certified tables are zero beyond
   depth 32. `--spec-args`: the same scalars as `--specialize NAME=VALUE` arguments. *)
let point_inputs ?tables f g =
  let env = point_env f g in
  List.iter (fun p -> Printf.printf "%s=%s\n" p (Z.to_string (List.assoc p env))) point_parameters;
  Option.iter
    (fun path ->
      let lines = String.split_on_char '\n' (Formalrv_compile.Artifact_io.read_file path) in
      List.iter
        (fun name ->
          let prefix = name ^ "=[" in
          match List.find_opt (String.starts_with ~prefix) lines with
          | None -> failwith ("ionq source: no table `" ^ name ^ "` in " ^ path)
          | Some line ->
              let body =
                String.sub line (String.length prefix) (String.length line - String.length prefix - 1)
              in
              let given = String.split_on_char ',' body in
              let size = max (List.length given) (f.n + 2) in
              let all = given @ List.init (size - List.length given) (fun _ -> "0") in
              Printf.printf "%s=[%s]\n" name (String.concat "," all))
        [ "tSynth"; "synthAnc"; "synthBits" ])
    tables

let spec_args f g =
  let env = point_env f g in
  print_endline
    (String.concat " "
       (List.map
          (fun p -> Printf.sprintf "--specialize %s=%s" p (Z.to_string (List.assoc p env)))
          point_parameters))

let top_requires ?(point = "the paper's point") f g =
  let open Formalrv_compile in
  let text = Artifact_io.read_file (find_source (Sys.getcwd ())) in
  let after marker t =
    let n = String.length marker in
    let rec go i =
      if i + n > String.length t then failwith ("ionq source: no `" ^ marker ^ "` in the source")
      else if String.sub t i n = marker then String.sub t (i + n) (String.length t - i - n)
      else go (i + 1)
    in
    go 0
  in
  let before marker t =
    let n = String.length marker in
    let rec go i =
      if i + n > String.length t then failwith ("ionq source: no `" ^ marker ^ "` in the source")
      else if String.sub t i n = marker then String.sub t 0 i
      else go (i + 1)
    in
    go 0
  in
  let clause_text = before "\n  assumes" (after "requires" (after "spec ionq:" text)) in
  let clauses =
    Requires.parse_with
      ~on_drop:(fun c -> failwith ("ionq source: the top requires has a conjunct the reader drops: " ^ c))
      [] clause_text
  in
  require "the square-subtract's records fit the budget the clause asks for" (sq_records f <= 3 * f.n * f.n);
  let env0 = point_env f g in
  let rec value env (e : Gexpr.expr) : Z.t =
    match e with
    | Gexpr.Lit k -> z k
    | Gexpr.Var v -> (
        match List.assoc_opt v env with
        | Some x -> x
        | None -> failwith ("ionq source: the top requires reads `" ^ v ^ "`, which has no value at the point")
        )
    | Gexpr.Add (a, b) -> Z.add (value env a) (value env b)
    | Gexpr.Sub (a, b) ->
        let d = Z.sub (value env a) (value env b) in
        if Z.sign d < 0 then Z.zero else d
    | Gexpr.Mul (a, b) -> Z.mul (value env a) (value env b)
    | Gexpr.Div (a, b) ->
        let d = value env b in
        if Z.sign d = 0 then Z.zero else Z.fdiv (value env a) d
    | Gexpr.Mod (a, b) ->
        let d = value env b in
        if Z.sign d = 0 then value env a else Z.erem (value env a) d
    | Gexpr.Pow (a, b) -> Z.pow (value env a) (Z.to_int (value env b))
    | Gexpr.IfLt (x, y, a, b) -> if Z.lt (value env x) (value env y) then value env a else value env b
    | _ -> failwith "ionq source: the top requires has an expression the check does not evaluate"
  in
  let holds env (a : Requires.atom) =
    let l = value env a.Requires.lhs and r = value env a.Requires.rhs in
    match a.Requires.rel with
    | Requires.Lt -> Z.lt l r
    | Requires.Le -> Z.leq l r
    | Requires.Ne -> not (Z.equal l r)
    | Requires.Eq -> Z.equal l r
  in
  let rec clause env (qs : (string * Gexpr.idx) list) (c : Requires.clause) =
    match qs with
    | [] -> (not (List.for_all (holds env) c.Requires.premise)) || List.exists (holds env) c.Requires.disj
    | (v, bound) :: rest ->
        let b = Z.to_int (value env bound) in
        let rec all i = i >= b || (clause ((v, z i) :: env) rest c && all (i + 1)) in
        all 0
  in
  List.iter
    (fun (c : Requires.clause) ->
      require
        ("the top requires at " ^ point ^ ": " ^ Requires.clause_text c)
        (clause env0 c.Requires.qvars c))
    clauses;
  Printf.printf
    "ionq source: the top requires holds at %s: %d clauses, %d logical qubits, %d wires and records\n" point
    (List.length clauses)
    ((3 * f.n) + 10 + (2 * g.m) + (2 * 18))
    (Z.to_int (List.assoc "dim" env0))

(* The Lean predicates are sufficient: on the fields 2^10 - 3 and 2^20 - 3 every sampled pair on
   which DivOk or MulOk holds is computed exactly by the integer models of the replays. *)
let gcd_predicates () =
  List.iter
    (fun (f, g, runs) ->
      let p = prime f and gp = gpar f g in
      let held = ref 0 in
      for _ = 1 to runs do
        let u = Z.succ (random_below (Z.pred p)) and v = random_below p in
        List.iter
          (fun mul ->
            let r, e, sg = if mul then Ionq_gcd_pred.mul_ok gp u v else Ionq_gcd_pred.div_ok gp u v in
            if r && e && sg then begin
              incr held;
              let pairs, good = model_record f g u in
              require "a record meeting the Lean predicate is good" good;
              let res, a_left, ok = if mul then model_mul f g pairs v else model_div f g pairs v in
              let want = if mul then Z.rem (Z.mul v u) p else Z.rem (Z.mul v (Z.invert u p)) p in
              require
                (Printf.sprintf "%s meeting the Lean predicate is exact (u=%s v=%s)"
                   (if mul then "multiplication" else "division")
                   (Z.to_string u) (Z.to_string v))
                (Z.sign a_left = 0 && Z.equal res want && ok)
            end)
          [ false; true ]
      done;
      require "the Lean predicates hold on some sampled pairs" (!held > 0))
    [ (small, gcd_small, 400); (mid, gcd_mid, 400) ];
  Printf.printf "ionq source: the Lean GCD predicates are sufficient on the sampled small pairs\n%!"
