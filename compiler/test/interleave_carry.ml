(* `interleave-carry` (Interleave_carry): Draper's carry tree as two interleaved sweeps, on CainXu2026's own
   `qclaCarry` and level gadgets.  Checked: the rewrite fires on the stored stage and nowhere else; the tree before
   and after on a state vector (superpositions of operand and G bands, the P workspace back at |0>) for n = 4 .. 9;
   the two levels of each trip on disjoint wires; and the trip count, 2H + 2 against the 4H - 2 levels. *)
open Formalrv_compile
open Gexpr
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let stage () = Qppm_parse.parse_file (Artifact_io.read_file (SV.repo_path "FormalRV/Audit/CainXu2026/CainXu2026.qppm"))

let gadget (f : qppm_file) name = List.find (fun (g : Qppm_ast.gadget) -> g.gname = name) f.gadgets

let rec value env = function
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> value env a + value env b
  | Sub (a, b) -> max 0 (value env a - value env b)
  | Mul (a, b) -> value env a * value env b
  | Div (a, b) -> let d = value env b in if d = 0 then 0 else value env a / d
  | Mod (a, b) -> let d = value env b in if d = 0 then value env a else value env a mod d
  | Pow (a, b) -> int_of_float (float_of_int (value env a) ** float_of_int (value env b))
  | _ -> failwith "interleave_carry test: an expression it does not read"

let holds env = function
  | PIsZero x -> value env x = 0
  | PNonzero x -> value env x <> 0
  | PTestBit (x, k) -> value env x land (1 lsl value env k) <> 0

(* the data wires a call touches, and those it touches in X (a Toffoli's target) *)
let footprint (f : qppm_file) env (name : string) (args : gexpr list) : int list * int list =
  let all = ref [] and xs = ref [] in
  let rec walk env = function
    | Nop -> ()
    | App (a, b) -> walk env a; walk env b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> for k = value env lo to value env hi - 1 do walk ((v, k) :: env) b done
    | ForRangeDown (v, hi, b) -> for k = value env hi - 1 downto 0 do walk ((v, k) :: env) b done
    | Ite (p, a, b) -> walk env (if holds env p then a else b)
    | Cond (_, b) | CondNot (_, b) -> walk env b
    | Call (n, a, MapId) -> let g = gadget f n in walk (List.combine g.gparams (List.map (value env) a)) g.gbody
    | MeasP (fs, _) | FrameP fs | FrameC fs ->
        List.iter (fun (p : pfactor) -> if p.reg = Q then begin
            let q = value env p.qubit in
            all := q :: !all; if p.kind = X then xs := q :: !xs end) fs
    | _ -> () in
  let g = gadget f name in
  walk (List.combine g.gparams (List.map (value env) args)) g.gbody;
  (List.sort_uniq compare !all, List.sort_uniq compare !xs)

(* the two level calls of each trip of the rewritten tree, at n, lg *)
let trips (f : qppm_file) env (body : ast) : ((string * gexpr list * (string * int) list) list) list =
  let out = ref [] in
  let rec calls env = function
    | App (a, b) -> calls env a @ calls env b
    | Ite (p, a, b) -> calls env (if holds env p then a else b)
    | Call (n, a, _) -> [ (n, a, env) ]
    | _ -> [] in
  let rec go env = function
    | App (a, b) -> go env a; go env b
    | ForRange (v, lo, hi, b) -> for k = value env lo to value env hi - 1 do out := calls ((v, k) :: env) b :: !out done
    | ForRangeDown (v, hi, b) -> for k = value env hi - 1 downto 0 do out := calls ((v, k) :: env) b :: !out done
    | p -> (match calls env p with [] -> () | c -> out := c :: !out) in
  go env body; ignore f; List.rev !out

let run ?(tree = "qclaCarry") seed (f : qppm_file) n lg =
  let st = SV.create seed in
  let qb = 0 and qz = n and qx = 2 * n + 1 in
  let data = List.init n (fun i -> (Q, qb + i)) @ List.init (n + 1) (fun i -> (Q, qz + i)) in
  let rng = Random.State.make [| seed; n |] in
  let width = List.length data in
  let a = Random.State.int rng (1 lsl width) and b = Random.State.int rng (1 lsl width) in
  SV.insert st data (fun v -> if v = a && v = b then Complex.one else if v = a then SV.re 0.6
                       else if v = b then { Complex.re = 0.; im = 0.8 } else Complex.zero);
  SV.run st f [] (Call (tree, [ Lit n; Lit lg; Lit qb; Lit 1; Lit qz; Lit qx ], MapId));
  SV.reduced st data

let () =
  let f = stage () in
  let f', done_ = Interleave_carry.apply f in
  check (Printf.sprintf "the stored stage: only qclaCarry is rewritten (%s)" (String.concat ", " done_)) (done_ = [ "qclaCarry"; "qclaCarryInv" ]);
  List.iter (fun tree -> let body = (gadget f' tree).gbody in List.iter (fun n ->
      let lg = int_of_float (Float.log2 (float_of_int n)) in
      if n <= 9 then begin
        let agree = List.for_all (fun seed -> SV.close (run ~tree seed f n lg) (run ~tree seed f' n lg)) [ 1; 2; 3 ] in
        check (Printf.sprintf "state vector: %s, n = %d, lg = %d, before and after agree" tree n lg) agree end;
      let env = [ ("n", n); ("lg", lg); ("qb", 0); ("st", 1); ("qz", n); ("qx", 2 * n + 1) ] in
      let ts = trips f' env body in
      check (Printf.sprintf "%s, n = %d: %d trips, 2H + 2 = %d (the sweeps: 4H - 2 = %d)" tree n (List.length ts) (2 * lg + 2) (4 * lg - 2))
        (List.length ts = (2 * lg) + 2);
      let ok = List.for_all (fun t -> match t with
          | [ (n1, a1, e1); (n2, a2, e2) ] ->
              let all1, _ = footprint f e1 n1 a1 and all2, _ = footprint f e2 n2 a2 in
              List.for_all (fun q -> not (List.mem q all2)) all1
          | _ -> true) ts in
      check (Printf.sprintf "%s, n = %d: each trip's two levels touch disjoint wires" tree n) ok)
    [ 4; 5; 6; 7; 8; 9; 16; 17 ]) [ "qclaCarry"; "qclaCarryInv" ];
  (* a gadget with the sweeps in another order is left alone *)
  let g = gadget f "qclaCarry" in
  let swapped = match g.gbody with
    | App (a, App (b, rest)) -> App (b, App (a, rest))
    | b -> b in
  let f2 = { f with gadgets = List.map (fun (h : Qppm_ast.gadget) -> if h.gname = "qclaCarry" then { h with gbody = swapped } else h) f.gadgets } in
  check "sweeps in another order: left alone" (not (List.mem "qclaCarry" (snd (Interleave_carry.apply f2))));
  if !fails > 0 then (Printf.printf "%d checks failed\n" !fails; exit 1)
