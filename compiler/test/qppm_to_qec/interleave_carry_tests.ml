(* `interleave-carry` (Interleave_carry): Draper's carry tree as two interleaved sweeps, on CainXu2026's own
   `qclaCarry` and level gadgets.  Checked: the rewrite fires on the stored stage and nowhere else; the tree before
   and after on a state vector (superpositions of operand and G bands, the P workspace back at |0>) for n = 4 .. 9;
   the two levels of each trip on disjoint wires; and the trip count, 2H + 2 against the 4H - 2 levels.
   With `pair-levels`: every trip is one call of a pair gadget, the trees agree with the stored ones on the same
   state vectors, and the second level's ancillas and scratch records are sites the first never names. *)
open Formalrv_compile
open Gexpr
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let stage () =
  Qppm_parse.parse_file
    (Artifact_io.read_file (Test_support.repo "FormalRV/Audit/CainXu2026/CainXu2026.qppm"))

let gadget (f : qppm_file) name = List.find (fun (g : Qppm_ast.gadget) -> g.gname = name) f.gadgets

let rec value env = function
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> value env a + value env b
  | Sub (a, b) -> max 0 (value env a - value env b)
  | Mul (a, b) -> value env a * value env b
  | Div (a, b) ->
      let d = value env b in
      if d = 0 then 0 else value env a / d
  | Mod (a, b) ->
      let d = value env b in
      if d = 0 then value env a else value env a mod d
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
    | App (a, b) ->
        walk env a;
        walk env b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        for k = value env lo to value env hi - 1 do
          walk ((v, k) :: env) b
        done
    | ForRangeDown (v, hi, b) ->
        for k = value env hi - 1 downto 0 do
          walk ((v, k) :: env) b
        done
    | Ite (p, a, b) -> walk env (if holds env p then a else b)
    | Cond (_, b) | CondNot (_, b) -> walk env b
    | Call (n, a, MapId) ->
        let g = gadget f n in
        walk (List.combine g.gparams (List.map (value env) a)) g.gbody
    | MeasP (fs, _) | FrameP fs | FrameC fs ->
        List.iter
          (fun (p : pfactor) ->
            if p.reg = Q then begin
              let q = value env p.qubit in
              all := q :: !all;
              if p.kind = X then xs := q :: !xs
            end)
          fs
    | _ -> ()
  in
  let g = gadget f name in
  walk (List.combine g.gparams (List.map (value env) args)) g.gbody;
  (List.sort_uniq compare !all, List.sort_uniq compare !xs)

(* the two level calls of each trip of the rewritten tree, at n, lg *)
let trips (f : qppm_file) env (body : ast) : (string * gexpr list * (string * int) list) list list =
  let out = ref [] in
  let rec calls env = function
    | App (a, b) -> calls env a @ calls env b
    | Ite (p, a, b) -> calls env (if holds env p then a else b)
    | Call (n, a, _) -> [ (n, a, env) ]
    | _ -> []
  in
  let rec go env = function
    | App (a, b) ->
        go env a;
        go env b
    | ForRange (v, lo, hi, b) ->
        for k = value env lo to value env hi - 1 do
          out := calls ((v, k) :: env) b :: !out
        done
    | ForRangeDown (v, hi, b) ->
        for k = value env hi - 1 downto 0 do
          out := calls ((v, k) :: env) b :: !out
        done
    | p -> ( match calls env p with [] -> () | c -> out := c :: !out)
  in
  go env body;
  ignore f;
  List.rev !out

let run ?(tree = "qclaCarry") seed (f : qppm_file) n lg =
  let st = SV.create seed in
  let qb = 0 and qz = n and qx = (2 * n) + 1 in
  let data = List.init n (fun i -> (Q, qb + i)) @ List.init (n + 1) (fun i -> (Q, qz + i)) in
  let rng = Random.State.make [| seed; n |] in
  let width = List.length data in
  let a = Random.State.int rng (1 lsl width) and b = Random.State.int rng (1 lsl width) in
  SV.insert st data (fun v ->
      if v = a && v = b then Complex.one
      else if v = a then SV.re 0.6
      else if v = b then { Complex.re = 0.; im = 0.8 }
      else Complex.zero);
  SV.run st f [] (Call (tree, [ Lit n; Lit lg; Lit qb; Lit 1; Lit qz; Lit qx ], MapId));
  SV.reduced st data

let () =
  let f = stage () in
  let f', done_ = Interleave_carry.apply f in
  check
    (Printf.sprintf "the stored stage: only qclaCarry is rewritten (%s)" (String.concat ", " done_))
    (done_ = [ "qclaCarry"; "qclaCarryInv" ]);
  List.iter
    (fun tree ->
      let body = (gadget f' tree).gbody in
      List.iter
        (fun n ->
          let lg = int_of_float (Float.log2 (float_of_int n)) in
          if n <= 9 then begin
            let agree =
              List.for_all (fun seed -> SV.close (run ~tree seed f n lg) (run ~tree seed f' n lg)) [ 1; 2; 3 ]
            in
            check (Printf.sprintf "state vector: %s, n = %d, lg = %d, before and after agree" tree n lg) agree
          end;
          let env = [ ("n", n); ("lg", lg); ("qb", 0); ("st", 1); ("qz", n); ("qx", (2 * n) + 1) ] in
          let ts = trips f' env body in
          check
            (Printf.sprintf "%s, n = %d: %d trips, 2H + 2 = %d (the sweeps: 4H - 2 = %d)" tree n
               (List.length ts)
               ((2 * lg) + 2)
               ((4 * lg) - 2))
            (List.length ts = (2 * lg) + 2);
          let ok =
            List.for_all
              (fun t ->
                match t with
                | [ (n1, a1, e1); (n2, a2, e2) ] ->
                    let all1, _ = footprint f e1 n1 a1 and all2, _ = footprint f e2 n2 a2 in
                    List.for_all (fun q -> not (List.mem q all2)) all1
                | _ -> true)
              ts
          in
          check (Printf.sprintf "%s, n = %d: each trip's two levels touch disjoint wires" tree n) ok)
        [ 4; 5; 6; 7; 8; 9; 16; 17 ])
    [ "qclaCarry"; "qclaCarryInv" ];
  (* `pair-levels`: a trip's two levels in one gadget *)
  Optional_passes.pair_levels.cell := true;
  let fp, _ =
    Fun.protect
      ~finally:(fun () -> Optional_passes.pair_levels.cell := false)
      (fun () -> Interleave_carry.apply f)
  in
  let pair_names =
    List.filter_map
      (fun (g : Qppm_ast.gadget) ->
        if String.length g.gname > 7 && String.sub g.gname 0 7 = "ilvPair" then Some g.gname else None)
      fp.gadgets
  in
  check
    (Printf.sprintf "pair-levels: %d pair gadgets, one for G beside P and one for P beside C"
       (List.length pair_names))
    (List.length pair_names = 2);
  (* the anc and m sites of each of the two bodies of a pair gadget, at a point *)
  let sites env (b : ast) =
    let anc = ref [] and rec_ = ref [] in
    let site env (c : csite) = if c.creg = M then rec_ := value env c.cidx :: !rec_ in
    let fac env (p : pfactor) =
      if p.reg = Anc then anc := value env p.qubit :: !anc;
      Option.iter (site env) p.sel
    in
    let rec walk env = function
      | Nop -> ()
      | App (a, b) ->
          walk env a;
          walk env b
      | ForRange (v, lo, hi, b) ->
          for k = value env lo to value env hi - 1 do
            walk ((v, k) :: env) b
          done
      | Ite (p, a, b) -> walk env (if holds env p then a else b)
      | Cond (c, b) | CondNot (c, b) ->
          site env c;
          walk env b
      | MeasP (fs, c) ->
          List.iter (fac env) fs;
          site env c
      | PrepMagic (sp, d) ->
          let w = match sp with CczState -> 3 | AutoCczState -> 8 | _ -> 1 in
          for i = 0 to w - 1 do
            anc := (value env d + i) :: !anc
          done
      | FrameP fs | FrameC fs -> List.iter (fac env) fs
      | _ -> failwith "interleave_carry test: a statement of a pair gadget it does not read"
    in
    walk env b;
    (List.sort_uniq compare !anc, List.sort_uniq compare !rec_)
  in
  List.iter
    (fun tree ->
      let body = (gadget fp tree).gbody in
      List.iter
        (fun n ->
          let lg = int_of_float (Float.log2 (float_of_int n)) in
          if n <= 9 then begin
            let agree =
              List.for_all (fun seed -> SV.close (run ~tree seed f n lg) (run ~tree seed fp n lg)) [ 1; 2; 3 ]
            in
            check
              (Printf.sprintf "pair-levels, state vector: %s, n = %d, lg = %d, before and after agree" tree n
                 lg)
              agree
          end;
          let env = [ ("n", n); ("lg", lg); ("qb", 0); ("st", 1); ("qz", n); ("qx", (2 * n) + 1) ] in
          let ts = trips fp env body in
          let paired = List.filter (function [ (nm, _, _) ] -> List.mem nm pair_names | _ -> false) ts in
          check
            (Printf.sprintf
               "pair-levels, %s, n = %d: every trip is one call, %d of %d a pair gadget (2 (H - 2) = %d)" tree
               n (List.length paired) (List.length ts)
               (2 * max 0 (lg - 2)))
            (List.for_all (fun t -> List.length t = 1) ts && List.length paired = 2 * max 0 (lg - 2));
          let apart =
            List.for_all
              (function
                | [ (nm, args, e) ] when List.mem nm pair_names -> (
                    let g = gadget fp nm in
                    let env = List.combine g.gparams (List.map (value e) args) in
                    match g.gbody with
                    | App (x, y) ->
                        let a1, m1 = sites env x and a2, m2 = sites env y in
                        List.for_all (fun q -> not (List.mem q a2)) a1
                        && List.for_all (fun q -> not (List.mem q m2)) m1
                    | _ -> false)
                | _ -> true)
              ts
          in
          check
            (Printf.sprintf
               "pair-levels, %s, n = %d: the two bodies of a pair name different ancillas and scratch records"
               tree n)
            apart)
        [ 4; 5; 6; 7; 8; 9; 16; 17 ])
    [ "qclaCarry"; "qclaCarryInv" ];
  (* a gadget with the sweeps in another order is left alone *)
  let g = gadget f "qclaCarry" in
  let swapped = match g.gbody with App (a, App (b, rest)) -> App (b, App (a, rest)) | b -> b in
  let f2 =
    {
      f with
      gadgets =
        List.map
          (fun (h : Qppm_ast.gadget) -> if h.gname = "qclaCarry" then { h with gbody = swapped } else h)
          f.gadgets;
    }
  in
  check "sweeps in another order: left alone" (not (List.mem "qclaCarry" (snd (Interleave_carry.apply f2))));
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
