(* `parallel-copies` (.qppm -> .qppm, optional): the copies of one decoder level run together, so a level costs one
   CNOT and not one per copy (CX26 F05, the log-depth lookup its paper prices through the adder).

     for k: for j: for i: CX(q[source(k, j, i)], q[target(k, j, i)])

   A level of a unary decoder copies disjoint wires: every trip of the inner loops touches its own.  The pass
   checks that on sample sizes and renames the loop binders so the System stage's scheduler may start their trips
   together (`Expand_checks.trips_independent`, prefix `partrip_`).  The check is on samples and the hint is unproved;
   as with every scheduling hint, the VM decides each overlap, so a wrong one is a refused listing and not a wrong
   figure.  A trip holding a factory state stays serial: that is the factories' budget to decide.
   Test: compiler/test/qppm_to_qec/phase_tables.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.parallel_copies.cell)
let prefix = "partrip_"
let mentions = Grid_layers.mentions

let rec eval env = function
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> eval env a + eval env b
  | Sub (a, b) -> max 0 (eval env a - eval env b)
  | Mul (a, b) -> eval env a * eval env b
  | Div (a, b) ->
      let d = eval env b in
      if d = 0 then 0 else eval env a / d
  | Mod (a, b) ->
      let d = eval env b in
      if d = 0 then eval env a else eval env a mod d
  | Pow (a, b) -> int_of_float (float_of_int (eval env a) ** float_of_int (eval env b))
  | IfLt (a, b, c, d) -> eval env (if eval env a < eval env b then c else d)
  | _ -> raise Not_found

(* The data wires a body touches, or None when it holds a factory state or anything but a CNOT's rotations. *)
let rec wires (p : ast) : gexpr list option =
  let join a b = match (a, b) with Some x, Some y -> Some (x @ y) | _ -> None in
  match p with
  | Nop -> Some []
  | App (a, b) -> join (wires a) (wires b)
  | Cond (_, b) -> wires b
  | MeasP (fs, _) | FrameP fs ->
      Some (List.filter_map (fun (f : pfactor) -> if f.reg = Q then Some f.qubit else None) fs)
  | PrepMagic (YPlus, _) -> Some []
  | _ -> None

(* The formals that size things stay small; those that place things are far apart. *)
let sample (g : gadget) (size : int) =
  let exprs = ref [] in
  let rec sizes = function
    | App (a, b) ->
        sizes a;
        sizes b
    | ForRange (_, lo, hi, b) ->
        exprs := lo :: hi :: !exprs;
        sizes b
    | _ -> ()
  in
  sizes g.gbody;
  let rec exponents = function
    | Pow (_, e) -> [ e ]
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> exponents a @ exponents b
    | _ -> []
  in
  let all = ref [] in
  let rec qubits = function
    | App (a, b) | Ite (_, a, b) ->
        qubits a;
        qubits b
    | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | CondNot (_, b)
      ->
        qubits b
    | MeasP (fs, _) | FrameP fs ->
        List.iter (fun (f : pfactor) -> if f.reg = Q then all := f.qubit :: !all) fs
    | _ -> ()
  in
  qubits g.gbody;
  List.mapi
    (fun i f ->
      let sized =
        List.exists (mentions f) !exprs || List.exists (fun e -> List.exists (mentions f) (exponents e)) !all
      in
      (f, if sized then size else 100000 * (i + 1)))
    g.gparams

(* Every trip of the inner loops touching its own wires, at every sample of the outer binders and sizes. *)
let disjoint (g : gadget) outer inner body =
  match wires body with
  | None | Some [] -> false
  | Some qs -> (
      let inner_env env =
        List.fold_left
          (fun envs (v, lo, hi) ->
            List.concat_map
              (fun e ->
                let a = eval e lo and b = eval e hi in
                List.init (max 0 (b - a)) (fun t -> (v, a + t) :: e))
              envs)
          [ env ] inner
      in
      let outer_env env =
        List.fold_left
          (fun envs (v, lo, hi) ->
            List.concat_map
              (fun e ->
                let a = eval e lo and b = eval e hi in
                List.init (max 0 (b - a)) (fun t -> (v, a + t) :: e))
              envs)
          [ env ] outer
      in
      try
        List.for_all
          (fun size ->
            List.for_all
              (fun env ->
                let seen = Hashtbl.create 64 in
                List.for_all
                  (fun e ->
                    let here = List.sort_uniq compare (List.map (eval e) qs) in
                    List.for_all
                      (fun w ->
                        if Hashtbl.mem seen w then false
                        else (
                          Hashtbl.replace seen w ();
                          true))
                      here)
                  (inner_env env))
              (outer_env (sample g size)))
          [ 2; 3; 4; 5 ]
      with Not_found -> false)

let count = ref 0

let renamed v body =
  let v' = prefix ^ v in
  (v', map_exprs (Stream_accesses.subst_g [ (v, Var v') ]) body)

(* A nest's innermost loops, from the last level the trips of which are disjoint. *)
let rewrite_nest (g : gadget) (p : ast) : ast =
  let rec peel outer = function
    | ForRange (v, lo, hi, (ForRange _ as next)) -> peel ((v, lo, hi) :: outer) next
    | ForRange (v, lo, hi, body) -> Some (List.rev outer, (v, lo, hi), body)
    | _ -> None
  in
  match peel [] p with
  | None -> p
  | Some (outer, last, body) ->
      let rec widest taken = function
        | [] -> taken
        | l :: rest ->
            if disjoint g (List.rev rest) (l :: taken) body then widest (l :: taken) rest else taken
      in
      if not (disjoint g outer [ last ] body) then p
      else begin
        let inner = widest [ last ] (List.rev outer) in
        incr count;
        let keep = List.filter (fun x -> not (List.memq x inner)) outer in
        let body', names =
          List.fold_left
            (fun (b, acc) (v, _, _) ->
              let v', b' = renamed v b in
              (b', (v, v') :: acc))
            (body, []) inner
        in
        let rename e = Stream_accesses.subst_g (List.map (fun (v, v') -> (v, Var v')) names) e in
        let loop =
          List.fold_right
            (fun (v, lo, hi) b -> ForRange (List.assoc v names, rename lo, rename hi, b))
            inner body'
        in
        List.fold_right (fun (v, lo, hi) b -> ForRange (v, lo, hi, b)) keep loop
      end

let apply (f : qppm_file) : qppm_file * int =
  count := 0;
  let gadgets =
    List.map
      (fun (g : gadget) ->
        {
          g with
          gbody =
            seq_all
              (List.map
                 (function
                   | ForRange _ as nest -> ( try rewrite_nest g nest with Not_found -> nest) | x -> x)
                 (Phase_grid.list_of g.gbody));
        })
      f.gadgets
  in
  ({ f with gadgets }, !count)
