(* Bounded closed-source Kraus-column regression engine, shared by lookup and
   Jones tests. It retains complex phases and unnormalised measurement branches.
   This is a finite numerical regression, not an arbitrary-width proof. *)
open Formalrv_compile
open Prog

let branch ~qubits ~input ~outcome circuit =
  if qubits < 0 || qubits > 20 || input < 0 || input >= 1 lsl qubits then
    invalid_arg "source branch: finite-state bound";
  let state = Array.make (1 lsl qubits) Complex.zero in
  state.(input) <- Complex.one;
  let records = Hashtbl.create 16 and measured = ref 0 in
  let bit x k = (x lsr k) land 1 in
  let eval e = if closed_e e then eval0 e else invalid_arg "source branch: open expression" in
  let wire e =
    let q = eval e in
    if q < 0 || q >= qubits then invalid_arg "source branch: wire outside allocation";
    q
  in
  let distinct qs =
    if List.length (List.sort_uniq compare qs) <> List.length qs then
      invalid_arg "source branch: aliased gate operands"
  in
  let swap q pred =
    for x = 0 to Array.length state - 1 do
      if bit x q = 0 && pred x then begin
        let y = x lor (1 lsl q) in
        let a = state.(x) in
        state.(x) <- state.(y);
        state.(y) <- a
      end
    done
  in
  let phase q k control =
    let angle = -.Float.pi /. (2. ** float k) in
    let z = { Complex.re = cos angle; im = sin angle } in
    Array.iteri (fun x a -> if bit x q = 1 && control x then state.(x) <- Complex.mul z a) state
  in
  let rec run = function
    | CSkip -> ()
    | CSeq (a, b) ->
        run a;
        run b
    | CX_ q -> swap (wire q) (fun _ -> true)
    | CCXg (a, q) ->
        let a = wire a and q = wire q in
        distinct [ a; q ];
        swap q (fun x -> bit x a = 1)
    | CCCX (a, b, q) ->
        let a = wire a and b = wire b and q = wire q in
        distinct [ a; b; q ];
        swap q (fun x -> bit x a = 1 && bit x b = 1)
    | CRz (q, k) -> phase (wire q) (eval k) (fun _ -> true)
    | CCtrl (a, CRz (q, k)) ->
        let a = wire a and q = wire q in
        distinct [ a; q ];
        phase q (eval k) (fun x -> bit x a = 1)
    | CH q ->
        let q = wire q in
        let scale z = Complex.mul { Complex.re = sqrt 0.5; im = 0. } z in
        for x = 0 to Array.length state - 1 do
          if bit x q = 0 then begin
            let y = x lor (1 lsl q) in
            let a = state.(x) and b = state.(y) in
            state.(x) <- scale (Complex.add a b);
            state.(y) <- scale (Complex.sub a b)
          end
        done
    | CMeasure (q, r) ->
        let q = wire q and r = eval r in
        if Hashtbl.mem records r then invalid_arg "source branch: repeated record write";
        if !measured >= Sys.int_size - 2 then invalid_arg "source branch: too many outcomes";
        let value = bit outcome !measured in
        incr measured;
        Hashtbl.add records r value;
        Array.iteri (fun x _ -> if bit x q <> value then state.(x) <- Complex.zero) state
    | CCif (r, b) -> (
        match Hashtbl.find_opt records (eval r) with
        | Some 1 -> run b
        | Some 0 -> ()
        | _ -> invalid_arg "source branch: guard without a prior measurement")
    | _ -> invalid_arg "source branch: unsupported open/control/call constructor"
  in
  run circuit;
  state

let agrees state expected scale =
  Array.for_all Fun.id
    (Array.mapi
       (fun i a -> Complex.norm (Complex.sub a (if i = expected then scale else Complex.zero)) < 1e-10)
       state)

(* Source_events has already expanded the loop/call structure. Its coarse Rz
   event omits the angle, so that event is refused instead of guessed. *)
let of_events events =
  let lit n = Gexpr.Lit n in
  let one (e : Prog_events.event) =
    let gate =
      match (e.gate, e.quantum, e.writes) with
      | "X", [| q |], [||] -> CX_ (lit q)
      | "H", [| q |], [||] -> CH (lit q)
      | "CX", [| a; q |], [||] -> CCXg (lit a, lit q)
      | "CCX", [| a; b; q |], [||] -> CCCX (lit a, lit b, lit q)
      | "CZ", [| a; b |], [||] -> CCtrl (lit a, CRz (lit b, lit 0))
      | "M", [| q |], [| r |] -> CMeasure (lit q, lit r)
      | _ -> invalid_arg "source branch: unsupported event or omitted rotation angle"
    in
    Array.fold_right (fun r b -> CCif (lit r, b)) e.reads gate
  in
  Array.fold_right (fun e b -> CSeq (one e, b)) events CSkip
