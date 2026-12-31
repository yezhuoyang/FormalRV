(* Runs a `.sysprog` program on a state vector.  Gates, preparations, measurements, frames and records are those of
   the listing; a magic-state request delivers the ideal state on one-qubit blocks.  Routing, decoding and clocks have
   no quantum action.  A qubit is named by its register and index (`data:3`); the caller may add qubits of its own
   (`reference:0`) that no instruction touches. *)
open Formalrv_compile
open Gexpr
open Sys_ast
open Sys_census
module C = Complex

let fail fmt = Printf.ksprintf failwith fmt
let re x = { C.re = x; im = 0. }
let scale r z = { C.re = r *. z.C.re; im = r *. z.C.im }
let near = 1e-9

(* Complex vectors, unboxed. *)
module V = struct
  type t = { re : float array; im : float array }

  let length v = Array.length v.re
  let get v j = { C.re = v.re.(j); im = v.im.(j) }

  let set v j (z : C.t) =
    v.re.(j) <- z.re;
    v.im.(j) <- z.im

  let zero n = { re = Array.make n 0.; im = Array.make n 0. }

  let init n f =
    let v = zero n in
    for j = 0 to n - 1 do
      set v j (f j)
    done;
    v

  let copy v = { re = Array.copy v.re; im = Array.copy v.im }
  let append v w = { re = Array.append v.re w.re; im = Array.append v.im w.im }

  let iteri f v =
    for j = 0 to length v - 1 do
      f j (get v j)
    done

  let mapi f v = init (length v) (fun j -> f j (get v j))
  let map f v = mapi (fun _ z -> f z) v
  let map2 f v w = init (length v) (fun j -> f (get v j) (get w j))
  let scale r v = { re = Array.map (( *. ) r) v.re; im = Array.map (( *. ) r) v.im }

  let norm2 v =
    let n = ref 0. in
    for j = 0 to length v - 1 do
      n := !n +. (v.re.(j) *. v.re.(j)) +. (v.im.(j) *. v.im.(j))
    done;
    !n
end

(* Amplitudes of some qubits: bit k of an index is the k-th. *)
type state = { qs : string list; psi : V.t }

(* One outcome history: the unnormalised state as a product of independent parts, its square norm the probability of
   the history; the live qubits in a known state, the eigenstate of a basis and an outcome (allocated or measured, and
   not touched since); and the records written. *)
type branch = { parts : state list; known : (string * (basis * bool)) list; bits : (string * bool) list }

let single qs psi = { parts = [ { qs; psi } ]; known = []; bits = [] }

let position key qs =
  let rec go i = function
    | [] -> fail "qubit %s is not live" key
    | x :: rest -> if x = key then i else go (i + 1) rest
  in
  go 0 qs

let weight b = List.fold_left (fun w s -> w *. V.norm2 s.psi) 1. b.parts

let join parts =
  let both s t =
    let n = V.length s.psi in
    {
      qs = s.qs @ t.qs;
      psi =
        V.init
          (n * V.length t.psi)
          (fun j -> C.mul (V.get s.psi (j land (n - 1))) (V.get t.psi (j lsr List.length s.qs)));
    }
  in
  match parts with
  | [] -> { qs = []; psi = V.init 1 (fun _ -> C.one) }
  | s :: rest -> List.fold_left both s rest

(* --- gates --- *)

(* The two amplitudes of each pair differing in the bit [mask], where all bits of [control] are 1. *)
let on_pairs mask control name psi =
  let out = V.copy psi in
  let h = sqrt 0.5 in
  let turn re im j k =
    (* amplitude k gets (re + i im) times amplitude j *)
    out.V.re.(k) <- (re *. psi.V.re.(j)) -. (im *. psi.im.(j));
    out.im.(k) <- (re *. psi.im.(j)) +. (im *. psi.re.(j))
  in
  let pair =
    match name with
    | "I" -> fun _ _ -> ()
    | "H" ->
        fun j k ->
          out.re.(j) <- h *. (psi.re.(j) +. psi.re.(k));
          out.im.(j) <- h *. (psi.im.(j) +. psi.im.(k));
          out.re.(k) <- h *. (psi.re.(j) -. psi.re.(k));
          out.im.(k) <- h *. (psi.im.(j) -. psi.im.(k))
    | "X" ->
        fun j k ->
          turn 1. 0. k j;
          turn 1. 0. j k
    | "Y" ->
        fun j k ->
          turn 0. (-1.) k j;
          turn 0. 1. j k
    | "Z" -> fun _ k -> turn (-1.) 0. k k
    | "S" -> fun _ k -> turn 0. 1. k k
    | "Sdg" -> fun _ k -> turn 0. (-1.) k k
    | "T" -> fun _ k -> turn h h k k
    | "Tdg" -> fun _ k -> turn h (-.h) k k
    | gate -> fail "gate %s is not modelled" gate
  in
  for j = 0 to V.length psi - 1 do
    if j land mask = 0 && j land control = control then pair j (j lor mask)
  done;
  out

let is_live b key = List.exists (fun s -> List.mem key s.qs) b.parts || List.mem_assoc key b.known

(* bring a qubit of known state into the parts *)
let touch b key =
  match List.assoc_opt key b.known with
  | None -> b
  | Some (basis, one) ->
      let h = sqrt 0.5 in
      let zero, one =
        match (basis, one) with
        | BZ, false -> (1., 0.)
        | BZ, true -> (0., 1.)
        | BX, false -> (h, h)
        | BX, true -> (h, -.h)
      in
      {
        b with
        known = List.remove_assoc key b.known;
        parts = { qs = [ key ]; psi = V.init 2 (fun j -> re (if j = 0 then zero else one)) } :: b.parts;
      }

(* [f] on the one part that holds all of [keys] *)
let on keys f b =
  let b = List.fold_left touch b keys in
  let mine, others = List.partition (fun s -> List.exists (fun k -> List.mem k s.qs) keys) b.parts in
  let s = join mine in
  { b with parts = { s with psi = f s } :: others }

let gate name key = on [ key ] (fun s -> on_pairs (1 lsl position key s.qs) 0 name s.psi)

let controlled name control target =
  if control = target then fail "a controlled gate names %s twice" control;
  let gate =
    match name with
    | "CNOT" | "CX" -> "X"
    | "CY" -> "Y"
    | "CZ" -> "Z"
    | gate -> fail "gate %s is not modelled" gate
  in
  on [ control; target ] (fun s ->
      on_pairs (1 lsl position target s.qs) (1 lsl position control s.qs) gate s.psi)

(* the sign of every basis state in which all of [keys] are 1 *)
let phase_all keys =
  on keys (fun s ->
      let mask = List.fold_left (fun m key -> m lor (1 lsl position key s.qs)) 0 keys in
      V.mapi (fun j a -> if j land mask = mask then C.neg a else a) s.psi)

let add_zero b key =
  if is_live b key then fail "%s is allocated while it is live" key;
  { b with known = (key, (BZ, false)) :: b.known }

(* The two outcomes of a measurement, the qubit left in its eigenstate; impossible outcomes are left out. *)
let measure basis key b =
  let b = gate (if basis = BX then "H" else "I") key b in
  let mine, others = List.partition (fun s -> List.mem key s.qs) b.parts in
  let s = List.hd mine in
  let q = position key s.qs in
  let low = (1 lsl q) - 1 in
  List.filter_map
    (fun outcome ->
      let bit = if outcome then 1 lsl q else 0 in
      let psi =
        V.init (V.length s.psi / 2) (fun j -> V.get s.psi (j land low lor ((j land lnot low) lsl 1) lor bit))
      in
      if V.norm2 psi < 1e-20 *. V.norm2 s.psi then None
      else
        Some
          ( outcome,
            {
              b with
              parts = { qs = List.filter (( <> ) key) s.qs; psi } :: others;
              known = (key, (basis, outcome)) :: b.known;
            } ))
    [ false; true ]

let discard key b = { b with known = List.remove_assoc key b.known }

(* The states left when a live qubit is discarded: its Z outcome is forgotten. *)
let trace key b =
  if List.mem_assoc key b.known then [ discard key b ]
  else if is_live b key then List.map (fun (_, b) -> discard key b) (measure BZ key b)
  else [ b ]

(* --- the program --- *)

let eval env e =
  idx_eval (fun v -> match List.assoc_opt v env with Some n -> n | None -> fail "`%s` has no value" v) e

let keys env (s : site) =
  let lo = eval env s.sidx in
  let hi = match s.shi with None -> lo | Some e -> eval env e in
  List.init (max 0 (hi - lo + 1)) (fun i -> Printf.sprintf "%s:%d" (reg_pretty s.sreg) (lo + i))

let key env s = match keys env s with [ k ] -> k | _ -> fail "an operand is not one qubit"
let all_keys env sites = List.concat_map (keys env) sites

let cells env (b : rec_band) =
  let base = eval env b.rbase in
  List.init (eval env b.rlen) (fun i -> Printf.sprintf "%s:%d" (creg_pretty b.rreg) (base + i))

let read b cell =
  match List.assoc_opt cell b.bits with Some v -> v | None -> fail "%s is read before it is written" cell

let parity env b band = List.fold_left (fun p cell -> p <> read b cell) false (cells env band)

let write env (op : op) value b =
  match List.concat_map (cells env) op.writes with
  | [] -> b
  | [ cell ] -> { b with bits = (cell, value) :: b.bits }
  | _ -> fail "one outcome is written to several records"

(* The ideal states of a request, on qubits that are |0>. *)
let magic state qubits b =
  let all name b = List.fold_left (fun b q -> gate name q b) b qubits in
  match (state, qubits) with
  | 0, [ q ] -> gate "T" q (gate "H" q b)
  | 3, [ q ] -> gate "S" q (gate "H" q b)
  | 1, [ _; _; _ ] -> phase_all qubits (all "H" b)
  | 2, [ x; y; z; p0; p1; p2; p3; p4; p5 ] ->
      (* the |CCZ> state on x y z, and for each pair of them a CZ|++> linked to it by CNOTs *)
      let pairs = [ ((y, z), (p0, p1)); ((x, z), (p2, p3)); ((x, y), (p4, p5)) ] in
      let b = List.fold_left (fun b (_, (p, q)) -> controlled "CZ" p q b) (all "H" b) pairs in
      List.fold_left
        (fun b ((u, v), (p, q)) -> controlled "CNOT" v q (controlled "CNOT" u p b))
        (phase_all [ x; y; z ] b)
        pairs
  | _ -> fail "%s on %d qubits is not modelled" (magic_state_pretty state) (List.length qubits)

(* Every outcome history of [body], or with [random] one of them, drawn with its probability and rescaled to the
   weight of its input.  A released qubit that is still live is traced out. *)
let run_body ?random ?(env = []) (gadgets : gadget list) body branches =
  let choose branches =
    match (random, branches) with
    | None, _ | _, ([] | [ _ ]) -> branches
    | Some state, _ ->
        let total = List.fold_left (fun n b -> n +. weight b) 0. branches in
        let rec pick r = function
          | [ b ] -> b
          | b :: rest -> if weight b >= r then b else pick (r -. weight b) rest
          | [] -> assert false
        in
        let b = pick (Random.State.float state total) branches in
        let k = sqrt (total /. weight b) in
        [ { b with parts = { qs = []; psi = V.init 1 (fun _ -> re k) } :: b.parts } ]
  in
  let operate env (op : op) b =
    match op.kind with
    | RequestAncilla n ->
        let fresh = all_keys env op.sites in
        if eval env n <> List.length fresh then fail "an allocation's count is not its range";
        [ List.fold_left add_zero b fresh ]
    | ReleaseAncilla _ ->
        List.fold_left (fun bs q -> choose (List.concat_map (trace q) bs)) [ b ] (all_keys env op.sites)
    | Gate1q name -> [ List.fold_left (fun b q -> gate name q b) b (all_keys env op.sites) ]
    | Gate2q name -> (
        match op.sites with
        | [ c; t ] -> [ controlled name (key env c) (key env t) b ]
        | _ -> fail "a two-qubit gate without two operands")
    | Measure basis ->
        let q = match op.sites with [ s ] -> key env s | _ -> fail "a measurement of several qubits" in
        let consumed = List.mem q (all_keys env op.consumes) in
        choose
          (List.map
             (fun (outcome, b) -> write env op outcome (if consumed then discard q b else b))
             (measure basis q b))
    | PauliFrameUpdate | PauliFrameTable ->
        (* a frame kept in a table counts as applied *)
        if not (List.for_all (parity env b) op.reads) then [ b ]
        else
          [
            List.fold_left
              (fun b (s : site) ->
                let axis =
                  match s.spauli with
                  | Some PaX -> "X"
                  | Some PaY -> "Y"
                  | Some PaZ -> "Z"
                  | None -> fail "a frame update without a Pauli letter"
                in
                List.fold_left (fun b q -> gate axis q b) b (keys env s))
              b op.sites;
          ]
    | RequestMagic state -> [ magic state (all_keys env op.sites) b ]
    | ParityRecord (v, count, mask, bands, _) ->
        let trip i =
          let env = (v, i) :: env in
          eval env mask <> 0 && List.for_all (parity env b) bands
        in
        [ write env op (List.fold_left (fun p i -> p <> trip i) false (List.init (eval env count) Fun.id)) b ]
    | Route | DecodeSyndrome _ | DecodeSyndromeInput _ | DecodeSyndromeStreamed _ -> [ b ]
    | kind -> fail "%s is not modelled" (opkind_pretty kind)
  in
  let rec walk env p bs =
    match p with
    | Skip -> bs
    | Seq (a, b) -> walk env b (walk env a bs)
    | Op op -> List.concat_map (operate env op) bs
    | ForRange (v, lo, hi, _, body) ->
        let lo = eval env lo and hi = eval env hi in
        List.fold_left (fun bs i -> walk ((v, lo + i) :: env) body bs) bs (List.init (max 0 (hi - lo)) Fun.id)
    | Guard (bands, body) ->
        List.concat_map (fun b -> if List.for_all (parity env b) bands then walk env body [ b ] else [ b ]) bs
    | GuardNot (bands, body) ->
        List.concat_map (fun b -> if List.exists (parity env b) bands then [ b ] else walk env body [ b ]) bs
    | Case (sel, arms) -> (
        match List.assoc_opt (eval env sel) arms with Some body -> walk env body bs | None -> bs)
    | Call (name, args, _) ->
        let g =
          match List.find_opt (fun (g : gadget) -> g.gname = name) gadgets with
          | Some g -> g
          | None -> fail "a call of the unknown gadget %s" name
        in
        (* the printed body: every index carries the bases its formals name *)
        walk (List.combine g.gformals (List.map (eval env) args) @ env) (gadget_body_for_export ~gadgets g) bs
  in
  walk env body branches

let run ?random ?env (file : sys_file) b = run_body ?random ?env file.gadgets file.body [ b ]

(* A machine with room for every program of the tests, [hold] ns for a requested state, and factory contracts. *)
let machine_text ?(hold = 135000) factories =
  Printf.sprintf
    "machine { qubits: 1000000 total, decoders: 64 total, factories: 8 total, classical_data_bandwidth: \
     1000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, \
     max_parallel_gates: 1000000 total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
     250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 20000 ns, magic_state_latency_ns: %d ns, \
     pauli_frame_update_ns: 25 ns }\n"
    hold
  ^ String.concat "" factories

(* One factory for each magic state, of blocks of [n] qubits. *)
let factories n =
  List.map2
    (fun name outputs ->
      Printf.sprintf
        "spec %s:\n\
        \  resource { output_qubits: %d total, workspace_qubits: 1 total, latency: 1000 ns, gates: 0 total, \
         decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n"
        name (outputs * n))
    [ "factory"; "factory_y"; "factory_ccz"; "factory_autoccz" ]
    [ 1; 1; 3; 9 ]

(* The staged compiler's listing of a `.qec` program at a parameter point. *)
let compile ?(opts = []) ?(point = []) ?machine (qec : Qec_ast.qec_file) =
  Parameter_point.point := Some point;
  let text =
    match machine with Some text -> text | None -> machine_text (factories (List.hd qec.codes).Code.n)
  in
  (Sysc.compile ~maintain:false ~opts:("derive-contracts" :: opts)
     ~machine_inputs:(Machine_text.machine_inputs text) ~machine:(Sysc_machine.of_text text) ~spec_text:"" qec)
    .Compile_output.file

(* The message with which the staged compiler refuses the program. *)
let refusal ?opts ?point ?machine qec =
  match compile ?opts ?point ?machine qec with
  | _ -> None
  | exception (Sysc_ir.Refused why | Gexpr.Refused why | Machine_decl.Bad why) -> Some why

(* --- states to compare --- *)

(* [n] qubits, then a reference entangled with each: the input that shows the whole channel. *)
let choi n =
  V.init
    (1 lsl (2 * n))
    (fun j -> if j lsr n = j land ((1 lsl n) - 1) then re (1. /. sqrt (float (1 lsl n))) else C.zero)

(* The amplitudes with the qubits in the order [qs]; every live qubit must be among them. *)
let ordered qs b =
  let s = join (List.fold_left (fun b (key, _) -> touch b key) b b.known).parts in
  if List.sort compare qs <> List.sort compare s.qs then fail "live qubits: %s" (String.concat " " s.qs);
  let from = List.mapi (fun i key -> (position key s.qs, i)) qs in
  let out = V.zero (V.length s.psi) in
  V.iteri
    (fun j -> V.set out (List.fold_left (fun k (q, i) -> k lor (((j lsr q) land 1) lsl i)) 0 from))
    s.psi;
  out

(* |<a|b>| of the normalised states: 1 when they are equal up to a phase. *)
let fidelity a b =
  let dot = ref C.zero in
  V.iteri (fun i z -> dot := C.add !dot (C.mul (C.conj z) (V.get b i))) a;
  C.norm !dot /. sqrt (V.norm2 a *. V.norm2 b)

let same a b = abs_float (fidelity a b -. 1.) < near

(* A mixture with its states that are equal up to a phase joined. *)
let joined states =
  List.fold_left
    (fun seen v ->
      let n = V.norm2 v in
      let rec add = function
        | [] -> [ v ]
        | w :: rest when same w v ->
            let m = V.norm2 w in
            V.scale (sqrt ((m +. n) /. m)) w :: rest
        | w :: rest -> w :: add rest
      in
      if n < 1e-20 then seen else add seen)
    [] states

(* The largest entry of the difference of two mixtures, given by unnormalised states. *)
let density_error states ideals =
  let states = joined states in
  let size = V.length (List.hd ideals) in
  let error = ref 0. in
  for j = 0 to size - 1 do
    for k = 0 to size - 1 do
      let entry = List.fold_left (fun sum v -> C.add sum (C.mul (V.get v j) (C.conj (V.get v k)))) C.zero in
      error := max !error (C.norm (C.sub (entry states) (entry ideals)))
    done
  done;
  !error

(* --- encoded blocks --- *)

(* The codeword of every logical basis state of a code, from its signed checks and logical operators. *)
let codewords (code : Code.block) =
  let qs = List.init code.n string_of_int in
  let apply (row : Code.oper) psi =
    let axis = function Code.PX -> "X" | Code.PY -> "Y" | Code.PZ -> "Z" in
    let b = List.fold_left (fun b (q, a) -> gate (axis a) (string_of_int q) b) (single qs psi) row.sites in
    let psi = (join b.parts).psi in
    if row.negative then V.scale (-1.) psi else psi
  in
  let rec zero_state seed =
    if seed = 1 lsl code.n then fail "%s has no logical zero" code.name;
    let psi = V.init (1 lsl code.n) (fun j -> if j = seed then C.one else C.zero) in
    let psi =
      List.fold_left
        (fun psi row -> V.map2 (fun a b -> scale 0.5 (C.add a b)) psi (apply row psi))
        psi (code.stabs @ code.log_z)
    in
    let norm = V.norm2 psi in
    if norm < near then zero_state (seed + 1) else V.scale (1. /. sqrt norm) psi
  in
  let zero = zero_state 0 in
  Array.init (1 lsl code.k) (fun logical ->
      List.fold_left
        (fun psi (i, row) -> if (logical lsr i) land 1 = 1 then apply row psi else psi)
        zero
        (List.mapi (fun i row -> (i, row)) code.log_x))

(* The physical amplitudes of a state of the wires of [codes], block after block, followed by [refs] references. *)
let encode codes ~refs logical =
  let words = List.map (fun (c : Code.block) -> (c, codewords c)) codes in
  let wires = List.fold_left (fun k (c : Code.block) -> k + c.k) 0 codes
  and n = List.fold_left (fun n (c : Code.block) -> n + c.n) 0 codes in
  V.init
    (1 lsl (n + refs))
    (fun j ->
      let physical = j land ((1 lsl n) - 1) and reference = j lsr n in
      let sum = ref C.zero in
      for w = 0 to (1 lsl wires) - 1 do
        let amplitude = V.get logical (w lor (reference lsl wires)) in
        if amplitude <> C.zero then begin
          let _, _, a =
            List.fold_left
              (fun (w, p, a) ((c : Code.block), words) ->
                ( w lsr c.k,
                  p lsr c.n,
                  C.mul a (V.get words.(w land ((1 lsl c.k) - 1)) (p land ((1 lsl c.n) - 1))) ))
              (w, physical, amplitude) words
          in
          sum := C.add !sum a
        end
      done;
      !sum)
