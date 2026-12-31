(* `record-frames` (.qppm -> .qppm, optional): stage 2 of docs/design/CLIFFORD_FRAME_PBC.md within a gadget body.
   A quarter rotation under a record guard (a CCZ teleport's CZ fix-up, `when m[r]: <quarters>`) joins a run-time
   Clifford frame, as an unconditional quarter joins `Pbc_frame`'s compile-time one, and later operations are
   executed conjugated by it:

     original prefix = F ∘ executed prefix,   F = Q_n^[r_n] ∘ ... ∘ Q_1^[r_1]   (Q^[r] applies when r is 1)

   - A later measurement of P is measured as F† P F, which depends on the records of the elements that
     anticommute with it: one measurement whose factors the record selects (`Z q[e]^m[r]`, present when r is 1),
     with a sign carried by a guarded Pauli on both sides (Q (I ± P) Q = I ∓ P, as `Frame_quarters.signed_measure`),
     where the two cases differ only by factors on qubits the other leaves alone; otherwise the two cases as
     `when m[r]` and `when !m[r]` measurements of the same record.
   - A later Pauli frame, guarded or not, is conjugated the same way; its sign is a global phase.
   - What touches the frame's qubits and is none of these (a call, a loop, a rotation, a preparation of a frame
     qubit, a guard over anything but frames) is a boundary: the frame is executed there, each element as it
     was written, oldest first, then the statement.  The body's end is a boundary.

   The frame holds at most 4 guarded elements that a single operation sees (16 cases); past that, a boundary.
   The cross-call export of a frame is not this pass (the `frame-contracts` option).  CainXu2026 F10 ("in
   serial use its CZ corrections fold into four PPMs"): this is the rule that folds them into the next products;
   inside one Cain–Xu gadget the next products are few, so most of the gain waits on the export.  Test:
   compiler/test/qppm_passes/record_frames_tests.ml (state vector on `cuccaroMAJ`, `cuccaroUMA` and a fixture whose later
   measurement absorbs a fix-up).  Not proved in Lean. *)
open Qppm_ast

let enabled () = !(Optional_passes.record_frames.cell)

exception Boundary

(* one element: a quarter, applied when [cond] is 1 (always when None) *)
type element = { q : Frame_quarters.quarter; cond : csite option }

(* the cases of a conjugated Pauli: a leaf (negative, factors) or a branch on a record *)
type tree = Leaf of bool * pfactor list | Branch of csite * tree * tree

let rec leaves = function Leaf _ -> 1 | Branch (_, a, b) -> leaves a + leaves b

type report = {
  mutable absorbed : int;
  mutable conjugated : int;
  mutable selected : int;
  mutable branched : int;
  mutable flushed : int;
  mutable signed : int;
}

let rep = { absorbed = 0; conjugated = 0; selected = 0; branched = 0; flushed = 0; signed = 0 }

let conj ~distinct ~bounds (q : Frame_quarters.quarter) (neg, fs) =
  match Frame_quarters.conjugate ~distinct ~bounds [ q ] fs with
  | n, fs' -> (neg <> n, fs')
  | exception Frame_quarters.Refused _ -> raise Boundary

(* F† P F, newest element first *)
let conjugate ~distinct ~bounds (frame : element list) (fs : pfactor list) : tree =
  let rec apply (e : element) = function
    | Leaf (n, p) -> (
        let n', p' = conj ~distinct ~bounds e.q (n, p) in
        if p' = p && n' = n then Leaf (n, p)
        else match e.cond with None -> Leaf (n', p') | Some r -> Branch (r, Leaf (n', p'), Leaf (n, p)))
    | Branch (r, a, b) -> Branch (r, apply e a, apply e b)
  in
  let t = List.fold_left (fun t e -> apply e t) (Leaf (false, fs)) frame in
  if leaves t > 16 then raise Boundary;
  t

let same_site (a : pfactor) (b : pfactor) = a.reg = b.reg && Prog.fold_e a.qubit = Prog.fold_e b.qubit

(* a Pauli that anticommutes with the product: another letter on its first factor *)
let anti (fs : pfactor list) =
  match fs with
  | f :: _ -> Some { f with kind = (match f.kind with X -> Z | Y | Z -> X); sel = None }
  | [] -> None

(* the measurement of a tree into [dst] *)
let rec measure (t : tree) (dst : csite) : ast =
  match t with
  | Leaf (n, fs) ->
      if n then rep.signed <- rep.signed + 1;
      Frame_quarters.signed_measure n fs dst
  | Branch (r, Leaf (n1, p1), Leaf (false, p0))
  (* one product whose extra factors the record selects: every factor of the r = 0 case kept with its letter,
       the r = 1 case's others on qubits the r = 0 case does not name *)
    when List.for_all (fun f -> List.exists (fun g -> same_site f g && f.kind = g.kind) p1) p0 ->
      let extra = List.filter (fun f -> not (List.exists (same_site f) p0)) p1 in
      if List.length extra + List.length p0 <> List.length p1 then
        branch r (Leaf (n1, p1)) (Leaf (false, p0)) dst
      else begin
        rep.selected <- rep.selected + 1;
        let fs = p0 @ List.map (fun f -> { f with sel = Some r }) extra in
        if not n1 then MeasP (fs, dst)
        else
          let () = rep.signed <- rep.signed + 1 in
          match anti p0 with
          | Some a when p0 <> [] ->
              seq_all [ Cond (r, FrameP [ a ]); MeasP (fs, dst); Cond (r, FrameP [ a ]) ]
          | _ -> branch r (Leaf (n1, p1)) (Leaf (false, p0)) dst
      end
  | Branch (r, a, b) -> branch r a b dst

and branch r a b dst =
  rep.branched <- rep.branched + 1;
  App (Cond (r, measure a dst), CondNot (r, measure b dst))

(* a Pauli frame under a tree; its sign is a global phase *)
let rec frame_of (t : tree) : ast =
  match t with
  | Leaf (_, []) -> Nop
  | Leaf (_, fs) -> FrameP fs
  | Branch (r, a, b) ->
      let fa = frame_of a and fb = frame_of b in
      App ((if fa = Nop then Nop else Cond (r, fa)), if fb = Nop then Nop else CondNot (r, fb))

let rec items = function App (a, b) -> items a @ items b | Nop -> [] | p -> [ p ]

(* the quarters of a guarded body, when it is quarters only *)
let rec quarters (p : ast) : Frame_quarters.quarter list option =
  match items p with
  | [] -> Some []
  | _ -> (
      match Frame_quarters.take_quarter p with
      | Some (q, rest) -> Option.map (fun qs -> q :: qs) (quarters rest)
      | None -> None)

(* the frames of a guarded body, when it is frames only *)
let frames_only (p : ast) = List.for_all (function FrameP _ | FrameC _ -> true | _ -> false) (items p)

(* may the statement touch the frame's qubits: only a preparation or a measurement of an ancilla is known not to *)
let apart (frame : element list) = function
  | PrepMagic _ -> true
  | MeasP (fs, _) -> List.for_all (fun f -> f.reg <> Q) fs
  | _ -> frame = []

let rewrite ~distinct ~bounds (body : ast) : ast =
  let out = ref [] and frame = ref [] in
  let emit x = out := x :: !out in
  let flush () =
    if !frame <> [] then begin
      rep.flushed <- rep.flushed + 1;
      List.iter
        (fun e ->
          emit
            (match e.cond with
            | None -> e.q.Frame_quarters.original
            | Some r -> Cond (r, e.q.Frame_quarters.original)))
        (List.rev !frame);
      frame := []
    end
  in
  let rec go (p : ast) =
    match items p with
    | [] -> ()
    | x :: rest -> (
        let rest = seq_all rest in
        (* an unconditional quarter joins a frame that is already open; otherwise it is `clifford-frames`' *)
        match if !frame = [] then None else Frame_quarters.take_quarter p with
        | Some (q, tail) ->
            rep.absorbed <- rep.absorbed + 1;
            frame := { q; cond = None } :: !frame;
            go tail
        | None ->
            (match x with
            | Cond (r, b) when match quarters b with Some (_ :: _) -> true | _ -> false ->
                let qs = Option.get (quarters b) in
                rep.absorbed <- rep.absorbed + List.length qs;
                frame := List.rev_map (fun q -> { q; cond = Some r }) qs @ !frame
            (* a Y factor in an operand is a boundary (see `apply`: a body with one is not rewritten at all) *)
            | MeasP (fs, dst) when !frame <> [] && List.for_all (fun f -> f.sel = None && f.kind <> Y) fs -> (
                match conjugate ~distinct ~bounds !frame fs with
                | Leaf (false, fs') when fs' = fs -> emit x
                | t ->
                    rep.conjugated <- rep.conjugated + 1;
                    emit (measure t dst)
                | exception Boundary ->
                    flush ();
                    emit x)
            | (FrameP fs | FrameC fs)
              when !frame <> [] && List.for_all (fun f -> f.sel = None && f.kind <> Y) fs -> (
                match conjugate ~distinct ~bounds !frame fs with
                | t -> emit (frame_of t)
                | exception Boundary ->
                    flush ();
                    emit x)
            | (Cond (s, b) | CondNot (s, b)) when !frame <> [] && frames_only b -> (
                match
                  List.map
                    (function
                      | (FrameP fs | FrameC fs) when List.for_all (fun f -> f.kind <> Y) fs ->
                          frame_of (conjugate ~distinct ~bounds !frame fs)
                      | _ -> raise Boundary)
                    (items b)
                with
                | bs -> emit (match x with Cond _ -> Cond (s, seq_all bs) | _ -> CondNot (s, seq_all bs))
                | exception Boundary ->
                    flush ();
                    emit x)
            | x when apart !frame x -> emit x
            | x ->
                flush ();
                emit x);
            go rest)
  in
  go body;
  flush ();
  seq_all (List.rev !out)

type result = {
  file : qppm_file;
  absorbed : int;
  conjugated : int;
  selected : int;
  branched : int;
  flushed : int;
  signed : int;
  refused : (string * string) list;
}

let apply ~(source : string) (file : qppm_file) : result =
  rep.absorbed <- 0;
  rep.conjugated <- 0;
  rep.selected <- 0;
  rep.branched <- 0;
  rep.flushed <- 0;
  rep.signed <- 0;
  let pre = Requires.of_qppm_text source in
  let refused = ref [] in
  let gadgets =
    List.map
      (fun (g : gadget) ->
        let clauses = Option.value ~default:[] (List.assoc_opt g.gname pre) in
        let distinct = Frame_quarters.distinct_from_requires clauses
        and bounds = Code_layout.facts_of_requires clauses in
        (* A body that measures or frames a data qubit in Y is left alone.  With one, the state vector disagrees
         with a conjugated read followed later by a Y read of the same qubit, and with `Pbc_frame`'s stage 1 on a
         Y read (compiler/test/qppm_passes/record_frames_tests.ml); the cause is not known. *)
        match rewrite ~distinct ~bounds g.gbody with
        | b -> { g with gbody = b }
        | exception (Frame_quarters.Refused why | Failure why) ->
            refused := (g.gname, why) :: !refused;
            g)
      file.gadgets
  in
  {
    file = { file with gadgets };
    absorbed = rep.absorbed;
    conjugated = rep.conjugated;
    selected = rep.selected;
    branched = rep.branched;
    flushed = rep.flushed;
    signed = rep.signed;
    refused = List.rev !refused;
  }
