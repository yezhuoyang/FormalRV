(* `semiclassical-readout`, `recycle-exponent` (Semiclassical_readout): the coherent inverse Fourier readout read
   bit by bit, and the exponent's wires reused window by window.

   Checked on a state vector over the pass's own output, for every readout outcome: its probability and the state
   left on the data wires agree with the coherent program, with the internal records of each written-out H drawn at
   random.  A wrong angle, and a dropped guard, do not agree.  The recycled form touches only one window of wires.
   Shapes that differ stay coherent. *)
open Formalrv_compile
open Qppm_ast

let checked = ref 0

let check name ok =
  if not ok then failwith ("semiclassical readout: " ^ name);
  incr checked

(* ── The interpreter. ──────────────────────────────────────────────────── *)
module C = Complex

let rec value env = function
  | Gexpr.Lit n -> n
  | Var v -> ( try List.assoc v env with Not_found -> failwith ("unbound " ^ v))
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
  | Arr _ -> 0
  | IfLt (a, b, c, d) -> value env (if value env a < value env b then c else d)
  | _ -> failwith "expression outside this test"

type sim = {
  nq : int;
  mutable st : C.t array;
  pool : (int, int) Hashtbl.t;
  mutable free : int list;
  records : (Qppm_ast.creg * int, bool) Hashtbl.t;
  choose : int -> bool;
  rng : Random.State.t;
  touched : (int, unit) Hashtbl.t;
}

let bit i v = (i lsr v) land 1
let sqrt1_2 = sqrt 0.5
let scale s x = { C.re = s *. x.C.re; im = s *. x.C.im }

(* P applied to basis state i: the other basis state and its phase in {1,i,-1,-i}. *)
let pauli_on (ps : (pkind * int) list) i =
  let j = ref i and pow = ref 0 in
  List.iter
    (fun (k, v) ->
      let b = bit !j v in
      match k with
      | X -> j := !j lxor (1 lsl v)
      | Z -> if b = 1 then pow := !pow + 2
      | Y ->
          pow := !pow + if b = 1 then 3 else 1;
          j := !j lxor (1 lsl v))
    ps;
  (!j, !pow mod 4)

let phase = [| C.one; C.i; C.neg C.one; C.neg C.i |]

let apply_pauli s ps =
  let out = Array.make (Array.length s.st) C.zero in
  Array.iteri
    (fun i a ->
      let j, p = pauli_on ps i in
      out.(j) <- C.mul phase.(p) a)
    s.st;
  s.st <- out

let project s ps outcome =
  let sign = if outcome then -1. else 1. in
  let out = Array.make (Array.length s.st) C.zero in
  Array.iteri
    (fun i a ->
      let j, p = pauli_on ps i in
      (* (1 + sign P)/2 *)
      out.(i) <- C.add out.(i) (scale 0.5 a);
      out.(j) <- C.add out.(j) (scale (0.5 *. sign) (C.mul phase.(p) a)))
    s.st;
  out

let norm2 st = Array.fold_left (fun m x -> m +. C.norm2 x) 0. st

let wire s env (f : pfactor) =
  let i = value env f.qubit in
  match f.reg with
  | Q ->
      Hashtbl.replace s.touched i ();
      i
  | Anc -> ( try Hashtbl.find s.pool i with Not_found -> failwith "ancilla before its preparation")

(* An ancilla read alone in X is gone: back to |0> with the norm kept, its wire free. *)
let release s v =
  s.st <-
    Array.mapi
      (fun i a ->
        if bit i v = 1 then C.zero
        else
          let b = s.st.(i lor (1 lsl v)) in
          scale sqrt1_2 (C.add a b))
      s.st

let rec walk s file env = function
  | Nop -> ()
  | App (a, b) ->
      walk s file env a;
      walk s file env b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
      for k = value env lo to value env hi - 1 do
        walk s file ((v, k) :: env) b
      done
  | Ite (PIsZero e, a, b) -> walk s file env (if value env e = 0 then a else b)
  | Cond (c, b) -> if Hashtbl.find s.records (c.creg, value env c.cidx) then walk s file env b
  | Call (name, args, MapId) ->
      let g = Option.get (find_gadget file name) in
      let args = List.map (value env) args in
      let globals = List.filter (fun (k, _) -> List.mem k file.params) env in
      walk s file (List.combine g.gparams args @ globals) g.gbody
  | PrepMagic (YPlus, a) ->
      let v =
        match s.free with
        | v :: r ->
            s.free <- r;
            v
        | [] -> failwith "out of ancillas"
      in
      Hashtbl.replace s.pool (value env a) v;
      s.st <-
        Array.mapi
          (fun i x ->
            if bit i v = 0 then scale sqrt1_2 x else C.mul C.i (scale sqrt1_2 s.st.(i lxor (1 lsl v))))
          s.st
  | MeasP (axis, site) -> (
      let ps = List.map (fun (f : pfactor) -> (f.kind, wire s env f)) axis in
      let idx = value env site.cidx in
      let outcome =
        if site.creg = C then s.choose idx
        else
          let p0 = norm2 (project s ps false) /. norm2 s.st in
          not (Random.State.float s.rng 1. < p0)
      in
      let projected = project s ps outcome in
      let kept = norm2 s.st in
      s.st <-
        (if site.creg = C then projected
         else
           let n = norm2 projected in
           Array.map (scale (sqrt (kept /. n))) projected);
      Hashtbl.replace s.records (site.creg, idx) outcome;
      match axis with
      | [ { reg = Anc; kind = X; qubit; _ } ] ->
          let a = value env qubit in
          let v = Hashtbl.find s.pool a in
          (* to |0>, whichever X eigenstate it is in *)
          if outcome then apply_pauli s [ (Z, v) ];
          release s v;
          s.free <- v :: s.free;
          Hashtbl.remove s.pool a
      | _ -> ())
  | FrameP axis -> apply_pauli s (List.map (fun (f : pfactor) -> (f.kind, wire s env f)) axis)
  | PpmRot r ->
      (* exp(-i theta P), theta = +-pi/2^e *)
      let ps = List.map (fun (f : pfactor) -> (f.kind, wire s env f)) r.paxis in
      let theta = (if r.pneg then -1. else 1.) *. Float.pi /. (2. ** float_of_int (value env r.pexp)) in
      let c = { C.re = cos theta; im = 0. } and m = { C.re = 0.; im = -.sin theta } in
      let out = Array.make (Array.length s.st) C.zero in
      Array.iteri
        (fun i a ->
          let j, p = pauli_on ps i in
          out.(i) <- C.add out.(i) (C.mul c a);
          out.(j) <- C.add out.(j) (C.mul m (C.mul phase.(p) a)))
        s.st;
      s.st <- out
  | _ -> failwith "statement outside this test"

(* Every outcome of the [bits] readout records from [cb]: (probability, final state). *)
let run (file : qppm_file) env ~nq ~anc ~cb ~bits ~seed =
  let total = nq + anc in
  let touched = Hashtbl.create 16 in
  ( List.init (1 lsl bits) (fun outcome ->
        let st = Array.make (1 lsl total) C.zero in
        (* a data superposition on wires named in `dataInit`, all others |0> *)
        let data = List.assoc "dataBase" env in
        let n_data = List.assoc "nData" env in
        for k = 0 to (1 lsl n_data) - 1 do
          st.(k lsl data) <-
            {
              C.re = float_of_int (((k * 7) + 3) mod 11) -. 5.;
              im = float_of_int (((k * 5) + 1) mod 7) -. 3.;
            }
        done;
        let nrm = sqrt (norm2 st) in
        let st = Array.map (scale (1. /. nrm)) st in
        let s =
          {
            nq;
            st;
            pool = Hashtbl.create 8;
            free = List.init anc (fun i -> nq + i);
            records = Hashtbl.create 32;
            choose = (fun idx -> bit outcome (idx - cb) = 1);
            rng = Random.State.make [| seed; outcome |];
            touched;
          }
        in
        walk s file env (Option.get file.prog_body);
        (norm2 s.st, s.st)),
    touched )

let agree (a : (float * C.t array) list) (b : (float * C.t array) list) =
  List.for_all2
    (fun (pa, sa) (pb, sb) ->
      Float.abs (pa -. pb) < 1e-9
      && (pa < 1e-12
         ||
         let ip = ref C.zero in
         Array.iteri (fun i x -> ip := C.add !ip (C.mul (C.conj x) sb.(i))) sa;
         Float.abs ((C.norm !ip /. sqrt (pa *. pb)) -. 1.) < 1e-9))
    a b

(* ── The sources. ──────────────────────────────────────────────────────── *)
let hseq q =
  let s = Printf.sprintf in
  String.concat ""
    (List.map
       (fun (k, a) ->
         let letter = if k = 1 then "X" else "Z" in
         s
           "    prepare |Y+> -> anc[%d]\n\
           \    measure %s %s Z anc[%d] -> m[%d]\n\
           \    measure X anc[%d] -> m[%d]\n\
           \    when m[%d]:\n\
           \      frame %s %s\n\
           \    when m[%d]:\n\
           \      frame %s %s\n"
           a letter q a (2 * a) a
           ((2 * a) + 1)
           (2 * a) letter q
           ((2 * a) + 1)
           letter q)
       [ (0, 0); (1, 1); (0, 2) ])

let rot neg e axis =
  Printf.sprintf
    "ppmrot(%spi/2^(%s)) %s with tSynth[%s] magic states anc[0,synthAnc[%s]) c[0,synthBits[%s])\n"
    (if neg then "-" else "")
    e axis e e e

(* A window-controlled data operation that does not commute with the next window's: a CX then a phase. *)
let multiplication =
  "gadget mulWindow(w, eBase, eWin, m, dataBase):\n  for 0 <= i < w:\n" ^ "    "
  ^ rot false "m+i+3" "Z q[eBase+i+eWin·w] Z q[dataBase]"
  ^ "    "
  ^ rot true "m+i+3" "Z q[eBase+i+eWin·w]"
  ^ "    " ^ rot true "m+i+3" "Z q[dataBase]" ^ "    "
  ^ rot false "i+2" "X q[dataBase+1] Z q[eBase+i+eWin·w]"
  ^ "    " ^ rot true "i+2" "X q[dataBase+1]" ^ "    "
  ^ rot true "i+2" "Z q[eBase+i+eWin·w]"
  ^ "\n\
     gadget modexp(w, eBase, numM, dataBase):\n\
    \  for 0 <= m < numM:\n\
    \    mulWindow(w, eBase, m, m, dataBase) @ id()\n"

let hadamards = "gadget hadamards(base, n):\n  for 0 <= i < n:\n" ^ hseq "q[base+i]" ^ "\n"

let read_ladder =
  "gadget read(wExp, expWire, m, nA):\n  for 0 <= i < wExp:\n    for nA·((m·wExp)/nA) <= u < i+m·wExp:\n"
  ^ "      "
  ^ rot true "i+m·wExp-u+2" "Z q[expWire+u]"
  ^ "      "
  ^ rot true "i+m·wExp-u+2" "Z q[expWire+i+m·wExp]"
  ^ "      "
  ^ rot false "i+m·wExp-u+2" "Z q[expWire+u] Z q[expWire+i+m·wExp]"
  ^ hseq "q[expWire+i+m·wExp]"
  ^ "\ngadget iqft(expWire, nE, nA):\n  for 0 <= p < nE:\n    read(1, expWire, p, nA) @ id()\n\n"

let measure_all =
  "gadget expAllMeasure(wExp, expWire, numM, cb):\n\
  \  for 0 <= g < numM·wExp:\n\
  \    measure Z q[expWire+g] -> c[cb+g]\n\
  \    when c[cb+g]:\n\
  \      frame X q[expWire+g]\n\n"

(* The other readout's shape: the outcome also copied to a wire of its own *)
let measure_store =
  "gadget expStore(wExp, expWire, recBase, numM, cb):\n\
  \  for 0 <= g < numM·wExp:\n\
  \    measure Z q[expWire+g] -> c[cb+g]\n\
  \    when c[cb+g]:\n"
  ^ "      prepare |Y+> -> anc[3·g]\n\
    \      measure Z q[expWire+g] X q[g+recBase] Z anc[3·g] -> m[6·g]\n\
    \      measure X anc[3·g] -> m[6·g+1]\n\
    \      when m[6·g]:\n\
    \        frame Z q[expWire+g] X q[g+recBase]\n\
    \      when m[6·g+1]:\n\
    \        frame Z q[expWire+g] X q[g+recBase]\n\
    \      prepare |Y+> -> anc[3·g+1]\n\
    \      measure Z q[expWire+g] Z anc[3·g+1] -> m[6·g+2]\n\
    \      measure X anc[3·g+1] -> m[6·g+3]\n\
    \      when m[6·g+2]:\n\
    \        frame Z q[expWire+g]\n\
    \      when m[6·g+3]:\n\
    \        frame Z q[expWire+g]\n\
    \      frame Z q[expWire+g]\n\
    \      prepare |Y+> -> anc[3·g+2]\n\
    \      measure X q[g+recBase] Z anc[3·g+2] -> m[6·g+4]\n\
    \      measure X anc[3·g+2] -> m[6·g+5]\n\
    \      when m[6·g+4]:\n\
    \        frame X q[g+recBase]\n\
    \      when m[6·g+5]:\n\
    \        frame X q[g+recBase]\n\
    \      frame X q[g+recBase]\n\
    \      frame X q[expWire+g]\n\n"

let params = "params nE, nA, w, numM, dataBase, nData, expWire, recBase, cb, top\n"

let program store =
  params ^ hadamards ^ read_ladder ^ measure_all ^ measure_store ^ multiplication
  ^ "program[q: top, c: cb+nE+1]:\n\
    \  hadamards(expWire, nE) @ id()\n\
    \  frame X q[dataBase]\n\
    \  modexp(w, expWire, numM, dataBase) @ id()\n\
    \  iqft(expWire, nE, nA) @ id()\n"
  ^
  if store then "  expStore(1, expWire, recBase, nE, cb) @ id()\n"
  else "  expAllMeasure(1, expWire, nE, cb) @ id()\n"

let env ~ne ~na ~w ~store =
  let num_m = (ne + w - 1) / w in
  let exp_wire = 2 in
  let rec_base = exp_wire + ne in
  [
    ("nE", ne);
    ("nA", na);
    ("w", w);
    ("numM", num_m);
    ("dataBase", 0);
    ("nData", 2);
    ("expWire", exp_wire);
    ("recBase", rec_base);
    ("cb", 100);
    ("top", rec_base + if store then ne else 0);
  ]

let set ~semi ~recycle =
  Optional_passes.semiclassical_readout.cell := semi;
  Optional_passes.recycle_exponent.cell := recycle

let mutate_rotations f (file : qppm_file) =
  let rec go = function
    | App (a, b) -> App (go a, go b)
    | ForRange (v, a, b, p) -> ForRange (v, a, b, go p)
    | Cond (s, p) -> ( match f (Cond (s, p)) with Cond (s', p') -> Cond (s', go p') | x -> x)
    | x -> x
  in
  { file with gadgets = List.map (fun g -> { g with gbody = go g.gbody }) file.gadgets }

let () =
  let src = Qppm_parse.parse_file (program false) in
  List.iter
    (fun (ne, na, w) ->
      let e = env ~ne ~na ~w ~store:false in
      let nq = List.assoc "top" e in
      let tag = Printf.sprintf "nE=%d nA=%d w=%d" ne na w in
      let run' f ~seed = run f e ~nq ~anc:3 ~cb:100 ~bits:ne ~seed in
      let coherent, _ = run' src ~seed:1 in
      check (tag ^ ": the outcomes sum to one")
        (Float.abs (List.fold_left (fun m (p, _) -> m +. p) 0. coherent -. 1.) < 1e-9);
      check
        (tag ^ ": a nontrivial distribution")
        (List.exists (fun (p, _) -> Float.abs (p -. (1. /. float_of_int (1 lsl ne))) > 1e-3) coherent);
      let coherent2, _ = run' src ~seed:2 in
      check (tag ^ ": the written-out H does not depend on its records") (agree coherent coherent2);
      set ~semi:true ~recycle:false;
      let semi, r = Semiclassical_readout.apply src in
      check (tag ^ ": recognised") (r.readouts = 1 && r.recycled = 0);
      let semi_out, _ = run' semi ~seed:3 in
      check (tag ^ ": semiclassical = coherent") (agree coherent semi_out);
      (* the same bit gadget with a wrong angle *)
      let wrong =
        mutate_rotations
          (function
            | Cond (s, PpmRot r) -> Cond (s, PpmRot { r with pexp = Add (r.pexp, Gexpr.Lit 1) }) | x -> x)
          semi
      in
      let dropped = mutate_rotations (function Cond (_, PpmRot _) -> Nop | x -> x) semi in
      if ne > 1 && na > 1 then begin
        check (tag ^ ": a wrong angle differs") (not (agree coherent (fst (run' wrong ~seed:3))));
        check (tag ^ ": a dropped guard differs") (not (agree coherent (fst (run' dropped ~seed:3))))
      end;
      set ~semi:true ~recycle:true;
      let re, r = Semiclassical_readout.apply src in
      check (tag ^ ": recycled") (r.readouts = 1 && r.recycled = 1);
      check
        (tag ^ ": the coherent gadgets are gone")
        (find_gadget re "iqft" = None
        && find_gadget re "read" = None
        && find_gadget re "modexp" = None
        && find_gadget re "expAllMeasure" = None);
      let re_out, touched = run' re ~seed:4 in
      check (tag ^ ": recycled = coherent") (agree coherent re_out);
      let expw = List.assoc "expWire" e in
      let highest = Hashtbl.fold (fun k () m -> max k m) touched 0 in
      check (tag ^ ": only one window of the exponent's wires") (highest < expw + w))
    [ (3, 3, 1); (3, 2, 2); (4, 2, 2); (4, 3, 3); (5, 3, 2) ];
  (* the readout whose outcome is also copied to a wire of its own, in its own gadget's locals *)
  let src = Qppm_parse.parse_file (program true) in
  List.iter
    (fun (ne, na, w) ->
      let e = env ~ne ~na ~w ~store:true in
      let nq = List.assoc "top" e in
      let tag = Printf.sprintf "store nE=%d nA=%d w=%d" ne na w in
      let run' f ~seed = run f e ~nq ~anc:3 ~cb:100 ~bits:ne ~seed in
      let coherent, _ = run' src ~seed:1 in
      set ~semi:true ~recycle:true;
      let re, r = Semiclassical_readout.apply src in
      check (tag ^ ": recycled") (r.readouts = 1 && r.recycled = 1);
      check (tag ^ ": recycled = coherent, with the copies") (agree coherent (fst (run' re ~seed:5))))
    [ (3, 2, 2); (4, 2, 2) ];
  (* the copy dropped: the same outcome distribution, and the wires it held are never touched *)
  (let e = env ~ne:4 ~na:2 ~w:2 ~store:true in
   let nq = List.assoc "top" e in
   let run' f ~seed = run f e ~nq ~anc:3 ~cb:100 ~bits:4 ~seed in
   let coherent, _ = run' src ~seed:1 in
   set ~semi:true ~recycle:true;
   Optional_passes.drop_read_copies.cell := true;
   let re, r = Semiclassical_readout.apply src in
   check "copy dropped" (r.copies = 1);
   let out, touched = run' re ~seed:6 in
   check "the outcomes keep their probabilities"
     (List.for_all2 (fun (p, _) (q, _) -> Float.abs (p -. q) < 1e-9) coherent out);
   let highest = Hashtbl.fold (fun k () m -> max k m) touched 0 in
   check "no record wire touched" (highest < List.assoc "recBase" e);
   (* a program that names the wires elsewhere keeps the copy *)
   let kept = Qppm_parse.parse_file (program true ^ "  frame X q[recBase]\n") in
   let _, r = Semiclassical_readout.apply kept in
   check "a copy read later stays" (r.readouts = 1 && r.copies = 0);
   Optional_passes.drop_read_copies.cell := false);
  (* shapes that differ stay coherent *)
  let unchanged name source =
    set ~semi:true ~recycle:true;
    let f = Qppm_parse.parse_file source in
    let g, r = Semiclassical_readout.apply f in
    check (name ^ ": not recognised") (r.readouts = 0);
    check (name ^ ": unchanged") (g = f)
  in
  let body =
    "program[q: top, c: cb+nE+1]:\n  hadamards(expWire, nE) @ id()\n  iqft(expWire, nE, nA) @ id()\n"
  in
  unchanged "a readout of a different width"
    (params ^ hadamards ^ read_ladder ^ measure_all ^ body ^ "  expAllMeasure(1, expWire, nE+1, cb) @ id()\n");
  unchanged "something between the transform and the readout"
    (params ^ hadamards ^ read_ladder ^ measure_all ^ body
   ^ "  frame X q[dataBase]\n  expAllMeasure(1, expWire, nE, cb) @ id()\n");
  unchanged "a rotation of the wrong sign"
    (params ^ hadamards
   ^ "gadget read(wExp, expWire, m, nA):\n  for 0 <= i < wExp:\n    for nA·((m·wExp)/nA) <= u < i+m·wExp:\n"
   ^ "      "
    ^ rot false "i+m·wExp-u+2" "Z q[expWire+u]"
    ^ "      "
    ^ rot true "i+m·wExp-u+2" "Z q[expWire+i+m·wExp]"
    ^ "      "
    ^ rot false "i+m·wExp-u+2" "Z q[expWire+u] Z q[expWire+i+m·wExp]"
    ^ hseq "q[expWire+i+m·wExp]"
    ^ "\ngadget iqft(expWire, nE, nA):\n  for 0 <= p < nE:\n    read(1, expWire, p, nA) @ id()\n\n"
    ^ measure_all ^ body ^ "  expAllMeasure(1, expWire, nE, cb) @ id()\n");
  set ~semi:false ~recycle:false;
  Printf.printf "semiclassical readout: %d checks passed\n" !checked
