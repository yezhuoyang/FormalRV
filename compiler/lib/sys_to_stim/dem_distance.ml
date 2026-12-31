(* The graph-like distance of a Stim detector error model (docs/design/STIM_LER_EXPORT.md, section 7):
   the fewest graph-like error components whose detectors cancel and whose observables do not.

   The model is read from `stim analyze_errors --decompose_errors` text: each `error(p)` line is split
   at `^` into components; a component with one detector is an edge to the boundary, with two an edge
   between them. An error of no detector and an observable is an undetectable logical error by itself;
   a component of no detector inside a decomposed error is left out, as Stim leaves it out (Stim writes
   one when the error's other components already carry the observables it lacks). A breadth-first
   search over (node, observable parity) from the boundary finds the shortest path back to the
   boundary with odd parity. Counting components, not faults, this is the distance Stim's
   `shortest_graphlike_error` reports: an upper bound on the circuit distance, exact for errors that
   decompose into single components.

   Entry points: [parse], [distance]. *)

exception Dem_error of string

type component = { dets : int list; obs : int } (* observable bitmask *)

type model = {
  detectors : int;
  observables : int;
  components : component list;
  hyperedges : int; (* components with more than two detectors, left out of the search *)
}

let parse (text : string) : model =
  let shift = ref 0 and max_det = ref (-1) and max_obs = ref (-1) and comps = ref [] and hyper = ref 0 in
  let targets s = List.filter (( <> ) "") (String.split_on_char ' ' (String.trim s)) in
  let read_target t =
    let num p = int_of_string (String.sub t 1 (String.length t - 1)) + p in
    match t.[0] with
    | 'D' ->
        let d = num !shift in
        max_det := max !max_det d;
        `D d
    | 'L' ->
        let l = num 0 in
        max_obs := max !max_obs l;
        `L l
    | _ -> raise (Dem_error ("unknown target " ^ t))
  in
  List.iter
    (fun raw ->
      let s = String.trim raw in
      (* the targets after the instruction's name and its arguments, if any *)
      let after_paren s =
        match String.index_opt s ')' with
        | Some k -> String.sub s (k + 1) (String.length s - k - 1)
        | None -> (
            match String.index_opt s ' ' with Some k -> String.sub s k (String.length s - k) | None -> "")
      in
      if s = "" || s.[0] = '#' then ()
      else if String.length s >= 6 && String.sub s 0 5 = "error" && (s.[5] = '(' || s.[5] = '[') then
        let parts = String.split_on_char '^' (after_paren s) in
        List.iter
          (fun part ->
            let ds, obs =
              List.fold_left
                (fun (ds, obs) t ->
                  match read_target t with `D d -> (d :: ds, obs) | `L l -> (ds, obs lxor (1 lsl l)))
                ([], 0) (targets part)
            in
            if List.length ds > 2 then incr hyper
            else if ds <> [] || List.length parts = 1 then comps := { dets = List.rev ds; obs } :: !comps)
          parts
      else if String.length s >= 8 && String.sub s 0 8 = "detector" && (String.length s = 8 || s.[8] <> '_')
      then List.iter (fun t -> ignore (read_target t)) (targets (after_paren s))
      else if String.length s >= 18 && String.sub s 0 18 = "logical_observable" then
        List.iter (fun t -> ignore (read_target t)) (targets (after_paren s))
      else if String.length s >= 15 && String.sub s 0 15 = "shift_detectors" then begin
        match List.rev (targets (after_paren s)) with k :: _ -> shift := !shift + int_of_string k | [] -> ()
      end
      else if String.length s >= 6 && String.sub s 0 6 = "repeat" then
        raise (Dem_error "repeat blocks are not read; analyze a circuit without REPEAT")
      else raise (Dem_error ("unknown line: " ^ s)))
    (String.split_on_char '\n' text);
  { detectors = !max_det + 1; observables = !max_obs + 1; components = List.rev !comps; hyperedges = !hyper }

(* The graph-like distance, or None when no component flips an observable. *)
let distance (m : model) : int option =
  if m.observables = 0 then None
  else if List.exists (fun c -> c.dets = [] && c.obs <> 0) m.components then Some 1
  else begin
    let boundary = m.detectors in
    let nodes = m.detectors + 1 in
    let masks = 1 lsl m.observables in
    let adj = Array.make nodes [] in
    List.iter
      (fun c ->
        match c.dets with
        | [ a ] ->
            adj.(a) <- (boundary, c.obs) :: adj.(a);
            adj.(boundary) <- (a, c.obs) :: adj.(boundary)
        | [ a; b ] ->
            adj.(a) <- (b, c.obs) :: adj.(a);
            adj.(b) <- (a, c.obs) :: adj.(b)
        | _ -> ())
      m.components;
    let dist = Array.make (nodes * masks) (-1) in
    let q = Queue.create () in
    let key n k = (n * masks) + k in
    dist.(key boundary 0) <- 0;
    Queue.add (boundary, 0) q;
    let best = ref None in
    while !best = None && not (Queue.is_empty q) do
      let n, k = Queue.pop q in
      let d = dist.(key n k) in
      List.iter
        (fun (n', o) ->
          let k' = k lxor o in
          if n' = boundary && k' <> 0 then (if !best = None then best := Some (d + 1))
          else if dist.(key n' k') < 0 then (
            dist.(key n' k') <- d + 1;
            Queue.add (n', k') q))
        adj.(n)
    done;
    !best
  end
