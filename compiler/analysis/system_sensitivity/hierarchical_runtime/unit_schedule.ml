(* The longest path, one unit: its earliest starts, and the length it takes alone. *)

open Gap_floor
open Unit_forms

(* Earliest starts of a form from entry ready ticks of its globals, the ready
   tick [local] of its other wires and every event, and the entry marks of each
   record ([seed_w] write, [seed_a] access), and the check of given starts.
   Returns starts, the finish on each global, each record's latest write and
   access finish in the unit (min_int when none), and the latest finish. *)
let schedule ?(local = 0) f ~entry ~(seed_w : int array) ~(seed_a : int array) ~(given : int array option) =
  let n = Array.length f.events in
  let wire = Hashtbl.create 64 in
  Array.iteri (fun k c -> Hashtbl.replace wire c entry.(k)) f.globals;
  (* The first start on each wire private to the unit. *)
  let first = Hashtbl.create 16 in
  let written = Array.copy seed_w and read = Array.copy seed_a in
  let wfin = Array.make f.nrecords min_int and afin = Array.make f.nrecords min_int in
  (* A wire private to the unit (a fresh ancilla) is ready at [local]. *)
  let clock_wire q = Option.value ~default:local (Hashtbl.find_opt wire q) in
  let starts = Array.make n 0 and latest = ref 0 in
  Array.iteri
    (fun i (e : Prog_events.event) ->
      let r = ref local in
      Array.iter (fun q -> r := imax !r (clock_wire q)) e.quantum;
      Array.iter (fun x -> r := imax !r written.(x)) e.reads;
      Array.iter (fun x -> r := imax !r (imax written.(x) read.(x))) e.writes;
      let s =
        match given with
        | None -> !r
        | Some g ->
            if g.(i) < !r then
              fail
                (Printf.sprintf "%s: event %d (%s) starts at %d before its dependencies allow (%d)" f.label i
                   e.gate g.(i) !r);
            g.(i)
      in
      starts.(i) <- s;
      Array.iter
        (fun q -> if (not (Hashtbl.mem first q)) && not (Hashtbl.mem wire q) then Hashtbl.add first q s)
        e.quantum;
      let fin = s + f.dur.(i) in
      latest := imax !latest fin;
      Array.iter (fun q -> Hashtbl.replace wire q fin) e.quantum;
      Array.iter
        (fun x ->
          read.(x) <- imax read.(x) fin;
          afin.(x) <- imax afin.(x) fin)
        e.reads;
      Array.iter
        (fun x ->
          written.(x) <- fin;
          read.(x) <- fin;
          wfin.(x) <- imax wfin.(x) fin;
          afin.(x) <- imax afin.(x) fin)
        e.writes)
    f.events;
  let life = Hashtbl.fold (fun q s acc -> acc + (Hashtbl.find wire q - s)) first 0 in
  (starts, Array.map clock_wire f.globals, wfin, afin, !latest, life)

let alone lp id =
  let f = Hashtbl.find lp.forms id in
  if f.alone < 0 then begin
    let z = Array.make f.nrecords 0 in
    let _, _, _, _, latest, _ =
      schedule f ~entry:(Array.make (Array.length f.globals) 0) ~seed_w:z ~seed_a:z ~given:None
    in
    f.alone <- latest
  end;
  f.alone
