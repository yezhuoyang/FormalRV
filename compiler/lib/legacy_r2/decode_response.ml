(* Relative deadlines over immutable scheduling occurrences. A saved local region
   moves as one unit, so its internal event offsets stay part of the obligation. *)
type event = { owner : int; relative_finish : int; original_finish : int;
  writes : string list; reads : string list }
type edge = { producer : event; consumer : event; allowance : int }
exception Invalid of string

let infer events =
  let writers = Hashtbl.create (List.length events) in
  let edges = ref [] in
  List.iter (fun event ->
    List.iter (fun key ->
      if Hashtbl.mem writers key then
        raise (Invalid ("duplicate syndrome producer: " ^ key));
      Hashtbl.add writers key event) event.writes;
    List.iter (fun key ->
      let producer = match Hashtbl.find_opt writers key with
        | Some producer -> producer
        | None -> raise (Invalid ("syndrome response needs a local producer contract: " ^ key)) in
      if event.original_finish < producer.original_finish then
        raise (Invalid ("negative source syndrome response: " ^ key));
      edges := {producer;consumer=event;
        allowance=event.original_finish-producer.original_finish} :: !edges) event.reads) events;
  List.rev !edges

(* Check ordering before subtraction: an early/invalid consumer must
   never look like a successful zero-delay obligation. Arithmetic is checked by
   the scheduling caller before supplying completion timestamps. *)
let preserved finish edges = List.for_all (fun edge ->
  let produced = finish edge.producer and consumed = finish edge.consumer in
  produced <= consumed && consumed-produced <= edge.allowance) edges
