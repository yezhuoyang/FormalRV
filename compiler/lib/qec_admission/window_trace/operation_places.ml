(* Where an operation stands on a resource among the operations of one Pauli letter. *)

(* The place of an operation on a resource: the operations before its run, and how many of its signature (its
   kind and letter) came before it in the run.  Two stages that differ on a resource only by the order inside a
   run give every operation the same place, as long as the operations of one signature keep their order. *)
type place = {
  mutable total : int;
  mutable letter : char option;
  mutable start : int;
  mutable first : string option;
  mutable more : (string, int) Hashtbl.t option;
}

let rank (p : place) s =
  match (p.more, p.first) with
  | Some h, _ -> Option.value ~default:0 (Hashtbl.find_opt h s)
  | None, Some f when f = s -> 1
  | None, _ -> 0

let peek (places : (string, place) Hashtbl.t) x letter s =
  match Hashtbl.find_opt places x with
  | None -> (0, 0)
  | Some p -> if letter = None || p.letter <> letter then (p.total, 0) else (p.start, rank p s)

let step (places : (string, place) Hashtbl.t) x letter s =
  let p =
    match Hashtbl.find_opt places x with
    | Some p -> p
    | None ->
        let p = { total = 0; letter = None; start = 0; first = None; more = None } in
        Hashtbl.replace places x p;
        p
  in
  if letter = None || p.letter <> letter then begin
    p.start <- p.total;
    p.letter <- letter;
    p.first <- None;
    p.more <- None
  end;
  let k = rank p s in
  (match (p.more, p.first) with
  | Some h, _ -> Hashtbl.replace h s (k + 1)
  | None, None -> p.first <- Some s
  | None, Some f ->
      let h = Hashtbl.create 8 in
      Hashtbl.replace h f 1;
      Hashtbl.replace h s (k + 1);
      p.more <- Some h);
  p.total <- p.total + 1;
  (p.start, k)
