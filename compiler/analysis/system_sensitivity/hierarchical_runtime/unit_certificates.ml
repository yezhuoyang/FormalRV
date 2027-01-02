(* The longest path: the certificate of one unit, its starts relative to its base. *)

open Gap_floor
open Unit_forms

(* Content-addressed: an edited stage, input or duration misses its certificate. *)
let key_of (f : form) seen = Digest.to_hex (Digest.string (Marshal.to_string (f.digest, seen) []))

(* Beside a generation: the generator's certificate, waited for until it is
   stored or the generation is over; kept as taken. *)
let from_generator lp (feed : feed) key =
  let rec wait () =
    match Hashtbl.find_opt feed.table key with
    | Some certificate -> Some certificate
    | None when feed.over -> None
    | None ->
        Condition.wait feed.made feed.lock;
        wait ()
  in
  let found = Mutex.protect feed.lock wait in
  Option.iter (Hashtbl.replace lp.certificates key) found;
  found

(* The starts to check, [None] in a generation; refused when a check has no
   certificate for the unit. *)
let given lp (f : form) key ~base =
  match lp.mode with
  | `Generate -> None
  | `Check -> (
      let found =
        match (Hashtbl.find_opt lp.certificates key, lp.feed) with
        | (Some _ as found), _ -> found
        | None, Some feed -> from_generator lp feed key
        | None, None -> None
      in
      match found with
      | Some certificate ->
          lp.checked <- lp.checked + 1;
          Some (Array.map (fun t -> t + base) (Runtime_store.decode certificate))
      | None ->
          fail
            ("no certificate for a unit of " ^ f.label
           ^ " (stale certificate or edited stage, inputs or services)"))

(* In a generation, the starts found; a check beside it may wait for them. *)
let store lp key ~base starts =
  if lp.mode = `Generate then begin
    let certificate = Runtime_store.encode (Array.map (fun t -> t - base) starts) in
    match lp.feed with
    | None -> Hashtbl.replace lp.certificates key certificate
    | Some feed ->
        Mutex.protect feed.lock (fun () ->
            Hashtbl.replace lp.certificates key certificate;
            Condition.broadcast feed.made)
  end
