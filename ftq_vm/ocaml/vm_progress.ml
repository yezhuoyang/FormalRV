(* FORMALRV_VM_PROGRESS_EVERY=S (diagnostics only; no verdict depends on it): every S cpu seconds,
   one line on stderr,

     PROGRESS ~P% cpu=Ts  zhRecycled > @12 4/5 > for m 380/1010 > gMultiplicationRwLoaded > ...

   the walk's frontier, outermost first: a gadget being walked (its name), a body (`@line`, the node
   it is at, of how many) or a loop's index range (`for v`, the trips before the region being
   walked, of the loop's trips).  P is an estimate, mixed-radix over the frames: a frame's finished
   share, plus the share of the part in progress (one node of a body, the region of a loop) times
   the frames inside it.  The regions of a loop are walked in index order, so the trips before a
   region are finished.  It assumes the nodes of a body, and the trips of a loop, cost alike, and a
   region walked again after a split starts its inner frames over: a sign of life and of position,
   not a forecast.  The frames are kept only when the variable is set; nothing here is read by the
   walk. *)

let every = Option.bind (Sys.getenv_opt "FORMALRV_VM_PROGRESS_EVERY") float_of_string_opt
let on = every <> None

type kind = Gadget | Body | Range
type frame = { kind : kind; label : string; total : float; mutable finished : float; mutable part : float }

let frames : frame list ref = ref []

(* the VM's latest time probe: the check or loop it is in when a statement takes long *)
let phase = ref ""
let next = ref (Option.value ~default:0. every)

(* set below, once the line can be written; called at every frame's entry and by the walk *)
let tick_ref : (unit -> unit) ref = ref (fun () -> ())
let tick () = !tick_ref ()

let within kind (label : string) (total : int) (f : unit -> 'a) : 'a =
  if not on then f ()
  else begin
    let saved = !frames in
    let total = float_of_int (max 1 total) in
    frames := { kind; label; total; finished = 0.; part = total } :: saved;
    tick ();
    Fun.protect ~finally:(fun () -> frames := saved) f
  end

(* a gadget's walk *)
let gadget (name : string) (f : unit -> 'a) : 'a = within Gadget name 1 f

(* Coverage: the listing's statements, and those the walk has reached at least once.  It only
   grows; a body walked again (a reused summary is not walked) adds nothing. *)
let statements = ref 0
let reached : (int, unit) Hashtbl.t = Hashtbl.create 4096
let set_statements n = statements := n

(* List.iter over a body's nodes, each node a part of the body's frame; [line] names a node's
   statement for the coverage *)
let iter (label : string) ~(line : 'a -> int) (f : 'a -> unit) (nodes : 'a list) : unit =
  if not on then List.iter f nodes
  else
    within Body label (List.length nodes) (fun () ->
        List.iteri
          (fun i x ->
            (match !frames with
            | fr :: _ ->
                fr.finished <- float_of_int i;
                fr.part <- 1.
            | [] -> ());
            Hashtbl.replace reached (line x) ();
            f x)
          nodes)

(* a loop's walk over its [trips] trips; [region] marks the part in progress *)
let range (label : string) (trips : int) (f : unit -> 'a) : 'a = within Range label trips f

let region ~(before : int) ~(width : int) : unit =
  if on then
    match !frames with
    | fr :: _ when fr.kind = Range ->
        fr.finished <- float_of_int before;
        fr.part <- float_of_int width
    | _ -> ()

let estimate () : float =
  fst
    (List.fold_left
       (fun (acc, scale) fr ->
         (acc +. (scale *. Float.min fr.finished fr.total /. fr.total), scale *. fr.part /. fr.total))
       (0., 1.) (List.rev !frames))

let show fr =
  match fr.kind with
  | Gadget -> fr.label
  | Body -> Printf.sprintf "%s %.0f/%.0f" fr.label (fr.finished +. 1.) fr.total
  | Range -> Printf.sprintf "%s %.0f/%.0f" fr.label fr.finished fr.total

(* the outermost 8 frames and the innermost 6: where the walk is, and what it is doing *)
let frontier () : string =
  let fs = List.rev !frames in
  let n = List.length fs in
  if n <= 14 then String.concat " > " (List.map show fs)
  else
    String.concat " > " (List.map show (List.filteri (fun i _ -> i < 8) fs))
    ^ Printf.sprintf " > (%d) > " (n - 14)
    ^ String.concat " > " (List.map show (List.filteri (fun i _ -> i >= n - 6) fs))

let () =
  tick_ref :=
    fun () ->
      match every with
      | Some e when Sys.time () >= !next ->
          next := Sys.time () +. e;
          let r = Hashtbl.length reached in
          Printf.eprintf "PROGRESS statements %d/%d (%.1f%%) frames ~%.1f%% cpu=%.0fs in %s  %s\n%!" r
            !statements
            (if !statements = 0 then 0. else 100. *. float_of_int r /. float_of_int !statements)
            (100. *. estimate ())
            (Sys.time ())
            (if !phase = "" then "the walk" else !phase)
            (frontier ())
      | _ -> ()

(* from the VM's time probes, every 1024th: the line goes on during a long check *)
let probe (where : string) =
  if on then (
    phase := where;
    tick ())

let () =
  at_exit (fun () ->
      if on then
        Printf.eprintf "PROGRESS done statements %d/%d cpu=%.0fs\n%!" (Hashtbl.length reached) !statements
          (Sys.time ()))
