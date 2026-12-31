(* Loops against their trips written out: the gate of design T, the tail of a trip
   (docs/design/VM_PEAK_STAIRCASE.md, section 9), which is the VM's mode `--memory-tails`.

   usage: tail_loops VM [--seed N] [--count N] [--keep DIR] [--show]

   The VM charges the region of an `every` loop, and a call, by a summary. A program whose every
   request and release is a statement of its own, at its own time, is charged event by event: its
   `peak_qubits_upper_bound` is the largest number of qubits it holds at an instant. That program
   is the oracle here. From a fixed seed the test builds bodies (bands of ancilla qubits requested
   and released at offsets of a trip, an inner loop of short-lived bands, a band the trip keeps for
   a later statement to release), a period and a trip count, and writes each as

     loop.call    for 0 <= i < n every P ns: call cell(...)
     loop.inline  for 0 <= i < n every P ns: the body's statements
     flat.call    the n calls written out, each at its time
     flat.inline  every statement of every trip written out (the oracle)

   and runs the VM on each, with `--memory-tails` ("with the rule") and without. The statements of a
   trip stand in the same text order in every form (the VM takes the statements of one instant in
   text order; the written-out trips follow one another in trip order, an inner loop's trips where
   the loop stands). It fails, printing the listing, when
   - a form is not validated (a loop form refused with and without the rule for one and the same
     reason is counted and left out: nothing to compare), or its runtime is not the oracle's;
   - a form's peak is below the oracle's (the rule would under-count: unsound);
   - a form's peak with the rule is above its peak without it (the rule is never above the flat charge);
   - the oracle moves with the switch (a program without loops and calls has nothing to move);
   - a body whose level never rises after its first instant is not charged exactly the oracle's
     peak by every form (there the tail is the level itself).
   A body with a kept band has no call forms (a gadget hands storage back by other statements). *)

open Verdict_json

let machine =
  "machine { qubits: 1000000 total, factories: 2 total, max_parallel_gates: 100000 total, decoders: 2 total, \
   classical_data_bandwidth: 32 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 1000000 \
   qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, route_latency_ns: \
   1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }\n\
   spec factory:\n\
  \  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, \
   decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }\n"

(* One band of a trip: [size] qubits at offset [off] of the trip's block, requested at [req] and
   released at [rel] of the trip's clock. *)
type band = { size : int; off : int; req : int; rel : int }

(* A band the trip requests and keeps: the program releases it after the loop. The kept bands of
   the trips are tiled after the trips' blocks (the storage a loop hands on is one interval). *)
type kept = { ksize : int; kreq : int }

(* An inner loop of a trip: [trips] bands of [isize] qubits from offset [ioff], trip r requested at
   [at + r*every] and released [hold] later. *)
type inner = { trips : int; isize : int; ioff : int; at : int; every : int; hold : int }

type body = {
  bands : band list;
  inner : inner option;
  kept : kept option;
  width : int; (* the block of one trip *)
  span : int;
}

type case = { body : body; n : int; period : int }

let range base off size =
  let lo =
    if off = 0 then base else if base = "0" then string_of_int off else Printf.sprintf "%s + %d" base off
  in
  if size = 1 then Printf.sprintf "ancilla[%s]" lo
  else
    Printf.sprintf "ancilla[%s:%s]" lo
      (if base = "0" then string_of_int (off + size - 1) else Printf.sprintf "%s + %d" base (off + size - 1))

(* The statements of one trip at time [t0], its block at [base] (an expression or a number), with
   the inner loop as a loop ([expand] false) or written out; [indent] spaces before each. *)
let trip_statements ~indent ~expand ?kept_at (b : body) (base : string) (t0 : int) : string list =
  let pad = String.make indent ' ' in
  let band_lines =
    List.concat_map
      (fun (x : band) ->
        [
          ( x.req,
            Printf.sprintf "%s@%d ns request_ancilla count=%d %s" pad (t0 + x.req) x.size
              (range base x.off x.size) );
          ( x.rel,
            Printf.sprintf "%s@%d ns release_ancilla count=%d %s" pad (t0 + x.rel) x.size
              (range base x.off x.size) );
        ])
      b.bands
    @
    match (b.kept, kept_at) with
    | Some k, Some cells ->
        [ (k.kreq, Printf.sprintf "%s@%d ns request_ancilla count=%d %s" pad (t0 + k.kreq) k.ksize cells) ]
    | _ -> []
  in
  let inner_lines =
    match b.inner with
    | None -> []
    | Some l when expand ->
        (* The VM takes the statements of one instant in text order. The written-out trips of the
         inner loop therefore stand together where the loop stands in the body, in trip order, as
         the loop's own steps do: a statement of the body at an instant of theirs is before all of
         them or after all of them in both forms. *)
        [
          ( l.at,
            String.concat "\n"
              (List.concat
                 (List.init l.trips (fun r ->
                      let off = l.ioff + (r * l.isize) and t = l.at + (r * l.every) in
                      [
                        Printf.sprintf "%s@%d ns request_ancilla count=%d %s" pad (t0 + t) l.isize
                          (range base off l.isize);
                        Printf.sprintf "%s@%d ns release_ancilla count=%d %s" pad
                          (t0 + t + l.hold)
                          l.isize (range base off l.isize);
                      ]))) );
        ]
    | Some l ->
        let at k =
          if base = "0" then Printf.sprintf "%d*r + %d" l.isize (l.ioff + k)
          else Printf.sprintf "%s + %d*r + %d" base l.isize (l.ioff + k)
        in
        let cells =
          if l.isize = 1 then Printf.sprintf "ancilla[%s]" (at 0)
          else Printf.sprintf "ancilla[%s:%s]" (at 0) (at (l.isize - 1))
        in
        [
          ( l.at,
            Printf.sprintf
              "%sfor 0 <= r < %d every %d ns:\n\
               %s  @%d ns request_ancilla count=%d %s\n\
               %s  @%d ns release_ancilla count=%d %s"
              pad l.trips l.every pad (t0 + l.at) l.isize cells pad
              (t0 + l.at + l.hold)
              l.isize cells );
        ]
  in
  (* by the time of each statement (the inner loop: of its first trip), a stable sort: the same
     text order in the loop forms and in the written-out program *)
  List.map snd (List.stable_sort (fun (a, _) (b, _) -> compare a b) (band_lines @ inner_lines))

let has_kept (b : body) = b.kept <> None

(* The qubits a trip may hold at once, for the gadget's contract: every band and the inner loop's
   trips that are open together. *)
let cell_qubits (b : body) =
  List.fold_left (fun a (x : band) -> a + x.size) 0 b.bands
  + match b.inner with Some l -> l.isize * l.trips | None -> 0

let gadget (b : body) : string =
  let q = cell_qubits b in
  Printf.sprintf
    "spec cell:\n\
    \  resource { qubits: %d total, runtime: %d ns, gates: 0 total, factories: 0 total, decoders: 0 total, \
     classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: %d \
     qubits/us }\n\
     gadget cell[data: 0, ancilla: %d, c: 0, syndrome: 0](a) spans %d ns:\n\
     %s\n"
    q b.span q b.width b.span
    (String.concat "\n" (trip_statements ~indent:2 ~expand:false b "a" 0))

let program_head (c : case) : string =
  Printf.sprintf
    "spec program:\n\
    \  resource { qubits: 1000000 total, runtime: 100000000 ns }\n\
     program[data: 0, ancilla: %d, c: 0, syndrome: 0]:\n"
    ((c.n * c.body.width) + match c.body.kept with Some k -> c.n * k.ksize | None -> 0)

(* Trip i's kept band, as cells: from n*width + i*ksize. *)
let kept_cells (c : case) (i : int) : string option =
  Option.map (fun k -> range "0" ((c.n * c.body.width) + (i * k.ksize)) k.ksize) c.body.kept

let kept_cells_loop (c : case) : string option =
  Option.map
    (fun k ->
      let at j = Printf.sprintf "i*%d + %d" k.ksize ((c.n * c.body.width) + j) in
      if k.ksize = 1 then Printf.sprintf "ancilla[%s]" (at 0)
      else Printf.sprintf "ancilla[%s:%s]" (at 0) (at (k.ksize - 1)))
    c.body.kept

(* After the loop: the kept band of every trip is released, one statement each. *)
let releases (c : case) : string list =
  let t = ((c.n - 1) * c.period) + c.body.span + 1000 in
  match c.body.kept with
  | None -> []
  | Some k ->
      List.init c.n (fun i ->
          Printf.sprintf "  @%d ns release_ancilla count=%d %s" t k.ksize (Option.get (kept_cells c i)))

let loop_call (c : case) =
  machine ^ gadget c.body ^ program_head c
  ^ Printf.sprintf "  for 0 <= i < %d every %d ns:\n    @0 ns call cell(i*%d)\n" c.n c.period c.body.width

let loop_inline (c : case) =
  machine ^ program_head c
  ^ Printf.sprintf "  for 0 <= i < %d every %d ns:\n" c.n c.period
  ^ String.concat "\n"
      (trip_statements ~indent:4 ~expand:false ?kept_at:(kept_cells_loop c) c.body
         (Printf.sprintf "i*%d" c.body.width) 0)
  ^ "\n"
  ^ match releases c with [] -> "" | l -> String.concat "\n" l ^ "\n"

let flat_call (c : case) =
  machine ^ gadget c.body ^ program_head c
  ^ String.concat ""
      (List.init c.n (fun i -> Printf.sprintf "  @%d ns call cell(%d)\n" (i * c.period) (i * c.body.width)))

(* every statement of every trip, trip i's block moved by i*width *)
let flat_inline (c : case) =
  machine ^ program_head c
  ^ String.concat "\n"
      (List.concat
         (List.init c.n (fun i ->
              let shifted =
                {
                  c.body with
                  bands =
                    List.map (fun (x : band) -> { x with off = x.off + (i * c.body.width) }) c.body.bands;
                  inner = Option.map (fun l -> { l with ioff = l.ioff + (i * c.body.width) }) c.body.inner;
                }
              in
              trip_statements ~indent:2 ~expand:true ?kept_at:(kept_cells c i) shifted "0" (i * c.period))))
  ^ "\n"
  ^ match releases c with [] -> "" | l -> String.concat "\n" l ^ "\n"

(* The bodies *)

let pick st l = List.nth l (Random.State.int st (List.length l))

let make_body st ~(decreasing : bool) ~(keep : bool) ~(with_inner : bool) : body =
  let k = 1 + Random.State.int st 4 in
  let off = ref 0 in
  let bands =
    List.init k (fun _ ->
        let size = 1 + Random.State.int st 60 in
        let req = if decreasing then 0 else 500 * Random.State.int st 9 in
        let rel = req + 1000 + (500 * Random.State.int st 16) in
        let b = { size; off = !off; req; rel } in
        off := !off + size;
        b)
  in
  let kept =
    if keep then
      Some
        { ksize = 1 + Random.State.int st 12; kreq = (if decreasing then 0 else 500 * Random.State.int st 6) }
    else None
  in
  let inner =
    if not with_inner then None
    else begin
      let trips = 2 + Random.State.int st 5 and isize = 1 + Random.State.int st 8 in
      let hold = 1000 + (500 * Random.State.int st 4) in
      let every = pick st [ 250; 500; 1000; 2000 ] in
      let l =
        {
          trips;
          isize;
          ioff = !off;
          at = (if decreasing then 0 else 500 * Random.State.int st 6);
          every;
          hold;
        }
      in
      off := !off + (trips * isize);
      Some l
    end
  in
  let ends =
    List.map (fun (x : band) -> x.rel) bands
    @ (match inner with Some l -> [ l.at + ((l.trips - 1) * l.every) + l.hold ] | None -> [])
    @ match kept with Some k -> [ k.kreq + 1000 ] | None -> []
  in
  (* the trip ends with its last statement: the call forms then end when the written-out program does *)
  { bands; inner; kept; width = !off; span = List.fold_left max 1000 ends }

(* A body whose level never rises after its first instant: every request at 0, no inner loop. *)
let never_rises (b : body) =
  b.inner = None
  && List.for_all (fun (x : band) -> x.req = 0) b.bands
  && match b.kept with Some k -> k.kreq = 0 | None -> true

(* Running the VM *)

let environment extra =
  let dropped =
    [
      "FORMALRV_VM_MEMPROF";
      "FORMALRV_VM_DIAG";
      "FORMALRV_VM_ACTUAL_SERVICES";
      "FORMALRV_VM_ABSTRACT_TABLE_ARGS";
      "FORMALRV_VM_MEMORY_TAILS";
    ]
  in
  let starts prefix s =
    String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix
  in
  Array.of_list
    (List.filter
       (fun v -> not (List.exists (fun d -> starts (d ^ "=") v) dropped))
       (Array.to_list (Unix.environment ()))
    @ extra)

type verdict = { status : string; peak : int option; runtime : string; message : string }

let vm_verdict (vm : string) (dir : string) (name : string) (text : string) ~(rule : bool) : verdict =
  let listing = Filename.concat dir (name ^ ".sysprog") and out = Filename.concat dir (name ^ ".json") in
  write listing text;
  let fo = Unix.openfile out [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
  let null = Unix.openfile (if Sys.win32 then "NUL" else "/dev/null") [ Unix.O_WRONLY ] 0 in
  let pid =
    Unix.create_process_env vm
      (Array.of_list
         ([ vm; listing; "--json"; "--validate-resources" ] @ if rule then [ "--memory-tails" ] else []))
      (environment []) Unix.stdin fo null
  in
  Unix.close fo;
  Unix.close null;
  ignore (Unix.waitpid [] pid);
  let j =
    try parse_json (String.trim (read out)) with Bad m -> Obj [ ("status", Str ("no verdict: " ^ m)) ]
  in
  let text path = match field j path with Some (Str s) -> s | Some (Num s) -> s | _ -> "" in
  {
    status = text [ "status" ];
    peak =
      (match field j [ "peak_qubits_upper_bound" ] with Some (Num s) -> int_of_string_opt s | _ -> None);
    runtime = text [ "runtime_upper_bound_ns" ];
    message = text [ "message" ];
  }

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let seed = ref 20261012 and count = ref 120 and keep = ref None and show = ref false and vm = ref None in
  let rec parse = function
    | "--seed" :: v :: rest ->
        seed := int_of_string v;
        parse rest
    | "--count" :: v :: rest ->
        count := int_of_string v;
        parse rest
    | "--keep" :: v :: rest ->
        keep := Some v;
        parse rest
    | "--show" :: rest ->
        show := true;
        parse rest
    | v :: rest when !vm = None ->
        vm := Some v;
        parse rest
    | v :: _ ->
        Printf.eprintf
          "unknown argument %s\nusage: tail_loops VM [--seed N] [--count N] [--keep DIR] [--show]\n" v;
        exit 2
    | [] -> ()
  in
  parse args;
  let vm =
    match !vm with
    | Some v -> v
    | None ->
        prerr_endline "usage: tail_loops VM [--seed N] [--count N] [--keep DIR] [--show]";
        exit 2
  in
  let dir =
    match !keep with
    | Some d ->
        if not (Sys.file_exists d) then Sys.mkdir d 0o700;
        d
    | None ->
        let d = Filename.temp_file "tail_loops_" "" in
        Sys.remove d;
        Sys.mkdir d 0o700;
        d
  in
  let st = Random.State.make [| !seed |] in
  let failures = ref 0
  and exact = ref 0
  and lower = ref 0
  and equal_flat = ref 0
  and pairs = ref 0
  and refused = ref 0 in
  let fail name text what =
    incr failures;
    if !failures <= 5 then Printf.printf "FAIL %s: %s\n--- the listing\n%s---\n%!" name what text
  in
  for k = 0 to !count - 1 do
    (* a third of the bodies never rise after their first instant; a fifth keep a band; a third
       have an inner loop *)
    let decreasing = k mod 3 = 0 and keep_band = k mod 5 = 2 and with_inner = k mod 3 = 1 in
    let body = make_body st ~decreasing ~keep:keep_band ~with_inner in
    let n = 2 + Random.State.int st 8 in
    (* periods from far below the span (many trips in flight) to above it (none) *)
    let period = max 250 (250 * (1 + Random.State.int st (max 1 (body.span * 5 / 4 / 250)))) in
    let c = { body; n; period } in
    let name form = Printf.sprintf "case%03d.%s" k form in
    let oracle_text = flat_inline c in
    let oracle = vm_verdict vm dir (name "flat.inline") oracle_text ~rule:true in
    let oracle_off = vm_verdict vm dir (name "flat.inline.off") oracle_text ~rule:false in
    match (oracle.status, oracle.peak) with
    | "RESOURCE_VALIDATED", Some truth ->
        if oracle_off.peak <> oracle.peak || oracle_off.runtime <> oracle.runtime then
          fail (name "flat.inline") oracle_text
            (Printf.sprintf "the written-out program moves with the switch: peak %s with the rule, %s without"
               (match oracle.peak with Some p -> string_of_int p | None -> "?")
               (match oracle_off.peak with Some p -> string_of_int p | None -> "?"));
        let forms =
          [ ("loop.inline", loop_inline c) ]
          @ if has_kept body then [] else [ ("loop.call", loop_call c); ("flat.call", flat_call c) ]
        in
        List.iter
          (fun (form, text) ->
            incr pairs;
            let on = vm_verdict vm dir (name form) text ~rule:true
            and off = vm_verdict vm dir (name (form ^ ".off")) text ~rule:false in
            match (on.status, on.peak, off.status, off.peak) with
            | "RESOURCE_VALIDATED", Some p, "RESOURCE_VALIDATED", Some h ->
                if on.runtime <> oracle.runtime then
                  fail (name form) text
                    (Printf.sprintf "runtime %s, the written-out program's is %s" on.runtime oracle.runtime)
                else if p < truth then
                  fail (name form) text
                    (Printf.sprintf "UNSOUND: peak %d is below the written-out program's %d" p truth)
                else if p > h then
                  fail (name form) text (Printf.sprintf "peak %d with the rule is above %d without it" p h)
                else if never_rises body && p <> truth then
                  fail (name form) text
                    (Printf.sprintf
                       "a body that never rises after its first instant is charged %d, the written-out \
                        program holds %d"
                       p truth)
                else begin
                  if p = truth then incr exact;
                  if p < h then incr lower;
                  if h = truth then incr equal_flat;
                  if !show then
                    Printf.printf "%s n=%d period=%d span=%d: written out %d, with the rule %d, without %d\n"
                      (name form) n period body.span truth p h
                end
            | s, None, s', None when s = s' && on.message = off.message && s <> "RESOURCE_VALIDATED" ->
                (* a loop form the VM refuses with and without the rule, for the same reason (its
              checks of a loop's addresses are stricter than those of the trips written out):
              nothing to compare, counted *)
                incr refused
            | _ ->
                fail (name form) text
                  (Printf.sprintf "not validated: with the rule %s %s; without %s %s" on.status on.message
                     off.status off.message))
          forms
    | _ ->
        fail (name "flat.inline") oracle_text
          (Printf.sprintf "the written-out program is not validated: %s %s" oracle.status oracle.message)
  done;
  if !keep = None then begin
    Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with Sys_error _ -> ()) (Sys.readdir dir);
    try Sys.rmdir dir with Sys_error _ -> ()
  end;
  Printf.printf
    "tail loops: %d bodies, %d loop and call forms against their trips written out (seed %d): %d charged \
     exactly the written-out peak, %d charged less with the rule than without, %d already exact without it, \
     %d refused with and without the rule; %d failures\n"
    !count !pairs !seed !exact !lower !equal_flat !refused !failures;
  if !failures > 0 then exit 1
