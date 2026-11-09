(* `zone-to-use` (Zone_to_use, CainXu2026 F22): an address zone every window shares, sized to one window's zone.
   - on the toy below three windows share one zone of two wires' stride: the zone's 12 wires become 4, the base above
     it moves down by 8, and the register shrinks from 15 wires to 7;
   - the moved program writes the same records as the original, seed by seed, on the state vector;
   - the reservation `nw*zoneStride(w)` is restated as `zoneStride(w)` wherever it is written, and a lone
     `zoneStride(w)` is left alone;
   - controls: a `zoneBase` that reads its window, a window that touches past one stride, and an address that does
     not go through its base each leave the program as it was;
   - options off, the pass is not run. *)
open Formalrv_compile
open Qppm_ast

let fails = ref 0
let check what ok = if not ok then (incr fails; Printf.printf "FAIL %s\n" what) else Printf.printf "ok   %s\n" what

let toy ?(zone_base = "z") ?(window = "2*w") ?(tail = "  measure Z q[accBase+1] -> c[61]") () = String.concat "\n"
    [ "params w, nw, addrZone, accBase, top"
    ; ""
    ; "define zoneBase(z, w, k) = " ^ zone_base
    ; "define zoneStride(w) = 2*w"
    ; ""
    ; "spec win:"
    ; "  requires  0 < w  ∧  zoneBase(z, w, k) + zoneStride(w) ≤ a"
    ; "spec program:"
    ; "  requires  0 < w  ∧  addrZone + nw*zoneStride(w) ≤ accBase  ∧  accBase + 2 ≤ top"
    ; ""
    ; "gadget win(z, w, k, a):"
    ; "  for 0 <= i < " ^ window ^ ":"
    ; "    measure Z q[z+i] Z q[a] -> c[k*2*w+i]"
    ; "program[q: top, c: 64]:"
    ; "  measure X q[accBase] -> c[60]"
    ; "  for 0 <= k < nw:"
    ; "    win(addrZone, w, k, accBase) @ id()"
    ; tail
    ; "" ]

let point = [ ("w", 2); ("nw", 3); ("addrZone", 1); ("accBase", 13); ("top", 15) ]

let records file seed =
  let st = Qppm_statevector.create seed in
  Qppm_statevector.run st file point (Option.get file.prog_body);
  List.sort compare (List.of_seq (Hashtbl.to_seq st.Qppm_statevector.records))

let run_pass text =
  Zone_to_use.point := point;
  let file = Qppm_parse.parse_file text in
  let text', out, r = Zone_to_use.apply ~source:text file in
  (file, text', out, r)

let contains s sub =
  let n = String.length s and k = String.length sub in
  let rec go i = i + k <= n && (String.sub s i k = sub || go (i + 1)) in
  go 0

let () =
  let text = toy () in
  let src, text', out, r = run_pass text in
  check "the zone is found: addrZone, 12 wires, a stride of 4, 4 used"
    (r.Zone_to_use.zone = "addrZone" && r.reserved = 12 && r.stride = 4 && r.used = 4);
  check "the register shrinks: 15 wires to 7" (r.before = 15 && r.after = 7);
  check "the program header reads the new size" (out.prog_qubits = Some (Gexpr.Lit 7));
  let same = ref 0 and n = 64 in
  for seed = 1 to n do if records src seed = records out seed then incr same done;
  check "seed by seed, the moved program writes the original's records" (!same = n);
  (* control: the first readout one wire off its moved register; the windows then read a |0> wire *)
  let off = match out.prog_body with
    | Some (App (MeasP ([ x ], s), rest)) -> { out with prog_body = Some (App (MeasP ([ { x with qubit = Gexpr.Add (x.qubit, Gexpr.Lit 1) } ], s), rest)) }
    | _ -> out in
  let differ = ref 0 in
  for seed = 1 to n do if records src seed <> records off seed then incr differ done;
  check "control: a wire off its register changes the records" (off != out && !differ > 0);
  check "the reservation is restated: nw*zoneStride(w) -> zoneStride(w)"
    (r.restated = 1 && contains text' "addrZone + zoneStride(w) ≤ accBase" && not (contains text' "nw*zoneStride"));
  check "a lone zoneStride(w) is left alone" (contains text' "zoneBase(z, w, k) + zoneStride(w) ≤ a");
  check "one_zone restates every multiplier, spaced or not"
    (fst (Zone_to_use.one_zone "az + nwm * zoneStride(we, wm) ≤ ab ∧ x = nw*zoneStride(w)")
     = "az + zoneStride(we, wm) ≤ ab ∧ x = zoneStride(w)");
  (* controls *)
  let _, _, out1, r1 = run_pass (toy ~zone_base:"z + k*zoneStride(w)" ()) in
  check "control: a zoneBase that reads its window leaves the program" (out1.prog_qubits <> Some (Gexpr.Lit 7) && r1.restated = 0);
  let _, _, out2, r2 = run_pass (toy ~window:"2*w + 1" ()) in
  check "control: a window past one stride leaves the program" (r2.used = 5 && out2.prog_qubits <> Some (Gexpr.Lit 7));
  let _, _, out3, r3 = run_pass (toy ~tail:"  measure Z q[14] -> c[61]" ()) in
  check "control: an address that does not go through its base leaves the program"
    (out3.prog_qubits <> Some (Gexpr.Lit 7) && r3.restated = 0);
  check "options off: the pass is not enabled" (not (Zone_to_use.enabled ()));
  if !fails > 0 then (Printf.printf "zone_to_use: %d failures\n" !fails; exit 1)
  else print_endline "zone_to_use: all checks passed"
