(* Branchwise regression of the authored shared compact lookup.  This checks
   each column of every small Kraus operator, including its sign, against the
   ideal ANF lookup; basis probabilities alone would miss a phase bug. *)
open Formalrv_compile
open Source_events

let require label ok = if not ok then failwith ("compact lookup: " ^ label)
let relative = "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog"
let rec find_source dir =
  let p=Filename.concat dir relative in
  if Sys.file_exists p then p else
  let parent=Filename.dirname dir in
  if parent=dir then failwith "cannot find shared powerproduct source" else find_source parent

let events file w width table =
  let options={unitary_options with unitary_only=false} in
  let x=extract options ~arrays:(fun name i ->
    if name="T" && 0 <= i && i < Array.length table then Some table.(i) else None)
    file ~gadget:"pplCompactLookup"
    ~arguments:(List.map (fun n -> Value n) [w;width;0;w;2*w-1;1;0;0]) in
  require "every compile-time branch decided" (x.envelopes=0);
  (* Only positive, single-record guards occur in this source.  Source_events
     records conjunction dependencies, so refuse other guards explicitly. *)
  Array.iter (fun e -> require "one positive record guard" (Array.length e.reads <= 1)) x.events;
  x.events

let count gate events = Array.fold_left (fun n e -> n + if e.gate=gate then 1 else 0) 0 events

(* Deliberately bounded real-amplitude interpreter for this gate vocabulary.
   Forced measurements retain unnormalised amplitudes, including branch signs.
   Unsupported gates, writes, and unwritten guard reads are errors. *)
let branch events qubits input outcome =
  let state=Array.make (1 lsl qubits) 0. in
  state.(input)<-1.;
  let records=Hashtbl.create 16 and measured=ref 0 in
  let bit x k = (x lsr k) land 1 in
  Array.iter (fun e ->
    Array.iter (fun q -> require "wire in allocated workspace" (q>=0 && q<qubits)) e.quantum;
    let enabled=Array.for_all (fun r -> match Hashtbl.find_opt records r with
      | Some v -> v=1 | None -> failwith "guard read before measurement") e.reads in
    if enabled then begin
      let swap q pred = for x=0 to Array.length state-1 do
        if bit x q=0 && pred x then begin
          let y=x lor (1 lsl q) in
          let a=state.(x) in state.(x)<-state.(y);state.(y)<-a
        end done in
      match e.gate,e.quantum,e.writes with
      | "X",[|q|],[||] -> swap q (fun _ -> true)
      | "CX",[|a;q|],[||] -> swap q (fun x -> bit x a=1)
      | "CCX",[|a;b;q|],[||] -> swap q (fun x -> bit x a=1 && bit x b=1)
      | "CZ",[|a;b|],[||] -> Array.iteri (fun x v ->
          if bit x a=1 && bit x b=1 then state.(x)<- -.v) state
      | "H",[|q|],[||] -> for x=0 to Array.length state-1 do
          if bit x q=0 then begin let y=x lor (1 lsl q) in
            let a=state.(x) and b=state.(y) in
            state.(x)<-(a+.b)/.sqrt 2.;state.(y)<-(a-.b)/.sqrt 2.
          end done
      | "M",[|q|],[|r|] ->
          require "measurement slot written once" (not (Hashtbl.mem records r));
          let v=bit outcome !measured in incr measured;Hashtbl.add records r v;
          Array.iteri (fun x _ -> if bit x q<>v then state.(x)<-0.) state
      | _ -> failwith ("unsupported extracted gate " ^ e.gate)
    end) events;
  state

let ideal table x =
  Array.fold_left (fun (m,v) coefficient ->
    m+1,(if m land x=m then v lxor coefficient else v)) (0,0) table |> snd

let agrees state expected scale =
  let ok=ref true in
  Array.iteri (fun i a ->
    if abs_float (a -. if i=expected then scale else 0.) > 1e-10 then ok:=false) state;
  !ok

let check_table file w width table =
  let gates=events file w width table in
  let measurements=(1 lsl w)-w-1 in
  require "exact nonlinear lookup count" (count "CCX" gates=measurements);
  require "one measured release per nonlinear monomial" (count "M" gates=measurements);
  let scale=2. ** (-. float measurements /. 2.) in
  let cases=ref 0 in
  for x=0 to (1 lsl w)-1 do for y=0 to (1 lsl width)-1 do
    let input=x lor (y lsl (2*w-1)) in
    let expected=x lor ((y lxor ideal table x) lsl (2*w-1)) in
    for outcome=0 to (1 lsl measurements)-1 do
      require (Printf.sprintf "w=%d x=%d y=%d branch=%d coherent column and cleanup"
        w x y outcome)
        (agrees (branch gates (2*w-1+width) input outcome) expected scale);
      incr cases
    done
  done done;
  !cases

let () =
  let source=if Array.length Sys.argv=2 then Sys.argv.(1) else find_source (Sys.getcwd ()) in
  let text=Progc.load_prog source in
  let file=Prog.parse_file text in
  let errors=Prog_check.errors (Prog_check.check_file ~source:text file) in
  require (String.concat "; " (List.map Prog_check.diag_string errors)) (errors=[]);
  ignore (Qppm_parse.parse_file (Progc.compile_path source));
  let cases=ref 0 in
  (* Every two-output-bit ANF table at address width two, every input word,
     and every measurement branch: an exhaustive small instrument check. *)
  for packed=0 to 255 do
    let table=Array.init 4 (fun j -> (packed lsr (2*j)) land 3) in
    cases := !cases + check_table file 2 2 table
  done;
  List.iter (fun table -> cases := !cases + check_table file 3 2 table)
    [[|0;0;0;0;0;0;0;0|];[|3;3;3;3;3;3;3;3|];
     [|0;1;2;3;3;2;1;0|];[|2;0;1;3;0;2;3;1|]];
  (* Larger structural checks use exactly the same parsed source expansion. *)
  for w=1 to 8 do
    let gates=events file w 1 (Array.make (1 lsl w) 1) in
    let n=(1 lsl w)-w-1 in
    require "large-window counts" (count "CCX" gates=n && count "M" gates=n);
    Array.iter (fun e -> Array.iter (fun q ->
      require "w-1 scratch wires suffice" (q>=0 && q<2*w)) e.quantum) gates
  done;
  let table=[|0;0;0;1|] in
  let gates=events file 2 1 table in
  let broken=Array.of_list (Array.to_list gates |> List.filter (fun e -> e.gate<>"CZ")) in
  require "missing phase correction is detected"
    (not (agrees (branch broken 4 3 1) 11 (1. /. sqrt 2.)));
  Printf.printf "Compact lookup: %d signed Kraus columns pass; widths 1..8 counts/space pass; missing-CZ rejected.\n%!" !cases
