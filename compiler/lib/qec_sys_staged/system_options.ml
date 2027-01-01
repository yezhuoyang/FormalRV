(* The command line of `qec_sys_staged` (docs/design/QEC_TO_SYS_PASSES.md, section 1). *)

(* Who keeps idle blocks alive: the VM's maintenance service, rounds on idle blocks during each extraction (for a machine
   without that service), or nothing. *)
type maintenance = Background | Explicit | Without

type t = {
  source : string; (* the .qec file *)
  machine : string; (* a file, as the next seven are *)
  target : string; (* the .sysprog file *)
  system_spec : string option;
  point : string option;
  budgets : string option;
  report : string option;
  lean_syscalls : string option;
  dump : string option; (* a directory *)
  passes : string list;
  maintenance : maintenance;
}

type request = Canonical_machine of string | Compile of t

let help =
  "usage: qec_sys_staged INPUT.qec --machine FILE --system-spec FILE -o OUTPUT.sysprog [OPTION]...\n\n\
  \  --machine FILE        capacities, latencies and factories\n\
  \  --system-spec FILE    a `spec` block for each gadget and one for `program`; not with derive-contracts\n\
  \  --point FILE          the value of every parameter, a line NAME=VALUE for each\n\
  \  --opt A,B             optional passes; may be given again.  --opt derive-contracts derives every\n\
  \                        contract at the point, and --system-spec is then refused\n\
  \  --budgets FILE        limits on the derived contracts, a line `GADGET FIELD VALUE` for each\n\
  \  --maintenance WHO     who keeps idle blocks alive: background (default), explicit or none\n\
  \  --report FILE         what was derived, or why the compile was refused, as JSON\n\
  \  --dump DIR            the program after each of the three first passes\n\
  \  --lean-syscalls FILE  the system calls as data for Lean\n\
  \  --canonical-machine   print the canonical form of the machine file, and stop\n\n\
   Optional passes, off by default (docs/design/QEC_TO_SYS_PASSES.md, 4.6a):\n\
  \  "
  ^ String.concat ", " Compile_options.optimizations
  ^ "\n"

let maintenance_name = function Background -> "background" | Explicit -> "explicit" | Without -> "none"

let maintenance = function
  | None | Some "background" -> Background
  | Some "explicit" -> Explicit
  | Some "none" -> Without
  | Some who -> failwith ("--maintenance must be background, explicit or none, not " ^ who)

let derives (t : t) = List.mem "derive-contracts" t.passes

let check (t : t) =
  match (derives t, t.system_spec, t.budgets) with
  | false, None, _ -> failwith "--system-spec is required"
  | false, _, Some _ -> failwith "--budgets needs --opt derive-contracts"
  | true, Some _, _ ->
      failwith
        "`derive-contracts` derives every printed contract and schedules from the machine, the point and the \
         options only: --system-spec is not an input (requirements on the derived contracts: --budgets)"
  | _ -> ()

let parse (words : string list) : request =
  let given =
    Command_line.parse words ~switches:[ "--canonical-machine" ]
      ~options:
        [
          "--machine";
          "--system-spec";
          "--point";
          "--opt";
          "--budgets";
          "--maintenance";
          "--report";
          "--dump";
          "--lean-syscalls";
          "-o";
        ]
  in
  let machine = Command_line.required given "--machine" "FILE" in
  if Command_line.switch given "--canonical-machine" then Canonical_machine machine
  else
    let value = Command_line.value given in
    let options =
      {
        source = Command_line.source given ~suffix:".qec";
        machine;
        target = Command_line.target given ~suffix:".sysprog";
        system_spec = value "--system-spec";
        point = value "--point";
        budgets = value "--budgets";
        report = value "--report";
        lean_syscalls = value "--lean-syscalls";
        dump = value "--dump";
        passes =
          List.concat_map (String.split_on_char ',') (Command_line.values given "--opt")
          |> List.filter (( <> ) "");
        maintenance = maintenance (value "--maintenance");
      }
    in
    check options;
    Compile options
