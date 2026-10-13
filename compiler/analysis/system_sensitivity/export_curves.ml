(* Export only conditional model inputs and curves; no VM result is asserted. *)
open Service_model

let str s = Printf.sprintf "%S" s
let num f = Printf.sprintf "%.15g" f
let array f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let field key value = str key ^ ":" ^ value
let obj fields = "{" ^ String.concat "," (List.map (fun (k,v) -> field k v) fields) ^ "}"

type axis = Gates | Bandwidth | Routing | Decoder

let panel p axis =
  let reference,selected,parameter,title,xlabel,unit,kind,note,latency =
    match axis with
    | Gates ->
      let d=gate_reference p in
      d,p.gate_ticks,"gates","1q gate parallelism","Max parallel 1q gates",p.gate_unit,
      "conditional",Printf.sprintf "Conditional H layer\n%.3g %s" d p.gate_unit,false
    | Bandwidth ->
      let d=bandwidth_reference p in
      d,p.bandwidth_ticks,"bandwidth","Classical data bandwidth","Syndrome bandwidth",p.bandwidth_unit,
      "implicit",Printf.sprintf "Paper implicitly\nrequires >= %.3g %s" d p.bandwidth_unit,false
    | Routing ->
      p.route_budget,p.route_ticks,"routing","Qubit routing latency","Virtual route latency",p.route_unit,
      "conditional",Printf.sprintf "Not stated in paper\nscenario: %.3g %s" p.route_budget p.route_unit,true
    | Decoder ->
      let d=decoder_reference p in
      d,p.decoder_ticks,"decoder","Decoder service","Aggregate throughput",p.decoder_unit,
      "implicit",Printf.sprintf "Paper implicitly\nrequires >= %.3g %s" d p.decoder_unit,false in
  let gap x = match axis with
    | Gates -> gate_layer_gap ~required:(float_of_int p.checks /. 2.) ~capacity:(x *. p.gate_scale)
    | Routing -> latency_gap ~budget:reference ~latency:x
    | Bandwidth | Decoder -> supply_gap ~required:reference ~supplied:x in
  let xs = if axis=Gates then
      let lo=log (List.hd selected) and hi=log (List.hd (List.rev selected) *. 2.) in
      reference :: selected @ List.init 321 (fun i -> exp (lo +. (hi-.lo) *. float_of_int i /. 320.))
      |> List.sort_uniq Float.compare
    else x_values ~reference ~latency ~selected in
  let point x = obj ["x",num x; "gap",num (gap x);
    "selected",string_of_bool (List.mem x selected);
    "gap_label",str (Printf.sprintf "%.3g" (gap x))] in
  let xmin = if axis=Gates then 0.97 *. List.hd selected else
      0.97 *. min (List.hd selected) (reference /. (if latency then 8. else 16.)) in
  let xmax = if axis=Gates then 1.03 *. List.hd (List.rev selected) *. 2. else
      1.03 *. max (List.hd (List.rev selected)) (reference *. (if latency then 16. else 4.)) in
  obj ["parameter",str parameter; "title",str title; "xlabel",str xlabel;
       "unit",str unit; "reference",num reference; "reference_kind",str kind;
       "reference_note",str note; "latency",string_of_bool latency;
       "xmin",num xmin; "xmax",num xmax;
       "ticks",array num selected; "points",array point xs]

let paper p = obj ["id",str p.id; "name",str p.name; "workload",str p.workload;
   "checks_per_cycle",string_of_int p.checks; "cycle_us",num p.cycle_us;
   "panels",array (panel p) [Gates;Bandwidth;Routing;Decoder]]

let () =
  if Array.length Sys.argv <> 2 then invalid_arg "usage: export_curves OUTPUT.json";
  let payload = obj ["model",str "conditional-service-v2";
    "qualification",str "Modeled gaps only; not verified VM runtimes or schedule lower bounds.";
    "formula",str "G_B=G_decoder=max(1,D/S); G_route=max(1,L/L0); G_gate=1+0.025*(max(1,ceil(H/floor(P)))-1); T_model=T_paper*G";
    "papers",array paper papers] in
  let ch = open_out_bin Sys.argv.(1) in
  output_string ch (payload ^ "\n"); close_out ch
