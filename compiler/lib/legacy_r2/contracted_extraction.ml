(* Explicit opt-in abstract implementation boundary. This does not certify FT:
   the selected implementation must realize the signed code checks, including
   its flag/verification records, within this entire resource contract.
   Ordinary Rules2.compile continues to emit the existing concrete circuits. *)
open Gexpr
open Sys_ast

type services = Extraction_contract.services = { gates:int; factories:int; decoders:int; classical:int;
                  routing:int; ancilla:int }
type contract = Extraction_contract.contract = { name:string; code:Code.block; minimum_rounds:int;
  ancillas_per_round:int; records_per_round:int; minimum_round_ns:int;
  services:services }

let require condition message =
  if not condition then raise (Rules2.Refuse2 ("abstract extraction: " ^ message))

let compile ~(m:Rules2.machine) (profile:contract) (src:Qec_ast.qec_file) =
  require (Extraction_contract.valid profile)
    "invalid or incomplete implementation contract";
  require ((Code.check_wf profile.code).wf_ok && src.codes=[profile.code])
    "contract must bind the exact signed source code";
  require (src.gadgets=[] && src.merged_decls=[] &&
    src.prog_formals=[Qec_ast.FFam(profile.code.name,Lit 1,"LogicData")] &&
    src.prog_q=Some(Lit 1) && src.prog_c=Some(Lit 0))
    "only a direct single-block extraction is supported";
  (match Qec_scalar_scope.validate src with Ok () -> () | Error e -> require false e);
  require (List.for_all (fun name -> List.mem_assoc name src.witness) src.params &&
    List.for_all (fun (_,value) -> value>=0) src.witness &&
    List.sort_uniq compare src.params=List.sort compare src.params &&
    List.sort (fun a b -> compare (fst a) (fst b)) src.witness =
      List.map (fun name -> name, List.assoc name src.witness) (List.sort compare src.params))
    "each scalar parameter needs exactly one witness";
  let rec spine = function Qec_ast.Skip -> [] | Qec_ast.Seq(a,b) -> spine a @ spine b
    | p -> [p] in
  let rounds,site,decode,band = match spine src.body with
    | [Qec_ast.Stmt(Qec_ast.Extract(r,Some site));
       Qec_ast.Stmt(Qec_ast.Decode(d,Some(Qec_ast.CSyn,band)))] -> r,site,d,band
    | _ -> raise (Rules2.Refuse2 "abstract extraction: expected extraction then decode") in
  let equal a b = Rules2.allocation_count_equal a b in
  let aw=fold(Mul(rounds,Lit profile.ancillas_per_round)) in
  let sw=fold(Mul(rounds,Lit profile.records_per_round)) in
  require (site.eblk={Qec_ast.fam="LogicData";blk=Lit 0;log=Lit 0} && site.eblocks=1 &&
    site.eparents=Some [{Qec_ast.lfam="LogicData";patch=Lit 0;logical=Lit 0;
      lkind=Qppm_ast.Z;bound_depth=0;lsel=None}]) "wrong extraction parent";
  require (equal decode rounds && band=site.edst && equal band.lo (Lit 0) &&
    equal band.hi sw && match site.eanc,src.prog_anc with
    | Some a,Some declared -> equal a.lo (Lit 0) && equal a.hi aw && equal declared aw
    | _ -> false) "workspace or syndrome band does not pay the selected contract";
  require (equal src.ftotals.t_anc aw && equal src.ftotals.t_bits sw &&
    equal src.ftotals.t_qubits (Lit 1)) "source totals do not cover the contract";
  let env name=List.assoc name src.witness in
  require (idx_eval env rounds >= profile.minimum_rounds) "insufficient extraction rounds";
  let hold=Rules2.idle_hold_idx m rounds in
  require (idx_eval env hold >= checked_mul (idx_eval env rounds) profile.minimum_round_ns)
    "machine extraction window is shorter than the contract";
  require (m.reset_ns>0 && m.decoder_latency_ns>0)
    "nonpositive allocation or decoder latency";
  let finish=fold(Add(Lit m.reset_ns,hold)) in
  let release=fold(Add(finish,Lit m.decoder_latency_ns)) in
  let anc=site_block RAnc (Lit 0) aw in
  let records={rreg=CSyn;rbase=Lit 0;rlen=sw} in
  let body=seq_all [
    Op(mk (RequestAncilla aw) ~sites:[site_at RAnc (Lit 0)]);
    Op(mk (IdleExtract(Lit 1,rounds)) ~at:(Lit m.reset_ns)
      ~sites:[site_block RData (Lit 0) (Lit profile.code.n);anc] ~writes:[records]);
    (* Streamed input: the extraction's hold wrote all [sw] = rounds x records-per-round records. *)
    Op(mk (DecodeSyndrome rounds) ~at:finish ~reads:[records] ?stream:(Rules2.stream_input_of ~window:hold ~bits:sw));
    Op(mk (ReleaseAncilla aw) ~at:release ~sites:[site_at RAnc (Lit 0)])] in
  {mhdr=Rules2.machine_header profile.code.d m;mblock=[];sblock=[];
   params=src.params;witness=src.witness;gadgets=[];body;
   ftotals={t_data=Lit profile.code.n;t_anc=aw;t_c=Lit 0;t_syn=sw}}
