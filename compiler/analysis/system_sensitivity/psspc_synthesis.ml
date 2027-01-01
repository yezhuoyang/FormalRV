(* PSSPC: rotations by words of a synthesis. *)

open Formalrv_compile
open Qppm_ast
open Gexpr
open Psspc_magic_states

(* The certified policy can also run inside the helper that owns its target.
   A single symbolic position loop preserves item order. QPPM has no constant
   table declarations, so its finite policy data are expressed using existing
   conditionals and six base-32 digits per natural literal. No source loop is
   specialized or peeled by depth, and no program/machine input is invented.
   Anc[0] remains the live target; Anc[1] and M[0..3] belong to its kickback
   wrapper. Each selected primitive uses only its own Anc[2..4]/M[4..9]; the
   existing allocator gives every executed loop trip a fresh resource frame. *)
let scoped_word ~negative exponent =
  let position = "psspcWordPos" in
  let pos = Var position in
  let rec select index values lo hi =
    if hi <= lo then Lit 0
    else if hi = lo + 1 then values.(lo)
    else
      let mid = lo + ((hi - lo) / 2) in
      IfLt (index, Lit mid, select index values lo mid, select index values mid hi)
  in
  let lookup index values =
    IfLt (index, Lit (Array.length values), select index values 0 (Array.length values), Lit 0)
  in
  let words =
    Array.init (Rotation_synthesis.max_depth + 1) (fun depth -> Rotation_synthesis.word depth negative)
  in
  let lengths = Array.map (fun word -> Lit (Array.length word)) words in
  let code_at word =
    let chunks =
      Array.init
        ((Array.length word + 5) / 6)
        (fun chunk ->
          let value = ref 0 in
          for digit = 5 downto 0 do
            let index = (6 * chunk) + digit in
            value :=
              Gexpr.checked_add (Gexpr.checked_mul 32 !value)
                (if index < Array.length word then word.(index) else 0)
          done;
          Lit !value)
    in
    Mod (Div (lookup (Div (pos, Lit 6)) chunks, Pow (Lit 32, Mod (pos, Lit 6))), Lit 32)
  in
  let code = lookup exponent (Array.map code_at words) in
  let synth = { qubit = Lit 0; kind = Z; reg = Anc; sel = None } in
  let body =
    seq_all
      (List.map
         (fun item ->
           let rotation = Rotation_synthesis.item_rot synth [] item in
           let primitive, _, _ = Ppmc.rots_to_ppm_from (Lit 2) (Lit 4) [ rotation ] in
           let difference = Add (Sub (code, Lit item), Sub (Lit item, code)) in
           Ite (PIsZero difference, primitive, Nop))
         (Rotation_synthesis.codes negative))
  in
  ForRange (position, Lit 0, lookup exponent lengths, body)

(* The same parity kickback for a symbolic-angle synthesis request. The default
   retains the request's exponent, magic demand and service bands. Opt-in scoped
   synthesis instead executes the existing certified policy's ordered words;
   its primitive resource counts replace those opaque estimates. The ordinary
   counter conservatively adds mutually exclusive branches/items in either
   case. Neither route supplies missing machine inputs or a sampled paper trace. *)
let external_synthesis ?(scoped_synthesis = false) = function
  | PpmRot r ->
      let m i = Ppmc.m_at (Lit 0) i in
      let anc kind = { qubit = Lit 0; kind; reg = Anc; sel = None } in
      let synth = [ anc Z ] in
      let rotate negative =
        if scoped_synthesis then scoped_word ~negative r.pexp
        else PpmRot { r with paxis = synth; pneg = negative }
      in
      seq_all
        [
          PrepMagic (YPlus, Lit 0);
          Ppmc.quarter_rot (Lit 1) (Lit 0) { raxis = synth; rneg = true; rexp = Lit 2 };
          MeasP (r.paxis @ synth, m 2);
          CondNot (m 2, rotate r.pneg);
          Cond (m 2, rotate (not r.pneg));
          MeasP ([ anc X ], m 3);
          Cond (m 3, FrameP r.paxis);
        ]
  | _ -> invalid_arg "external synthesis requires an existing PpmRot request"

let delegate_synthesis ?(scoped_synthesis = false) source =
  let generated = ref [] and variants = ref [] and serial = ref 0 and sites = ref 0 in
  let used = Hashtbl.create 32 in
  List.iter (fun g -> Hashtbl.replace used g.gname ()) source.gadgets;
  let fresh () =
    let rec go () =
      let name = "psspcExternalRotation" ^ string_of_int !serial in
      incr serial;
      if Hashtbl.mem used name then go ()
      else (
        Hashtbl.add used name ();
        name)
    in
    go ()
  in
  let emit = function
    | PpmRot r when r.paxis <> [] && List.for_all (fun f -> f.reg = Q && f.sel = None) r.paxis ->
        incr sites;
        let kinds = List.map (fun f -> f.kind) r.paxis in
        let key = (r.pneg, kinds) in
        let name =
          match List.assoc_opt key !variants with
          | Some name -> name
          | None ->
              let name = fresh () in
              let wires = List.mapi (fun i _ -> "psspcWire" ^ string_of_int i) kinds in
              let scalar_names =
                [ "psspcExponent"; "psspcMagic"; "psspcAncLo"; "psspcAncHi"; "psspcBitsLo"; "psspcBitsHi" ]
              in
              let paxis =
                List.map2 (fun kind name -> { kind; qubit = Var name; reg = Q; sel = None }) kinds wires
              in
              let request =
                PpmRot
                  {
                    pneg = r.pneg;
                    paxis;
                    pexp = Var "psspcExponent";
                    pmagic = Var "psspcMagic";
                    anc_lo = Var "psspcAncLo";
                    anc_hi = Var "psspcAncHi";
                    c_lo = Var "psspcBitsLo";
                    c_hi = Var "psspcBitsHi";
                  }
              in
              generated :=
                {
                  gname = name;
                  gparams = wires @ scalar_names;
                  gbody = external_synthesis ~scoped_synthesis request;
                }
                :: !generated;
              variants := (key, name) :: !variants;
              name
        in
        Call
          ( name,
            List.map (fun f -> f.qubit) r.paxis @ [ r.pexp; r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ],
            MapId )
    | p -> p
  in
  let rec walk = function
    | App (a, b) -> App (walk a, walk b)
    | Cond (s, b) -> Cond (s, walk b)
    | CondNot (s, b) -> CondNot (s, walk b)
    | Ite (g, a, b) -> Ite (g, walk a, walk b)
    | ForRange (v, l, h, b) -> ForRange (v, l, h, walk b)
    | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, walk b)
    | ForRangeDown (v, h, b) -> ForRangeDown (v, h, walk b)
    | Embed (e, b) -> Embed (e, walk b)
    | p -> emit p
  in
  let gadgets = List.map (fun g -> { g with gbody = walk g.gbody }) source.gadgets in
  let prog_body = Option.map walk source.prog_body in
  ({ source with gadgets = gadgets @ List.rev !generated; prog_body }, !sites)

type delegation = {
  delegated : qppm_file;
  calls : Frame_choices.rotation_calls;
  helpers : unit -> gadget list;
  delegated_sites : int;
}

let delegate_t source =
  let generated = ref [] and described = ref [] and serial = ref 0 and sites = ref 0 in
  let used = Hashtbl.create 32 in
  List.iter (fun g -> Hashtbl.replace used g.gname ()) source.gadgets;
  List.iter
    (fun body ->
      Qppm_call_scope.Names.iter (fun name -> Hashtbl.replace used name ()) (Qppm_call_scope.callees body))
    (Option.to_list source.prog_body @ List.map (fun g -> g.gbody) source.gadgets);
  let fresh () =
    let rec go () =
      let name = "psspcExternalT" ^ string_of_int !serial in
      incr serial;
      if Hashtbl.mem used name then go ()
      else (
        Hashtbl.add used name ();
        name)
    in
    go ()
  in
  let emit (r : rot_sym) =
    if r.rexp <> Lit 3 || (not (List.for_all (fun f -> f.reg = Q && f.sel = None) r.raxis)) || r.raxis = []
    then raise (Frame_quarters.Refused "external T helper requires an unselected, nonempty data axis");
    let kinds = List.map (fun f -> f.kind) r.raxis in
    let key = (r.rneg, kinds) in
    let name, params =
      match List.find_opt (fun (key', _, _) -> key = key') !described with
      | Some (_, name, params) -> (name, params)
      | None ->
          let name = fresh () in
          let params = List.mapi (fun i _ -> "psspcWire" ^ string_of_int i) kinds in
          let raxis =
            List.map2 (fun kind name -> { kind; qubit = Var name; reg = Q; sel = None }) kinds params
          in
          generated := { gname = name; gparams = params; gbody = external_t { r with raxis } } :: !generated;
          described := (key, name, params) :: !described;
          (name, params)
    in
    ignore params;
    Call (name, List.map (fun f -> f.qubit) r.raxis, MapId)
  in
  let describe = function
    | Call (name, args, MapId) -> (
        match List.find_opt (fun (_, name', _) -> name = name') !described with
        | Some ((rneg, kinds), _, params) when List.length args = List.length params ->
            Some
              {
                rneg;
                rexp = Lit 3;
                raxis = List.map2 (fun kind qubit -> { kind; qubit; reg = Q; sel = None }) kinds args;
              }
        | _ -> None)
    | _ -> None
  in
  let rec walk p = spine (Passes.flat p)
  and spine p =
    match Fused_ccz.take_injection p with
    | Some (raxis, rneg, rest) when List.for_all (fun f -> f.reg = Q && f.sel = None) raxis ->
        incr sites;
        Ppmc.app_s (emit { raxis; rneg; rexp = Lit 3 }) (spine rest)
    | _ -> (
        match p with
        | App (a, b) -> App (walk a, spine b)
        | Cond (s, b) -> Cond (s, walk b)
        | CondNot (s, b) -> CondNot (s, walk b)
        | Ite (g, a, b) -> Ite (g, walk a, walk b)
        | ForRange (v, l, h, b) -> ForRange (v, l, h, walk b)
        | ForRangeH (v, l, h, b) -> ForRangeH (v, l, h, walk b)
        | ForRangeDown (v, h, b) -> ForRangeDown (v, h, walk b)
        | Embed (e, b) -> Embed (e, walk b)
        | p -> p)
  in
  let gadgets = List.map (fun g -> { g with gbody = walk g.gbody }) source.gadgets in
  let prog_body = Option.map walk source.prog_body in
  {
    delegated = { source with gadgets; prog_body };
    calls = { describe; emit };
    helpers = (fun () -> List.rev !generated);
    delegated_sites = !sites;
  }
