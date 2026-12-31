(* The spacelike trip of a box lowered by transversal gates (Spacelike_chain, Zhou2025 F14): the carry block is
   teleported by transversal CX and destructive reads into a Bell half B, the box runs on B, and B is teleported back.
   A state vector over the blocks (one logical each) runs the box and the rewritten trip on random states of the three
   data blocks, the box's own read forced to each outcome: the data blocks end in the same state, every Bell outcome
   corrected by the frames the rewrite placed (conjugated past the transversal gates).  Control: dropping the trip's
   frames breaks it. *)
open Formalrv_compile
open Qec_ast

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let data = "LogicData"
and lanc = areg_pretty ALogical

let fac fam p k =
  { lfam = fam; patch = Gexpr.Lit p; logical = Gexpr.Lit 0; lkind = k; bound_depth = 0; lsel = None }

let band lo n = { lo = Gexpr.Lit lo; hi = Gexpr.Lit (lo + n) }

(* the box on (a = 0, b = 1, cin = 2): a ^= cin by a transversal CX and a round on cin; LogicalAncilla[0] copies a in Z
   by a transversal CX and is read; that read sets an X frame on b *)
let box =
  Spacelike.seq_of
    [
      Stmt
        (Transversal
           { tgate = "CX"; tblocks = [ block_factor data (Gexpr.Lit 2); block_factor data (Gexpr.Lit 0) ] });
      Stmt
        (Extract
           ( Gexpr.Lit 1,
             Some
               {
                 eblk = { fam = data; blk = Gexpr.Lit 2; log = Gexpr.Lit 0 };
                 edst = band 0 1;
                 eblocks = 1;
                 eanc = Some (band 0 1);
                 eparents = None;
                 ephase = None;
                 erange = None;
               } ));
      Stmt (Decode (Gexpr.Lit 1, Some (CSyn, band 0 1)));
      Stmt (Alloc (ALogical, band 0 1));
      Stmt (PrepState (PSZero, PFresh (band 0 1)));
      Stmt
        (Transversal
           { tgate = "CX"; tblocks = [ block_factor data (Gexpr.Lit 0); block_factor lanc (Gexpr.Lit 0) ] });
      Stmt (MeasLogical (fac lanc 0 Qppm_ast.Z, band 0 1));
      Stmt (Decode (Gexpr.Lit 1, Some (CRec, band 0 1)));
      Stmt (CondFrame ([ SelBits (CRec, band 0 1, 0) ], [ fac data 1 Qppm_ast.X ]));
    ]

(* ---- a state vector over blocks ---- *)
let nq = 9 (* data 0..2, LogicalAncilla 0..5 *)

let qi (f : lfactor) =
  match Gexpr.fold f.patch with
  | Gexpr.Lit p -> if f.lfam = data then p else 3 + p
  | _ -> failwith "symbolic patch"

type st = { psi : Complex.t array; recs : (int, bool) Hashtbl.t }

let gate1 st name q =
  let n = Array.length st.psi and m = 1 lsl q in
  let r = sqrt 0.5 in
  for j = 0 to n - 1 do
    if j land m = 0 then begin
      let a = st.psi.(j) and b = st.psi.(j lor m) in
      match name with
      | "X" ->
          st.psi.(j) <- b;
          st.psi.(j lor m) <- a
      | "Z" -> st.psi.(j lor m) <- Complex.neg b
      | "H" ->
          st.psi.(j) <- Complex.mul { re = r; im = 0. } (Complex.add a b);
          st.psi.(j lor m) <- Complex.mul { re = r; im = 0. } (Complex.sub a b)
      | "S" -> st.psi.(j lor m) <- Complex.mul Complex.i b
      | _ -> failwith name
    end
  done

let cx st c t =
  let mc = 1 lsl c and mt = 1 lsl t in
  Array.iteri
    (fun j _ ->
      if j land mc <> 0 && j land mt = 0 then begin
        let a = st.psi.(j) in
        st.psi.(j) <- st.psi.(j lor mt);
        st.psi.(j lor mt) <- a
      end)
    st.psi

let measure_z ?force st q =
  let m = 1 lsl q in
  let p1 =
    Array.fold_left ( +. ) 0. (Array.mapi (fun j a -> if j land m <> 0 then Complex.norm2 a else 0.) st.psi)
  in
  let total = Array.fold_left (fun s a -> s +. Complex.norm2 a) 0. st.psi in
  let r = match force with Some v -> v | None -> Random.float total < p1 in
  let keep = if r then p1 else total -. p1 in
  if keep < 1e-12 then None
  else begin
    Array.iteri
      (fun j a ->
        if j land m <> 0 <> r then st.psi.(j) <- Complex.zero
        else st.psi.(j) <- Complex.div a { re = sqrt (keep /. total); im = 0. })
      st.psi;
    Some r
  end

let parity st (s : csel) =
  let rec go = function
    | SelBits (CRec, b, _) -> (
        match (Gexpr.fold b.lo, Gexpr.fold b.hi) with
        | Gexpr.Lit lo, Gexpr.Lit hi ->
            let v = ref false in
            for k = lo to hi - 1 do
              v :=
                !v
                <> match Hashtbl.find_opt st.recs k with Some x -> x | None -> failwith "unwritten record"
            done;
            !v
        | _ -> failwith "symbolic band")
    | SelNot s -> not (go s)
    | _ -> failwith "selector"
  in
  go s

let pauli st (f : lfactor) =
  match f.lkind with
  | Qppm_ast.X -> gate1 st "X" (qi f)
  | Qppm_ast.Z -> gate1 st "Z" (qi f)
  | Qppm_ast.Y ->
      gate1 st "X" (qi f);
      gate1 st "Z" (qi f)

exception Dead

let rec run ?(force = []) ?(frames = true) st = function
  | Skip -> ()
  | Seq (a, b) ->
      run ~force ~frames st a;
      run ~force ~frames st b
  | Guard (sels, body) -> if List.for_all (parity st) sels then run ~force ~frames st body
  | Stmt s -> (
      match s with
      | Transversal { tgate; tblocks } -> (
          match (tgate, List.map qi tblocks) with
          | "CX", [ c; t ] -> cx st c t
          | "CZ", [ c; t ] ->
              gate1 st "H" t;
              cx st c t;
              gate1 st "H" t
          | g, [ q ] -> gate1 st g q
          | _ -> failwith "gate")
      | MeasLogical (f, b) ->
          let q = qi f in
          let lo = match Gexpr.fold b.lo with Gexpr.Lit n -> n | _ -> failwith "band" in
          if f.lkind = Qppm_ast.X then gate1 st "H" q;
          (match measure_z ?force:(List.assoc_opt lo force) st q with
          | Some r -> Hashtbl.replace st.recs lo r
          | None -> raise Dead);
          if f.lkind = Qppm_ast.X then gate1 st "H" q
      | PrepState (ps, dest) ->
          let qs =
            match dest with
            | PLogical f -> [ qi f ]
            | PFresh b | PFreshOf (_, b) -> (
                match (Gexpr.fold b.lo, Gexpr.fold b.hi) with
                | Gexpr.Lit lo, Gexpr.Lit hi -> List.init (hi - lo) (fun i -> 3 + lo + i)
                | _ -> failwith "band")
          in
          List.iter
            (fun q ->
              (match measure_z st q with Some true -> gate1 st "X" q | _ -> ());
              if ps = PSPlus then gate1 st "H" q)
            qs
      | CondFrame (sels, t) -> if frames && List.for_all (parity st) sels then List.iter (pauli st) t
      | Frame t -> if frames then List.iter (pauli st) t
      | ParityRec (v, n, mask, sels, dst) -> (
          let n = match Gexpr.fold n with Gexpr.Lit n -> n | _ -> failwith "count" in
          let out = ref false in
          for i = 0 to n - 1 do
            let at e = Gexpr.fold (Gexpr.subst_idx [ (v, Gexpr.Lit i) ] e) in
            let sub = function
              | SelBits (r, b, d) -> SelBits (r, { lo = at b.lo; hi = at b.hi }, d)
              | s -> s
            in
            if at mask <> Gexpr.Lit 0 && List.for_all (fun s -> parity st (sub s)) sels then out := not !out
          done;
          match Gexpr.fold dst.lo with Gexpr.Lit lo -> Hashtbl.replace st.recs lo !out | _ -> failwith "dst")
      | Alloc _ | Extract _ | Decode _ | Split _ | PrepPlus _ -> ()
      | _ -> failwith "statement")
  | _ -> failwith "structure"

let random_state () =
  let psi = Array.make (1 lsl nq) Complex.zero in
  for j = 0 to 7 do
    psi.(j) <- { re = Random.float 2. -. 1.; im = Random.float 2. -. 1. }
  done;
  let n = sqrt (Array.fold_left (fun s a -> s +. Complex.norm2 a) 0. psi) in
  Array.map (fun a -> Complex.div a { re = n; im = 0. }) psi

(* the data blocks' state, the ancillas measured out in Z *)
let data_state st =
  for q = 3 to nq - 1 do
    ignore (measure_z st q)
  done;
  let out = Array.make 8 Complex.zero in
  Array.iteri
    (fun j a -> if Complex.norm2 a > 1e-14 then out.(j land 7) <- Complex.add out.(j land 7) a)
    st.psi;
  let n = sqrt (Array.fold_left (fun s a -> s +. Complex.norm2 a) 0. out) in
  Array.map (fun a -> Complex.div a { re = n; im = 0. }) out

let fidelity a b =
  let o = ref Complex.zero in
  Array.iteri (fun j x -> o := Complex.add !o (Complex.mul (Complex.conj x) b.(j))) a;
  Complex.norm !o

let () =
  Random.init 20261102;
  let t = Spacelike_chain.trip ~box ~data_fam:data ~a:(Gexpr.Lit 0) ~cin:(Gexpr.Lit 2) ~imports:[] () in
  if Sys.getenv_opt "SPACELIKE_PRINT" = Some "1" then
    List.iter print_endline (Qec_print.prog_lines data 0 t.body);
  let items = Spacelike.flatten t.body in
  let cxs =
    List.length (List.filter (function Stmt (Transversal { tgate = "CX"; _ }) -> true | _ -> false) items)
  in
  check "the trip teleports by transversal CX: four of its own, two of the box" (cxs = 6);
  check "no merge" (not (List.exists (function Stmt (MergeOp _) -> true | _ -> false) items));
  (* the box's own round on the carry block runs on B, the block that holds the carry *)
  let round_on_a =
    [
      Stmt
        (Extract
           ( Gexpr.Lit 1,
             Some
               {
                 eblk = { fam = data; blk = Gexpr.Lit 0; log = Gexpr.Lit 0 };
                 edst = band 1 1;
                 eblocks = 1;
                 eanc = Some (band 1 1);
                 eparents = None;
                 ephase = None;
                 erange = None;
               } ));
      Stmt (Decode (Gexpr.Lit 1, Some (CSyn, band 1 1)));
    ]
  in
  let rounds_on_b box =
    let t = Spacelike_chain.trip ~box ~data_fam:data ~a:(Gexpr.Lit 0) ~cin:(Gexpr.Lit 2) ~imports:[] () in
    List.length
      (List.filter
         (function Stmt (Extract (_, Some si)) -> si.eblk.fam = lanc | _ -> false)
         (Spacelike.flatten t.body))
  in
  check "a round on the carry block moves to the Bell half that holds it"
    (rounds_on_b box = 0 && rounds_on_b (Spacelike.seq_of (Spacelike.flatten box @ round_on_a)) = 1);
  (* frames on cin leave the trip as exports: the next trip applies them to its carry block, this one's cin *)
  let exported st =
    List.iter
      (fun (offs, tg) ->
        if List.for_all (fun o -> Hashtbl.find_opt st.recs (1_000_000 + o) = Some true) offs then
          List.iter (fun (f : lfactor) -> pauli st (fac data 2 f.lkind)) tg)
      t.exports
  in
  check
    (Printf.sprintf "the frames conjugated onto cin are exported (%d)" (List.length t.exports))
    (t.exports <> []);
  (* The trip reads the box's record before the Bell outcomes that correct it: its outcome is not the box's, its
     corrected value is (the bit the box's frame reads in the trip).  Each trip runs unforced; the box then runs with
     its read forced to that corrected value. *)
  let corrected_bit =
    List.find_map
      (function
        | Stmt (CondFrame ([ SelBits (CRec, b, _) ], [ f ])) when qi f = 1 -> (
            match Gexpr.fold b.lo with Gexpr.Lit lo -> Some lo | _ -> None)
        | _ -> None)
      items
  in
  let corrected_bit = Option.get corrected_bit in
  let same = ref 0 and runs = ref 0 and broken = ref 0 in
  for _ = 1 to 120 do
    let psi = random_state () in
    let b = { psi = Array.copy psi; recs = Hashtbl.create 8 } in
    (match run b t.body with
    | exception Dead -> ()
    | () -> (
        exported b;
        let v = Hashtbl.find b.recs corrected_bit in
        let a = { psi = Array.copy psi; recs = Hashtbl.create 8 } in
        match run ~force:[ (0, v) ] a box with
        | exception Dead -> ()
        | () ->
            incr runs;
            if fidelity (data_state a) (data_state b) > 1. -. 1e-9 then incr same));
    let c = { psi = Array.copy psi; recs = Hashtbl.create 8 } in
    match run ~frames:false c t.body with
    | exception Dead -> ()
    | () -> (
        let v = Hashtbl.find c.recs corrected_bit in
        let a2 = { psi = Array.copy psi; recs = Hashtbl.create 8 } in
        match run ~force:[ (0, v) ] a2 box with
        | exception Dead -> ()
        | () -> if fidelity (data_state a2) (data_state c) < 1. -. 1e-6 then incr broken)
  done;
  check
    (Printf.sprintf "the trip equals the box on the data blocks (%d of %d runs)" !same !runs)
    (!same = !runs && !runs > 60);
  check
    (Printf.sprintf "control: without its frames the trip differs (%d of %d runs)" !broken !runs)
    (!broken > !runs / 2);
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
