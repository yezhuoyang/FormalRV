(* C6, dependences within a scope: the listing keeps the order of operations that depend on each other. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys
open Operation_keys

(* C6, dependences within a scope (first part)

   P6 places the operations of a segment by a list scheduler; rule 1 of C6 asks that two
   operations that touch a common qubit, or a common record with one of them writing, keep
   program order in time: the later starts no earlier than the earlier ends.  Read from the
   allocated program (program order) and the listing (times), scope by scope; the i-th
   occurrence of an operation in one is the i-th occurrence in the other (K6 matched them).

   Addresses are compared through their exact linear forms: two qubits are the same when the
   forms are equal, two record bands overlap when their forms differ by a constant smaller
   than the lengths.  Accesses whose forms differ in their variable part are not compared
   (P6 separates them by facts this check does not repeat), nor are operations against loops
   and calls of the same scope (barriers, or packed by their footprints); both are counted.
   Times are compared where their difference is a literal (the same segment base). *)

type c6_report = { mutable ordered : int; mutable not_compared : int; mutable c6_open : string list }

let c6_durations : (S.op -> idx) option ref = ref None

(* The bits a decode reads: its read bands' widths. *)
let decode_bits (o : S.op) : Gexpr.idx =
  fold (List.fold_left (fun acc (b : S.rec_band) -> Add (acc, b.S.rlen)) (Lit 0) o.S.reads)

(* An operation's duration on the machine, as P6 charges it (the resource VM's model).  A decode's
   latency is the machine's at its width (`decoder_latency_model`): symbolic when the width is, so
   C6 compares the decode's true end (a model with `log2` of a width with no literal bound is
   refused, Sysc_machine.decode_latency_idx).  A symbolic input phase still counts 0 here. *)
let durations_of (m : Sysc_machine.t) (o : S.op) : idx =
  let latency () = Sysc_machine.decode_latency_idx m (decode_bits o) in
  match o.S.kind with
  | S.Gate1q _ -> Lit m.Sysc_machine.gate1q_ns
  | S.Gate2q _ -> Lit m.Sysc_machine.gate2q_ns
  | S.Measure _ -> Lit m.Sysc_machine.measure_ns
  | S.Route -> Lit m.Sysc_machine.route_ns
  | S.RequestAncilla _ -> Lit m.Sysc_machine.reset_ns
  | S.ReleaseAncilla _ -> Lit 0
  | S.PauliFrameUpdate | S.PauliFrameTable | S.ParityRecord _ -> Lit m.Sysc_machine.frame_ns
  | S.RequestMagic k -> Lit (Sysc_machine.magic_hold m k)
  | S.DecodeSyndrome _ -> latency ()
  | S.DecodeSyndromeInput (_, i) -> fold (Add (latency (), Lit (match fold i with Lit n -> n | _ -> 0)))
  | S.DecodeSyndromeStreamed (r, b, w) -> (
      match (fold r, fold b, fold w) with
      | Lit rounds, Lit bits, Lit window -> Lit (fst (Sysc_machine.streamed_decode m ~rounds ~bits ~window))
      | _ -> latency ())
  | _ -> Lit 0

(* a unit's frame facts as forms under the facts in force (re-derived where more facts hold: a
   truncated subtraction in an extent, `176904 * (n - 1)`, is linear once they show n >= 1) *)
let frame_forms (name : string) : Linear_facts.form list =
  List.map
    (fun (inv, qec, ext) ->
      Linear_facts.fsub ([ (inv, 1) ], 0) (Linear_facts.fadd ([ (qec, 1) ], 0) (exact_of ext)))
    (Option.value ~default:[] (Hashtbl.find_opt Pipelining.frame_facts name))

(* A unit's text read under the unit's own facts and no other: its carried preconditions, which
   every call establishes, then its frame facts.  Not the facts of whoever asks: a caller's loop
   range or precondition may name a variable of the callee's text that is another variable there. *)
let under_own_facts (name : string) (k : unit -> 'a) : 'a =
  Linear_bounds.without_facts @@ fun () ->
  let framed () = Linear_bounds.with_facts ~ge:(frame_forms name) k in
  match Hashtbl.find_opt Expand_env.unit_requires name with
  | Some r ->
      let ge, ne = Linear_bounds.facts_of_requires r in
      Linear_bounds.with_facts ~ge ~ne framed
  | None -> framed ()

(* The listing's gadgets, for the footprint of a call (set by the listing checks). *)
let c6_gadgets : S.gadget list ref = ref []
let c6_footprints : (string, (string * string * int * int) list option) Hashtbl.t = Hashtbl.create 32

(* A callee whose body (as printed) names every qubit and record as `formal + literal`, where a
   loop of literal bounds may add a multiple of its index and a call may pass `formal + literal`
   arguments to a callee of the same kind: per (space, formal), the hull of the offsets it
   touches.  None otherwise. *)
let rec footprint_of (g : S.gadget) : (string * string * int * int) list option =
  match Hashtbl.find_opt c6_footprints g.S.gname with
  | Some r -> r
  | None ->
      Hashtbl.replace c6_footprints g.S.gname None;
      (* a recursive callee stays None *)
      let t0 = Unix.gettimeofday () in
      let body = Sys_census.gadget_body_for_export ~gadgets:!c6_gadgets g in
      if k6_stats then
        Printf.eprintf "[c6 footprint] %s: body for export %.1f s\n%!" g.S.gname (Unix.gettimeofday () -. t0);
      let hulls : (string * string, int * int) Hashtbl.t = Hashtbl.create 8 in
      let ok = ref true in
      (* the loops around: index -> (lo, hi) literal *)
      let ranges : (string * (int * int)) list ref = ref [] in
      let note sp e len =
        match (exact_of e, len) with
        | (terms, c), Some n -> (
            match List.partition (fun (v, _) -> List.mem_assoc v !ranges) terms with
            | loops, [ (f, 1) ] when List.mem f g.S.gformals ->
                (* the offset's least and greatest value over the loops' ranges *)
                let lo =
                  List.fold_left
                    (fun a (v, k) ->
                      let l, h = List.assoc v !ranges in
                      a + if k >= 0 then k * l else k * (h - 1))
                    c loops
                and hi =
                  List.fold_left
                    (fun a (v, k) ->
                      let l, h = List.assoc v !ranges in
                      a + if k >= 0 then k * (h - 1) else k * l)
                    c loops
                in
                if lo < 0 then ok := false
                else begin
                  let lo0, hi0 = Option.value ~default:(max_int, min_int) (Hashtbl.find_opt hulls (sp, f)) in
                  Hashtbl.replace hulls (sp, f) (min lo0 lo, max hi0 (hi + n))
                end
            | _ -> ok := false)
        | _ -> ok := false
      in
      let rec walk (p : S.prog) =
        match p with
        | S.Skip -> ()
        | S.Seq (a, b) ->
            walk a;
            walk b
        | S.ForRange (v, lo, hi, _, b) -> (
            match (fold lo, fold hi) with
            | Lit l, Lit h when h > l ->
                let saved = !ranges in
                ranges := (v, (l, h)) :: saved;
                walk b;
                ranges := saved
            | Lit l, Lit h when h <= l -> ()
            | _ -> ok := false)
        | S.Guard (_, b) | S.GuardNot (_, b) -> walk b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> walk b) arms
        | S.Call (n, args, _) -> (
            match List.find_opt (fun (c : S.gadget) -> c.S.gname = n) !c6_gadgets with
            | Some c when List.length c.S.gformals = List.length args -> (
                match footprint_of c with
                | Some fps ->
                    let bind = List.combine c.S.gformals args in
                    List.iter
                      (fun (sp, f, lo, hi) -> note sp (Add (List.assoc f bind, Lit lo)) (Some (hi - lo)))
                      fps
                | None -> ok := false)
            | _ -> ok := false)
        | S.Op o ->
            List.iter
              (fun (st : S.site) ->
                let n =
                  match st.S.shi with
                  | Some h -> Option.map (fun d -> d + 1) (Listing_walk.lit_diff h st.S.sidx)
                  | None -> Some 1
                in
                note (match st.S.sreg with S.RData -> "data" | _ -> "ancilla") st.S.sidx n)
              (S.held_sites o @ o.S.work);
            List.iter
              (fun (b : S.rec_band) ->
                let sp =
                  match b.S.rreg with
                  | S.CSyn -> "syndrome"
                  | S.CRec -> "c"
                  | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r
                in
                note sp b.S.rbase (match fold b.S.rlen with Lit n -> Some n | _ -> None))
              (o.S.writes @ o.S.reads)
      in
      let t1 = Unix.gettimeofday () in
      (* under the callee's own facts: the footprint is kept for every caller, so it must not
         depend on the first caller's *)
      under_own_facts g.S.gname (fun () -> walk body);
      if k6_stats then
        Printf.eprintf "[c6 footprint] %s: walk %.1f s, %s\n%!" g.S.gname
          (Unix.gettimeofday () -. t1)
          (if !ok then "a footprint" else "none");
      let r =
        if !ok then Some (Hashtbl.fold (fun (sp, f) (lo, hi) acc -> (sp, f, lo, hi) :: acc) hulls [])
        else None
      in
      Hashtbl.replace c6_footprints g.S.gname r;
      r

(* SYSC_C6_STATS=1: where c6_order's time goes (accumulated over a run, printed every minute
   and at each unit's end): literal differences, prover comparisons (proved / not), cell updates *)
let c6_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"

let c6_st = Array.make 6 0.0
and c6_cnt = Array.make 6 0

let c6_last_print = ref 0.0

let c6_note k t0 =
  if c6_stats then begin
    let now = Unix.gettimeofday () in
    c6_st.(k) <- c6_st.(k) +. (now -. t0);
    c6_cnt.(k) <- c6_cnt.(k) + 1;
    if now -. !c6_last_print > 60.0 then begin
      c6_last_print := now;
      Printf.eprintf
        "[c6 stats] lit_diff %d (%.1f s); prover proved %d (%.1f s); prover not %d (%.1f s); record cells %d \
         (%.1f s); add_end %d (%.1f s); check cells %d (%.1f s)\n\
         %!"
        c6_cnt.(0) c6_st.(0) c6_cnt.(1) c6_st.(1) c6_cnt.(2) c6_st.(2) c6_cnt.(3) c6_st.(3) c6_cnt.(4)
        c6_st.(4) c6_cnt.(5) c6_st.(5)
    end
  end

(* A start proved no earlier than an end proves it for every pair of the same two forms
   (`exact_of`: the same terms) whose literals lie at least as far apart: start - end is the
   forms' difference plus the literals', at every valuation.  [proved]: per pair of forms, the
   least difference of literals proved so far; [prove] is asked only below it.  A pair that is
   not proved is not kept: a smaller difference says nothing of a larger one's proof.
   (GidneyEkera2021's unary lookup: 2,102 comparisons by the prover, 10 ms each, between a
   handful of clocks at many offsets; 44 with this.) *)
let after_by_forms (proved : ((string * int) list * (string * int) list, int) Hashtbl.t)
    (prove : idx -> idx -> bool) (start : idx) (e : idx) : bool =
  let ts, cs = exact_of start and te, ce = exact_of e in
  let k = (List.sort compare ts, List.sort compare te) and d = cs - ce in
  match Hashtbl.find_opt proved k with
  | Some d0 when d >= d0 -> true
  | _ ->
      prove start e
      &&
      (Hashtbl.replace proved k d;
       true)

let c6_order (rep : c6_report) (where : string) (asc : prog) (listing : S.prog) : unit =
  match !c6_durations with
  | None ->
      failwith
        "C6 (order of dependent operations): the operations' durations are not set, so the check cannot run"
  | Some dur ->
      (* the pairs of forms proved in order in this unit (`after_by_forms`): the facts a form is
         read under are the unit's *)
      let proved_apart : ((string * int) list * (string * int) list, int) Hashtbl.t = Hashtbl.create 64 in
      let rec scope (asc : prog) (listing : S.prog) =
        (* the listing's operations by key, in occurrence order *)
        let by_key : (string, S.op Queue.t) Hashtbl.t = Hashtbl.create 64 in
        let lcontrols = ref [] in
        List.iter
          (fun it ->
            match it with
            | S.Op ({ S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } as o) ->
                let k =
                  "request:ancilla:" ^ ck site.S.sidx ^ ":"
                  ^ (match site.S.shi with Some h -> ck h | None -> "")
                  ^ "+" ^ ck n
                in
                let q =
                  match Hashtbl.find_opt by_key k with
                  | Some q -> q
                  | None ->
                      let q = Queue.create () in
                      Hashtbl.replace by_key k q;
                      q
                in
                Queue.add o q
            | S.Op o -> (
                match try listing_key o with Changed _ -> None with
                | Some k ->
                    let q =
                      match Hashtbl.find_opt by_key k with
                      | Some q -> q
                      | None ->
                          let q = Queue.create () in
                          Hashtbl.replace by_key k q;
                          q
                    in
                    Queue.add o q
                | None -> ())
            | (S.ForRange _ | S.Guard _ | S.GuardNot _ | S.Case _) as c -> lcontrols := c :: !lcontrols
            | _ -> ())
          (s_items listing);
        (* per cell (signature, offset): the latest ends of earlier writes and of earlier reads,
           kept as the ends no other end provably follows *)
        let cells : (string * int, idx list * idx list) Hashtbl.t = Hashtbl.create 256 in
        (* literal times (every time of a helper's arm) are compared as numbers: a helper has
           millions of operations, and a linear form per comparison would be most of K6's time there *)
        let diff (x : idx) (y : idx) : int option =
          match (x, y) with Lit a, Lit b -> Some (a - b) | _ -> Listing_walk.lit_diff x y
        in
        let add_end (l : idx list) (e : idx) : idx list =
          if List.exists (fun x -> match diff x e with Some d -> d >= 0 | None -> false) l then l
          else e :: List.filter (fun x -> match diff e x with Some d -> d < 0 | None -> true) l
        in
        let access (o : S.op) : (string * int * int * bool) list =
          (* a formal, or a formal plus a literal, read as written (the same form `exact_of` gives) *)
          let form e =
            match e with
            | Var x -> ([ (x, 1) ], 0)
            | Add (Var x, Lit c) | Add (Lit c, Var x) -> ([ (x, 1) ], c)
            | e -> exact_of e
          in
          let key sp (t, c) =
            (sp ^ ":" ^ String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t), c)
          in
          let site (s : S.site) =
            let sp = match s.S.sreg with S.RData -> "data" | _ -> "ancilla" in
            let k, c = key sp (form s.S.sidx) in
            let n =
              match s.S.shi with
              | Some h -> ( match Listing_walk.lit_diff h s.S.sidx with Some d -> d + 1 | None -> 1)
              | None -> 1
            in
            (k, c, c + n, true)
          in
          let band write (b : S.rec_band) =
            let sp =
              match b.S.rreg with
              | S.CSyn -> "syndrome"
              | S.CRec -> "c"
              | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r
            in
            let k, c = key sp (form b.S.rbase) in
            match fold b.S.rlen with Lit n -> Some (k, c, c + n, write) | _ -> None
          in
          (* a record parity reads its family's bands, member by member (its `reads` is a hull,
             kept for bounds only) *)
          let reads =
            match o.S.kind with
            | S.ParityRecord (v, n, _, bd, _) -> (
                match fold n with
                | Lit k when k <= 64 ->
                    List.concat_map
                      (fun i ->
                        List.map
                          (fun (b : S.rec_band) ->
                            let at e = fold (subst_idx [ (v, Lit i) ] e) in
                            { b with S.rbase = at b.S.rbase; rlen = at b.S.rlen })
                          bd)
                      (List.init k Fun.id)
                | _ ->
                    rep.not_compared <- rep.not_compared + 1;
                    [])
            | _ -> o.S.reads
          in
          List.map site (S.held_sites o @ o.S.work)
          @ List.filter_map (band true) o.S.writes
          @ List.filter_map
              (band
                 (match o.S.kind with
                 | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> true
                 | _ -> false))
              reads
        in
        (* a time no earlier than another: by their literal difference, else by the prover *)
        let after (start : idx) (e : idx) : bool option =
          let t0 = if c6_stats then Unix.gettimeofday () else 0.0 in
          match diff start e with
          | Some d ->
              c6_note 0 t0;
              Some (d >= 0)
          | None ->
              let t1 = if c6_stats then Unix.gettimeofday () else 0.0 in
              if after_by_forms proved_apart (fun a b -> Sysc_prove.geq a b) start e then (
                c6_note 1 t1;
                Some true)
              else (
                c6_note 2 t1;
                None)
        in
        let skip (why : unit -> string) =
          rep.not_compared <- rep.not_compared + 1;
          if Sys.getenv_opt "SYSC_C6_TRACE" = Some "1" then
            Printf.eprintf "[c6] %s: not compared: %s\n%!" where (why ())
        in
        (* the ends of a call's footprint are approximate (the callee may be done with a cell
           earlier than the call ends), kept apart: a comparison that involves one and fails is
           not a violation *)
        let approx_cells : (string * int, idx list * idx list) Hashtbl.t = Hashtbl.create 64 in
        let check ?(approx = false) (what : string) (starts : idx list) (sig_, lo, hi, write) =
          if hi - lo > 65536 then skip (fun () -> Printf.sprintf "`%s` on a band of %d cells" what (hi - lo))
          else
            (* the cells of a band mostly hold the same ends: one comparison per (start, end) *)
            let seen : (idx * idx * bool option) list ref = ref [] in
            let after start e =
              match List.find_opt (fun (s', e', _) -> s' == start && e' == e) !seen with
              | Some (_, _, r) -> r
              | None ->
                  let r = after start e in
                  seen := (start, e, r) :: !seen;
                  r
            in
            for c = lo to hi - 1 do
              let compare_with exact_end (w, r) =
                List.iter
                  (fun e ->
                    List.iter
                      (fun start ->
                        match after start e with
                        | Some true -> rep.ordered <- rep.ordered + 1
                        | Some false when exact_end && not approx ->
                            rep.c6_open <-
                              Printf.sprintf
                                "%s: `%s` starts before an earlier operation on %s[%d] ends (at %s, end %s)"
                                where what sig_ c
                                (pp (fold start))
                                (pp (fold e))
                              :: rep.c6_open
                        | Some false ->
                            skip (fun () ->
                                Printf.sprintf "`%s` at %s before an approximate end %s on %s[%d]" what
                                  (pp (fold start))
                                  (pp (fold e))
                                  sig_ c)
                        | None ->
                            skip (fun () ->
                                Printf.sprintf "`%s` at %s against an end %s on %s[%d]" what
                                  (pp (fold start))
                                  (pp (fold e))
                                  sig_ c))
                      starts)
                  (if write then w @ r else w)
              in
              compare_with true (Option.value ~default:([], []) (Hashtbl.find_opt cells (sig_, c)));
              compare_with false (Option.value ~default:([], []) (Hashtbl.find_opt approx_cells (sig_, c)))
            done
        in
        let record ?(approx = false) (ends : idx list) (sig_, lo, hi, write) =
          let tbl = if approx then approx_cells else cells in
          if hi - lo <= 65536 then
            for c = lo to hi - 1 do
              let t0 = if c6_stats then Unix.gettimeofday () else 0.0 in
              Fun.protect ~finally:(fun () -> c6_note 3 t0) @@ fun () ->
              let w, r = Option.value ~default:([], []) (Hashtbl.find_opt tbl (sig_, c)) in
              Hashtbl.replace tbl (sig_, c)
                (if write then (List.fold_left add_end w ends, r) else (w, List.fold_left add_end r ends))
            done
        in
        (* A control statement of the listing as one item: the qubits and records its body
           names without a binder of its own, from its first start to its last end; None when
           a time inside depends on a binder or a call hides its footprint. *)
        let rec extent (binders : string list) (x : S.prog) :
            ((string * int * int * bool) * idx * idx * bool) list option =
          let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
          (* every child is visited (its side effects are kept); one concatenation at the end *)
          let all (parts : 'a list option list) : 'a list option =
            if List.exists (fun p -> p = None) parts then None
            else Some (List.concat_map (function Some l -> l | None -> []) parts)
          in
          (k6_where :=
             match x with
             | S.Op _ -> "c6 extent op"
             | S.ForRange _ -> "c6 extent loop"
             | S.Case (_, a) -> Printf.sprintf "c6 extent dispatch (%d arms)" (List.length a)
             | S.Call (n, _, _) -> "c6 extent call " ^ n
             | S.Seq _ -> "c6 extent seq"
             | _ -> "c6 extent");
          match x with
          | S.Skip -> Some []
          | S.Op o ->
              if not (free o.S.at) then None
              else
                let o' =
                  {
                    o with
                    S.sites = List.filter (fun (s : S.site) -> free s.S.sidx) o.S.sites;
                    work = List.filter (fun (s : S.site) -> free s.S.sidx) o.S.work;
                    writes = List.filter (fun (b : S.rec_band) -> free b.S.rbase && free b.S.rlen) o.S.writes;
                    reads = List.filter (fun (b : S.rec_band) -> free b.S.rbase && free b.S.rlen) o.S.reads;
                  }
                in
                let accs =
                  match o.S.kind with
                  | S.ParityRecord _ -> List.filter (fun (_, _, _, w) -> w) (access o')
                  | _ -> access o'
                in
                let e = fold (Add (o.S.at, dur o)) in
                Some (List.map (fun a -> (a, o.S.at, e, false)) accs)
          | S.Seq _ -> all (List.map (extent binders) (s_items x))
          | S.ForRange (v, lo, hi, per, b) -> (
              if S.declared_step v per || not (free per) then None
              else
                match extent (v :: binders) b with
                | Some l ->
                    (* an access of trip 0 at its time; of the last trip, a tail of periods later *)
                    let tail = fold (Mul (Sub (Sub (hi, lo), Lit 1), per)) in
                    Some (List.map (fun (a, st, e, ap) -> (a, st, fold (Add (e, tail)), ap)) l)
                | None -> None)
          | S.Guard (_, b) | S.GuardNot (_, b) -> extent binders b
          | S.Case (_, arms) -> all (List.map (fun (_, b) -> extent binders b) arms)
          | S.Call (n, args, at) when free at -> (
              (* the callee's footprint (a hull) over the call's whole interval: approximate, so a
                 failed comparison against it is not a violation (counted as not compared) *)
              match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
              | Some g when List.length g.S.gformals = List.length args -> (
                  match footprint_of g with
                  | Some fps
                    when List.for_all
                           (fun (_, f, _, _) -> List.mem_assoc f (List.combine g.S.gformals args))
                           fps ->
                      let bind = List.combine g.S.gformals args in
                      let span = Table_numbers.settle (fold (subst_idx bind g.S.gspan)) in
                      let e = fold (Add (at, span)) in
                      let accs =
                        List.filter_map
                          (fun (sp, f, lo, hi) ->
                            let base = fold (Add (List.assoc f bind, Lit lo)) in
                            if not (free base) then None
                            else
                              let t, c = exact_of base in
                              let k =
                                sp ^ ":"
                                ^ String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t)
                              in
                              Some ((k, c, c + (hi - lo), true), at, e, true))
                          fps
                      in
                      Some accs
                  | _ -> None)
              | _ -> None)
          | S.Call _ -> None
        in
        k6_where := "c6 scope setup";
        let lctl = ref (List.rev !lcontrols) in
        (* two exclusive presences `[x >= 1]` and `[x = 0]` of the allocated program that the
           listing merged into one dispatch on `[x >= 1]` (as K6 recognises them): one dispatch
           here too, each arm its loop's body at trip 0 *)
        let merge_pairs (its : prog list) : prog list =
          let listing_dispatch sel =
            List.exists
              (function
                | S.Case (sel', arms) -> same sel sel' && List.sort compare (List.map fst arms) = [ 0; 1 ]
                | _ -> false)
              !lctl
          in
          let rec go = function
            | (For (v1, l1, p1, b1) as a) :: (For (v2, l2, p2, b2) as b) :: rest
              when fold l1 = Lit 0 && fold l2 = Lit 0 -> (
                let at0 v body = Unit_rewrites.subst_prog [ (v, Lit 0) ] body in
                match (presence p1, presence p2) with
                | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) && listing_dispatch p2 ->
                    Cases (p2, [ (1, at0 v2 b2); (0, at0 v1 b1) ]) :: go rest
                | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) && listing_dispatch p1 ->
                    Cases (p1, [ (1, at0 v1 b1); (0, at0 v2 b2) ]) :: go rest
                | _ -> a :: go (b :: rest))
            | x :: rest -> x :: go rest
            | [] -> []
          in
          go its
        in
        let its = merge_pairs (items asc) in
        let alone = match its with [ _ ] -> true | _ -> false in
        List.iter
          (fun it ->
            match it with
            | Op x -> (
                match
                  match x with
                  | ReqA (b, n, _) -> Some (request_key b n)
                  | _ -> ( try asc_key x with Changed _ -> None)
                with
                | None -> ()
                | Some k -> (
                    match Hashtbl.find_opt by_key k with
                    | Some q when not (Queue.is_empty q) ->
                        let o = Queue.pop q in
                        let start = o.S.at and finish = fold (Add (o.S.at, dur o)) in
                        List.iter
                          (fun acc ->
                            check k [ start ] acc;
                            record [ finish ] acc)
                          (access o)
                    | _ -> ()))
            | For _ | Guard _ | GuardNot _ | Cases _ -> (
                (* the next control statement of the listing with its shape (P6's own loops, the
                 batches of a request and the 0/1-trip wrappers, are passed over) *)
                let fits (x : S.prog) =
                  match (it, x) with
                  | For (v, lo, hi, _), S.ForRange (v', lo', hi', _, _) ->
                      v = v' && same lo lo' && same hi hi'
                  | Guard _, S.Guard _ | GuardNot _, S.GuardNot _ -> true
                  | Cases (_, alts), S.Case (_, arms) -> List.length alts = List.length arms
                  | _ -> false
                in
                let rec find = function
                  | [] -> None
                  | x :: rest -> if fits x then Some (x, rest) else find rest
                in
                match find !lctl with
                | Some (x, rest) -> (
                    lctl := rest;
                    k6_where := "c6 extent";
                    (* a control statement alone in its scope (a representative helper's dispatch
                      over a thousand arms) has nothing before or after it to be ordered
                      against: its extent, every access of every arm, is not read *)
                    (if alone then ()
                     else
                       match extent [] x with
                       | Some l ->
                           (* every access first against what came before, then recorded *)
                           List.iter
                             (fun (acc, st, _, approx) ->
                               check ~approx "an operation of a loop or guard" [ st ] acc)
                             l;
                           List.iter (fun (acc, _, e, approx) -> record ~approx [ e ] acc) l
                       | None ->
                           let rec why (x : S.prog) =
                             match x with
                             | S.Call (n, _, _) -> Some ("a call of " ^ n)
                             | S.Op o
                               when List.exists
                                      (fun v -> List.mem v (Sysc_ir.expr_vars o.S.at))
                                      (match x with _ -> []) ->
                                 None
                             | S.Seq _ -> List.find_map why (s_items x)
                             | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> why b
                             | S.Case (_, arms) -> List.find_map (fun (_, b) -> why b) arms
                             | _ -> None
                           in
                           skip (fun () ->
                               Printf.sprintf "a loop or guard whose extent is not read (%s)"
                                 (match why x with Some w -> w | None -> "a time reads a binder")));
                    match (it, x) with
                    | For (_, _, _, b), S.ForRange (_, _, _, _, lb)
                    | Guard (_, b), S.Guard (_, lb)
                    | GuardNot (_, b), S.GuardNot (_, lb) ->
                        scope b lb
                    | Cases (_, alts), S.Case (_, arms) ->
                        (* arms by their label (a merged presence pair lists arm 1 first) *)
                        List.iter
                          (fun (j, b) ->
                            match List.assoc_opt j arms with
                            | Some lb -> scope b lb
                            | None -> skip (fun () -> "a dispatch arm the listing does not have"))
                          alts
                    | _ -> ())
                | None ->
                    skip (fun () ->
                        Printf.sprintf
                          "a control statement of the program that the listing does not have in this scope \
                           (%s)"
                          (match it with
                          | For (v, lo, hi, _) -> Printf.sprintf "for %s <= %s < %s" (pp lo) v (pp hi)
                          | Guard _ | GuardNot _ -> "a guard"
                          | Cases _ -> "a dispatch"
                          | _ -> "?")))
            | _ -> ())
          its
      in
      scope asc listing

let reset () =
  c6_durations := None;
  c6_gadgets := [];
  Hashtbl.reset c6_footprints;
  Array.fill c6_st 0 (Array.length c6_st) 0.0;
  Array.fill c6_cnt 0 (Array.length c6_cnt) 0;
  c6_last_print := 0.0
