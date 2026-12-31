(* Independent replay of the Jacinto-Gouzien-Sangouard resource model (arXiv:2504.08891v2).

   The paper's cost algebra (App. K "Resource estimation for Shor's algorithm", App. I "Logical
   CNOT", App. J "Toffoli gate", App. H "Compact layout") with the constants the authors' code uses
   (github.com/HugoJ1/shor_multi_chip, commit 83115d8, advanced_resource_estimator_clean/
   error_correction.py) and the paper's factory table (`tab: factories`). Nothing from the author
   repository is executed.

   Two arithmetic modes: [Author] evaluates 1 - (1 - x)^k and 1 - (1 - a)(1 - b) in binary64 as the
   author code writes them; at distance 35 and above the per-qubit idle error 2 alpha
   (p/p_th)^((d+1)/2) is below the unit roundoff, 1 - x rounds to 1, and the idle term of every
   logical qubit vanishes. [Exact] evaluates the same expressions with expm1/log1p and a + b - ab.
   The Lean module FormalRV/Audit/Jacinto2026/Resource/Logical/PaperModel.lean certifies the
   rounding threshold and the true value of that term. *)

type mode = Author | Exact

let pow_fail mode x k =
  match mode with Exact -> -.Float.expm1 (k *. Float.log1p (-.x)) | Author -> 1. -. ((1. -. x) ** k)

let comb mode a b = match mode with Exact -> a +. b -. (a *. b) | Author -> 1. -. ((1. -. a) *. (1. -. b))

(** A (failure probability, duration) pair with the author code's serial/parallel algebra. *)
type pc = { p : float; t : float }

let seq m a b = { p = comb m a.p b.p; t = a.t +. b.t }
let rep m k a = { p = (if a.p >= 1. then a.p else pow_fail m a.p k); t = a.t *. k }
let par m a b = { p = comb m a.p b.p; t = Float.max a.t b.t }
let exp_t a = if a.p >= 1. then infinity else a.t /. (1. -. a.p)

(** `tab: factories`: output error, qubits, code cycles, d_X2, d_Z2, d_m2. *)
let factories =
  [|
    (2.1e-14, 85436., 133.4, 35, 21, 21);
    (3.0e-14, 80700., 109.3, 35, 21, 21);
    (9.9e-14, 76344., 109.3, 35, 19, 19);
    (2.1e-13, 69716., 109.3, 33, 19, 19);
    (6.6e-13, 67032., 109.3, 31, 19, 19);
    (1.6e-12, 63424., 109.3, 31, 19, 19);
    (2.7e-12, 63092., 109.3, 31, 17, 17);
    (8.1e-12, 57000., 109.3, 29, 17, 17);
  |]

(* Eq. (1): alpha = 0.05, p_th = 7.43e-3. Eq. (2) fit constants as the author code uses them (App. G
   gives alpha_1 = 0.0979; the main text's 0.98 is a factor-10 typo). *)
let a_reg = 0.05
and pth_reg = 7.43e-3

let a1 = 0.099
and a2 = 0.045
and a3 = 0.053
and ac = 0.21
and pstar = 7.2e-3
and pbstar = 0.298

let reg p d = a_reg *. ((p /. pth_reg) ** (float_of_int (d + 1) /. 2.))

(** App. E, Eq. (multiply split log er rate model), with alpha_2 -> alpha_2,tot (App. I). *)
let split_x pb p d n_seam a2_mult =
  let pbss = pbstar /. ((1. +. (ac /. (1. -. sqrt (p /. pstar)))) ** 2.) in
  let coupling = ref 0. in
  for i = 1 to d do
    coupling :=
      !coupling
      +. (((pb /. pbss) ** (float_of_int i /. 2.)) *. ((p /. pstar) ** (float_of_int (d + 1 - i) /. 2.)))
  done;
  (a1 *. n_seam *. ((pb /. pbstar) ** (float_of_int (d + 1) /. 2.)))
  +. (a2 *. a2_mult *. ((p /. pstar) ** (float_of_int (d + 1) /. 2.)))
  +. (a3 *. n_seam *. !coupling)

(** App. H: N_phys = 2 N_data - 1 + 2d, N_data = (3d+2)((d+1) n_rows - 1) + (2d+1)(d+1) + d. *)
let n_phys_proc ny d =
  (2 * ((((3 * d) + 2) * (((d + 1) * ny) - 1)) + (((2 * d) + 1) * (d + 1)) + d)) - 1 + (2 * d)

(** The author code's monolithic layout (`proc_qubits_monolythic`): no seam terms. *)
let n_phys_mono ny d =
  2.
  *. ((float_of_int ((3 * d) + 2) *. ((float_of_int (d + 1) *. ny) -. 1.))
     +. float_of_int (((2 * d) + 1) * (d + 1)))
  -. 1.

type model = {
  mode : mode;
  mono : bool;
  n : int;
  we : int;
  wm : int;
  c : int;
  d : int;
  logical : int;
  ny : float;
  nprocs : int;
  qubits : float;
  idle_per_round : float;
  factory : pc;
  cnot : pc;
  init : pc;
  mes : pc;
  interact : pc;
  fixup : pc;
  and_deand : pc;
  deand : pc;
}

let make ?(p = 1e-3) ?(pb = 0.) ?(tc = 1e-6) ?(tr = 10e-6) ?(n = 2048) mode mono d fidx we wm c =
  let out, q, cyc, dx2, dz2, dm2 = factories.(fidx) in
  let fl = float_of_int in
  let factory = { p = out; t = cyc *. tc } in
  (* The factory processor's routing extension (App. J, `fig:factory layout`); code only. *)
  let fq = q +. fl (2 * ((d - dx2) * ((3 * dx2) + dz2 + dm2))) +. fl d +. (fl d /. 2.) in
  let logical = (4 * n) + (3 * c) + we - 1 in
  let e_int = pow_fail mode (2. *. reg p d) (fl logical) in
  let ny, nprocs, qubits, cnot, e_aux_tof =
    if mono then
      let ny = fl logical /. 2. in
      ( ny,
        1,
        n_phys_mono ny d +. (2. *. fq),
        rep mode (fl (4 * d)) { p = e_int; t = tc },
        ny *. fl (d + 1) /. fl d *. (2. *. reg p d) )
    else begin
      let ny = ref 1 in
      while fl (n_phys_proc !ny d) <= fq && !ny < 100 do
        incr ny
      done;
      let ny = !ny in
      let nlp = 2 * ny in
      let nprocs = ((logical + nlp - 1) / nlp) + 2 in
      let e_aux nseam =
        let length = (fl ((2 * d) + 2) /. fl d *. fl (nseam + 1)) +. (fl ny *. fl (d + 1) /. fl d) in
        1. -. (1. -. split_x pb p d (fl nseam) length -. reg p d)
      in
      let e_inner = 1. -. (1. -. (reg p d +. (reg p d *. fl (ny + 1) *. fl (d + 1) /. fl d))) in
      let cnot =
        par mode
          (par mode
             (rep mode (fl d) { p = e_aux (((logical + nlp - 1) / nlp) - 1); t = tc })
             (rep mode (fl (4 * d)) { p = e_int; t = tc }))
          (rep mode (fl d) { p = e_inner; t = tc })
      in
      (fl ny, nprocs, fl (n_phys_proc ny d * (nprocs - 2)) +. (2. *. fq), cnot, e_aux (nprocs - 1))
    end
  in
  let init = rep mode (fl d) { p = e_int; t = tc } in
  let mes = rep mode (tr /. tc) { p = e_int; t = tc } in
  let interact =
    par mode (rep mode (fl (3 * d)) { p = e_aux_tof; t = tc }) (rep mode (fl (7 * d)) { p = e_int; t = tc })
  in
  let fixup = seq mode mes (rep mode 1.5 cnot) in
  let and_gate = par mode factory (seq mode interact fixup) in
  let deand = seq mode mes (rep mode 0.5 cnot) in
  {
    mode;
    mono;
    n;
    we;
    wm;
    c;
    d;
    logical;
    ny;
    nprocs;
    qubits;
    idle_per_round = e_int;
    factory;
    cnot;
    init;
    mes;
    interact;
    fixup;
    and_deand = seq mode and_gate deand;
    deand;
  }

let maj m = par m.mode m.factory (seq m.mode (seq m.mode (rep m.mode 2. m.cnot) m.interact) m.fixup)
let uma m = seq m.mode (rep m.mode 3. m.cnot) m.deand

let add m =
  let l = float_of_int (m.n + m.c) in
  seq m.mode
    (seq m.mode (rep m.mode (l -. 2.) (seq m.mode (maj m) (uma m))) (rep m.mode 3. m.cnot))
    m.and_deand

let lookup m w =
  let f = float_of_int (1 lsl w) in
  seq m.mode (rep m.mode (f -. 2. +. f) m.cnot) (rep m.mode (f -. 2.) m.and_deand)

let unary m size =
  let s = float_of_int size in
  seq m.mode (seq m.mode m.init (rep m.mode (2. *. (s -. 1.)) m.cnot)) (rep m.mode (s -. 1.) m.and_deand)

let unlookup m w =
  seq m.mode
    (seq m.mode (rep m.mode (float_of_int m.n) m.mes) (unary m (1 lsl (w / 2))))
    (lookup m ((w + 1) / 2))

let sc_ctrl_add m l =
  let maj' = par m.mode m.factory (seq m.mode (seq m.mode (rep m.mode 1.5 m.cnot) m.fixup) m.interact) in
  let uma' = seq m.mode m.deand (rep m.mode 2.5 m.cnot) in
  seq m.mode
    (seq m.mode (rep m.mode (l -. 2.) (seq m.mode maj' uma')) (rep m.mode 2. m.cnot))
    (rep m.mode 0.5 m.and_deand)

let sc_cmp m l =
  let maj' = par m.mode m.factory (seq m.mode (seq m.mode (rep m.mode 0.5 m.cnot) m.fixup) m.interact) in
  let maj_dag = seq m.mode m.deand (rep m.mode 0.5 m.cnot) in
  seq m.mode (rep m.mode (l -. 1.) (seq m.mode maj' maj_dag)) m.cnot

let coset_init m =
  let l = float_of_int (m.n + m.c) and c = float_of_int m.c in
  seq m.mode
    (seq m.mode (rep m.mode c (seq m.mode m.init m.mes)) (rep m.mode c (sc_ctrl_add m l)))
    (rep m.mode (0.5 *. c) (sc_cmp m l))

let n_e m =
  let mm = ((m.n + 1) / 2) - 1 in
  mm + (2 * (mm - 20))

let steps m =
  2. *. (float_of_int (n_e m) /. float_of_int m.we) *. float_of_int (m.n + m.c) /. float_of_int m.wm

let total m =
  let w = m.we + m.wm in
  let step =
    seq m.mode
      (seq m.mode (seq m.mode (add m) (lookup m w)) (unlookup m w))
      { p = 2. ** -.float_of_int m.c; t = 0. }
  in
  seq m.mode (rep m.mode (steps m) step) (rep m.mode 2. (coset_init m))

type best = { model : model; cost : pc; fidx : int }

(** Minimise expected time times physical qubits, the paper's objective. *)
let optimise mode ~mono ~pb ~ds ~fids ~wes ~wms ~cs =
  let best = ref None in
  List.iter
    (fun d ->
      List.iter
        (fun f ->
          List.iter
            (fun we ->
              List.iter
                (fun wm ->
                  if wm <= we then
                    List.iter
                      (fun c ->
                        let m = make ~pb mode mono d f we wm c in
                        let cost = total m in
                        let score = exp_t cost *. m.qubits in
                        match !best with
                        | Some (s, _) when s <= score -> ()
                        | _ -> best := Some (score, { model = m; cost; fidx = f }))
                      cs)
                wms)
            wes)
        fids)
    ds;
  match !best with Some (_, b) -> b | None -> invalid_arg "empty grid"

let range a b = List.init (b - a) (fun i -> a + i)
let odd a b = List.filter (fun x -> x mod 2 = 1) (range a b)

(** The columns of `tab:resource`: monolithic and five Bell-pair error rates. *)
let columns =
  [
    ("monolithic", true, 0.);
    ("pBell=0", false, 0.);
    ("pBell=0.001", false, 0.001);
    ("pBell=0.02", false, 0.02);
    ("pBell=0.0242", false, 0.0242);
    ("pBell=0.03", false, 0.03);
    ("pBell=0.04", false, 0.04);
  ]

let run_column ?(full = false) mode (_, mono, pb) =
  let wes = if full then range 2 30 else range 3 9 and wms = if full then range 2 10 else range 3 8 in
  let cs = if full then range 1 40 else range 20 36 in
  if mono then optimise mode ~mono ~pb ~ds:(odd 3 51) ~fids:(range 0 5) ~wes ~wms ~cs
  else optimise mode ~mono ~pb ~ds:(odd 27 55) ~fids:(range 0 8) ~wes ~wms ~cs
