import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-!
# Elliptic bootstrapping for J-holomorphic maps (card PR_ANALYSIS_EL2-ASY-EST-BOOT)

If `w_x + j(w) w_y = 0` and `|Dw| ≤ B` on a disc, all derivatives up to order `k` are bounded
on the half disc, with a constant depending only on `n`, `r`, `k`, `B`.

Differentiating the equation gives `Δ D^α w` as a finite sum of products of derivatives of `w`
and derivatives of `j` along `w`.  The bounds then follow from the maximum principle applied to
Bernstein type quantities: `(A + |Dw|^2) |D^2 w|^2` at second order and
`η^2 |D^m w|^2 + A |D^{m-1} w|^2` at higher order.  No Sobolev estimates are used.

Note for reviewers: the typecheck stub of the card split could not be read, so this file only
provides the theorem `bootstrap` required by the locked target.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate

namespace BootstrapAux

open Metric Set Filter
open scoped ContDiff Topology InnerProductSpace
open ImplicitAtlas.Full.EL

/-! ### Iterated directional derivatives -/

section Dirs

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

def dirs (vs : List G) (f : G → F) : G → F := vs.foldr (fun v g x => fderiv ℝ g x v) f

theorem dirs_cons (v : G) (vs : List G) (f : G → F) (x : G) :
    dirs (v :: vs) f x = fderiv ℝ (dirs vs f) x v := rfl

theorem contDiffOn_dirs {U : Set G} (hU : IsOpen U) {f : G → F} (hf : ContDiffOn ℝ ∞ f U)
    (vs : List G) : ContDiffOn ℝ ∞ (dirs vs f) U := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    exact (((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 ih).2).clm_apply contDiffOn_const

theorem diffAt_dirs {U : Set G} (hU : IsOpen U) {f : G → F} (hf : ContDiffOn ℝ ∞ f U)
    (vs : List G) {x : G} (hx : x ∈ U) : DifferentiableAt ℝ (dirs vs f) x :=
  ((contDiffOn_dirs hU hf vs).contDiffAt (hU.mem_nhds hx)).differentiableAt (mod_cast le_top)

theorem dirs_ofFn {U : Set G} (hU : IsOpen U) {f : G → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (m : ℕ) (u : Fin m → G), ∀ x ∈ U, dirs (List.ofFn u) f x = iteratedFDeriv ℝ m f x u := by
  intro m
  induction m with
  | zero =>
    intro u x _
    simp [dirs, iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro u x hx
    have heq : dirs (List.ofFn fun i : Fin m => u i.succ) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ m f y (Fin.tail u) :=
      eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => ih (Fin.tail u) y hy
    rw [List.ofFn_succ, dirs_cons, heq.fderiv_eq, iteratedFDeriv_succ_apply_left]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
      (ContDiffAt.iteratedFDeriv_right (m := 1) (i := m) (hf.contDiffAt (hU.mem_nhds hx))
        (mod_cast le_top)).differentiableAt le_rfl
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => G) F
      (Fin.tail u)).hasFDerivAt.comp x hd.hasFDerivAt
    have h' : (fun y => iteratedFDeriv ℝ m f y (Fin.tail u)) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => G) F (Fin.tail u)) ∘
          iteratedFDeriv ℝ m f := rfl
    rw [h', h.fderiv]
    rfl

theorem dirs_swap {U : Set G} (hU : IsOpen U) {f : G → F} (hf : ContDiffOn ℝ ∞ f U) (u v : G) :
    EqOn (dirs [u, v] f) (dirs [v, u] f) U := by
  intro x hx
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (mod_cast le_top)).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (mod_cast le_top)
  have key : ∀ a b : G, dirs [a, b] f x = fderiv ℝ (fderiv ℝ f) x a b := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y b) x a = _
    rw [fderiv_clm_apply h2 (differentiableAt_const _)]
    simp
  rw [key, key]
  exact second_derivative_symmetric_of_eventually h1 h2.hasFDerivAt u v

theorem hasLine {f : G → F} {x : G} (hf : DifferentiableAt ℝ f x) (v : G) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

end Dirs

/-! ### List sums -/

theorem hasDerivAt_listSum {β F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : List β)
    (f : β → ℝ → F) (f' : β → F) (h : ∀ a ∈ l, HasDerivAt (f a) (f' a) 0) :
    HasDerivAt (fun t => (l.map fun a => f a t).sum) ((l.map f').sum) 0 := by
  induction l with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : F)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self _ _)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_map_smul_const {β F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : List β)
    (f : β → ℝ) (u : F) : (l.map fun a => f a • u).sum = (l.map f).sum • u := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_smul]

theorem sum_map_flatMap {β γ F : Type*} [AddCommMonoid F] (l : List β) (g : β → List γ)
    (f : γ → F) : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem norm_sum_map_le {β F : Type*} [NormedAddCommGroup F] (l : List β) (f : β → F)
    (g : β → ℝ) (h : ∀ a ∈ l, ‖f a‖ ≤ g a) : ‖(l.map f).sum‖ ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a (List.mem_cons_self _ _))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-! ### The monomials obtained by differentiating the equation -/

variable {n : ℕ}

def D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : List (Fin 2))
    (f : PlaneCoord → F) : PlaneCoord → F := dirs (α.map planeDir) f

theorem D_cons {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 2)
    (α : List (Fin 2)) (f : PlaneCoord → F) (x : PlaneCoord) :
    D (i :: α) f x = fderiv ℝ (D α f) x (planeDir i) := rfl

def Jp (j : BallModel n → BallModel n →L[ℝ] BallModel n) (P : List (Fin (2 * n))) :
    BallModel n → BallModel n →L[ℝ] BallModel n :=
  dirs (P.map fun p => EuclideanSpace.single p (1 : ℝ)) j

theorem sum_single (y : BallModel n) : ∑ p, y p • EuclideanSpace.single p (1 : ℝ) = y := by
  have := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).sum_repr y
  simpa using this

structure Mono (n : ℕ) where
  c : ℝ
  sc : List (List (Fin 2) × Fin (2 * n))
  ops : List (List (Fin (2 * n)))
  v : List (Fin 2)

variable (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n)

def scProd (sc : List (List (Fin 2) × Fin (2 * n))) (x : PlaneCoord) : ℝ :=
  (sc.map fun s => D s.1 w x s.2).prod

def opsApply (ops : List (List (Fin (2 * n)))) (v : List (Fin 2)) (x : PlaneCoord) :
    BallModel n :=
  ops.foldr (fun P y => Jp j P (w x) y) (D v w x)

def ev (M : Mono n) (x : PlaneCoord) : BallModel n :=
  (M.c * scProd w M.sc x) • opsApply j w M.ops M.v x

def dSc (i : Fin 2) : List (List (Fin 2) × Fin (2 * n)) →
    List (List (List (Fin 2) × Fin (2 * n)))
  | [] => []
  | s :: t => ((i :: s.1, s.2) :: t) :: (dSc i t).map (s :: ·)

def dOps : List (List (Fin (2 * n))) → List (Fin (2 * n) × List (List (Fin (2 * n))))
  | [] => []
  | P :: t => (List.finRange (2 * n)).map (fun p => (p, (p :: P) :: t)) ++
      (dOps t).map (fun q => (q.1, P :: q.2))

def dM (i : Fin 2) (M : Mono n) : List (Mono n) :=
  (dSc i M.sc).map (fun sc' => ⟨M.c, sc', M.ops, M.v⟩) ++
  (dOps M.ops).map (fun q => ⟨M.c, ([i], q.1) :: M.sc, q.2, M.v⟩) ++
  [⟨M.c, M.sc, M.ops, i :: M.v⟩]

def L0 (n : ℕ) : List (Mono n) :=
  (List.finRange (2 * n)).map (fun p => ⟨-1, [([0], p)], [[p]], [1]⟩) ++
  (List.finRange (2 * n)).map (fun p => ⟨1, [([1], p)], [[], [p]], [1]⟩)

def Lst (n : ℕ) : List (Fin 2) → List (Mono n)
  | [] => L0 n
  | i :: α => (Lst n α).flatMap (dM i)

/-! ### Differentiation of the monomials -/

section Smooth

variable {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω)
  (hj : ContDiffOn ℝ ∞ j (ball 0 1)) (hmaps : MapsTo w Ω (ball 0 1))

include hΩ hw in
theorem lineD (β : List (Fin 2)) (i : Fin 2) {x : PlaneCoord} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => D β w (x + t • planeDir i)) (D (i :: β) w x) 0 :=
  hasLine (diffAt_dirs hΩ hw _ hx) _

include hΩ hw in
theorem lineCoord (β : List (Fin 2)) (p : Fin (2 * n)) (i : Fin 2) {x : PlaneCoord}
    (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => D β w (x + t • planeDir i) p) (D (i :: β) w x p) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp_hasDerivAt 0 (lineD w hΩ hw β i hx)

include hΩ hw hj hmaps in
theorem lineJp (P : List (Fin (2 * n))) (i : Fin 2) {x : PlaneCoord} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => Jp j P (w (x + t • planeDir i)))
      (∑ p, D [i] w x p • Jp j (p :: P) (w x)) 0 := by
  have h1 : DifferentiableAt ℝ (Jp j P) (w x) := diffAt_dirs isOpen_ball hj _ (hmaps hx)
  have h2 : HasDerivAt (fun t : ℝ => w (x + t • planeDir i)) (D [i] w x) 0 :=
    lineD w hΩ hw [] i hx
  have h3 : HasFDerivAt (Jp j P) (fderiv ℝ (Jp j P) (w x)) (w (x + (0 : ℝ) • planeDir i)) := by
    simpa using h1.hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
  have h5 : fderiv ℝ (Jp j P) (w x) (D [i] w x) =
      ∑ p, D [i] w x p • Jp j (p :: P) (w x) := by
    conv_lhs => rw [← sum_single (D [i] w x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]
    rfl
  rw [h5] at h4
  exact h4

include hΩ hw in
theorem lineScProd (sc : List (List (Fin 2) × Fin (2 * n))) (i : Fin 2) {x : PlaneCoord}
    (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => scProd w sc (x + t • planeDir i))
      (((dSc i sc).map fun sc' => scProd w sc' x).sum) 0 := by
  induction sc with
  | nil => simpa [scProd, dSc] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | cons s t ih =>
    have h := (lineCoord w hΩ hw s.1 s.2 i hx).mul ih
    have e1 : (fun t' : ℝ => scProd w (s :: t) (x + t' • planeDir i)) =
        fun t' : ℝ => D s.1 w (x + t' • planeDir i) s.2 * scProd w t (x + t' • planeDir i) := by
      funext t'
      simp [scProd]
    have e2 : ((dSc i (s :: t)).map fun sc' => scProd w sc' x).sum =
        D (i :: s.1) w x s.2 * scProd w t x +
          D s.1 w x s.2 * ((dSc i t).map fun sc' => scProd w sc' x).sum := by
      have e3 : ((fun sc' => scProd w sc' x) ∘ fun u => s :: u) =
          fun u => D s.1 w x s.2 * scProd w u x := by
        funext u
        simp [scProd]
      rw [dSc, List.map_cons, List.sum_cons, List.map_map, e3, List.sum_map_mul_left]
      simp [scProd]
    rw [e1, e2]
    simpa using h

include hΩ hw hj hmaps in
theorem lineOps (ops : List (List (Fin (2 * n)))) (v : List (Fin 2)) (i : Fin 2)
    {x : PlaneCoord} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => opsApply j w ops v (x + t • planeDir i))
      (((dOps ops).map fun q => D [i] w x q.1 • opsApply j w q.2 v x).sum +
        opsApply j w ops (i :: v) x) 0 := by
  induction ops with
  | nil => simpa [opsApply, dOps] using lineD w hΩ hw v i hx
  | cons P t ih =>
    have h := (lineJp j w hΩ hw hj hmaps P i hx).clm_apply ih
    have e1 : (fun t' : ℝ => opsApply j w (P :: t) v (x + t' • planeDir i)) =
        fun t' : ℝ => Jp j P (w (x + t' • planeDir i))
          (opsApply j w t v (x + t' • planeDir i)) := rfl
    have e2 : ((dOps (P :: t)).map fun q => D [i] w x q.1 • opsApply j w q.2 v x).sum +
          opsApply j w (P :: t) (i :: v) x =
        (∑ p, D [i] w x p • Jp j (p :: P) (w x)) (opsApply j w t v x) +
          Jp j P (w x) (((dOps t).map fun q => D [i] w x q.1 • opsApply j w q.2 v x).sum +
            opsApply j w t (i :: v) x) := by
      have e3 : Jp j P (w x) (((dOps t).map fun q => D [i] w x q.1 • opsApply j w q.2 v x).sum) =
          ((dOps t).map fun q => D [i] w x q.1 • opsApply j w (P :: q.2) v x).sum := by
        rw [map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply, map_smul]
        rfl
      have e4 : (∑ p, D [i] w x p • Jp j (p :: P) (w x)) (opsApply j w t v x) =
          ((List.finRange (2 * n)).map fun p =>
            D [i] w x p • opsApply j w ((p :: P) :: t) v x).sum := by
        rw [ContinuousLinearMap.sum_apply, Fin.sum_univ_def]
        rfl
      rw [map_add, e3, e4, dOps, List.map_append, List.sum_append, List.map_map, List.map_map,
        add_assoc]
      rfl
    rw [e1, e2]
    simpa using h

include hΩ hw hj hmaps in
theorem lineEv (M : Mono n) (i : Fin 2) {x : PlaneCoord} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => ev j w M (x + t • planeDir i))
      (((dM i M).map fun M' => ev j w M' x).sum) 0 := by
  have h := ((lineScProd w hΩ hw M.sc i hx).const_mul M.c).smul
    (lineOps j w hΩ hw hj hmaps M.ops M.v i hx)
  have e : ((dM i M).map fun M' => ev j w M' x).sum =
      (M.c * scProd w M.sc x) •
          (((dOps M.ops).map fun q => D [i] w x q.1 • opsApply j w q.2 M.v x).sum +
            opsApply j w M.ops (i :: M.v) x) +
        (M.c * ((dSc i M.sc).map fun sc' => scProd w sc' x).sum) • opsApply j w M.ops M.v x := by
    have e1 : (((dSc i M.sc).map fun sc' => (⟨M.c, sc', M.ops, M.v⟩ : Mono n)).map
          fun M' => ev j w M' x).sum =
        (M.c * ((dSc i M.sc).map fun sc' => scProd w sc' x).sum) •
          opsApply j w M.ops M.v x := by
      rw [List.map_map, ← List.sum_map_mul_left, ← sum_map_smul_const]
      rfl
    have e2 : (((dOps M.ops).map fun q =>
            (⟨M.c, ([i], q.1) :: M.sc, q.2, M.v⟩ : Mono n)).map fun M' => ev j w M' x).sum =
        (M.c * scProd w M.sc x) •
          ((dOps M.ops).map fun q => D [i] w x q.1 • opsApply j w q.2 M.v x).sum := by
      rw [List.map_map, List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, ev, smul_smul]
      congr 1
      simp only [scProd, List.map_cons, List.prod_cons]
      ring
    rw [dM, List.map_append, List.map_append, List.sum_append, List.sum_append, e1, e2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ev, smul_add]
    abel
  rw [e]
  have e0 : (fun t : ℝ => ev j w M (x + t • planeDir i)) =
      fun t : ℝ => (M.c * scProd w M.sc (x + t • planeDir i)) •
        opsApply j w M.ops M.v (x + t • planeDir i) := rfl
  rw [e0]
  simpa using h

include hΩ hw in
theorem eventually_line {x : PlaneCoord} (hx : x ∈ Ω) (i : Fin 2) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • planeDir i ∈ Ω := by
  have h : Continuous fun t : ℝ => x + t • planeDir i := by fun_prop
  exact h.continuousAt.preimage_mem_nhds (by simpa using hΩ.mem_nhds hx)

include hΩ hw hj hmaps in
theorem eqn_base
    (heq : ∀ x ∈ Ω, D [0] w x + j (w x) (D [1] w x) = 0)
    (hsq : ∀ x ∈ Ω, ∀ v, j (w x) (j (w x) v) = -v) {x : PlaneCoord} (hx : x ∈ Ω) :
    D [0, 0] w x + D [1, 1] w x = ((L0 n).map fun M => ev j w M x).sum := by
  have key : ∀ i : Fin 2, D (i :: [0]) w x =
      -((∑ p, D [i] w x p • Jp j [p] (w x) (D [1] w x)) + j (w x) (D (i :: [1]) w x)) := by
    intro i
    have h1 := lineD w hΩ hw [0] i hx
    have h2 := (lineOps j w hΩ hw hj hmaps [[]] [1] i hx).neg
    have h3 : (fun t : ℝ => D [0] w (x + t • planeDir i)) =ᶠ[𝓝 0]
        fun t : ℝ => -opsApply j w [[]] [1] (x + t • planeDir i) := by
      filter_upwards [eventually_line w hΩ hw hx i] with t ht
      exact eq_neg_of_add_eq_zero_left (heq _ ht)
    rw [(h1.congr_of_eventuallyEq h3.symm).unique h2]
    have e : ((dOps [([] : List (Fin (2 * n)))]).map fun q =>
        D [i] w x q.1 • opsApply j w q.2 [1] x).sum =
        ∑ p, D [i] w x p • Jp j [p] (w x) (D [1] w x) := by
      rw [Fin.sum_univ_def]
      simp only [dOps, List.map_nil, List.append_nil, List.map_map]
      rfl
    rw [e]
    rfl
  have h00 := key 0
  have h01 : D [0, 1] w x = D (1 :: [0]) w x :=
    dirs_swap hΩ hw (planeDir 0) (planeDir 1) hx
  have e1 : ((List.finRange (2 * n)).map fun p =>
        ev j w ⟨-1, [([0], p)], [[p]], [1]⟩ x).sum =
      -(∑ p, D [0] w x p • Jp j [p] (w x) (D [1] w x)) := by
    rw [← Finset.sum_neg_distrib, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [ev, scProd, opsApply, neg_smul]
  have e2 : ((List.finRange (2 * n)).map fun p =>
        ev j w ⟨1, [([1], p)], [[], [p]], [1]⟩ x).sum =
      j (w x) (∑ p, D [1] w x p • Jp j [p] (w x) (D [1] w x)) := by
    rw [map_sum, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [ev, scProd, opsApply, one_mul, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.foldr_cons, List.foldr_nil, map_smul]
    rfl
  have e3 : ((L0 n).map fun M => ev j w M x).sum =
      -(∑ p, D [0] w x p • Jp j [p] (w x) (D [1] w x)) +
        j (w x) (∑ p, D [1] w x p • Jp j [p] (w x) (D [1] w x)) := by
    rw [L0, List.map_append, List.sum_append, List.map_map, List.map_map]
    exact congrArg₂ (· + ·) e1 e2
  rw [e3]
  have h11 := key 1
  have h10 : D (1 :: [0]) w x = D [0, 1] w x := h01.symm
  rw [h10] at h11
  change D [0, 1] w x = -(_ + j (w x) (D [1, 1] w x)) at h11
  change D [0, 0] w x = -(_ + j (w x) (D [0, 1] w x)) at h00
  rw [h00, h11, map_neg, map_add, hsq x hx]
  abel

include hΩ hw in
theorem contDiffOn_lap : ContDiffOn ℝ ∞ (fun x => D [0, 0] w x + D [1, 1] w x) Ω :=
  (contDiffOn_dirs hΩ hw _).add (contDiffOn_dirs hΩ hw _)

include hΩ hw in
theorem swap3 (i k : Fin 2) (α : List (Fin 2)) :
    EqOn (D (i :: k :: k :: α) w) (D (k :: k :: i :: α) w) Ω := by
  intro x hx
  have h1 : D (i :: k :: k :: α) w x = D (k :: i :: k :: α) w x :=
    dirs_swap hΩ (contDiffOn_dirs hΩ hw ((k :: α).map planeDir)) (planeDir i) (planeDir k) hx
  have h2 : EqOn (D (i :: k :: α) w) (D (k :: i :: α) w) Ω :=
    dirs_swap hΩ (contDiffOn_dirs hΩ hw (α.map planeDir)) (planeDir i) (planeDir k)
  rw [h1, D_cons k (i :: k :: α), D_cons k (k :: i :: α),
    (eventuallyEq_of_mem (hΩ.mem_nhds hx) h2).fderiv_eq]

include hΩ hw in
theorem comm_lap (α : List (Fin 2)) :
    EqOn (D α (fun x => D [0, 0] w x + D [1, 1] w x))
      (fun x => D (0 :: 0 :: α) w x + D (1 :: 1 :: α) w x) Ω := by
  induction α with
  | nil => exact fun x _ => rfl
  | cons i α ih =>
    intro x hx
    have d0 : DifferentiableAt ℝ (D (0 :: 0 :: α) w) x := diffAt_dirs hΩ hw _ hx
    have d1 : DifferentiableAt ℝ (D (1 :: 1 :: α) w) x := diffAt_dirs hΩ hw _ hx
    rw [D_cons, (eventuallyEq_of_mem (hΩ.mem_nhds hx) ih).fderiv_eq, fderiv_add d0 d1,
      ContinuousLinearMap.add_apply, ← D_cons, ← D_cons]
    exact congrArg₂ (· + ·) (swap3 w hΩ hw i 0 α hx) (swap3 w hΩ hw i 1 α hx)

include hΩ hw hj hmaps in
theorem expand
    (heq : ∀ x ∈ Ω, D [0] w x + j (w x) (D [1] w x) = 0)
    (hsq : ∀ x ∈ Ω, ∀ v, j (w x) (j (w x) v) = -v) (α : List (Fin 2)) :
    EqOn (D α (fun x => D [0, 0] w x + D [1, 1] w x))
      (fun x => ((Lst n α).map fun M => ev j w M x).sum) Ω := by
  induction α with
  | nil => exact fun x hx => eqn_base j w hΩ hw hj hmaps heq hsq hx
  | cons i α ih =>
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => D α (fun x => D [0, 0] w x + D [1, 1] w x)
        (x + t • planeDir i)) (D (i :: α) (fun x => D [0, 0] w x + D [1, 1] w x) x) 0 :=
      hasLine (diffAt_dirs hΩ (contDiffOn_lap w hΩ hw) _ hx) _
    have h2 : HasDerivAt
        (fun t : ℝ => ((Lst n α).map fun M => ev j w M (x + t • planeDir i)).sum)
        (((Lst n α).map fun M => ((dM i M).map fun M' => ev j w M' x).sum).sum) 0 :=
      hasDerivAt_listSum _ _ _ fun M _ => lineEv j w hΩ hw hj hmaps M i hx
    have h3 : (fun t : ℝ => D α (fun x => D [0, 0] w x + D [1, 1] w x) (x + t • planeDir i))
        =ᶠ[𝓝 0] fun t : ℝ => ((Lst n α).map fun M => ev j w M (x + t • planeDir i)).sum := by
      filter_upwards [eventually_line w hΩ hw hx i] with t ht using ih ht
    rw [(h1.congr_of_eventuallyEq h3.symm).unique h2]
    show _ = (((Lst n α).flatMap (dM i)).map fun M => ev j w M x).sum
    rw [sum_map_flatMap]

end Smooth

/-! ### Degree bookkeeping -/

def Good (m : ℕ) (M : Mono n) : Prop :=
  (∀ s ∈ M.sc, 1 ≤ s.1.length) ∧ 1 ≤ M.v.length ∧
    (M.sc.map fun s => s.1.length - 1).sum + (M.v.length - 1) ≤ m ∧
    ∀ P ∈ M.ops, P.length ≤ m + 1

theorem dSc_spec (i : Fin 2) (sc : List (List (Fin 2) × Fin (2 * n))) :
    ∀ sc' ∈ dSc i sc, (∀ s ∈ sc, 1 ≤ s.1.length) → (∀ s ∈ sc', 1 ≤ s.1.length) ∧
      (sc'.map fun s => s.1.length - 1).sum = (sc.map fun s => s.1.length - 1).sum + 1 := by
  induction sc with
  | nil => simp [dSc]
  | cons s t ih =>
    intro sc' h hs
    have hs1 : 1 ≤ s.1.length := hs s (List.mem_cons_self _ _)
    have ht : ∀ u ∈ t, 1 ≤ u.1.length := fun u hu => hs u (List.mem_cons_of_mem _ hu)
    rw [dSc, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩
    · constructor
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · simp
        · exact ht a ha
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    · obtain ⟨h1, h2⟩ := ih u hu ht
      constructor
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hs1
        · exact h1 a ha
      · simp only [List.map_cons, List.sum_cons, h2]
        omega

theorem dOps_spec (ops : List (List (Fin (2 * n)))) (N : ℕ) :
    ∀ q ∈ dOps ops, (∀ P ∈ ops, P.length ≤ N) → ∀ P ∈ q.2, P.length ≤ N + 1 := by
  induction ops with
  | nil => simp [dOps]
  | cons P t ih =>
    intro q hq h Q hQ
    have hP := h P (List.mem_cons_self _ _)
    have ht : ∀ R ∈ t, R.length ≤ N := fun R hR => h R (List.mem_cons_of_mem _ hR)
    rw [dOps, List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨p, _, rfl⟩ | ⟨u, hu, rfl⟩
    · rcases List.mem_cons.1 hQ with rfl | hQ
      · simpa using hP
      · exact (ht Q hQ).trans (Nat.le_succ _)
    · rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hP.trans (Nat.le_succ _)
      · exact ih u hu ht Q hQ

theorem good_dM (i : Fin 2) (M : Mono n) (m : ℕ) (h : Good m M) :
    ∀ M' ∈ dM i M, Good (m + 1) M' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro M' hM'
  rw [dM, List.mem_append, List.mem_append, List.mem_map, List.mem_map,
    List.mem_singleton] at hM'
  rcases hM' with (⟨sc', hsc, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
  · obtain ⟨a, b⟩ := dSc_spec i M.sc sc' hsc h1
    refine ⟨a, h2, ?_, fun P hP => (h4 P hP).trans (by omega)⟩
    show (sc'.map fun s => s.1.length - 1).sum + (M.v.length - 1) ≤ m + 1
    omega
  · refine ⟨?_, h2, ?_, dOps_spec M.ops (m + 1) q hq h4⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · simp
      · exact h1 s hs
    · simp only [List.map_cons, List.sum_cons, List.length_singleton]
      omega
  · refine ⟨h1, by simp, ?_, fun P hP => (h4 P hP).trans (by omega)⟩
    simp only [List.length_cons]
    omega

theorem good_Lst (α : List (Fin 2)) : ∀ M ∈ Lst n α, Good α.length M := by
  induction α with
  | nil =>
    intro M hM
    rw [Lst, L0, List.mem_append, List.mem_map, List.mem_map] at hM
    rcases hM with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ <;> simp [Good]
  | cons i α ih =>
    intro M hM
    rw [Lst, List.mem_flatMap] at hM
    obtain ⟨M0, h0, h1⟩ := hM
    exact good_dM i M0 α.length (ih M0 h0) M h1

/-! ### Products of leaf norms -/

theorem abs_coord_le {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.le_sqrt_of_sq_le
  have := Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa using this

theorem prod_le_pow (Λ : ℝ) (hΛ : 0 ≤ Λ) (N : ℕ → ℝ) (hN : ∀ t, 0 ≤ N t) (l : List ℕ)
    (h : ∀ t ∈ l, N t ≤ Λ) : (l.map N).prod ≤ Λ ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine mul_le_mul (h a (List.mem_cons_self _ _))
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht)) (List.prod_nonneg fun x hx => ?_) hΛ
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
    exact hN t

theorem prod_erase (N : ℕ → ℝ) {l : List ℕ} {t : ℕ} (h : t ∈ l) :
    (l.map N).prod = N t * ((l.erase t).map N).prod := by
  rw [((List.perm_cons_erase h).map N).prod_eq, List.map_cons, List.prod_cons]

theorem excess_erase {l : List ℕ} {t : ℕ} (h : t ∈ l) :
    (l.map fun u => u - 1).sum = (t - 1) + ((l.erase t).map fun u => u - 1).sum := by
  rw [((List.perm_cons_erase h).map fun u => u - 1).sum_eq, List.map_cons, List.sum_cons]

theorem le_excess {l : List ℕ} {u : ℕ} (h : u ∈ l) : u - 1 ≤ (l.map fun u => u - 1).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (fun u => u - 1) h)

/-- One large leaf and all other leaves bounded. -/
theorem prod_one_large (Λ : ℝ) (hΛ : 1 ≤ Λ) (N : ℕ → ℝ) (hN : ∀ t, 0 ≤ N t) {l : List ℕ}
    {t : ℕ} (h : t ∈ l) (hrest : ∀ u ∈ l.erase t, N u ≤ Λ) (F : ℝ) (hF : N t ≤ F) :
    (l.map N).prod ≤ Λ ^ l.length * F := by
  have h0 : 0 ≤ F := (hN t).trans hF
  have hp : ((l.erase t).map N).prod ≤ Λ ^ l.length :=
    (prod_le_pow Λ (zero_le_one.trans hΛ) N hN _ hrest).trans
      (pow_le_pow_right₀ hΛ (List.length_erase_le _ _))
  have hp0 : 0 ≤ ((l.erase t).map N).prod := by
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
    exact hN u
  rw [prod_erase N h, mul_comm]
  exact mul_le_mul hp hF (hN t) (pow_nonneg (zero_le_one.trans hΛ) _)

theorem prod_three (Λ : ℝ) (hΛ : 1 ≤ Λ) (N : ℕ → ℝ) (hN : ∀ t, 0 ≤ N t) (m : ℕ) (hm : 3 ≤ m)
    (l : List ℕ) (h1 : ∀ t ∈ l, 1 ≤ t) (h2 : (l.map fun u => u - 1).sum ≤ m)
    (hlow : ∀ t, 1 ≤ t → t < m → N t ≤ Λ) :
    (l.map N).prod ≤ Λ ^ l.length * (1 + N m + N (m + 1)) := by
  have a := hN m
  have b := hN (m + 1)
  by_cases h : ∃ t ∈ l, m ≤ t
  · obtain ⟨t, ht, hmt⟩ := h
    have he := excess_erase ht
    refine prod_one_large Λ hΛ N hN ht (fun u hu => ?_) _ ?_
    · have h3 := le_excess hu
      exact hlow u (h1 u (List.mem_of_mem_erase hu)) (by omega)
    · have h4 : t = m ∨ t = m + 1 := by omega
      rcases h4 with rfl | rfl <;> linarith
  · push_neg at h
    refine (prod_le_pow Λ (zero_le_one.trans hΛ) N hN l fun t ht =>
      hlow t (h1 t ht) (h t ht)).trans ?_
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hΛ) _) (by linarith)

theorem prod_small (Λ : ℝ) (hΛ : 1 ≤ Λ) (N : ℕ → ℝ) (hN : ∀ t, 0 ≤ N t) (hlow : N 1 ≤ Λ)
    (l : List ℕ) (h : ∀ t ∈ l, t = 1 ∨ t = 2) :
    (l.map N).prod ≤ Λ ^ l.length * (1 + N 2) ^ (l.map fun u => u - 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
    have h2 := hN 2
    have ha : N a ≤ Λ * (1 + N 2) ^ (a - 1) := by
      rcases h a (List.mem_cons_self _ _) with rfl | rfl
      · simpa using hlow
      · simp only [Nat.add_one_sub_one, pow_one]
        nlinarith
    have hp0 : 0 ≤ (l.map N).prod := by
      refine List.prod_nonneg fun x hx => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
      exact hN u
    rw [List.map_cons, List.prod_cons, List.length_cons, List.map_cons, List.sum_cons]
    refine (mul_le_mul ha (ih fun t ht => h t (List.mem_cons_of_mem _ ht)) hp0
      (mul_nonneg hΛ0 (pow_nonneg (by linarith) _))).trans (le_of_eq ?_)
    rw [pow_succ', pow_add]
    ring

theorem prod_two (Λ : ℝ) (hΛ : 1 ≤ Λ) (N : ℕ → ℝ) (hN : ∀ t, 0 ≤ N t) (hlow : N 1 ≤ Λ)
    (l : List ℕ) (h1 : ∀ t ∈ l, 1 ≤ t) (h2 : (l.map fun u => u - 1).sum ≤ 2) :
    (l.map N).prod ≤ Λ ^ l.length * ((1 + N 2) ^ 2 + N 3) := by
  have a := hN 2
  have b := hN 3
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  by_cases h : 3 ∈ l
  · have he := excess_erase h
    refine prod_one_large Λ hΛ N hN h (fun u hu => ?_) _ ?_
    · have h3 := le_excess hu
      have h4 := h1 u (List.mem_of_mem_erase hu)
      have h5 : u = 1 := by omega
      rw [h5]
      exact hlow
    · have := sq_nonneg (1 + N 2)
      linarith
  · have h12 : ∀ t ∈ l, t = 1 ∨ t = 2 := by
      intro t ht
      have h3 := le_excess ht
      have h4 := h1 t ht
      have h5 : t ≠ 3 := fun h6 => h (h6 ▸ ht)
      omega
    refine (prod_small Λ hΛ N hN hlow l h12).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΛ0 _)
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + N 2) h2
    linarith

theorem prod_first (Λ : ℝ) (hΛ : 1 ≤ Λ) (N : ℕ → ℝ) (hN : ∀ t, 0 ≤ N t) (hlow : N 1 ≤ Λ)
    (l : List ℕ) (h1 : ∀ t ∈ l, 1 ≤ t) (h2 : (l.map fun u => u - 1).sum ≤ 1) :
    (l.map N).prod ≤ Λ ^ l.length * (1 + N 2) := by
  have a := hN 2
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have h12 : ∀ t ∈ l, t = 1 ∨ t = 2 := by
    intro t ht
    have h3 := le_excess ht
    have h4 := h1 t ht
    omega
  refine (prod_small Λ hΛ N hN hlow l h12).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΛ0 _)
  have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + N 2) h2
  simpa using this

/-! ### Jet norms -/

def Sq (t : ℕ) (x : PlaneCoord) : ℝ := ∑ α : Fin t → Fin 2, ‖D (List.ofFn α) w x‖ ^ 2

def T (t : ℕ) (x : PlaneCoord) : ℝ := Real.sqrt (Sq w t x)

theorem Sq_nonneg (t : ℕ) (x : PlaneCoord) : 0 ≤ Sq w t x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem T_nonneg (t : ℕ) (x : PlaneCoord) : 0 ≤ T w t x := Real.sqrt_nonneg _

theorem T_sq (t : ℕ) (x : PlaneCoord) : T w t x ^ 2 = Sq w t x :=
  Real.sq_sqrt (Sq_nonneg w t x)

theorem norm_D_le (β : List (Fin 2)) (x : PlaneCoord) : ‖D β w x‖ ≤ T w β.length x := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.single_le_sum (f := fun α : Fin β.length → Fin 2 => ‖D (List.ofFn α) w x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ fun q => β.get q)
  have h' : ‖D (List.ofFn fun q => β.get q) w x‖ ^ 2 ≤ Sq w β.length x := h
  have e : (List.ofFn fun q => β.get q) = β := List.ofFn_get β
  rwa [e] at h'

theorem norm_D_ofFn_le {t : ℕ} (α : Fin t → Fin 2) (x : PlaneCoord) :
    ‖D (List.ofFn α) w x‖ ≤ T w t x := by
  simpa using norm_D_le w (List.ofFn α) x

theorem norm_D_cons_le {t : ℕ} (i : Fin 2) (α : Fin t → Fin 2) (x : PlaneCoord) :
    ‖D (i :: List.ofFn α) w x‖ ≤ T w (t + 1) x := by
  simpa using norm_D_le w (i :: List.ofFn α) x

def G1 (t : ℕ) (i : Fin 2) (x : PlaneCoord) : ℝ :=
  ∑ α : Fin t → Fin 2, 2 * ⟪D (List.ofFn α) w x, D (i :: List.ofFn α) w x⟫_ℝ

def H1 (t : ℕ) (i : Fin 2) (x : PlaneCoord) : ℝ :=
  ∑ α : Fin t → Fin 2, (2 * ‖D (i :: List.ofFn α) w x‖ ^ 2 +
    2 * ⟪D (List.ofFn α) w x, D (i :: i :: List.ofFn α) w x⟫_ℝ)

def lapD (α : List (Fin 2)) (x : PlaneCoord) : BallModel n :=
  D (0 :: 0 :: α) w x + D (1 :: 1 :: α) w x

theorem Sq_succ (t : ℕ) (x : PlaneCoord) :
    Sq w (t + 1) x = ∑ i : Fin 2, ∑ α : Fin t → Fin 2, ‖D (i :: List.ofFn α) w x‖ ^ 2 := by
  rw [Sq, ← (Fin.consEquiv fun _ : Fin (t + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

theorem H1_sum (t : ℕ) (x : PlaneCoord) :
    H1 w t 0 x + H1 w t 1 x = 2 * Sq w (t + 1) x +
      ∑ α : Fin t → Fin 2, 2 * ⟪D (List.ofFn α) w x, lapD w (List.ofFn α) x⟫_ℝ := by
  rw [Sq_succ, Fin.sum_univ_two]
  simp only [H1, lapD, inner_add_right, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem card_words (t : ℕ) : (Finset.univ : Finset (Fin t → Fin 2)).card = 2 ^ t := by simp

theorem sum_words_le (t : ℕ) (f : (Fin t → Fin 2) → ℝ) (c : ℝ) (h : ∀ α, |f α| ≤ c) :
    |∑ α, f α| ≤ 2 ^ t * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun α => |f α|) c fun α _ => h α
  simpa [card_words] using this

theorem abs_two_inner_le (a b : BallModel n) {p q : ℝ} (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) :
    |2 * ⟪a, b⟫_ℝ| ≤ 2 * (p * q) := by
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm a b).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))) zero_le_two

theorem inner_lap_le (t : ℕ) (x : PlaneCoord) (c : ℝ)
    (h : ∀ α : Fin t → Fin 2, ‖lapD w (List.ofFn α) x‖ ≤ c) :
    |∑ α : Fin t → Fin 2, 2 * ⟪D (List.ofFn α) w x, lapD w (List.ofFn α) x⟫_ℝ| ≤
      2 ^ t * (2 * (T w t x * c)) :=
  sum_words_le t _ _ fun α => abs_two_inner_le _ _ (norm_D_ofFn_le w α x) (h α)

theorem G1_le (t : ℕ) (i : Fin 2) (x : PlaneCoord) :
    |G1 w t i x| ≤ 2 ^ t * (2 * (T w t x * T w (t + 1) x)) :=
  sum_words_le t _ _ fun α =>
    abs_two_inner_le _ _ (norm_D_ofFn_le w α x) (norm_D_cons_le w i α x)

/-! ### Second order jets along the coordinate lines and the maximum principle -/

def Jet2 (U : Set PlaneCoord) (f : PlaneCoord → ℝ) (g h : Fin 2 → PlaneCoord → ℝ) : Prop :=
  ∀ i, ∀ x ∈ U, HasDerivAt (fun s : ℝ => f (x + s • planeDir i)) (g i x) 0 ∧
    HasDerivAt (fun s : ℝ => g i (x + s • planeDir i)) (h i x) 0

theorem Jet2.add {U f g h f' g' h'} (a : Jet2 U f g h) (b : Jet2 U f' g' h') :
    Jet2 U (fun x => f x + f' x) (fun i x => g i x + g' i x) (fun i x => h i x + h' i x) :=
  fun i x hx => ⟨(a i x hx).1.add (b i x hx).1, (a i x hx).2.add (b i x hx).2⟩

theorem Jet2.mono {U V f g h} (a : Jet2 U f g h) (hVU : V ⊆ U) : Jet2 V f g h :=
  fun i x hx => a i x (hVU hx)

theorem Jet2.const (U : Set PlaneCoord) (c : ℝ) :
    Jet2 U (fun _ => c) (fun _ _ => 0) (fun _ _ => 0) :=
  fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem Jet2.mul {U f g h f' g' h'} (a : Jet2 U f g h) (b : Jet2 U f' g' h') :
    Jet2 U (fun x => f x * f' x) (fun i x => g i x * f' x + f x * g' i x)
      (fun i x => h i x * f' x + 2 * (g i x * g' i x) + f x * h' i x) := by
  intro i x hx
  constructor
  · simpa using (a i x hx).1.mul (b i x hx).1
  · have h1 := ((a i x hx).2.mul (b i x hx).1).add ((a i x hx).1.mul (b i x hx).2)
    simp only [zero_smul, add_zero] at h1
    refine h1.congr_deriv ?_
    ring

theorem jet_eta (U : Set PlaneCoord) (ρ : ℝ) :
    Jet2 U (fun x => ρ ^ 2 - ‖x - localCentre‖ ^ 2)
      (fun i x => -(2 * (x i - localCentre i))) (fun _ _ => -2) := by
  intro i x _
  constructor
  · have h : HasDerivAt (fun s : ℝ => (x - localCentre) + s • planeDir i) (planeDir i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir i)).const_add (x - localCentre)
    have h' := (h.norm_sq).const_sub (ρ ^ 2)
    have e : (fun s : ℝ => ρ ^ 2 - ‖x + s • planeDir i - localCentre‖ ^ 2) =
        fun s : ℝ => ρ ^ 2 - ‖(x - localCentre) + s • planeDir i‖ ^ 2 := by
      funext s
      rw [show x + s • planeDir i - localCentre = (x - localCentre) + s • planeDir i by abel]
    rw [e]
    simpa [planeDir, EuclideanSpace.inner_single_right] using h'
  · have e : (fun s : ℝ => -(2 * ((x + s • planeDir i) i - localCentre i))) =
        fun s : ℝ => -(2 * (x i + s - localCentre i)) := by
      funext s
      simp [planeDir]
    rw [e]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add (x i)).sub_const
      (localCentre i)).const_mul 2).neg
    simpa using h

include w in
theorem jet_Sq {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (t : ℕ) :
    Jet2 Ω (Sq w t) (G1 w t) (H1 w t) := by
  intro i x hx
  constructor
  · have h := HasDerivAt.sum (u := Finset.univ) fun (α : Fin t → Fin 2) _ =>
      (lineD w hΩ hw (List.ofFn α) i hx).norm_sq
    simp only [zero_smul, add_zero] at h
    exact h
  · have h := HasDerivAt.sum (u := Finset.univ) fun (α : Fin t → Fin 2) _ =>
      ((lineD w hΩ hw (List.ofFn α) i hx).inner ℝ
        (lineD w hΩ hw (i :: List.ofFn α) i hx)).const_mul 2
    simp only [zero_smul, add_zero] at h
    have e : H1 w t i x = ∑ α : Fin t → Fin 2,
        2 * (⟪D (List.ofFn α) w x, D (i :: i :: List.ofFn α) w x⟫_ℝ +
          ⟪D (i :: List.ofFn α) w x, D (i :: List.ofFn α) w x⟫_ℝ) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [e]
    exact h

theorem contOn_Sq {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (t : ℕ) :
    ContinuousOn (Sq w t) Ω :=
  continuousOn_finset_sum _ fun _ _ => ((contDiffOn_dirs hΩ hw _).continuousOn.norm).pow 2

theorem max_principle {ρ : ℝ} (hρ : 0 ≤ ρ) {f : PlaneCoord → ℝ} {g h : Fin 2 → PlaneCoord → ℝ}
    (hf : Jet2 (closedBall localCentre ρ) f g h)
    (hc : ContinuousOn f (closedBall localCentre ρ)) :
    ∃ x0 ∈ closedBall localCentre ρ, (∀ x ∈ closedBall localCentre ρ, f x ≤ f x0) ∧
      (x0 ∈ ball localCentre ρ → ∀ i, g i x0 = 0 ∧ h i x0 ≤ 0) := by
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_closedBall localCentre ρ).exists_isMaxOn
    ⟨localCentre, mem_closedBall_self hρ⟩ hc
  refine ⟨x0, hx0, fun x hx => hmax hx, fun hint i => ?_⟩
  have hline : ∀ᶠ t : ℝ in 𝓝 0, x0 + t • planeDir i ∈ ball localCentre ρ := by
    have h : Continuous fun t : ℝ => x0 + t • planeDir i := by fun_prop
    exact h.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hint)
  have hd : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (x0 + s • planeDir i))
      (g i (x0 + t • planeDir i)) t ∧ f (x0 + t • planeDir i) ≤ f x0 := by
    filter_upwards [hline] with t ht
    have htc := ball_subset_closedBall ht
    refine ⟨?_, hmax htc⟩
    have h1 := (hf i _ htc).1
    have h2 : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have h3 := HasDerivAt.scomp_of_eq t h1 h2 (sub_self t).symm
    have e : ((fun s : ℝ => f (x0 + t • planeDir i + s • planeDir i)) ∘ fun u => u - t) =
        fun s : ℝ => f (x0 + s • planeDir i) := by
      funext u
      simp only [Function.comp_apply]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [e, one_smul] at h3
    exact h3
  have hzero : g i x0 = 0 := by
    have h0 := hd.self_of_nhds.1
    simp only [zero_smul, add_zero] at h0
    have hmaxl : IsLocalMax (fun s : ℝ => f (x0 + s • planeDir i)) 0 := by
      filter_upwards [hd] with t ht
      simpa using ht.2
    exact hmaxl.hasDerivAt_eq_zero h0
  refine ⟨hzero, not_lt.1 fun hpos => ?_⟩
  have h2 := (hf i x0 hx0).2
  have hsl := h2.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g i (x0 + t • planeDir i) := by
    filter_upwards [hsl.eventually (eventually_gt_nhds hpos), self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, zero_smul, add_zero, hzero, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.2 (le_of_lt htpos))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hev)
  have hmem : ∀ t ∈ Icc (0 : ℝ) (ε / 2), dist t 0 < ε := by
    intro t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => f (x0 + s • planeDir i)) (fun t => g i (x0 + t • planeDir i)) hε2
    (fun t ht => (hball (hmem t ht)).1.1.continuousAt.continuousWithinAt)
    (fun t ht => (hball (hmem t (Ioo_subset_Icc_self ht))).1.1)
  have hcpos := (hball (hmem c (Ioo_subset_Icc_self hc1))).2 hc1.1
  have hle := (hball (hmem (ε / 2) (right_mem_Icc.2 hε2.le))).1.2
  rw [hc2] at hcpos
  simp only [zero_smul, add_zero, sub_zero] at hcpos
  have := (div_pos_iff_of_pos_right hε2).1 hcpos
  linarith

theorem mem_sphere_of_not_ball {x : PlaneCoord} {ρ : ℝ} (h : x ∈ closedBall localCentre ρ)
    (h' : x ∉ ball localCentre ρ) : ρ ^ 2 - ‖x - localCentre‖ ^ 2 = 0 := by
  rw [mem_closedBall, dist_eq_norm] at h
  rw [mem_ball, dist_eq_norm, not_lt] at h'
  rw [le_antisymm h h', sub_self]

theorem grad_eta_sq (x : PlaneCoord) :
    (-(2 * (x 0 - localCentre 0))) ^ 2 + (-(2 * (x 1 - localCentre 1))) ^ 2 =
      4 * ‖x - localCentre‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

set_option maxHeartbeats 800000 in
/-- Functions with `ΔΦ ≥ κ Φ² - c` are bounded on smaller discs. -/
theorem osserman (ρ1 ρ2 κ c : ℝ) (h2 : 0 < ρ2) (h12 : ρ2 < ρ1) (hκ : 0 < κ) (hc : 0 ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : PlaneCoord → ℝ) (g h : Fin 2 → PlaneCoord → ℝ),
      Jet2 (closedBall localCentre ρ1) f g h → ContinuousOn f (closedBall localCentre ρ1) →
      (∀ x ∈ closedBall localCentre ρ1, 0 ≤ f x) →
      (∀ x ∈ ball localCentre ρ1, κ * f x ^ 2 - c ≤ h 0 x + h 1 x) →
      ∀ x ∈ closedBall localCentre ρ2, f x ≤ M := by
  have h1 : 0 < ρ1 := h2.trans h12
  set δ := ρ1 ^ 2 - ρ2 ^ 2 with hδdef
  have hδ : 0 < δ := by
    have := pow_lt_pow_left₀ h12 h2.le two_ne_zero
    rw [hδdef]
    linarith
  set M0 := max 1 ((96 * ρ1 ^ 6 + c * ρ1 ^ 16) / κ) with hM0
  have hM00 : 0 ≤ M0 := zero_le_one.trans (le_max_left _ _)
  refine ⟨M0 / δ ^ 4, div_nonneg hM00 (pow_nonneg hδ.le _), fun f g h hf hcf hf0 hlap x hx => ?_⟩
  set η : PlaneCoord → ℝ := fun x => ρ1 ^ 2 - ‖x - localCentre‖ ^ 2 with hη
  have jη := jet_eta (closedBall localCentre ρ1) ρ1
  have j2 := jη.mul jη
  have j4 := j2.mul j2
  have jΨ := j4.mul hf
  have hηc : Continuous η := by
    rw [hη]
    fun_prop
  obtain ⟨x0, hx0, hmax, hint⟩ := max_principle h1.le jΨ
    (((hηc.mul hηc).mul (hηc.mul hηc)).continuousOn.mul hcf)
  have hΨ0 : (η x0 * η x0) * (η x0 * η x0) * f x0 ≤ M0 := by
    by_cases hb : x0 ∈ ball localCentre ρ1
    swap
    · have : η x0 = 0 := mem_sphere_of_not_ball hx0 hb
      rw [this]
      simpa using hM00
    have hηpos : 0 < η x0 := by
      have h := hb
      rw [mem_ball, dist_eq_norm] at h
      have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      simp only [hη]
      linarith
    have hηle : η x0 ≤ ρ1 ^ 2 := by
      simp only [hη]
      linarith [sq_nonneg ‖x0 - localCentre‖]
    have hr : ‖x0 - localCentre‖ ^ 2 ≤ ρ1 ^ 2 := by
      have h := hb
      rw [mem_ball, dist_eq_norm] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h.le 2
    have key : ∀ i : Fin 2, η x0 ^ 4 * h i x0 ≤
        (20 * η x0 ^ 2 * (-(2 * (x0 i - localCentre i))) ^ 2 + 8 * η x0 ^ 3) * f x0 := by
      intro i
      obtain ⟨hg, hh⟩ := hint hb i
      set d := -(2 * (x0 i - localCentre i)) with hd
      change _ = 0 at hg
      change _ ≤ 0 at hh
      change ((d * η x0 + η x0 * d) * (η x0 * η x0) + (η x0 * η x0) * (d * η x0 + η x0 * d)) *
        f x0 + (η x0 * η x0) * (η x0 * η x0) * g i x0 = 0 at hg
      have hg' : η x0 * g i x0 = -(4 * d * f x0) := by
        have h3 : η x0 ^ 3 * (η x0 * g i x0 + 4 * d * f x0) = 0 := by
          rw [← hg]
          ring
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 (pow_ne_zero _ hηpos.ne')
        · linarith
      change (((-2 * η x0 + 2 * (d * d) + η x0 * -2) * (η x0 * η x0) +
          2 * ((d * η x0 + η x0 * d) * (d * η x0 + η x0 * d)) +
          (η x0 * η x0) * (-2 * η x0 + 2 * (d * d) + η x0 * -2)) * f x0 +
        2 * (((d * η x0 + η x0 * d) * (η x0 * η x0) +
          (η x0 * η x0) * (d * η x0 + η x0 * d)) * g i x0) +
        (η x0 * η x0) * (η x0 * η x0) * h i x0) ≤ 0 at hh
      have e : ((-2 * η x0 + 2 * (d * d) + η x0 * -2) * (η x0 * η x0) +
          2 * ((d * η x0 + η x0 * d) * (d * η x0 + η x0 * d)) +
          (η x0 * η x0) * (-2 * η x0 + 2 * (d * d) + η x0 * -2)) * f x0 +
        2 * (((d * η x0 + η x0 * d) * (η x0 * η x0) +
          (η x0 * η x0) * (d * η x0 + η x0 * d)) * g i x0) +
        (η x0 * η x0) * (η x0 * η x0) * h i x0 =
          (12 * η x0 ^ 2 * d ^ 2 - 8 * η x0 ^ 3) * f x0 + 8 * η x0 ^ 2 * d * (η x0 * g i x0) +
            η x0 ^ 4 * h i x0 := by ring
      rw [e, hg'] at hh
      linarith [hh]
    have hsum : η x0 ^ 4 * (h 0 x0 + h 1 x0) ≤ 96 * ρ1 ^ 6 * f x0 := by
      have hk0 := key 0
      have hk1 := key 1
      have hgr := grad_eta_sq x0
      have hb1 : 20 * η x0 ^ 2 * (4 * ‖x0 - localCentre‖ ^ 2) + 16 * η x0 ^ 3 ≤ 96 * ρ1 ^ 6 := by
        have a1 : η x0 ^ 2 ≤ (ρ1 ^ 2) ^ 2 := pow_le_pow_left₀ hηpos.le hηle 2
        have a2 : η x0 ^ 3 ≤ (ρ1 ^ 2) ^ 3 := pow_le_pow_left₀ hηpos.le hηle 3
        have a3 : η x0 ^ 2 * ‖x0 - localCentre‖ ^ 2 ≤ (ρ1 ^ 2) ^ 2 * ρ1 ^ 2 :=
          mul_le_mul a1 hr (sq_nonneg _) (by positivity)
        linarith [a2, a3]
      have hb2 := mul_le_mul_of_nonneg_right hb1 (hf0 x0 hx0)
      rw [← hgr] at hb2
      linarith [hk0, hk1, hb2]
    set Ψ := (η x0 * η x0) * (η x0 * η x0) * f x0 with hΨ
    have hΨe : Ψ = η x0 ^ 4 * f x0 := by
      rw [hΨ]
      ring
    have hΨnn : 0 ≤ Ψ := hΨe ▸ mul_nonneg (pow_nonneg hηpos.le _) (hf0 x0 hx0)
    have hmain : κ * Ψ ^ 2 ≤ 96 * ρ1 ^ 6 * Ψ + c * ρ1 ^ 16 := by
      have a1 := mul_le_mul_of_nonneg_left (hlap x0 hb) (pow_nonneg hηpos.le 8)
      have a2 := mul_le_mul_of_nonneg_left hsum (pow_nonneg hηpos.le 4)
      have a3 : η x0 ^ 8 ≤ ρ1 ^ 16 := by
        have := pow_le_pow_left₀ hηpos.le hηle 8
        rwa [← pow_mul] at this
      have a4 := mul_le_mul_of_nonneg_left a3 hc
      rw [hΨe]
      linarith [a1, a2, a4]
    rcases le_total Ψ 1 with h3 | h3
    · exact h3.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hκ]
      have h4 : c * ρ1 ^ 16 ≤ c * ρ1 ^ 16 * Ψ :=
        le_mul_of_one_le_right (mul_nonneg hc (pow_nonneg h1.le _)) h3
      have h5 : Ψ * (Ψ * κ) ≤ Ψ * (96 * ρ1 ^ 6 + c * ρ1 ^ 16) := by linarith [hmain, h4]
      exact le_of_mul_le_mul_left h5 (lt_of_lt_of_le one_pos h3)
  have hxc : x ∈ closedBall localCentre ρ1 := closedBall_subset_closedBall h12.le hx
  have hηx : δ ≤ η x := by
    rw [mem_closedBall, dist_eq_norm] at hx
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2
    simp only [hη, hδdef]
    linarith
  rw [le_div_iff₀ (pow_pos hδ _)]
  have h3 : δ ^ 4 ≤ (η x * η x) * (η x * η x) := by
    have e : (η x * η x) * (η x * η x) = η x ^ 4 := by ring
    rw [e]
    exact pow_le_pow_left₀ hδ.le hηx 4
  calc f x * δ ^ 4 ≤ f x * ((η x * η x) * (η x * η x)) :=
        mul_le_mul_of_nonneg_left h3 (hf0 x hxc)
    _ = (η x * η x) * (η x * η x) * f x := by ring
    _ ≤ _ := hmax x hxc
    _ ≤ M0 := hΨ0

/-! ### The hypotheses and the Laplacian bounds -/

structure Hyp (r : ℝ) (k : ℕ) (B : ℝ) (j : BallModel n → BallModel n →L[ℝ] BallModel n)
    (w : PlaneCoord → BallModel n) : Prop where
  unit : IsUnitBallStructure j
  jb : ∀ m ≤ k + 2, ∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B
  smooth : ∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ w x
  maps : Set.MapsTo w (Metric.closedBall localCentre r) (Metric.ball 0 1)
  eqn : ∀ x ∈ Metric.ball localCentre r,
    fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0
  grad : ∀ x ∈ Metric.ball localCentre r, ‖fderiv ℝ w x‖ ≤ B

variable {j w}

theorem Hyp.smoothOn {r k B} (H : Hyp r k B j w) : ContDiffOn ℝ ∞ w (ball localCentre r) :=
  fun x hx => (H.smooth x (ball_subset_closedBall hx)).contDiffWithinAt

theorem Hyp.norm_Jp {r k B} (H : Hyp r k B j w) (P : List (Fin (2 * n))) (hP : P.length ≤ k + 2)
    {z : BallModel n} (hz : z ∈ ball (0 : BallModel n) 1) : ‖Jp j P z‖ ≤ B := by
  have e : (P.map fun p => EuclideanSpace.single p (1 : ℝ)) =
      List.ofFn fun q : Fin P.length => EuclideanSpace.single (P.get q) (1 : ℝ) := by
    conv_lhs => rw [← List.ofFn_get P]
    rw [List.map_ofFn]
    rfl
  rw [Jp, e, dirs_ofFn isOpen_ball H.unit.1 _ _ z hz]
  refine ((iteratedFDeriv ℝ P.length j z).le_opNorm _).trans ?_
  simpa using H.jb P.length hP z hz

def KK (n : ℕ) (B Λ : ℝ) (α : List (Fin 2)) : ℝ :=
  ((Lst n α).map fun M => |M.c| * (max 1 B) ^ M.ops.length * Λ ^ (M.sc.length + 1)).sum

def KB (n : ℕ) (B Λ : ℝ) (t : ℕ) : ℝ := ∑ α : Fin t → Fin 2, KK n B Λ (List.ofFn α)

theorem KK_nonneg (n : ℕ) (B Λ : ℝ) (hΛ : 0 ≤ Λ) (α : List (Fin 2)) : 0 ≤ KK n B Λ α := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨M, _, rfl⟩ := List.mem_map.1 hx
  have : (0 : ℝ) ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  positivity

theorem KB_nonneg (n : ℕ) (B Λ : ℝ) (hΛ : 0 ≤ Λ) (t : ℕ) : 0 ≤ KB n B Λ t :=
  Finset.sum_nonneg fun _ _ => KK_nonneg n B Λ hΛ _

theorem KK_le_KB (n : ℕ) (B Λ : ℝ) (hΛ : 0 ≤ Λ) {t : ℕ} (α : Fin t → Fin 2) :
    KK n B Λ (List.ofFn α) ≤ KB n B Λ t :=
  Finset.single_le_sum (f := fun α : Fin t → Fin 2 => KK n B Λ (List.ofFn α))
    (fun _ _ => KK_nonneg n B Λ hΛ _) (Finset.mem_univ α)

theorem norm_ev_le (B : ℝ) (x : PlaneCoord) (M : Mono n)
    (hJ : ∀ P ∈ M.ops, ‖Jp j P (w x)‖ ≤ B) :
    ‖ev j w M x‖ ≤ |M.c| * (max 1 B) ^ M.ops.length *
      ((M.sc.map (fun s => s.1.length) ++ [M.v.length]).map fun t => T w t x).prod := by
  have hB : (0 : ℝ) ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  have h1 : ∀ sc : List (List (Fin 2) × Fin (2 * n)),
      |scProd w sc x| ≤ (sc.map fun s => T w s.1.length x).prod ∧
        0 ≤ (sc.map fun s => T w s.1.length x).prod := by
    intro sc
    induction sc with
    | nil => simp [scProd]
    | cons s t ih =>
      have hs : |D s.1 w x s.2| ≤ T w s.1.length x :=
        (abs_coord_le (D s.1 w x) s.2).trans (norm_D_le w s.1 x)
      simp only [scProd, List.map_cons, List.prod_cons, abs_mul] at ih ⊢
      exact ⟨mul_le_mul hs ih.1 (abs_nonneg _) (T_nonneg _ _ _),
        mul_nonneg (T_nonneg _ _ _) ih.2⟩
  have h2 : ∀ ops : List (List (Fin (2 * n))), (∀ P ∈ ops, ‖Jp j P (w x)‖ ≤ B) →
      ‖opsApply j w ops M.v x‖ ≤ (max 1 B) ^ ops.length * T w M.v.length x := by
    intro ops
    induction ops with
    | nil =>
      intro _
      simpa [opsApply] using norm_D_le w M.v x
    | cons P t ih =>
      intro h
      have hP : ‖Jp j P (w x)‖ ≤ max 1 B :=
        (h P (List.mem_cons_self _ _)).trans (le_max_right _ _)
      have ht := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
      show ‖Jp j P (w x) (opsApply j w t M.v x)‖ ≤ _
      refine ((Jp j P (w x)).le_opNorm _).trans ?_
      rw [List.length_cons, pow_succ', mul_assoc]
      exact mul_le_mul hP ht (norm_nonneg _) hB
  have h3 := h1 M.sc
  have h4 := h2 M.ops hJ
  rw [ev, norm_smul, Real.norm_eq_abs, abs_mul, List.map_append, List.prod_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have e : (M.sc.map ((fun t => T w t x) ∘ fun s => s.1.length)) =
      M.sc.map fun s => T w s.1.length x := rfl
  rw [e]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h3.1 (abs_nonneg _)) h4 (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) h3.2)).trans (le_of_eq ?_)
  ring

theorem lap_bound {r k B} (H : Hyp r k B j w) (α : List (Fin 2)) (hα : α.length ≤ k + 1)
    {x : PlaneCoord} (hx : x ∈ ball localCentre r) (Λ F : ℝ)
    (hF : ∀ M ∈ Lst n α, ((M.sc.map (fun s => s.1.length) ++ [M.v.length]).map
      fun t => T w t x).prod ≤ Λ ^ (M.sc.length + 1) * F) :
    ‖lapD w α x‖ ≤ KK n B Λ α * F := by
  have hmaps : MapsTo w (ball localCentre r) (ball 0 1) :=
    H.maps.mono_left ball_subset_closedBall
  have hsq : ∀ x ∈ ball localCentre r, ∀ v, j (w x) (j (w x) v) = -v :=
    fun x hx v => H.unit.2 _ (hmaps hx) v
  have e : lapD w α x = ((Lst n α).map fun M => ev j w M x).sum := by
    have a := comm_lap w isOpen_ball H.smoothOn α hx
    have b := expand j w isOpen_ball H.smoothOn H.unit.1 hmaps H.eqn hsq α hx
    exact a.symm.trans b
  rw [e, KK, ← List.sum_map_mul_right]
  refine norm_sum_map_le _ _ _ fun M hM => ?_
  have hg := good_Lst α M hM
  have hJ : ∀ P ∈ M.ops, ‖Jp j P (w x)‖ ≤ B := fun P hP =>
    H.norm_Jp P ((hg.2.2.2 P hP).trans (by omega)) (hmaps hx)
  refine (norm_ev_le B x M hJ).trans ?_
  have hB : (0 : ℝ) ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  rw [mul_assoc (|M.c| * (max 1 B) ^ M.ops.length)]
  exact mul_le_mul_of_nonneg_left (hF M hM) (mul_nonneg (abs_nonneg _) (pow_nonneg hB _))

theorem leaves {m : ℕ} (M : Mono n) (h : Good m M) :
    (∀ t ∈ M.sc.map (fun s => s.1.length) ++ [M.v.length], 1 ≤ t) ∧
      ((M.sc.map (fun s => s.1.length) ++ [M.v.length]).map fun u => u - 1).sum ≤ m ∧
      (M.sc.map (fun s => s.1.length) ++ [M.v.length]).length = M.sc.length + 1 := by
  refine ⟨fun t ht => ?_, ?_, by simp⟩
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact h.1 s hs
    · rw [List.mem_singleton.1 ht]
      exact h.2.1
  · rw [List.map_append, List.sum_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact h.2.2.1

theorem lap3 {r k B} (H : Hyp r k B j w) {m : ℕ} (hm : 3 ≤ m) (hmk : m ≤ k)
    (α : Fin m → Fin 2) {x : PlaneCoord} (hx : x ∈ ball localCentre r) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hlow : ∀ t, 1 ≤ t → t < m → T w t x ≤ Λ) :
    ‖lapD w (List.ofFn α) x‖ ≤ KB n B Λ m * (1 + T w m x + T w (m + 1) x) := by
  have h0 : 0 ≤ 1 + T w m x + T w (m + 1) x := by
    linarith [T_nonneg w m x, T_nonneg w (m + 1) x]
  refine (lap_bound H _ (by rw [List.length_ofFn]; omega) hx Λ _ fun M hM => ?_).trans
    (mul_le_mul_of_nonneg_right (KK_le_KB n B Λ (zero_le_one.trans hΛ) α) h0)
  obtain ⟨a, b, c⟩ := leaves M (good_Lst _ M hM)
  rw [List.length_ofFn] at b
  rw [← c]
  exact prod_three Λ hΛ _ (fun t => T_nonneg w t x) m hm _ a b hlow

theorem lap2 {r k B} (H : Hyp r k B j w) (hk : 2 ≤ k) (α : Fin 2 → Fin 2) {x : PlaneCoord}
    (hx : x ∈ ball localCentre r) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hlow : T w 1 x ≤ Λ) :
    ‖lapD w (List.ofFn α) x‖ ≤ KB n B Λ 2 * ((1 + T w 2 x) ^ 2 + T w 3 x) := by
  have h0 : 0 ≤ (1 + T w 2 x) ^ 2 + T w 3 x :=
    add_nonneg (sq_nonneg _) (T_nonneg w 3 x)
  refine (lap_bound H _ (by rw [List.length_ofFn]; omega) hx Λ _ fun M hM => ?_).trans
    (mul_le_mul_of_nonneg_right (KK_le_KB n B Λ (zero_le_one.trans hΛ) α) h0)
  obtain ⟨a, b, c⟩ := leaves M (good_Lst _ M hM)
  rw [List.length_ofFn] at b
  rw [← c]
  exact prod_two Λ hΛ _ (fun t => T_nonneg w t x) hlow _ a b

theorem lap1 {r k B} (H : Hyp r k B j w) (hk : 1 ≤ k) (α : Fin 1 → Fin 2) {x : PlaneCoord}
    (hx : x ∈ ball localCentre r) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hlow : T w 1 x ≤ Λ) :
    ‖lapD w (List.ofFn α) x‖ ≤ KB n B Λ 1 * (1 + T w 2 x) := by
  have h0 : 0 ≤ 1 + T w 2 x := by linarith [T_nonneg w 2 x]
  refine (lap_bound H _ (by rw [List.length_ofFn]; omega) hx Λ _ fun M hM => ?_).trans
    (mul_le_mul_of_nonneg_right (KK_le_KB n B Λ (zero_le_one.trans hΛ) α) h0)
  obtain ⟨a, b, c⟩ := leaves M (good_Lst _ M hM)
  rw [List.length_ofFn] at b
  rw [← c]
  exact prod_first Λ hΛ _ (fun t => T_nonneg w t x) hlow _ a b

theorem lap_low {r k B} (H : Hyp r k B j w) {p : ℕ} (hp : 2 ≤ p) (hpk : p + 1 ≤ k)
    (α : Fin p → Fin 2) {x : PlaneCoord} (hx : x ∈ ball localCentre r) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hlow : ∀ t, 1 ≤ t → t ≤ p → T w t x ≤ Λ) :
    ‖lapD w (List.ofFn α) x‖ ≤ KB n B Λ p * ((1 + Λ) ^ 2 * (1 + T w (p + 1) x)) := by
  have Kp := KB_nonneg n B Λ (zero_le_one.trans hΛ) p
  have N3 := T_nonneg w (p + 1) x
  have hbig : 1 + Λ ≤ (1 + Λ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hbig1 : 1 ≤ (1 + Λ) ^ 2 := one_le_pow₀ (by linarith)
  have hyb : T w (p + 1) x ≤ (1 + Λ) ^ 2 * T w (p + 1) x := le_mul_of_one_le_left N3 hbig1
  have Np := T_nonneg w p x
  have hTp : T w p x ≤ Λ := hlow p (by omega) le_rfl
  rcases eq_or_lt_of_le hp with h | h
  · subst h
    have a := lap2 H (by omega) α hx Λ hΛ (hlow 1 le_rfl (by omega))
    refine a.trans (mul_le_mul_of_nonneg_left ?_ Kp)
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + T w 2 x) (add_le_add_left hTp 1) 2
    show (1 + T w 2 x) ^ 2 + T w 3 x ≤ (1 + Λ) ^ 2 * (1 + T w 3 x)
    have hyb' : T w 3 x ≤ (1 + Λ) ^ 2 * T w 3 x := hyb
    linarith
  · have a := lap3 H (m := p) (by omega) (by omega) α hx Λ hΛ
      fun t ht ht' => hlow t ht (by omega)
    refine a.trans (mul_le_mul_of_nonneg_left ?_ Kp)
    linarith

/-! ### The two Bernstein steps -/

set_option maxHeartbeats 800000 in
theorem poly_two (Λ c1 c2 y z s A Am c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hs : 0 ≤ s) (hsΛ : s ≤ Λ) (hAd : A = 4096 * Λ ^ 2 + 1) (hAmd : Am = A + Λ ^ 2)
    (hc3d : c3 = 2 * c1 + 4 * (Am * c2) + Am * c2 ^ 2) :
    1 / (2 * Am ^ 2) * ((A + s ^ 2) * y ^ 2) ^ 2 - (c3 + 8 * c3 ^ 4) ≤
      (2 * y ^ 2 - c1 * (1 + y)) * y ^ 2 +
        (A + s ^ 2) * (2 * z ^ 2 - c2 * (y * ((1 + y) ^ 2 + z))) - 128 * (Λ * y ^ 2 * z) := by
  obtain ⟨a, ha⟩ : ∃ a, a = A + s ^ 2 := ⟨_, rfl⟩
  rw [← ha]
  have hA : 0 < A := by
    rw [hAd]
    positivity
  have haA : A ≤ a := by
    have := sq_nonneg s
    rw [ha]
    linarith
  have haAm : a ≤ Am := by
    have := pow_le_pow_left₀ hs hsΛ 2
    rw [ha, hAmd]
    linarith
  have ha0 : 0 < a := lt_of_lt_of_le hA haA
  have hAm : 0 < Am := lt_of_lt_of_le ha0 haAm
  have hc3 : 0 ≤ c3 := by
    have := hAm.le
    rw [hc3d]
    positivity
  have s1 : 128 * (Λ * y ^ 2 * z) ≤ y ^ 4 + 4096 * Λ ^ 2 * z ^ 2 := by
    nlinarith [sq_nonneg (y ^ 2 - 64 * Λ * z)]
  have s2 : 4096 * Λ ^ 2 * z ^ 2 ≤ a * z ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith
  have s3 : -(a * (c2 ^ 2 * y ^ 2)) ≤ a * z ^ 2 - a * c2 * y * z := by
    have h := mul_nonneg ha0.le (sq_nonneg (z - c2 * y / 2))
    have h' : 0 ≤ a * (c2 ^ 2 * y ^ 2) := by positivity
    nlinarith [h, h']
  have y1 : y ≤ 1 + y ^ 3 := by
    rcases le_total y 1 with h | h
    · linarith [pow_nonneg hy 3]
    · have := le_self_pow₀ h (three_ne_zero)
      linarith
  have y2 : y ^ 2 ≤ 1 + y ^ 3 := by
    rcases le_total y 1 with h | h
    · have := pow_le_one₀ (n := 2) hy h
      linarith [pow_nonneg hy 3]
    · have := pow_le_pow_right₀ h (show 2 ≤ 3 by norm_num)
      linarith
  have t1 : c1 * (1 + y) * y ^ 2 ≤ 2 * c1 * (1 + y ^ 3) := by
    have : y ^ 2 + y ^ 3 ≤ 2 * (1 + y ^ 3) := by linarith
    have := mul_le_mul_of_nonneg_left this hc1
    nlinarith [this]
  have t2 : a * (c2 * (y * (1 + y) ^ 2)) ≤ 4 * (Am * c2) * (1 + y ^ 3) := by
    have e : y * (1 + y) ^ 2 = y + 2 * y ^ 2 + y ^ 3 := by ring
    have h : y * (1 + y) ^ 2 ≤ 4 * (1 + y ^ 3) := by
      rw [e]
      linarith
    have h' := mul_le_mul haAm (mul_le_mul_of_nonneg_left h hc2)
      (mul_nonneg hc2 (by positivity)) hAm.le
    nlinarith [h']
  have t3 : a * (c2 ^ 2 * y ^ 2) ≤ Am * c2 ^ 2 * (1 + y ^ 3) := by
    have h := mul_le_mul haAm (mul_le_mul_of_nonneg_left y2 (sq_nonneg c2))
      (by positivity) hAm.le
    nlinarith [h]
  have t4 : c3 * y ^ 3 ≤ y ^ 4 / 2 + 8 * c3 ^ 4 := by
    rcases le_total y (2 * c3) with h | h
    · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 3) hc3
      have h2 : c3 * (2 * c3) ^ 3 = 8 * c3 ^ 4 := by ring
      have h3 := pow_nonneg hy 4
      linarith
    · have h1 := mul_le_mul_of_nonneg_right h (pow_nonneg hy 3)
      have h2 : y * y ^ 3 = y ^ 4 := by ring
      have h3 := pow_nonneg hc3 4
      nlinarith [h1]
  have t5 : 1 / (2 * Am ^ 2) * (a * y ^ 2) ^ 2 ≤ y ^ 4 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ ha0.le haAm 2
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hy 4)
    linarith [h']
  have e3 : c3 * (1 + y ^ 3) =
      2 * c1 * (1 + y ^ 3) + 4 * (Am * c2) * (1 + y ^ 3) + Am * c2 ^ 2 * (1 + y ^ 3) := by
    rw [hc3d]
    ring
  linarith [s1, s2, s3, t1, t2, t3, t4, t5, e3]

theorem step2_alg (L U V X S F h1 h2 h3 h4 g0 g1 a0 a1 : ℝ) (P : L ≤ U + V - 128 * X)
    (M1 : U ≤ (h1 + h2) * S) (M2 : V ≤ F * (h3 + h4)) (C0 : -(32 * X) ≤ g0 * a0)
    (C1 : -(32 * X) ≤ g1 * a1) :
    L ≤ (h1 * S + 2 * (g0 * a0) + F * h3) + (h2 * S + 2 * (g1 * a1) + F * h4) := by
  linarith

theorem stepm_alg (η d0 d1 y z Sm Sp g0 g1 h0 h1 l0 l1 k0 k1 A c1 c2 c3 c5 K : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hA : A = 8 + c3 ^ 2 / 4 + c1 ^ 2 / 4 + c1 + 1)
    (hc5 : c5 = (c1 + A * c2) ^ 2 / 4 + A * c2)
    (E2 : y ^ 2 = Sm)
    (B1 : 2 * z ^ 2 - c1 * (y * (1 + y + z)) ≤ h0 + h1)
    (B2 : 2 * y ^ 2 - c2 * (1 + y) ≤ k0 + k1)
    (hK : c3 * (y * z) = 8 * K)
    (C0 : |d0 * g0| ≤ K) (C1 : |d1 * g1| ≤ K) :
    y ^ 2 - c5 ≤
      ((((-2 * η + 2 * (d0 * d0) + η * -2) * Sm + 2 * ((d0 * η + η * d0) * g0) + η * η * h0) +
          (0 * Sp + 2 * (0 * l0) + A * k0)) +
        (((-2 * η + 2 * (d1 * d1) + η * -2) * Sm + 2 * ((d1 * η + η * d1) * g1) + η * η * h1) +
          (0 * Sp + 2 * (0 * l1) + A * k1))) := by
  subst E2
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hcross : -(c3 * (η * (y * z))) ≤ 4 * η * (d0 * g0) + 4 * η * (d1 * g1) := by
    have h4η : (0 : ℝ) ≤ 4 * η := by linarith
    have c0' := mul_le_mul_of_nonneg_left (abs_le.1 C0).1 h4η
    have c1' := mul_le_mul_of_nonneg_left (abs_le.1 C1).1 h4η
    have e : c3 * (η * (y * z)) = 4 * η * K + 4 * η * K := by
      have e' : c3 * (η * (y * z)) = η * (c3 * (y * z)) := by ring
      rw [e', hK]
      ring
    linarith
  have M1 := mul_le_mul_of_nonneg_left B1 (mul_nonneg hη0 hη0)
  have M2 := mul_le_mul_of_nonneg_left B2 hA0
  have G0 : -(8 * y ^ 2) ≤ (-8 * η + 2 * (d0 * d0) + 2 * (d1 * d1)) * y ^ 2 := by
    have h : -8 ≤ -8 * η + 2 * (d0 * d0) + 2 * (d1 * d1) := by
      linarith [mul_self_nonneg d0, mul_self_nonneg d1]
    have := mul_le_mul_of_nonneg_right h (sq_nonneg y)
    linarith
  have Q1 : -(c3 ^ 2 / 4 * y ^ 2) ≤ η ^ 2 * z ^ 2 - c3 * (η * (y * z)) := by
    have e : η ^ 2 * z ^ 2 - c3 * (η * (y * z)) + c3 ^ 2 / 4 * y ^ 2 =
        (η * z - c3 * y / 2) ^ 2 := by ring
    linarith [sq_nonneg (η * z - c3 * y / 2)]
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1
  have Q2 : -(c1 ^ 2 / 4 * y ^ 2) ≤ η ^ 2 * z ^ 2 - η ^ 2 * (c1 * (y * z)) := by
    have h := mul_nonneg (sq_nonneg η) (sq_nonneg (z - c1 * y / 2))
    have h' := mul_le_mul_of_nonneg_right hη2 (by positivity : (0 : ℝ) ≤ c1 ^ 2 / 4 * y ^ 2)
    have e : η ^ 2 * (z - c1 * y / 2) ^ 2 =
        η ^ 2 * z ^ 2 - η ^ 2 * (c1 * (y * z)) + η ^ 2 * (c1 ^ 2 / 4 * y ^ 2) := by ring
    linarith
  have Q3 : η ^ 2 * (c1 * (y + y ^ 2)) ≤ c1 * (y + y ^ 2) := by
    have h0 : 0 ≤ c1 * (y + y ^ 2) := mul_nonneg hc1 (add_nonneg hy (sq_nonneg y))
    have := mul_le_mul_of_nonneg_right hη2 h0
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = 8 + c3 ^ 2 / 4 + c1 ^ 2 / 4 + c1 := ⟨_, rfl⟩
  have Q4 : y ^ 2 - c5 ≤ (2 * A - E) * y ^ 2 - (c1 + A * c2) * y - A * c2 := by
    have h2 : (2 : ℝ) ≤ 2 * A - E := by
      have h3 : 0 ≤ c3 ^ 2 / 4 := by positivity
      have h4 : 0 ≤ c1 ^ 2 / 4 := by positivity
      linarith
    have h1 := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
    have e : (y - (c1 + A * c2) / 2) ^ 2 =
        y ^ 2 - (c1 + A * c2) * y + (c1 + A * c2) ^ 2 / 4 := by ring
    linarith [sq_nonneg (y - (c1 + A * c2) / 2)]
  have eE : (2 * A - E) * y ^ 2 - (c1 + A * c2) * y - A * c2 =
      2 * A * y ^ 2 - 8 * y ^ 2 - c3 ^ 2 / 4 * y ^ 2 - c1 ^ 2 / 4 * y ^ 2 - c1 * y ^ 2 -
        c1 * y - A * c2 * y - A * c2 := by
    rw [hE]
    ring
  linarith

set_option maxHeartbeats 800000 in
theorem step2 (n : ℕ) (r : ℝ) (k : ℕ) (B Λ : ℝ) (hk : 2 ≤ k) (hΛ : 1 ≤ Λ) (ρ1 ρ2 : ℝ)
    (h2 : 0 < ρ2) (h12 : ρ2 < ρ1) (h1r : ρ1 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
      (w : PlaneCoord → BallModel n), Hyp r k B j w →
      (∀ x ∈ closedBall localCentre ρ1, T w 1 x ≤ Λ) →
      ∀ x ∈ closedBall localCentre ρ2, T w 2 x ≤ M := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  set c1 := 4 * (Λ * KB n B Λ 1) with hc1d
  set c2 := 8 * KB n B Λ 2 with hc2d
  have hc1 : 0 ≤ c1 := by
    have := KB_nonneg n B Λ hΛ0 1
    positivity
  have hc2 : 0 ≤ c2 := by
    have := KB_nonneg n B Λ hΛ0 2
    positivity
  set A := 4096 * Λ ^ 2 + 1 with hA
  set Am := A + Λ ^ 2 with hAmd
  set c3 := 2 * c1 + 4 * (Am * c2) + Am * c2 ^ 2 with hc3d
  have hA1 : 1 ≤ A := by
    have := sq_nonneg Λ
    rw [hA]
    linarith
  have hAm : 0 < Am := by
    have := sq_nonneg Λ
    rw [hAmd]
    linarith
  have hc3 : 0 ≤ c3 := by
    rw [hc3d]
    have := hAm.le
    positivity
  obtain ⟨M, hM0, hM⟩ := osserman ρ1 ρ2 (1 / (2 * Am ^ 2)) (c3 + 8 * c3 ^ 4) h2 h12
    (by positivity) (add_nonneg hc3 (mul_nonneg (by norm_num) (pow_nonneg hc3 4)))
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, fun j w H hlow x hx => ?_⟩
  have hsub : closedBall localCentre ρ1 ⊆ ball localCentre r := closedBall_subset_ball h1r
  have jS1 := jet_Sq w isOpen_ball H.smoothOn 1
  have jS2 := jet_Sq w isOpen_ball H.smoothOn 2
  have jP := ((Jet2.const (ball localCentre r) A).add jS1).mul jS2
  have hcont : ContinuousOn (fun x => (A + Sq w 1 x) * Sq w 2 x) (closedBall localCentre ρ1) :=
    ((continuousOn_const.add (contOn_Sq w isOpen_ball H.smoothOn 1)).mul
      (contOn_Sq w isOpen_ball H.smoothOn 2)).mono hsub
  have hbound := hM _ _ _ (jP.mono hsub) hcont (fun y _ => mul_nonneg
    (add_nonneg (zero_le_one.trans hA1) (Sq_nonneg w 1 y)) (Sq_nonneg w 2 y)) (fun y hy => ?_) x hx
  · have h3 : Sq w 2 x ≤ (A + Sq w 1 x) * Sq w 2 x :=
      le_mul_of_one_le_left (Sq_nonneg w 2 x) (by linarith [Sq_nonneg w 1 x])
    exact Real.sqrt_le_sqrt (h3.trans hbound)
  have hyc := ball_subset_closedBall hy
  have hyr := hsub hyc
  have hT1 := hlow y hyc
  have L1 := inner_lap_le w 1 y (KB n B Λ 1 * (1 + T w 2 y))
    fun α => lap1 H (by omega) α hyr Λ hΛ hT1
  have L2 := inner_lap_le w 2 y (KB n B Λ 2 * ((1 + T w 2 y) ^ 2 + T w 3 y))
    fun α => lap2 H hk α hyr Λ hΛ hT1
  have S1 := H1_sum w 1 y
  have S2 := H1_sum w 2 y
  simp only [show (1 : ℕ) + 1 = 2 from rfl] at S1
  simp only [show (2 : ℕ) + 1 = 3 from rfl] at S2
  have E1 := T_sq w 1 y
  have E2 := T_sq w 2 y
  have E3 := T_sq w 3 y
  have N1 := T_nonneg w 1 y
  have N2 := T_nonneg w 2 y
  have N3 := T_nonneg w 3 y
  have K1 := KB_nonneg n B Λ hΛ0 1
  have K2 := KB_nonneg n B Λ hΛ0 2
  have P := poly_two Λ c1 c2 (T w 2 y) (T w 3 y) (T w 1 y) A Am c3 hc1 hc2 N2 N3 N1 hT1
    hA hAmd hc3d
  rw [E1, E2] at P
  have B1 : 2 * Sq w 2 y - c1 * (1 + T w 2 y) ≤ H1 w 1 0 y + H1 w 1 1 y := by
    have h := (abs_le.1 L1).1
    have h' : 2 ^ 1 * (2 * (T w 1 y * (KB n B Λ 1 * (1 + T w 2 y)))) ≤ c1 * (1 + T w 2 y) := by
      have := mul_le_mul_of_nonneg_right hT1
        (mul_nonneg K1 (by linarith : 0 ≤ 1 + T w 2 y))
      rw [hc1d]
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left this (by norm_num :
        (0 : ℝ) ≤ 4)).trans (le_of_eq (by ring)))
    linarith [S1]
  have B2 : 2 * T w 3 y ^ 2 - c2 * (T w 2 y * ((1 + T w 2 y) ^ 2 + T w 3 y)) ≤
      H1 w 2 0 y + H1 w 2 1 y := by
    have h := (abs_le.1 L2).1
    have h' : 2 ^ 2 * (2 * (T w 2 y * (KB n B Λ 2 * ((1 + T w 2 y) ^ 2 + T w 3 y)))) =
        c2 * (T w 2 y * ((1 + T w 2 y) ^ 2 + T w 3 y)) := by
      rw [hc2d]
      ring
    linarith [S2]
  have C : ∀ i : Fin 2, |G1 w 1 i y * G1 w 2 i y| ≤ 32 * (Λ * Sq w 2 y * T w 3 y) := by
    intro i
    have a := G1_le w 1 i y
    have b := G1_le w 2 i y
    simp only [show (1 : ℕ) + 1 = 2 from rfl] at a
    simp only [show (2 : ℕ) + 1 = 3 from rfl] at b
    rw [abs_mul]
    refine (mul_le_mul a b (abs_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_right hT1 (mul_nonneg (sq_nonneg (T w 2 y)) N3)
    rw [← E2]
    nlinarith [h]
  have hS1 : 0 ≤ Sq w 1 y := Sq_nonneg w 1 y
  have hfac : 0 ≤ A + Sq w 1 y := by linarith
  have M1 := mul_le_mul_of_nonneg_right B1 (Sq_nonneg w 2 y)
  have M2 := mul_le_mul_of_nonneg_left B2 hfac
  have C0 := (abs_le.1 (C 0)).1
  have C1 := (abs_le.1 (C 1)).1
  show 1 / (2 * Am ^ 2) * ((A + Sq w 1 y) * Sq w 2 y) ^ 2 - (c3 + 8 * c3 ^ 4) ≤
    ((0 + H1 w 1 0 y) * Sq w 2 y + 2 * ((0 + G1 w 1 0 y) * G1 w 2 0 y) +
      (A + Sq w 1 y) * H1 w 2 0 y) +
    ((0 + H1 w 1 1 y) * Sq w 2 y + 2 * ((0 + G1 w 1 1 y) * G1 w 2 1 y) +
      (A + Sq w 1 y) * H1 w 2 1 y)
  simp only [zero_add]
  exact step2_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ P M1 M2 C0 C1

set_option maxHeartbeats 800000 in
theorem stepm (n : ℕ) (r : ℝ) (hr4 : r ≤ 1 / 4) (k : ℕ) (B Λ : ℝ) (p : ℕ) (hp : 2 ≤ p)
    (hk : p + 1 ≤ k) (hΛ : 1 ≤ Λ) (ρ1 ρ2 : ℝ) (h2 : 0 < ρ2) (h12 : ρ2 < ρ1) (h1r : ρ1 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
      (w : PlaneCoord → BallModel n), Hyp r k B j w →
      (∀ x ∈ closedBall localCentre ρ1, ∀ t, 1 ≤ t → t ≤ p → T w t x ≤ Λ) →
      ∀ x ∈ closedBall localCentre ρ2, T w (p + 1) x ≤ M := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have h1 : 0 < ρ1 := h2.trans h12
  have hρ1 : ρ1 ≤ 1 / 4 := h1r.le.trans hr4
  set m := p + 1 with hm
  set c1 := 2 * 2 ^ m * KB n B Λ m with hc1d
  set c2 := 2 * 2 ^ p * Λ * KB n B Λ p * (1 + Λ) ^ 2 with hc2d
  set c3 := 32 * 2 ^ m * ρ1 with hc3d
  set E := 8 + c3 ^ 2 / 4 + c1 ^ 2 / 4 + c1 with hE
  set A := E + 1 with hA
  set c5 := (c1 + A * c2) ^ 2 / 4 + A * c2 with hc5
  have hc1 : 0 ≤ c1 := by
    have := KB_nonneg n B Λ hΛ0 m
    positivity
  have hc2 : 0 ≤ c2 := by
    have := KB_nonneg n B Λ hΛ0 p
    positivity
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have hA0 : 0 ≤ A := by
    rw [hA]
    linarith
  have hc50 : 0 ≤ c5 := by
    rw [hc5]
    have := mul_nonneg hA0 hc2
    positivity
  set δ := ρ1 ^ 2 - ρ2 ^ 2 with hδdef
  have hδ : 0 < δ := by
    have := pow_lt_pow_left₀ h12 h2.le two_ne_zero
    rw [hδdef]
    linarith
  set M0 := c5 + A * Λ ^ 2 with hM0
  have hM00 : 0 ≤ M0 := add_nonneg hc50 (mul_nonneg hA0 (sq_nonneg _))
  refine ⟨Real.sqrt (M0 / δ ^ 2), Real.sqrt_nonneg _, fun j w H hlow x hx => ?_⟩
  have hsub : closedBall localCentre ρ1 ⊆ ball localCentre r := closedBall_subset_ball h1r
  set η : PlaneCoord → ℝ := fun x => ρ1 ^ 2 - ‖x - localCentre‖ ^ 2 with hη
  have jη := jet_eta (ball localCentre r) ρ1
  have j2 := jη.mul jη
  have jP := (j2.mul (jet_Sq w isOpen_ball H.smoothOn m)).add
    ((Jet2.const (ball localCentre r) A).mul (jet_Sq w isOpen_ball H.smoothOn p))
  have hηc : Continuous η := by
    rw [hη]
    fun_prop
  have hcont : ContinuousOn (fun x => η x * η x * Sq w m x + A * Sq w p x)
      (closedBall localCentre ρ1) :=
    (((hηc.mul hηc).continuousOn.mul (contOn_Sq w isOpen_ball H.smoothOn m)).add
      (continuousOn_const.mul (contOn_Sq w isOpen_ball H.smoothOn p))).mono hsub
  obtain ⟨x0, hx0, hmax, hint⟩ := max_principle h1.le (jP.mono hsub) hcont
  have hSp : ∀ y ∈ closedBall localCentre ρ1, Sq w p y ≤ Λ ^ 2 := by
    intro y hy
    rw [← T_sq]
    exact pow_le_pow_left₀ (T_nonneg _ _ _) (hlow y hy p (by omega) le_rfl) 2
  have hΨ0 : η x0 * η x0 * Sq w m x0 + A * Sq w p x0 ≤ M0 := by
    have hAS := mul_le_mul_of_nonneg_left (hSp x0 hx0) hA0
    by_cases hb : x0 ∈ ball localCentre ρ1
    swap
    · have : η x0 = 0 := mem_sphere_of_not_ball hx0 hb
      rw [this, hM0]
      linarith
    have hηpos : 0 < η x0 := by
      have h := hb
      rw [mem_ball, dist_eq_norm] at h
      have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      simp only [hη]
      linarith
    have hρsq : ρ1 ^ 2 ≤ 1 := pow_le_one₀ h1.le (by linarith)
    have hηle : η x0 ≤ ρ1 ^ 2 := by
      simp only [hη]
      linarith [sq_nonneg ‖x0 - localCentre‖]
    have hη1 : η x0 ≤ 1 := hηle.trans hρsq
    have hyr := hsub hx0
    have hlowT : ∀ t, 1 ≤ t → t < m → T w t x0 ≤ Λ := fun t ht ht' =>
      hlow x0 hx0 t ht (by omega)
    set y := T w m x0 with hy
    set z := T w (m + 1) x0 with hz
    have N2 : 0 ≤ y := T_nonneg _ _ _
    have N3 : 0 ≤ z := T_nonneg _ _ _
    have K1 := KB_nonneg n B Λ hΛ0 m
    have Kp := KB_nonneg n B Λ hΛ0 p
    have Lm := inner_lap_le w m x0 (KB n B Λ m * (1 + y + z))
      fun α => lap3 H (by omega) hk α hyr Λ hΛ hlowT
    have hTp : T w p x0 ≤ Λ := hlow x0 hx0 p (by omega) le_rfl
    have hlapp : ∀ α : Fin p → Fin 2,
        ‖lapD w (List.ofFn α) x0‖ ≤ KB n B Λ p * ((1 + Λ) ^ 2 * (1 + y)) :=
      fun α => lap_low H hp hk α hyr Λ hΛ (hlow x0 hx0)
    have Lp := inner_lap_le w p x0 _ hlapp
    have S1 := H1_sum w m x0
    have S2 := H1_sum w p x0
    rw [← hm] at S2
    have E2 : y ^ 2 = Sq w m x0 := T_sq w m x0
    have E3 : z ^ 2 = Sq w (m + 1) x0 := T_sq w (m + 1) x0
    have B1 : 2 * z ^ 2 - c1 * (y * (1 + y + z)) ≤ H1 w m 0 x0 + H1 w m 1 x0 := by
      have h := (abs_le.1 Lm).1
      have h' : 2 ^ m * (2 * (T w m x0 * (KB n B Λ m * (1 + y + z)))) =
          c1 * (y * (1 + y + z)) := by
        rw [hc1d, ← hy]
        ring
      linarith [S1]
    have B2 : 2 * y ^ 2 - c2 * (1 + y) ≤ H1 w p 0 x0 + H1 w p 1 x0 := by
      have h := (abs_le.1 Lp).1
      have h' : 2 ^ p * (2 * (T w p x0 * (KB n B Λ p * ((1 + Λ) ^ 2 * (1 + y))))) ≤
          c2 * (1 + y) := by
        have := mul_le_mul_of_nonneg_right hTp
          (mul_nonneg Kp (mul_nonneg (sq_nonneg (1 + Λ)) (by linarith : 0 ≤ 1 + y)))
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ p * 2)
        rw [hc2d]
        exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
      linarith [S2]
    have C : ∀ i : Fin 2,
        |-(2 * (x0 i - localCentre i)) * G1 w m i x0| ≤ 2 * ρ1 * (2 ^ m * (2 * (y * z))) := by
      intro i
      rw [abs_mul]
      refine mul_le_mul ?_ (G1_le w m i x0) (abs_nonneg _) (by positivity)
      rw [abs_neg, abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h := abs_coord_le (x0 - localCentre) i
      rw [PiLp.sub_apply] at h
      have h' := hx0
      rw [mem_closedBall, dist_eq_norm] at h'
      exact h.trans h'
    have hK : c3 * (y * z) = 8 * (2 * ρ1 * (2 ^ m * (2 * (y * z)))) := by
      rw [hc3d]
      ring
    have hA' : A = 8 + c3 ^ 2 / 4 + c1 ^ 2 / 4 + c1 + 1 := by rw [hA, hE]
    have hΔ := stepm_alg (η x0) (-(2 * (x0 0 - localCentre 0))) (-(2 * (x0 1 - localCentre 1)))
      y z (Sq w m x0) (Sq w p x0) (G1 w m 0 x0) (G1 w m 1 x0) (H1 w m 0 x0) (H1 w m 1 x0)
      (G1 w p 0 x0) (G1 w p 1 x0) (H1 w p 0 x0) (H1 w p 1 x0) A c1 c2 c3 c5
      (2 * ρ1 * (2 ^ m * (2 * (y * z)))) hηpos.le hη1 N2 N3 hc1 hc2 hA' hc5 E2 B1 B2 hK
      (C 0) (C 1)
    have hh : ∀ i : Fin 2, _ ≤ (0 : ℝ) := fun i => (hint hb i).2
    have hh0 := hh 0
    have hh1 := hh 1
    have hy2 : y ^ 2 ≤ c5 := by
      have := hΔ.trans (add_nonpos hh0 hh1)
      linarith
    have h3 : η x0 * η x0 * Sq w m x0 ≤ c5 := by
      rw [← E2]
      have h4 : η x0 * η x0 ≤ 1 := mul_le_one₀ hη1 hηpos.le hη1
      exact (mul_le_of_le_one_left (sq_nonneg _) h4).trans hy2
    rw [hM0]
    linarith
  have hxc : x ∈ closedBall localCentre ρ1 := closedBall_subset_closedBall h12.le hx
  have hηx : δ ≤ η x := by
    rw [mem_closedBall, dist_eq_norm] at hx
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2
    simp only [hη, hδdef]
    linarith
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (pow_pos hδ _)]
  have h3 : δ ^ 2 ≤ η x * η x := by
    rw [sq]
    exact mul_self_le_mul_self hδ.le hηx
  have h4 : η x * η x * Sq w m x + A * Sq w p x ≤ M0 := (hmax x hxc).trans hΨ0
  have h5 := mul_le_mul_of_nonneg_left h3 (Sq_nonneg w m x)
  have h6 := mul_nonneg hA0 (Sq_nonneg w p x)
  linarith [h4, h5, h6]

/-! ### The induction -/

theorem claim (n : ℕ) (r : ℝ) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ t, 1 ≤ t → t ≤ k → ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n),
        Hyp r k B j w → ∀ x ∈ closedBall localCentre (r / 2 + r / (t + 2)),
          ∀ s, 1 ≤ s → s ≤ t → T w s x ≤ Λ := by
  have hρ : ∀ t : ℕ, 1 ≤ t → 0 < r / 2 + r / (t + 2) ∧ r / 2 + r / (t + 2) < r := by
    intro t ht
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h1 : 0 < r / (t + 2) := div_pos hr (by linarith)
    have h2 : r / (t + 2) < r / 2 := div_lt_div_of_pos_left hr (by norm_num) (by linarith)
    exact ⟨by linarith, by linarith⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    refine ⟨max 1 (2 * B), le_max_left _ _, fun j w H x hx s hs hs' => ?_⟩
    have e : s = 1 := le_antisymm hs' hs
    subst e
    have hxr : x ∈ ball localCentre r :=
      closedBall_subset_ball (hρ 1 le_rfl).2 hx
    refine le_trans ?_ (le_max_right 1 (2 * B))
    rw [T, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have h : ∀ α : Fin 1 → Fin 2, ‖D (List.ofFn α) w x‖ ^ 2 ≤ B ^ 2 := by
      intro α
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have e : D (List.ofFn α) w x = fderiv ℝ w x (planeDir (α 0)) := by
        simp [List.ofFn_succ, D, dirs]
      rw [e]
      refine ((fderiv ℝ w x).le_opNorm _).trans ?_
      have hn : ‖planeDir (α 0)‖ = 1 := by simp [planeDir]
      rw [hn, mul_one]
      exact H.grad x hxr
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun α : Fin 1 → Fin 2 => ‖D (List.ofFn α) w x‖ ^ 2) (B ^ 2) fun α _ => h α
    rw [card_words, nsmul_eq_mul] at this
    have hB2 := sq_nonneg B
    unfold Sq
    norm_num at this ⊢
    nlinarith [this]
  | succ t ht ih =>
    intro htk
    obtain ⟨Λ, hΛ, hΛb⟩ := ih (by omega)
    have h12 : r / 2 + r / ((t + 1 : ℕ) + 2) < r / 2 + r / (t + 2) := by
      have h : r / ((t + 1 : ℕ) + 2) < r / (t + 2) := by
        refine div_lt_div_of_pos_left hr (by positivity) ?_
        push_cast
        linarith
      linarith
    have h2 := (hρ (t + 1) (by omega)).1
    have h1r := (hρ t ht).2
    have step : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
        (w : PlaneCoord → BallModel n), Hyp r k B j w →
        ∀ x ∈ closedBall localCentre (r / 2 + r / ((t + 1 : ℕ) + 2)), T w (t + 1) x ≤ M := by
      rcases eq_or_lt_of_le ht with h | h
      · have e : t = 1 := h.symm
        subst e
        obtain ⟨M, hM0, hM⟩ := step2 n r k B Λ (by omega) hΛ _ _ h2 h12 h1r
        exact ⟨M, hM0, fun j w H x hx => hM j w H
          (fun y hy => hΛb j w H y hy 1 le_rfl le_rfl) x hx⟩
      · obtain ⟨M, hM0, hM⟩ := stepm n r hr4 k B Λ t (by omega) htk hΛ _ _ h2 h12 h1r
        exact ⟨M, hM0, fun j w H x hx => hM j w H (fun y hy => hΛb j w H y hy) x hx⟩
    obtain ⟨M, hM0, hM⟩ := step
    refine ⟨max Λ M, hΛ.trans (le_max_left _ _), fun j w H x hx s hs hs' => ?_⟩
    rcases eq_or_lt_of_le hs' with h | h
    · rw [h]
      exact (hM j w H x hx).trans (le_max_right _ _)
    · exact (hΛb j w H x (closedBall_subset_closedBall h12.le hx) s hs (by omega)).trans
        (le_max_left _ _)

theorem norm_iterated_le {w : PlaneCoord → BallModel n} {Ω : Set PlaneCoord} (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (m : ℕ) {x : PlaneCoord} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ m w x‖ ≤ ∑ α : Fin m → Fin 2, ‖D (List.ofFn α) w x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun q => ∑ p : Fin 2, v q p • planeDir p := by
    funext q
    have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (v q)
    simpa [planeDir] using this.symm
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, mul_comm, norm_prod]
  have e : D (List.ofFn α) w x = iteratedFDeriv ℝ m w x fun q => planeDir (α q) := by
    rw [D, List.map_ofFn]
    exact dirs_ofFn hΩ hw m _ x hx
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => abs_coord_le (v q) (α q))
    (norm_nonneg _)

end BootstrapAux

open BootstrapAux Metric ImplicitAtlas.Full.EL
open scoped ContDiff

/-- Elliptic bootstrapping: a `C^1` bound for a J-holomorphic disc gives bounds for all
derivatives of order at most `k` on the disc of half the radius. -/
theorem bootstrap :
    ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ k : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n),
        IsUnitBallStructure j →
        (∀ m ≤ k + 2, ∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) →
        (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ w x) →
        Set.MapsTo w (Metric.closedBall localCentre r) (Metric.ball 0 1) →
        (∀ x ∈ Metric.ball localCentre r,
          fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0) →
        (∀ x ∈ Metric.ball localCentre r, ‖fderiv ℝ w x‖ ≤ B) →
        ∀ m ≤ k, ∀ x ∈ Metric.ball localCentre (r/2), ‖iteratedFDeriv ℝ m w x‖ ≤ C := by
  intro n r hr hr4 k B hB
  have hC : ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n),
        Hyp r k B j w → ∀ x ∈ ball localCentre (r / 2), ∀ s, 1 ≤ s → s ≤ k → T w s x ≤ Λ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact ⟨0, le_rfl, fun _ _ _ _ _ s hs hsk => absurd (hs.trans hsk) (by omega)⟩
    obtain ⟨Λ, hΛ, h⟩ := claim n r hr hr4 k B hB k hk le_rfl
    refine ⟨Λ, zero_le_one.trans hΛ, fun j w H x hx s hs hsk => h j w H x ?_ s hs hsk⟩
    refine closedBall_subset_closedBall ?_ (ball_subset_closedBall hx)
    have : 0 ≤ r / ((k : ℝ) + 2) := div_nonneg hr.le (by positivity)
    linarith
  obtain ⟨Λ, hΛ, hΛb⟩ := hC
  refine ⟨1 + 2 ^ k * Λ, by positivity, fun j w h1 h2 h3 h4 h5 h6 m hm x hx => ?_⟩
  have H : Hyp r k B j w := ⟨h1, h2, h3, h4, h5, h6⟩
  have hxr : x ∈ ball localCentre r := ball_subset_ball (by linarith) hx
  have h2k : (0 : ℝ) ≤ 2 ^ k * Λ := mul_nonneg (by positivity) hΛ
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
    have := H.maps (ball_subset_closedBall hxr)
    rw [mem_ball_zero_iff] at this
    linarith
  refine (norm_iterated_le isOpen_ball H.smoothOn m hxr).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ
    (fun α : Fin m → Fin 2 => ‖D (List.ofFn α) w x‖) Λ fun α _ =>
      (norm_D_ofFn_le w α x).trans (hΛb j w H x hx m h hm)
  rw [card_words, nsmul_eq_mul] at this
  push_cast at this
  have h2m : (2 : ℝ) ^ m * Λ ≤ 2 ^ k * Λ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm) hΛ
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
