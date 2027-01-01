import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SmoothFacts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedDbar

/-!
# Explicit chart formula and ellipticity of `linearizedDbar` on smooth directions

Uses `LinearizedDbar.hasDerivAt_rawDbar` to express `M.H.target (linearizedDbar c v)` via
a smooth elliptic first-order operator `linOp M c i` sharing the principal symbol of `dbarOp M.H i`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem coverFitSet_eq_chartDomain (H : Cover a) (i : Fin H.count) :
    coverFitSet H i = chartDomain H i := rfl

/-- First-order elliptic operator matching `M.H.target (linearizedDbar c v) 0 i`. -/
def linOp {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M) (i : Fin M.H.count) :
    ChartFirstOrder (Fin M.H.dim) where
  A := (dbarOp M.H i).A
  B y j j' := dbarLinA M c i 0 j j' y

theorem linOp_smoothEllipticOn {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (i : Fin M.H.count) : (linOp M c i).SmoothEllipticOn (chartDomain M.H i) :=
  ⟨(dbarOp_smoothEllipticOn M.H i).1,
   fun j j' r => contDiffOn_dbarLinA M c i 0 j j' r,
   (dbarOp_smoothEllipticOn M.H i).2.2⟩

theorem jMat_eq_JMat {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (i : Fin M.H.count)
    {y : PlaneCoord} (hy : y ∈ chartDomain M.H i) : jMat M i y = JMat M.H i y := by
  ext j j'
  unfold jMat JMat jEndoChart JChart baseChartMap
  have hinv : (chartAt V (M.H.center i)).symm
      ((chartAt V (M.H.center i)) (a.u (a.domain.curve.ν ((M.H.coord i).symm y)))) =
      a.u (a.domain.curve.ν ((M.H.coord i).symm y)) :=
    (chartAt V (M.H.center i)).left_inv hy.2
  simp only [ContinuousLinearMap.comp_apply]
  generalize (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) (a.u (a.domain.curve.ν ((M.H.coord i).symm y)))) = q at hinv ⊢
  subst hinv; rfl

theorem dbarAlong_form {k₀ : ℕ} {p₀ : ℝ} {M : Model a k₀ p₀} (c : Coordinates M)
    (v : Directions a) (s : ℝ) : Vertical.Form a (dbarAlong c v s) := by
  intro z
  set u_s : a.domain.curve.C → X := fun x => c.exp (a.u x) (s • v x)
  set T := c.transport (a.u (a.domain.curve.ν z)) (s • v (a.domain.curve.ν z))
  let L0 : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u_s (a.domain.curve.ν z)) :=
    { toFun := normalizedDbar J a.domain.curve.surface a.domain.curve.ν u_s z
      map_add' := fun w₁ w₂ => by
        unfold normalizedDbar curveDbar AN.antilinearPart
        have hj : a.domain.curve.surface.j z (w₁ + w₂) =
            a.domain.curve.surface.j z w₁ + a.domain.curve.surface.j z w₂ := by
          change ℂ at w₁ w₂
          show Complex.I * (w₁ + w₂) = Complex.I * w₁ + Complex.I * w₂; ring
        rw [hj]; simp only [map_add, smul_add]; abel
      map_smul' := fun r w => by
        dsimp only
        unfold normalizedDbar curveDbar AN.antilinearPart
        have hj : a.domain.curve.surface.j z (r • w) = r • a.domain.curve.surface.j z w := by
          change ℂ at w
          show Complex.I * (r • w) = r • (Complex.I * w); exact mul_smul_comm r Complex.I w
        rw [hj]; simp only [_root_.map_smul, RingHom.id_apply, smul_add, smul_comm r] }
  refine ⟨⟨T.toLinearMap.comp L0, funext fun w => rfl⟩, fun w => ?_⟩
  change T (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u_s z
      (a.domain.curve.surface.j z w)) =
    -J.ac.endo (a.u (a.domain.curve.ν z))
      (T (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u_s z w))
  have hanti : normalizedDbar J a.domain.curve.surface a.domain.curve.ν u_s z
      (a.domain.curve.surface.j z w) =
      -J.ac.endo (u_s (a.domain.curve.ν z))
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u_s z w) := by
    unfold normalizedDbar curveDbar AN.antilinearPart
    simp only [ContinuousLinearMap.coe_coe, map_smul, map_add, a.domain.curve.surface.j_sq,
      map_neg, J.ac.sq]
    module
  rw [hanti, map_neg, c.complexLinear]

theorem smoothDirection_mem_range_xi {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀)
    {v : Directions a} (hv : SmoothDirection a v) : v ∈ Set.range M.ξ :=
  (M.source v).2 (smoothDirection_sobolev hv M.H k₀ M.order.1)

/-- Explicit chart-coordinate formula for `M.H.target (linearizedDbar c v) l i j y`. -/
def linFormula {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M) (i : Fin M.H.count)
    (v : Directions a) (l : Fin 2) (j : Fin M.H.dim) (y : PlaneCoord) : ℝ :=
  (1 / 2 : ℝ) * (fderiv ℝ (M.H.source v i j) y (planeDir l) +
    ∑ m : Fin 2, jDomChart M i l y m *
      ∑ j' : Fin M.H.dim, jMat M i y j j' * fderiv ℝ (M.H.source v i j') y (planeDir m)) +
    ∑ j' : Fin M.H.dim, dbarLinA M c i l j j' y * M.H.source v i j' y

theorem hasDerivAt_dbarAlong_target {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v : Directions a} (hv : SmoothDirection a v) (i : Fin M.H.count) (l : Fin 2)
    (j : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ chartDomain M.H i) :
    HasDerivAt (fun s : ℝ => M.H.target (dbarAlong c v s) l i j y)
      (linFormula M c i v l j y) 0 := by
  obtain ⟨u, rfl⟩ := smoothDirection_mem_range_xi M hv
  have heq : (fun s : ℝ => M.H.target (dbarAlong c (M.ξ u) s) l i j y) =
      fun s : ℝ => M.H.target (rawDbar c (s • u)) l i j y := by
    funext s; congr 1; funext z w
    change c.transport (a.u (a.domain.curve.ν z)) (s • M.ξ u (a.domain.curve.ν z))
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (fun x => c.exp (a.u x) (s • M.ξ u x)) z w) =
      c.transport (a.u (a.domain.curve.ν z)) (M.ξ (s • u) (a.domain.curve.ν z))
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (fun x => c.exp (a.u x) (M.ξ (s • u) x)) z w)
    rw [map_smul]; rfl
  rw [heq]
  exact hasDerivAt_rawDbar M c i u l j hy

/-- Differentiability at `s = 0` of `s ↦ dbarAlong c v s z w` for smooth `v`. -/
theorem differentiableAt_dbarAlong {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v : Directions a} (hv : SmoothDirection a v) (z : a.domain.curve.N)
    (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    DifferentiableAt ℝ (fun s : ℝ => (show V from dbarAlong c v s z w)) 0 := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨i, hz_src, hy_core⟩ := M.H.covers z
  set y := M.H.coord i z
  have hy_dom : y ∈ chartDomain M.H i := (core_relCompact_chartDomain M.H i).2 (subset_closure hy_core)
  have hzy : (M.H.coord i).symm y = z := (M.H.coord i).left_inv hz_src
  set x := a.u (a.domain.curve.ν z)
  have hx : x ∈ (chartAt V (M.H.center i)).source := by
    have h := M.H.fits i y (subset_closure hy_core); rwa [hzy] at h
  let L_inv : (Fin M.H.dim → ℝ) →L[ℝ] V :=
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x)).comp
      M.H.frame.symm.toContinuousLinearMap
  have hL_inv : ∀ u : V, L_inv (M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x u)) = u := by
    intro u
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x)
        (M.H.frame.symm (M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x u))) = u
    rw [M.H.frame.symm_apply_apply]
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hx).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hx)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hx)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds ((chartAt V (M.H.center i)).map_source hx))
    have hev : ((chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_source.mem_nhds hx)
        fun p hp => (chartAt V (M.H.center i)).left_inv hp
    have hcomp := mfderiv_comp x hmd2 hmd1
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    exact DFunLike.congr_fun hcomp.symm u
  have hdiff_l : ∀ l : Fin 2, DifferentiableAt ℝ
      (fun s : ℝ => (show V from dbarAlong c v s z (coordD M.H i y (planeDir l)))) 0 := by
    intro l
    have hvec : DifferentiableAt ℝ (fun s : ℝ => fun j : Fin M.H.dim =>
        M.H.target (dbarAlong c v s) l i j y) 0 :=
      differentiableAt_pi.2 fun j => (hasDerivAt_dbarAlong_target M c hv i l j hy_dom).differentiableAt
    have hcomp := L_inv.differentiableAt.comp (0 : ℝ) hvec
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have htl : (fun j : Fin M.H.dim => M.H.target (dbarAlong c v s) l i j y) =
        M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
          (dbarAlong c v s z (coordD M.H i y (planeDir l)))) := by
      funext j; unfold Cover.target Cover.components coordD; dsimp only; rw [hzy]; rfl
    change _ = L_inv (fun j => M.H.target (dbarAlong c v s) l i j y)
    rw [htl, hL_inv]
  obtain ⟨ξ, hξ⟩ := coordD_surjective M.H i hy_core w
  have hexp : ∀ s : ℝ, (show V from dbarAlong c v s z w) =
      ∑ l : Fin 2, ξ l • (show V from dbarAlong c v s z (coordD M.H i y (planeDir l))) := by
    intro s
    obtain ⟨L, hL⟩ := (dbarAlong_form c v s z).1
    have h1 : ∀ u : ℂ, (show V from dbarAlong c v s z u) = (show ℂ →ₗ[ℝ] V from L) u :=
      fun u => congrFun hL u
    simp only [h1, ← hξ]
    exact plane_expand ((show ℂ →ₗ[ℝ] V from L).comp (coordD M.H i y : PlaneCoord →ₗ[ℝ] ℂ)) ξ
  rw [funext hexp]
  exact DifferentiableAt.sum fun l _ => (hdiff_l l).const_smul (ξ l)

theorem linearizedDbar_target {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v : Directions a} (hv : SmoothDirection a v) (i : Fin M.H.count) (l : Fin 2)
    (j : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ chartDomain M.H i) :
    M.H.target (linearizedDbar c v) l i j y = linFormula M c i v l j y := by
  set z := (M.H.coord i).symm y
  set w := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)
  let L : V →L[ℝ] ℝ := ((ContinuousLinearMap.proj (R := ℝ) j).comp M.H.frame.toContinuousLinearMap).comp
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) (a.u (a.domain.curve.ν z)))
  have h1 : HasDerivAt (fun s : ℝ => L (dbarAlong c v s z w))
      (L (deriv (fun s : ℝ => (show V from dbarAlong c v s z w)) 0)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (differentiableAt_dbarAlong M c hv z w).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => L (dbarAlong c v s z w)) (linFormula M c i v l j y) 0 :=
    hasDerivAt_dbarAlong_target M c hv i l j hy
  exact h1.unique h2

theorem linearizedDbar_target_zero_eq_linOp {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v : Directions a} (hv : SmoothDirection a v) (i : Fin M.H.count)
    {y : PlaneCoord} (hy : y ∈ chartDomain M.H i) :
    (fun j => M.H.target (linearizedDbar c v) 0 i j y) =
      (linOp M c i).applySmooth (fun x j => M.H.source v i j x) y := by
  have hcd : ∀ j, DifferentiableAt ℝ (M.H.source v i j) y := fun j =>
    ((smoothDirection_contDiffOn hv M.H i j).contDiffAt
      ((isOpen_chartDomain M.H i).mem_nhds hy)).differentiableAt (by simp)
  have hfd : ∀ (d : Fin 2) (j' : Fin M.H.dim),
      fderiv ℝ (fun x j => M.H.source v i j x) y (planeDir d) j' =
        fderiv ℝ (M.H.source v i j') y (planeDir d) := fun d j' => by
    have h := ((ContinuousLinearMap.proj (R := ℝ) j').hasFDerivAt.comp y
      (differentiableAt_pi.2 hcd).hasFDerivAt).fderiv
    exact (congrArg (fun L => L (planeDir d)) h).symm
  funext j
  rw [linearizedDbar_target M c hv i 0 j hy]
  unfold linFormula linOp ChartFirstOrder.applySmooth ChartFirstOrder.onJet dbarOp
  simp only [Fin.sum_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul, hfd, jMat_eq_JMat M i hy]
  change (1 / 2 : ℝ) * (fderiv ℝ (M.H.source v i j) y (planeDir 0) +
      (jCoord M.H i y 0 * ∑ j', JMat M.H i y j j' * fderiv ℝ (M.H.source v i j') y (planeDir 0) +
       jCoord M.H i y 1 * ∑ j', JMat M.H i y j j' * fderiv ℝ (M.H.source v i j') y (planeDir 1))) +
      ∑ j', dbarLinA M c i 0 j j' y * M.H.source v i j' y = _
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsum0 : ∑ x : Fin M.H.dim,
      (1 / 2 : ℝ) * (jCoord M.H i y 0 * (JMat M.H i y j x * fderiv ℝ (M.H.source v i x) y (planeDir 0))) =
      ∑ x : Fin M.H.dim,
      (1 / 2 : ℝ) * (jCoord M.H i y 0 * JMat M.H i y j x) * fderiv ℝ (M.H.source v i x) y (planeDir 0) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hsum1 : ∑ x : Fin M.H.dim,
      (1 / 2 : ℝ) * (jCoord M.H i y 1 * (JMat M.H i y j x * fderiv ℝ (M.H.source v i x) y (planeDir 1))) =
      ∑ x : Fin M.H.dim,
      (1 / 2 : ℝ) * (jCoord M.H i y 1 * JMat M.H i y j x) * fderiv ℝ (M.H.source v i x) y (planeDir 1) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hsumI : ∑ x : Fin M.H.dim,
      (1 / 2 : ℝ) * (if j = x then (1 : ℝ) else 0) * fderiv ℝ (M.H.source v i x) y (planeDir 0) =
      (1 / 2 : ℝ) * fderiv ℝ (M.H.source v i j) y (planeDir 0) := by
    simp [mul_ite, ite_mul]
  rw [hsum0, hsum1, hsumI]
  ring

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
