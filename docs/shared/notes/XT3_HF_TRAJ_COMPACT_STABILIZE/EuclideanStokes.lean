import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

set_option maxHeartbeats 1200000

/-!
# Euclidean Radial-Homotopy Stokes Theorem on Convex Balls

Proves `stokes_ball_rect` using the radial homotopy `h(r, t, s) = c + r • (u(t, s) - c)` on a
convex ball `Metric.ball c ρ` and the pointwise identity `∂_r F_r + ∂_t F_t + ∂_s F_s = 0`, needing
only 1D FTC and Fubini on compact rectangles.
-/

noncomputable section

open scoped Classical Topology ContDiff ENNReal NNReal
open Filter Set MeasureTheory
open ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

section EuclideanStokes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Radial Poincaré primitive `λ_c(y)(v) = ∫₀¹ r · a(c + r(y - c))(y - c, v) dr` on a convex ball
centered at `c`. -/
def poincarePrim (a : E → E → E → ℝ) (c y v : E) : ℝ :=
  ∫ r in (0 : ℝ)..1, r * a (c + r • (y - c)) (y - c) v

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma bilin_add_right {a : E → E → E → ℝ}
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hskew : ∀ y u v, a y u v = -a y v u) (y u v₁ v₂ : E) :
    a y u (v₁ + v₂) = a y u v₁ + a y u v₂ := by
  rw [hskew y u (v₁ + v₂), hadd, hskew y v₁ u, hskew y v₂ u]; ring

omit [FiniteDimensional ℝ E] in
lemma bilin_smul_right {a : E → E → E → ℝ}
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u) (y : E) (r : ℝ) (u v : E) :
    a y u (r • v) = r * a y u v := by
  rw [hskew y u (r • v), hsmul, hskew y v u]; ring

omit [FiniteDimensional ℝ E] in
lemma bilin_zero_left {a : E → E → E → ℝ}
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v) (y v : E) :
    a y 0 v = 0 := by
  have := hsmul y 0 0 v
  simpa using this

omit [FiniteDimensional ℝ E] in
lemma bilin_zero_right {a : E → E → E → ℝ}
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u) (y u : E) :
    a y u 0 = 0 := by
  rw [hskew, bilin_zero_left hsmul, neg_zero]

omit [FiniteDimensional ℝ E] in
lemma bilin_sum_left {ι : Type*} {a : E → E → E → ℝ}
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (y : E) (s : Finset ι) (f : ι → E) (v : E) :
    a y (∑ i ∈ s, f i) v = ∑ i ∈ s, a y (f i) v := by
  refine Finset.induction_on s ?_ ?_
  · simpa using bilin_zero_left hsmul y v
  · intro i s hi ih
    rw [Finset.sum_insert hi, hadd, ih, Finset.sum_insert hi]

omit [FiniteDimensional ℝ E] in
lemma bilin_sum_right {ι : Type*} {a : E → E → E → ℝ}
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u)
    (y u : E) (s : Finset ι) (f : ι → E) :
    a y u (∑ i ∈ s, f i) = ∑ i ∈ s, a y u (f i) := by
  refine Finset.induction_on s ?_ ?_
  · simpa using bilin_zero_right hsmul hskew y u
  · intro i s hi ih
    rw [Finset.sum_insert hi, bilin_add_right hadd hskew, ih, Finset.sum_insert hi]

omit [FiniteDimensional ℝ E] in
lemma bilin_expand {a : E → E → E → ℝ}
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u)
    {d : ℕ} (b : Basis (Fin d) ℝ E) (y u v : E) :
    a y u v = ∑ i, ∑ j, a y (b i) (b j) * (b.repr u i * b.repr v j) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  rw [bilin_sum_left hadd hsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsmul, bilin_sum_right hadd hsmul hskew, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bilin_smul_right hsmul hskew]; ring

lemma continuousOn_bilin_eval {α : Type*} [TopologicalSpace α]
    {a : E → E → E → ℝ} {U : Set E}
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u)
    (hsmooth : ∀ u v, ContDiffOn ℝ ∞ (fun y => a y u v) U)
    {S : Set α} {g v w : α → E}
    (hg : ContinuousOn g S) (hgU : MapsTo g S U)
    (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
    ContinuousOn (fun p => a (g p) (v p) (w p)) S := by
  let b := Module.finBasis ℝ E
  have hcoord : ∀ i, Continuous (fun x : E => b.repr x i) := fun i =>
    ((LinearMap.proj i).comp b.equivFun.toLinearMap).continuous_of_finiteDimensional
  have heq : (fun p => a (g p) (v p) (w p)) =
      fun p => ∑ i, ∑ j, a (g p) (b i) (b j) * (b.repr (v p) i * b.repr (w p) j) := by
    funext p; exact bilin_expand hadd hsmul hskew b (g p) (v p) (w p)
  rw [heq]
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
  exact ((hsmooth (b i) (b j)).continuousOn.comp hg hgU).mul
    (((hcoord i).comp_continuousOn hv).mul ((hcoord j).comp_continuousOn hw))

/-- Chain + product rule for `x ↦ a(g x)(v x)(w x)` for a smooth skew-bilinear 2-form `a` on
an open set `U ⊆ E`. -/
private lemma hasDerivAt_bilin_eval {a : E → E → E → ℝ} {U : Set E}
    (hU : IsOpen U)
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u)
    (hsmooth : ∀ u v, ContDiffOn ℝ ∞ (fun y => a y u v) U)
    {g v w : ℝ → E} {g' v' w' : E} {x : ℝ}
    (hgU : g x ∈ U)
    (hg : HasDerivAt g g' x) (hv : HasDerivAt v v' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun t => a (g t) (v t) (w t))
      (fderivWithin ℝ (fun y => a y (v x) (w x)) U (g x) g' +
        a (g x) v' (w x) + a (g x) (v x) w') x := by
  let b := Module.finBasis ℝ E
  let coordL : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i =>
    ((LinearMap.proj i).comp b.equivFun.toLinearMap).toContinuousLinearMap
  have hcoord_eq : ∀ i x, coordL i x = b.repr x i := fun i x => by
    simp [coordL, Basis.equivFun_apply]
  have heq : (fun t => a (g t) (v t) (w t)) =
      fun t => ∑ i, ∑ j, a (g t) (b i) (b j) * (coordL i (v t) * coordL j (w t)) := by
    funext t
    rw [bilin_expand hadd hsmul hskew b (g t) (v t) (w t)]
    simp_rw [hcoord_eq]
  rw [heq]
  have hterm : ∀ i j, HasDerivAt
      (fun t => a (g t) (b i) (b j) * (coordL i (v t) * coordL j (w t)))
      ((fderivWithin ℝ (fun y => a y (b i) (b j)) U (g x) g') * (coordL i (v x) * coordL j (w x)) +
        a (g x) (b i) (b j) * (coordL i v' * coordL j (w x) + coordL i (v x) * coordL j w')) x := by
    intro i j
    have ha_fd : HasFDerivAt (fun y => a y (b i) (b j))
        (fderivWithin ℝ (fun y => a y (b i) (b j)) U (g x)) (g x) := by
      have hd := ((hsmooth (b i) (b j)).contDiffAt (hU.mem_nhds hgU)).differentiableAt (by simp)
      rw [fderivWithin_of_isOpen hU hgU]
      exact hd.hasFDerivAt
    have h1 : HasDerivAt (fun t => a (g t) (b i) (b j))
        (fderivWithin ℝ (fun y => a y (b i) (b j)) U (g x) g') x :=
      ha_fd.comp_hasDerivAt x hg
    have h2 : HasDerivAt (fun t => coordL i (v t)) (coordL i v') x :=
      (coordL i).hasFDerivAt.comp_hasDerivAt x hv
    have h3 : HasDerivAt (fun t => coordL j (w t)) (coordL j w') x :=
      (coordL j).hasFDerivAt.comp_hasDerivAt x hw
    exact h1.mul (h2.mul h3)
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => hterm i j
  -- Identify the derivative value with `fderivWithin (a · (v x) (w x)) + a(v', w) + a(v, w')`.
  have hfd_eq : fderivWithin ℝ (fun y => a y (v x) (w x)) U (g x) g' =
      ∑ i, ∑ j, fderivWithin ℝ (fun y => a y (b i) (b j)) U (g x) g' *
        (coordL i (v x) * coordL j (w x)) := by
    have hfun : (fun y => a y (v x) (w x)) =
        fun y => ∑ i, ∑ j, (coordL i (v x) * coordL j (w x)) * a y (b i) (b j) := by
      funext y
      rw [bilin_expand hadd hsmul hskew b y (v x) (w x)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hcoord_eq, hcoord_eq]; ring
    have hfd_sum : HasFDerivAt (fun y => a y (v x) (w x))
        (∑ i, ∑ j, (coordL i (v x) * coordL j (w x)) •
          fderivWithin ℝ (fun y => a y (b i) (b j)) U (g x)) (g x) := by
      rw [hfun]
      refine HasFDerivAt.sum fun i _ => HasFDerivAt.sum fun j _ => ?_
      have hd := ((hsmooth (b i) (b j)).contDiffAt (hU.mem_nhds hgU)).differentiableAt (by simp)
      have hfd := hd.hasFDerivAt
      rw [← fderivWithin_of_isOpen hU hgU] at hfd
      exact hfd.const_mul (coordL i (v x) * coordL j (w x))
    rw [fderivWithin_of_isOpen hU hgU, hfd_sum.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  convert hsum using 1
  rw [hfd_eq, bilin_expand hadd hsmul hskew b (g x) v' (w x),
    bilin_expand hadd hsmul hskew b (g x) (v x) w']
  simp_rw [hcoord_eq, mul_add, Finset.sum_add_distrib]
  ring

lemma hasDerivAt_pair_left (t s : ℝ) :
    HasDerivAt (fun t' : ℝ => (t', s)) ((1 : ℝ), (0 : ℝ)) t := by
  simpa using ((hasDerivAt_id t).hasFDerivAt.prod (hasDerivAt_const t s).hasFDerivAt).hasDerivAt

lemma hasDerivAt_pair_right (t s : ℝ) :
    HasDerivAt (fun s' : ℝ => (t, s')) ((0 : ℝ), (1 : ℝ)) s := by
  simpa using ((hasDerivAt_const s t).hasFDerivAt.prod (hasDerivAt_id s).hasFDerivAt).hasDerivAt

omit [FiniteDimensional ℝ E] in
private lemma symm_mixed_partial {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ ∞ u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    deriv (fun s' => deriv (fun t' => u (t', s')) p.1) p.2 =
      deriv (fun t' => deriv (fun s' => u (t', s')) p.2) p.1 := by
  have hca : ContDiffAt ℝ ∞ u p := hu.contDiffAt (hΩ.mem_nhds hp)
  have hsym := hca.isSymmSndFDerivAt (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top)
  have h1 : (fun s' => deriv (fun t' => u (t', s')) p.1) =ᶠ[𝓝 p.2]
      fun s' => fderiv ℝ u (p.1, s') (1, 0) := by
    filter_upwards [(continuousAt_const.prod continuousAt_id).preimage_mem_nhds
      (hΩ.mem_nhds hp)] with s' hs'
    have hd := (hu.contDiffAt (hΩ.mem_nhds hs')).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun t' : ℝ => u (t', s')) (fderiv ℝ u (p.1, s') (1, 0)) p.1 :=
      hd.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_pair_left p.1 s')
    exact hcomp.deriv
  have h2 : (fun t' => deriv (fun s' => u (t', s')) p.2) =ᶠ[𝓝 p.1]
      fun t' => fderiv ℝ u (t', p.2) (0, 1) := by
    filter_upwards [(continuousAt_id.prod continuousAt_const).preimage_mem_nhds
      (hΩ.mem_nhds hp)] with t' ht'
    have hd := (hu.contDiffAt (hΩ.mem_nhds ht')).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun s' : ℝ => u (t', s')) (fderiv ℝ u (t', p.2) (0, 1)) p.2 :=
      hd.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_pair_right t' p.2)
    exact hcomp.deriv
  have hfd_u : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hca.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have hd1 : HasDerivAt (fun s' => fderiv ℝ u (p.1, s') (1, 0))
      ((fderiv ℝ (fderiv ℝ u) p (0, 1)) (1, 0)) p.2 := by
    have hcomp := hfd_u.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_pair_right p.1 p.2)
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt p.2 hcomp
  have hd2 : HasDerivAt (fun t' => fderiv ℝ u (t', p.2) (0, 1))
      ((fderiv ℝ (fderiv ℝ u) p (1, 0)) (0, 1)) p.1 := by
    have hcomp := hfd_u.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_pair_left p.1 p.2)
    exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt p.1 hcomp
  rw [h1.deriv_eq, h2.deriv_eq, hd1.deriv, hd2.deriv]
  exact hsym.eq (0, 1) (1, 0)

/-- Continuity of a parametric interval integral `x ↦ ∫ y in q₀..q₁, F (x, y)` for jointly
continuous `F` on `S ×ˢ uIcc q₀ q₁`. -/
lemma continuousOn_intervalIntegral {α : Type*} [TopologicalSpace α]
    {S : Set α} {q₀ q₁ : ℝ} {F : α × ℝ → ℝ}
    (hF : ContinuousOn F (S ×ˢ Set.uIcc q₀ q₁)) :
    ContinuousOn (fun x => ∫ y in q₀..q₁, F (x, y)) S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let L : ℝ := |q₁ - q₀| + 1
  have hL : 0 < L := by positivity
  let δ : ℝ := ε / L
  have hδ : 0 < δ := div_pos hε hL
  have hcov : ∀ y : Set.uIcc q₀ q₁,
      ∃ (U : Set α) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ y.1 ∈ V ∧
        ∀ x ∈ S ∩ U, ∀ y' ∈ Set.uIcc q₀ q₁ ∩ V, |F (x, y') - F (x₀, y.1)| < δ / 2 := by
    intro ⟨y, hy⟩
    have hca := hF (x₀, y) ⟨hx₀, hy⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hca
    have hmem : (fun p => dist (F p) (F (x₀, y))) ⁻¹' Set.Iio (δ / 2) ∈
        𝓝[S ×ˢ Set.uIcc q₀ q₁] (x₀, y) := hca (δ / 2) (half_pos hδ)
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨A, hA, B, hB, hAB⟩ := hmem
    rw [mem_nhdsWithin] at hA hB
    obtain ⟨U, hUo, hx₀U, hUA⟩ := hA
    obtain ⟨V, hVo, hyV, hVB⟩ := hB
    refine ⟨U, V, hUo, hVo, hx₀U, hyV, fun x hx y' hy' => ?_⟩
    have h1 := hAB (show (x, y') ∈ A ×ˢ B from ⟨hUA ⟨hx.2, hx.1⟩, hVB ⟨hy'.2, hy'.1⟩⟩)
    simpa [Real.dist_eq] using h1
  choose U V hUo hVo hx₀U hyV hbd using hcov
  obtain ⟨t, ht⟩ := isCompact_uIcc.elim_finite_subcover V hVo
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩)
  let W : Set α := ⋂ y ∈ t, U y
  have hWo : IsOpen W := isOpen_biInter_finset fun y _ => hUo y
  have hx₀W : x₀ ∈ W := Set.mem_iInter₂.mpr fun y _ => hx₀U y
  filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds hx₀W), self_mem_nhdsWithin] with x hxW hxS
  have hdiff_le : ∀ y' ∈ Set.uIcc q₀ q₁, ‖F (x, y') - F (x₀, y')‖ ≤ δ := by
    intro y' hy'
    have hmem_cov := ht hy'
    simp only [Set.mem_iUnion, exists_prop] at hmem_cov
    obtain ⟨y, hyt, hy'V⟩ := hmem_cov
    have hxU : x ∈ U y := Set.mem_iInter₂.mp hxW y hyt
    have h1 := hbd y x ⟨hxS, hxU⟩ y' ⟨hy', hy'V⟩
    have h2 := hbd y x₀ ⟨hx₀, hx₀U y⟩ y' ⟨hy', hy'V⟩
    rw [Real.norm_eq_abs]
    have htri : |F (x, y') - F (x₀, y')| ≤ |F (x, y') - F (x₀, y.1)| + |F (x₀, y') - F (x₀, y.1)| := by
      have : F (x, y') - F (x₀, y') = (F (x, y') - F (x₀, y.1)) - (F (x₀, y') - F (x₀, y.1)) := by ring
      rw [this]; exact abs_sub _ _
    linarith only [htri, h1, h2]
  have hint_x : IntervalIntegrable (fun y => F (x, y)) volume q₀ q₁ :=
    (hF.comp (continuousOn_const.prod continuousOn_id) fun y hy => ⟨hxS, hy⟩).intervalIntegrable
  have hint_x0 : IntervalIntegrable (fun y => F (x₀, y)) volume q₀ q₁ :=
    (hF.comp (continuousOn_const.prod continuousOn_id) fun y hy => ⟨hx₀, hy⟩).intervalIntegrable
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hint_x hint_x0]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (fun y' hy' =>
    hdiff_le y' (Set.Ioc_subset_Icc_self hy'))
  have hlt : δ * |q₁ - q₀| < ε := by
    have hL_eq : L = |q₁ - q₀| + 1 := rfl
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL, hL_eq]
    nlinarith only [hε]
  exact lt_of_le_of_lt hle hlt

/-- **Local Euclidean Stokes' theorem on a rectangle in a convex ball** for a closed smooth 2-form
`a` on an open set `U ⊆ E`. Proved purely via the radial homotopy `h(r, t, s) = c + r • (u(t, s) - c)`,
1D FTC, and Fubini on compact rectangles. -/
theorem stokes_ball_rect {U : Set E} (hU : IsOpen U) {c : E} {ρ : ℝ}
    (hB : Metric.ball c ρ ⊆ U)
    {a : E → E → E → ℝ}
    (hadd : ∀ y u₁ u₂ v, a y (u₁ + u₂) v = a y u₁ v + a y u₂ v)
    (hsmul : ∀ y (r : ℝ) u v, a y (r • u) v = r * a y u v)
    (hskew : ∀ y u v, a y u v = -a y v u)
    (hsmooth : ∀ u v, ContDiffOn ℝ ∞ (fun y => a y u v) U)
    (hclosed : ∀ y ∈ U, ∀ u v w, AN.extDeriv U a y u v w = 0)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {t₀ t₁ a₀ b₀ : ℝ}
    (hRect : Set.uIcc t₀ t₁ ×ˢ Set.uIcc a₀ b₀ ⊆ Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ ∞ u Ω) (huB : ∀ p ∈ Ω, u p ∈ Metric.ball c ρ) :
    ∫ t in t₀..t₁, ∫ s in a₀..b₀,
        a (u (t, s)) (deriv (fun s' => u (t, s')) s) (deriv (fun t' => u (t', s)) t) =
      (∫ t in t₀..t₁,
        (poincarePrim a c (u (t, b₀)) (deriv (fun t' => u (t', b₀)) t) -
         poincarePrim a c (u (t, a₀)) (deriv (fun t' => u (t', a₀)) t))) -
      (∫ s in a₀..b₀,
        (poincarePrim a c (u (t₁, s)) (deriv (fun s' => u (t₁, s')) s) -
         poincarePrim a c (u (t₀, s)) (deriv (fun s' => u (t₀, s')) s))) := by
  let ut : ℝ × ℝ → E := fun p => deriv (fun t' => u (t', p.2)) p.1
  let us : ℝ × ℝ → E := fun p => deriv (fun s' => u (p.1, s')) p.2
  have hut_eq : ∀ p ∈ Ω, ut p = fderiv ℝ u p (1, 0) := fun p hp => by
    have hd := (hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_pair_left p.1 p.2)).deriv
  have hus_eq : ∀ p ∈ Ω, us p = fderiv ℝ u p (0, 1) := fun p hp => by
    have hd := (hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_pair_right p.1 p.2)).deriv
  have hut_cd : ContDiffOn ℝ ∞ ut Ω := by
    have hfd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ u p (1, 0)) Ω :=
      (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen hΩ (by simp))
    exact hfd.congr hut_eq
  have hus_cd : ContDiffOn ℝ ∞ us Ω := by
    have hfd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ u p (0, 1)) Ω :=
      (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen hΩ (by simp))
    exact hfd.congr hus_eq
  -- Radial homotopy `h(r, p) = c + r • (u p - c)` and its three partial derivatives.
  let h : ℝ → ℝ × ℝ → E := fun r p => c + r • (u p - c)
  have hh_mem : ∀ r ∈ Set.uIcc (0 : ℝ) 1, ∀ p ∈ Ω, h r p ∈ U := by
    intro r hr p hp
    apply hB
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hup := huB p hp
    rw [Metric.mem_ball, dist_eq_norm] at hup ⊢
    have hdiff : h r p - c = r • (u p - c) := by dsimp only [h]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    calc r * ‖u p - c‖ ≤ 1 * ‖u p - c‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
      _ = ‖u p - c‖ := one_mul _
      _ < ρ := hup
  let Fr : ℝ → ℝ → ℝ → ℝ := fun r t s => a (h r (t, s)) (r • ut (t, s)) (r • us (t, s))
  let Ft : ℝ → ℝ → ℝ → ℝ := fun r t s => a (h r (t, s)) (r • us (t, s)) (u (t, s) - c)
  let Fs : ℝ → ℝ → ℝ → ℝ := fun r t s => a (h r (t, s)) (u (t, s) - c) (r • ut (t, s))
  let Dr : ℝ → ℝ → ℝ → ℝ := fun r t s =>
    fderivWithin ℝ (fun y => a y (r • ut (t, s)) (r • us (t, s))) U (h r (t, s)) (u (t, s) - c) +
      a (h r (t, s)) (ut (t, s)) (r • us (t, s)) +
      a (h r (t, s)) (r • ut (t, s)) (us (t, s))
  let Dt : ℝ → ℝ → ℝ → ℝ := fun r t s =>
    fderivWithin ℝ (fun y => a y (r • us (t, s)) (u (t, s) - c)) U (h r (t, s)) (r • ut (t, s)) +
      a (h r (t, s)) (r • deriv (fun t' => us (t', s)) t) (u (t, s) - c) +
      a (h r (t, s)) (r • us (t, s)) (ut (t, s))
  let Ds : ℝ → ℝ → ℝ → ℝ := fun r t s =>
    fderivWithin ℝ (fun y => a y (u (t, s) - c) (r • ut (t, s))) U (h r (t, s)) (r • us (t, s)) +
      a (h r (t, s)) (us (t, s)) (r • ut (t, s)) +
      a (h r (t, s)) (u (t, s) - c) (r • deriv (fun s' => ut (t, s')) s)
  -- Pointwise cancellation `Dr + Dt + Ds = 0` on `[0, 1] × Ω`!
  have hsum_zero : ∀ r ∈ Set.uIcc (0 : ℝ) 1, ∀ t s, (t, s) ∈ Ω →
      Dr r t s + Dt r t s + Ds r t s = 0 := by
    intro r hr t s hp
    have hcl := hclosed (h r (t, s)) (hh_mem r hr (t, s) hp)
      (u (t, s) - c) (r • ut (t, s)) (r • us (t, s))
    unfold AN.extDeriv at hcl
    have hmix : deriv (fun t' => us (t', s)) t = deriv (fun s' => ut (t, s')) s :=
      (symm_mixed_partial hΩ hu hp).symm
    have h1 : a (h r (t, s)) (ut (t, s)) (r • us (t, s)) +
        a (h r (t, s)) (r • us (t, s)) (ut (t, s)) = 0 := by
      rw [hskew (h r (t, s)) (r • us (t, s))]; ring
    have h2 : a (h r (t, s)) (r • ut (t, s)) (us (t, s)) +
        a (h r (t, s)) (us (t, s)) (r • ut (t, s)) = 0 := by
      rw [hskew (h r (t, s)) (us (t, s))]; ring
    have h3 : a (h r (t, s)) (r • deriv (fun t' => us (t', s)) t) (u (t, s) - c) +
        a (h r (t, s)) (u (t, s) - c) (r • deriv (fun s' => ut (t, s')) s) = 0 := by
      rw [hmix, hskew (h r (t, s)) (u (t, s) - c)]; ring
    dsimp only [Dr, Dt, Ds]
    linarith only [hcl, h1, h2, h3]
  -- Pointwise 1D derivatives of `Fr`, `Ft`, `Fs`.
  have hFr_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, ∀ t s, (t, s) ∈ Ω →
      HasDerivAt (fun r' => Fr r' t s) (Dr r t s) r := by
    intro r hr t s hp
    have hg : HasDerivAt (fun r' => h r' (t, s)) (u (t, s) - c) r := by
      simpa using (hasDerivAt_const r c).add ((hasDerivAt_id r).smul_const (u (t, s) - c))
    have hv : HasDerivAt (fun r' => r' • ut (t, s)) (ut (t, s)) r := by
      simpa using (hasDerivAt_id r).smul_const (ut (t, s))
    have hw : HasDerivAt (fun r' => r' • us (t, s)) (us (t, s)) r := by
      simpa using (hasDerivAt_id r).smul_const (us (t, s))
    exact hasDerivAt_bilin_eval hU hadd hsmul hskew hsmooth (hh_mem r hr (t, s) hp) hg hv hw
  have hFt_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, ∀ t s, (t, s) ∈ Ω →
      HasDerivAt (fun t' => Ft r t' s) (Dt r t s) t := by
    intro r hr t s hp
    have hu_t : HasDerivAt (fun t' => u (t', s)) (ut (t, s)) t := by
      have hd := (hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_left t s)).differentiableAt.hasDerivAt
    have hg : HasDerivAt (fun t' => h r (t', s)) (r • ut (t, s)) t := by
      simpa using (hasDerivAt_const t c).add ((hu_t.sub_const c).const_smul r)
    have hus_t : HasDerivAt (fun t' => us (t', s)) (deriv (fun t' => us (t', s)) t) t := by
      have hd := (hus_cd.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pair_left t s)).differentiableAt.hasDerivAt
    have hv : HasDerivAt (fun t' => r • us (t', s)) (r • deriv (fun t' => us (t', s)) t) t :=
      hus_t.const_smul r
    have hw : HasDerivAt (fun t' => u (t', s) - c) (ut (t, s)) t := hu_t.sub_const c
    exact hasDerivAt_bilin_eval hU hadd hsmul hskew hsmooth (hh_mem r hr (t, s) hp) hg hv hw
  have hFs_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, ∀ t s, (t, s) ∈ Ω →
      HasDerivAt (fun s' => Fs r t s') (Ds r t s) s := by
    intro r hr t s hp
    have hu_s : HasDerivAt (fun s' => u (t, s')) (us (t, s)) s := by
      have hd := (hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pair_right t s)).differentiableAt.hasDerivAt
    have hg : HasDerivAt (fun s' => h r (t, s')) (r • us (t, s)) s := by
      simpa using (hasDerivAt_const s c).add ((hu_s.sub_const c).const_smul r)
    have hv : HasDerivAt (fun s' => u (t, s') - c) (us (t, s)) s := hu_s.sub_const c
    have hut_s : HasDerivAt (fun s' => ut (t, s')) (deriv (fun s' => ut (t, s')) s) s := by
      have hd := (hut_cd.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_pair_right t s)).differentiableAt.hasDerivAt
    have hw : HasDerivAt (fun s' => r • ut (t, s')) (r • deriv (fun s' => ut (t, s')) s) s :=
      hut_s.const_smul r
    exact hasDerivAt_bilin_eval hU hadd hsmul hskew hsmooth (hh_mem r hr (t, s) hp) hg hv hw
  -- Joint continuity of `Dr, Dt, Ds` on the compact box `K := [0,1] × ([t₀,t₁] × [a₀,b₀])`.
  let Rbox : Set (ℝ × ℝ) := Set.uIcc t₀ t₁ ×ˢ Set.uIcc a₀ b₀
  let K : Set (ℝ × (ℝ × ℝ)) := Set.uIcc (0 : ℝ) 1 ×ˢ Rbox
  have hK_comp : IsCompact K := isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc)
  have hR_comp : IsCompact Rbox := isCompact_uIcc.prod isCompact_uIcc
  -- Helper: joint continuity of `(r, p) ↦ fderivWithin (a · (v r p) (w r p)) U (h r p) (z r p)`.
  have hcont_fd : ∀ (v w z : ℝ × (ℝ × ℝ) → E),
      ContinuousOn v K → ContinuousOn w K → ContinuousOn z K →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        fderivWithin ℝ (fun y => a y (v q) (w q)) U (h q.1 q.2) (z q)) K := by
    intro v w z hv hw hz
    let b := Module.finBasis ℝ E
    have hcoord : ∀ i, Continuous (fun x : E => b.repr x i) := fun i =>
      ((LinearMap.proj i).comp b.equivFun.toLinearMap).continuous_of_finiteDimensional
    have hh_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => h q.1 q.2) K :=
      continuousOn_const.add (continuousOn_fst.smul
        ((hu.continuousOn.mono hRect).comp continuousOn_snd (fun _ hq => hq.2) |>.sub continuousOn_const))
    have hh_maps : MapsTo (fun q : ℝ × (ℝ × ℝ) => h q.1 q.2) K U :=
      fun q hq => hh_mem q.1 hq.1 q.2 (hRect hq.2)
    have heq : EqOn (fun q : ℝ × (ℝ × ℝ) =>
          fderivWithin ℝ (fun y => a y (v q) (w q)) U (h q.1 q.2) (z q))
        (fun q : ℝ × (ℝ × ℝ) =>
          ∑ i, ∑ j, (b.repr (v q) i * b.repr (w q) j) *
            fderiv ℝ (fun y => a y (b i) (b j)) (h q.1 q.2) (z q)) K := by
      intro q hq
      have hqU : h q.1 q.2 ∈ U := hh_maps hq
      have hfun : (fun y => a y (v q) (w q)) =
          fun y => ∑ i, ∑ j, (b.repr (v q) i * b.repr (w q) j) * a y (b i) (b j) := by
        funext y
        rw [bilin_expand hadd hsmul hskew b y (v q) (w q)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hfd_sum : HasFDerivAt (fun y => a y (v q) (w q))
          (∑ i, ∑ j, (b.repr (v q) i * b.repr (w q) j) •
            fderiv ℝ (fun y => a y (b i) (b j)) (h q.1 q.2)) (h q.1 q.2) := by
        rw [hfun]
        refine HasFDerivAt.sum fun i _ => HasFDerivAt.sum fun j _ => ?_
        exact (((hsmooth (b i) (b j)).contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt.const_mul _
      dsimp only
      rw [fderivWithin_of_isOpen hU hqU, hfd_sum.fderiv]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    have hfd_c : ContinuousOn (fderiv ℝ (fun y => a y (b i) (b j))) U :=
      (hsmooth (b i) (b j)).continuousOn_fderiv_of_isOpen hU (by simp)
    exact (((hcoord i).comp_continuousOn hv).mul ((hcoord j).comp_continuousOn hw)).mul
      ((hfd_c.comp hh_cont hh_maps).clm_apply hz)
  have hh_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => h q.1 q.2) K :=
    continuousOn_const.add (continuousOn_fst.smul
      (((hu.continuousOn.mono hRect).comp continuousOn_snd (fun _ hq => hq.2)).sub continuousOn_const))
  have hh_maps : MapsTo (fun q : ℝ × (ℝ × ℝ) => h q.1 q.2) K U :=
    fun q hq => hh_mem q.1 hq.1 q.2 (hRect hq.2)
  have hu_K : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => u q.2) K :=
    (hu.continuousOn.mono hRect).comp continuousOn_snd (fun _ hq => hq.2)
  have hut_K : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => ut q.2) K :=
    (hut_cd.continuousOn.mono hRect).comp continuousOn_snd (fun _ hq => hq.2)
  have hus_K : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => us q.2) K :=
    (hus_cd.continuousOn.mono hRect).comp continuousOn_snd (fun _ hq => hq.2)
  have hust_K : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => deriv (fun t' => us (t', q.2.2)) q.2.1) K := by
    have hfd : ContinuousOn (fun p => fderiv ℝ us p (1, 0)) Rbox :=
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hus_cd.continuousOn_fderiv_of_isOpen hΩ (by simp))).mono hRect
    have heq : EqOn (fun p => deriv (fun t' => us (t', p.2)) p.1)
        (fun p => fderiv ℝ us p (1, 0)) Rbox := fun p hp => by
      have hd := (hus_cd.contDiffAt (hΩ.mem_nhds (hRect hp))).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.1
        (hasDerivAt_pair_left p.1 p.2)).deriv
    exact (hfd.congr heq).comp continuousOn_snd (fun _ hq => hq.2)
  have huts_K : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => deriv (fun s' => ut (q.2.1, s')) q.2.2) K := by
    have hfd : ContinuousOn (fun p => fderiv ℝ ut p (0, 1)) Rbox :=
      ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        (hut_cd.continuousOn_fderiv_of_isOpen hΩ (by simp))).mono hRect
    have heq : EqOn (fun p => deriv (fun s' => ut (p.1, s')) p.2)
        (fun p => fderiv ℝ ut p (0, 1)) Rbox := fun p hp => by
      have hd := (hut_cd.contDiffAt (hΩ.mem_nhds (hRect hp))).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.2
        (hasDerivAt_pair_right p.1 p.2)).deriv
    exact (hfd.congr heq).comp continuousOn_snd (fun _ hq => hq.2)
  have hDr_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dr q.1 q.2.1 q.2.2) K :=
    ((hcont_fd _ _ _ (continuousOn_fst.smul hut_K) (continuousOn_fst.smul hus_K)
        (hu_K.sub continuousOn_const)).add
      (continuousOn_bilin_eval hadd hsmul hskew hsmooth hh_cont hh_maps hut_K
        (continuousOn_fst.smul hus_K))).add
      (continuousOn_bilin_eval hadd hsmul hskew hsmooth hh_cont hh_maps
        (continuousOn_fst.smul hut_K) hus_K)
  have hDt_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dt q.1 q.2.1 q.2.2) K :=
    ((hcont_fd _ _ _ (continuousOn_fst.smul hus_K) (hu_K.sub continuousOn_const)
        (continuousOn_fst.smul hut_K)).add
      (continuousOn_bilin_eval hadd hsmul hskew hsmooth hh_cont hh_maps
        (continuousOn_fst.smul hust_K) (hu_K.sub continuousOn_const))).add
      (continuousOn_bilin_eval hadd hsmul hskew hsmooth hh_cont hh_maps
        (continuousOn_fst.smul hus_K) hut_K)
  have hDs_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Ds q.1 q.2.1 q.2.2) K :=
    ((hcont_fd _ _ _ (hu_K.sub continuousOn_const) (continuousOn_fst.smul hut_K)
        (continuousOn_fst.smul hus_K)).add
      (continuousOn_bilin_eval hadd hsmul hskew hsmooth hh_cont hh_maps hus_K
        (continuousOn_fst.smul hut_K))).add
      (continuousOn_bilin_eval hadd hsmul hskew hsmooth hh_cont hh_maps
        (hu_K.sub continuousOn_const) (continuousOn_fst.smul huts_K))
  -- Helper for 2D Fubini of continuous functions on `uIcc × uIcc`.
  have hswap : ∀ {p₀ p₁ q₀ q₁ : ℝ} {f : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry f) (Set.uIcc p₀ p₁ ×ˢ Set.uIcc q₀ q₁) →
      (∫ x in p₀..p₁, ∫ y in q₀..q₁, f x y) = ∫ y in q₀..q₁, ∫ x in p₀..p₁, f x y := by
    intro p₀ p₁ q₀ q₁ f hf
    have hle : ∀ {a b c d : ℝ} {g : ℝ → ℝ → ℝ}, a ≤ b → c ≤ d →
        ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.Icc c d) →
        (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y := by
      intro a b c d g hab hcd hg
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
      simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
      refine MeasureTheory.integral_integral_swap ?_
      have hint : IntegrableOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.Icc c d) volume :=
        hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hres := hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hres
    rcases le_total p₀ p₁ with hp | hp <;> rcases le_total q₀ q₁ with hq | hq
    · exact hle hp hq (by rwa [Set.uIcc_of_le hp, Set.uIcc_of_le hq] at hf)
    · rw [intervalIntegral.integral_symm q₁ q₀]
      simp_rw [intervalIntegral.integral_symm q₁ q₀, intervalIntegral.integral_neg]
      rw [hle hp hq (by rwa [Set.uIcc_of_le hp, Set.uIcc_of_ge hq] at hf)]
    · rw [intervalIntegral.integral_symm p₁ p₀]
      simp_rw [intervalIntegral.integral_symm p₁ p₀, intervalIntegral.integral_neg]
      rw [hle hp hq (by rwa [Set.uIcc_of_ge hp, Set.uIcc_of_le hq] at hf)]
    · rw [intervalIntegral.integral_symm p₁ p₀, intervalIntegral.integral_symm q₁ q₀]
      simp_rw [intervalIntegral.integral_symm q₁ q₀, intervalIntegral.integral_symm p₁ p₀,
        intervalIntegral.integral_neg, neg_neg]
      exact hle hp hq (by rwa [Set.uIcc_of_ge hp, Set.uIcc_of_ge hq] at hf)
  -- Swap all three triple integrals to `∫ r in 0..1, ∫ t in t₀..t₁, ∫ s in a₀..b₀, ...` and sum to 0.
  have hDr_swap1 : (∫ t in t₀..t₁, ∫ s in a₀..b₀, ∫ r in (0 : ℝ)..1, Dr r t s) =
      ∫ t in t₀..t₁, ∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, Dr r t s := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact hswap (hDr_cont.comp (continuousOn_snd.prod (continuousOn_const.prod continuousOn_fst))
      (fun q hq => ⟨hq.2, ⟨ht, hq.1⟩⟩))
  have hDr_swap2 : (∫ t in t₀..t₁, ∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, Dr r t s) =
      ∫ r in (0 : ℝ)..1, ∫ t in t₀..t₁, ∫ s in a₀..b₀, Dr r t s := by
    refine hswap ?_
    have hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Dr q.1.2 q.1.1 q.2)
        ((Set.uIcc t₀ t₁ ×ˢ Set.uIcc (0 : ℝ) 1) ×ˢ Set.uIcc a₀ b₀) :=
      hDr_cont.comp
        ((continuousOn_snd.comp continuousOn_fst (fun _ h => h.1)).prod
          ((continuousOn_fst.comp continuousOn_fst (fun _ h => h.1)).prod continuousOn_snd))
        (fun q hq => ⟨hq.1.2, ⟨hq.1.1, hq.2⟩⟩)
    exact continuousOn_intervalIntegral hF
  have hDt_swap : (∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, ∫ t in t₀..t₁, Dt r t s) =
      ∫ r in (0 : ℝ)..1, ∫ t in t₀..t₁, ∫ s in a₀..b₀, Dt r t s := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    exact hswap (hDt_cont.comp (continuousOn_const.prod (continuousOn_snd.prod continuousOn_fst))
      (fun q hq => ⟨hr, ⟨hq.2, hq.1⟩⟩))
  have htriple_zero :
      (∫ t in t₀..t₁, ∫ s in a₀..b₀, ∫ r in (0 : ℝ)..1, Dr r t s) +
      (∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, ∫ t in t₀..t₁, Dt r t s) +
      (∫ r in (0 : ℝ)..1, ∫ t in t₀..t₁, ∫ s in a₀..b₀, Ds r t s) = 0 := by
    rw [hDr_swap1, hDr_swap2, hDt_swap]
    have hint_r : ∀ (G : ℝ → ℝ → ℝ → ℝ),
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2.1 q.2.2) K →
        IntervalIntegrable (fun r => ∫ t in t₀..t₁, ∫ s in a₀..b₀, G r t s) volume 0 1 := by
      intro G hG
      have h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
          ((Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc t₀ t₁) ×ˢ Set.uIcc a₀ b₀) :=
        hG.comp ((continuousOn_fst.comp continuousOn_fst (fun _ h => h.1)).prod
          ((continuousOn_snd.comp continuousOn_fst (fun _ h => h.1)).prod continuousOn_snd))
          (fun q hq => ⟨hq.1.1, ⟨hq.1.2, hq.2⟩⟩)
      exact (continuousOn_intervalIntegral (continuousOn_intervalIntegral h1)).intervalIntegrable
    have hint_t : ∀ (G : ℝ → ℝ → ℝ → ℝ) (r : ℝ), r ∈ Set.uIcc (0 : ℝ) 1 →
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2.1 q.2.2) K →
        IntervalIntegrable (fun t => ∫ s in a₀..b₀, G r t s) volume t₀ t₁ := by
      intro G r hr hG
      have h1 : ContinuousOn (fun p : ℝ × ℝ => G r p.1 p.2) (Set.uIcc t₀ t₁ ×ˢ Set.uIcc a₀ b₀) :=
        hG.comp (continuousOn_const.prod continuousOn_id) (fun _ h => ⟨hr, h⟩)
      exact (continuousOn_intervalIntegral h1).intervalIntegrable
    have hint_s : ∀ (G : ℝ → ℝ → ℝ → ℝ) (r t : ℝ), r ∈ Set.uIcc (0 : ℝ) 1 → t ∈ Set.uIcc t₀ t₁ →
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2.1 q.2.2) K →
        IntervalIntegrable (fun s => G r t s) volume a₀ b₀ := by
      intro G r t hr ht hG
      exact (hG.comp (continuousOn_const.prod (continuousOn_const.prod continuousOn_id))
        (fun _ hs => ⟨hr, ⟨ht, hs⟩⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add (hint_r Dr hDr_cont) (hint_r Dt hDt_cont),
        ← intervalIntegral.integral_add ((hint_r Dr hDr_cont).add (hint_r Dt hDt_cont)) (hint_r Ds hDs_cont)]
    trans (∫ _r in (0 : ℝ)..1, (0 : ℝ))
    · refine intervalIntegral.integral_congr fun r hr => ?_
      rw [← intervalIntegral.integral_add (hint_t Dr r hr hDr_cont) (hint_t Dt r hr hDt_cont),
          ← intervalIntegral.integral_add ((hint_t Dr r hr hDr_cont).add (hint_t Dt r hr hDt_cont)) (hint_t Ds r hr hDs_cont)]
      trans (∫ _t in t₀..t₁, (0 : ℝ))
      · refine intervalIntegral.integral_congr fun t ht => ?_
        rw [← intervalIntegral.integral_add (hint_s Dr r t hr ht hDr_cont) (hint_s Dt r t hr ht hDt_cont),
            ← intervalIntegral.integral_add ((hint_s Dr r t hr ht hDr_cont).add (hint_s Dt r t hr ht hDt_cont))
              (hint_s Ds r t hr ht hDs_cont)]
        trans (∫ _s in a₀..b₀, (0 : ℝ))
        · exact intervalIntegral.integral_congr fun s hs => hsum_zero r hr t s (hRect ⟨ht, hs⟩)
        · simp
      · simp
    · simp
  -- Evaluate each of the three integrals by 1D FTC!
  have hEval_r : (∫ t in t₀..t₁, ∫ s in a₀..b₀, ∫ r in (0 : ℝ)..1, Dr r t s) =
      -(∫ t in t₀..t₁, ∫ s in a₀..b₀, a (u (t, s)) (us (t, s)) (ut (t, s))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hint : IntervalIntegrable (fun r => Dr r t s) volume 0 1 :=
      (hDr_cont.comp (continuousOn_id.prod (continuousOn_const (c := (t, s))))
        (fun r hr => ⟨hr, ⟨ht, hs⟩⟩)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hFr_deriv r hr t s (hRect ⟨ht, hs⟩)) hint]
    dsimp only [Fr, h]
    have h1 : c + (1 : ℝ) • (u (t, s) - c) = u (t, s) := by simp
    rw [h1, one_smul, one_smul, zero_smul, zero_smul, bilin_zero_left hsmul, sub_zero, hskew]
  have hEval_t : (∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, ∫ t in t₀..t₁, Dt r t s) =
      -(∫ s in a₀..b₀,
        (poincarePrim a c (u (t₁, s)) (us (t₁, s)) - poincarePrim a c (u (t₀, s)) (us (t₀, s)))) := by
    have hftc : (∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, ∫ t in t₀..t₁, Dt r t s) =
        ∫ r in (0 : ℝ)..1, ∫ s in a₀..b₀, (Ft r t₁ s - Ft r t₀ s) := by
      refine intervalIntegral.integral_congr fun r hr => intervalIntegral.integral_congr fun s hs => ?_
      have hint : IntervalIntegrable (fun t => Dt r t s) volume t₀ t₁ :=
        (hDt_cont.comp ((continuousOn_const (c := r)).prod (continuousOn_id.prod (continuousOn_const (c := s))))
          (fun t ht => ⟨hr, ⟨ht, hs⟩⟩)).intervalIntegrable
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hFt_deriv r hr t s (hRect ⟨ht, hs⟩)) hint
    rw [hftc]
    have hFt_cont : ∀ t_fix ∈ Set.uIcc t₀ t₁,
        ContinuousOn (fun q : ℝ × ℝ => Ft q.1 t_fix q.2) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc a₀ b₀) := by
      intro t_fix htf
      have hh' : ContinuousOn (fun q : ℝ × ℝ => h q.1 (t_fix, q.2)) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc a₀ b₀) :=
        hh_cont.comp (continuousOn_fst.prod ((continuousOn_const (c := t_fix)).prod continuousOn_snd))
          (fun q hq => ⟨hq.1, ⟨htf, hq.2⟩⟩)
      have hus' : ContinuousOn (fun q : ℝ × ℝ => q.1 • us (t_fix, q.2)) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc a₀ b₀) :=
        continuousOn_fst.smul (hus_K.comp (continuousOn_fst.prod ((continuousOn_const (c := t_fix)).prod continuousOn_snd))
          (fun q hq => ⟨hq.1, ⟨htf, hq.2⟩⟩))
      have huc' : ContinuousOn (fun q : ℝ × ℝ => u (t_fix, q.2) - c) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc a₀ b₀) :=
        (hu_K.comp (continuousOn_fst.prod ((continuousOn_const (c := t_fix)).prod continuousOn_snd))
          (fun q hq => ⟨hq.1, ⟨htf, hq.2⟩⟩)).sub continuousOn_const
      exact continuousOn_bilin_eval hadd hsmul hskew hsmooth hh'
        (fun q hq => hh_mem q.1 hq.1 (t_fix, q.2) (hRect ⟨htf, hq.2⟩)) hus' huc'
    rw [hswap (f := fun r s => Ft r t₁ s - Ft r t₀ s)
          ((hFt_cont t₁ Set.right_mem_uIcc).sub (hFt_cont t₀ Set.left_mem_uIcc)),
        ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hint1 : IntervalIntegrable (fun r => Ft r t₁ s) volume 0 1 :=
      ((hFt_cont t₁ Set.right_mem_uIcc).comp (continuousOn_id.prod (continuousOn_const (c := s)))
        (fun r hr => ⟨hr, hs⟩)).intervalIntegrable
    have hint0 : IntervalIntegrable (fun r => Ft r t₀ s) volume 0 1 :=
      ((hFt_cont t₀ Set.left_mem_uIcc).comp (continuousOn_id.prod (continuousOn_const (c := s)))
        (fun r hr => ⟨hr, hs⟩)).intervalIntegrable
    rw [intervalIntegral.integral_sub hint1 hint0]
    have hFt_eq : ∀ t_fix, (∫ r in (0 : ℝ)..1, Ft r t_fix s) = -poincarePrim a c (u (t_fix, s)) (us (t_fix, s)) := by
      intro t_fix
      rw [poincarePrim, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp only [Ft, h]
      rw [hsmul, hskew]; ring
    rw [hFt_eq t₁, hFt_eq t₀]; ring
  have hEval_s : (∫ r in (0 : ℝ)..1, ∫ t in t₀..t₁, ∫ s in a₀..b₀, Ds r t s) =
      ∫ t in t₀..t₁,
        (poincarePrim a c (u (t, b₀)) (ut (t, b₀)) - poincarePrim a c (u (t, a₀)) (ut (t, a₀))) := by
    have hftc : (∫ r in (0 : ℝ)..1, ∫ t in t₀..t₁, ∫ s in a₀..b₀, Ds r t s) =
        ∫ r in (0 : ℝ)..1, ∫ t in t₀..t₁, (Fs r t b₀ - Fs r t a₀) := by
      refine intervalIntegral.integral_congr fun r hr => intervalIntegral.integral_congr fun t ht => ?_
      have hint : IntervalIntegrable (fun s => Ds r t s) volume a₀ b₀ :=
        (hDs_cont.comp ((continuousOn_const (c := r)).prod ((continuousOn_const (c := t)).prod continuousOn_id))
          (fun s hs => ⟨hr, ⟨ht, hs⟩⟩)).intervalIntegrable
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hFs_deriv r hr t s (hRect ⟨ht, hs⟩)) hint
    rw [hftc]
    have hFs_cont : ∀ s_fix ∈ Set.uIcc a₀ b₀,
        ContinuousOn (fun q : ℝ × ℝ => Fs q.1 q.2 s_fix) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc t₀ t₁) := by
      intro s_fix hsf
      have hh' : ContinuousOn (fun q : ℝ × ℝ => h q.1 (q.2, s_fix)) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc t₀ t₁) :=
        hh_cont.comp (continuousOn_fst.prod (continuousOn_snd.prod (continuousOn_const (c := s_fix))))
          (fun q hq => ⟨hq.1, ⟨hq.2, hsf⟩⟩)
      have huc' : ContinuousOn (fun q : ℝ × ℝ => u (q.2, s_fix) - c) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc t₀ t₁) :=
        (hu_K.comp (continuousOn_fst.prod (continuousOn_snd.prod (continuousOn_const (c := s_fix))))
          (fun q hq => ⟨hq.1, ⟨hq.2, hsf⟩⟩)).sub continuousOn_const
      have hut' : ContinuousOn (fun q : ℝ × ℝ => q.1 • ut (q.2, s_fix)) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc t₀ t₁) :=
        continuousOn_fst.smul (hut_K.comp (continuousOn_fst.prod (continuousOn_snd.prod (continuousOn_const (c := s_fix))))
          (fun q hq => ⟨hq.1, ⟨hq.2, hsf⟩⟩))
      exact continuousOn_bilin_eval hadd hsmul hskew hsmooth hh'
        (fun q hq => hh_mem q.1 hq.1 (q.2, s_fix) (hRect ⟨hq.2, hsf⟩)) huc' hut'
    rw [hswap (f := fun r t => Fs r t b₀ - Fs r t a₀)
          ((hFs_cont b₀ Set.right_mem_uIcc).sub (hFs_cont a₀ Set.left_mem_uIcc))]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hint1 : IntervalIntegrable (fun r => Fs r t b₀) volume 0 1 :=
      ((hFs_cont b₀ Set.right_mem_uIcc).comp (continuousOn_id.prod (continuousOn_const (c := t)))
        (fun r hr => ⟨hr, ht⟩)).intervalIntegrable
    have hint0 : IntervalIntegrable (fun r => Fs r t a₀) volume 0 1 :=
      ((hFs_cont a₀ Set.left_mem_uIcc).comp (continuousOn_id.prod (continuousOn_const (c := t)))
        (fun r hr => ⟨hr, ht⟩)).intervalIntegrable
    rw [intervalIntegral.integral_sub hint1 hint0]
    have hFs_eq : ∀ s_fix, (∫ r in (0 : ℝ)..1, Fs r t s_fix) = poincarePrim a c (u (t, s_fix)) (ut (t, s_fix)) := by
      intro s_fix
      rw [poincarePrim]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp only [Fs, h]
      rw [bilin_smul_right hsmul hskew]
    rw [hFs_eq b₀, hFs_eq a₀]
  rw [hEval_r, hEval_t, hEval_s] at htriple_zero
  linarith only [htriple_zero]

end EuclideanStokes

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
