import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakLeibniz

/-!
# Strip Extension by Zero and Reflection for `HasCovJet` (`StripGlue`)

Provides:
1. `hasCovJet_ext_zero_left`: extending a `HasCovJet` from `(0, c) × ℝ` to `(0, L) × ℝ` when the
   function and its jets vanish for `y 1 > b` (`b + 3/2 < c ≤ L`), using a smooth cutoff `χ`.
2. `hasCovJet_comp_reflect`: pulling back `HasCovJet U 0 k f G` along the point reflection
   `y ↦ c - y` (used for `seam a y = plane (6 * length a) (twist a) - y`).
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open MeasureTheory Set Topology Filter
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

private lemma isOpen_strip_Ioo (a b : ℝ) : IsOpen {y : PlaneCoord | a < y 1 ∧ y 1 < b} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)

private lemma fderiv_zero_of_nmem_tsupport {φ : PlaneCoord → ℝ} {x : PlaneCoord}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hx] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  rw [hev.fderiv_eq]; simp

private lemma chartWeakDeriv_const_mul {U : Set PlaneCoord} (v : PlaneCoord) (a : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => a * f y) (fun y => a * g y) := by
  refine ⟨fun x hx => let ⟨s, hs, hi⟩ := h.1 x hx; ⟨s, hs, hi.const_mul a⟩,
    fun x hx => let ⟨s, hs, hi⟩ := h.2.1 x hx; ⟨s, hs, hi.const_mul a⟩, fun φ hφ => ?_⟩
  have h1 : (∫ x in U, a * f x * fderiv ℝ φ x v) = a * ∫ x in U, f x * fderiv ℝ φ x v := by
    rw [← integral_mul_left]; congr 1; funext x; ring
  have h2 : (∫ x in U, a * g x * φ x) = a * ∫ x in U, g x * φ x := by
    rw [← integral_mul_left]; congr 1; funext x; ring
  rw [h1, h2, h.2.2 φ hφ]; ring

/-- Extend `chartWeakDeriv` from `(0, c) × ℝ` to `(0, L) × ℝ` when `f` and `g` vanish for `y 1 > b`
(`b + 3/2 < c ≤ L`) using a smooth cutoff `χ`. -/
lemma chartWeakDeriv_ext_zero_left {b c L : ℝ} {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ0 : ∀ x, x ≤ 0 → χ x = 0) (hχ1 : ∀ x, 1 ≤ x → χ x = 1)
    (hbc : b + 3 / 2 < c) (hcL : c ≤ L)
    (v : PlaneCoord) {f g : PlaneCoord → ℝ}
    (hf0 : ∀ y : PlaneCoord, b < y 1 → f y = 0)
    (hg0 : ∀ y : PlaneCoord, b < y 1 → g y = 0)
    (hwd : chartWeakDeriv {y : PlaneCoord | 0 < y 1 ∧ y 1 < c} v f g) :
    chartWeakDeriv {y : PlaneCoord | 0 < y 1 ∧ y 1 < L} v f g := by
  let U : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < c}
  let V : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < L}
  have hV_open : IsOpen V := isOpen_strip_Ioo 0 L
  have hloc_ext : ∀ h : PlaneCoord → ℝ, (∀ y, b < y 1 → h y = 0) →
      LocallyIntegrableOn h U volume → LocallyIntegrableOn h V volume := by
    intro h hh0 hloc x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hx
    let K : Set PlaneCoord := Metric.closedBall x (r / 2)
    have hK_cpt : IsCompact K := isCompact_closedBall x (r / 2)
    have hKV : K ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    let C : Set PlaneCoord := {y | y 1 ≤ b + 1}
    have hC_cl : IsClosed C :=
      isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    have hKC_cpt : IsCompact (K ∩ C) := hK_cpt.inter_right hC_cl
    have hKC_sub : K ∩ C ⊆ U := fun y ⟨hyK, hyC⟩ => by
      change y 1 ≤ b + 1 at hyC
      exact ⟨(hKV hyK).1, by linarith⟩
    have hint1 : IntegrableOn h (K ∩ C) volume :=
      hloc.integrableOn_compact_subset hKC_sub hKC_cpt
    have hint2 : IntegrableOn h (K \ C) volume := by
      have : EqOn h 0 (K \ C) := fun y ⟨_, hyC⟩ => hh0 y (by
        have : ¬ y 1 ≤ b + 1 := hyC; linarith)
      exact (integrableOn_zero (μ := volume) (s := K \ C)).congr_fun this.symm
        (hK_cpt.measurableSet.diff hC_cl.measurableSet)
    have hintK : IntegrableOn h K volume := by
      have hunion : K = (K ∩ C) ∪ (K \ C) := (Set.inter_union_diff K C).symm
      rw [hunion]; exact hint1.union hint2
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr_pos)), hintK⟩
  refine ⟨hloc_ext f hf0 hwd.1, hloc_ext g hg0 hwd.2.1, fun φ hφ => ?_⟩
  let ρ : PlaneCoord → ℝ := fun y => 1 - χ (y 1 - (b + 1 / 2))
  have hρ_smooth : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (hχ_smooth.comp
      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const))
  let ψ : PlaneCoord → ℝ := fun y => ρ y * φ y
  have hψ_smooth : ∀ n : ℕ, ContDiff ℝ n ψ := fun n =>
    (hρ_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))).mul (hφ.1 n)
  have hsupp_φ : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport φ)
    exact subset_tsupport φ fun h0 => hy (by simp [ψ, h0])
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hφ.2.1
      ((subset_tsupport ψ).trans hsupp_φ)
  have hψ_sub : tsupport ψ ⊆ U := by
    intro y hy
    have hyV : y ∈ V := hφ.2.2 (hsupp_φ hy)
    refine ⟨hyV.1, ?_⟩
    have hcl : IsClosed {z : PlaneCoord | z 1 ≤ b + 3 / 2} :=
      isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    have hts : tsupport ψ ⊆ {z : PlaneCoord | z 1 ≤ b + 3 / 2} := by
      refine closure_minimal (fun z hz => ?_) hcl
      by_contra hgt; change ¬ z 1 ≤ b + 3 / 2 at hgt; push_neg at hgt
      have h1 : 1 ≤ z 1 - (b + 1 / 2) := by linarith
      have hz0 : ψ z = 0 := by dsimp only [ψ, ρ]; rw [hχ1 _ h1]; ring
      exact hz hz0
    have hy_le : y 1 ≤ b + 3 / 2 := hts hy
    linarith
  have hψ_test : IsChartTestFunction U ψ := ⟨hψ_smooth, hψ_cpt, hψ_sub⟩
  have hρ_one_near : ∀ y : PlaneCoord, y 1 ≤ b → ψ =ᶠ[𝓝 y] φ := by
    intro y hy
    have hopen : IsOpen {z : PlaneCoord | z 1 < b + 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    filter_upwards [hopen.mem_nhds (by change y 1 < b + 1 / 2; linarith)] with z hz
    have h0 : z 1 - (b + 1 / 2) ≤ 0 := by change z 1 < b + 1 / 2 at hz; linarith
    dsimp only [ψ, ρ]; rw [hχ0 _ h0]; ring
  have hLHS : (fun y => f y * fderiv ℝ φ y v) = (fun y => f y * fderiv ℝ ψ y v) := by
    funext y
    by_cases hy : y 1 ≤ b
    · rw [(hρ_one_near y hy).fderiv_eq]
    · push_neg at hy; simp [hf0 y hy]
  have hRHS : (fun y => g y * φ y) = (fun y => g y * ψ y) := by
    funext y
    by_cases hy : y 1 ≤ b
    · rw [(hρ_one_near y hy).eq_of_nhds]
    · push_neg at hy; simp [hg0 y hy]
  have hU_sub_V : U ⊆ V := fun y hy => ⟨hy.1, lt_of_lt_of_le hy.2 hcL⟩
  have hV_L : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ ψ y v := by
    rw [hLHS]
    exact setIntegral_eq_of_subset_of_ae_diff_eq_zero hV_open.measurableSet.nullMeasurableSet
      hU_sub_V (Eventually.of_forall fun y hy => by
        have hnot : y ∉ tsupport ψ := fun ht => hy.2 (hψ_sub ht)
        simp [fderiv_zero_of_nmem_tsupport hnot])
  have hV_R : (∫ y in V, g y * φ y) = ∫ y in U, g y * ψ y := by
    rw [hRHS]
    exact setIntegral_eq_of_subset_of_ae_diff_eq_zero hV_open.measurableSet.nullMeasurableSet
      hU_sub_V (Eventually.of_forall fun y hy => by
        have hnot : y ∉ tsupport ψ := fun ht => hy.2 (hψ_sub ht)
        simp [image_eq_zero_of_nmem_tsupport hnot])
  rw [hV_L, hV_R]
  exact hwd.2.2 ψ hψ_test

/-- Extend `HasCovJet` from `(0, c) × ℝ` to `(0, L) × ℝ` when `f` and `G w` vanish for `y 1 > b`. -/
lemma hasCovJet_ext_zero_left {ι : Type} [Fintype ι] {b c L : ℝ} {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ0 : ∀ x, x ≤ 0 → χ x = 0) (hχ1 : ∀ x, 1 ≤ x → χ x = 1)
    (hbc : b + 3 / 2 < c) (hcL : c ≤ L) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf0 : ∀ y : PlaneCoord, b < y 1 → f y = 0)
    (hG0 : ∀ w : List (Fin 2), w.length ≤ k → ∀ y : PlaneCoord, b < y 1 → G w y = 0)
    (hG : HasCovJet {y : PlaneCoord | 0 < y 1 ∧ y 1 < c} 0 k f G) :
    HasCovJet {y : PlaneCoord | 0 < y 1 ∧ y 1 < L} 0 k f G := by
  let U : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < c}
  let V : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < L}
  have hU_open : IsOpen U := isOpen_strip_Ioo 0 c
  intro w
  induction w with
  | nil =>
    intro _
    have h1 := hG [] (Nat.zero_le k)
    have hsub : U ⊆ V := fun y hy => ⟨hy.1, lt_of_lt_of_le hy.2 hcL⟩
    have hU_ae : ∀ᵐ y ∂(volume.restrict U), f y = G [] y := h1
    have hUc_ae : ∀ᵐ y ∂(volume.restrict (V \ U)), f y = G [] y := by
      filter_upwards [ae_restrict_mem ((isOpen_strip_Ioo 0 L).measurableSet.diff hU_open.measurableSet)]
        with y ⟨hyV, hyU⟩
      have hge : c ≤ y 1 := by
        by_contra hlt; push_neg at hlt; exact hyU ⟨hyV.1, hlt⟩
      rw [hf0 y (by linarith), hG0 [] (Nat.zero_le k) y (by linarith)]
    have hV_eq : V = U ∪ (V \ U) := (Set.union_diff_cancel hsub).symm
    change f =ᵐ[volume.restrict V] G []
    rw [show volume.restrict V = volume.restrict (U ∪ (V \ U)) by rw [← hV_eq]]
    exact (ae_restrict_union_iff U (V \ U) _).mpr ⟨hU_ae, hUc_ae⟩
  | cons d w ih =>
    intro hlen
    have hlen_w : w.length ≤ k := by simp at hlen; omega
    refine ⟨G w, ih hlen_w, ?_⟩
    obtain ⟨hp, hcov_p, hd, hwd_d, hgd_eq⟩ := hG (d :: w) hlen
    have hp_eq : hp =ᵐ[volume.restrict U] G w :=
      chartWeakCovWord_zero_ae_unique hU_open w EventuallyEq.rfl hcov_p (hG w hlen_w)
    refine ⟨G (d :: w), fun i => ?_, Eventually.of_forall fun y => by simp⟩
    have hwd_i : chartWeakDeriv U (planeDir d) (fun y => G w y i) (fun y => G (d :: w) y i) :=
      chartWeakDeriv_congr_right (hgd_eq.symm.mono fun y hy => by simpa using congrFun hy i)
        (chartWeakDeriv_congr_left (hp_eq.mono fun y hy => congrFun hy i) (hwd_d i))
    exact chartWeakDeriv_ext_zero_left hχ_smooth hχ0 hχ1 hbc hcL (planeDir d)
      (fun y hy => by rw [hG0 w hlen_w y hy]; rfl)
      (fun y hy => by rw [hG0 (d :: w) hlen y hy]; rfl) hwd_i

/-- Pull back `chartWeakDeriv` along point reflection `y ↦ c - y`. -/
lemma chartWeakDeriv_comp_reflect {U : Set PlaneCoord} (hU : IsOpen U) (c v : PlaneCoord)
    {f g : PlaneCoord → ℝ} (hwd : chartWeakDeriv U v f g) :
    chartWeakDeriv ((fun y => c - y) ⁻¹' U) v (fun y => f (c - y)) (fun y => -g (c - y)) := by
  let V : Set PlaneCoord := (fun y => c - y) ⁻¹' U
  have hmp : MeasurePreserving (fun y : PlaneCoord => c - y) volume volume :=
    Measure.measurePreserving_sub_left volume c
  have hinv : Function.Involutive (fun y : PlaneCoord => c - y) := fun y => sub_sub_cancel c y
  have hme : MeasurableEmbedding (fun y : PlaneCoord => c - y) :=
    (MeasurableEquiv.subLeft c).measurableEmbedding
  have hcont : Continuous (fun y : PlaneCoord => c - y) := continuous_const.sub continuous_id
  have hV_open : IsOpen V := hU.preimage hcont
  have hloc_comp : ∀ h : PlaneCoord → ℝ, LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => h (c - y)) V volume := by
    intro h hloc x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hx
    let K : Set PlaneCoord := Metric.closedBall x (r / 2)
    have hK_cpt : IsCompact K := isCompact_closedBall x (r / 2)
    have hKV : K ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hK'_cpt : IsCompact ((fun y => c - y) '' K) := hK_cpt.image hcont
    have hK'_sub : (fun y => c - y) '' K ⊆ U := by
      rintro _ ⟨y, hyK, rfl⟩; exact hKV hyK
    have hint := hloc.integrableOn_compact_subset hK'_sub hK'_cpt
    have hpre : (fun y => c - y) ⁻¹' ((fun y => c - y) '' K) = K :=
      Set.preimage_image_eq K hinv.injective
    have hintK : IntegrableOn (fun y => h (c - y)) K volume := by
      have := hmp.integrableOn_comp_preimage hme (f := h) (s := (fun y => c - y) '' K)
      rw [hpre] at this
      exact this.mpr hint
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr_pos)), hintK⟩
  refine ⟨hloc_comp f hwd.1, (hloc_comp g hwd.2.1).neg, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => φ (c - y)
  have hψ_smooth : ∀ n : ℕ, ContDiff ℝ n ψ := fun n =>
    (hφ.1 n).comp (contDiff_const.sub contDiff_id)
  have hψ_cpt : HasCompactSupport ψ := by
    have h1 : tsupport ψ ⊆ (fun y => c - y) '' tsupport φ := by
      refine closure_minimal (fun y hy => ?_) (hφ.2.1.image hcont).isClosed
      refine ⟨c - y, subset_tsupport φ ?_, sub_sub_cancel c y⟩
      simpa [ψ] using hy
    exact HasCompactSupport.of_support_subset_isCompact (hφ.2.1.image hcont)
      ((subset_tsupport ψ).trans h1)
  have hψ_sub : tsupport ψ ⊆ U := by
    have h1 : tsupport ψ ⊆ (fun y => c - y) '' tsupport φ := by
      refine closure_minimal (fun y hy => ?_) ((hφ.2.1.image hcont).isClosed)
      exact ⟨c - y, subset_tsupport φ (by simpa [ψ] using hy), sub_sub_cancel c y⟩
    intro y hy
    rcases h1 hy with ⟨z, hz, rfl⟩
    exact hφ.2.2 hz
  have hψ_test : IsChartTestFunction U ψ := ⟨hψ_smooth, hψ_cpt, hψ_sub⟩
  have hfd_ψ : ∀ u : PlaneCoord, fderiv ℝ ψ u v = -(fderiv ℝ φ (c - u) v) := by
    intro u
    have h1 : HasFDerivAt (fun y : PlaneCoord => c - y) (-ContinuousLinearMap.id ℝ PlaneCoord) u :=
      (hasFDerivAt_const c u).sub (hasFDerivAt_id u) |>.congr_fderiv (by ext x; simp)
    have h2 : HasFDerivAt φ (fderiv ℝ φ (c - u)) (c - u) :=
      ((hφ.1 1).differentiable (by norm_num) (c - u)).hasFDerivAt
    have h3 : HasFDerivAt ψ ((fderiv ℝ φ (c - u)).comp (-ContinuousLinearMap.id ℝ PlaneCoord)) u :=
      h2.comp u h1
    rw [h3.fderiv]; simp
  have hV_L : (∫ y in V, f (c - y) * fderiv ℝ φ y v) = ∫ y, f (c - y) * fderiv ℝ φ y v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have hnot : y ∉ tsupport φ := fun ht => hy (hφ.2.2 ht)
      simp [fderiv_zero_of_nmem_tsupport hnot]
  have hV_R : (∫ y in V, (-g (c - y)) * φ y) = ∫ y, (-g (c - y)) * φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have hnot : y ∉ tsupport φ := fun ht => hy (hφ.2.2 ht)
      simp [image_eq_zero_of_nmem_tsupport hnot]
  have hU_L : (∫ u in U, f u * fderiv ℝ ψ u v) = ∫ u, f u * fderiv ℝ ψ u v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      have hnot : u ∉ tsupport ψ := fun ht => hu (hψ_sub ht)
      simp [fderiv_zero_of_nmem_tsupport hnot]
  have hU_R : (∫ u in U, g u * ψ u) = ∫ u, g u * ψ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      have hnot : u ∉ tsupport ψ := fun ht => hu (hψ_sub ht)
      simp [image_eq_zero_of_nmem_tsupport hnot]
  have hchg1 : ∫ y, f (c - y) * fderiv ℝ φ y v = ∫ u, f u * fderiv ℝ φ (c - u) v := by
    have := hmp.integral_comp hme (fun u => f u * fderiv ℝ φ (c - u) v)
    simpa [sub_sub_cancel] using this
  have hchg2 : ∫ y, (-g (c - y)) * φ y = - ∫ u, g u * ψ u := by
    have := hmp.integral_comp hme (fun u => g u * φ (c - u))
    simp only [sub_sub_cancel, neg_mul, integral_neg, ψ] at this ⊢
    rw [this]
  have hneg : ∫ u, f u * fderiv ℝ φ (c - u) v = - ∫ u, f u * fderiv ℝ ψ u v := by
    rw [← integral_neg]
    congr 1; funext u; rw [hfd_ψ u]; ring
  have hwd_full := hwd.2.2 ψ hψ_test
  rw [hU_L, hU_R] at hwd_full
  change (∫ y in V, f (c - y) * fderiv ℝ φ y v) = -∫ y in V, (-g (c - y)) * φ y
  rw [hV_L, hV_R, hchg1, hneg, hwd_full, hchg2]

/-- Pull back `HasCovJet U 0 k f G` along point reflection `y ↦ c - y`. -/
lemma hasCovJet_comp_reflect {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    (c : PlaneCoord) {k : ℕ} {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) :
    HasCovJet ((fun y => c - y) ⁻¹' U) 0 k (fun y => f (c - y))
      (fun w y => ((-1 : ℝ) ^ w.length) • G w (c - y)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => c - y) volume volume :=
    Measure.measurePreserving_sub_left volume c
  have hV_meas : MeasurableSet ((fun y : PlaneCoord => c - y) ⁻¹' U) :=
    hU.measurableSet.preimage (measurable_const.sub measurable_id)
  have hstep : ∀ (w : List (Fin 2)) (f' g' : PlaneCoord → ι → ℝ),
      chartWeakCovWord U 0 w f' g' →
      chartWeakCovWord ((fun y => c - y) ⁻¹' U) 0 w (fun y => f' (c - y))
        (fun y => ((-1 : ℝ) ^ w.length) • g' (c - y)) := by
    intro w
    induction w with
    | nil =>
      intro f' g' h
      have h' : ∀ᵐ y ∂(volume.restrict ((fun y => c - y) ⁻¹' U)), f' (c - y) = g' (c - y) := by
        have hq := hmp.quasiMeasurePreserving.ae (ae_restrict_iff' hU.measurableSet |>.mp h)
        rw [ae_restrict_iff' hV_meas]
        filter_upwards [hq] with y hy hyU
        exact hy hyU
      filter_upwards [h'] with y hy; simpa using hy
    | cons d w ih =>
      intro f' g' ⟨h, hw, hd, hwd, heq⟩
      refine ⟨fun y => ((-1 : ℝ) ^ w.length) • h (c - y), ih f' h hw, ?_⟩
      refine ⟨fun y => ((-1 : ℝ) ^ (d :: w).length) • hd (c - y), fun i => ?_, ?_⟩
      · have h1 := chartWeakDeriv_comp_reflect hU c (planeDir d) (hwd i)
        have h2 := chartWeakDeriv_const_mul (planeDir d) ((-1 : ℝ) ^ w.length) h1
        have hsign : ∀ y, ((-1 : ℝ) ^ w.length) * (-hd (c - y) i) =
            (((-1 : ℝ) ^ (d :: w).length) • hd (c - y)) i := fun y => by
          simp [pow_succ]
        simpa [Pi.smul_apply, smul_eq_mul, hsign] using h2
      · have h' : ∀ᵐ y ∂(volume.restrict ((fun y => c - y) ⁻¹' U)),
            g' (c - y) = hd (c - y) := by
          have hq := hmp.quasiMeasurePreserving.ae (ae_restrict_iff' hU.measurableSet |>.mp heq)
          rw [ae_restrict_iff' hV_meas]
          filter_upwards [hq] with y hy hyU
          simpa using hy hyU
        filter_upwards [h'] with y hy; simp [hy]
  exact fun w hw => hstep w f (G w) (hG w hw)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
