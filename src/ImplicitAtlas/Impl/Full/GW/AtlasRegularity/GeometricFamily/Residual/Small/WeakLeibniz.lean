import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetSmooth

/-! Weak Leibniz rule for covariant jets: `∂_v (a · f) = (∂_v a) · f + a · (∂_v f)` and `HasCovJet U 0 k`. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Set Topology Filter
open scoped ContDiff Classical
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
/-- Multiplying a test function `φ` on open `U` by a smooth function `a` on `U` yields a test function on `U`. -/
lemma isChartTestFunction_mul_smooth {U : Set PlaneCoord} (hU : IsOpen U)
    {a φ : PlaneCoord → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hφ : IsChartTestFunction U φ) :
    let ψ : PlaneCoord → ℝ := fun x => if x ∈ U then a x * φ x else 0
    IsChartTestFunction U ψ ∧ (∀ x ∈ U, ψ x = a x * φ x) ∧
      ∀ x ∈ U, ∀ v : PlaneCoord,
        fderiv ℝ ψ x v = fderiv ℝ a x v * φ x + a x * fderiv ℝ φ x v := by
  intro ψ
  have hφ_top : ContDiff ℝ ∞ φ := contDiff_infty.mpr hφ.1
  have hψ_eq : ∀ x ∈ U, ψ x = a x * φ x := fun x hx => if_pos hx
  have hψ_zero : ∀ x ∉ tsupport φ, ψ x = 0 := fun x hx => by
    have h0 : φ x = 0 := image_eq_zero_of_nmem_tsupport hx
    by_cases hxU : x ∈ U <;> simp [ψ, hxU, h0]
  have hsupp_sub : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hnot
    exact hx (hψ_zero x hnot)
  have hψ_top : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have heq : ψ =ᶠ[𝓝 x] fun y => a y * φ y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hψ_eq y hy
      exact ((ha.contDiffAt (hU.mem_nhds hx)).mul hφ_top.contDiffAt).congr_of_eventuallyEq heq
    · have hnot : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      have heq : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact hψ_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨⟨fun m => hψ_top.of_le (WithTop.coe_le_coe.mpr le_top),
    hφ.2.1.of_isClosed_subset (isClosed_tsupport ψ) hsupp_sub, hsupp_sub.trans hφ.2.2⟩,
    hψ_eq, fun x hx v => ?_⟩
  have heq : ψ =ᶠ[𝓝 x] fun y => a y * φ y := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact hψ_eq y hy
  have hda : DifferentiableAt ℝ a x := (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ x := hφ_top.contDiffAt.differentiableAt (by simp)
  have hfd : HasFDerivAt (fun y => a y * φ y) (a x • fderiv ℝ φ x + φ x • fderiv ℝ a x) x := by
    simpa [mul_comm] using hda.hasFDerivAt.mul hdφ.hasFDerivAt
  rw [heq.fderiv_eq, hfd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

private lemma integrableOn_mul_continuousOn_compact {K : Set PlaneCoord} (hK : IsCompact K)
    {a f : PlaneCoord → ℝ} (ha : ContinuousOn a K) (hf : IntegrableOn f K volume) :
    IntegrableOn (fun x => a x * f x) K volume := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ha
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have haM : AEStronglyMeasurable (K.indicator a) (volume.restrict K) :=
    (ha.aestronglyMeasurable hKm).indicator hKm
  have hbind : IntegrableOn (fun x => K.indicator a x * f x) K volume :=
    hf.bdd_mul haM ⟨max M 0, fun x => by
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]; exact le_max_of_le_left (hM x hx)
      · simp [hx]⟩
  exact hbind.congr_fun (fun x hx => by simp [hx]) hKm

/-- Product of a continuous function and a locally integrable function on an open set `U` is
locally integrable on `U`. -/
lemma locallyIntegrableOn_mul_continuousOn {U : Set PlaneCoord} (hU : IsOpen U)
    {a f : PlaneCoord → ℝ} (ha : ContinuousOn a U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => a x * f x) U volume := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hKsub : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKcpt : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
  exact ⟨Metric.closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by linarith)),
    integrableOn_mul_continuousOn_compact hKcpt (ha.mono hKsub)
      ((hf.mono_set hKsub).integrableOn_isCompact hKcpt)⟩

private lemma integrableOn_mul_compact_supp {U : Set PlaneCoord} (hU : IsOpen U)
    {f b : PlaneCoord → ℝ} {K : Set PlaneCoord} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : LocallyIntegrableOn f U volume) (hb : ContinuousOn b K)
    (hb0 : ∀ x ∉ K, b x = 0) :
    IntegrableOn (fun x => f x * b x) U volume := by
  have hKint : IntegrableOn (fun x => f x * b x) K volume := by
    simpa [mul_comm] using integrableOn_mul_continuousOn_compact hK hb
      ((hf.mono_set hKU).integrableOn_isCompact hK)
  rw [← integrable_indicator_iff hU.measurableSet]
  rw [← integrable_indicator_iff hK.isClosed.measurableSet] at hKint
  refine hKint.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp [hx, hKU hx]
  · by_cases hxU : x ∈ U <;> simp [hx, hxU, hb0 x hx]

private lemma fderiv_eq_zero_of_nmem_tsupport {φ : PlaneCoord → ℝ} {x v : PlaneCoord}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ x v = 0 := by
  have heq : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  rw [heq.fderiv_eq, fderiv_const]
  simp

/-- Weak product rule: multiplying a weakly differentiable function `f` by a `C^∞` function `a`
on an open set `U`. -/
lemma chartWeakDeriv_mul_smooth {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {a f g : PlaneCoord → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hf : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => a x * f x) (fun x => fderiv ℝ a x v * f x + a x * g x) := by
  have hac : ContinuousOn a U := ha.continuousOn
  have hdac : ContinuousOn (fun x => fderiv ℝ a x v) U :=
    (ha.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  refine ⟨locallyIntegrableOn_mul_continuousOn hU hac hf.1,
    (locallyIntegrableOn_mul_continuousOn hU hdac hf.1).add
      (locallyIntegrableOn_mul_continuousOn hU hac hf.2.1),
    fun φ hφ => ?_⟩
  obtain ⟨hψ_tf, _, hψ_fd⟩ := isChartTestFunction_mul_smooth hU ha hφ
  have hφ_top : ContDiff ℝ ∞ φ := contDiff_infty.mpr hφ.1
  have hφ_zero : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hstep := hf.2.2 (fun x => if x ∈ U then a x * φ x else 0) hψ_tf
  have hL : (∫ x in U, f x * fderiv ℝ (fun y => if y ∈ U then a y * φ y else 0) x v) =
      ∫ x in U, (f x * (fderiv ℝ a x v * φ x) + f x * (a x * fderiv ℝ φ x v)) :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hψ_fd x hx]; ring
  have hR : (∫ x in U, g x * (if x ∈ U then a x * φ x else 0)) =
      ∫ x in U, g x * (a x * φ x) :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by rw [if_pos hx]
  rw [hL, hR] at hstep
  have hint1 : IntegrableOn (fun x => f x * (fderiv ℝ a x v * φ x)) U volume :=
    integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 hf.1
      ((hdac.mono hφ.2.2).mul hφ_top.continuous.continuousOn)
      (fun x hx => by simp [hφ_zero x hx])
  have hint2 : IntegrableOn (fun x => f x * (a x * fderiv ℝ φ x v)) U volume :=
    integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 hf.1
      ((hac.mono hφ.2.2).mul ((hφ_top.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const))
      (fun x hx => by simp [fderiv_eq_zero_of_nmem_tsupport hx])
  have hint3 : IntegrableOn (fun x => g x * (a x * φ x)) U volume :=
    integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 hf.2.1
      ((hac.mono hφ.2.2).mul hφ_top.continuous.continuousOn)
      (fun x hx => by simp [hφ_zero x hx])
  rw [integral_add hint1 hint2] at hstep
  have hEq1 : (∫ x in U, (a x * f x) * fderiv ℝ φ x v) =
      ∫ x in U, f x * (a x * fderiv ℝ φ x v) :=
    setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  have hEq2 : (∫ x in U, (fderiv ℝ a x v * f x + a x * g x) * φ x) =
      (∫ x in U, f x * (fderiv ℝ a x v * φ x)) + ∫ x in U, g x * (a x * φ x) := by
    rw [← integral_add hint1 hint3]
    exact setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  rw [hEq1, hEq2]; linarith

lemma chartWeakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hφ_top : ContDiff ℝ ∞ φ := contDiff_infty.mpr hφ.1
  have hφ_zero : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hdφ_zero : ∀ x ∉ tsupport φ, fderiv ℝ φ x v = 0 := fun x hx =>
    fderiv_eq_zero_of_nmem_tsupport hx
  have hf1 := integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 h₁.1
    ((hφ_top.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const) hdφ_zero
  have hf2 := integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 h₂.1
    ((hφ_top.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const) hdφ_zero
  have hg1 := integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 h₁.2.1
    hφ_top.continuous.continuousOn hφ_zero
  have hg2 := integrableOn_mul_compact_supp hU hφ.2.1 hφ.2.2 h₂.2.1
    hφ_top.continuous.continuousOn hφ_zero
  have hL : (∫ x in U, (f₁ x + f₂ x) * fderiv ℝ φ x v) =
      (∫ x in U, f₁ x * fderiv ℝ φ x v) + ∫ x in U, f₂ x * fderiv ℝ φ x v := by
    rw [← integral_add hf1 hf2]
    exact setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  have hR : (∫ x in U, (g₁ x + g₂ x) * φ x) =
      (∫ x in U, g₁ x * φ x) + ∫ x in U, g₂ x * φ x := by
    rw [← integral_add hg1 hg2]
    exact setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  rw [hL, hR, h₁.2.2 φ hφ, h₂.2.2 φ hφ]; ring

lemma chartWeakDeriv_zero {U : Set PlaneCoord} (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

lemma chartWeakDeriv_finset_sum {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {α : Type*} (s : Finset α) (f g : α → PlaneCoord → ℝ)
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using chartWeakDeriv_zero v
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using chartWeakDeriv_add hU v
      (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma chartWeakDeriv_list_sum {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    (L : List ((PlaneCoord → ℝ) × (PlaneCoord → ℝ)))
    (h : ∀ p ∈ L, chartWeakDeriv U v p.1 p.2) :
    chartWeakDeriv U v (fun x => (L.map (fun p => p.1 x)).sum)
      (fun x => (L.map (fun p => p.2 x)).sum) := by
  induction L with
  | nil => simpa using chartWeakDeriv_zero v
  | cons p L ih =>
    simpa using chartWeakDeriv_add hU v
      (h p (List.mem_cons_self p L)) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma chartWeakDeriv_mono {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : V ⊆ U) (v : PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hzero : ∀ x ∉ V, φ x = 0 ∧ fderiv ℝ φ x v = 0 := fun x hx =>
    let hnot : x ∉ tsupport φ := fun ht => hx (hφ.2.2 ht)
    ⟨image_eq_zero_of_nmem_tsupport hnot, fderiv_eq_zero_of_nmem_tsupport hnot⟩
  have hL : (∫ x in V, f x * fderiv ℝ φ x v) = ∫ x in U, f x * fderiv ℝ φ x v :=
    (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.measurableSet.nullMeasurableSet hVU
      (Eventually.of_forall fun x hx => by simp [(hzero x hx.2).2])).symm
  have hR : (∫ x in V, g x * φ x) = ∫ x in U, g x * φ x :=
    (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.measurableSet.nullMeasurableSet hVU
      (Eventually.of_forall fun x hx => by simp [(hzero x hx.2).1])).symm
  rw [hL, hR]; exact h.2.2 φ hφU

/-- Pairs `(u, v)` of derivative words appearing in the Leibniz expansion of `w`. -/
def leibnizTerms : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | d :: w =>
      (leibnizTerms w).map (fun p => (d :: p.1, p.2)) ++
      (leibnizTerms w).map (fun p => (p.1, d :: p.2))

lemma leibnizTerms_lengths : ∀ (w : List (Fin 2)) (p : List (Fin 2) × List (Fin 2)),
    p ∈ leibnizTerms w → p.1.length + p.2.length = w.length
  | [], p, hp => by simp [leibnizTerms] at hp; rw [hp]; simp
  | d :: w, p, hp => by
    simp only [leibnizTerms, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := leibnizTerms_lengths w q hq; simp; omega
    · have := leibnizTerms_lengths w q hq; simp; omega

/-- Leibniz jet for `x ↦ (fun i => ∑ j, A x i j * f x j)`. -/
def leibnizJet {ι : Type} [Fintype ι] (A : PlaneCoord → ι → ι → ℝ)
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (w : List (Fin 2)) (x : PlaneCoord) (i : ι) : ℝ :=
  ((leibnizTerms w).map fun p =>
    ∑ j : ι, partialWord p.1 (fun y => A y i j) x * G p.2 x j).sum

/-- Weak Leibniz rule for `HasCovJet U 0 k`: multiplying a `W^{k,2}` vector field `f` (with jet `G`)
by a smooth matrix-valued function `A` on an open set `U`. -/
lemma hasCovJet_mat_mul_smooth {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {A : PlaneCoord → ι → ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hG : HasCovJet U 0 k f G) :
    HasCovJet U 0 k (fun x i => ∑ j, A x i j * f x j) (leibnizJet A G) := by
  intro w
  induction w with
  | nil =>
    intro _
    filter_upwards [hG [] (Nat.zero_le k)] with x hx
    funext i
    simp [leibnizJet, leibnizTerms, partialWord, hx]
  | cons d w ih =>
    intro hlen
    refine ⟨leibnizJet A G w, ih (by simp at hlen; omega), ?_⟩
    refine ⟨leibnizJet A G (d :: w), fun i => ?_, Eventually.of_forall fun x => by simp⟩
    have hterm : ∀ p ∈ leibnizTerms w,
        chartWeakDeriv U (planeDir d)
          (fun x => ∑ j : ι, partialWord p.1 (fun y => A y i j) x * G p.2 x j)
          (fun x =>
            (∑ j : ι, partialWord (d :: p.1) (fun y => A y i j) x * G p.2 x j) +
            (∑ j : ι, partialWord p.1 (fun y => A y i j) x * G (d :: p.2) x j)) := by
      intro p hp
      have hpl := leibnizTerms_lengths w p hp
      have hp2_len : (d :: p.2).length ≤ k := by simp at hlen ⊢; omega
      obtain ⟨hprev, hcov_prev, hcov_d⟩ := hG (d :: p.2) hp2_len
      have hprev_eq : hprev =ᵐ[volume.restrict U] G p.2 :=
        chartWeakCovWord_zero_ae_unique hU p.2 EventuallyEq.rfl hcov_prev
          (hG p.2 (by simp at hlen; omega))
      obtain ⟨hd_vec, hwd_vec, hgd_eq⟩ := hcov_d
      have hwd_j : ∀ j : ι, chartWeakDeriv U (planeDir d) (fun x => G p.2 x j)
          (fun x => G (d :: p.2) x j) := fun j =>
        chartWeakDeriv_congr_right (hgd_eq.symm.mono fun x hx => by simpa using congrFun hx j)
          (chartWeakDeriv_congr_left (hprev_eq.mono fun x hx => congrFun hx j) (hwd_vec j))
      have hsum := chartWeakDeriv_finset_sum hU (planeDir d) Finset.univ
        (fun j x => partialWord p.1 (fun y => A y i j) x * G p.2 x j)
        (fun j x => partialWord (d :: p.1) (fun y => A y i j) x * G p.2 x j +
          partialWord p.1 (fun y => A y i j) x * G (d :: p.2) x j)
        (fun j _ => chartWeakDeriv_mul_smooth hU (planeDir d)
          (partialWord_contDiffOn hU (hA i j) p.1) (hwd_j j))
      simpa [Finset.sum_add_distrib] using hsum
    have hLsum := chartWeakDeriv_list_sum hU (planeDir d)
      ((leibnizTerms w).map fun p =>
        (fun x => ∑ j : ι, partialWord p.1 (fun y => A y i j) x * G p.2 x j,
         fun x => (∑ j : ι, partialWord (d :: p.1) (fun y => A y i j) x * G p.2 x j) +
           (∑ j : ι, partialWord p.1 (fun y => A y i j) x * G (d :: p.2) x j)))
      (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hterm p hp)
    have hL1 : (fun x => (((leibnizTerms w).map fun p =>
        (fun x => ∑ j : ι, partialWord p.1 (fun y => A y i j) x * G p.2 x j,
         fun x => (∑ j : ι, partialWord (d :: p.1) (fun y => A y i j) x * G p.2 x j) +
           (∑ j : ι, partialWord p.1 (fun y => A y i j) x * G (d :: p.2) x j))).map
        fun q => q.1 x).sum) = fun x => leibnizJet A G w x i := by
      funext x; simp only [leibnizJet, List.map_map]; rfl
    have hL2 : (fun x => (((leibnizTerms w).map fun p =>
        (fun x => ∑ j : ι, partialWord p.1 (fun y => A y i j) x * G p.2 x j,
         fun x => (∑ j : ι, partialWord (d :: p.1) (fun y => A y i j) x * G p.2 x j) +
           (∑ j : ι, partialWord p.1 (fun y => A y i j) x * G (d :: p.2) x j))).map
        fun q => q.2 x).sum) = fun x => leibnizJet A G (d :: w) x i := by
      funext x
      simp only [leibnizJet, leibnizTerms, List.map_append, List.sum_append, List.map_map]
      clear hLsum hterm ih hlen
      induction leibnizTerms w with
      | nil => simp
      | cons p ps ihp => simp [Function.comp]; linarith
    rw [hL1, hL2] at hLsum
    exact hLsum

lemma hasCovJet_add {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f₁ f₂ : PlaneCoord → ι → ℝ} {G₁ G₂ : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h₁ : HasCovJet U 0 k f₁ G₁) (h₂ : HasCovJet U 0 k f₂ G₂) :
    HasCovJet U 0 k (fun x => f₁ x + f₂ x) (fun w x => G₁ w x + G₂ w x) := by
  intro w
  induction w with
  | nil =>
    intro _
    filter_upwards [h₁ [] (Nat.zero_le k), h₂ [] (Nat.zero_le k)] with x hx1 hx2
    simp [hx1, hx2]
  | cons d w ih =>
    intro hlen
    refine ⟨fun x => G₁ w x + G₂ w x, ih (by simp at hlen; omega), ?_⟩
    obtain ⟨h1p, h1cov, h1d, h1wd, h1eq⟩ := h₁ (d :: w) hlen
    obtain ⟨h2p, h2cov, h2d, h2wd, h2eq⟩ := h₂ (d :: w) hlen
    have h1p_eq := chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl h1cov (h₁ w (by simp at hlen; omega))
    have h2p_eq := chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl h2cov (h₂ w (by simp at hlen; omega))
    refine ⟨fun x => G₁ (d :: w) x + G₂ (d :: w) x, fun i => ?_, Eventually.of_forall fun x => by simp⟩
    exact chartWeakDeriv_add hU (planeDir d)
      (chartWeakDeriv_congr_right (h1eq.symm.mono fun x hx => by simpa using congrFun hx i)
        (chartWeakDeriv_congr_left (h1p_eq.mono fun x hx => congrFun hx i) (h1wd i)))
      (chartWeakDeriv_congr_right (h2eq.symm.mono fun x hx => by simpa using congrFun hx i)
        (chartWeakDeriv_congr_left (h2p_eq.mono fun x hx => congrFun hx i) (h2wd i)))

lemma hasCovJet_mono {ι : Type} [Fintype ι] {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : V ⊆ U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) : HasCovJet V 0 k f G := by
  have hstep : ∀ (w : List (Fin 2)) (f' g' : PlaneCoord → ι → ℝ),
      chartWeakCovWord U 0 w f' g' → chartWeakCovWord V 0 w f' g' := by
    intro w; induction w with
    | nil => intro f' g' h; exact ae_restrict_of_ae_restrict_of_subset hVU h
    | cons d w ih =>
      intro f' g' ⟨h, hw, hd, hwd, heq⟩
      exact ⟨h, ih f' h hw, hd, fun i => chartWeakDeriv_mono hU hVU (planeDir d) (hwd i),
        ae_restrict_of_ae_restrict_of_subset hVU heq⟩
  exact fun w hw => hstep w f (G w) (hG w hw)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
