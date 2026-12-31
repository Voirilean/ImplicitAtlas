import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.AN.WeightedSobolev.Basic

/-! Weak-derivative Leibniz calculus for `HasCovJet`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

set_option maxHeartbeats 1200000

section WeakBasic

variable {U : Set PlaneCoord}

private lemma locallyIntegrableOn_congr_ae {f f' : PlaneCoord → ℝ}
    (h : LocallyIntegrableOn f U volume) (hf : f =ᵐ[volume.restrict U] f') :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hsi⟩ := h x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  have hle : volume.restrict (s ∩ U) ≤ volume.restrict U :=
    Measure.restrict_mono inter_subset_right le_rfl
  exact (hsi.mono_set inter_subset_left).congr_fun_ae (ae_mono hle hf)

private lemma integrableOn_mul_compact {F ψ : PlaneCoord → ℝ}
    (hF : LocallyIntegrableOn F U volume) (hψ : ContinuousOn ψ U)
    (hψU : tsupport ψ ⊆ U) (hψK : IsCompact (tsupport ψ)) :
    IntegrableOn (fun x => F x * ψ x) U volume := by
  have h1 : IntegrableOn (fun x => F x * ψ x) (tsupport ψ) volume := by
    have hFi : IntegrableOn F (tsupport ψ) volume :=
      (hF.mono_set hψU).integrableOn_isCompact hψK
    exact hFi.mul_continuousOn_of_subset (hψ.mono hψU) hψK.isClosed.measurableSet hψK Subset.rfl
  have hsupp : Function.support (fun x => F x * ψ x) ⊆ tsupport ψ :=
    (Function.support_mul_subset_right F ψ).trans (subset_tsupport ψ)
  have hint : Integrable (fun x => F x * ψ x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp h1
  exact hint.integrableOn

private lemma tsupport_fderiv_subset {φ : PlaneCoord → ℝ} (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  have : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  exact hx (by simp [this])

private lemma locallyIntegrableOn_mul_cont (hU : IsOpen U) {β F : PlaneCoord → ℝ}
    (hβ : ContinuousOn β U) (hF : LocallyIntegrableOn F U volume) :
    LocallyIntegrableOn (fun x => β x * F x) U volume := by
  intro x hx
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU x hx
  have hK : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
  have hKU : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hbr
  refine ⟨Metric.closedBall x (r / 2),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by linarith)), ?_⟩
  have hFi : IntegrableOn F (Metric.closedBall x (r / 2)) volume :=
    (hF.mono_set hKU).integrableOn_isCompact hK
  have := hFi.mul_continuousOn_of_subset (hβ.mono hKU) measurableSet_closedBall hK Subset.rfl
  simpa [mul_comm] using this

lemma chartWeakDeriv_congr {v : PlaneCoord} {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  refine ⟨locallyIntegrableOn_congr_ae h.1 hf, locallyIntegrableOn_congr_ae h.2.1 hg,
    fun φ hφ => ?_⟩
  have h1 : (fun x => f x * fderiv ℝ φ x v) =ᵐ[volume.restrict U]
      (fun x => f' x * fderiv ℝ φ x v) := hf.mono fun x hx => by simp [hx]
  have h2 : (fun x => g x * φ x) =ᵐ[volume.restrict U]
      (fun x => g' x * φ x) := hg.mono fun x hx => by simp [hx]
  rw [← integral_congr_ae h1, ← integral_congr_ae h2]
  exact h.2.2 φ hφ

lemma chartWeakDeriv_add {v : PlaneCoord} {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hsub : tsupport φ ⊆ U := hφ.2.2
  have hφc : ContinuousOn φ U := (hφ.1 0).continuous.continuousOn
  have hdφc : ContinuousOn (fun x => fderiv ℝ φ x v) U :=
    (((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn
  have hts_d : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := tsupport_fderiv_subset v
  have hK_d : IsCompact (tsupport (fun x => fderiv ℝ φ x v)) :=
    hK.of_isClosed_subset isClosed_closure hts_d
  have hi1 := integrableOn_mul_compact h₁.1 hdφc (hts_d.trans hsub) hK_d
  have hi2 := integrableOn_mul_compact h₂.1 hdφc (hts_d.trans hsub) hK_d
  have hj1 := integrableOn_mul_compact h₁.2.1 hφc hsub hK
  have hj2 := integrableOn_mul_compact h₂.2.1 hφc hsub hK
  have hL : (∫ x in U, (f₁ x + f₂ x) * fderiv ℝ φ x v) =
      (∫ x in U, f₁ x * fderiv ℝ φ x v) + (∫ x in U, f₂ x * fderiv ℝ φ x v) := by
    simp_rw [add_mul]
    exact integral_add hi1 hi2
  have hR : (∫ x in U, (g₁ x + g₂ x) * φ x) =
      (∫ x in U, g₁ x * φ x) + (∫ x in U, g₂ x * φ x) := by
    simp_rw [add_mul]
    exact integral_add hj1 hj2
  rw [hL, hR, h₁.2.2 φ hφ, h₂.2.2 φ hφ, neg_add]

lemma chartWeakDeriv_zero (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

lemma chartWeakDeriv_list_sum {v : PlaneCoord} {α : Type*} (L : List α)
    (f g : α → PlaneCoord → ℝ) (h : ∀ a ∈ L, chartWeakDeriv U v (f a) (g a)) :
    chartWeakDeriv U v (fun x => (L.map (fun a => f a x)).sum)
      (fun x => (L.map (fun a => g a x)).sum) := by
  induction L with
  | nil => simpa using chartWeakDeriv_zero v
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact chartWeakDeriv_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma chartWeakDeriv_mul_smooth (hU : IsOpen U) {d : Fin 2}
    {α f g : PlaneCoord → ℝ} (hα : ContDiffOn ℝ ∞ α U)
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun x => α x * f x)
      (fun x => fderiv ℝ α x (planeDir d) * f x + α x * g x) := by
  have hdα : ContDiffOn ℝ ∞ (fun x => fderiv ℝ α x (planeDir d)) U :=
    ((hα.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  have hα_loc : LocallyIntegrableOn (fun x => α x * f x) U volume :=
    locallyIntegrableOn_mul_cont hU hα.continuousOn hfg.1
  have hg_loc : LocallyIntegrableOn
      (fun x => fderiv ℝ α x (planeDir d) * f x + α x * g x) U volume :=
    (locallyIntegrableOn_mul_cont hU hdα.continuousOn hfg.1).add
      (locallyIntegrableOn_mul_cont hU hα.continuousOn hfg.2.1)
  refine ⟨hα_loc, hg_loc, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => α x * φ x
  have hts_ψ : tsupport ψ ⊆ tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ (Function.support_mul_subset_right α φ hx))
      isClosed_closure
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => ?_, hφ.2.1.of_isClosed_subset isClosed_closure hts_ψ, hts_ψ.trans hφ.2.2⟩
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hα.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)).mul ((hφ.1 m).contDiffAt)
    · have hx' : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
        simp [ψ, image_eq_zero_of_nmem_tsupport hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hprod : ∀ x ∈ U, fderiv ℝ ψ x (planeDir d) =
      fderiv ℝ α x (planeDir d) * φ x + α x * fderiv ℝ φ x (planeDir d) := by
    intro x hx
    have ha : DifferentiableAt ℝ α x :=
      (hα.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hp : DifferentiableAt ℝ φ x := (hφ.1 1).differentiable le_rfl x
    have hfd := ha.hasFDerivAt.mul hp.hasFDerivAt
    change fderiv ℝ (fun y => α y * φ y) x (planeDir d) = _
    rw [hfd.fderiv]
    simp [mul_comm, add_comm]
  have h1 := hfg.2.2 ψ hψ_test
  have hK := hφ.2.1
  have hsub := hφ.2.2
  have hts_d : tsupport (fun x => fderiv ℝ φ x (planeDir d)) ⊆ tsupport φ :=
    tsupport_fderiv_subset (planeDir d)
  have hts_a1 : tsupport (fun x => fderiv ℝ α x (planeDir d) * φ x) ⊆ tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ (Function.support_mul_subset_right _ _ hx))
      isClosed_closure
  have hts_a2 : tsupport (fun x => α x * fderiv ℝ φ x (planeDir d)) ⊆ tsupport φ :=
    closure_minimal (fun x hx => hts_d (subset_tsupport _ (Function.support_mul_subset_right _ _ hx)))
      isClosed_closure
  have hi_a1 : IntegrableOn (fun x => f x * (fderiv ℝ α x (planeDir d) * φ x)) U volume :=
    integrableOn_mul_compact hfg.1 (hdα.continuousOn.mul (hφ.1 0).continuous.continuousOn)
      (hts_a1.trans hsub) (hK.of_isClosed_subset isClosed_closure hts_a1)
  have hi_a2 : IntegrableOn (fun x => f x * (α x * fderiv ℝ φ x (planeDir d))) U volume :=
    integrableOn_mul_compact hfg.1 (hα.continuousOn.mul
      (((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn)
      (hts_a2.trans hsub) (hK.of_isClosed_subset isClosed_closure hts_a2)
  have hj_a2 : IntegrableOn (fun x => g x * (α x * φ x)) U volume :=
    integrableOn_mul_compact hfg.2.1 (hα.continuousOn.mul (hφ.1 0).continuous.continuousOn)
      (hts_ψ.trans hsub) (hK.of_isClosed_subset isClosed_closure hts_ψ)
  have hLHS : (∫ x in U, f x * fderiv ℝ ψ x (planeDir d)) =
      (∫ x in U, f x * (fderiv ℝ α x (planeDir d) * φ x)) +
      (∫ x in U, f x * (α x * fderiv ℝ φ x (planeDir d))) := by
    have heq : EqOn (fun x => f x * fderiv ℝ ψ x (planeDir d))
        (fun x => f x * (fderiv ℝ α x (planeDir d) * φ x) +
          f x * (α x * fderiv ℝ φ x (planeDir d))) U := fun x hx => by
      dsimp only
      rw [hprod x hx, mul_add]
    rw [setIntegral_congr_fun hU.measurableSet heq, integral_add hi_a1 hi_a2]
  have hRHS : (∫ x in U, (fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x) =
      (∫ x in U, f x * (fderiv ℝ α x (planeDir d) * φ x)) +
      (∫ x in U, g x * (α x * φ x)) := by
    have heq : EqOn (fun x => (fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x)
        (fun x => f x * (fderiv ℝ α x (planeDir d) * φ x) + g x * (α x * φ x)) U := fun x _ => by
      ring
    rw [setIntegral_congr_fun hU.measurableSet heq, integral_add hi_a1 hj_a2]
  have hT : (∫ x in U, (α x * f x) * fderiv ℝ φ x (planeDir d)) =
      ∫ x in U, f x * (α x * fderiv ℝ φ x (planeDir d)) :=
    setIntegral_congr_fun hU.measurableSet (fun x _ => by ring)
  rw [hT, hRHS]
  have h1' : (∫ x in U, f x * (fderiv ℝ α x (planeDir d) * φ x)) +
      (∫ x in U, f x * (α x * fderiv ℝ φ x (planeDir d))) = -(∫ x in U, g x * (α x * φ x)) := by
    rw [← hLHS]; exact h1
  linarith

end WeakBasic

section CovJetZero

variable {ι : Type*} [Fintype ι] {U : Set PlaneCoord}

lemma chartWeakCovDeriv_zero_iff {d : Fin 2} {f g : PlaneCoord → ι → ℝ} :
    chartWeakCovDeriv U 0 d f g ↔ chartWeakDerivVec U (planeDir d) f g := by
  constructor
  · rintro ⟨h, hh, hgh⟩ i
    have hgi : (fun x => h x i) =ᵐ[volume.restrict U] (fun x => g x i) :=
      hgh.mono fun x hx => by simpa using (congrFun hx i).symm
    exact chartWeakDeriv_congr EventuallyEq.rfl hgi (hh i)
  · intro h
    refine ⟨g, h, Filter.Eventually.of_forall fun x => ?_⟩
    ext i; simp

lemma chartWeakCovWord_zero_unique (hU : IsOpen U) :
    ∀ (w : List (Fin 2)) {f g₁ g₂ : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f g₁ → chartWeakCovWord U 0 w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | d :: w, _, g₁, g₂, ⟨k₁, hk₁, hd₁⟩, ⟨k₂, hk₂, hd₂⟩ => by
    have hk : k₁ =ᵐ[volume.restrict U] k₂ := chartWeakCovWord_zero_unique hU w hk₁ hk₂
    rw [chartWeakCovDeriv_zero_iff] at hd₁ hd₂
    have hcomp : ∀ i, (fun x => g₁ x i) =ᵐ[volume.restrict U] (fun x => g₂ x i) := fun i => by
      have hd₁' := chartWeakDeriv_congr (hk.mono fun x hx => congrFun hx i) EventuallyEq.rfl (hd₁ i)
      exact hd₁'.ae_unique hU (hd₂ i)
    have hall : ∀ᵐ x ∂(volume.restrict U), ∀ i, g₁ x i = g₂ x i :=
      ae_all_iff.mpr hcomp
    exact hall.mono fun x hx => funext hx

lemma hasCovJet_step (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} (hJ : HasCovJet U 0 k f J)
    {d : Fin 2} {w : List (Fin 2)} (hw : w.length + 1 ≤ k) :
    chartWeakDerivVec U (planeDir d) (J w) (J (d :: w)) := by
  have hdw : (d :: w).length ≤ k := by simpa using hw
  obtain ⟨h, hh, hd⟩ := hJ (d :: w) hdw
  have heq : h =ᵐ[volume.restrict U] J w :=
    chartWeakCovWord_zero_unique hU w hh (hJ w (by omega))
  rw [chartWeakCovDeriv_zero_iff] at hd
  intro i
  exact chartWeakDeriv_congr (heq.mono fun x hx => congrFun hx i) EventuallyEq.rfl (hd i)

/-- Iterated directional derivative of a smooth scalar function along a word `w`. -/
def iterDir : List (Fin 2) → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], α => α
  | d :: w, α => fun x => fderiv ℝ (iterDir w α) x (planeDir d)

lemma iterDir_contDiffOn (hU : IsOpen U) {α : PlaneCoord → ℝ} (hα : ContDiffOn ℝ ∞ α U) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (iterDir w α) U
  | [] => hα
  | d :: w => ((iterDir_contDiffOn hU hα w).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Pairs `(u, v)` in the Leibniz expansion of `D^w (α · f)`. -/
def leibnizTerms : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | d :: w =>
      (leibnizTerms w).map (fun p => (d :: p.1, p.2)) ++
      (leibnizTerms w).map (fun p => (p.1, d :: p.2))

lemma leibnizTerms_length : ∀ w : List (Fin 2), (leibnizTerms w).length = 2 ^ w.length
  | [] => rfl
  | d :: w => by
    simp only [leibnizTerms, List.length_append, List.length_map, List.length_cons,
      leibnizTerms_length w]
    ring

lemma leibnizTerms_mem_length : ∀ {w u v : List (Fin 2)},
    (u, v) ∈ leibnizTerms w → u.length + v.length = w.length
  | [], u, v, h => by simp [leibnizTerms] at h; simp [h]
  | d :: w, u, v, h => by
    simp only [leibnizTerms, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨u', v'⟩, hm, heq⟩ | ⟨⟨u', v'⟩, hm, heq⟩
    · injection heq with hu hv; subst hu; subst hv
      have := leibnizTerms_mem_length hm; simp; omega
    · injection heq with hu hv; subst hu; subst hv
      have := leibnizTerms_mem_length hm; simp; omega

/-- Leibniz jet for `α · f` given a `HasCovJet` `J` for `f`. -/
def leibnizJet (α : PlaneCoord → ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (x : PlaneCoord) (i : ι) : ℝ :=
  ((leibnizTerms w).map (fun p => iterDir p.1 α x * J p.2 x i)).sum

lemma hasCovJet_mul_smooth (hU : IsOpen U) {k : ℕ} {α : PlaneCoord → ℝ}
    (hα : ContDiffOn ℝ ∞ α U) {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} (hJ : HasCovJet U 0 k f J) :
    HasCovJet U 0 k (fun x i => α x * f x i) (leibnizJet α J) := by
  intro w hw
  induction w with
  | nil =>
    have h0 := hJ [] (Nat.zero_le k)
    exact h0.mono fun x hx => funext fun i => by
      simp [leibnizJet, leibnizTerms, iterDir, congrFun hx i]
  | cons d w ih =>
    refine ⟨leibnizJet α J w, ih (by simp at hw; omega), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro i
    have hterm : ∀ p ∈ leibnizTerms w,
        chartWeakDeriv U (planeDir d)
          (fun x => iterDir p.1 α x * J p.2 x i)
          (fun x => iterDir (d :: p.1) α x * J p.2 x i + iterDir p.1 α x * J (d :: p.2) x i) := by
      intro p hp
      have hlen := leibnizTerms_mem_length hp
      have hstep := hasCovJet_step hU hJ (d := d) (w := p.2) (by simp at hw; omega) i
      exact chartWeakDeriv_mul_smooth hU (iterDir_contDiffOn hU hα p.1) hstep
    have hsum := chartWeakDeriv_list_sum (leibnizTerms w)
      (fun p x => iterDir p.1 α x * J p.2 x i)
      (fun p x => iterDir (d :: p.1) α x * J p.2 x i + iterDir p.1 α x * J (d :: p.2) x i) hterm
    refine chartWeakDeriv_congr EventuallyEq.rfl (Filter.Eventually.of_forall fun x => ?_) hsum
    simp only [leibnizJet, leibnizTerms, List.map_append, List.sum_append, List.map_map]
    clear hterm hsum ih hw
    induction (leibnizTerms w) with
    | nil => simp
    | cons a l ihl =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ihl ⊢
      linarith

end CovJetZero

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
