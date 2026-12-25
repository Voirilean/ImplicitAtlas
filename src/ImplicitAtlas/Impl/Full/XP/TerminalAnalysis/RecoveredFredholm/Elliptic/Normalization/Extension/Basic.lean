import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Compat.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic

/-!
# The bounded extension of `∇^{0,1}` between Banach realizations

A Sobolev section of order `k ≥ 6` has a `C¹` representative on every chart. Applying the local
operators to it gives a compatible family; its order `k - 1` norms are bounded through the shifted
weak jets and the matrix multiplier estimate, and it satisfies the weak equations.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

open ImplicitAtlas.Full.EL
open MeasureTheory Filter Matrix
open scoped ENNReal Topology

section Weak

variable {U : Set PlaneCoord} {v : PlaneCoord}

theorem extLocInt_congr {E : Type*} [NormedAddCommGroup E] {f g : PlaneCoord → E}
    (h : LocallyIntegrableOn f U volume) (hfg : f =ᵐ[volume.restrict U] g) :
    LocallyIntegrableOn g U volume := by
  intro x hx
  obtain ⟨t, ht, hi⟩ := h x hx
  refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, ?_⟩
  exact Integrable.congr (hi.mono_set Set.inter_subset_left)
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hfg)

theorem extIntegrable_mul {f ψ : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f U volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    IntegrableOn (fun x => f x * ψ x) U volume := by
  have h1 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) volume :=
    (hf.integrableOn_compact_subset hs hc).mul_continuousOn hψ.continuousOn hc
  have h2 : Integrable (fun x => f x * ψ x) volume :=
    h1.integrable_of_forall_not_mem_eq_zero fun x hx => by
      rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]
  exact h2.integrableOn

theorem extSetIntegral {g ψ : PlaneCoord → ℝ} (hs : tsupport ψ ⊆ U) :
    ∫ x in U, g x * ψ x = ∫ x, g x * ψ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_nmem_tsupport fun h => hx (hs h), mul_zero]

theorem extTest_fderiv {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) (w : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x w) := by
  refine ⟨fun m => ?_, ?_, ?_⟩
  · exact ((hφ.1 (m + 1)).fderiv_right (by norm_cast)).clm_apply contDiff_const
  · exact (hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L w) (by simp)
  · refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hφ.2.2
    refine support_fderiv_subset ℝ ?_
    intro h
    exact hx (by simp [h])

theorem extUnique_of_pairing (hU : IsOpen U) {g g' : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) (hg' : LocallyIntegrableOn g' U volume)
    (h : ∀ φ, IsChartTestFunction U φ → ∫ x in U, g x * φ x = ∫ x in U, g' x * φ x) :
    g =ᵐ[volume.restrict U] g' := by
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => g x - g' x) (hg.sub hg') fun φ hφ hc hs => by
      have hm : IsChartTestFunction U φ :=
        ⟨fun m => hφ.of_le (by exact_mod_cast le_top), hc, hs⟩
      have h1 := extIntegrable_mul hg hφ.continuous hc hs
      have h2 := extIntegrable_mul hg' hφ.continuous hc hs
      have e : ∫ x, φ x • (g x - g' x) = ∫ x in U, (g x * φ x - g' x * φ x) := by
        have e1 : (fun x => φ x • (g x - g' x)) = fun x => (g x - g' x) * φ x := by
          funext x
          rw [smul_eq_mul, mul_comm]
        rw [e1, ← extSetIntegral hs]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact sub_mul _ _ _
      rw [e, integral_sub h1 h2, h φ hm, sub_self]
  refine (ae_restrict_iff' hU.measurableSet).mpr ?_
  filter_upwards [hz] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

theorem extWd_congr {f f' g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g)
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g') :
    chartWeakDeriv U v f' g' := by
  refine ⟨extLocInt_congr h.1 hf, extLocInt_congr h.2.1 hg, fun φ hφ => ?_⟩
  have e1 : ∫ x in U, f' x * fderiv ℝ φ x v = ∫ x in U, f x * fderiv ℝ φ x v :=
    integral_congr_ae (by filter_upwards [hf] with x hx using by rw [hx])
  have e2 : ∫ x in U, g' x * φ x = ∫ x in U, g x * φ x :=
    integral_congr_ae (by filter_upwards [hg] with x hx using by rw [hx])
  rw [e1, e2]
  exact h.2.2 φ hφ

theorem extWd_unique (hU : IsOpen U) {f g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g)
    (h' : chartWeakDeriv U v f g') : g =ᵐ[volume.restrict U] g' :=
  extUnique_of_pairing hU h.2.1 h'.2.1 fun φ hφ =>
    neg_injective ((h.2.2 φ hφ).symm.trans (h'.2.2 φ hφ))

theorem extWord_congr_right {w : List PlaneCoord} {f g g' : PlaneCoord → ℝ}
    (h : chartWeakDerivWord U w f g) (hg : g =ᵐ[volume.restrict U] g') :
    chartWeakDerivWord U w f g' := by
  cases w with
  | nil => exact EventuallyEq.trans h hg
  | cons v w =>
    obtain ⟨m, h1, h2⟩ := h
    exact ⟨m, h1, extWd_congr h2 (EventuallyEq.refl _ _) hg⟩

theorem extWord_append (u w : List PlaneCoord) (f g : PlaneCoord → ℝ) :
    chartWeakDerivWord U (u ++ w) f g ↔
      ∃ h, chartWeakDerivWord U w f h ∧ chartWeakDerivWord U u h g := by
  induction u generalizing g with
  | nil =>
    constructor
    · intro h
      exact ⟨g, h, EventuallyEq.refl _ _⟩
    · rintro ⟨m, h1, h2⟩
      exact extWord_congr_right h1 h2
  | cons v u ih =>
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨n, h3, h4⟩ := (ih m).mp h1
      exact ⟨n, h3, m, h4, h2⟩
    · rintro ⟨n, h3, m, h4, h2⟩
      exact ⟨m, (ih m).mpr ⟨n, h3, h4⟩, h2⟩

theorem extWord_unique (hU : IsOpen U) (w : List PlaneCoord) (f : PlaneCoord → ℝ) :
    ∀ g g' : PlaneCoord → ℝ, chartWeakDerivWord U w f g → chartWeakDerivWord U w f g' →
      g =ᵐ[volume.restrict U] g' := by
  induction w with
  | nil => exact fun g g' h h' => (EventuallyEq.symm h).trans h'
  | cons v w ih =>
    rintro g g' ⟨m, h1, h2⟩ ⟨m', h1', h2'⟩
    exact extWd_unique hU (extWd_congr h2 (ih m m' h1 h1') (EventuallyEq.refl _ _)) h2'

/-- Weak derivatives commute. -/
theorem extWd_comm {a b : PlaneCoord} {p q p' q' : PlaneCoord → ℝ}
    (h0 : chartWeakDeriv U a p q) (h1 : chartWeakDeriv U b p p')
    (h2 : chartWeakDeriv U a p' q') : chartWeakDeriv U b q q' := by
  refine ⟨h0.2.1, h2.2.1, fun φ hφ => ?_⟩
  have A := h0.2.2 _ (extTest_fderiv hφ b)
  have B := h1.2.2 _ (extTest_fderiv hφ a)
  have C := h2.2.2 φ hφ
  have sym : (fun x => p x * fderiv ℝ (fun y => fderiv ℝ φ y b) x a) =
      fun x => p x * fderiv ℝ (fun y => fderiv ℝ φ y a) x b := by
    funext x
    have h2φ : ContDiff ℝ 2 φ := hφ.1 2
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((h2φ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl) x
    have e : ∀ u w : PlaneCoord, fderiv ℝ (fun y => fderiv ℝ φ y u) x w =
        fderiv ℝ (fderiv ℝ φ) x w u := by
      intro u w
      rw [fderiv_clm_apply hd (differentiableAt_const u)]
      simp
    have hs : fderiv ℝ (fderiv ℝ φ) x a b = fderiv ℝ (fderiv ℝ φ) x b a :=
      second_derivative_symmetric (f := φ) (f' := fderiv ℝ φ)
        (fun y => ((h2φ.differentiable (by norm_num)) y).hasFDerivAt) hd.hasFDerivAt a b
    rw [e, e, hs]
  rw [sym, B] at A
  linarith

/-- A classical derivative of a `C¹` function is its weak derivative. -/
theorem extClassical_weak (hU : IsOpen U) {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    chartWeakDeriv U v f (fun x => fderiv ℝ f x v) := by
  have hfc : LocallyIntegrableOn f U volume := hf.continuousOn.locallyIntegrableOn hU.measurableSet
  have hdc : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdl : LocallyIntegrableOn (fun x => fderiv ℝ f x v) U volume :=
    hdc.locallyIntegrableOn hU.measurableSet
  refine ⟨hfc, hdl, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφ := extTest_fderiv hφ v
  let h : PlaneCoord → ℝ := fun x => f x * φ x
  have hout : ∀ x ∉ tsupport φ, h =ᶠ[𝓝 x] 0 := by
    intro x hx
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    simp [h, image_eq_zero_of_nmem_tsupport hy]
  have hh : ContDiff ℝ 1 h := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact (hf.contDiffAt (hU.mem_nhds (hφ.2.2 hx))).mul hφ1.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hout x hx)
  have hd : ∀ x, fderiv ℝ h x v =
      fderiv ℝ f x v * φ x + f x * fderiv ℝ φ x v := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have h1 : DifferentiableAt ℝ f x :=
        (hf.contDiffAt (hU.mem_nhds (hφ.2.2 hx))).differentiableAt le_rfl
      have h2 : DifferentiableAt ℝ φ x := (hφ1.differentiable le_rfl) x
      have e : fderiv ℝ h x = f x • fderiv ℝ φ x + φ x • fderiv ℝ f x := fderiv_mul h1 h2
      rw [e]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        smul_eq_mul]
      ring
    · have h1 : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_nmem_tsupport fun hc => hx (tsupport_fderiv_subset ℝ hc)
      rw [(hout x hx).fderiv_eq, image_eq_zero_of_nmem_tsupport hx, h1]
      show (fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) x) v = _
      rw [fderiv_const_apply]
      simp
  have i1 : IntegrableOn (fun x => fderiv ℝ f x v * φ x) U volume :=
    extIntegrable_mul hdl hφ1.continuous hφ.2.1 hφ.2.2
  have i2 : IntegrableOn (fun x => f x * fderiv ℝ φ x v) U volume :=
    extIntegrable_mul hfc (hdφ.1 0).continuous hdφ.2.1 hdφ.2.2
  have hz : ∫ x, fderiv ℝ h x v = 0 := by
    have hc : HasCompactSupport h := hφ.2.1.mul_left
    have hcd : Continuous fun x => fderiv ℝ h x v :=
      (hh.continuous_fderiv le_rfl).clm_apply continuous_const
    have I1 : Integrable (fun x => fderiv ℝ h x v * (1 : ℝ)) volume := by
      simp only [mul_one]
      exact hcd.integrable_of_hasCompactSupport
        ((hc.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) (by simp))
    have I3 : Integrable (fun x => h x * (1 : ℝ)) volume := by
      simp only [mul_one]
      exact hh.continuous.integrable_of_hasCompactSupport hc
    have I2 : Integrable (fun x => h x * fderiv ℝ (fun _ : PlaneCoord => (1 : ℝ)) x v)
        volume := by
      simp
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := h) (g := fun _ => (1 : ℝ)) I1 I2 I3 (hh.differentiable le_rfl)
      (differentiable_const _)
    simpa using key.symm
  have hz' : ∫ x in U, fderiv ℝ h x v = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hz]
    intro x hx
    have hxs : x ∉ tsupport φ := fun h' => hx (hφ.2.2 h')
    rw [(hout x hxs).fderiv_eq]
    show (fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) x) v = 0
    rw [fderiv_const_apply]
    rfl
  have e : ∫ x in U, fderiv ℝ h x v =
      (∫ x in U, fderiv ℝ f x v * φ x) + ∫ x in U, f x * fderiv ℝ φ x v := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall hd)
  linarith

end Weak

section Jets

variable {U : Set PlaneCoord}

theorem extMem_idx {k : ℕ} {m : ℕ × ℕ} : m ∈ chartMultiIndices k ↔ m.1 + m.2 ≤ k := by
  unfold chartMultiIndices
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

/-- The unit multi-index of a coordinate direction. -/
def extUnit (d : Fin 2) : ℕ × ℕ := if d = 0 then (1, 0) else (0, 1)

theorem extShift_jet (hU : IsOpen U) {n : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U (n + 1) 2 f G) (d : Fin 2) :
    HasChartWeakJet U n 2 (G (extUnit d)) (fun ab => G (ab + extUnit d)) := by
  have word : ∀ a b : ℕ, a + b ≤ n + 1 → chartWeakDerivWord U
      (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f (G (a, b)) :=
    fun a b h => (hG (a, b) (extMem_idx.mpr h)).1
  have L2 : ∀ a b : ℕ, a + b ≤ n + 1 → Memℒp (G (a, b)) 2 (volume.restrict U) :=
    fun a b h => (hG (a, b) (extMem_idx.mpr h)).2
  intro ab hab
  obtain ⟨a, b⟩ := ab
  have h : a + b ≤ n := extMem_idx.mp hab
  unfold chartWeakDerivMulti chartDirectionWord
  fin_cases d
  · show chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
      (G (1, 0)) (G (a + 1, b)) ∧ Memℒp (G (a + 1, b)) 2 (volume.restrict U)
    refine ⟨?_, L2 _ _ (by omega)⟩
    have hP : ∀ b, b ≤ n + 1 → chartWeakDerivWord U (List.replicate b (planeDir 1)) f
        (G (0, b)) := fun b hb => by simpa using word 0 b (by omega)
    have hPQ : ∀ b, b ≤ n → chartWeakDeriv U (planeDir 0) (G (0, b)) (G (1, b)) := by
      intro b hb
      have h1 : chartWeakDerivWord U (planeDir 0 :: List.replicate b (planeDir 1)) f
          (G (1, b)) := word 1 b (by omega)
      obtain ⟨m, hm, hd⟩ := h1
      exact extWd_congr hd (extWord_unique hU _ f _ _ hm (hP b (by omega)))
        (EventuallyEq.refl _ _)
    have hPP : ∀ b, b ≤ n → chartWeakDeriv U (planeDir 1) (G (0, b)) (G (0, b + 1)) := by
      intro b hb
      have h1 := hP (b + 1) (by omega)
      rw [List.replicate_succ] at h1
      obtain ⟨m, hm, hd⟩ := h1
      exact extWd_congr hd (extWord_unique hU _ f _ _ hm (hP b (by omega)))
        (EventuallyEq.refl _ _)
    have hQ : ∀ b, b ≤ n → chartWeakDerivWord U (List.replicate b (planeDir 1)) (G (1, 0))
        (G (1, b)) := by
      intro b
      induction b with
      | zero => exact fun _ => EventuallyEq.refl _ _
      | succ b ih =>
        intro hb
        rw [List.replicate_succ]
        exact ⟨G (1, b), ih (by omega),
          extWd_comm (hPQ b (by omega)) (hPP b (by omega)) (hPQ (b + 1) hb)⟩
    have h1 := word (a + 1) b (by omega)
    rw [List.replicate_succ', List.append_assoc] at h1
    obtain ⟨m, hm, hd⟩ := (extWord_append _ _ _ _).mp h1
    have hm' : m =ᵐ[volume.restrict U] G (1, b) :=
      extWord_unique hU _ f _ _ hm (word 1 b (by omega))
    exact (extWord_append _ _ _ _).mpr
      ⟨G (1, b), hQ b (by omega), (chartWeakDerivWord_congr U _ hm' _).mp hd⟩
  · show chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
      (G (0, 1)) (G (a, b + 1)) ∧ Memℒp (G (a, b + 1)) 2 (volume.restrict U)
    refine ⟨?_, L2 _ _ (by omega)⟩
    have h1 := word a (b + 1) (by omega)
    rw [List.replicate_succ', ← List.append_assoc] at h1
    obtain ⟨m, hm, hd⟩ := (extWord_append _ _ _ _).mp h1
    have h01 : chartWeakDerivWord U [planeDir 1] f (G (0, 1)) := by
      simpa using word 0 1 (by omega)
    have hm' : m =ᵐ[volume.restrict U] G (0, 1) := extWord_unique hU _ f _ _ hm h01
    exact (chartWeakDerivWord_congr U _ hm' _).mp hd

theorem extNorm_le {n : ℕ} {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U (n + 1) 2 f)
    (e : ℕ × ℕ) (he : e.1 + e.2 ≤ 1)
    (hg : ∀ G, HasChartWeakJet U (n + 1) 2 f G → HasChartWeakJet U n 2 g (fun ab => G (ab + e))) :
    chartSobolevNorm U n 2 g ≤ chartSobolevNorm U (n + 1) 2 f := by
  have hsum : ∀ G : ℕ × ℕ → PlaneCoord → ℝ,
      chartJetNormPow U n 2 (fun ab => G (ab + e)) ≤ chartJetNormPow U (n + 1) 2 G := by
    intro G
    unfold chartJetNormPow
    rw [← Finset.sum_image (f := fun ab => ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
      (g := fun ab => ab + e) (s := chartMultiIndices n)
      (fun x _ y _ h => add_right_cancel h)]
    refine Finset.sum_le_sum_of_subset fun m hm => ?_
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hm
    have h := extMem_idx.mp hab
    exact extMem_idx.mpr (by
      simp only [Prod.fst_add, Prod.snd_add]
      omega)
  have hpow : chartSobolevNormPow U n 2 g ≤ chartSobolevNormPow U (n + 1) 2 f :=
    le_iInf₂ fun G hG => (iInf₂_le _ (hg G hG)).trans (hsum G)
  have hfin : chartSobolevNormPow U (n + 1) 2 f ≠ ⊤ := by
    obtain ⟨G, hG⟩ := hf
    refine ne_top_of_le_ne_top ?_ (iInf₂_le G hG)
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.mpr fun ab hab => ?_).ne
    exact lintegral_rpow_nnnorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.two_ne_top
      (hG ab hab).2.2
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) ?_
  exact ENNReal.rpow_le_rpow hpow (by norm_num)

end Jets

section Sections

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

theorem extChange_back (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    B.S.change b a (B.S.change a b y) = y ∧ B.S.change a b y ∈ B.S.overlap b a ∧
      (B.S.chart b).symm (B.S.change a b y) = (B.S.chart a).symm y := by
  unfold ChartSystem.overlap at hy ⊢
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  have h3 : (B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y)) = (B.S.chart a).symm y :=
    (B.S.chart b).left_inv h2
  refine ⟨?_, ⟨(B.S.chart b).map_source h2, ?_⟩, h3⟩
  · show B.S.chart a ((B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y))) = y
    rw [h3, (B.S.chart a).right_inv h1]
  · show (B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y)) ∈ (B.S.chart a).source
    rw [h3]
    exact (B.S.chart a).map_target h1

theorem extAe_change (a b : A) {S V : Set PlaneCoord} (hV : V ⊆ B.S.overlap a b)
    (hS : MeasurableSet S) (hVm : MeasurableSet V) (hm : Set.MapsTo (B.S.change a b) V S)
    {p : PlaneCoord → Prop} (h : ∀ᵐ w ∂volume.restrict S, p w) :
    ∀ᵐ y ∂volume.restrict V, p (B.S.change a b y) := by
  rw [ae_restrict_iff' hS, ae_iff] at h
  have hsub : {w | ¬(w ∈ S → p w)} ∩ B.S.overlap b a ⊆ B.S.overlap b a := Set.inter_subset_right
  have himg : volume (B.S.change b a '' ({w | ¬(w ∈ S → p w)} ∩ B.S.overlap b a)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (((B.smoothAtlas 1 b a).differentiableOn le_rfl).mono hsub)
      (measure_mono_null Set.inter_subset_left h)
  rw [ae_restrict_iff' hVm, ae_iff]
  refine measure_mono_null (fun y hy => ?_) himg
  obtain ⟨hyV, hnp⟩ := Classical.not_imp.mp hy
  have hb := extChange_back B a b (hV hyV)
  exact ⟨B.S.change a b y, ⟨fun hc => hnp (hc (hm hyV)), hb.2.1⟩, hb.1⟩

theorem extRepresentative (k : ℕ) (hk : 6 ≤ k) (s : SectionFamily A ι)
    (hs : s ∈ sobolevSections B.S B.T k 2) :
    ∃ r : SectionFamily A ι, (∀ a, ContDiffOn ℝ 1 (r a) (B.S.chart a).target) ∧
      ∀ a, s a =ᵐ[volume.restrict (B.S.chart a).target] r a := by
  classical
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hk' : ChartSobolevPointwiseCondition k 1 2 := by
    unfold ChartSobolevPointwiseCondition
    have h6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Nat.cast_one, ENNReal.toReal_ofNat]
    linarith
  have hF : ∀ b, ∃ F : PlaneCoord → ι → ℝ, ContDiffOn ℝ 1 F (B.S.core b) ∧
      s b =ᵐ[volume.restrict (B.S.core b)] F := by
    intro b
    have h : ∀ i, HasChartCkRepresentative (B.S.core b) 1 (fun x => s b x i) := fun i =>
      Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
        (B.S.core b) (B.S.isOpen_core b) k 1 2 hp hk' _ (hs.2 b i)
    choose F hF1 hF2 using h
    refine ⟨fun x i => F i x, contDiffOn_pi.mpr hF1, ?_⟩
    have h2 : ∀ᵐ x ∂volume.restrict (B.S.core b), ∀ i, s b x i = F i x :=
      ae_all_iff.mpr hF2
    filter_upwards [h2] with x hx
    exact funext hx
  choose F hF1 hF2 using hF
  let V : A → A → Set PlaneCoord := fun a b => B.S.overlap a b ∩ B.S.change a b ⁻¹' B.S.core b
  have hVo : ∀ a b, IsOpen (V a b) := fun a b =>
    (B.smoothAtlas 0 a b).continuousOn.isOpen_inter_preimage (B.hasOpenOverlaps a b)
      (B.S.isOpen_core b)
  have hcov : ∀ a, (B.S.chart a).target ⊆ ⋃ b, V a b := by
    intro a y hy
    obtain ⟨b, hb, hc⟩ := B.S.core_cover ((B.S.chart a).symm y)
    refine Set.mem_iUnion.mpr ⟨b, ?_, hc⟩
    unfold ChartSystem.overlap
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hy, hb⟩
  have htar : ∀ a b, V a b ⊆ (B.S.chart a).target := by
    intro a b y hy
    have h := hy.1
    unfold ChartSystem.overlap at h
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at h
    exact h.1
  let Q : A → A → PlaneCoord → ι → ℝ := fun a b w =>
    (B.T.trans b a ((B.S.chart b).symm w)) *ᵥ F b w
  let P : A → A → PlaneCoord → ι → ℝ := fun a b y => Q a b (B.S.change a b y)
  have hP1 : ∀ a b, ContDiffOn ℝ 1 (P a b) (V a b) := by
    intro a b
    have hQ : ContDiffOn ℝ 1 (Q a b) (B.S.overlap b a ∩ B.S.core b) := by
      refine contDiffOn_pi.mpr fun i => ?_
      have e : (fun w => Q a b w i) =
          fun w => ∑ j, B.T.trans b a ((B.S.chart b).symm w) i j * F b w j := rfl
      rw [e]
      exact ContDiffOn.sum fun j _ =>
        ((contDiffOn_pi.mp (contDiffOn_pi.mp (B.smoothT 1 b a) i) j).mono
          Set.inter_subset_left).mul ((contDiffOn_pi.mp (hF1 b) j).mono Set.inter_subset_right)
    exact hQ.comp ((B.smoothAtlas 1 a b).mono Set.inter_subset_left)
      fun y hy => ⟨(extChange_back B a b hy.1).2.1, hy.2⟩
  have hPs : ∀ a b, s a =ᵐ[volume.restrict (V a b)] P a b := by
    intro a b
    have h1 : ∀ᵐ w ∂volume.restrict (B.S.overlap b a ∩ B.S.core b),
        s a (B.S.change b a w) = Q a b w := by
      have c : ∀ᵐ w ∂volume.restrict (B.S.overlap b a),
          s a (B.S.change b a w) = (B.T.trans b a ((B.S.chart b).symm w)) *ᵥ (s b w) := hs.1 b a
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left c,
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hF2 b)] with w h1 h2
      rw [h1, h2]
    have h2 := extAe_change B a b (V := V a b) Set.inter_subset_left
      ((B.hasOpenOverlaps b a).measurableSet.inter (B.S.isOpen_core b).measurableSet)
      (hVo a b).measurableSet (fun y hy => ⟨(extChange_back B a b hy.1).2.1, hy.2⟩) h1
    filter_upwards [h2, ae_restrict_mem (hVo a b).measurableSet] with y h hy
    rw [(extChange_back B a b hy.1).1] at h
    exact h
  have hglue : ∀ a b c, Set.EqOn (P a b) (P a c) (V a b ∩ V a c) := by
    intro a b c
    have h : P a b =ᵐ[volume.restrict (V a b ∩ V a c)] P a c := by
      have h1 : ∀ᵐ y ∂volume.restrict (V a b ∩ V a c), s a y = P a b y :=
        ae_restrict_of_ae_restrict_of_subset (t := V a b) Set.inter_subset_left (hPs a b)
      have h2 : ∀ᵐ y ∂volume.restrict (V a b ∩ V a c), s a y = P a c y :=
        ae_restrict_of_ae_restrict_of_subset (t := V a c) Set.inter_subset_right (hPs a c)
      filter_upwards [h1, h2] with y e1 e2
      rw [← e1, ← e2]
    exact Measure.eqOn_open_of_ae_eq h ((hVo a b).inter (hVo a c))
      ((hP1 a b).continuousOn.mono Set.inter_subset_left)
      ((hP1 a c).continuousOn.mono Set.inter_subset_right)
  let r : SectionFamily A ι := fun a y => if h : ∃ b, y ∈ V a b then P a h.choose y else 0
  have hr : ∀ a b, Set.EqOn (r a) (P a b) (V a b) := by
    intro a b y hy
    have h : ∃ b, y ∈ V a b := ⟨b, hy⟩
    show (if h : ∃ b, y ∈ V a b then P a h.choose y else 0) = P a b y
    rw [dif_pos h]
    exact hglue a _ _ ⟨h.choose_spec, hy⟩
  refine ⟨r, fun a y hy => ?_, fun a => ?_⟩
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hcov a hy)
    exact (((hP1 a b).contDiffAt ((hVo a b).mem_nhds hb)).congr_of_eventuallyEq
      ((hr a b).eventuallyEq_of_mem ((hVo a b).mem_nhds hb))).contDiffWithinAt
  · have h : ∀ b, s a =ᵐ[volume.restrict (V a b)] r a := by
      intro b
      refine (hPs a b).trans ?_
      filter_upwards [ae_restrict_mem (hVo a b).measurableSet] with y hy
      exact (hr a b hy).symm
    exact ae_restrict_of_ae_restrict_of_subset (hcov a) ((ae_restrict_iUnion_iff _ _).2 h)

theorem extCore_sub (a : A) : B.S.core a ⊆ (B.S.chart a).target :=
  subset_closure.trans (B.S.relCompact_core a).2

/-- The coefficients of the local operator are smooth on the chart. -/
theorem extSmooth_A (a : A) (d : Fin 2) (i j : ι) (m : ℕ) :
    ContDiffOn ℝ m (fun x => (B.localOperator a).A x d i j) (B.S.chart a).target := by
  have hJ : ContDiffOn ℝ m (fun x => B.J.J a x i j) (B.S.chart a).target :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m a) i) j
  have e : (fun x => (B.localOperator a).A x d i j) =
      fun x => (1 / 2 : ℝ) * (if d = 0 then (1 : Matrix ι ι ℝ) i j else B.J.J a x i j) := by
    funext x
    show ((1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else B.J.J a x)) i j = _
    split <;> rfl
  rw [e]
  refine contDiffOn_const.mul ?_
  split
  · exact contDiffOn_const
  · exact hJ

theorem extSmooth_B (a : A) (i j : ι) (m : ℕ) :
    ContDiffOn ℝ m (fun x => (B.localOperator a).B x i j) (B.S.chart a).target := by
  have hJ : ∀ i j : ι, ContDiffOn ℝ m (fun x => B.J.J a x i j) (B.S.chart a).target :=
    fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m a) i) j
  have hΓ : ∀ (d : Fin 2) (i j : ι),
      ContDiffOn ℝ m (fun x => B.Γ.gamma a x d i j) (B.S.chart a).target :=
    fun d i j => contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (B.smoothΓ m a) d) i) j
  have e : (fun x => (B.localOperator a).B x i j) =
      fun x => (1 / 2 : ℝ) * (B.Γ.gamma a x 0 i j + ∑ l, B.J.J a x i l * B.Γ.gamma a x 1 l j) +
        0 := rfl
  rw [e]
  exact (contDiffOn_const.mul ((hΓ 0 i j).add
    (ContDiffOn.sum fun l _ => (hJ i l).mul (hΓ 1 l j)))).add contDiffOn_const

theorem extApply (a : A) (u : PlaneCoord → ι → ℝ) (x : PlaneCoord) (i : ι) :
    (B.localOperator a).applySmooth u x i =
      (∑ d : Fin 2, ∑ j, (B.localOperator a).A x d i j * fderiv ℝ u x (planeDir d) j) +
        ∑ j, (B.localOperator a).B x i j * u x j := by
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply,
    Finset.sum_apply]
  rfl

theorem extFderiv_apply {u : PlaneCoord → ι → ℝ} {x : PlaneCoord} (hu : DifferentiableAt ℝ u x)
    (v : PlaneCoord) (j : ι) :
    fderiv ℝ u x v j = fderiv ℝ (fun y => u y j) x v := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt.comp x
    hu.hasFDerivAt).fderiv
  have e : (fun y => u y j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) ∘ u := rfl
  rw [e, h]
  rfl

/-- The block matrix collecting the coefficients of the local operator. -/
noncomputable def extBlock (a : A) (x : PlaneCoord) : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ := fun p q =>
  match p with
  | Sum.inl (Sum.inl i) =>
    match q with
    | Sum.inl (Sum.inl j) => (B.localOperator a).A x 0 i j
    | Sum.inl (Sum.inr j) => (B.localOperator a).A x 1 i j
    | Sum.inr j => (B.localOperator a).B x i j
  | _ => 0

theorem extEstimate (n : ℕ) (a : A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : SectionFamily A ι, s ∈ sobolevSections B.S B.T (n + 1) 2 →
      ∀ r : PlaneCoord → ι → ℝ, ContDiffOn ℝ 1 r (B.S.chart a).target →
        s a =ᵐ[volume.restrict (B.S.chart a).target] r →
        IsChartSobolevVec (B.S.core a) n 2 (fun x => (B.localOperator a).applySmooth r x) ∧
          chartSobolevNormVec (B.S.core a) n 2 (fun x => (B.localOperator a).applySmooth r x) ≤
            C * chartSobolevNormVec (B.S.core a) (n + 1) 2 (s a) := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hU := B.S.isOpen_core a
  have hM : ∀ m : ℕ, ContDiffOn ℝ m (fun x i j => extBlock B a x i j) (B.S.chart a).target := by
    intro m
    refine contDiffOn_pi.mpr fun p => contDiffOn_pi.mpr fun q => ?_
    rcases p with (i | i) | i
    · rcases q with (j | j) | j
      · exact extSmooth_A B a 0 i j m
      · exact extSmooth_A B a 1 i j m
      · exact extSmooth_B B a i j m
    · exact contDiffOn_const
    · exact contDiffOn_const
  obtain ⟨C, hC0, hC⟩ := Full.EL.Impl.SobolevChartCalculus.matrixMultiplier ((ι ⊕ ι) ⊕ ι)
    (B.S.chart a).target (B.S.isOpen_target a) (extBlock B a) hM n 2 hp (B.S.core a) hU
    (B.S.relCompact_core a)
  refine ⟨C * 3, by positivity, fun s hs r hr hsr => ?_⟩
  have hsrc : s a =ᵐ[volume.restrict (B.S.core a)] r :=
    ae_restrict_of_ae_restrict_of_subset (extCore_sub B a) hsr
  have hsi : ∀ i, s a =ᵐ[volume.restrict (B.S.core a)] r →
      (fun x => s a x i) =ᵐ[volume.restrict (B.S.core a)] fun x => r x i := fun i h => by
    filter_upwards [h] with x hx
    rw [hx]
  choose G hG using fun i => hs.2 a i
  let D : Fin 2 → PlaneCoord → ι → ℝ := fun d x i => G i (extUnit d) x
  have hDjet : ∀ d i, HasChartWeakJet (B.S.core a) n 2 (fun x => D d x i)
      (fun ab => G i (ab + extUnit d)) := fun d i => extShift_jet hU (hG i) d
  have hjet0 : ∀ i (H : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet (B.S.core a) (n + 1) 2 (fun x => s a x i) H →
      HasChartWeakJet (B.S.core a) n 2 (fun x => s a x i) (fun ab => H (ab + (0, 0))) := by
    intro i H hH ab hab
    have h := extMem_idx.mp hab
    have e : ab + (0, 0) = ab := by
      obtain ⟨u, w⟩ := ab
      rfl
    dsimp only
    rw [e]
    exact hH ab (extMem_idx.mpr (by omega))
  have hDn : ∀ d i, chartSobolevNorm (B.S.core a) n 2 (fun x => D d x i) ≤
      chartSobolevNorm (B.S.core a) (n + 1) 2 (fun x => s a x i) := by
    intro d i
    refine extNorm_le (hs.2 a i) (extUnit d) ?_ fun H hH => ?_
    · fin_cases d <;> simp [extUnit]
    · have h1 := (extShift_jet hU hH d)
      have h2 : H (extUnit d) =ᵐ[volume.restrict (B.S.core a)] G i (extUnit d) := by
        have hmem : extUnit d ∈ chartMultiIndices (n + 1) := by
          refine extMem_idx.mpr ?_
          fin_cases d <;> simp [extUnit]
        exact extWord_unique hU _ _ _ _ (hH _ hmem).1 (hG i _ hmem).1
      intro ab hab
      exact ⟨(chartWeakDerivWord_congr _ _ h2 _).mp (h1 ab hab).1, (h1 ab hab).2⟩
  have hsn : ∀ i, chartSobolevNorm (B.S.core a) n 2 (fun x => s a x i) ≤
      chartSobolevNorm (B.S.core a) (n + 1) 2 (fun x => s a x i) := fun i =>
    extNorm_le (hs.2 a i) (0, 0) (by simp) (hjet0 i)
  let Fv : PlaneCoord → (ι ⊕ ι) ⊕ ι → ℝ := fun x => Sum.elim (Sum.elim (D 0 x) (D 1 x)) (s a x)
  have hFv : IsChartSobolevVec (B.S.core a) n 2 Fv := by
    rintro ((i | i) | i)
    · exact ⟨_, hDjet 0 i⟩
    · exact ⟨_, hDjet 1 i⟩
    · exact ⟨_, hjet0 i _ (hG i)⟩
  have hFvn : chartSobolevNormVec (B.S.core a) n 2 Fv ≤
      3 * chartSobolevNormVec (B.S.core a) (n + 1) 2 (s a) := by
    unfold chartSobolevNormVec
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hDn 0 i
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hDn 1 i
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsn i
    have h := add_le_add (add_le_add h0 h1) h2
    refine h.trans (le_of_eq ?_)
    ring
  obtain ⟨hout, hbound⟩ := hC Fv hFv
  have hder : ∀ d i, (fun x => fderiv ℝ r x (planeDir d) i) =ᵐ[volume.restrict (B.S.core a)]
      fun x => D d x i := by
    intro d i
    have hri : ContDiffOn ℝ 1 (fun x => r x i) (B.S.core a) :=
      (contDiffOn_pi.mp hr i).mono (extCore_sub B a)
    have h1 := extClassical_weak (v := planeDir d) hU hri
    have hmem : extUnit d ∈ chartMultiIndices (n + 1) := by
      refine extMem_idx.mpr ?_
      fin_cases d <;> simp [extUnit]
    have h2 : chartWeakDerivWord (B.S.core a) [planeDir d] (fun x => s a x i)
        (G i (extUnit d)) := by
      have h := (hG i _ hmem).1
      fin_cases d <;> exact h
    obtain ⟨m, hm, hd⟩ := h2
    have hmr : m =ᵐ[volume.restrict (B.S.core a)] fun x => r x i :=
      (EventuallyEq.symm hm).trans (hsi i hsrc)
    have h3 := extWd_unique hU h1 (extWd_congr hd hmr (EventuallyEq.refl _ _))
    refine EventuallyEq.trans ?_ h3
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact extFderiv_apply ((hr.contDiffAt ((B.S.isOpen_target a).mem_nhds
      (extCore_sub B a hx))).differentiableAt le_rfl) _ _
  have hη : ∀ i, (fun x => (extBlock B a x).mulVec (Fv x) (Sum.inl (Sum.inl i)))
      =ᵐ[volume.restrict (B.S.core a)] fun x => (B.localOperator a).applySmooth r x i := by
    intro i
    have h0 : ∀ᵐ x ∂volume.restrict (B.S.core a), ∀ d j,
        fderiv ℝ r x (planeDir d) j = D d x j :=
      ae_all_iff.mpr fun d => ae_all_iff.mpr fun j => hder d j
    filter_upwards [h0, hsrc] with x h1 h2
    rw [extApply, Fin.sum_univ_two]
    have e : (extBlock B a x).mulVec (Fv x) (Sum.inl (Sum.inl i)) =
        ((∑ j, (B.localOperator a).A x 0 i j * D 0 x j) +
          ∑ j, (B.localOperator a).A x 1 i j * D 1 x j) +
          ∑ j, (B.localOperator a).B x i j * s a x j := by
      show ∑ q, extBlock B a x (Sum.inl (Sum.inl i)) q * Fv x q = _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      rfl
    rw [e]
    simp only [h1, h2]
  have hinv := fun i => Full.EL.Impl.SobolevChartCalculus.aeInvariant (B.S.core a) hU n 2 hp
    _ _ (hη i) (hout (Sum.inl (Sum.inl i)))
  refine ⟨fun i => (hinv i).1, ?_⟩
  have h1 : chartSobolevNormVec (B.S.core a) n 2 (fun x => (B.localOperator a).applySmooth r x) ≤
      chartSobolevNormVec (B.S.core a) n 2 (fun x => (extBlock B a x).mulVec (Fv x)) := by
    unfold chartSobolevNormVec
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h2 : ∑ i, chartSobolevNorm (B.S.core a) n 2
          (fun x => (B.localOperator a).applySmooth r x i) =
        ∑ i, chartSobolevNorm (B.S.core a) n 2
          (fun x => (extBlock B a x).mulVec (Fv x) (Sum.inl (Sum.inl i))) :=
      Finset.sum_congr rfl fun i _ => ((hinv i).2.2).symm
    rw [h2]
    have nn : ∀ q : (ι ⊕ ι) ⊕ ι, 0 ≤ chartSobolevNorm (B.S.core a) n 2
        (fun x => (extBlock B a x).mulVec (Fv x) q) := fun _ => ENNReal.toReal_nonneg
    have n1 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      nn (Sum.inl (Sum.inr i))
    have n2 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset ι)) => nn (Sum.inr i)
    linarith
  calc _ ≤ _ := h1
    _ ≤ C * chartSobolevNormVec (B.S.core a) n 2 Fv := hbound
    _ ≤ C * (3 * chartSobolevNormVec (B.S.core a) (n + 1) 2 (s a)) :=
        mul_le_mul_of_nonneg_left hFvn hC0.le
    _ = _ := by ring

theorem extWeak (a : A) {s η r : PlaneCoord → ι → ℝ}
    (hr : ContDiffOn ℝ 1 r (B.S.chart a).target) (hs : s =ᵐ[volume.restrict (B.S.core a)] r)
    (hη : η =ᵐ[volume.restrict (B.S.core a)] fun x => (B.localOperator a).applySmooth r x) :
    (B.localOperator a).WeakEquation (B.S.core a) s η := by
  have hU := B.S.isOpen_core a
  have hsub := extCore_sub B a
  have hrc : ContinuousOn r (B.S.core a) := hr.continuousOn.mono hsub
  have hri : ∀ j, ContDiffOn ℝ 1 (fun x => r x j) (B.S.core a) := fun j =>
    (contDiffOn_pi.mp hr j).mono hsub
  have hAc : ∀ d i j, ContinuousOn (fun x => (B.localOperator a).A x d i j) (B.S.core a) :=
    fun d i j => (extSmooth_A B a d i j 0).continuousOn.mono hsub
  have hBc : ∀ i j, ContinuousOn (fun x => (B.localOperator a).B x i j) (B.S.core a) :=
    fun i j => (extSmooth_B B a i j 0).continuousOn.mono hsub
  have hdc : ∀ d j, ContinuousOn (fun x => fderiv ℝ r x (planeDir d) j) (B.S.core a) := by
    intro d j
    have h : ContinuousOn (fun x => fderiv ℝ r x (planeDir d)) (B.S.core a) :=
      ((hr.continuousOn_fderiv_of_isOpen (B.S.isOpen_target a) le_rfl).mono hsub).clm_apply
        continuousOn_const
    exact continuousOn_pi.mp h j
  have hηc : ContinuousOn (fun x => (B.localOperator a).applySmooth r x) (B.S.core a) := by
    refine continuousOn_pi.mpr fun i => ?_
    have e : (fun x => (B.localOperator a).applySmooth r x i) = fun x =>
        (∑ d : Fin 2, ∑ j, (B.localOperator a).A x d i j * fderiv ℝ r x (planeDir d) j) +
          ∑ j, (B.localOperator a).B x i j * r x j := funext fun x => extApply B a r x i
    rw [e]
    exact (continuousOn_finset_sum _ fun d _ => continuousOn_finset_sum _ fun j _ =>
      (hAc d i j).mul (hdc d j)).add (continuousOn_finset_sum _ fun j _ =>
        (hBc i j).mul (continuousOn_pi.mp hrc j))
  refine ⟨extLocInt_congr (hrc.locallyIntegrableOn hU.measurableSet) hs.symm,
    extLocInt_congr (hηc.locallyIntegrableOn hU.measurableSet) hη.symm, fun b φ hφ => ?_⟩
  have hφ0 : Continuous φ := (hφ.1 0).continuous
  have hg : ∀ d j, IsChartTestFunction (B.S.core a)
      (fun y => (B.localOperator a).A y d b j * φ y) := by
    intro d j
    refine ⟨fun m => contDiff_iff_contDiffAt.mpr fun x => ?_, hφ.2.1.mul_left,
      tsupport_mul_subset_right.trans hφ.2.2⟩
    by_cases hx : x ∈ tsupport φ
    · exact ((extSmooth_A B a d b j m).contDiffAt
        ((B.S.isOpen_target a).mem_nhds (hsub (hφ.2.2 hx)))).mul (hφ.1 m).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_nmem_tsupport hy, mul_zero]
  have hadv : ∀ x j, (B.localOperator a).adjointTest b φ x j =
      (B.localOperator a).B x b j * φ x -
        ∑ d : Fin 2, fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d) := by
    intro x j
    classical
    unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
    congr 1
    · rw [Finset.sum_eq_single b]
      · dsimp only
        rw [if_pos rfl]
      · intro c _ hc
        dsimp only
        rw [if_neg hc, mul_zero]
      · exact fun h => absurd (Finset.mem_univ b) h
    · refine Finset.sum_congr rfl fun d _ => ?_
      refine congrArg (fun F : PlaneCoord → ℝ => fderiv ℝ F x (planeDir d)) (funext fun y => ?_)
      rw [Finset.sum_eq_single b]
      · dsimp only
        rw [if_pos rfl]
      · intro c _ hc
        dsimp only
        rw [if_neg hc, mul_zero]
      · exact fun h => absurd (Finset.mem_univ b) h
  -- the three kinds of integrable terms
  have iB : ∀ j, IntegrableOn (fun x => ((B.localOperator a).B x b j * r x j) * φ x)
      (B.S.core a) volume := fun j =>
    extIntegrable_mul (((hBc b j).mul (continuousOn_pi.mp hrc j)).locallyIntegrableOn
      hU.measurableSet) hφ0 hφ.2.1 hφ.2.2
  have iA : ∀ d j, IntegrableOn (fun x =>
      ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x)
      (B.S.core a) volume := fun d j =>
    extIntegrable_mul (((hAc d b j).mul (hdc d j)).locallyIntegrableOn hU.measurableSet)
      hφ0 hφ.2.1 hφ.2.2
  have iD : ∀ d j, IntegrableOn (fun x =>
      r x j * fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d))
      (B.S.core a) volume := by
    intro d j
    have h := extTest_fderiv (hg d j) (planeDir d)
    exact extIntegrable_mul ((continuousOn_pi.mp hrc j).locallyIntegrableOn hU.measurableSet)
      (h.1 0).continuous h.2.1 h.2.2
  have ibp : ∀ d j, ∫ x in B.S.core a,
        r x j * fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d) =
      -∫ x in B.S.core a,
        ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x := by
    intro d j
    have h := (extClassical_weak (v := planeDir d) hU (hri j)).2.2 _ (hg d j)
    rw [h]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [extFderiv_apply ((hr.contDiffAt ((B.S.isOpen_target a).mem_nhds
      (hsub hx))).differentiableAt le_rfl)]
    ring
  have L : ∫ x in B.S.core a, ∑ j, s x j * (B.localOperator a).adjointTest b φ x j =
      ∑ j, ((∫ x in B.S.core a, ((B.localOperator a).B x b j * r x j) * φ x) +
        ∑ d : Fin 2, ∫ x in B.S.core a,
          ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) := by
    have e1 : ∫ x in B.S.core a, ∑ j, s x j * (B.localOperator a).adjointTest b φ x j =
        ∫ x in B.S.core a, ∑ j, (((B.localOperator a).B x b j * r x j) * φ x -
          ∑ d : Fin 2, r x j *
            fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d)) := by
      refine integral_congr_ae ?_
      filter_upwards [hs] with x hx
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx, hadv, mul_sub, Finset.mul_sum]
      ring
    have iS : ∀ j, IntegrableOn (fun x => ∑ d : Fin 2, r x j *
        fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d))
        (B.S.core a) volume := fun j => integrable_finset_sum _ fun d _ => iD d j
    rw [e1, integral_finset_sum (Finset.univ : Finset ι)
      (f := fun j x => ((B.localOperator a).B x b j * r x j) * φ x -
        ∑ d : Fin 2, r x j *
          fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d))
      fun j _ => (iB j).sub (iS j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub (iB j) (iS j), integral_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun d x => r x j *
        fderiv ℝ (fun y => (B.localOperator a).A y d b j * φ y) x (planeDir d))
      fun d _ => iD d j]
    simp only [ibp, Finset.sum_neg_distrib, sub_neg_eq_add]
  have R : ∫ x in B.S.core a, η x b * φ x =
      ∑ j, ((∫ x in B.S.core a, ((B.localOperator a).B x b j * r x j) * φ x) +
        ∑ d : Fin 2, ∫ x in B.S.core a,
          ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) := by
    have e1 : ∫ x in B.S.core a, η x b * φ x =
        ∫ x in B.S.core a, ∑ j, (((B.localOperator a).B x b j * r x j) * φ x +
          ∑ d : Fin 2,
            ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hη] with x hx
      rw [hx, extApply, Finset.sum_add_distrib, add_mul, Finset.sum_comm, Finset.sum_mul,
        Finset.sum_mul, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    have iS : ∀ j, IntegrableOn (fun x => ∑ d : Fin 2,
        ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x)
        (B.S.core a) volume := fun j => integrable_finset_sum _ fun d _ => iA d j
    rw [e1, integral_finset_sum (Finset.univ : Finset ι)
      (f := fun j x => ((B.localOperator a).B x b j * r x j) * φ x +
        ∑ d : Fin 2, ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x)
      fun j _ => (iB j).add (iS j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (iB j) (iS j), integral_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun d x => ((B.localOperator a).A x d b j * fderiv ℝ r x (planeDir d) j) * φ x)
      fun d _ => iA d j]
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [L, R, sub_self]

/-- Two weak right hand sides of the same section agree. -/
theorem extWeak_unique (a : A) {u η η' : PlaneCoord → ι → ℝ}
    (h : (B.localOperator a).WeakEquation (B.S.core a) u η)
    (h' : (B.localOperator a).WeakEquation (B.S.core a) u η') :
    η =ᵐ[volume.restrict (B.S.core a)] η' := by
  have hU := B.S.isOpen_core a
  have comp : ∀ (f : PlaneCoord → ι → ℝ), LocallyIntegrableOn f (B.S.core a) volume →
      ∀ b, LocallyIntegrableOn (fun x => f x b) (B.S.core a) volume := by
    intro f hf b x hx
    obtain ⟨t, ht, hi⟩ := hf x hx
    exact ⟨t, ht, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).integrable_comp hi⟩
  have hb : ∀ b, (fun x => η x b) =ᵐ[volume.restrict (B.S.core a)] fun x => η' x b := by
    intro b
    refine extUnique_of_pairing hU (comp η h.2.1 b) (comp η' h'.2.1 b) fun φ hφ => ?_
    have e1 := h.2.2 b φ hφ
    have e2 := h'.2.2 b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing at e1 e2
    linarith
  have h2 : ∀ᵐ x ∂volume.restrict (B.S.core a), ∀ b, η x b = η' x b := ae_all_iff.mpr hb
  filter_upwards [h2] with x hx
  exact funext hx

end Sections

/-- **PR_ANALYSIS_EL2-ELL-NORM-EXT.**  `∇^{0,1}` has a unique bounded extension between any
Banach realizations, acting by weak derivatives. -/
theorem continuous_extension :
    ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
        ContinuousExtensionExists B k := by
  intro Surf A ι _ _ _ B k _ hk W Y _ _ _ _ _ _ RW RY
  classical
  have hk6 : 6 ≤ k := hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hrep := fun ξ : W => extRepresentative B (n + 1) hk6 (RW.sec ξ) (RW.mem ξ)
  choose r hr1 hr2 using hrep
  let η : W → SectionFamily A ι := fun ξ a y => (B.localOperator a).applySmooth (r ξ a) y
  choose C hC0 hC using fun a => extEstimate B n a
  have hηmem : ∀ ξ, η ξ ∈ sobolevSections B.S B.F n 2 := by
    intro ξ
    refine ⟨fun a b => ?_, fun a => (hC a _ (RW.mem ξ) _ (hr1 ξ a) (hr2 ξ a)).1⟩
    have hcomp : IsCompatibleFamily B.S B.T (r ξ) := by
      intro a b
      have hsub : B.S.overlap a b ⊆ (B.S.chart a).target := by
        intro y hy
        unfold ChartSystem.overlap at hy
        rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
        exact hy.1
      have h1 : ∀ᵐ y ∂volume.restrict (B.S.overlap a b),
          RW.sec ξ b (B.S.change a b y) =
            (B.T.trans a b ((B.S.chart a).symm y)) *ᵥ (RW.sec ξ a y) := (RW.mem ξ).1 a b
      have h2 := extAe_change B a b (V := B.S.overlap a b) subset_rfl
        (B.S.isOpen_target b).measurableSet (B.hasOpenOverlaps a b).measurableSet
        (fun y hy => (B.S.chart b).map_source (by
          unfold ChartSystem.overlap at hy
          rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
          exact hy.2)) (hr2 ξ b)
      filter_upwards [h1, h2, ae_restrict_of_ae_restrict_of_subset hsub (hr2 ξ a)]
        with y e1 e2 e3
      show r ξ b (B.S.change a b y) = (B.T.trans a b ((B.S.chart a).symm y)) *ᵥ (r ξ a y)
      rw [← e2, e1, e3]
    refine (ae_restrict_iff' (B.hasOpenOverlaps a b).measurableSet).mpr
      (Eventually.of_forall fun y hy => ?_)
    exact localOperator_transform_of_compatible B (r ξ) hcomp (hr1 ξ) a b hy
  have hmem' : ∀ ξ, η ξ ∈ sobolevSections B.S B.F (n + 1 - 1) 2 := fun ξ => by
    simpa using hηmem ξ
  choose D hD using fun ξ => RY.surj (η ξ) (hmem' ξ)
  have hweak : ∀ ξ a, (B.localOperator a).WeakEquation (B.S.core a) (RW.sec ξ a)
      (RY.sec (D ξ) a) := fun ξ a =>
    extWeak B a (hr1 ξ a)
      (ae_restrict_of_ae_restrict_of_subset (extCore_sub B a) (hr2 ξ a)) (hD ξ a)
  -- representatives are linear on the charts
  have hrlin : ∀ (ξ ξ' : W) (c : ℝ) a,
      Set.EqOn (r (c • ξ + ξ') a) (fun y => c • r ξ a y + r ξ' a y) (B.S.chart a).target := by
    intro ξ ξ' c a
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (B.S.isOpen_target a) (hr1 _ a).continuousOn
      (((hr1 ξ a).continuousOn.const_smul c).add (hr1 ξ' a).continuousOn)
    filter_upwards [hr2 (c • ξ + ξ') a, hr2 ξ a, hr2 ξ' a] with y h1 h2 h3
    rw [← h1, ← h2, ← h3, _root_.map_add, _root_.map_smul]
    rfl
  have hηlin : ∀ (ξ ξ' : W) (c : ℝ) a, ∀ y ∈ B.S.core a,
      η (c • ξ + ξ') a y = c • η ξ a y + η ξ' a y := by
    intro ξ ξ' c a y hy
    have hyt := extCore_sub B a hy
    have hd : ∀ z, DifferentiableAt ℝ (r z a) y := fun z =>
      ((hr1 z a).contDiffAt ((B.S.isOpen_target a).mem_nhds hyt)).differentiableAt le_rfl
    have e := (hrlin ξ ξ' c a).eventuallyEq_of_mem ((B.S.isOpen_target a).mem_nhds hyt)
    have ef : fderiv ℝ (r (c • ξ + ξ') a) y =
        c • fderiv ℝ (r ξ a) y + fderiv ℝ (r ξ' a) y := by
      rw [e.fderiv_eq]
      exact ((hd ξ).hasFDerivAt.const_smul c |>.add (hd ξ').hasFDerivAt).fderiv
    funext i
    simp only [η, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extApply]
    rw [ef, hrlin ξ ξ' c a hyt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_left_comm c]
    ring
  have hlin : ∀ (ξ ξ' : W) (c : ℝ), D (c • ξ + ξ') = c • D ξ + D ξ' := by
    intro ξ ξ' c
    refine sub_eq_zero.mp (RY.inj _ fun a => ?_)
    have hy : ∀ᵐ y ∂volume.restrict (B.S.core a), y ∈ B.S.core a :=
      ae_restrict_mem (B.S.isOpen_core a).measurableSet
    filter_upwards [hy, hD (c • ξ + ξ') a, hD ξ a, hD ξ' a] with y hy h1 h2 h3
    rw [_root_.map_sub, _root_.map_add, _root_.map_smul]
    show RY.sec (D (c • ξ + ξ')) a y - (c • RY.sec (D ξ) a y + RY.sec (D ξ') a y) = 0
    rw [h1, h2, h3, hηlin ξ ξ' c a y hy, sub_self]
  have hadd : ∀ ξ ξ' : W, D (ξ + ξ') = D ξ + D ξ' := fun ξ ξ' => by
    simpa using hlin ξ ξ' 1
  have h0 : D 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := D 0) (h.symm.trans (add_zero _).symm)
  have hsmul : ∀ (c : ℝ) (ξ : W), D (c • ξ) = c • D ξ := fun c ξ => by
    simpa [h0] using hlin ξ 0 c
  let L : W →ₗ[ℝ] Y :=
    { toFun := D
      map_add' := hadd
      map_smul' := hsmul }
  obtain ⟨w1, w2, _, hw2, hW⟩ := RW.norm_equiv
  obtain ⟨y1, y2, hy1, _, hYn⟩ := RY.norm_equiv
  let K : ℝ := ∑ a, C a
  have hK : 0 ≤ K := Finset.sum_nonneg fun a _ => (hC0 a).le
  have hbound : ∀ ξ, ‖L ξ‖ ≤ (y1⁻¹ * (K * w2)) * ‖ξ‖ := by
    intro ξ
    have e : sobolevNorm B.S (n + 1 - 1) 2 (RY.sec (D ξ)) = sobolevNorm B.S n 2 (η ξ) := by
      show sobolevNorm B.S n 2 (RY.sec (D ξ)) = _
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      have hae : (fun x => η ξ a x i) =ᵐ[volume.restrict (B.S.core a)]
          fun x => RY.sec (D ξ) a x i := by
        filter_upwards [hD ξ a] with x hx
        rw [hx]
      exact ((Full.EL.Impl.SobolevChartCalculus.aeInvariant (B.S.core a) (B.S.isOpen_core a) n 2
        hp _ _ hae ((hηmem ξ).2 a i)).2.2).symm
    have h1 : sobolevNorm B.S n 2 (η ξ) ≤ K * sobolevNorm B.S (n + 1) 2 (RW.sec ξ) := by
      unfold sobolevNorm
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      refine (hC a _ (RW.mem ξ) _ (hr1 ξ a) (hr2 ξ a)).2.trans ?_
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      exact Finset.single_le_sum (f := C) (fun b _ => (hC0 b).le) (Finset.mem_univ a)
    have h2 : y1 * ‖D ξ‖ ≤ K * (w2 * ‖ξ‖) := by
      refine (hYn (D ξ)).1.trans ?_
      rw [e]
      exact h1.trans (mul_le_mul_of_nonneg_left (hW ξ).2 hK)
    show ‖D ξ‖ ≤ (y1⁻¹ * (K * w2)) * ‖ξ‖
    rw [mul_assoc, mul_assoc, le_inv_mul_iff₀ hy1]
    exact h2
  refine ⟨L.mkContinuous _ hbound, fun ξ a => hweak ξ a, fun D' hD' => ?_⟩
  ext ξ
  refine sub_eq_zero.mp (RY.inj _ fun a => ?_)
  have h := extWeak_unique B a (hD' ξ a) (hweak ξ a)
  filter_upwards [h] with x hx
  rw [map_sub]
  show RY.sec (D' ξ) a x - RY.sec (D ξ) a x = 0
  rw [hx, sub_self]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
