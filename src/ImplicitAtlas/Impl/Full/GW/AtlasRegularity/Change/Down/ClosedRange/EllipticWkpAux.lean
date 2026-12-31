import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.WeakJetComm

/-!
Weak-jet restriction, finite-sum, and `L^p`-norm helpers for `crOp_interior_wkp`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

lemma chartWeakDeriv_mono {U W : Set PlaneCoord} (hWU : W ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv W v f g := by
  refine ⟨h.1.mono_set hWU, h.2.1.mono_set hWU, fun φ ⟨hφ1, hφ2, hφ3⟩ => ?_⟩
  have h1 := h.2.2 φ ⟨hφ1, hφ2, hφ3.trans hWU⟩
  have hzero : ∀ (a b : PlaneCoord → ℝ), (∀ x ∉ W, b x = 0) →
      ∫ x in U, a x * b x = ∫ x in W, a x * b x := fun a b hb => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hb x (fun hw => hx (hWU hw))]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hb x hx])]
  have hφ0 : ∀ x ∉ W, φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport (fun ht => hx (hφ3 ht))
  have hdφ0 : ∀ x ∉ W, fderiv ℝ φ x v = 0 := fun x hx => by
    have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hφ3 ht))
    change fderiv ℝ φ x v = 0; rw [h0.fderiv_eq, fderiv_const_apply]; rfl
  rw [hzero f _ hdφ0, hzero g _ hφ0] at h1; exact h1

lemma chartWeakDerivWord_mono {U W : Set PlaneCoord} (hWU : W ⊆ U)
    {w : List PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) :
    chartWeakDerivWord W w f g := by
  induction w generalizing g with
  | nil => exact ae_restrict_of_ae_restrict_of_subset hWU h
  | cons v w ih =>
    obtain ⟨a, ha, hv⟩ := h
    exact ⟨a, ih ha, chartWeakDeriv_mono hWU hv⟩

lemma hasChartWeakJet_mono {U W : Set PlaneCoord} (hWU : W ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G) :
    HasChartWeakJet W k p f G := fun ab hab =>
  ⟨chartWeakDerivWord_mono hWU (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hWU le_rfl)⟩

lemma integral_abs_rpow_eq_eLpNorm {S : Set PlaneCoord} {p : ℝ} (hp1 : 1 < p)
    {g : PlaneCoord → ℝ} (hg : Memℒp g (ENNReal.ofReal p) (volume.restrict S)) :
    ∫ x in S, |g x| ^ p = (eLpNorm g (ENNReal.ofReal p) (volume.restrict S)).toReal ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp : IsSobolevExponent (ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp1, ENNReal.ofReal_lt_top⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hlin := lintegral_nnnorm_rpow_eq (volume.restrict S) hp g
  rw [htoReal] at hlin
  have hint : Integrable (fun x => |g x| ^ p) (volume.restrict S) :=
    (hg.integrable_norm_rpow hp_ne0 hp_top).congr
      (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, htoReal])
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _)
        hint.aestronglyMeasurable]
  rw [show (∫⁻ a in S, ENNReal.ofReal (|g a| ^ p)) =
      eLpNorm g (ENNReal.ofReal p) (volume.restrict S) ^ p from by
    rw [← hlin]; exact lintegral_congr fun x => by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.enorm_eq_ofReal_abs]; rfl]
  exact (ENNReal.toReal_rpow _ _).symm

lemma sumJet_fin {d k : ℕ} {W : Set PlaneCoord} (hW : IsOpen W) {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) (f : Fin d → PlaneCoord → ℝ) (F : Fin d → ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ l : Fin d, HasChartWeakJet W k p (f l) (F l)) :
    HasChartWeakJet W k p (fun x => ∑ l : Fin d, f l x) (fun ab x => ∑ l : Fin d, F l ab x) := by
  have haux : ∀ s : Finset (Fin d),
      HasChartWeakJet W k p (fun x => ∑ l ∈ s, f l x) (fun ab x => ∑ l ∈ s, F l ab x) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using zeroJet W k p
    | @insert a s ha ih =>
      have h1 : (fun x => ∑ l ∈ insert a s, f l x) = (fun x => f a x + ∑ l ∈ s, f l x) := by
        ext x; exact Finset.sum_insert ha
      have h2 : (fun ab x => ∑ l ∈ insert a s, F l ab x) =
          (fun ab x => F a ab x + ∑ l ∈ s, F l ab x) := by
        ext ab x; exact Finset.sum_insert ha
      rw [h1, h2]; exact addJet W hW k p hp _ _ _ _ (hF a) ih
  exact haux Finset.univ

lemma eLpNorm_fin_sum_le {d : ℕ} {W : Set PlaneCoord} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {f : Fin d → PlaneCoord → ℝ} (hf : ∀ l, Memℒp (f l) p (volume.restrict W)) :
    Memℒp (fun x => ∑ l : Fin d, f l x) p (volume.restrict W) ∧
    (eLpNorm (fun x => ∑ l : Fin d, f l x) p (volume.restrict W)).toReal ≤
      ∑ l : Fin d, (eLpNorm (f l) p (volume.restrict W)).toReal := by
  have haux : ∀ s : Finset (Fin d),
      Memℒp (fun x => ∑ l ∈ s, f l x) p (volume.restrict W) ∧
      (eLpNorm (fun x => ∑ l ∈ s, f l x) p (volume.restrict W)).toReal ≤
        ∑ l ∈ s, (eLpNorm (f l) p (volume.restrict W)).toReal := fun s => by
    induction s using Finset.induction with
    | empty => simp [Memℒp.zero]
    | @insert a s ha ih =>
      have h1 : (fun x => ∑ l ∈ insert a s, f l x) = (fun x => f a x + ∑ l ∈ s, f l x) := by
        ext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha]
      refine ⟨(hf a).add ih.1, ?_⟩
      have htri : (eLpNorm (fun x => f a x + ∑ l ∈ s, f l x) p (volume.restrict W)).toReal ≤
          (eLpNorm (f a) p (volume.restrict W)).toReal +
          (eLpNorm (fun x => ∑ l ∈ s, f l x) p (volume.restrict W)).toReal := by
        rw [← ENNReal.toReal_add (hf a).eLpNorm_ne_top ih.1.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hf a).eLpNorm_ne_top, ih.1.eLpNorm_ne_top⟩)
          (eLpNorm_add_le (hf a).1 ih.1.1 hp.1.le)
      linarith [ih.2]
  exact haux Finset.univ

lemma norm_eq_jet {W : Set PlaneCoord} (hW : IsOpen W) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet W k p f G) :
    chartSobolevNorm W k p f = (chartJetNormPow W k p G ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae W hW k p f G hG]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
