import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Specs.Full.EL.SectionBanach

/-! Linear operations on the local weak jets used in Pardon's Sobolev models. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

open MeasureTheory
open scoped ENNReal

private theorem directionTest {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hs : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply support_fderiv_subset ℝ
    intro hzero
    exact hx (by simp [hzero])
  refine ⟨?_, hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩
  intro m
  have hd : ContDiff ℝ m (fderiv ℝ φ) := by
    exact (hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)
  exact hd.clm_apply contDiff_const

private theorem weakZero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) := by
  have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume := by
    intro x hx
    exact ⟨Set.univ, Filter.univ_mem, integrable_zero PlaneCoord ℝ (volume.restrict Set.univ)⟩
  exact ⟨hz, hz, fun φ _ => by simp⟩

private theorem weakAdd {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F)
    (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  intro φ hφ
  have hd := directionTest hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

private theorem weakSmul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f F : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * F x) := by
  have scale {g : PlaneCoord → ℝ} (hg : LocallyIntegrableOn g U volume) :
      LocallyIntegrableOn (fun x => c * g x) U volume := by
    intro x hx
    obtain ⟨s, hs, hi⟩ := hg x hx
    exact ⟨s, hs, hi.const_mul c⟩
  refine ⟨scale hf.1, scale hf.2.1, ?_⟩
  intro φ hφ
  simp only [mul_assoc, integral_mul_left, hf.2.2 φ hφ, mul_neg]

private theorem wordZero (U : Set PlaneCoord) (w : List PlaneCoord) :
    chartWeakDerivWord U w (fun _ => 0) (fun _ => 0) := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons v w ih => exact ⟨fun _ => 0, ih, weakZero U v⟩

private theorem wordAdd {U : Set PlaneCoord} (hU : IsOpen U) (w : List PlaneCoord)
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDerivWord U w f F)
    (hg : chartWeakDerivWord U w g G) :
    chartWeakDerivWord U w (fun x => f x + g x) (fun x => F x + G x) := by
  induction w generalizing F G with
  | nil =>
    change f =ᵐ[volume.restrict U] F at hf
    change g =ᵐ[volume.restrict U] G at hg
    exact hf.add hg
  | cons v w ih =>
    obtain ⟨f', hfw, hfv⟩ := hf
    obtain ⟨g', hgw, hgv⟩ := hg
    exact ⟨fun x => f' x + g' x, ih hfw hgw, weakAdd hU hfv hgv⟩

private theorem wordSmul {U : Set PlaneCoord} (c : ℝ) (w : List PlaneCoord)
    {f F : PlaneCoord → ℝ} (hf : chartWeakDerivWord U w f F) :
    chartWeakDerivWord U w (fun x => c * f x) (fun x => c * F x) := by
  induction w generalizing F with
  | nil =>
    change f =ᵐ[volume.restrict U] F at hf
    exact hf.const_smul c
  | cons v w ih =>
    obtain ⟨f', hw, hv⟩ := hf
    exact ⟨fun x => c * f' x, ih hw, weakSmul c hv⟩

theorem zeroJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) :
    HasChartWeakJet U k p (fun _ => 0) (fun _ _ => 0) := by
  intro ab _
  exact ⟨wordZero U (chartDirectionWord ab), Memℒp.zero⟩

theorem addJet (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (_hp : IsSobolevExponent p) (f g : PlaneCoord → ℝ)
    (F G : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : HasChartWeakJet U k p f F) (hG : HasChartWeakJet U k p g G) :
    HasChartWeakJet U k p (fun x => f x + g x) (fun ab x => F ab x + G ab x) := by
  intro ab hab
  obtain ⟨hf, hFp⟩ := hF ab hab
  obtain ⟨hg, hGp⟩ := hG ab hab
  exact ⟨wordAdd hU (chartDirectionWord ab) hf hg, hFp.add hGp⟩

theorem smulJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (c : ℝ)
    (f : PlaneCoord → ℝ) (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : HasChartWeakJet U k p f F) :
    HasChartWeakJet U k p (fun x => c * f x) (fun ab x => c * F ab x) := by
  intro ab hab
  obtain ⟨hf, hFp⟩ := hF ab hab
  exact ⟨wordSmul c (chartDirectionWord ab) hf, hFp.const_smul c⟩

theorem congrJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f g : PlaneCoord → ℝ)
    (F : ℕ × ℕ → PlaneCoord → ℝ) (hfg : f =ᵐ[volume.restrict U] g)
    (hF : HasChartWeakJet U k p f F) : HasChartWeakJet U k p g F :=
  (hasChartWeakJet_congr hfg F).mp hF

end ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
