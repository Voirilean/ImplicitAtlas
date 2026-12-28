import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Symbol

/-! The jets of a path as functions of the point of the cylinder and of the chart point, their
closeness on the basic neighbourhoods, and the identification of `Psi` with the pulled-back
value. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (phat nat_le_smooth)
open scoped Manifold ContDiff Topology

/-! ### Derivative bounds -/

section Deriv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem iter_sub {f g : X → Y} {s : Set X} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) {z : X} (hz : z ∈ s) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => f x - g x) z =
      iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n g z := by
  have hsub : ContDiffOn ℝ ∞ (fun x => f x - g x) s := hf.sub hg
  have := iteratedFDerivWithin_add_apply (𝕜 := ℝ) (i := n) (f := fun x => f x - g x)
    (g := g) (s := s) (x := z) (hsub.of_le (nat_le_smooth n)) (hg.of_le (nat_le_smooth n))
    hs.uniqueDiffOn hz
  have e : (fun x => f x - g x) + g = f := by
    funext x
    simp
  rw [e, iteratedFDerivWithin_of_isOpen n hs hz, iteratedFDerivWithin_of_isOpen n hs hz,
    iteratedFDerivWithin_of_isOpen n hs hz] at this
  rw [eq_sub_iff_add_eq]
  exact this.symm

theorem iter_add {f g : X → Y} {s : Set X} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) {z : X} (hz : z ∈ s) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => f x + g x) z =
      iteratedFDeriv ℝ n f z + iteratedFDeriv ℝ n g z := by
  have := iteratedFDerivWithin_add_apply (𝕜 := ℝ) (i := n) (f := f) (g := g) (s := s) (x := z)
    (hf.of_le (nat_le_smooth n)) (hg.of_le (nat_le_smooth n)) hs.uniqueDiffOn hz
  rw [iteratedFDerivWithin_of_isOpen n hs hz, iteratedFDerivWithin_of_isOpen n hs hz,
    iteratedFDerivWithin_of_isOpen n hs hz] at this
  exact this

theorem iter_sum {ι : Type*} (t : Finset ι) {f : ι → X → Y} {s : Set X} (hs : IsOpen s)
    (hf : ∀ i ∈ t, ContDiffOn ℝ ∞ (f i) s) {z : X} (hz : z ∈ s) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∑ i ∈ t, f i x) z = ∑ i ∈ t, iteratedFDeriv ℝ n (f i) z := by
  have h1 := iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (i := n) (f := f) (u := t) (x := z)
    (s := s) hs.uniqueDiffOn hz (fun i hi => (hf i hi).of_le (nat_le_smooth _))
  rw [iteratedFDerivWithin_of_isOpen n hs hz] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => iteratedFDerivWithin_of_isOpen n hs hz

theorem iter_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Y →L[ℝ] Z)
    {f : X → Y} {s : Set X} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : X} (hz : z ∈ s)
    (n : ℕ) {B : ℝ} (hB : ‖iteratedFDeriv ℝ n f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun x => L (f x)) z‖ ≤ ‖L‖ * B := by
  have hat : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hs.mem_nhds hz)
  change ‖iteratedFDeriv ℝ n (L ∘ f) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (hat.of_le (nat_le_smooth n)) le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left hB (norm_nonneg _))

/-- Derivatives after a linear substitution of norm at most one. -/
theorem iter_right {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] (L : X' →L[ℝ] X)
    (hL : ‖L‖ ≤ 1) {f : X → Y} {s : Set X} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : X'}
    (hz : L z ∈ s) (n : ℕ) {B : ℝ} (hB : ‖iteratedFDeriv ℝ n f (L z)‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun x => f (L x)) z‖ ≤ B := by
  have hs' : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right (f := f) (s := s) (n := (∞ : WithTop ℕ∞)) hf
    hs.uniqueDiffOn hs'.uniqueDiffOn (x := z) hz (i := n) (nat_le_smooth _)
  rw [iteratedFDerivWithin_of_isOpen n hs' hz, iteratedFDerivWithin_of_isOpen n hs hz] at h1
  change ‖iteratedFDeriv ℝ n (f ∘ L) z‖ ≤ B
  change iteratedFDeriv ℝ n (f ∘ L) z = _ at h1
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans ?_ hB
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- One derivative in the directions `ι`. -/
theorem iter_partial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : W →L[ℝ] X)
    {f : X → Y} {s : Set X} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : X} (hz : z ∈ s)
    (n : ℕ) {B : ℝ} (hB : ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun x => (fderiv ℝ f x).comp ι) z‖ ≤
      ‖(ContinuousLinearMap.compL ℝ W X Y).flip ι‖ * B := by
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hs (by exact_mod_cast le_top)
  refine iter_clm ((ContinuousLinearMap.compL ℝ W X Y).flip ι) hs hf' hz n ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact hB

theorem fderiv_sub_smooth {g g' : X → Y} {s : Set X} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (hg' : ContDiffOn ℝ ∞ g' s) {w : X} (hw : w ∈ s) :
    fderiv ℝ (fun x => g x - g' x) w = fderiv ℝ g w - fderiv ℝ g' w :=
  fderiv_sub
    ((hg.contDiffAt (hs.mem_nhds hw)).differentiableAt (by exact_mod_cast le_top))
    ((hg'.contDiffAt (hs.mem_nhds hw)).differentiableAt (by exact_mod_cast le_top))

end Deriv

/-! ### The four jets of two pairs of functions -/

section Jet4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The almost complex structure, its fibre derivative, and two fibre derivatives of `H`. -/
def jet4 (J : (ℝ × ℝ) × E → E →L[ℝ] E) (H : (ℝ × ℝ) × E → ℝ) (z : (ℝ × ℝ) × E) :
    (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) :=
  (J z, (fderiv ℝ J z).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E),
    (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E),
    (fderiv ℝ (fun w => (fderiv ℝ H w).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E)) z).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E))

theorem four_bound {X Y1 Y2 Y3 Y4 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y1] [NormedSpace ℝ Y1] [NormedAddCommGroup Y2] [NormedSpace ℝ Y2]
    [NormedAddCommGroup Y3] [NormedSpace ℝ Y3] [NormedAddCommGroup Y4] [NormedSpace ℝ Y4]
    (L1 : Y1 →L[ℝ] ℝ) (L2 : Y2 →L[ℝ] ℝ) (L3 : Y3 →L[ℝ] ℝ) (L4 : Y4 →L[ℝ] ℝ)
    {s : Set X} (hs : IsOpen s) {z : X} (hz : z ∈ s) (n : ℕ)
    {f1 : X → Y1} {f2 : X → Y2} {f3 : X → Y3} {f4 : X → Y4}
    (h1 : ContDiffOn ℝ ∞ f1 s) (h2 : ContDiffOn ℝ ∞ f2 s) (h3 : ContDiffOn ℝ ∞ f3 s)
    (h4 : ContDiffOn ℝ ∞ f4 s) {B1 B2 B3 B4 : ℝ} (b1 : ‖iteratedFDeriv ℝ n f1 z‖ ≤ B1)
    (b2 : ‖iteratedFDeriv ℝ n f2 z‖ ≤ B2) (b3 : ‖iteratedFDeriv ℝ n f3 z‖ ≤ B3)
    (b4 : ‖iteratedFDeriv ℝ n f4 z‖ ≤ B4) :
    ‖iteratedFDeriv ℝ n (fun w => L1 (f1 w) + L2 (f2 w) + L3 (f3 w) + L4 (f4 w)) z‖ ≤
      ‖L1‖ * B1 + ‖L2‖ * B2 + ‖L3‖ * B3 + ‖L4‖ * B4 := by
  have s1 : ContDiffOn ℝ ∞ (fun w => L1 (f1 w)) s := L1.contDiff.comp_contDiffOn h1
  have s2 : ContDiffOn ℝ ∞ (fun w => L2 (f2 w)) s := L2.contDiff.comp_contDiffOn h2
  have s3 : ContDiffOn ℝ ∞ (fun w => L3 (f3 w)) s := L3.contDiff.comp_contDiffOn h3
  have s4 : ContDiffOn ℝ ∞ (fun w => L4 (f4 w)) s := L4.contDiff.comp_contDiffOn h4
  rw [iter_add (f := fun w => L1 (f1 w) + L2 (f2 w) + L3 (f3 w)) (g := fun w => L4 (f4 w)) hs
      ((s1.add s2).add s3) s4 hz n,
    iter_add (f := fun w => L1 (f1 w) + L2 (f2 w)) (g := fun w => L3 (f3 w)) hs (s1.add s2) s3
      hz n,
    iter_add (f := fun w => L1 (f1 w)) (g := fun w => L2 (f2 w)) hs s1 s2 hz n]
  refine (norm_add_le _ _).trans (add_le_add ?_ (iter_clm L4 hs h4 hz n b4))
  refine (norm_add_le _ _).trans (add_le_add ?_ (iter_clm L3 hs h3 hz n b3))
  exact (norm_add_le _ _).trans (add_le_add (iter_clm L1 hs h1 hz n b1)
    (iter_clm L2 hs h2 hz n b2))

theorem jet4_close {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) [FiniteDimensional ℝ E]
    (L : (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Set ((ℝ × ℝ) × E)), IsOpen s → ∀ z ∈ s,
      ∀ (J J₁ : (ℝ × ℝ) × E → E →L[ℝ] E) (H H₁ : (ℝ × ℝ) × E → ℝ),
      ContDiffOn ℝ ∞ J s → ContDiffOn ℝ ∞ J₁ s → ContDiffOn ℝ ∞ H s → ContDiffOn ℝ ∞ H₁ s →
      ∀ (ε : ℝ), 0 ≤ ε → ∀ m : ℕ,
      (∀ r ≤ m + 2, ‖iteratedFDeriv ℝ r (fun w => H w - H₁ w) z‖ ≤ ε) →
      (∀ i, ∀ r ≤ m + 1, ‖iteratedFDeriv ℝ r (fun w => J w (b i) - J₁ w (b i)) z‖ ≤ ε) →
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun w => L (jet4 J H w) - L (jet4 J₁ H₁ w)) z‖ ≤
        C * ε := by
  set Λ : ι → E →L[ℝ] E →L[ℝ] E := fun i =>
    ContinuousLinearMap.smulRightL ℝ E E (LinearMap.toContinuousLinearMap (b.coord i)) with hΛ
  set κ : E →L[ℝ] (ℝ × ℝ) × E := ContinuousLinearMap.inr ℝ (ℝ × ℝ) E with hκ
  set c1 : ℝ := ∑ i, ‖Λ i‖ with hc1
  set c2 : ℝ := ‖(ContinuousLinearMap.compL ℝ E ((ℝ × ℝ) × E) (E →L[ℝ] E)).flip κ‖ with hc2
  set c3 : ℝ := ‖(ContinuousLinearMap.compL ℝ E ((ℝ × ℝ) × E) ℝ).flip κ‖ with hc3
  set c4 : ℝ := ‖(ContinuousLinearMap.compL ℝ E ((ℝ × ℝ) × E) (E →L[ℝ] ℝ)).flip κ‖ with hc4
  set L1 : (E →L[ℝ] E) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ _ _) with hL1
  set L2 : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] ℝ :=
    L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) with hL2
  set L3 : (E →L[ℝ] ℝ) →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))) with hL3
  set L4 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))) with hL4
  have hc10 : 0 ≤ c1 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc20 : 0 ≤ c2 := norm_nonneg _
  have hc30 : 0 ≤ c3 := norm_nonneg _
  have hc40 : 0 ≤ c4 := norm_nonneg _
  refine ⟨‖L1‖ * c1 + ‖L2‖ * (c2 * c1) + ‖L3‖ * c3 + ‖L4‖ * (c4 * c3), by positivity, ?_⟩
  intro s ho z hz J J₁ H H₁ hJ hJ₁ hH hH₁ ε hε0 m hDh hDj n hn
  set Dh : (ℝ × ℝ) × E → ℝ := fun w => H w - H₁ w with hDhd
  have hDhs : ContDiffOn ℝ ∞ Dh s := hH.sub hH₁
  set Dj : ι → (ℝ × ℝ) × E → E := fun i w => J w (b i) - J₁ w (b i) with hDjd
  have hDjs : ∀ i, ContDiffOn ℝ ∞ (Dj i) s := fun i =>
    (hJ.clm_apply contDiffOn_const).sub (hJ₁.clm_apply contDiffOn_const)
  set f1 : (ℝ × ℝ) × E → E →L[ℝ] E := fun w => J w - J₁ w with hf1
  have hf1s : ContDiffOn ℝ ∞ f1 s := hJ.sub hJ₁
  have hf1eq : f1 = fun w => ∑ i, Λ i (Dj i w) := by
    funext w
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ i, b.coord i v • b i := by
      conv_lhs => rw [← b.sum_repr v]
      rfl
    have e1 : ∀ i, f1 w (b i) = Dj i w := fun i => rfl
    calc f1 w v = f1 w (∑ i, b.coord i v • b i) := by rw [← hv]
      _ = ∑ i, b.coord i v • Dj i w := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, e1]
      _ = (∑ i, Λ i (Dj i w)) v := by
        rw [ContinuousLinearMap.sum_apply]
        rfl
  have hf1b : ∀ r ≤ m + 1, ‖iteratedFDeriv ℝ r f1 z‖ ≤ c1 * ε := by
    intro r hr
    rw [hf1eq, iter_sum (Finset.univ) (f := fun i w => Λ i (Dj i w)) ho
      (fun i _ => (Λ i).contDiff.comp_contDiffOn (hDjs i)) hz r]
    refine (norm_sum_le _ _).trans ?_
    rw [hc1, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => iter_clm (Λ i) ho (hDjs i) hz r (hDj i r hr)
  set f2 : (ℝ × ℝ) × E → E →L[ℝ] E →L[ℝ] E := fun w => (fderiv ℝ f1 w).comp κ with hf2
  have hf2s : ContDiffOn ℝ ∞ f2 s :=
    (hf1s.fderiv_of_isOpen ho (by exact_mod_cast le_top)).clm_comp contDiffOn_const
  set f3 : (ℝ × ℝ) × E → E →L[ℝ] ℝ := fun w => (fderiv ℝ Dh w).comp κ with hf3
  have hf3s : ContDiffOn ℝ ∞ f3 s :=
    (hDhs.fderiv_of_isOpen ho (by exact_mod_cast le_top)).clm_comp contDiffOn_const
  set f4 : (ℝ × ℝ) × E → E →L[ℝ] E →L[ℝ] ℝ := fun w => (fderiv ℝ f3 w).comp κ with hf4
  have hf4s : ContDiffOn ℝ ∞ f4 s :=
    (hf3s.fderiv_of_isOpen ho (by exact_mod_cast le_top)).clm_comp contDiffOn_const
  have hf2b : ‖iteratedFDeriv ℝ n f2 z‖ ≤ c2 * (c1 * ε) :=
    iter_partial κ ho hf1s hz n (hf1b (n + 1) (by omega))
  have hf3b : ∀ r ≤ m + 1, ‖iteratedFDeriv ℝ r f3 z‖ ≤ c3 * ε := fun r hr =>
    iter_partial κ ho hDhs hz r (hDh (r + 1) (by omega))
  have hf4b : ‖iteratedFDeriv ℝ n f4 z‖ ≤ c4 * (c3 * ε) :=
    iter_partial κ ho hf3s hz n (hf3b (n + 1) (by omega))
  have hdHs : ∀ (G : (ℝ × ℝ) × E → ℝ), ContDiffOn ℝ ∞ G s →
      ContDiffOn ℝ ∞ (fun w => (fderiv ℝ G w).comp κ) s := fun G hG =>
    (hG.fderiv_of_isOpen ho (by exact_mod_cast le_top)).clm_comp contDiffOn_const
  have e2 : ∀ w ∈ s, (fderiv ℝ J w).comp κ - (fderiv ℝ J₁ w).comp κ = f2 w := by
    intro w hw
    change _ = (fderiv ℝ (fun x => J x - J₁ x) w).comp κ
    rw [fderiv_sub_smooth ho hJ hJ₁ hw, ContinuousLinearMap.sub_comp]
  have e3 : ∀ w ∈ s, (fderiv ℝ H w).comp κ - (fderiv ℝ H₁ w).comp κ = f3 w := by
    intro w hw
    change _ = (fderiv ℝ (fun x => H x - H₁ x) w).comp κ
    rw [fderiv_sub_smooth ho hH hH₁ hw, ContinuousLinearMap.sub_comp]
  have e4 : ∀ w ∈ s, (fderiv ℝ (fun x => (fderiv ℝ H x).comp κ) w).comp κ -
      (fderiv ℝ (fun x => (fderiv ℝ H₁ x).comp κ) w).comp κ = f4 w := by
    intro w hw
    have h1 : f3 =ᶠ[𝓝 w] fun x => (fderiv ℝ H x).comp κ - (fderiv ℝ H₁ x).comp κ := by
      filter_upwards [ho.mem_nhds hw] with x hx
      exact (e3 x hx).symm
    change _ = (fderiv ℝ f3 w).comp κ
    rw [h1.fderiv_eq, fderiv_sub_smooth ho (hdHs H hH) (hdHs H₁ hH₁) hw, ContinuousLinearMap.sub_comp]
  have hsplit : EqOn (fun w => L (jet4 J H w) - L (jet4 J₁ H₁ w))
      (fun w => L1 (f1 w) + L2 (f2 w) + L3 (f3 w) + L4 (f4 w)) s := by
    intro w hw
    have h2 : jet4 J H w - jet4 J₁ H₁ w =
        (ContinuousLinearMap.inl ℝ (E →L[ℝ] E) _) (f1 w) +
          ((ContinuousLinearMap.inr ℝ (E →L[ℝ] E) _).comp
            (ContinuousLinearMap.inl ℝ (E →L[ℝ] E →L[ℝ] E) _)) (f2 w) +
          ((ContinuousLinearMap.inr ℝ (E →L[ℝ] E) _).comp
            ((ContinuousLinearMap.inr ℝ (E →L[ℝ] E →L[ℝ] E) _).comp
              (ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) _))) (f3 w) +
          ((ContinuousLinearMap.inr ℝ (E →L[ℝ] E) _).comp
            ((ContinuousLinearMap.inr ℝ (E →L[ℝ] E →L[ℝ] E) _).comp
              (ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)))) (f4 w) := by
      rw [← e2 w hw, ← e3 w hw, ← e4 w hw]
      unfold jet4
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add, f1,
        κ]
    dsimp only
    rw [← map_sub, h2, map_add, map_add, map_add]
    rfl
  have hcongr := iteratedFDerivWithin_congr (𝕜 := ℝ) hsplit hz n
  rw [iteratedFDerivWithin_of_isOpen n ho hz, iteratedFDerivWithin_of_isOpen n ho hz] at hcongr
  rw [hcongr]
  refine (four_bound L1 L2 L3 L4 ho hz n hf1s hf2s hf3s hf4s (hf1b n (by omega)) hf2b
    (hf3b n (by omega)) hf4b).trans (le_of_eq ?_)
  ring

end Jet4

/-! ### The jets of a path -/

section Jets

variable (F : FloerCylinderInput) (a : F.target.M)

local instance : FiniteDimensional ℝ F.target.E := F.target.σ.finite

/-- The chart domain for the jets. -/
def jdom : Set ((ℝ × ℝ) × F.target.E) := univ ×ˢ (F.localChart a).target

def jm (z : (ℝ × ℝ) × F.target.E) : F.target.E →L[ℝ] F.target.E := F.complexAt z.1.2 a z.2

def theta (z : (ℝ × ℝ) × F.target.E) : JetSpace F :=
  jet4 (jm F a) (F.path.hCoord a) z

/-- The axial coordinate and the chart point. -/
def piJ : (ℝ × ℝ) × F.target.E →L[ℝ] ℝ × F.target.E :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) F.target.E)).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) F.target.E)

theorem piJ_norm : ‖piJ F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  change ‖(z.1.2, z.2)‖ ≤ ‖z‖
  exact max_le ((norm_snd_le z.1).trans (norm_fst_le z)) (norm_snd_le z)

theorem isOpen_jdom : IsOpen (jdom F a) := isOpen_hdomain F a

theorem jm_smooth : ContDiffOn ℝ ∞ (jm F a) (jdom F a) := by
  refine contDiffOn_clm_apply.2 fun w => ?_
  exact (Connection.contDiffOn_complexAt_apply F a w).comp (piJ F).contDiff.contDiffOn
    fun z hz => ⟨mem_univ _, hz.2⟩

theorem theta_smooth : ContDiffOn ℝ ∞ (theta F a) (jdom F a) :=
  (jm_smooth F a).prod ((((jm_smooth F a).fderiv_of_isOpen (isOpen_jdom F a)
    (by exact_mod_cast le_top)).clm_comp contDiffOn_const).prod
      ((dH_smooth F a).prod (d2H_smooth F a)))

theorem djm_eq (z : (ℝ × ℝ) × F.target.E) (hz : z ∈ jdom F a) :
    (fderiv ℝ (jm F a) z).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E) =
      fderiv ℝ (F.complexAt z.1.2 a) z.2 := by
  have h : DifferentiableAt ℝ (jm F a) z :=
    ((jm_smooth F a).contDiffAt ((isOpen_jdom F a).mem_nhds hz)).differentiableAt
      (by exact_mod_cast le_top)
  have h2 := h.hasFDerivAt.comp z.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)
  exact h2.fderiv.symm

end Jets

/-! ### Closeness of the jets on basic neighbourhoods -/

section Close

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

abbrev inpt (P : FloerCylinderPath T p q) (u : FloerCylinderMap T p q) (h : P.admissible k δ) :
    FloerCylinderInput :=
  ⟨T, p, q, P, u, k, δ, h⟩

theorem jets_close (P₁ : FloerCylinderPath T p q) (u₁ : FloerCylinderMap T p q)
    (h₁ : P₁.admissible k δ) (a : T.M) (m : ℕ) (K : Set ((ℝ × ℝ) × T.E)) (hK : IsCompact K)
    (hKt : ∀ z ∈ K, z.2 ∈ (extChartAt T.I a).target) (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ S : Finset (Set (FloerPair T p q)),
      (∀ s ∈ S, FloerBasic k δ (fun _ => Set.univ) 0 s ∧ (P₁, u₁) ∈ s) ∧
      ∀ (P : FloerCylinderPath T p q) (hP : P.admissible k δ) (u : FloerCylinderMap T p q),
        (∀ s ∈ S, (P, u) ∈ s) →
        ∀ j : Fin (jetDim (inpt P₁ u₁ h₁)), ∀ n ≤ m, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ n (fun z =>
            jetIx (inpt P₁ u₁ h₁) (theta (inpt P u hP) a z) j -
              jetIx (inpt P₁ u₁ h₁) (theta (inpt P₁ u₁ h₁) a z) j) z‖ ≤ δ' := by
  classical
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let F₁ : FloerCylinderInput := inpt P₁ u₁ h₁
  let b := Module.finBasis ℝ T.E
  let K' : Set (ℝ × T.E) := piJ F₁ '' K
  have hK'c : IsCompact K' := hK.image (piJ F₁).continuous
  have hK't : ∀ z ∈ K', z.2 ∈ (extChartAt T.I a).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKt z hz
  have hC : ∀ j : Fin (jetDim F₁), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s : Set ((ℝ × ℝ) × T.E)), IsOpen s → ∀ z ∈ s,
      ∀ (J J₁ : (ℝ × ℝ) × T.E → T.E →L[ℝ] T.E) (H H₁ : (ℝ × ℝ) × T.E → ℝ),
      ContDiffOn ℝ ∞ J s → ContDiffOn ℝ ∞ J₁ s → ContDiffOn ℝ ∞ H s → ContDiffOn ℝ ∞ H₁ s →
      ∀ (ε : ℝ), 0 ≤ ε → ∀ m : ℕ,
      (∀ r ≤ m + 2, ‖iteratedFDeriv ℝ r (fun w => H w - H₁ w) z‖ ≤ ε) →
      (∀ i, ∀ r ≤ m + 1, ‖iteratedFDeriv ℝ r (fun w => J w (b i) - J₁ w (b i)) z‖ ≤ ε) →
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun w =>
        jetIx F₁ (jet4 J H w) j - jetIx F₁ (jet4 J₁ H₁ w) j) z‖ ≤ C * ε := fun j =>
    jet4_close b ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (jetDim F₁) => ℝ) j).comp
        (jetIx F₁ : JetSpace F₁ →L[ℝ] (Fin (jetDim F₁) → ℝ)))
  choose C hC0 hC using hC
  set Cs : ℝ := ∑ j, C j with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun j _ => hC0 j
  set ε : ℝ := δ' / (Cs + 1) with hε
  have hε0 : 0 < ε := div_pos hδ' (by linarith)
  have hCε : Cs * ε ≤ δ' := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  -- the neighbourhoods
  let Sh : ℕ → Set (FloerPair T p q) := fun n =>
    {z | ∀ y ∈ K, ‖iteratedFDeriv ℝ n (z.1.hCoord a) y -
      iteratedFDeriv ℝ n (P₁.hCoord a) y‖ < ε}
  let Sj : Fin (Module.finrank ℝ T.E) × ℕ → Set (FloerPair T p q) := fun x =>
    {z | ∀ y ∈ K', ‖iteratedFDeriv ℝ x.2 (z.1.jCoord a (b x.1)) y -
      iteratedFDeriv ℝ x.2 (P₁.jCoord a (b x.1)) y‖ < ε}
  refine ⟨(Finset.range (m + 3)).image Sh ∪
    (Finset.univ ×ˢ Finset.range (m + 2)).image Sj, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨FloerBasic.h P₁ a n K hK hKt ε hε0, fun y _ => ?_⟩
      rw [sub_self, norm_zero]
      exact hε0
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨FloerBasic.j P₁ a (b x.1) x.2 K' hK'c hK't ε hε0, fun y _ => ?_⟩
      rw [sub_self, norm_zero]
      exact hε0
  intro P hP u hmem j n hn z hz
  let F : FloerCylinderInput := inpt P u hP
  have hzd : z ∈ jdom F₁ a := ⟨mem_univ _, hKt z hz⟩
  have ho : IsOpen (jdom F₁ a) := isOpen_jdom F₁ a
  have hh1 : ContDiffOn ℝ ∞ (P₁.hCoord a) (jdom F₁ a) := path_hCoord_smooth P₁ a
  have hhP : ContDiffOn ℝ ∞ (P.hCoord a) (jdom F₁ a) := path_hCoord_smooth P a
  have hDhb : ∀ r ≤ m + 2,
      ‖iteratedFDeriv ℝ r (fun w => P.hCoord a w - P₁.hCoord a w) z‖ ≤ ε := by
    intro r hr
    have h := hmem (Sh r) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.2 (by omega))))
    have h' := h z hz
    rw [iter_sub ho hhP hh1 hzd r]
    exact h'.le
  have hodom : IsOpen (univ ×ˢ (extChartAt T.I a).target : Set (ℝ × T.E)) :=
    isOpen_univ.prod (isOpen_target F₁ a)
  have hpz : piJ F₁ z ∈ (univ ×ˢ (extChartAt T.I a).target : Set (ℝ × T.E)) :=
    ⟨mem_univ _, hKt z hz⟩
  have hDjb : ∀ i, ∀ r ≤ m + 1,
      ‖iteratedFDeriv ℝ r (fun w => jm F a w (b i) - jm F₁ a w (b i)) z‖ ≤ ε := by
    intro i r hr
    have h := hmem (Sj (i, r)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by omega)⟩)))
    have h' := h (piJ F₁ z) (mem_image_of_mem _ hz)
    change ‖iteratedFDeriv ℝ r (fun w => (fun x => P.jCoord a (b i) x - P₁.jCoord a (b i) x)
      (piJ F₁ w)) z‖ ≤ ε
    refine iter_right (f := fun x => P.jCoord a (b i) x - P₁.jCoord a (b i) x) (piJ F₁)
      (piJ_norm F₁) hodom ((path_jCoord_smooth P a (b i)).sub (path_jCoord_smooth P₁ a (b i)))
      hpz r ?_
    rw [iter_sub hodom (path_jCoord_smooth P a (b i)) (path_jCoord_smooth P₁ a (b i)) hpz r]
    exact h'.le
  have hmain := hC j (jdom F₁ a) ho z hzd (jm F a) (jm F₁ a) (P.hCoord a) (P₁.hCoord a)
    (jm_smooth F a) (jm_smooth F₁ a) hhP hh1 ε hε0.le m hDhb hDjb n hn
  refine hmain.trans (le_trans ?_ hCε)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_univ j)) hε0.le

end Close

/-! ### Identification with the pulled-back value -/

section Ident

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

theorem Psi_identify (R : FloerRealTransport T) (P₀ P₁ : FloerCylinderPath T p q)
    (u₀ u₁ : FloerCylinderMap T p q) (h₁ : P₁.admissible k δ) (a : T.M) {n : ℕ}
    (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (P : FloerCylinderPath T p q) (hP : P.admissible k δ) (u : FloerCylinderMap T p q)
    (C : FloerConnectionData (inpt P u hP))
    (U₀ U dχ : Fin 2 → PlaneCoord → Fin n → ℝ) (χ : PlaneCoord → Fin n → ℝ) (d : Fin 2)
    (y : PlaneCoord)
    (h0 : u₀.outward true y ∈ (extChartAt T.I a).source)
    (hu : u.outward true y ∈ (extChartAt T.I a).source) :
    Psi (inpt P₁ u₁ h₁) R P₀ a e (floerTS (planeDir d))
        (packF ![y 0, y 1] ![e (extChartAt T.I a (u₀.outward true y)),
            e (extChartAt T.I a (u.outward true y)), U₀ 0 y, U₀ 1 y, U 0 y, U 1 y],
          jetIx (inpt P₁ u₁ h₁) (theta (inpt P u hP) a
            ((y 0, y 1), extChartAt T.I a (u.outward true y))))
        (packG ![χ y, dχ 0 y, dχ 1 y]) =
      floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y := by
  set F₁ : FloerCylinderInput := inpt P₁ u₁ h₁ with hF₁
  let F : FloerCylinderInput := inpt P u hP
  set c0 : T.E := extChartAt T.I a (u₀.outward true y) with hc0
  set c : T.E := extChartAt T.I a (u.outward true y) with hc
  set f : Fin (fDim n) → ℝ :=
    packF ![y 0, y 1] ![e c0, e c, U₀ 0 y, U₀ 1 y, U 0 y, U 1 y] with hf
  set θ : Fin (jetDim F₁) → ℝ := jetIx F₁ (theta F a ((y 0, y 1), c)) with hθ
  set g : Fin (gDim n) → ℝ := packG ![χ y, dχ 0 y, dχ 1 y] with hg
  have hct : c ∈ (F.localChart a).target := (extChartAt T.I a).map_source hu
  have hz : (((y 0, y 1), c) : (ℝ × ℝ) × F.target.E) ∈ jdom F a := ⟨mem_univ _, hct⟩
  have hsymm : (jetIx F₁).symm θ = theta F a ((y 0, y 1), c) := by
    rw [hθ]
    exact (jetIx F₁).symm_apply_apply _
  have ej : jθ F₁ (f, θ) = F.complexAt (y 1) a c := by
    unfold jθ
    rw [hsymm]
    rfl
  have edj : djθ F₁ (f, θ) = fderiv ℝ (F.complexAt (y 1) a) c := by
    unfold djθ
    rw [hsymm]
    exact djm_eq F a _ hz
  have edh : dhθ F₁ (f, θ) = dH F a ((y 0, y 1), c) := by
    unfold dhθ
    rw [hsymm]
    rfl
  have ed2h : d2hθ F₁ (f, θ) = d2H F a ((y 0, y 1), c) := by
    unfold d2hθ
    rw [hsymm]
    rfl
  have hblk : ∀ j : Fin 6, ptC F₁ e j f =
      e.symm (![e c0, e c, U₀ 0 y, U₀ 1 y, U 0 y, U 1 y] j) := by
    intro j
    change e.symm (fblk j f) = _
    rw [hf, fblk_packF]
  have hp0 : ptC F₁ e 0 f = c0 := by
    rw [hblk 0]
    exact e.symm_apply_apply c0
  have hp1 : ptC F₁ e 1 f = c := by
    rw [hblk 1]
    exact e.symm_apply_apply c
  have hpts : pts F₁ e (f, θ) = (c0, c) := Prod.ext hp0 hp1
  have hs : tsC 1 f = y 1 := by
    rw [hf, tsC_packF]
    rfl
  have hcol0 : ∀ w : ℝ × ℝ, colF F₁ e 2 3 w f = floerCols e (fun i => U₀ i y) w := by
    intro w
    change w.1 • ptC F₁ e 2 f + w.2 • ptC F₁ e 3 f = w.1 • e.symm (U₀ 0 y) + w.2 • e.symm (U₀ 1 y)
    rw [hblk 2, hblk 3]
    rfl
  have hcol1 : ∀ w : ℝ × ℝ, colF F₁ e 4 5 w f = floerCols e (fun i => U i y) w := by
    intro w
    change w.1 • ptC F₁ e 4 f + w.2 • ptC F₁ e 5 f = w.1 • e.symm (U 0 y) + w.2 • e.symm (U 1 y)
    rw [hblk 4, hblk 5]
    rfl
  have hchi : chiC F₁ e g = e.symm (χ y) := by
    change e.symm (gblk 0 g) = _
    rw [hg, gblk_packG]
    rfl
  have hdchi : ∀ w : ℝ × ℝ, dchiC F₁ e w g = floerCols e (fun i => dχ i y) w := by
    intro w
    change w.1 • e.symm (gblk 1 g) + w.2 • e.symm (gblk 2 g) =
      w.1 • e.symm (dχ 0 y) + w.2 • e.symm (dχ 1 y)
    rw [hg, gblk_packG, gblk_packG]
    rfl
  have hA : cA F₁ R a e (f, θ) = floerChartTransport R a c0 c := by
    unfold cA
    rw [hpts]
    rfl
  have hDA : cDA F₁ R a e (f, θ) =
      fderiv ℝ (fun w : T.E × T.E => floerChartTransport R a w.1 w.2) (c0, c) := by
    unfold cDA
    rw [hpts]
    rfl
  have hcorr : cCorr F₁ a e (f, θ) = C.corrected (y 1) a c := by
    unfold cCorr
    rw [hpts, ej, edj]
    exact corrJet_eq F a C (y 1) hct
  have hX : cX F₁ a e (f, θ) = F.fieldAt (y 0, y 1) a c := by
    unfold cX
    rw [hpts, edh]
    exact (fieldAt_eq F a (y 0, y 1) hct).symm
  have hDX : cDX F₁ a e (f, θ) = fderiv ℝ (F.fieldAt (y 0, y 1) a) c := by
    unfold cDX
    rw [hpts, edh, ed2h]
    exact (fderiv_fieldAt_eq F a (y 0, y 1) hct).symm
  have hJ0 : cJ0 F₁ P₀ a e (f, θ) = floerChartJ (P₀.J (y 1)) a c0 := by
    unfold cJ0
    rw [hpts, hs]
  have hPhi : cPhi F₁ R P₀ a e (f, θ) = floerChartComplexTransport R a
      (floerChartJ (P₀.J (y 1)) a c0) (F.complexAt (y 1) a c) c0 c := by
    unfold cPhi
    rw [hA, ej, hJ0]
    rfl
  set A := floerChartTransport R a c0 c with hAdef
  set DA := fderiv ℝ (fun w : T.E × T.E => floerChartTransport R a w.1 w.2) (c0, c) with hDAdef
  set U₀c := floerCols e (fun i => U₀ i y) with hU0c
  set Uc := floerCols e (fun i => U i y) with hUc
  set dχc := floerCols e (fun i => dχ i y) with hdχc
  set dD : (ℝ × ℝ) →L[ℝ] T.E := A.comp dχc + (DA.comp (U₀c.prod Uc)).flip (e.symm (χ y))
    with hdD
  have hT : ∀ w : ℝ × ℝ, cT F₁ R a e w (f, θ) g =
      floerPrincipalTensor C .trajectory a (floerTS y) c (A (e.symm (χ y))) Uc dD w := by
    intro w
    rw [floerPrincipalTensor_apply]
    unfold cT
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [hA, hDA, hcorr, hX, hDX]
    change A (dchiC F₁ e w g) + DA (colF F₁ e 2 3 w f, colF F₁ e 4 5 w f) (chiC F₁ e g) -
        w.1 • fderiv ℝ (F.fieldAt (y 0, y 1) a) c (A (chiC F₁ e g)) +
        C.corrected (y 1) a c (A (chiC F₁ e g))
          (colF F₁ e 4 5 w f - w.1 • F.fieldAt (y 0, y 1) a c) =
      dD w + FloerHamiltonianConvention.trajectory.coeff •
          (w.1 • fderiv ℝ (F.fieldAt (floerTS y) a) c (A (e.symm (χ y)))) +
        C.corrected (floerTS y).2 a c (A (e.symm (χ y)))
          (Uc w + FloerHamiltonianConvention.trajectory.coeff •
            (w.1 • F.fieldAt (floerTS y) a c))
    have hdDw : dD w = A (dχc w) + DA (U₀c w, Uc w) (e.symm (χ y)) := rfl
    have hco : FloerHamiltonianConvention.trajectory.coeff = -1 := rfl
    have hts : floerTS y = (y 0, y 1) := rfl
    rw [hdchi, hcol0, hcol1, hchi, hdDw, hco, hts]
    simp only [neg_smul, one_smul, ← sub_eq_add_neg]
  unfold floerPulledCoords floerPulledValue Psi
  change e (ContinuousLinearMap.inverse (cPhi F₁ R P₀ a e (f, θ))
      (((1 / 2 : ℝ) • (cT F₁ R a e (floerTS (planeDir d)) (f, θ) +
        (jθ F₁ (f, θ)).comp
          (cT F₁ R a e (cylinderRotation (floerTS (planeDir d))) (f, θ)))) g)) =
    e (ContinuousLinearMap.inverse (floerChartComplexTransport R a
        (floerChartJ (P₀.J (y 1)) a c0) (F.complexAt (y 1) a c) c0 c)
      (cylinderProject (F.complexAt (y 1) a c)
        (floerPrincipalTensor C .trajectory a (floerTS y) c (A (e.symm (χ y))) Uc dD)
        (floerTS (planeDir d))))
  rw [hPhi, ej]
  refine congrArg e (congrArg _ ?_)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hT, hT]
  rfl

end Ident

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
