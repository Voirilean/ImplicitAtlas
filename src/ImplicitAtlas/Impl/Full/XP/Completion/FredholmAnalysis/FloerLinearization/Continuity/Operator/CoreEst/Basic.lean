import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Abstract
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Data
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift

/-! The variation of the pulled-back coefficients (C.13.2): `FloerPulledDifferenceEstimate`. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (unitMultiIndex unit_weakDeriv jet_shift)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (phat domD phat_apply from_to complex_apply two_exp sob_sub sob_res enorm_res enorm_real
    enorm_ne sob_mono enorm_mono smooth_sob sob_congr norm_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (toCoords_fromCoords)
open scoped Manifold ContDiff Topology ENNReal

/-! ### Weak derivatives of one order less -/

theorem deriv_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {w g : PlaneCoord → ℝ}
    (hw : IsChartSobolev U (m + 1) 2 w) (i : Fin 2) (hg : chartWeakDeriv U (planeDir i) w g) :
    IsChartSobolev U m 2 g ∧ chartSobolevENorm U m 2 g ≤ chartSobolevENorm U (m + 1) 2 w := by
  have hw' := hw
  obtain ⟨G, hG⟩ := hw'
  have h1 : G (unitMultiIndex i) =ᵐ[volume.restrict U] g :=
    extWd_unique hU (unit_weakDeriv (Nat.succ_pos m) hG i) hg
  have hs := jet_shift hU two_exp hG i
  have h2 : IsChartSobolev U m 2 (G (unitMultiIndex i)) := ⟨_, hs.1⟩
  have h3 := sob_congr h1 h2
  refine ⟨h3, ?_⟩
  rw [enorm_real hU h3, enorm_real hU hw, ← norm_congr h1]
  exact ENNReal.ofReal_le_ofReal hs.2

theorem deriv_diff_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {w w' g g' : PlaneCoord → ℝ}
    (hw : IsChartSobolev U (m + 1) 2 w) (hw' : IsChartSobolev U (m + 1) 2 w') (i : Fin 2)
    (hg : chartWeakDeriv U (planeDir i) w g) (hg' : chartWeakDeriv U (planeDir i) w' g') :
    chartSobolevENorm U m 2 (fun y => g y - g' y) ≤
      chartSobolevENorm U (m + 1) 2 (fun y => w y - w' y) := by
  have hsub := sob_sub hU hw hw'
  obtain ⟨G, hG⟩ := hw
  obtain ⟨G', hG'⟩ := hw'
  have hH : HasChartWeakJet U (m + 1) 2 (fun y => w y - w' y)
      (fun ab y => G ab y - G' ab y) := fun ab hab =>
    ⟨FloerEndMap.Topo.word_sub hU _ _ _ _ _ (hG ab hab).1 (hG' ab hab).1,
      (hG ab hab).2.sub (hG' ab hab).2⟩
  have h1 : G (unitMultiIndex i) =ᵐ[volume.restrict U] g :=
    extWd_unique hU (unit_weakDeriv (Nat.succ_pos m) hG i) hg
  have h1' : G' (unitMultiIndex i) =ᵐ[volume.restrict U] g' :=
    extWd_unique hU (unit_weakDeriv (Nat.succ_pos m) hG' i) hg'
  have h12 : (fun y => G (unitMultiIndex i) y - G' (unitMultiIndex i) y)
      =ᵐ[volume.restrict U] fun y => g y - g' y := h1.sub h1'
  have hs := jet_shift hU two_exp hH i
  have h2 : IsChartSobolev U m 2
      (fun y => G (unitMultiIndex i) y - G' (unitMultiIndex i) y) := ⟨_, hs.1⟩
  have h3 := sob_congr h12 h2
  rw [enorm_real hU h3, enorm_real hU hsub, ← norm_congr h12]
  exact ENNReal.ofReal_le_ofReal hs.2

/-- Continuous representatives of the first weak derivatives. -/
theorem deriv_reps {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (hm : 5 ≤ m) {n : ℕ}
    {w : PlaneCoord → Fin n → ℝ} (hw : IsChartSobolevVec U (m + 1) 2 w) :
    ∃ R : Fin 2 → PlaneCoord → Fin n → ℝ, (∀ i q, ContinuousOn (fun y => R i y q) U) ∧
      (∀ i q, IsChartSobolev U m 2 (fun y => R i y q)) ∧
      (∀ i q, chartWeakDeriv U (planeDir i) (fun y => w y q) (fun y => R i y q)) := by
  have h : ∀ (i : Fin 2) (q : Fin n), ∃ R : PlaneCoord → ℝ, ContinuousOn R U ∧
      IsChartSobolev U m 2 R ∧ chartWeakDeriv U (planeDir i) (fun y => w y q) R := by
    intro i q
    obtain ⟨G, hG⟩ := hw q
    have hs := jet_shift hU two_exp hG i
    have hc : ChartSobolevPointwiseCondition m 0 2 := by
      unfold ChartSobolevPointwiseCondition
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have h5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
      rw [h2, Nat.cast_zero]
      linarith
    obtain ⟨R, hR, hae⟩ := representativeEmbedding U hU m 0 2 two_exp hc _ ⟨_, hs.1⟩
    refine ⟨R, hR.continuousOn, sob_congr hae ⟨_, hs.1⟩, ?_⟩
    have hd := unit_weakDeriv (Nat.succ_pos m) hG i
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.weak_congr
      hU hd (EventuallyEq.refl _ _) hae
  choose R hc hs hd using h
  exact ⟨fun i y q => R i q y, fun i q => hc i q, fun i q => hs i q, fun i q => hd i q⟩

/-! ### Components of the packed data -/

theorem sob_packF {U : Set PlaneCoord} {n k : ℕ} (ts : PlaneCoord → Fin 2 → ℝ)
    (blk : PlaneCoord → Fin 6 → Fin n → ℝ) (h1 : ∀ j, IsChartSobolev U k 2 (fun y => ts y j))
    (h2 : ∀ b q, IsChartSobolev U k 2 (fun y => blk y b q)) (i : Fin (fDim n)) :
    IsChartSobolev U k 2 (fun y => packF (ts y) (blk y) i) := by
  obtain ⟨s, rfl⟩ := (fIx n).surjective i
  rcases s with j | ⟨b, q⟩
  · have e : (fun y => packF (ts y) (blk y) (fIx n (Sum.inl j))) = fun y => ts y j :=
      funext fun y => packF_ts _ _ j
    rw [e]
    exact h1 j
  · have e : (fun y => packF (ts y) (blk y) (fIx n (Sum.inr (b, q)))) = fun y => blk y b q :=
      funext fun y => packF_blk _ _ b q
    rw [e]
    exact h2 b q

theorem cont_packF {U : Set PlaneCoord} {n : ℕ} (ts : PlaneCoord → Fin 2 → ℝ)
    (blk : PlaneCoord → Fin 6 → Fin n → ℝ) (h1 : ∀ j, ContinuousOn (fun y => ts y j) U)
    (h2 : ∀ b q, ContinuousOn (fun y => blk y b q) U) :
    ContinuousOn (fun y => packF (ts y) (blk y)) U := by
  refine continuousOn_pi.2 fun i => ?_
  obtain ⟨s, rfl⟩ := (fIx n).surjective i
  rcases s with j | ⟨b, q⟩
  · simp only [packF_ts]
    exact h1 j
  · simp only [packF_blk]
    exact h2 b q

theorem sum_packF_sub (U : Set PlaneCoord) {n k : ℕ} (ts : PlaneCoord → Fin 2 → ℝ)
    (blk blk' : PlaneCoord → Fin 6 → Fin n → ℝ) :
    (∑ i : Fin (fDim n), chartSobolevENorm U k 2
        (fun y => packF (ts y) (blk y) i - packF (ts y) (blk' y) i)) =
      ∑ b, ∑ q, chartSobolevENorm U k 2 (fun y => blk y b q - blk' y b q) := by
  rw [← (fIx n).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∀ j : Fin 2, chartSobolevENorm U k 2
      (fun y => packF (ts y) (blk y) (fIx n (Sum.inl j)) -
        packF (ts y) (blk' y) (fIx n (Sum.inl j))) = 0 := fun j => by
    simp only [packF_ts, sub_self]
    exact FloerEndMap.Topo.enorm_zero U
  simp only [h0, Finset.sum_const_zero, zero_add, packF_blk]

theorem sum_packG (U : Set PlaneCoord) {n k : ℕ} (blk : PlaneCoord → Fin 3 → Fin n → ℝ) :
    (∑ i : Fin (gDim n), chartSobolevENorm U k 2 (fun y => packG (blk y) i)) =
      ∑ j, ∑ q, chartSobolevENorm U k 2 (fun y => blk y j q) := by
  rw [← (gIx n).sum_comp, Fintype.sum_prod_type]
  simp only [packG_blk]

theorem sob_packG {U : Set PlaneCoord} {n k : ℕ} (blk : PlaneCoord → Fin 3 → Fin n → ℝ)
    (h : ∀ j q, IsChartSobolev U k 2 (fun y => blk y j q)) (i : Fin (gDim n)) :
    IsChartSobolev U k 2 (fun y => packG (blk y) i) := by
  obtain ⟨s, rfl⟩ := (gIx n).surjective i
  obtain ⟨j, q⟩ := s
  have e : (fun y => packG (blk y) (gIx n (j, q))) = fun y => blk y j q :=
    funext fun y => packG_blk _ j q
  rw [e]
  exact h j q

/-! ### Invertibility of the complex part at the reference data -/

theorem cPhi_equiv (F : FloerCylinderInput) (R : FloerRealTransport F.target)
    (J₀ : AlmostComplexStructure F.target.I F.target.M) (s : ℝ) (a x₀ x : F.target.M)
    (hx₀ : x₀ ∈ (extChartAt F.target.I a).source) (hx : x ∈ (extChartAt F.target.I a).source)
    (hb : Function.Bijective (R.complexMap J₀ (F.path.J s) x₀ x)) :
    ∃ g : F.target.E ≃L[ℝ] F.target.E, (g : F.target.E →L[ℝ] F.target.E) =
      floerChartComplexTransport R a (floerChartJ J₀ a (extChartAt F.target.I a x₀))
        (F.complexAt s a (extChartAt F.target.I a x))
        (extChartAt F.target.I a x₀) (extChartAt F.target.I a x) := by
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  set B := floerChartComplexTransport R a (floerChartJ J₀ a (extChartAt F.target.I a x₀))
    (F.complexAt s a (extChartAt F.target.I a x))
    (extChartAt F.target.I a x₀) (extChartAt F.target.I a x) with hB
  have happ : ∀ w : F.target.E, B (F.target.toCoords a x₀ w) =
      F.target.toCoords a x (R.complexMap J₀ (F.path.J s) x₀ x w) := by
    intro w
    have hA : ∀ v : F.target.E,
        floerChartTransport R a (extChartAt F.target.I a x₀) (extChartAt F.target.I a x)
          (F.target.toCoords a x₀ v) = F.target.toCoords a x (R.map x₀ x v) :=
      fun v => phat_apply F R a x₀ x hx₀ hx v
    have hJ₀ : floerChartJ J₀ a (extChartAt F.target.I a x₀) (F.target.toCoords a x₀ w) =
        F.target.toCoords a x₀ ((J₀.endo x₀ : F.target.E →L[ℝ] F.target.E) w) := by
      unfold floerChartJ
      rw [(extChartAt F.target.I a).left_inv hx₀]
      change F.target.toCoords a x₀ ((J₀.endo x₀ : F.target.E →L[ℝ] F.target.E)
        (F.target.fromCoords a x₀ (F.target.toCoords a x₀ w))) = _
      rw [from_to F a x₀ hx₀]
    have hJ₁ : ∀ v : F.target.E,
        F.complexAt s a (extChartAt F.target.I a x) (F.target.toCoords a x v) =
          F.target.toCoords a x (((F.path.J s).endo x : F.target.E →L[ℝ] F.target.E) v) :=
      fun v => complex_apply F s a x hx v
    rw [hB]
    unfold floerChartComplexTransport FloerRealTransport.complexMap
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, _root_.map_smul, map_sub]
    rw [hA w, hJ₀, hA, hJ₁]
    rfl
  have hsurj : Function.Surjective B := by
    intro z
    obtain ⟨w, hw⟩ := hb.2 (F.target.fromCoords a x z)
    refine ⟨F.target.toCoords a x₀ w, ?_⟩
    rw [happ, hw]
    exact toCoords_fromCoords F a x hx z
  have hinj : Function.Injective B :=
    (LinearMap.injective_iff_surjective (f := (B : F.target.E →ₗ[ℝ] F.target.E))).2 hsurj
  exact ⟨(LinearEquiv.ofBijective (B : F.target.E →ₗ[ℝ] F.target.E)
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

/-! ### The estimate -/

theorem proved : FloerPulledDifferenceEstimate := by
  intro T p q k δ R P₀ P₁ hP₁ u₀ u₁ hu₀ hu₁ hdiag hbij a V V' hV hV' hVV' hV'c h0V h1V n e ε hε
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  have hk : 6 ≤ k := hP₁.1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 5 ≤ m := by omega
  rw [Nat.add_sub_cancel]
  let F₁ : FloerCylinderInput := inpt P₁ u₁ hP₁
  -- the nested sets
  obtain ⟨ρ, hρ, hρV⟩ := hVV'.1.exists_cthickening_subset_open hV' hVV'.2
  let U1 : Set PlaneCoord := thickening (ρ / 4) (closure V)
  let U2 : Set PlaneCoord := thickening (ρ / 2) (closure V)
  let U3 : Set PlaneCoord := thickening (3 * ρ / 4) (closure V)
  have hU1 : IsOpen U1 := isOpen_thickening
  have hU2 : IsOpen U2 := isOpen_thickening
  have hU3 : IsOpen U3 := isOpen_thickening
  have hnest : ∀ r s : ℝ, 0 ≤ r → r < s →
      IsChartRelCompact (thickening r (closure V)) (thickening s (closure V)) := by
    intro r s hr hrs
    have hc : closure (thickening r (closure V)) ⊆ cthickening r (closure V) :=
      closure_thickening_subset_cthickening _ _
    exact ⟨(hVV'.1.cthickening).of_isClosed_subset isClosed_closure hc,
      hc.trans (cthickening_subset_thickening' (by linarith) hrs _)⟩
  have h1 : IsChartRelCompact V U1 :=
    ⟨hVV'.1, self_subset_thickening (by linarith) _⟩
  have h2 : IsChartRelCompact U1 U2 := hnest _ _ (by linarith) (by linarith)
  have h3 : IsChartRelCompact U2 U3 := hnest _ _ (by linarith) (by linarith)
  have hU3V' : closure U3 ⊆ V' :=
    (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_mono (by linarith) _).trans hρV)
  have hU3c : IsCompact (closure U3) :=
    (hVV'.1.cthickening).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have h3V' : U3 ⊆ V' := subset_closure.trans hU3V'
  have h23 : U2 ⊆ U3 := subset_closure.trans h3.2
  have h13 : U1 ⊆ U3 := (subset_closure.trans h2.2).trans h23
  have hV1 : V ⊆ U1 := subset_closure.trans h1.2
  have hVV : V ⊆ V' := (hV1.trans h13).trans h3V'
  have h1V' : U1 ⊆ V' := h13.trans h3V'
  -- coordinates of the maps
  have hsrc : ∀ (u : FloerCylinderMap T p q), u.inPatch a V' → ∀ y ∈ V',
      u.outward true y ∈ (extChartAt T.I a).source := fun u hu y hy => hu (subset_closure hy)
  have hcont : ∀ (u : FloerCylinderMap T p q), u.inPatch a V' →
      ContinuousOn (u.coord a e) V' := by
    intro u hu
    have hout : Continuous (u.outward true) := by
      unfold FloerCylinderMap.outward
      simp only [if_true]
      refine u.u.continuous.comp (Continuous.prod_mk ?_ (EuclideanSpace.proj (𝕜 := ℝ)
        (1 : Fin 2)).continuous)
      exact continuous_quotient_mk'.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    exact e.continuous.comp_continuousOn
      ((continuousOn_extChartAt a).comp hout.continuousOn fun y hy => hsrc u hu y hy)
  have hsob : ∀ (u : FloerCylinderMap T p q), u.weighted (m + 1) δ → u.inPatch a V' →
      IsChartSobolevVec V' (m + 1) 2 (u.coord a e) := fun u hu hp =>
    hu.1 a V' hV' hV'c hp n e
  obtain ⟨R0, hR0c, hR0s, hR0d⟩ := deriv_reps hV' hm (hsob u₀ hu₀ h0V)
  obtain ⟨S, hSc, hSs, hSd⟩ := deriv_reps hV' hm (hsob u₁ hu₁ h1V)
  -- the data
  let ts : PlaneCoord → Fin 2 → ℝ := fun y => ![y 0, y 1]
  let blk₁ : PlaneCoord → Fin 6 → Fin n → ℝ := fun y =>
    ![u₀.coord a e y, u₁.coord a e y, R0 0 y, R0 1 y, S 0 y, S 1 y]
  let fa : PlaneCoord → Fin (fDim n) → ℝ := fun y => packF (ts y) (blk₁ y)
  have htsc : ∀ j : Fin 2, ContDiff ℝ ∞ (fun y : PlaneCoord => ts y j) := by
    intro j
    fin_cases j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have htss : ∀ j : Fin 2, IsChartSobolev U3 m 2 (fun y => ts y j) := fun j =>
    smooth_sob hU3 hU3c (htsc j) m
  have hres : ∀ {w : PlaneCoord → ℝ}, IsChartSobolev V' m 2 w → IsChartSobolev U3 m 2 w :=
    fun hw => sob_res hU3 h3V' hw
  have hdown : ∀ {w : PlaneCoord → ℝ}, IsChartSobolev V' (m + 1) 2 w →
      IsChartSobolev V' m 2 w := fun hw => sob_mono (Nat.le_succ m) hw
  have hblk₁ : ∀ b q, IsChartSobolev V' m 2 (fun y => blk₁ y b q) ∧
      ContinuousOn (fun y => blk₁ y b q) V' := by
    intro b q
    fin_cases b
    · exact ⟨hdown (hsob u₀ hu₀ h0V q), (continuous_apply q).comp_continuousOn (hcont u₀ h0V)⟩
    · exact ⟨hdown (hsob u₁ hu₁ h1V q), (continuous_apply q).comp_continuousOn (hcont u₁ h1V)⟩
    · exact ⟨hR0s 0 q, hR0c 0 q⟩
    · exact ⟨hR0s 1 q, hR0c 1 q⟩
    · exact ⟨hSs 0 q, hSc 0 q⟩
    · exact ⟨hSs 1 q, hSc 1 q⟩
  have hfas : ∀ i, IsChartSobolev U3 m 2 (fun y => fa y i) := fun i =>
    sob_packF ts blk₁ htss (fun b q => hres (hblk₁ b q).1) i
  have hfac : ContinuousOn fa U3 :=
    cont_packF ts blk₁ (fun j => (htsc j).continuous.continuousOn)
      (fun b q => (hblk₁ b q).2.mono h3V')
  -- the coefficient domain
  let Λ : (Fin (fDim n) → ℝ) →L[ℝ] (ℝ × ℝ) × T.E :=
    ((tsC 0).prod (tsC 1)).prod (ptC F₁ e 1)
  have hΛ : ∀ (y : PlaneCoord) (blk : Fin 6 → Fin n → ℝ) (x : T.E), blk 1 = e x →
      Λ (packF (ts y) blk) = ((y 0, y 1), x) := by
    intro y blk x hx
    have h1 : ptC F₁ e 1 (packF (ts y) blk) = x := by
      change e.symm (fblk 1 (packF (ts y) blk)) = x
      rw [fblk_packF, hx]
      exact e.symm_apply_apply x
    change ((tsC 0 (packF (ts y) blk), tsC 1 (packF (ts y) blk)),
      ptC F₁ e 1 (packF (ts y) blk)) = _
    rw [tsC_packF, tsC_packF, h1]
    rfl
  let Ω : Set ((ℝ × ℝ) × T.E) := jdom F₁ a
  have hΩ : IsOpen Ω := isOpen_jdom F₁ a
  let Θ₁ : (ℝ × ℝ) × T.E → Fin (jetDim F₁) → ℝ := fun z => jetIx F₁ (theta F₁ a z)
  have hΘ₁ : ContDiffOn ℝ ∞ Θ₁ Ω :=
    (jetIx F₁ : JetSpace F₁ →L[ℝ] (Fin (jetDim F₁) → ℝ)).contDiff.comp_contDiffOn
      (theta_smooth F₁ a)
  let W : Set (Fin (fDim n) → ℝ) :=
    Λ ⁻¹' Ω ∩ (fun F => (F, Θ₁ (Λ F))) ⁻¹' domZ F₁ R P₀ a e
  have hW : IsOpen W := by
    have hoo : IsOpen (Λ ⁻¹' Ω) := hΩ.preimage Λ.continuous
    have hc : ContinuousOn (fun F => (F, Θ₁ (Λ F))) (Λ ⁻¹' Ω) :=
      continuousOn_id.prod (hΘ₁.continuousOn.comp Λ.continuous.continuousOn fun _ h => h)
    exact hc.isOpen_inter_preimage hoo (isOpen_domZ F₁ R P₀ a e)
  have hfaW : ∀ y ∈ closure U2, fa y ∈ W := by
    intro y hy
    have hyV : y ∈ V' := h3V' (h3.2 hy)
    have hs0 := hsrc u₀ h0V y hyV
    have hs1 := hsrc u₁ h1V y hyV
    set x₀ : T.E := extChartAt T.I a (u₀.outward true y) with hx₀
    set x₁ : T.E := extChartAt T.I a (u₁.outward true y) with hx₁
    have ht0 : x₀ ∈ (extChartAt T.I a).target := (extChartAt T.I a).map_source hs0
    have ht1 : x₁ ∈ (extChartAt T.I a).target := (extChartAt T.I a).map_source hs1
    have hΛy : Λ (fa y) = ((y 0, y 1), x₁) := hΛ y (blk₁ y) x₁ rfl
    have hz : (((y 0, y 1), x₁) : (ℝ × ℝ) × T.E) ∈ Ω := ⟨mem_univ _, ht1⟩
    refine ⟨show Λ (fa y) ∈ Ω by rw [hΛy]; exact hz, ?_⟩
    change (fa y, Θ₁ (Λ (fa y))) ∈ domZ F₁ R P₀ a e
    rw [hΛy]
    set pr : Arg F₁ (n := n) := (fa y, Θ₁ ((y 0, y 1), x₁)) with hpr
    have hp0 : ptC F₁ e 0 (fa y) = x₀ := by
      change e.symm (fblk 0 (packF (ts y) (blk₁ y))) = x₀
      rw [fblk_packF]
      exact e.symm_apply_apply x₀
    have hp1 : ptC F₁ e 1 (fa y) = x₁ := by
      change e.symm (fblk 1 (packF (ts y) (blk₁ y))) = x₁
      rw [fblk_packF]
      exact e.symm_apply_apply x₁
    have hpts : pts F₁ e pr = (x₀, x₁) := Prod.ext hp0 hp1
    have hsm : tsC 1 (fa y) = y 1 := by
      change tsC 1 (packF (ts y) (blk₁ y)) = y 1
      rw [tsC_packF]
      rfl
    have hj : jθ F₁ pr = F₁.complexAt (y 1) a x₁ := by
      unfold jθ
      have : (jetIx F₁).symm pr.2 = theta F₁ a ((y 0, y 1), x₁) :=
        (jetIx F₁).symm_apply_apply _
      rw [this]
      rfl
    have hl0 : (extChartAt T.I a).symm x₀ = u₀.outward true y :=
      (extChartAt T.I a).left_inv hs0
    have hl1 : (extChartAt T.I a).symm x₁ = u₁.outward true y :=
      (extChartAt T.I a).left_inv hs1
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts]
      refine ⟨ht0, ht1, ?_⟩
      change ((extChartAt T.I a).symm x₀, (extChartAt T.I a).symm x₁) ∈ R.diagNbhd
      rw [hl0, hl1]
      exact hdiag y
    · rw [hpts, hj]
      exact Connection.exists_equiv F₁ (y 1) a ht1
    · have hPhi : cPhi F₁ R P₀ a e pr = floerChartComplexTransport R a
          (floerChartJ (P₀.J (y 1)) a x₀) (F₁.complexAt (y 1) a x₁) x₀ x₁ := by
        have hA : cA F₁ R a e pr = floerChartTransport R a x₀ x₁ := by
          unfold cA
          rw [hpts]
          rfl
        have hJ0 : cJ0 F₁ P₀ a e pr = floerChartJ (P₀.J (y 1)) a x₀ := by
          unfold cJ0
          rw [hpts]
          change floerChartJ (P₀.J (tsC 1 (fa y))) a x₀ = _
          rw [hsm]
        unfold cPhi
        rw [hA, hj, hJ0]
        rfl
      rw [hPhi]
      exact cPhi_equiv F₁ R (P₀.J (y 1)) (y 1) a (u₀.outward true y) (u₁.outward true y)
        hs0 hs1 (hbij y)
  -- the abstract estimate in the two directions
  have hε3 : 0 < ε / 3 := by linarith
  have hmain := fun d : Fin 2 =>
    coeff_close
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.local_continuity
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.proved
      (m := m) (by omega) V U1 U2 U3 hV hU1 hU2 hU3 h1 h2 h3 fa hfac hfas W hW hfaW Λ Ω hΩ
      (fun F hF => hF.1) Θ₁ hΘ₁ (domZ F₁ R P₀ a e) (isOpen_domZ F₁ R P₀ a e)
      (fun F hF => hF.2) (Psi F₁ R P₀ a e (floerTS (planeDir d)))
      (Psi_smooth F₁ R P₀ a e _) (ε / 3) hε3
  choose η δc K hη hδc hK hKΩ hest using hmain
  set η0 : ℝ := min (η 0) (η 1) with hη0
  set δ0 : ℝ := min (δc 0) (δc 1) with hδ0
  have hη0p : 0 < η0 := lt_min (hη 0) (hη 1)
  have hδ0p : 0 < δ0 := lt_min (hδc 0) (hδc 1)
  have hηd : ∀ d : Fin 2, η0 ≤ η d := fun d => by
    fin_cases d
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hδd : ∀ d : Fin 2, δ0 ≤ δc d := fun d => by
    fin_cases d
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hKd : ∀ d : Fin 2, K d ⊆ K 0 ∪ K 1 := fun d => by
    fin_cases d
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨Sj, hSj, hjets⟩ := jets_close P₁ u₁ hP₁ a m (K 0 ∪ K 1) ((hK 0).union (hK 1))
    (fun z hz => by
      rcases hz with h | h
      · exact (hKΩ 0 h).2
      · exact (hKΩ 1 h).2) δ0 hδ0p
  set η2 : ℝ := η0 / (3 * n + 1) with hη2
  have hn1 : (0 : ℝ) < 3 * n + 1 := by positivity
  have hη2p : 0 < η2 := div_pos hη0p hn1
  have hη2le : 3 * (n * η2) ≤ η0 := by
    rw [hη2, mul_div_assoc', mul_div_assoc', div_le_iff₀ hn1]
    nlinarith
  let core : Set (FloerPair T p q) := {z | z.2.inPatch a V' ∧ ∀ i,
    chartSobolevENorm V' (m + 1) 2 (fun y => z.2.coord a e y i - u₁.coord a e y i) <
      ENNReal.ofReal η2}
  have hcore : FloerBasic (m + 1) δ (fun _ => Set.univ) 0 core :=
    FloerBasic.core u₁ hu₁ a V' hV' hV'c h1V n e η2 hη2p
  have hcore1 : (P₁, u₁) ∈ core := by
    refine ⟨h1V, fun i => ?_⟩
    simp only [sub_self]
    rw [FloerEndMap.Topo.enorm_zero]
    exact ENNReal.ofReal_pos.2 hη2p
  classical
  refine ⟨insert core Sj, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.1 hs with rfl | h
    · exact ⟨hcore, hcore1⟩
    · exact hSj s h
  intro P hP u hu hmem huV hd C C₁ χ U₀ U U₁ dχ hχ hU₀ hU hU₁ hdχ d
  have hc := hmem core (Finset.mem_insert_self _ _)
  have hjet := hjets P hP u (fun s hs => hmem s (Finset.mem_insert_of_mem hs))
  obtain ⟨Ru, hRc, hRs, hRd⟩ := deriv_reps hV' hm (hsob u hu huV)
  let F : FloerCylinderInput := inpt P u hP
  let blk : PlaneCoord → Fin 6 → Fin n → ℝ := fun y =>
    ![u₀.coord a e y, u.coord a e y, R0 0 y, R0 1 y, Ru 0 y, Ru 1 y]
  let f : PlaneCoord → Fin (fDim n) → ℝ := fun y => packF (ts y) (blk y)
  let Θ : (ℝ × ℝ) × T.E → Fin (jetDim F₁) → ℝ := fun z => jetIx F₁ (theta F a z)
  have hΘ : ContDiffOn ℝ ∞ Θ Ω :=
    (jetIx F₁ : JetSpace F₁ →L[ℝ] (Fin (jetDim F₁) → ℝ)).contDiff.comp_contDiffOn
      (theta_smooth F a)
  have hblk : ∀ b q, IsChartSobolev V' m 2 (fun y => blk y b q) ∧
      ContinuousOn (fun y => blk y b q) V' := by
    intro b q
    fin_cases b
    · exact ⟨hdown (hsob u₀ hu₀ h0V q), (continuous_apply q).comp_continuousOn (hcont u₀ h0V)⟩
    · exact ⟨hdown (hsob u hu huV q), (continuous_apply q).comp_continuousOn (hcont u huV)⟩
    · exact ⟨hR0s 0 q, hR0c 0 q⟩
    · exact ⟨hR0s 1 q, hR0c 1 q⟩
    · exact ⟨hRs 0 q, hRc 0 q⟩
    · exact ⟨hRs 1 q, hRc 1 q⟩
  have hfs : ∀ i, IsChartSobolev U3 m 2 (fun y => f y i) := fun i =>
    sob_packF ts blk htss (fun b q => hres (hblk b q).1) i
  have hfc : ContinuousOn f U3 :=
    cont_packF ts blk (fun j => (htsc j).continuous.continuousOn)
      (fun b q => (hblk b q).2.mono h3V')
  have hfd : ∀ i, IsChartSobolev U3 m 2 (fun y => f y i - fa y i) := fun i =>
    sob_sub hU3 (hfs i) (hfas i)
  -- the difference of the data is small
  have hfn : (∑ i, chartSobolevENorm U3 m 2 (fun y => f y i - fa y i)) ≤
      ENNReal.ofReal η0 := by
    have e1 : (∑ i, chartSobolevENorm U3 m 2 (fun y => f y i - fa y i)) =
        ∑ b, ∑ q, chartSobolevENorm U3 m 2 (fun y => blk y b q - blk₁ y b q) :=
      sum_packF_sub U3 ts blk blk₁
    have hcq : ∀ q, chartSobolevENorm V' (m + 1) 2
        (fun y => u.coord a e y q - u₁.coord a e y q) ≤ ENNReal.ofReal η2 := fun q =>
      (hc.2 q).le
    have hsubV : ∀ q, IsChartSobolev V' (m + 1) 2
        (fun y => u.coord a e y q - u₁.coord a e y q) := fun q =>
      sob_sub hV' (hsob u hu huV q) (hsob u₁ hu₁ h1V q)
    have b1 : ∀ q, chartSobolevENorm U3 m 2 (fun y => u.coord a e y q - u₁.coord a e y q) ≤
        ENNReal.ofReal η2 := fun q =>
      ((enorm_mono (Nat.le_succ m) _).trans (enorm_res hV' hU3 h3V' (hsubV q))).trans (hcq q)
    have b2 : ∀ (i : Fin 2) q, chartSobolevENorm U3 m 2 (fun y => Ru i y q - S i y q) ≤
        ENNReal.ofReal η2 := fun i q =>
      ((enorm_res hV' hU3 h3V' (sob_sub hV' (hRs i q) (hSs i q))).trans
        (deriv_diff_le hV' (hsob u hu huV q) (hsob u₁ hu₁ h1V q) i (hRd i q) (hSd i q))).trans
          (hcq q)
    have hz : ∀ w : PlaneCoord → ℝ, chartSobolevENorm U3 m 2 (fun y => w y - w y) = 0 :=
      fun w => by
        simp only [sub_self]
        exact FloerEndMap.Topo.enorm_zero U3
    have hsum : ∀ g : Fin n → ℝ≥0∞, (∀ q, g q ≤ ENNReal.ofReal η2) →
        (∑ q, g q) ≤ ENNReal.ofReal (n * η2) := by
      intro g hg
      refine (Finset.sum_le_sum fun q _ => hg q).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    have s0 : (∑ q, chartSobolevENorm U3 m 2 (fun y => blk y 0 q - blk₁ y 0 q)) = 0 :=
      Finset.sum_eq_zero fun q _ => hz (fun y => u₀.coord a e y q)
    have s2 : (∑ q, chartSobolevENorm U3 m 2 (fun y => blk y 2 q - blk₁ y 2 q)) = 0 :=
      Finset.sum_eq_zero fun q _ => hz (fun y => R0 0 y q)
    have s3 : (∑ q, chartSobolevENorm U3 m 2 (fun y => blk y 3 q - blk₁ y 3 q)) = 0 :=
      Finset.sum_eq_zero fun q _ => hz (fun y => R0 1 y q)
    have s1 : (∑ q, chartSobolevENorm U3 m 2 (fun y => blk y 1 q - blk₁ y 1 q)) ≤
        ENNReal.ofReal (n * η2) := hsum _ b1
    have s4 : (∑ q, chartSobolevENorm U3 m 2 (fun y => blk y 4 q - blk₁ y 4 q)) ≤
        ENNReal.ofReal (n * η2) := hsum _ (b2 0)
    have s5 : (∑ q, chartSobolevENorm U3 m 2 (fun y => blk y 5 q - blk₁ y 5 q)) ≤
        ENNReal.ofReal (n * η2) := hsum _ (b2 1)
    rw [e1, Fin.sum_univ_six, s0, s2, s3, zero_add, add_zero, add_zero]
    refine (add_le_add (add_le_add s1 s4) s5).trans ?_
    have h0 : (0 : ℝ) ≤ n * η2 := mul_nonneg (Nat.cast_nonneg n) hη2p.le
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (add_nonneg h0 h0) h0]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hη2le)
    ring
  -- the reference section and its derivatives
  let gb : PlaneCoord → Fin 3 → Fin n → ℝ := fun y => ![χ y, dχ 0 y, dχ 1 y]
  let g : PlaneCoord → Fin (gDim n) → ℝ := fun y => packG (gb y)
  have hdχs : ∀ (i : Fin 2) q, IsChartSobolev V' m 2 (fun y => dχ i y q) ∧
      chartSobolevENorm V' m 2 (fun y => dχ i y q) ≤
        chartSobolevENorm V' (m + 1) 2 (fun y => χ y q) := fun i q =>
    deriv_le hV' (hχ q) i (hdχ i q)
  have hgb : ∀ j q, IsChartSobolev U1 m 2 (fun y => gb y j q) ∧
      chartSobolevENorm U1 m 2 (fun y => gb y j q) ≤
        chartSobolevENorm V' (m + 1) 2 (fun y => χ y q) := by
    intro j q
    have hdχU : ∀ i : Fin 2, IsChartSobolev U1 m 2 (fun y => dχ i y q) ∧
        chartSobolevENorm U1 m 2 (fun y => dχ i y q) ≤
          chartSobolevENorm V' (m + 1) 2 (fun y => χ y q) := fun i =>
      ⟨sob_res hU1 h1V' (hdχs i q).1,
        (enorm_res hV' hU1 h1V' (hdχs i q).1).trans (hdχs i q).2⟩
    fin_cases j
    · exact ⟨sob_res hU1 h1V' (hdown (hχ q)),
        (enorm_mono (Nat.le_succ m) _).trans (enorm_res hV' hU1 h1V' (hχ q))⟩
    · exact hdχU 0
    · exact hdχU 1
  have hgs : ∀ i, IsChartSobolev U1 m 2 (fun y => g y i) := fun i =>
    sob_packG gb (fun j q => (hgb j q).1) i
  have hX : (∑ i, chartSobolevENorm U1 m 2 (fun y => g y i)) ≤
      ENNReal.ofReal (3 * chartSobolevNormVec V' (m + 1) 2 χ) := by
    have e1 : (∑ i, chartSobolevENorm U1 m 2 (fun y => g y i)) =
        ∑ j, ∑ q, chartSobolevENorm U1 m 2 (fun y => gb y j q) := sum_packG U1 gb
    have hXq : (∑ q, chartSobolevENorm V' (m + 1) 2 (fun y => χ y q)) =
        ENNReal.ofReal (chartSobolevNormVec V' (m + 1) 2 χ) := by
      unfold chartSobolevNormVec
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun i _ => show 0 ≤ chartSobolevNorm V' (m + 1) 2 (fun x => χ x i) from
          ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun q _ => enorm_real hV' (hχ q)
    have h3 : ENNReal.ofReal (3 * chartSobolevNormVec V' (m + 1) 2 χ) =
        ∑ _j : Fin 3, ENNReal.ofReal (chartSobolevNormVec V' (m + 1) 2 χ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [e1, h3]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hXq]
    exact Finset.sum_le_sum fun q _ => (hgb j q).2
  -- apply the abstract estimate
  have happ := hest d f Θ hfc hfd (hfn.trans (ENNReal.ofReal_le_ofReal (hηd d))) hΘ
    (fun j l hl z hz => (hjet j l hl z (hKd d hz)).trans (hδd d)) g hgs
  obtain ⟨hmem1, hbound⟩ := happ
  set cc : PlaneCoord → Fin n → ℝ := fun y =>
    Psi F₁ R P₀ a e (floerTS (planeDir d)) (f y, Θ (Λ (f y))) (g y) -
      Psi F₁ R P₀ a e (floerTS (planeDir d)) (fa y, Θ₁ (Λ (fa y))) (g y) with hcc
  -- identification with the given representatives
  have haeV : ∀ (w w' : PlaneCoord → Fin n → ℝ),
      (∀ q, (fun y => w y q) =ᵐ[volume.restrict V'] fun y => w' y q) →
      ∀ᵐ y ∂volume.restrict V, w y = w' y := by
    intro w w' h
    have : ∀ᵐ y ∂volume.restrict V', ∀ q, w y q = w' y q := ae_all_iff.2 h
    exact (ae_restrict_of_ae_restrict_of_subset hVV this).mono fun y hy => funext hy
  have hae0 : ∀ i : Fin 2, ∀ᵐ y ∂volume.restrict V, U₀ i y = R0 i y := fun i =>
    haeV _ _ fun q => extWd_unique hV' (hU₀ i q) (hR0d i q)
  have haeu : ∀ i : Fin 2, ∀ᵐ y ∂volume.restrict V, U i y = Ru i y := fun i =>
    haeV _ _ fun q => extWd_unique hV' (hU i q) (hRd i q)
  have hae1 : ∀ i : Fin 2, ∀ᵐ y ∂volume.restrict V, U₁ i y = S i y := fun i =>
    haeV _ _ fun q => extWd_unique hV' (hU₁ i q) (hSd i q)
  have hdiff : ∀ᵐ y ∂volume.restrict V,
      floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y -
        floerPulledCoords C₁ R P₀ u₀ a e U₀ U₁ χ dχ d y = cc y := by
    filter_upwards [ae_restrict_mem hV.measurableSet, ae_all_iff.2 hae0, ae_all_iff.2 haeu,
      ae_all_iff.2 hae1] with y hy h0 h1' h2'
    have hyV : y ∈ V' := hVV hy
    have hs0 := hsrc u₀ h0V y hyV
    have hsu := hsrc u huV y hyV
    have hs1 := hsrc u₁ h1V y hyV
    have e0 : (fun i => U₀ i y) = fun i => R0 i y := funext h0
    have e1 : (fun i => U i y) = fun i => Ru i y := funext h1'
    have e2 : (fun i => U₁ i y) = fun i => S i y := funext h2'
    have r1 : floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y =
        floerPulledCoords C R P₀ u₀ a e R0 Ru χ dχ d y := by
      unfold floerPulledCoords
      rw [e0, e1]
    have r2 : floerPulledCoords C₁ R P₀ u₀ a e U₀ U₁ χ dχ d y =
        floerPulledCoords C₁ R P₀ u₀ a e R0 S χ dχ d y := by
      unfold floerPulledCoords
      rw [e0, e2]
    have i1 := Psi_identify R P₀ P₁ u₀ u₁ hP₁ a e P hP u C R0 Ru dχ χ d y hs0 hsu
    have i2 := Psi_identify R P₀ P₁ u₀ u₁ hP₁ a e P₁ hP₁ u₁ C₁ R0 S dχ χ d y hs0 hs1
    have l1 : Λ (f y) = ((y 0, y 1), extChartAt T.I a (u.outward true y)) :=
      hΛ y (blk y) _ rfl
    have l2 : Λ (fa y) = ((y 0, y 1), extChartAt T.I a (u₁.outward true y)) :=
      hΛ y (blk₁ y) _ rfl
    rw [r1, r2, ← i1, ← i2, hcc]
    dsimp only
    rw [l1, l2]
    rfl
  have haecomp : ∀ q, (fun y => cc y q) =ᵐ[volume.restrict V] fun y =>
      (floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y -
        floerPulledCoords C₁ R P₀ u₀ a e U₀ U₁ χ dχ d y) q := fun q =>
    hdiff.mono fun y hy => (congrFun hy q).symm
  refine ⟨fun q => sob_congr (haecomp q) (hmem1 q), ?_⟩
  have hX0 : 0 ≤ chartSobolevNormVec V' (m + 1) 2 χ :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have e1 : chartSobolevNormVec V (m + 1 - 1) 2 (fun y =>
      floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y -
        floerPulledCoords C₁ R P₀ u₀ a e U₀ U₁ χ dχ d y) =
      (∑ q, chartSobolevENorm V m 2 (fun y => cc y q)).toReal := by
    rw [Nat.add_sub_cancel, ENNReal.toReal_sum (fun q _ => enorm_ne hV (hmem1 q))]
    exact Finset.sum_congr rfl fun q _ => (norm_congr (haecomp q)).symm
  have hfinal : (∑ q, chartSobolevENorm V m 2 (fun y => cc y q)) ≤
      ENNReal.ofReal (ε * chartSobolevNormVec V' (m + 1) 2 χ) := by
    refine hbound.trans ((mul_le_mul_left' hX _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hε3.le]
    congr 1
    ring
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal
  rw [ENNReal.toReal_ofReal (mul_nonneg hε.le hX0),
    ENNReal.toReal_sum (fun q _ => enorm_ne hV (hmem1 q))] at hfin
  unfold chartSobolevNormVec at hfin ⊢
  refine le_trans (le_of_eq ?_) hfin
  exact Finset.sum_congr rfl fun q _ => (norm_congr (haecomp q)).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
