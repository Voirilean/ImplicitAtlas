import ImplicitAtlas.Impl.Full.GW.CokernelComparison.EllipticApriori

/-!
# Global `W^{k, p}` elliptic a priori estimate and relatively compact cover reduction

Glues `holo_local_wkp_smooth` over any relatively compact open subset `V' ⋐ M.H.core ic`,
proves a general `W^{m, p}` reduction from `H.core i` to finitely many relatively compact
sub-cores `V' l ⋐ H.core (ic l)`, and derives the global `W^{k, p}` elliptic a priori estimate
for `sobolevOp M c M.H k p hadm`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Glues `holo_local_wkp_smooth` over any relatively compact open `V' ⋐ M.H.core ic`. -/
theorem local_relCompact_wkp_smooth {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 < p) (ic : Fin M.H.count)
    {V' : Set PlaneCoord} (hV'o : IsOpen V') (hV'c : IsChartRelCompact V' (M.H.core ic)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Directions a, SmoothDirection a w →
      chartSobolevNormVec V' k (ENNReal.ofReal p) (fun x j => M.H.source w ic j x) ≤
        C * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
  classical
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  choose Ω B V_x Ψ Φ C_loc hΩo hBo hyB hBΩ hVxo hCloc hΨsm hΨinv hΨmaps hw_all using
    fun y : closure V' => holo_local_wkp_smooth M c k hk hp1 ic (hV'c.2 y.2)
  obtain ⟨t, ht⟩ := hV'c.1.elim_finite_subcover (fun y : closure V' => B y) hBo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyB ⟨y, hy⟩⟩)
  have hcov : V' ⊆ ⋃ l : t, B l.1 := fun y hy => by
    obtain ⟨x, hx, hyB'⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB'⟩
  obtain ⟨C_gl, hCgl, hgl⟩ := localPieces_uniform (κ := t) (ι := Fin M.H.dim) k p' hp
    V' hV'o (fun l => Ω l.1) (fun l => hΩo l.1)
    (fun l => Ψ l.1) (fun l => hΨsm l.1) (fun l => hΨinv l.1)
    (fun l => V_x l.1) (fun l => hVxo l.1) (fun l => hΨmaps l.1)
    (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩)
    (fun _ _ => (1 : Matrix (Fin M.H.dim) (Fin M.H.dim) ℝ))
    (fun _ _ => contDiffOn_const) hcov
  let C_tot : ℝ := C_gl * (∑ l : t, C_loc l.1) + 1
  have hCtot : 0 < C_tot := add_pos_of_nonneg_of_pos
    (mul_nonneg hCgl.le (Finset.sum_nonneg fun l _ => (hCloc l.1).le)) zero_lt_one
  refine ⟨C_tot, hCtot, fun w hw => ?_⟩
  have h1 := hgl (fun l x j => M.H.source w ic j (Φ l.1 x)) (fun l => (hw_all l.1 w hw).1)
    (fun y j => M.H.source w ic j y) (fun l j => (hw_all l.1 w hw).2.1 j)
  have h2 : ∑ l : t, chartSobolevNormVec (V_x l.1) k p' (fun x j => M.H.source w ic j (Φ l.1 x)) ≤
      (∑ l : t, C_loc l.1) * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ => (hw_all l.1 w hw).2.2
  have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source w) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hF_nn : 0 ≤ formNorm M.H k p (linearizedDbar c w) := by
    unfold formNorm Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc chartSobolevNormVec V' k p' (fun y j => M.H.source w ic j y)
      ≤ C_gl * ((∑ l : t, C_loc l.1) *
          (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hCgl.le)
    _ ≤ C_tot * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
        dsimp only [C_tot]; nlinarith

/-- Reduces `W^{m, p}(H.core i)` of any `H.source v` to a finite sum of `W^{m, p}(V' l)`
over relatively compact open subsets `V' l ⋐ H.core (ic l)`. -/
theorem cover_relCompact_reduction (H : Cover a) (i : Fin H.count) (m : ℕ) {p : ℝ} (hp1 : 1 < p) :
    ∃ (κ : Type) (_ : Fintype κ) (C : ℝ) (ic : κ → Fin H.count) (V' : κ → Set PlaneCoord),
      0 < C ∧ (∀ l, IsOpen (V' l) ∧ IsChartRelCompact (V' l) (H.core (ic l))) ∧
      ∀ v : Directions a, (∀ i' j, IsChartSobolev (H.core i') m (ENNReal.ofReal p) (H.source v i' j)) →
        chartSobolevNormVec (H.core i) m (ENNReal.ofReal p) (fun x j => H.source v i j x) ≤
          C * ∑ l : κ, chartSobolevNormVec (V' l) m (ENNReal.ofReal p) (fun x j => H.source v (ic l) j x) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : FiniteDimensional ℝ V := W.symp.finite
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have hpt : ∀ x ∈ closure (H.core i),
      ∃ (i₁ : Fin H.count) (Ω B V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
        (Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ),
        IsOpen Ω ∧ IsOpen B ∧ x ∈ B ∧ IsChartRelCompact B Ω ∧
        IsOpen V' ∧ IsChartRelCompact V' (H.core i₁) ∧
        (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧ MapsTo Φ Ω V' ∧
        (∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω) ∧
        ∀ (v : Directions a) (j : Fin H.dim) (y : PlaneCoord), y ∈ B →
          H.source v i j y = (Mat y).mulVec (fun j' => H.source v i₁ j' (Φ y)) j := by
    intro x hx
    have hx_t : x ∈ (H.coord i).target := (H.compact i).2 hx
    set z := (H.coord i).symm x
    obtain ⟨i₁, hz_s, hz_c⟩ := H.covers z
    let e := (H.coord i).symm.trans (H.coord i₁)
    obtain ⟨V', hV'o, hV'x, hV'c, hV'k⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen i₁) (singleton_subset_iff.2 hz_c)
    let Ω₀ := overlapDomain H H i₁ i
    have hΩ₀o : IsOpen Ω₀ := isOpen_overlapDomain H H i₁ i
    have hxΩ₀ : x ∈ Ω₀ := ⟨hx_t, hz_s, hz_c, H.fits i x hx⟩
    have hΩ₀_e : Ω₀ ⊆ e.source := fun y hy => ⟨hy.1, hy.2.1⟩
    let Ω := Ω₀ ∩ e ⁻¹' V'
    have hΩo : IsOpen Ω := (e.continuousOn.mono hΩ₀_e).isOpen_inter_preimage hΩ₀o hV'o
    have hxΩ : x ∈ Ω := ⟨hxΩ₀, hV'x rfl⟩
    obtain ⟨B, hBo, hBx, hBΩ, hBc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hΩo (singleton_subset_iff.2 hxΩ)
    obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H.coord i) (H.coord i₁)
      (H.inv i) (H.smooth i₁) (H.inv i₁) (H.smooth i) hΩo (inter_subset_left.trans hΩ₀_e)
    let τ : V → V := (chartAt V (H.center i)) ∘ (chartAt V (H.center i₁)).symm
    let gm : PlaneCoord → V := fun y => chartAt V (H.center i₁) (a.u (a.domain.curve.ν ((H.coord i).symm y)))
    let Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ := fun y j j' =>
      H.frame (fderiv ℝ τ (gm y) (H.frame.symm (Pi.single j' 1))) j
    have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω := fun r => by
      refine contDiffOn_pi.2 fun j => contDiffOn_pi.2 fun j' => ?_
      have hcd : ContDiffOn ℝ ∞ (fun y => Mat y j j') Ω := fun y hy => by
        have hy0 := hy.1
        have hfit1 : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i₁)).source := by
          have h := H.fits i₁ (H.coord i₁ ((H.coord i).symm y)) (subset_closure hy0.2.2.1)
          rwa [(H.coord i₁).left_inv hy0.2.1] at h
        have hgm : ContDiffAt ℝ ∞ gm y := contMDiffAt_iff_contDiffAt.1 <|
          ((contMDiffOn_chart (H := V) (x := H.center i₁)).contMDiffAt
            ((chartAt V (H.center i₁)).open_source.mem_nhds hfit1)).comp y
            (a.smooth.contMDiffAt.comp y ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy0.1)))
        have hA := ((chartTrans_contDiffAt hfit1 hy0.2.2.2).fderiv_right le_rfl).comp y hgm
        have hv := hA.clm_apply (contDiffAt_const (c := H.frame.symm (Pi.single j' (1 : ℝ))))
        exact ((contDiffAt_pi.1 (H.frame.contDiff.contDiffAt.comp y hv)) j).contDiffWithinAt
      exact hcd.of_le (WithTop.coe_le_coe.mpr le_top)
    refine ⟨i₁, Ω, B, V', e, Mat, hΩo, hBo, hBx rfl, ⟨hBc, hBΩ⟩, hV'o, ⟨hV'k, hV'c⟩,
      hΦsm, hΦinv, fun _ hy => hy.2, hMat_sm, fun v j y hyB => ?_⟩
    have hy0 : y ∈ Ω₀ := (hBΩ (subset_closure hyB)).1
    have hfit1 : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i₁)).source := by
      have h := H.fits i₁ (H.coord i₁ ((H.coord i).symm y)) (subset_closure hy0.2.2.1)
      rwa [(H.coord i₁).left_inv hy0.2.1] at h
    set w := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i₁))
      (a.u (a.domain.curve.ν ((H.coord i).symm y))) (v (a.domain.curve.ν ((H.coord i).symm y)))
    have htr := mfderiv_chartAt_eq_fderiv_trans hfit1 hy0.2.2.2 (v (a.domain.curve.ν ((H.coord i).symm y)))
    have hw_exp : w = ∑ j' : Fin H.dim, H.frame w j' • H.frame.symm (Pi.single j' 1) := by
      apply H.frame.injective; ext k₁
      rw [map_sum, Finset.sum_apply]
      simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul, H.frame.apply_symm_apply, Pi.single_apply]
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcm : ∀ j', H.source v i₁ j' (e y) = H.frame w j' := fun j' => by
      have hli : (H.coord i₁).symm (e y) = (H.coord i).symm y := (H.coord i₁).left_inv hy0.2.1
      unfold Cover.source Cover.components; dsimp only
      generalize (H.coord i₁).symm (e y) = z' at hli ⊢; subst hli; rfl
    calc H.source v i j y = H.frame (fderiv ℝ τ (gm y) w) j := by
          simp only [Cover.source, Cover.components, htr]; rfl
      _ = ∑ j' : Fin H.dim, H.frame w j' * Mat y j j' := by
          conv_lhs => rw [hw_exp]
          simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mat]
      _ = (Mat y).mulVec (fun j' => H.source v i₁ j' (e y)) j := by
          unfold Matrix.mulVec dotProduct
          refine Finset.sum_congr rfl fun j' _ => ?_; dsimp only; rw [hcm, mul_comm]
  choose i₁ Ω B V' Φ Mat hΩo hBo hBx hBΩ hV'o hV'rc hΦsm hΦinv hmaps hMat hptEq using
    fun x : closure (H.core i) => hpt x.1 x.2
  obtain ⟨t, ht⟩ := (H.compact i).1.elim_finite_subcover (fun x : closure (H.core i) => B x)
    hBo (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩)
  have hcov : H.core i ⊆ ⋃ l : t, B l.1 := fun y hy => by
    obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
  obtain ⟨C_gl, hCgl, hgl⟩ := localPieces_uniform (κ := t) (ι := Fin H.dim) m p' hp
    (H.core i) (H.isOpen i) (fun l => Ω l.1) (fun l => hΩo l.1)
    (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
    (fun l => V' l.1) (fun l => hV'o l.1) (fun l => hmaps l.1)
    (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩) (fun l => Mat l.1) (fun l => hMat l.1) hcov
  refine ⟨t, inferInstance, C_gl, fun l => i₁ l.1, fun l => V' l.1, hCgl,
    fun l => ⟨hV'o l.1, hV'rc l.1⟩, fun v hv => ?_⟩
  refine hgl (fun l x j => H.source v (i₁ l.1) j x)
    (fun l j => (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le (H.isOpen (i₁ l.1)) (hV'o l.1)
      (subset_closure.trans (hV'rc l.1).2) hp (hv (i₁ l.1) j)).1)
    (fun y j => H.source v i j y)
    (fun l j => (ae_restrict_iff' (hBo l.1).measurableSet).2 (Eventually.of_forall fun y hy => hptEq l.1 v j y hy))

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
