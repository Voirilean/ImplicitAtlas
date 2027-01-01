import ImplicitAtlas.Impl.Full.GW.CokernelComparison.LinearizedProps
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.RellichChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedEstimateAux

/-!
# Equivalence of Sobolev spaces and norms across covers

Proves that `SobolevDirection H k p`, `SobolevForm H k p`, `directionNorm H k p`, `formNorm H k p`,
and `IsSobolevValue H k p c` (on Sobolev sections) are independent of the choice of cover `H` up to
uniform positive constants.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem cover_dim_eq (H₁ H₂ : Cover a) : H₁.dim = H₂.dim := by
  haveI : FiniteDimensional ℝ V := W.symp.finite
  have h1 : Module.finrank ℝ V = H₁.dim := by
    simpa [Module.finrank_fin_fun] using H₁.frame.toLinearEquiv.finrank_eq
  have h2 : Module.finrank ℝ V = H₂.dim := by
    simpa [Module.finrank_fin_fun] using H₂.frame.toLinearEquiv.finrank_eq
  exact h1.symm.trans h2

/-- Gluing local chart pullbacks with both `IsChartSobolevVec` membership and norm bound. -/
theorem localPieces_sobolev {κ ι₀ : Type} [Fintype κ] [Fintype ι₀] (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (U : Set PlaneCoord) (hU : IsOpen U)
    (Ω : κ → Set PlaneCoord) (hΩ : ∀ j, IsOpen (Ω j))
    (Φ : κ → PlaneCoord → PlaneCoord) (hΦ : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j))
    (hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j))
    (V' : κ → Set PlaneCoord) (hV' : ∀ j, IsOpen (V' j))
    (hm : ∀ j, Set.MapsTo (Φ j) (Ω j) (V' j))
    (Bv : κ → Set PlaneCoord) (hB : ∀ j, IsOpen (Bv j) ∧ IsChartRelCompact (Bv j) (Ω j))
    (Mat : κ → PlaneCoord → Matrix ι₀ ι₀ ℝ)
    (hM : ∀ j (r : ℕ), ContDiffOn ℝ r (fun z i i' => Mat j z i i') (Ω j))
    (hcov : U ⊆ ⋃ j, Bv j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : κ → PlaneCoord → ι₀ → ℝ),
      (∀ j, IsChartSobolevVec (V' j) k p (f j)) → ∀ g : PlaneCoord → ι₀ → ℝ,
      (∀ (j : κ) (i : ι₀), (fun z => g z i) =ᵐ[volume.restrict (Bv j)]
        (fun z => (Mat j z).mulVec (f j (Φ j z)) i)) →
      IsChartSobolevVec U k p g ∧
      chartSobolevNormVec U k p g ≤ C * ∑ j, chartSobolevNormVec (V' j) k p (f j) := by
  obtain ⟨C, hC, hbd⟩ := localPieces_uniform k p hp U hU Ω hΩ Φ hΦ hinv V' hV' hm Bv hB Mat hM hcov
  refine ⟨C, hC, fun f hf g hag => ⟨fun i => ?_, hbd f hf g hag⟩⟩
  have hpiece : ∀ j, IsChartSobolev (Bv j) k p (fun z => (Mat j z).mulVec (f j (Φ j z)) i) := fun j => by
    obtain ⟨_, _, V'', hV'', hrel, -, h2⟩ := chartCalculus.2.1 ι₀ (Ω j) (V' j) (hΩ j) (hV' j)
      (Φ j) (hΦ j) (hm j) (hinv j) k p hp (Bv j) (hB j).1 (hB j).2
    obtain ⟨_, _, h3⟩ := chartCalculus.2.2.1 ι₀ (Ω j) (hΩ j) (Mat j) (hM j) k p hp (Bv j)
      (hB j).1 (hB j).2
    have hfV : IsChartSobolevVec V'' k p (f j) := fun i =>
      (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le (hV' j) hV'' (subset_closure.trans hrel.2) hp (hf j i)).1
    exact (h3 _ (h2 (f j) hfV).1).1 i
  exact (chartCalculus.2.2.2 κ U hU Bv (fun j => (hB j).1) hcov k p hp
    (fun j z => (Mat j z).mulVec (f j (Φ j z)) i) hpiece (fun z => g z i) (fun j => hag j i)).1

/-- Source Sobolev membership and norm transfer across any two covers `H₁, H₂`. -/
theorem cover_source_bound (H₁ H₂ : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Directions a, SobolevDirection H₁ k p v →
      SobolevDirection H₂ k p v ∧ directionNorm H₂ k p v ≤ C * directionNorm H₁ k p v := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : FiniteDimensional ℝ V := W.symp.finite
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  let eqDim : Fin H₂.dim ≃ Fin H₁.dim := finCongr (cover_dim_eq H₁ H₂).symm
  have hchart : ∀ i₂ : Fin H₂.count, ∃ C : ℝ, 0 < C ∧ ∀ v : Directions a,
      SobolevDirection H₁ k p v →
        (∀ j₂, IsChartSobolev (H₂.core i₂) k p' (H₂.source v i₂ j₂) ∧
          ContinuousOn (H₂.source v i₂ j₂) (H₂.core i₂)) ∧
        chartSobolevNormVec (H₂.core i₂) k p' (fun x j₂ => H₂.source v i₂ j₂ x) ≤
          C * directionNorm H₁ k p v := by
    intro i₂
    have hpt : ∀ x ∈ closure (H₂.core i₂),
        ∃ (i₁ : Fin H₁.count) (Ω B : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (Mat : PlaneCoord → Matrix (Fin H₂.dim) (Fin H₂.dim) ℝ),
          IsOpen Ω ∧ IsOpen B ∧ x ∈ B ∧ IsChartRelCompact B Ω ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω (H₁.core i₁) ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω) ∧
          ∀ (v : Directions a) (j₂ : Fin H₂.dim) (y : PlaneCoord), y ∈ B →
            H₂.source v i₂ j₂ y = (Mat y).mulVec (fun j' => H₁.source v i₁ (eqDim j') (Φ y)) j₂ := by
      intro x hx
      have hx_t : x ∈ (H₂.coord i₂).target := (H₂.compact i₂).2 hx
      set z := (H₂.coord i₂).symm x
      obtain ⟨i₁, hz_s, hz_c⟩ := H₁.covers z
      let e := (H₂.coord i₂).symm.trans (H₁.coord i₁)
      let Ω := overlapDomain H₁ H₂ i₁ i₂
      have hΩo : IsOpen Ω := isOpen_overlapDomain H₁ H₂ i₁ i₂
      have hxΩ : x ∈ Ω := ⟨hx_t, hz_s, hz_c, H₂.fits i₂ x hx⟩
      obtain ⟨B, hBo, hBx, hBΩ, hBc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo (singleton_subset_iff.2 hxΩ)
      have hΩ_e : Ω ⊆ e.source := fun y hy => ⟨hy.1, hy.2.1⟩
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H₂.coord i₂) (H₁.coord i₁)
        (H₂.inv i₂) (H₁.smooth i₁) (H₁.inv i₁) (H₂.smooth i₂) hΩo hΩ_e
      let τ : V → V := (chartAt V (H₂.center i₂)) ∘ (chartAt V (H₁.center i₁)).symm
      let gm : PlaneCoord → V := fun y => chartAt V (H₁.center i₁) (a.u (a.domain.curve.ν ((H₂.coord i₂).symm y)))
      let Mat : PlaneCoord → Matrix (Fin H₂.dim) (Fin H₂.dim) ℝ := fun y j j' =>
        H₂.frame (fderiv ℝ τ (gm y) (H₁.frame.symm (Pi.single (eqDim j') 1))) j
      have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω := fun r => by
        refine contDiffOn_pi.2 fun j => contDiffOn_pi.2 fun j' => ?_
        have hcd : ContDiffOn ℝ ∞ (fun y => Mat y j j') Ω := fun y hy => by
          have hfit1 : a.u (a.domain.curve.ν ((H₂.coord i₂).symm y)) ∈ (chartAt V (H₁.center i₁)).source := by
            have h := H₁.fits i₁ (H₁.coord i₁ ((H₂.coord i₂).symm y)) (subset_closure hy.2.2.1)
            rwa [(H₁.coord i₁).left_inv hy.2.1] at h
          have hgm : ContDiffAt ℝ ∞ gm y := contMDiffAt_iff_contDiffAt.1 <|
            ((contMDiffOn_chart (H := V) (x := H₁.center i₁)).contMDiffAt
              ((chartAt V (H₁.center i₁)).open_source.mem_nhds hfit1)).comp y
              (a.smooth.contMDiffAt.comp y ((H₂.inv i₂).contMDiffAt ((H₂.coord i₂).open_target.mem_nhds hy.1)))
          have hA := ((chartTrans_contDiffAt hfit1 hy.2.2.2).fderiv_right le_rfl).comp y hgm
          have hv := hA.clm_apply (contDiffAt_const (c := H₁.frame.symm (Pi.single (eqDim j') (1 : ℝ))))
          exact ((contDiffAt_pi.1 (H₂.frame.contDiff.contDiffAt.comp y hv)) j).contDiffWithinAt
        exact hcd.of_le (WithTop.coe_le_coe.mpr le_top)
      refine ⟨i₁, Ω, B, e, Mat, hΩo, hBo, hBx rfl, ⟨hBc, hBΩ⟩, hΦsm, hΦinv, fun y hy => hy.2.2.1,
        hMat_sm, fun v j₂ y hyB => ?_⟩
      have hyΩ : y ∈ Ω := hBΩ (subset_closure hyB)
      have hfit1 : a.u (a.domain.curve.ν ((H₂.coord i₂).symm y)) ∈ (chartAt V (H₁.center i₁)).source := by
        have h := H₁.fits i₁ (H₁.coord i₁ ((H₂.coord i₂).symm y)) (subset_closure hyΩ.2.2.1)
        rwa [(H₁.coord i₁).left_inv hyΩ.2.1] at h
      set w := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₁.center i₁))
        (a.u (a.domain.curve.ν ((H₂.coord i₂).symm y))) (v (a.domain.curve.ν ((H₂.coord i₂).symm y)))
      have htr := mfderiv_chartAt_eq_fderiv_trans hfit1 hyΩ.2.2.2 (v (a.domain.curve.ν ((H₂.coord i₂).symm y)))
      have hw_exp : w = ∑ j' : Fin H₂.dim, H₁.frame w (eqDim j') • H₁.frame.symm (Pi.single (eqDim j') 1) := by
        apply H₁.frame.injective; ext k₁
        rw [map_sum, Finset.sum_apply]
        simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul, H₁.frame.apply_symm_apply, Pi.single_apply]
        rw [Finset.sum_eq_single (eqDim.symm k₁)]
        · simp
        · intro b _ hb; simp [show k₁ ≠ eqDim b from fun h => hb (eqDim.injective (by simpa using h.symm))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hcm : ∀ j', H₁.source v i₁ (eqDim j') (e y) = H₁.frame w (eqDim j') := fun j' => by
        have hli : (H₁.coord i₁).symm (e y) = (H₂.coord i₂).symm y := (H₁.coord i₁).left_inv hyΩ.2.1
        unfold Cover.source Cover.components; dsimp only
        generalize (H₁.coord i₁).symm (e y) = z' at hli ⊢
        subst hli; rfl
      calc H₂.source v i₂ j₂ y = H₂.frame (fderiv ℝ τ (gm y) w) j₂ := by
            simp only [Cover.source, Cover.components, htr]; rfl
        _ = ∑ j' : Fin H₂.dim, H₁.frame w (eqDim j') * Mat y j₂ j' := by
            conv_lhs => rw [hw_exp]
            simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mat]
        _ = (Mat y).mulVec (fun j' => H₁.source v i₁ (eqDim j') (e y)) j₂ := by
            unfold Matrix.mulVec dotProduct
            refine Finset.sum_congr rfl fun j' _ => ?_
            dsimp only; rw [hcm, mul_comm]
    choose i₁ Ω B Φ Mat hΩo hBo hBx hBΩ hΦsm hΦinv hmaps hMat hptEq using
      fun x : closure (H₂.core i₂) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (H₂.compact i₂).1.elim_finite_subcover (fun x : closure (H₂.core i₂) => B x)
      hBo (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩)
    have hcov : H₂.core i₂ ⊆ ⋃ l : t, B l.1 := fun y hy => by
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C_gl, hCgl, hgl⟩ := localPieces_sobolev (κ := t) (ι₀ := Fin H₂.dim) k p' hp
      (H₂.core i₂) (H₂.isOpen i₂) (fun l => Ω l.1) (fun l => hΩo l.1)
      (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l => H₁.core (i₁ l.1)) (fun l => H₁.isOpen (i₁ l.1)) (fun l => hmaps l.1)
      (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩) (fun l => Mat l.1) (fun l => hMat l.1) hcov
    refine ⟨C_gl * (t.card + 1), by positivity, fun v hv => ?_⟩
    have hf : ∀ l : t, IsChartSobolevVec (H₁.core (i₁ l.1)) k p'
        (fun x j' => H₁.source v (i₁ l.1) (eqDim j') x) := fun l j' => (hv (i₁ l.1) (eqDim j')).1
    have hag : ∀ (l : t) (j₂ : Fin H₂.dim), (fun y => H₂.source v i₂ j₂ y) =ᵐ[volume.restrict (B l.1)]
        (fun y => (Mat l.1 y).mulVec (fun j' => H₁.source v (i₁ l.1) (eqDim j') (Φ l.1 y)) j₂) :=
      fun l j₂ => (ae_restrict_iff' (hBo l.1).measurableSet).2 (Eventually.of_forall fun y hy => hptEq l.1 v j₂ y hy)
    obtain ⟨hsob, hnorm⟩ := hgl _ hf (fun y j₂ => H₂.source v i₂ j₂ y) hag
    have hcont : ∀ j₂, ContinuousOn (H₂.source v i₂ j₂) (H₂.core i₂) := fun j₂ y hy => by
      obtain ⟨l, hyB⟩ := mem_iUnion.1 (hcov hy)
      have h1 : ContinuousAt (fun u => (Mat l.1 u).mulVec (fun j' => H₁.source v (i₁ l.1) (eqDim j') (Φ l.1 u)) j₂) y := by
        simp only [Matrix.mulVec, dotProduct]
        have hterm : ∀ j' : Fin H₂.dim, ContinuousAt (fun u => Mat l.1 u j₂ j' * H₁.source v (i₁ l.1) (eqDim j') (Φ l.1 u)) y := fun j' =>
          ContinuousAt.mul
            ((contDiffOn_pi.1 (contDiffOn_pi.1 (hMat l.1 0) j₂) j').continuousOn.continuousAt
              ((hΩo l.1).mem_nhds ((hBΩ l.1).2 (subset_closure hyB))))
            (((hv (i₁ l.1) (eqDim j')).2.continuousAt
              ((H₁.isOpen _).mem_nhds (hmaps l.1 ((hBΩ l.1).2 (subset_closure hyB))))).comp
              ((hΦsm l.1 0).continuousOn.continuousAt ((hΩo l.1).mem_nhds ((hBΩ l.1).2 (subset_closure hyB)))))
        have hsum_c : ∀ s : Finset (Fin H₂.dim),
            ContinuousAt (fun u => ∑ j' ∈ s, Mat l.1 u j₂ j' * H₁.source v (i₁ l.1) (eqDim j') (Φ l.1 u)) y := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simpa using continuousAt_const
          | @insert j₀ s hj₀ ih =>
            have heq : (fun u => ∑ j' ∈ insert j₀ s, Mat l.1 u j₂ j' * H₁.source v (i₁ l.1) (eqDim j') (Φ l.1 u)) =
                fun u => Mat l.1 u j₂ j₀ * H₁.source v (i₁ l.1) (eqDim j₀) (Φ l.1 u) +
                  ∑ j' ∈ s, Mat l.1 u j₂ j' * H₁.source v (i₁ l.1) (eqDim j') (Φ l.1 u) :=
              funext fun u => Finset.sum_insert hj₀
            rw [heq]; exact (hterm j₀).add ih
        exact hsum_c Finset.univ
      exact (h1.congr (Filter.eventually_of_mem ((hBo l.1).mem_nhds hyB) fun u hu => (hptEq l.1 v j₂ u hu).symm)).continuousWithinAt
    refine ⟨fun j₂ => ⟨hsob j₂, hcont j₂⟩, hnorm.trans ?_⟩
    have hsum : ∑ l : t, chartSobolevNormVec (H₁.core (i₁ l.1)) k p'
          (fun x j' => H₁.source v (i₁ l.1) (eqDim j') x) ≤ (t.card : ℝ) * directionNorm H₁ k p v := by
      calc _ ≤ ∑ _l : t, directionNorm H₁ k p v := Finset.sum_le_sum fun l _ => by
            have heq : chartSobolevNormVec (H₁.core (i₁ l.1)) k p'
                (fun x j' => H₁.source v (i₁ l.1) (eqDim j') x) =
                ∑ j₁ : Fin H₁.dim, chartSobolevNorm (H₁.core (i₁ l.1)) k p' (H₁.source v (i₁ l.1) j₁) :=
              Fintype.sum_equiv eqDim _ _ fun _ => rfl
            rw [heq]; unfold directionNorm Cover.norm
            exact Finset.single_le_sum (f := fun i => ∑ j : Fin H₁.dim, chartSobolevNorm (H₁.core i) k p' (H₁.source v i j))
              (fun i _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (i₁ l.1))
        _ = (t.card : ℝ) * directionNorm H₁ k p v := by simp [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ directionNorm H₁ k p v := by
      unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    calc C_gl * ∑ l : t, chartSobolevNormVec (H₁.core (i₁ l.1)) k p'
            (fun x j' => H₁.source v (i₁ l.1) (eqDim j') x)
        ≤ C_gl * ((t.card : ℝ) * directionNorm H₁ k p v) := mul_le_mul_of_nonneg_left hsum hCgl.le
      _ ≤ C_gl * (t.card + 1) * directionNorm H₁ k p v := by nlinarith
  choose C_i hCi hbd using hchart
  refine ⟨∑ i₂, C_i i₂ + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i₂ _ => (hCi i₂).le) zero_lt_one,
    fun v hv => ⟨fun i₂ j₂ => (hbd i₂ v hv).1 j₂, ?_⟩⟩
  have hnn : 0 ≤ directionNorm H₁ k p v := by
    unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc directionNorm H₂ k p v
      = ∑ i₂ : Fin H₂.count, chartSobolevNormVec (H₂.core i₂) k p' (fun x j₂ => H₂.source v i₂ j₂ x) := rfl
    _ ≤ ∑ i₂ : Fin H₂.count, C_i i₂ * directionNorm H₁ k p v := Finset.sum_le_sum fun i₂ _ => (hbd i₂ v hv).2
    _ = (∑ i₂ : Fin H₂.count, C_i i₂) * directionNorm H₁ k p v := (Finset.sum_mul ..).symm
    _ ≤ (∑ i₂ : Fin H₂.count, C_i i₂ + 1) * directionNorm H₁ k p v := by nlinarith

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
