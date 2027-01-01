import ImplicitAtlas.Impl.Full.GW.CokernelComparison.CoverEquiv

/-!
# Target form Sobolev equivalence and `IsSobolevValue` cover-invariance

Proves that `SobolevForm H k p`, `formNorm H k p`, and `IsSobolevValue H k p c` (on Sobolev
sections) transfer uniformly between any two covers `H₁, H₂`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Target form Sobolev membership and norm transfer across any two covers `H₁, H₂`. -/
theorem cover_target_bound (H₁ H₂ : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : NormalizedSections J a.domain a.u, SobolevForm H₁ k p ζ →
      SobolevForm H₂ k p ζ ∧ formNorm H₂ k p ζ ≤ C * formNorm H₁ k p ζ := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : FiniteDimensional ℝ V := W.symp.finite
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  let eqDim : Fin H₂.dim ≃ Fin H₁.dim := finCongr (cover_dim_eq H₁ H₂).symm
  let eqIdx : (Fin 2 × Fin H₂.dim) ≃ (Fin 2 × Fin H₁.dim) := Equiv.prodCongr (Equiv.refl _) eqDim
  have hchart : ∀ i₂ : Fin H₂.count, ∃ C : ℝ, 0 < C ∧ ∀ ζ : NormalizedSections J a.domain a.u,
      SobolevForm H₁ k p ζ →
        (∀ l j₂, IsChartSobolev (H₂.core i₂) (k - 1) p' (H₂.target ζ l i₂ j₂)) ∧
        chartSobolevNormVec (H₂.core i₂) (k - 1) p'
          (fun x (q : Fin 2 × Fin H₂.dim) => H₂.target ζ q.1 i₂ q.2 x) ≤
          C * formNorm H₁ k p ζ := by
    intro i₂
    have hpt : ∀ x ∈ closure (H₂.core i₂),
        ∃ (i₁ : Fin H₁.count) (Ω B : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (Mat : PlaneCoord → Matrix (Fin 2 × Fin H₂.dim) (Fin 2 × Fin H₂.dim) ℝ),
          IsOpen Ω ∧ IsOpen B ∧ x ∈ B ∧ IsChartRelCompact B Ω ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω (H₁.core i₁) ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y q q' => Mat y q q') Ω) ∧
          ∀ (ζ : NormalizedSections J a.domain a.u), Vertical.Form a ζ →
            ∀ (q : Fin 2 × Fin H₂.dim) (y : PlaneCoord), y ∈ B →
              H₂.target ζ q.1 i₂ q.2 y =
                (Mat y).mulVec (fun q' => H₁.target ζ q'.1 i₁ (eqDim q'.2) (Φ y)) q := by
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
      let Mat : PlaneCoord → Matrix (Fin 2 × Fin H₂.dim) (Fin 2 × Fin H₂.dim) ℝ :=
        fun y q q' => targetTransMatrix H₁ H₂ i₁ i₂ y q (eqIdx q')
      have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y q q' => Mat y q q') Ω := fun r =>
        contDiffOn_pi.2 fun q => contDiffOn_pi.2 fun q' =>
          (targetTransMatrix_contDiffOn H₁ H₂ i₁ i₂ q (eqIdx q')).of_le (WithTop.coe_le_coe.mpr le_top)
      refine ⟨i₁, Ω, B, e, Mat, hΩo, hBo, hBx rfl, ⟨hBc, hBΩ⟩, hΦsm, hΦinv, fun y hy => hy.2.2.1,
        hMat_sm, fun ζ hζ q y hyB => ?_⟩
      have hyΩ : y ∈ Ω := hBΩ (subset_closure hyB)
      rw [target_eq_mulVec H₁ H₂ i₁ i₂ (fun z' => (hζ z').1) hyΩ q.1 q.2]
      unfold Matrix.mulVec dotProduct
      exact (Fintype.sum_equiv eqIdx.symm
        (fun p₁ : Fin 2 × Fin H₁.dim => targetTransMatrix H₁ H₂ i₁ i₂ y q p₁ * H₁.target ζ p₁.1 i₁ p₁.2 (e y))
        (fun q' : Fin 2 × Fin H₂.dim => Mat y q q' * H₁.target ζ q'.1 i₁ (eqDim q'.2) (e y))
        fun p₁ => by
        simp only [Mat, eqIdx, Equiv.apply_symm_apply, e, PartialHomeomorph.trans_apply,
          PartialHomeomorph.symm_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        rfl)
    choose i₁ Ω B Φ Mat hΩo hBo hBx hBΩ hΦsm hΦinv hmaps hMat hptEq using
      fun x : closure (H₂.core i₂) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (H₂.compact i₂).1.elim_finite_subcover (fun x : closure (H₂.core i₂) => B x)
      hBo (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩)
    have hcov : H₂.core i₂ ⊆ ⋃ l : t, B l.1 := fun y hy => by
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C_gl, hCgl, hgl⟩ := localPieces_sobolev (κ := t) (ι₀ := Fin 2 × Fin H₂.dim) (k - 1) p' hp
      (H₂.core i₂) (H₂.isOpen i₂) (fun l => Ω l.1) (fun l => hΩo l.1)
      (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l => H₁.core (i₁ l.1)) (fun l => H₁.isOpen (i₁ l.1)) (fun l => hmaps l.1)
      (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩) (fun l => Mat l.1) (fun l => hMat l.1) hcov
    refine ⟨C_gl * (t.card + 1), by positivity, fun ζ hζ => ?_⟩
    have hf : ∀ l : t, IsChartSobolevVec (H₁.core (i₁ l.1)) (k - 1) p'
        (fun x (q' : Fin 2 × Fin H₂.dim) => H₁.target ζ q'.1 (i₁ l.1) (eqDim q'.2) x) :=
      fun l q' => hζ.2 q'.1 (i₁ l.1) (eqDim q'.2)
    have hag : ∀ (l : t) (q : Fin 2 × Fin H₂.dim),
        (fun y => H₂.target ζ q.1 i₂ q.2 y) =ᵐ[volume.restrict (B l.1)]
          (fun y => (Mat l.1 y).mulVec (fun q' => H₁.target ζ q'.1 (i₁ l.1) (eqDim q'.2) (Φ l.1 y)) q) :=
      fun l q => (ae_restrict_iff' (hBo l.1).measurableSet).2
        (Eventually.of_forall fun y hy => hptEq l.1 ζ hζ.1 q y hy)
    obtain ⟨hsob, hnorm⟩ := hgl _ hf (fun y q => H₂.target ζ q.1 i₂ q.2 y) hag
    refine ⟨fun l j₂ => hsob (l, j₂), hnorm.trans ?_⟩
    have hsum : ∑ l : t, chartSobolevNormVec (H₁.core (i₁ l.1)) (k - 1) p'
          (fun x (q' : Fin 2 × Fin H₂.dim) => H₁.target ζ q'.1 (i₁ l.1) (eqDim q'.2) x) ≤
        (t.card : ℝ) * formNorm H₁ k p ζ := by
      calc _ ≤ ∑ _l : t, formNorm H₁ k p ζ := Finset.sum_le_sum fun l _ => by
            have heq : chartSobolevNormVec (H₁.core (i₁ l.1)) (k - 1) p'
                (fun x (q' : Fin 2 × Fin H₂.dim) => H₁.target ζ q'.1 (i₁ l.1) (eqDim q'.2) x) =
                ∑ l' : Fin 2, ∑ j₁ : Fin H₁.dim,
                  chartSobolevNorm (H₁.core (i₁ l.1)) (k - 1) p' (H₁.target ζ l' (i₁ l.1) j₁) := by
              unfold chartSobolevNormVec
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun l' _ => Fintype.sum_equiv eqDim _ _ fun _ => rfl
            rw [heq]; unfold formNorm Cover.norm
            exact Finset.sum_le_sum fun l' _ =>
              Finset.single_le_sum (f := fun i => ∑ j : Fin H₁.dim, chartSobolevNorm (H₁.core i) (k - 1) p' (H₁.target ζ l' i j))
                (fun i _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                (Finset.mem_univ (i₁ l.1))
        _ = (t.card : ℝ) * formNorm H₁ k p ζ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ formNorm H₁ k p ζ := by
      unfold formNorm Cover.norm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    calc C_gl * ∑ l : t, chartSobolevNormVec (H₁.core (i₁ l.1)) (k - 1) p'
            (fun x (q' : Fin 2 × Fin H₂.dim) => H₁.target ζ q'.1 (i₁ l.1) (eqDim q'.2) x)
        ≤ C_gl * ((t.card : ℝ) * formNorm H₁ k p ζ) := mul_le_mul_of_nonneg_left hsum hCgl.le
      _ ≤ C_gl * (t.card + 1) * formNorm H₁ k p ζ := by nlinarith
  choose C_i hCi hbd using hchart
  refine ⟨∑ i₂, C_i i₂ + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i₂ _ => (hCi i₂).le) zero_lt_one,
    fun ζ hζ => ⟨⟨hζ.1, fun l i₂ j₂ => (hbd i₂ ζ hζ).1 l j₂⟩, ?_⟩⟩
  have hnn : 0 ≤ formNorm H₁ k p ζ := by
    unfold formNorm Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hswap : formNorm H₂ k p ζ =
      ∑ i₂ : Fin H₂.count, chartSobolevNormVec (H₂.core i₂) (k - 1) p'
        (fun x (q : Fin 2 × Fin H₂.dim) => H₂.target ζ q.1 i₂ q.2 x) := by
    unfold formNorm Cover.norm chartSobolevNormVec
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₂ _ =>
      (Fintype.sum_prod_type (fun q : Fin 2 × Fin H₂.dim =>
        chartSobolevNorm (H₂.core i₂) (k - 1) p' (H₂.target ζ q.1 i₂ q.2))).symm
  rw [hswap]
  calc ∑ i₂ : Fin H₂.count, chartSobolevNormVec (H₂.core i₂) (k - 1) p'
          (fun x (q : Fin 2 × Fin H₂.dim) => H₂.target ζ q.1 i₂ q.2 x)
      ≤ ∑ i₂ : Fin H₂.count, C_i i₂ * formNorm H₁ k p ζ := Finset.sum_le_sum fun i₂ _ => (hbd i₂ ζ hζ).2
    _ = (∑ i₂ : Fin H₂.count, C_i i₂) * formNorm H₁ k p ζ := (Finset.sum_mul ..).symm
    _ ≤ (∑ i₂ : Fin H₂.count, C_i i₂ + 1) * formNorm H₁ k p ζ := by nlinarith

theorem source_sub (H : Cover a) (v w : Directions a) (i : Fin H.count) (j : Fin H.dim) (y : PlaneCoord) :
    H.source (v - w) i j y = H.source v i j y - H.source w i j y := by
  simp only [Cover.source, Cover.components, Pi.sub_apply, map_sub]

theorem sobolevDirection_sub (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {v w : Directions a} (hv : SobolevDirection H k p v) (hw : SobolevDirection H k p w) :
    SobolevDirection H k p (v - w) := by
  have hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  intro i j
  have heq : H.source (v - w) i j = fun y => H.source v i j y - H.source w i j y :=
    funext fun y => source_sub H v w i j y
  rw [heq]
  exact ⟨isChartSobolev_sub (H.isOpen i) hp (hv i j).1 (hw i j).1, (hv i j).2.sub (hw i j).2⟩

theorem sobolevForm_sub (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {η ζ : NormalizedSections J a.domain a.u} (hη : SobolevForm H k p η) (hζ : SobolevForm H k p ζ) :
    SobolevForm H k p (η - ζ) := by
  have hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  refine ⟨by rw [sub_eq_add_neg, ← neg_one_smul ℝ ζ]; exact form_add hη.1 (form_smul (-1) hζ.1), fun l i j => ?_⟩
  have heq : H.target (η - ζ) l i j = fun y => H.target η l i j y - H.target ζ l i j y := funext fun y => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ ζ, target_add, target_smul]; ring
  rw [heq]
  exact isChartSobolev_sub (H.isOpen i) hp (hη.2 l i j) (hζ.2 l i j)

/-- Cover invariance of `IsSobolevValue` on Sobolev sections. -/
theorem isSobolevValue_cover_imp {k₀ : ℕ} {p₀ : ℝ} {M : Model a k₀ p₀} (c : Coordinates M)
    (H₁ H₂ : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {v : Directions a} {ζ : NormalizedSections J a.domain a.u}
    (hv : SobolevDirection H₁ k p v) (hζ : SobolevForm H₁ k p ζ)
    (hval : IsSobolevValue H₁ k p c v ζ) : IsSobolevValue H₂ k p c v ζ := by
  obtain ⟨Cs, -, hCs⟩ := cover_source_bound H₁ H₂ k hp1
  obtain ⟨Ct, -, hCt⟩ := cover_target_bound H₁ H₂ k hp1
  obtain ⟨w, hws, hwv, hwz⟩ := hval
  refine ⟨w, hws, ?_, ?_⟩
  · refine squeeze_zero (fun m => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun m => (hCs (w m - v) (sobolevDirection_sub H₁ k hp1 (smoothDirection_sobolev (hws m) H₁ k hp1) hv)).2) ?_
    simpa using hwv.const_mul Cs
  · refine squeeze_zero (fun m => by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun m => (hCt (linearizedDbar c (w m) - ζ)
        (sobolevForm_sub H₁ k hp1 (smoothForm_sobolev (linearizedDbar_smoothForm M c (hws m)) H₁ k hp1) hζ)).2) ?_
    simpa using hwz.const_mul Ct

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
