import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SourceCompact

/-!
# Rellich compactness, closed range, and finite-dimensional kernel of `sobolevOp`

Combines `elliptic_apriori_model` with Rellich compactness (`chart_rellich_relCompact`) via
Peetre's lemma (`SemiFredholm.peetre`) to prove that `sobolevOp M c H k p hadm` has closed range
and finite-dimensional kernel for every cover `H` and every `AdmissibleExponents k p`,
discharging conjunct 3 of `SobolevFredholm H k p c`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Continuous linear equivalence between `SourceBanach` spaces for any two covers `H₁, H₂`. -/
def coverSourceEquiv (H₁ H₂ : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    SourceBanach H₁ k p hadm ≃L[ℝ] SourceBanach H₂ k p hadm :=
  have h12 := (cover_source_bound H₁ H₂ k hadm.2.1).choose_spec
  have h21 := (cover_source_bound H₂ H₁ k hadm.2.1).choose_spec
  let fwd : SourceBanach H₁ k p hadm →L[ℝ] SourceBanach H₂ k p hadm :=
    LinearMap.mkContinuous
      { toFun := fun v => sourceBanachMk H₂ k p hadm (sourceBanachVal H₁ k p hadm v)
          (h12.2 _ (sourceBanachVal_mem H₁ k p hadm v)).1
        map_add' := fun u v => sourceBanach_ext (by
          change sourceBanachVal H₁ k p hadm (u + v) =
            sourceBanachVal H₂ k p hadm (sourceBanachMk H₂ k p hadm (sourceBanachVal H₁ k p hadm u) _ +
              sourceBanachMk H₂ k p hadm (sourceBanachVal H₁ k p hadm v) _)
          rw [map_add, map_add]; rfl)
        map_smul' := fun r v => sourceBanach_ext (by
          change sourceBanachVal H₁ k p hadm (r • v) =
            sourceBanachVal H₂ k p hadm (r • sourceBanachMk H₂ k p hadm (sourceBanachVal H₁ k p hadm v) _)
          rw [_root_.map_smul, _root_.map_smul]; rfl) }
      (cover_source_bound H₁ H₂ k hadm.2.1).choose
      (fun v => by
        rw [norm_sourceBanach, norm_sourceBanach]
        exact (h12.2 _ (sourceBanachVal_mem H₁ k p hadm v)).2)
  let bwd : SourceBanach H₂ k p hadm →L[ℝ] SourceBanach H₁ k p hadm :=
    LinearMap.mkContinuous
      { toFun := fun v => sourceBanachMk H₁ k p hadm (sourceBanachVal H₂ k p hadm v)
          (h21.2 _ (sourceBanachVal_mem H₂ k p hadm v)).1
        map_add' := fun u v => sourceBanach_ext (by
          change sourceBanachVal H₂ k p hadm (u + v) =
            sourceBanachVal H₁ k p hadm (sourceBanachMk H₁ k p hadm (sourceBanachVal H₂ k p hadm u) _ +
              sourceBanachMk H₁ k p hadm (sourceBanachVal H₂ k p hadm v) _)
          rw [map_add, map_add]; rfl)
        map_smul' := fun r v => sourceBanach_ext (by
          change sourceBanachVal H₂ k p hadm (r • v) =
            sourceBanachVal H₁ k p hadm (r • sourceBanachMk H₁ k p hadm (sourceBanachVal H₂ k p hadm v) _)
          rw [_root_.map_smul, _root_.map_smul]; rfl) }
      (cover_source_bound H₂ H₁ k hadm.2.1).choose
      (fun v => by
        rw [norm_sourceBanach, norm_sourceBanach]
        exact (h21.2 _ (sourceBanachVal_mem H₂ k p hadm v)).2)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun v => sourceBanach_ext rfl)
    (fun v => sourceBanach_ext rfl)

/-- Continuous linear equivalence between `FormBanach` spaces for any two covers `H₁, H₂`. -/
def coverFormEquiv (H₁ H₂ : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) :
    FormBanach H₁ k p ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ ≃L[ℝ]
      FormBanach H₂ k p ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ :=
  let hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have h12 := (cover_target_bound H₁ H₂ k hp1).choose_spec
  have h21 := (cover_target_bound H₂ H₁ k hp1).choose_spec
  have huniq : ∀ (H_a H_b : Cover a) (C : ℝ) (hC : ∀ ζ, SobolevForm H_a k p ζ → SobolevForm H_b k p ζ ∧ formNorm H_b k p ζ ≤ C * formNorm H_a k p ζ)
      {ζ₁ ζ₂ : NormalizedSections J a.domain a.u} (h₁ : SobolevForm H_a k p ζ₁) (h₂ : SobolevForm H_a k p ζ₂),
      toFormBanach H_a k hp ζ₁ h₁ = toFormBanach H_a k hp ζ₂ h₂ →
      toFormBanach H_b k hp ζ₁ (hC ζ₁ h₁).1 = toFormBanach H_b k hp ζ₂ (hC ζ₂ h₂).1 := by
    intro H_a H_b C hC ζ₁ ζ₂ h₁ h₂ heq
    have hsub_a := sobolevForm_sub H_a k hp1 h₁ h₂
    have h0a : formNorm H_a k p (ζ₁ - ζ₂) = 0 := by
      have hle := formNorm_le_norm_toFormBanach H_a k hp _ hsub_a
      rw [toFormBanach_sub H_a k hp h₁ h₂ hsub_a, heq, sub_self, norm_zero, mul_zero] at hle
      exact le_antisymm hle (by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have h0b : ‖toFormBanach H_b k hp (ζ₁ - ζ₂) (hC _ hsub_a).1‖ = 0 := by
      have hle : ‖toFormBanach H_b k hp (ζ₁ - ζ₂) (hC _ hsub_a).1‖ ≤ 0 :=
        ((norm_toFormBanach_le H_b k hp _ (hC _ hsub_a).1).trans (hC _ hsub_a).2).trans (by rw [h0a, mul_zero])
      exact le_antisymm hle (norm_nonneg _)
    have hzb := norm_eq_zero.1 h0b
    rw [toFormBanach_sub H_b k hp (hC ζ₁ h₁).1 (hC ζ₂ h₂).1 (hC _ hsub_a).1] at hzb
    exact sub_eq_zero.1 hzb
  let mkMap : ∀ (H_a H_b : Cover a),
      (∃ C, 0 < C ∧ ∀ ζ, SobolevForm H_a k p ζ → SobolevForm H_b k p ζ ∧ formNorm H_b k p ζ ≤ C * formNorm H_a k p ζ) →
      FormBanach H_a k p hp →L[ℝ] FormBanach H_b k p hp := fun H_a H_b h =>
    LinearMap.mkContinuous
      { toFun := fun y =>
          let ζ := (formBanach_repr H_a k hp y).choose
          let hζ := (formBanach_repr H_a k hp y).choose_spec.choose
          toFormBanach H_b k hp ζ (h.choose_spec.2 ζ hζ).1
        map_add' := fun x y => by
          obtain ⟨ζ₁, h₁, hx⟩ := formBanach_repr H_a k hp x
          obtain ⟨ζ₂, h₂, hy⟩ := formBanach_repr H_a k hp y
          have hsum := sobolevForm_sub H_a k hp1 h₁ (by simpa using sobolevForm_sub H_a k hp1 (smoothForm_sobolev (smoothForm_zero H_a) H_a k hp1) h₂)
          have h12_sum : SobolevForm H_a k p (ζ₁ + ζ₂) := by simpa [sub_neg_eq_add] using hsum
          have heq1 := huniq H_a H_b _ h.choose_spec.2 _ h12_sum ((formBanach_repr H_a k hp (x + y)).choose_spec.choose_spec.symm.trans
            (by rw [hx, hy, ← toFormBanach_add H_a k hp h₁ h₂ h12_sum]))
          have heq_x := huniq H_a H_b _ h.choose_spec.2 _ h₁ ((formBanach_repr H_a k hp x).choose_spec.choose_spec.symm.trans hx)
          have heq_y := huniq H_a H_b _ h.choose_spec.2 _ h₂ ((formBanach_repr H_a k hp y).choose_spec.choose_spec.symm.trans hy)
          change toFormBanach H_b k hp _ _ = toFormBanach H_b k hp _ _ + toFormBanach H_b k hp _ _
          rw [heq1, heq_x, heq_y, toFormBanach_add]
        map_smul' := fun r x => by
          obtain ⟨ζ, hζ, hx⟩ := formBanach_repr H_a k hp x
          have hr : SobolevForm H_a k p (r • ζ) := ⟨form_smul r hζ.1, fun l i j => by
            rw [show H_a.target (r • ζ) l i j = fun y => r * H_a.target ζ l i j y by rw [target_smul]]
            obtain ⟨G, hG⟩ := hζ.2 l i j; exact ⟨_, smulJet (H_a.core i) (k - 1) (ENNReal.ofReal p) r _ G hG⟩⟩
          have heq1 := huniq H_a H_b _ h.choose_spec.2 _ hr ((formBanach_repr H_a k hp (r • x)).choose_spec.choose_spec.symm.trans
            (by rw [hx, ← toFormBanach_smul H_a k hp r hζ hr]))
          have heq_x := huniq H_a H_b _ h.choose_spec.2 _ hζ ((formBanach_repr H_a k hp x).choose_spec.choose_spec.symm.trans hx)
          change toFormBanach H_b k hp _ _ = r • toFormBanach H_b k hp _ _
          rw [heq1, heq_x, toFormBanach_smul] }
      (h.choose * (2 * H_a.count * H_a.dim : ℝ))
      (fun y => by
        let ζ := (formBanach_repr H_a k hp y).choose
        let hζ := (formBanach_repr H_a k hp y).choose_spec.choose
        have hy : y = toFormBanach H_a k hp ζ hζ := (formBanach_repr H_a k hp y).choose_spec.choose_spec
        change ‖toFormBanach H_b k hp ζ (h.choose_spec.2 ζ hζ).1‖ ≤ _
        calc ‖toFormBanach H_b k hp ζ (h.choose_spec.2 ζ hζ).1‖
            ≤ formNorm H_b k p ζ := norm_toFormBanach_le H_b k hp ζ _
          _ ≤ h.choose * formNorm H_a k p ζ := (h.choose_spec.2 ζ hζ).2
          _ ≤ h.choose * ((2 * H_a.count * H_a.dim : ℝ) * ‖y‖) :=
              mul_le_mul_of_nonneg_left (hy ▸ formNorm_le_norm_toFormBanach H_a k hp ζ hζ) h.choose_spec.1.le
          _ = h.choose * (2 * H_a.count * H_a.dim : ℝ) * ‖y‖ := by ring)
  let fwd := mkMap H₁ H₂ (cover_target_bound H₁ H₂ k hp1)
  let bwd := mkMap H₂ H₁ (cover_target_bound H₂ H₁ k hp1)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun y => by
      obtain ⟨ζ, hζ, rfl⟩ := formBanach_repr H₁ k hp y
      have h1 : fwd (toFormBanach H₁ k hp ζ hζ) = toFormBanach H₂ k hp ζ (h12.2 ζ hζ).1 :=
        huniq H₁ H₂ _ h12.2 _ hζ (formBanach_repr H₁ k hp _).choose_spec.choose_spec.symm
      rw [h1]
      exact huniq H₂ H₁ _ h21.2 _ (h12.2 ζ hζ).1 (formBanach_repr H₂ k hp _).choose_spec.choose_spec.symm)
    (fun y => by
      obtain ⟨ζ, hζ, rfl⟩ := formBanach_repr H₂ k hp y
      have h1 : bwd (toFormBanach H₂ k hp ζ hζ) = toFormBanach H₁ k hp ζ (h21.2 ζ hζ).1 :=
        huniq H₂ H₁ _ h21.2 _ hζ (formBanach_repr H₂ k hp _).choose_spec.choose_spec.symm
      rw [h1]
      exact huniq H₁ H₂ _ h12.2 _ (h21.2 ζ hζ).1 (formBanach_repr H₁ k hp _).choose_spec.choose_spec.symm)

theorem coverFormEquiv_toFormBanach (H₁ H₂ : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {ζ : NormalizedSections J a.domain a.u} (h₁ : SobolevForm H₁ k p ζ) (h₂ : SobolevForm H₂ k p ζ) :
    coverFormEquiv H₁ H₂ k hp1 (toFormBanach H₁ k ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ ζ h₁) =
      toFormBanach H₂ k ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ ζ h₂ := by
  set hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have h12 := (cover_target_bound H₁ H₂ k hp1).choose_spec
  let ζ' := (formBanach_repr H₁ k hp (toFormBanach H₁ k hp ζ h₁)).choose
  let hζ' := (formBanach_repr H₁ k hp (toFormBanach H₁ k hp ζ h₁)).choose_spec.choose
  have heq : toFormBanach H₁ k hp ζ' hζ' = toFormBanach H₁ k hp ζ h₁ :=
    (formBanach_repr H₁ k hp (toFormBanach H₁ k hp ζ h₁)).choose_spec.choose_spec.symm
  have hsub := sobolevForm_sub H₁ k hp1 hζ' h₁
  have h0 : formNorm H₁ k p (ζ' - ζ) = 0 := by
    have hle := formNorm_le_norm_toFormBanach H₁ k hp _ hsub
    rw [toFormBanach_sub H₁ k hp hζ' h₁ hsub, heq, sub_self, norm_zero, mul_zero] at hle
    exact le_antisymm hle (by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have h0' : ‖toFormBanach H₂ k hp (ζ' - ζ) (h12.2 _ hsub).1‖ = 0 := by
    have hle : ‖toFormBanach H₂ k hp (ζ' - ζ) (h12.2 _ hsub).1‖ ≤ 0 :=
      ((norm_toFormBanach_le H₂ k hp _ (h12.2 _ hsub).1).trans (h12.2 _ hsub).2).trans (by rw [h0, mul_zero])
    exact le_antisymm hle (norm_nonneg _)
  have hz := norm_eq_zero.1 h0'
  rw [toFormBanach_sub H₂ k hp (h12.2 ζ' hζ').1 h₂ (h12.2 _ hsub).1] at hz
  exact sub_eq_zero.1 hz

/-- `sobolevOp` is conjugated by `coverSourceEquiv` and `coverFormEquiv`. -/
theorem sobolevOp_conj {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H₁ H₂ : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : SourceBanach H₁ k p hadm) :
    coverFormEquiv H₁ H₂ k hadm.2.1 (sobolevOp M c H₁ k p hadm v) =
      sobolevOp M c H₂ k p hadm (coverSourceEquiv H₁ H₂ k p hadm v) := by
  set hp := admissible_isSobolevExponent hadm
  obtain ⟨ζ, hζ, heq⟩ := formBanach_repr H₁ k hp (sobolevOp M c H₁ k p hadm v)
  have hval1 : IsSobolevValue H₁ k p c (sourceBanachVal H₁ k p hadm v) ζ :=
    (isSobolevValue_iff M c H₁ k p hadm v hζ).2 heq
  have hval2 : IsSobolevValue H₂ k p c (sourceBanachVal H₂ k p hadm (coverSourceEquiv H₁ H₂ k p hadm v)) ζ :=
    isSobolevValue_cover_imp c H₁ H₂ k hadm.2.1 (sourceBanachVal_mem H₁ k p hadm v) hζ hval1
  have hζ2 : SobolevForm H₂ k p ζ := ((cover_target_bound H₁ H₂ k hadm.2.1).choose_spec.2 ζ hζ).1
  have h2 := (isSobolevValue_iff M c H₂ k p hadm (coverSourceEquiv H₁ H₂ k p hadm v) hζ2).1 hval2
  rw [heq, h2]
  exact coverFormEquiv_toFormBanach H₁ H₂ k hadm.2.1 hζ hζ2

/-- Closed range and finite-dimensional kernel of `sobolevOp` for ANY cover `H`. -/
theorem sobolevOp_semiFredholm {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    IsClosed (Set.range (sobolevOp M c H k p hadm)) ∧
      FiniteDimensional ℝ (LinearMap.ker (sobolevOp M c H k p hadm)) := by
  obtain ⟨hclosed, hker⟩ := sobolevOp_semiFredholm_model M c k p hadm
  let eS := coverSourceEquiv H M.H k p hadm
  let eF := coverFormEquiv H M.H k hadm.2.1
  have hrange : Set.range (sobolevOp M c H k p hadm) =
      eF ⁻¹' Set.range (sobolevOp M c M.H k p hadm) := by
    ext y; constructor
    · rintro ⟨v, rfl⟩; exact ⟨eS v, (sobolevOp_conj M c H M.H k p hadm v).symm⟩
    · rintro ⟨w, hw⟩; refine ⟨eS.symm w, eF.injective ?_⟩
      rw [sobolevOp_conj M c H M.H k p hadm (eS.symm w), eS.apply_symm_apply, hw]
  refine ⟨hrange ▸ hclosed.preimage eF.continuous, ?_⟩
  let f : LinearMap.ker (sobolevOp M c H k p hadm) →ₗ[ℝ] LinearMap.ker (sobolevOp M c M.H k p hadm) :=
    { toFun := fun ⟨v, hv⟩ => ⟨eS v, by
        change sobolevOp M c M.H k p hadm (eS v) = 0
        rw [← sobolevOp_conj M c H M.H k p hadm v, show sobolevOp M c H k p hadm v = 0 from hv, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add eS _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul eS _ _) }
  have hf_inj : Function.Injective f := fun ⟨u, _⟩ ⟨v, _⟩ h =>
    Subtype.ext (eS.injective (congrArg Subtype.val h))
  exact FiniteDimensional.of_injective f hf_inj

/-- Conjunct 3 of `SobolevFredholm H k p c`: finite-dimensional kernel. -/
theorem sobolevFredholm_kernel {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    ∃ (r : ℕ) (κ : Fin r → Directions a), ∀ v, SobolevDirection H k p v →
      IsSobolevValue H k p c v 0 → ∃ t : Fin r → ℝ, v = ∑ i, t i • κ i := by
  haveI : FiniteDimensional ℝ (LinearMap.ker (sobolevOp M c H k p hadm)) :=
    (sobolevOp_semiFredholm M c H k p hadm).2
  let b := Module.finBasis ℝ (LinearMap.ker (sobolevOp M c H k p hadm))
  refine ⟨Module.finrank ℝ (LinearMap.ker (sobolevOp M c H k p hadm)),
    fun i => sourceBanachVal H k p hadm (b i).1, fun v hv hval => ?_⟩
  let vm := sourceBanachMk H k p hadm v hv
  have h0_sob : SobolevForm H k p 0 := smoothForm_sobolev (smoothForm_zero H) H k hadm.2.1
  have hker : vm ∈ LinearMap.ker (sobolevOp M c H k p hadm) := by
    change sobolevOp M c H k p hadm vm = 0
    rw [(isSobolevValue_iff M c H k p hadm vm h0_sob).1 hval, toFormBanach_zero]
  refine ⟨fun i => b.repr ⟨vm, hker⟩ i, ?_⟩
  have hsum : (⟨vm, hker⟩ : LinearMap.ker (sobolevOp M c H k p hadm)) = ∑ i, b.repr ⟨vm, hker⟩ i • b i :=
    (b.sum_repr ⟨vm, hker⟩).symm
  have hval_eq := congrArg (fun x : LinearMap.ker (sobolevOp M c H k p hadm) =>
    sourceBanachVal H k p hadm x.1) hsum
  simpa only [map_sum, _root_.map_smul, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using hval_eq

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
