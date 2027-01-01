import ImplicitAtlas.Impl.Full.GW.CokernelComparison.CokernelTransferAux

/-!
# Transfer of finite-dimensional cokernel and `HitsSobolevCokernel ↔ HitsSmoothCokernel`

Given finite-dimensional cokernel of `sobolevOp` at `(M.H, 6, 2)`, extracts a finite smooth
spanning family of cokernel representatives via `smooth_dense_form` and `smooth_regularity`,
and transfers `SobolevFredholm H k p c` and `HitsSobolevCokernel H k p c lam ↔ HitsSmoothCokernel c lam`
to every cover `H` and every `AdmissibleExponents k p`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- From finite-dimensional cokernel at `(M.H, 6, 2)`, extract finitely many smooth forms
spanning the smooth cokernel `C^∞ / D∂̄(C^∞)`. -/
theorem smooth_finite_cokernel_of_k6 {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (hcok : FiniteDimensional ℝ
      (FormBanach M.H 6 2 (admissible_isSobolevExponent admissible_six_two) ⧸
        LinearMap.range (sobolevOp M c M.H 6 2 admissible_six_two).toLinearMap)) :
    ∃ (r : ℕ) (χ : Fin r → NormalizedSections J a.domain a.u),
      (∀ i, SmoothForm a (χ i)) ∧
      ∀ η, SmoothForm a η → ∃ v, SmoothDirection a v ∧ ∃ t : Fin r → ℝ,
        η = linearizedDbar c v + ∑ i, t i • χ i := by
  set hp := admissible_isSobolevExponent admissible_six_two
  let R : Submodule ℝ (FormBanach M.H 6 2 hp) :=
    LinearMap.range (sobolevOp M c M.H 6 2 admissible_six_two).toLinearMap
  haveI : FiniteDimensional ℝ (FormBanach M.H 6 2 hp ⧸ R) := hcok
  let S_sm : Submodule ℝ (FormBanach M.H 6 2 hp) :=
    { carrier := {y | ∃ (η : NormalizedSections J a.domain a.u) (hη : SmoothForm a η),
        y = toFormBanach M.H 6 hp η (smoothForm_sobolev hη M.H 6 (by norm_num))}
      zero_mem' := ⟨0, smoothForm_zero M.H, (toFormBanach_zero M.H 6 hp _).symm⟩
      add_mem' := by
        rintro _ _ ⟨η₁, h₁, rfl⟩ ⟨η₂, h₂, rfl⟩
        exact ⟨η₁ + η₂, smoothForm_add M.H h₁ h₂, (toFormBanach_add M.H 6 hp _ _ _).symm⟩
      smul_mem' := by
        rintro s _ ⟨η, hη, rfl⟩
        exact ⟨s • η, smoothForm_smul M.H s hη, (toFormBanach_smul M.H 6 hp s _ _).symm⟩ }
  let Q_sm : Submodule ℝ (FormBanach M.H 6 2 hp ⧸ R) := S_sm.map R.mkQ
  haveI : FiniteDimensional ℝ Q_sm :=
    FiniteDimensional.of_injective Q_sm.subtype Subtype.val_injective
  let b := Module.finBasis ℝ Q_sm
  have hlift : ∀ i : Fin (Module.finrank ℝ Q_sm),
      ∃ (χ : NormalizedSections J a.domain a.u) (hχ : SmoothForm a χ),
        R.mkQ (toFormBanach M.H 6 hp χ (smoothForm_sobolev hχ M.H 6 (by norm_num))) = (b i).1 := by
    intro i
    obtain ⟨y, ⟨χ, hχ, rfl⟩, hy⟩ := (b i).2
    exact ⟨χ, hχ, hy⟩
  choose χ hχ hχ_eq using hlift
  refine ⟨Module.finrank ℝ Q_sm, χ, hχ, fun η hη => ?_⟩
  set y := toFormBanach M.H 6 hp η (smoothForm_sobolev hη M.H 6 (by norm_num))
  have hyQ : R.mkQ y ∈ Q_sm := ⟨y, ⟨η, hη, rfl⟩, rfl⟩
  let t : Fin (Module.finrank ℝ Q_sm) → ℝ := fun i => b.repr ⟨R.mkQ y, hyQ⟩ i
  have hsum_sm : SmoothForm a (∑ i, t i • χ i) := by
    have hgen : ∀ s : Finset (Fin (Module.finrank ℝ Q_sm)),
        SmoothForm a (∑ i ∈ s, t i • χ i) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using smoothForm_zero M.H
      | @insert i₀ s hi₀ ih =>
        rw [Finset.sum_insert hi₀]; exact smoothForm_add M.H (smoothForm_smul M.H (t i₀) (hχ i₀)) ih
    exact hgen Finset.univ
  have hdiff_sm : SmoothForm a (η - ∑ i, t i • χ i) := smoothForm_sub M.H hη hsum_sm
  have hdiff_sob : SobolevForm M.H 6 2 (η - ∑ i, t i • χ i) :=
    smoothForm_sobolev hdiff_sm M.H 6 (by norm_num)
  have hmemR : toFormBanach M.H 6 hp (η - ∑ i, t i • χ i) hdiff_sob ∈ R := by
    rw [← Submodule.Quotient.mk_eq_zero R]
    change R.mkQ (toFormBanach M.H 6 hp (η - ∑ i, t i • χ i) hdiff_sob) = 0
    rw [toFormBanach_sub M.H 6 hp (smoothForm_sobolev hη M.H 6 (by norm_num))
        (smoothForm_sobolev hsum_sm M.H 6 (by norm_num)) hdiff_sob,
      map_sub, ← finSpanCLM_eq_toFormBanach M.H 6 (by norm_num) χ
        (fun i => smoothForm_sobolev (hχ i) M.H 6 (by norm_num)) t (smoothForm_sobolev hsum_sm M.H 6 (by norm_num))]
    change R.mkQ y - R.mkQ (∑ i, t i • toFormBanach M.H 6 hp (χ i) (smoothForm_sobolev (hχ i) M.H 6 (by norm_num))) = 0
    have hsum_q : ∑ i, t i • (b i).1 = R.mkQ y := by
      have h := congrArg Subtype.val (b.sum_repr ⟨R.mkQ y, hyQ⟩)
      simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, t] using h
    simp only [map_sum, _root_.map_smul, hχ_eq, hsum_q, sub_self]
  obtain ⟨v, hv⟩ := hmemR
  have hval : IsSobolevValue M.H 6 2 c (sourceBanachVal M.H 6 2 admissible_six_two v) (η - ∑ i, t i • χ i) :=
    (isSobolevValue_iff M c M.H 6 2 admissible_six_two v hdiff_sob).2 hv
  obtain ⟨hv_sm, hlin⟩ := smooth_regularity M c M.H 6 2 admissible_six_two
    (sourceBanachVal_mem M.H 6 2 admissible_six_two v) hdiff_sm hval
  exact ⟨sourceBanachVal M.H 6 2 admissible_six_two v, hv_sm, t, eq_add_of_sub_eq hlin.symm⟩

/-- Main transfer theorem: finite-dimensional cokernel at `(M.H, 6, 2)` implies `SobolevFredholm`
and `HitsSobolevCokernel ↔ HitsSmoothCokernel` for EVERY cover `H` and EVERY `AdmissibleExponents k p`. -/
theorem cokernel_comparison_of_k6 {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (hcok : FiniteDimensional ℝ
      (FormBanach M.H 6 2 (admissible_isSobolevExponent admissible_six_two) ⧸
        LinearMap.range (sobolevOp M c M.H 6 2 admissible_six_two).toLinearMap))
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    SobolevFredholm H k p c ∧
    ∀ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
      IsPerturbation a lam → (HitsSobolevCokernel H k p c lam ↔ HitsSmoothCokernel c lam) := by
  set hp := admissible_isSobolevExponent hadm
  obtain ⟨hdef, hbd⟩ := sobolevFredholm_defined_and_bounded M c H k p hadm
  have hker := sobolevFredholm_kernel M c H k p hadm
  obtain ⟨r, χ, hχ_sm, hχ_span⟩ := smooth_finite_cokernel_of_k6 M c hcok
  -- Helper: if a CLM `L : (Fin m → ℝ) →L[ℝ] FormBanach` hits every smooth form mod `sobolevOp`, then
  -- `sobolevOp + L` is surjective onto `FormBanach`.
  have hsurj : ∀ {m : ℕ} (L : (Fin m → ℝ) →L[ℝ] FormBanach H k p hp),
      (∀ η (hη : SmoothForm a η), ∃ v e, sobolevOp M c H k p hadm v + L e =
        toFormBanach H k hp η (smoothForm_sobolev hη H k hadm.2.1)) →
      ∀ y : FormBanach H k p hp, ∃ v e, sobolevOp M c H k p hadm v + L e = y := by
    intro m L hL y
    let D : SourceBanach H k p hadm × (Fin m → ℝ) →L[ℝ] FormBanach H k p hp :=
      (sobolevOp M c H k p hadm).coprod L
    have hD_closed : IsClosed (Set.range D) :=
      isClosed_range_prod_of_left D (by
        have hcomp : D.comp (ContinuousLinearMap.inl ℝ (SourceBanach H k p hadm) (Fin m → ℝ)) =
            sobolevOp M c H k p hadm := by ext v; simp [D]
        rw [hcomp]; exact (sobolevOp_semiFredholm M c H k p hadm).1)
    have hsub : {z : FormBanach H k p hp | ∃ (η : NormalizedSections J a.domain a.u) (hη : SmoothForm a η),
        z = toFormBanach H k hp η (smoothForm_sobolev hη H k hadm.2.1)} ⊆ Set.range D := by
      rintro z ⟨η, hη, rfl⟩
      obtain ⟨v, e, hve⟩ := hL η hη
      exact ⟨(v, e), hve⟩
    have huniv : Set.range D = Set.univ := by
      rw [← hD_closed.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hsub) (smooth_dense_formBanach H k hadm.2.1).closure_eq
    obtain ⟨⟨v, e⟩, hve⟩ := Set.eq_univ_iff_forall.1 huniv y
    exact ⟨v, e, hve⟩
  refine ⟨⟨hdef, hbd, hker, r, χ, fun i => smoothForm_sobolev (hχ_sm i) H k hadm.2.1, fun ζ hζ => ?_⟩,
    fun m lam hlam => ⟨fun hsob η hη => ?_, fun hsm ζ hζ => ?_⟩⟩
  · -- Part 4 of `SobolevFredholm`
    let L := finSpanCLM H k hadm.2.1 χ (fun i => smoothForm_sobolev (hχ_sm i) H k hadm.2.1)
    obtain ⟨v, t, hvt⟩ := hsurj L (fun η hη => by
      obtain ⟨w, hw, t, hwt⟩ := hχ_span η hη
      refine ⟨sourceBanachMk H k p hadm w (smoothDirection_sobolev hw H k hadm.2.1), t, ?_⟩
      have hsum_sm : SmoothForm a (∑ i, t i • χ i) := by
        have hgen : ∀ s : Finset (Fin r), SmoothForm a (∑ i ∈ s, t i • χ i) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using smoothForm_zero H
          | @insert i₀ s hi₀ ih =>
            rw [Finset.sum_insert hi₀]; exact smoothForm_add H (smoothForm_smul H (t i₀) (hχ_sm i₀)) ih
        exact hgen Finset.univ
      rw [sobolevOp_smooth M c H k p hadm hw,
        finSpanCLM_eq_toFormBanach H k hadm.2.1 χ _ t (smoothForm_sobolev hsum_sm H k hadm.2.1),
        ← toFormBanach_add H k hp _ _ (hwt ▸ smoothForm_sobolev hη H k hadm.2.1)]
      congr 1; exact hwt.symm) (toFormBanach H k hp ζ hζ)
    have hsum_sob : SobolevForm H k p (∑ i, t i • χ i) := by
      have hgen : ∀ s : Finset (Fin r), SmoothForm a (∑ i ∈ s, t i • χ i) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using smoothForm_zero H
        | @insert i₀ s hi₀ ih =>
          rw [Finset.sum_insert hi₀]; exact smoothForm_add H (smoothForm_smul H (t i₀) (hχ_sm i₀)) ih
      exact smoothForm_sobolev (hgen Finset.univ) H k hadm.2.1
    refine ⟨sourceBanachVal H k p hadm v, sourceBanachVal_mem H k p hadm v, t, ?_⟩
    rw [isSobolevValue_iff M c H k p hadm v (sobolevForm_sub H k hadm.2.1 hζ hsum_sob),
      toFormBanach_sub H k hp hζ hsum_sob _, ← finSpanCLM_eq_toFormBanach H k hadm.2.1 χ _ t hsum_sob]
    exact eq_sub_of_add_eq hvt
  · -- `HitsSobolevCokernel → HitsSmoothCokernel`
    obtain ⟨v, hv, e, hval⟩ := hsob η (smoothForm_sobolev hη H k hadm.2.1)
    have hdiff_sm : SmoothForm a (η - lam e) := smoothForm_sub H hη (hlam.1 e)
    obtain ⟨hv_sm, hlin⟩ := smooth_regularity M c H k p hadm hv hdiff_sm hval
    exact ⟨v, hv_sm, e, eq_add_of_sub_eq hlin.symm⟩
  · -- `HitsSmoothCokernel → HitsSobolevCokernel`
    let L : (Fin m → ℝ) →L[ℝ] FormBanach H k p hp := LinearMap.toContinuousLinearMap
      { toFun := fun e => toFormBanach H k hp (lam e) (smoothForm_sobolev (hlam.1 e) H k hadm.2.1)
        map_add' := fun e₁ e₂ => by
          have h := toFormBanach_add H k hp (smoothForm_sobolev (hlam.1 e₁) H k hadm.2.1)
            (smoothForm_sobolev (hlam.1 e₂) H k hadm.2.1)
            (map_add lam e₁ e₂ ▸ smoothForm_sobolev (hlam.1 (e₁ + e₂)) H k hadm.2.1)
          dsimp only; rw [← h]; congr 1; exact map_add lam e₁ e₂
        map_smul' := fun s e => by
          have h := toFormBanach_smul H k hp s (smoothForm_sobolev (hlam.1 e) H k hadm.2.1)
            (_root_.map_smul lam s e ▸ smoothForm_sobolev (hlam.1 (s • e)) H k hadm.2.1)
          dsimp only [RingHom.id_apply]; rw [← h]; congr 1; exact _root_.map_smul lam s e }
    obtain ⟨v, e, hve⟩ := hsurj L (fun η hη => by
      obtain ⟨w, hw, e, hwe⟩ := hsm η hη
      refine ⟨sourceBanachMk H k p hadm w (smoothDirection_sobolev hw H k hadm.2.1), e, ?_⟩
      rw [sobolevOp_smooth M c H k p hadm hw]
      change toFormBanach H k hp (linearizedDbar c w) _ + toFormBanach H k hp (lam e) _ = _
      rw [← toFormBanach_add H k hp _ _ (hwe ▸ smoothForm_sobolev hη H k hadm.2.1)]
      congr 1; exact hwe.symm) (toFormBanach H k hp ζ hζ)
    refine ⟨sourceBanachVal H k p hadm v, sourceBanachVal_mem H k p hadm v, e, ?_⟩
    rw [isSobolevValue_iff M c H k p hadm v (sobolevForm_sub H k hadm.2.1 hζ (smoothForm_sobolev (hlam.1 e) H k hadm.2.1)),
      toFormBanach_sub H k hp hζ _ _]
    exact eq_sub_of_add_eq hve

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
