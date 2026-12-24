import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.Closed

/-!
# The compact self-adjoint inverse of a nondegenerate orbit operator

Pardon, arXiv:1309.2370v6, Proposition C.11.1 (p.188).  For an injective self-adjoint orbit
operator whose bounded graph sequences are compact, the range is closed (by the coercive bound)
and has trivial orthogonal complement (by the equality of the adjoint graph with the graph).
The inverse of the resulting bijection is a bounded symmetric compact operator on `L²`,
nonzero because the fibre is nontrivial.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- The orbit space `L²` has a nonzero element for a nontrivial fibre. -/
private theorem orbitL2_exists_ne_zero [Nontrivial V] : ∃ y : OrbitL2 V, y ≠ 0 := by
  haveI : IsFiniteMeasure orbitMeasure := by unfold orbitMeasure; infer_instance
  have hμ : orbitMeasure ≠ 0 := by
    unfold orbitMeasure
    intro h
    rw [Measure.restrict_eq_zero, Real.volume_Ioc] at h
    norm_num at h
  haveI : (ae orbitMeasure).NeBot := ae_neBot.2 hμ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hm : Memℒp (fun _ : ℝ => v) 2 orbitMeasure := memℒp_const v
  refine ⟨hm.toLp _, fun h => hv ?_⟩
  have h1 := hm.coeFn_toLp
  rw [h] at h1
  obtain ⟨t, ht⟩ := (h1.symm.trans (Lp.coeFn_zero V 2 orbitMeasure)).exists
  exact ht

/-- Pardon C.11.1: the actual inverse of a nondegenerate self-adjoint orbit operator is a
nonzero compact symmetric bounded operator on `L²`. -/
theorem compactInverseOfGraph [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) :
    ∃ T : OrbitL2 V →L[ℝ] OrbitL2 V,
      (∀ y : OrbitL2 V, ∃ u : ↥(orbitH1 V), A u = y ∧ u.val = T y) ∧
      (∀ u : ↥(orbitH1 V), T (A u) = u.val) ∧
      (∀ y z : OrbitL2 V, ⟪T y, z⟫ = ⟪y, T z⟫) ∧ T ≠ 0 ∧
      (∀ f : ℕ → OrbitL2 V, (∀ n, ‖f n‖ ≤ 1) →
        ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
          Filter.Tendsto (fun n => T (f (φ n))) Filter.atTop (𝓝 y)) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨hclosed, c, hc, hco⟩ := closedAndCoercive A hs hi hcompact
  have hbound : ∀ u : ↥(orbitH1 V), ‖u.val‖ ≤ c⁻¹ * ‖A u‖ := fun u => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hco u
  have hR : IsClosed (LinearMap.range A : Set (OrbitL2 V)) := by
    refine IsSeqClosed.isClosed fun z w hz hw => ?_
    simp only [SetLike.mem_coe, LinearMap.mem_range] at hz ⊢
    choose u hu using hz
    have hz' : Filter.Tendsto (fun n => A (u n)) Filter.atTop (𝓝 w) := by
      simpa only [hu] using hw
    obtain ⟨M, hM⟩ := hw.norm.bddAbove_range
    have hM' : ∀ n, ‖A (u n)‖ ≤ M := fun n => by
      rw [hu n]
      exact hM ⟨n, rfl⟩
    obtain ⟨y, φ, hφ, hy⟩ := hcompact u ⟨c⁻¹ * M + M, fun n =>
      add_le_add ((hbound (u n)).trans
        (mul_le_mul_of_nonneg_left (hM' n) (inv_nonneg.2 hc.le))) (hM' n)⟩
    obtain ⟨v, -, hv⟩ := hclosed (fun n => u (φ n)) y w hy (hz'.comp hφ.tendsto_atTop)
    exact ⟨v, hv⟩
  have hsurj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top]
    haveI : CompleteSpace (LinearMap.range A) := hR.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h0 : ∀ u : ↥(orbitH1 V), orbitInner (A u) w = orbitInner u.val 0 := fun u => by
      have h := (Submodule.mem_orthogonal _ _).1 hw (A u) (LinearMap.mem_range_self A u)
      simpa only [orbitInner, inner_zero_right] using h
    obtain ⟨h, e⟩ := (hs.2 w 0).1 h0
    have h1 : (⟨w, h⟩ : ↥(orbitH1 V)) = 0 := hi (by rw [e, map_zero])
    exact congrArg Subtype.val h1
  let e := LinearEquiv.ofBijective A ⟨hi, hsurj⟩
  have hAe : ∀ y, A (e.symm y) = y := fun y => e.apply_symm_apply y
  have hTA : ∀ u, e.symm (A u) = u := fun u => e.symm_apply_apply u
  have hTbound : ∀ y : OrbitL2 V,
      ‖((orbitH1 V).subtype ∘ₗ e.symm.toLinearMap) y‖ ≤ c⁻¹ * ‖y‖ := fun y => by
    have h := hbound (e.symm y)
    rwa [hAe] at h
  let T := ((orbitH1 V).subtype ∘ₗ e.symm.toLinearMap).mkContinuous c⁻¹ hTbound
  have hT : ∀ y, T y = (e.symm y).val := fun _ => rfl
  refine ⟨T, fun y => ⟨e.symm y, hAe y, (hT y).symm⟩, fun u => by rw [hT, hTA],
    fun y z => ?_, fun h0 => ?_, fun f hf => ?_⟩
  · have h := (hs.2 (e.symm y).val y).2 ⟨(e.symm y).2, hAe y⟩ (e.symm z)
    rw [hAe] at h
    calc ⟪T y, z⟫ = ⟪z, (e.symm y).val⟫ := real_inner_comm _ _
      _ = ⟪(e.symm z).val, y⟫ := h
      _ = ⟪y, T z⟫ := real_inner_comm _ _
  · obtain ⟨y, hy⟩ := orbitL2_exists_ne_zero (V := V)
    refine hy ?_
    have h1 : e.symm y = 0 := Subtype.ext (by
      rw [← hT, h0, ContinuousLinearMap.zero_apply, ZeroMemClass.coe_zero])
    rw [← hAe y, h1, map_zero]
  · have h1 : ∀ n, ‖(e.symm (f n)).val‖ + ‖A (e.symm (f n))‖ ≤ c⁻¹ + 1 := fun n => by
      refine add_le_add ((hbound _).trans ?_) (by rw [hAe]; exact hf n)
      rw [hAe]
      exact mul_le_of_le_one_right (inv_nonneg.2 hc.le) (hf n)
    exact hcompact (fun n => e.symm (f n)) ⟨c⁻¹ + 1, h1⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
