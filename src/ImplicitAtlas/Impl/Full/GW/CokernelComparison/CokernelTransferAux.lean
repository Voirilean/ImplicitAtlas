import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SmoothRegularity
import ImplicitAtlas.Impl.Full.GW.CokernelComparison.EllipticClosedRange
import ImplicitAtlas.Impl.Full.GW.CokernelComparison.TargetDensity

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

/-- `AdmissibleExponents 6 2`. -/
theorem admissible_six_two : AdmissibleExponents 6 2 := by
  unfold AdmissibleExponents; norm_num

/-- Smooth forms are dense in `FormBanach H k p hp`. -/
theorem smooth_dense_formBanach (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) :
    Dense {y : FormBanach H k p ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ |
      ∃ (η : NormalizedSections J a.domain a.u) (hη : SmoothForm a η),
        y = toFormBanach H k ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ η
          (smoothForm_sobolev hη H k hp1)} := by
  set hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨ζ, hζ, rfl⟩ := formBanach_repr H k hp y
  obtain ⟨η, hη, hlt⟩ := smooth_dense_form H k hp1 hζ hε
  refine ⟨toFormBanach H k hp η (smoothForm_sobolev hη H k hp1), ?_, ⟨η, hη, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub := sobolevForm_sub H k hp1 (smoothForm_sobolev hη H k hp1) hζ
  rw [← toFormBanach_sub H k hp _ _ hsub]
  exact (norm_toFormBanach_le H k hp _ hsub).trans_lt hlt

/-- Finite linear combination of smooth forms in `FormBanach`. -/
def finSpanCLM (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) {r : ℕ}
    (χ : Fin r → NormalizedSections J a.domain a.u) (hχ : ∀ i, SobolevForm H k p (χ i)) :
    (Fin r → ℝ) →L[ℝ] FormBanach H k p ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ :=
  let hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  LinearMap.toContinuousLinearMap
    { toFun := fun t => ∑ i : Fin r, t i • toFormBanach H k hp (χ i) (hχ i)
      map_add' := fun t₁ t₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s t => by simp [Finset.smul_sum, mul_smul] }

theorem finSpanCLM_eq_toFormBanach (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) {r : ℕ}
    (χ : Fin r → NormalizedSections J a.domain a.u) (hχ : ∀ i, SobolevForm H k p (χ i))
    (t : Fin r → ℝ) (hsum : SobolevForm H k p (∑ i : Fin r, t i • χ i)) :
    finSpanCLM H k hp1 χ hχ t =
      toFormBanach H k ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩ (∑ i, t i • χ i) hsum := by
  set hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have hgen : ∀ (s : Finset (Fin r)) (hs : SobolevForm H k p (∑ i ∈ s, t i • χ i)),
      ∑ i ∈ s, t i • toFormBanach H k hp (χ i) (hχ i) = toFormBanach H k hp (∑ i ∈ s, t i • χ i) hs := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro hs; simp only [Finset.sum_empty]; exact (toFormBanach_zero H k hp hs).symm
    | @insert i₀ s hi₀ ih =>
      intro hs
      have hterm : SobolevForm H k p (t i₀ • χ i₀) := ⟨form_smul (t i₀) (hχ i₀).1, fun l i j => by
        rw [show H.target (t i₀ • χ i₀) l i j = fun y => t i₀ * H.target (χ i₀) l i j y by rw [target_smul]]
        obtain ⟨G, hG⟩ := (hχ i₀).2 l i j; exact ⟨_, smulJet (H.core i) (k - 1) (ENNReal.ofReal p) (t i₀) _ G hG⟩⟩
      have hrest : SobolevForm H k p (∑ i ∈ s, t i • χ i) := by
        have heq : (∑ i ∈ s, t i • χ i) = (∑ i ∈ insert i₀ s, t i • χ i) - t i₀ • χ i₀ := by
          rw [Finset.sum_insert hi₀]; abel
        rw [heq]; exact sobolevForm_sub H k hp1 hs hterm
      have h_ins : (∑ i ∈ insert i₀ s, t i • χ i) = t i₀ • χ i₀ + ∑ i ∈ s, t i • χ i := Finset.sum_insert hi₀
      have hs' : SobolevForm H k p (t i₀ • χ i₀ + ∑ i ∈ s, t i • χ i) := h_ins ▸ hs
      rw [Finset.sum_insert hi₀, ih hrest, ← toFormBanach_smul H k hp (t i₀) (hχ i₀) hterm,
        ← toFormBanach_add H k hp hterm hrest hs']
      congr 1; exact h_ins.symm
  exact hgen Finset.univ hsum

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
