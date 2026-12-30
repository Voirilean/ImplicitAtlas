import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-!
# Radial ball homeomorphism and codimension-two coordinate hyperplanes

Provides:
- `ballHomeomorph`: radial homeomorphism from `Metric.ball (0 : E) r` onto `E`
  for any real normed space `E` and `r > 0`, sending `0 ↦ 0` and scaling by a
  strictly positive scalar.
- `codimensionTwo_gwChartParameters`: each nodal coordinate hyperplane
  `{w | w.1 i = 0}` in `AN.GWChartParameters a b` satisfies `AN.CodimensionTwo`.
-/

noncomputable section
open Set Topology
open ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.RadialChart

/-- Radial homeomorphism from the open ball `Metric.ball (0 : E) r` onto `E`,
given by `x ↦ (r - ‖x‖)⁻¹ • x` with inverse `y ↦ (r / (1 + ‖y‖)) • y`. -/
def ballHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : ↥(Metric.ball (0 : E) r) ≃ₜ E where
  toFun x := (r - ‖x.val‖)⁻¹ • x.val
  invFun y := ⟨(r / (1 + ‖y‖)) • y, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : 0 < 1 + ‖y‖ := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
    nlinarith [norm_nonneg y]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hx : ‖x.val‖ < r := by
      have h := x.property; rw [Metric.mem_ball, dist_zero_right] at h; exact h
    have hpos : 0 < r - ‖x.val‖ := sub_pos.mpr hx
    have hnorm : ‖(r - ‖x.val‖)⁻¹ • x.val‖ = ‖x.val‖ / (r - ‖x.val‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    rw [hnorm, smul_smul]
    have hcoeff : r / (1 + ‖x.val‖ / (r - ‖x.val‖)) * (r - ‖x.val‖)⁻¹ = 1 := by
      have hne : r - ‖x.val‖ ≠ 0 := hpos.ne'
      have h1 : 1 + ‖x.val‖ / (r - ‖x.val‖) = r / (r - ‖x.val‖) := by
        field_simp [hne]
      rw [h1]
      field_simp [hr.ne', hne]
    rw [hcoeff, one_smul]
  right_inv y := by
    dsimp only
    have h1 : 0 < 1 + ‖y‖ := by positivity
    have hnorm : ‖(r / (1 + ‖y‖)) • y‖ = r * ‖y‖ / (1 + ‖y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    rw [hnorm, smul_smul]
    have hcoeff : (r - r * ‖y‖ / (1 + ‖y‖))⁻¹ * (r / (1 + ‖y‖)) = 1 := by
      have hsub : r - r * ‖y‖ / (1 + ‖y‖) = r / (1 + ‖y‖) := by
        field_simp [h1.ne']; ring
      rw [hsub]
      have hne : r / (1 + ‖y‖) ≠ 0 := div_ne_zero hr.ne' h1.ne'
      exact inv_mul_cancel₀ hne
    rw [hcoeff, one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_ continuous_subtype_val
    refine Continuous.inv₀ (continuous_const.sub continuous_subtype_val.norm) ?_
    intro x
    have hx : ‖x.val‖ < r := by
      have h := x.property; rw [Metric.mem_ball, dist_zero_right] at h; exact h
    exact (sub_pos.mpr hx).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul ?_ continuous_id
    refine continuous_const.div (continuous_const.add continuous_norm) ?_
    intro y
    exact (show 0 < 1 + ‖y‖ by positivity).ne'

lemma ballHomeomorph_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    ballHomeomorph hr ⟨(0 : E), Metric.mem_ball_self hr⟩ = 0 := by
  simp [ballHomeomorph]

lemma ballHomeomorph_fst_eq_zero_iff {a b : ℕ} {r : ℝ} (hr : 0 < r)
    (x : ↥(Metric.ball (0 : AN.GWChartParameters a b) r)) (i : Fin a) :
    (ballHomeomorph hr x).1 i = 0 ↔ x.val.1 i = 0 := by
  have hx : ‖x.val‖ < r := by
    have h := x.property; rw [Metric.mem_ball, dist_zero_right] at h; exact h
  have hne : (r - ‖x.val‖)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hx).ne'
  change (r - ‖x.val‖)⁻¹ • x.val.1 i = 0 ↔ x.val.1 i = 0
  rw [smul_eq_zero]
  simp [hne]

/-- Real linear equivalence from any finite-dimensional real normed space of
dimension `k` to `EuclideanSpace ℝ (Fin k)`. -/
def equivEuclideanOfFinrankEq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E = k) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ((Module.finBasisOfFinrankEq ℝ E hk).equivFun.trans
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

/-- Coordinate splitting on `AN.GWChartParameters a b` isolating the `i`-th complex
coordinate into the second factor `EuclideanSpace ℝ (Fin 2)`. -/
def splitNodeEquiv (a b n : ℕ) (h : 2 * a + b = n) (i : Fin a) :
    AN.GWChartParameters a b ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (n - 2)) × EuclideanSpace ℝ (Fin 2)) := by
  let restEquiv : (Fin a → ℂ) ≃ₗ[ℝ] (({j : Fin a // j ≠ i} → ℂ) × ℂ) :=
    { toFun := fun v => (fun j => v j.val, v i)
      invFun := fun p j => if hj : j = i then p.2 else p.1 ⟨j, hj⟩
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl
      left_inv := fun v => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun p => by
        ext j
        · simp [j.property]
        · simp }
  let rearrange : AN.GWChartParameters a b ≃ₗ[ℝ]
      ((({j : Fin a // j ≠ i} → ℂ) × (Fin b → ℝ)) × ℂ) :=
    { toFun := fun w => ((fun j => w.1 j.val, w.2), w.1 i)
      invFun := fun p => (restEquiv.symm (p.1.1, p.2), p.1.2)
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl
      left_inv := fun w => by
        ext j
        · exact congrFun (restEquiv.left_inv w.1) j
        · rfl
      right_inv := fun p => by
        ext j
        · change (restEquiv.symm (p.1.1, p.2)) j.val = p.1.1 j
          exact congrFun (congrArg Prod.fst (restEquiv.right_inv (p.1.1, p.2))) j
        · rfl
        · change (restEquiv.symm (p.1.1, p.2)) i = p.2
          exact congrArg Prod.snd (restEquiv.right_inv (p.1.1, p.2)) }
  have hcard : Fintype.card {j : Fin a // j ≠ i} = a - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hfin_rest : Module.finrank ℝ (({j : Fin a // j ≠ i} → ℂ) × (Fin b → ℝ)) = n - 2 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      hcard, Complex.finrank_real_complex, smul_eq_mul, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_self, smul_eq_mul,
      mul_one]
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i)
    omega
  have hfin_c : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  exact rearrange.toContinuousLinearEquiv.trans
    ((equivEuclideanOfFinrankEq _ hfin_rest).prod
      (equivEuclideanOfFinrankEq ℂ hfin_c))

lemma splitNodeEquiv_snd_eq_zero_iff (a b n : ℕ) (h : 2 * a + b = n) (i : Fin a)
    (w : AN.GWChartParameters a b) :
    (splitNodeEquiv a b n h i w).2 = 0 ↔ w.1 i = 0 := by
  change (equivEuclideanOfFinrankEq ℂ Complex.finrank_real_complex) (w.1 i) = 0 ↔ w.1 i = 0
  exact map_eq_zero_iff _ (equivEuclideanOfFinrankEq ℂ Complex.finrank_real_complex).injective

/-- Every single nodal hyperplane `{t | (e t).1 i = 0}` pulled back along a
homeomorphism `e : X ≃ₜ AN.GWChartParameters a b` has codimension two. -/
theorem codimensionTwo_of_homeomorph {X : Type} [TopologicalSpace X]
    {a b n : ℕ} (h : 2 * a + b = n) (e : X ≃ₜ AN.GWChartParameters a b) (i : Fin a) :
    AN.CodimensionTwo (Set.univ : Set X) {t : X | (e t).1 i = 0} n := by
  intro x _
  refine ⟨Set.univ, isOpen_univ, mem_univ x, Subset.rfl, ?_⟩
  refine ⟨(Homeomorph.Set.univ X).trans (e.trans (splitNodeEquiv a b n h i).toHomeomorph), ?_⟩
  intro t
  exact splitNodeEquiv_snd_eq_zero_iff a b n h i (e t.val)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.RadialChart
