import Mathlib

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

theorem orbitGammaNormMinimum (Γ : AddSubgroup ℂ)
    (hdiscrete : ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, Complex.abs γ < r → γ = 0)
    (S : Set ℂ) (hS : S ⊆ (Γ : Set ℂ)) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ z ∈ S, Complex.abs w ≤ Complex.abs z := by
  classical
  obtain ⟨r, hr, hsmall⟩ := hdiscrete
  obtain ⟨a, ha⟩ := hne
  let D := Metric.closedBall (0 : ℂ) (Complex.abs a)
  let T := S ∩ D
  have memD (z : ℂ) : z ∈ D ↔ Complex.abs z ≤ Complex.abs a := by
    change dist z 0 ≤ Complex.abs a ↔ _
    rw [dist_zero_right]
    rfl
  let U (c : ℂ) := Metric.ball c (r / 2)
  have cover : D ⊆ ⋃ c, U c := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) (Complex.abs a)).elim_finite_subcover
    U (fun _ => Metric.isOpen_ball) cover
  have centers (z : T) : ∃ c : (↑F : Set ℂ), z.val ∈ U c.val := by
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hF z.property.2)
    obtain ⟨hcF, hz⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c, hcF⟩, hz⟩
  choose center hcenter using centers
  have hinj : Function.Injective center := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hsmall _ (Γ.sub_mem (hS x.property.1) (hS y.property.1))
    have hx : dist x.val (center x).val < r / 2 := hcenter x
    have hy : dist y.val (center x).val < r / 2 := by
      rw [hxy]
      exact hcenter y
    have ht := dist_triangle x.val (center x).val y.val
    rw [dist_comm (center x).val y.val] at ht
    change ‖x.val - y.val‖ < r
    rw [← dist_eq_norm]
    linarith
  letI : Finite T := Finite.of_injective center hinj
  have hfin : T.Finite := Set.toFinite T
  have haT : a ∈ T := ⟨ha, (memD a).2 le_rfl⟩
  obtain ⟨w, hw, hmin⟩ := hfin.toFinset.exists_min_image Complex.abs
    ⟨a, hfin.mem_toFinset.mpr haT⟩
  have hwT : w ∈ T := hfin.mem_toFinset.mp hw
  refine ⟨w, hwT.1, fun z hz => ?_⟩
  by_cases hzD : z ∈ D
  · exact hmin z (hfin.mem_toFinset.mpr ⟨hz, hzD⟩)
  · exact ((memD w).1 hwT.2).trans (le_of_lt (lt_of_not_ge (mt (memD z).2 hzD)))

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
