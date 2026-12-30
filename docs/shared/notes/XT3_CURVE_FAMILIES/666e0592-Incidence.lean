import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-! The projective incidence relation for the local modification at a collision. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

def inc (z w : ℂ) : RiemannSphere → Prop
  | OnePoint.infty => w = 0
  | OnePoint.some t => z = t * w

variable {z w : ℂ} {s : RiemannSphere}

theorem inc_zero (s : RiemannSphere) : inc 0 0 s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe t => exact (mul_zero t).symm

theorem inc_reverse (z w : ℂ) (s : RiemannSphere) : inc z w s ↔ inc w z (inv s) := by
  induction s using OnePoint.rec with
  | infty => show w = 0 ↔ w = 0 * z; rw [zero_mul]
  | coe t =>
    rw [inv_coe]
    split_ifs with ht
    · show z = t * w ↔ z = 0
      rw [ht,zero_mul]
    · show z = t * w ↔ w = t⁻¹ * z
      constructor
      · intro e
        rw [e,inv_mul_cancel_left₀ ht]
      · intro e
        rw [e,mul_inv_cancel_left₀ ht]

theorem inc_chart (h : s ∈ chart0.source) : inc z w s ↔ z = chart0 s * w := by
  obtain ⟨t,rfl⟩ := (show s ∈ range OnePoint.some from h)
  rfl

theorem inc_inf (h : s ∈ chartInf.source) : inc z w s ↔ w = chartInf s * z :=
  (inc_reverse z w s).trans (inc_chart (show inv s ∈ chart0.source from h.2))

theorem inc_at_zero (hz : z ≠ 0) : inc z 0 s ↔ s = OnePoint.infty := by
  induction s using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe t => exact iff_of_false (fun e => hz (e.trans (mul_zero t))) (OnePoint.coe_ne_infty t)

theorem inc_at_ne (hw : w ≠ 0) : inc z w s ↔ s = OnePoint.some (z / w) := by
  induction s using OnePoint.rec with
  | infty => exact iff_of_false hw (OnePoint.infty_ne_coe _)
  | coe t =>
    have e : (OnePoint.some t : RiemannSphere) = OnePoint.some (z / w) ↔ t = z / w :=
      OnePoint.coe_injective.eq_iff
    rw [e,eq_div_iff hw]
    exact eq_comm

theorem inc_exists (z w : ℂ) : ∃ s, inc z w s := by
  by_cases hw : w = 0
  · exact ⟨OnePoint.infty,hw⟩
  exact ⟨OnePoint.some (z/w),(inc_at_ne hw).mpr rfl⟩

theorem inc_unique {s t : RiemannSphere} (h : z ≠ 0 ∨ w ≠ 0)
    (hs : inc z w s) (ht : inc z w t) : s = t := by
  by_cases hw : w = 0
  · have hz := h.resolve_right (not_not.mpr hw)
    subst w
    exact ((inc_at_zero hz).mp hs).trans ((inc_at_zero hz).mp ht).symm
  exact ((inc_at_ne hw).mp hs).trans ((inc_at_ne hw).mp ht).symm

variable {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℂ} {u : X → RiemannSphere}

theorem inc_limit (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hu : ContinuousAt u x)
    (h : ∃ᶠ y in 𝓝 x, inc (f y) (g y) (u y)) : inc (f x) (g x) (u x) := by
  by_cases hx : u x ∈ chart0.source
  · apply (inc_chart hx).mpr
    by_contra he
    have hc := ((chart0.continuousAt hx).comp hu).mul hg
    have h1 : ∀ᶠ y in 𝓝 x, u y ∈ chart0.source := hu (chart0.open_source.mem_nhds hx)
    have h2 : ∀ᶠ y in 𝓝 x, f y - chart0 (u y) * g y ≠ 0 :=
      (hf.sub hc).eventually_ne (sub_ne_zero.mpr he)
    obtain ⟨y,hy,hu',h'⟩ := (h.and_eventually (h1.and h2)).exists
    exact h' (sub_eq_zero.mpr ((inc_chart hu').mp hy))
  have hi : u x ∈ chartInf.source := by
    rw [mem_chartInf_source]
    intro e
    apply hx
    rw [e,mem_chart0_source]
    exact OnePoint.coe_ne_infty 0
  apply (inc_inf hi).mpr
  by_contra he
  have hc := ((chartInf.continuousAt hi).comp hu).mul hf
  have h1 : ∀ᶠ y in 𝓝 x, u y ∈ chartInf.source := hu (chartInf.open_source.mem_nhds hi)
  have h2 : ∀ᶠ y in 𝓝 x, g y - chartInf (u y) * f y ≠ 0 :=
    (hg.sub hc).eventually_ne (sub_ne_zero.mpr he)
  obtain ⟨y,hy,hu',h'⟩ := (h.and_eventually (h1.and h2)).exists
  exact h' (sub_eq_zero.mpr ((inc_inf hu').mp hy))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
