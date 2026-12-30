import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverOrbits

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped unitInterval

theorem radial_convex {U : Set ℂ} (hc : Convex ℝ U) (hne : U.Nonempty) : radial U := by
  obtain ⟨a,ha⟩ := hne
  let H := fun b : U × I => (1 - b.2.val) • a + b.2.val • b.1.val
  have hm : ∀ b, H b ∈ U := fun b =>
    hc ha b.1.property (sub_nonneg.mpr b.2.property.2) b.2.property.1 (sub_add_cancel _ _)
  have ht : Continuous (fun b : U × I => b.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hv : Continuous (fun b : U × I => b.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous H :=
    ((continuous_const.sub ht).smul continuous_const).add (ht.smul hv)
  refine ⟨⟨a,ha⟩,fun b => ⟨H b,hm b⟩,hu.subtype_mk _,?_,?_⟩
  · intro z
    apply Subtype.ext
    change H (z,0) = a
    simp [H]
  intro z
  apply Subtype.ext
  change H (z,1) = z.val
  simp [H]

def ringDomain (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

theorem ringDomain_open (a b : ℝ) : IsOpen (ringDomain a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem ringDomain_nonzero {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ ringDomain a b) : z ≠ 0 :=
  norm_pos_iff.mp (ha.trans_lt hz.1)

theorem ring_log_convex (a b : ℝ) : Convex ℝ (Complex.exp ⁻¹' ringDomain a b) := by
  intro x hx y hy r t hr ht hs
  simp only [mem_preimage,ringDomain,mem_setOf_eq,Complex.norm_eq_abs,Complex.abs_exp,Complex.add_re,
    Complex.smul_re,smul_eq_mul] at hx hy ⊢
  by_cases h : x.re ≤ y.re
  · have h1 : x.re ≤ r * x.re + t * y.re := by
      nlinarith [mul_le_mul_of_nonneg_left h ht,congrArg (fun u => u * x.re) hs]
    have h2 : r * x.re + t * y.re ≤ y.re := by
      nlinarith [mul_le_mul_of_nonneg_left h hr,congrArg (fun u => u * y.re) hs]
    exact ⟨hx.1.trans_le (Real.exp_le_exp.mpr h1),(Real.exp_le_exp.mpr h2).trans_lt hy.2⟩
  have h' := le_of_not_ge h
  have h1 : y.re ≤ r * x.re + t * y.re := by
    nlinarith [mul_le_mul_of_nonneg_left h' hr,congrArg (fun u => u * y.re) hs]
  have h2 : r * x.re + t * y.re ≤ x.re := by
    nlinarith [mul_le_mul_of_nonneg_left h' ht,congrArg (fun u => u * x.re) hs]
  exact ⟨hy.1.trans_le (Real.exp_le_exp.mpr h1),(Real.exp_le_exp.mpr h2).trans_lt hx.2⟩

theorem ring_log_nonempty {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    (Complex.exp ⁻¹' ringDomain a b).Nonempty := by
  obtain ⟨r,har,hrb⟩ := exists_between hb
  have hr := ha.trans_lt har
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨Complex.log (r : ℂ),?_⟩
  rw [mem_preimage,Complex.exp_log h]
  simpa only [ringDomain,mem_setOf_eq,Complex.norm_real,Real.norm_of_nonneg hr.le] using
    (show a < r ∧ r < b from ⟨har,hrb⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
