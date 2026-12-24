import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-! Smoothness of self-maps of the Riemann sphere read in the two charts `z` and `1 / z`
(Miranda, *Algebraic Curves and Riemann Surfaces*, the projective line). -/

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise

theorem chartAt_of_ne {y : RiemannSphere} (h : y ≠ OnePoint.infty) : chartAt ℂ y = chart0 :=
  if_neg h

theorem chartAt_coe (z : ℂ) : chartAt ℂ (OnePoint.some z : RiemannSphere) = chart0 :=
  chartAt_of_ne (OnePoint.coe_ne_infty z)

theorem chartAt_infty : chartAt ℂ (OnePoint.infty : RiemannSphere) = chartInf :=
  if_pos rfl

theorem extChartAt_apply (x : RiemannSphere) :
    ⇑(extChartAt 𝓘(ℂ, ℂ) x) = ⇑(chartAt ℂ x) := rfl

theorem extChartAt_symm_apply (x : RiemannSphere) :
    ⇑(extChartAt 𝓘(ℂ, ℂ) x).symm = ⇑(chartAt ℂ x).symm := rfl

theorem toC_inv (y : RiemannSphere) : toC (inv y) = (toC y)⁻¹ := by
  induction y using OnePoint.rec with
  | infty =>
    show (0 : ℂ) = (0 : ℂ)⁻¹
    rw [inv_zero]
  | coe z =>
    rw [inv_coe]
    split_ifs with hz
    · show (0 : ℂ) = z⁻¹
      rw [hz, inv_zero]
    · rfl

theorem toC_ne_zero {y : RiemannSphere} (h0 : y ≠ OnePoint.some 0) (hi : y ≠ OnePoint.infty) :
    toC y ≠ 0 := by
  induction y using OnePoint.rec with
  | infty => exact (hi rfl).elim
  | coe z => exact fun h => h0 (by rw [show z = 0 from h])

theorem contMDiffAt_sphere_iff {n : WithTop ℕ∞} {f : RiemannSphere → RiemannSphere}
    (x : RiemannSphere) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n f x ↔ ContinuousAt f x ∧
      ContDiffAt ℂ n (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [contMDiffAt_iff]
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  exact Iff.rfl

theorem contMDiff_sphere_iff {n : WithTop ℕ∞} {f : RiemannSphere → RiemannSphere} :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n f ↔
      Continuous f ∧
      (∀ w : ℂ, f (OnePoint.some w) ≠ OnePoint.infty →
        ContDiffAt ℂ n (fun w => RiemannSphere.toC (f (OnePoint.some w))) w) ∧
      (∀ w : ℂ, f (OnePoint.some w) ≠ OnePoint.some 0 →
        ContDiffAt ℂ n (fun w => RiemannSphere.toC (RiemannSphere.inv (f (OnePoint.some w)))) w) ∧
      (∀ w : ℂ, f (RiemannSphere.inv (OnePoint.some w)) ≠ OnePoint.infty →
        ContDiffAt ℂ n (fun w => RiemannSphere.toC (f (RiemannSphere.inv (OnePoint.some w)))) w) ∧
      (∀ w : ℂ, f (RiemannSphere.inv (OnePoint.some w)) ≠ OnePoint.some 0 →
        ContDiffAt ℂ n (fun w =>
          RiemannSphere.toC (RiemannSphere.inv (f (RiemannSphere.inv (OnePoint.some w))))) w) := by
  have hx (w : ℂ) : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n f (OnePoint.some w) ↔
      ContinuousAt f (OnePoint.some w) ∧
        ContDiffAt ℂ n (chartAt ℂ (f (OnePoint.some w)) ∘ f ∘ OnePoint.some) w := by
    rw [contMDiffAt_sphere_iff, chartAt_coe]
    exact Iff.rfl
  have hi : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n f OnePoint.infty ↔
      ContinuousAt f OnePoint.infty ∧
        ContDiffAt ℂ n (chartAt ℂ (f OnePoint.infty) ∘ f ∘ fun w => inv (OnePoint.some w)) 0 := by
    rw [contMDiffAt_sphere_iff, chartAt_infty]
    have h0 : chartInf (OnePoint.infty : RiemannSphere) = 0 := rfl
    rw [h0]
    exact Iff.rfl
  have hi0 : inv (OnePoint.some 0) = OnePoint.infty := by rw [inv_coe, if_pos rfl]
  constructor
  · intro h
    have atCoe (w : ℂ) := ((hx w).1 (h (OnePoint.some w))).2
    have atInf := (hi.1 (h OnePoint.infty)).2
    have c1 : ∀ w : ℂ, f (OnePoint.some w) ≠ OnePoint.infty →
        ContDiffAt ℂ n (fun w => toC (f (OnePoint.some w))) w := by
      intro w hw
      have this := atCoe w
      rw [chartAt_of_ne hw] at this
      exact this
    have c2 : ∀ w : ℂ, f (OnePoint.some w) ≠ OnePoint.some 0 →
        ContDiffAt ℂ n (fun w => toC (inv (f (OnePoint.some w)))) w := by
      intro w hw
      by_cases hinf : f (OnePoint.some w) = OnePoint.infty
      · have this := atCoe w
        rw [hinf, chartAt_infty] at this
        exact this
      · have h1 := c1 w hinf
        have h0 : toC (f (OnePoint.some w)) ≠ 0 := toC_ne_zero hw hinf
        simp only [toC_inv]
        exact h1.inv h0
    have near (w : ℂ) (hw : w ≠ 0) :
        (fun v : ℂ => f (inv (OnePoint.some v))) =ᶠ[𝓝 w] fun v => f (OnePoint.some v⁻¹) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
      rw [inv_coe, if_neg (show v ≠ 0 from hv)]
    have c3 : ∀ w : ℂ, f (inv (OnePoint.some w)) ≠ OnePoint.infty →
        ContDiffAt ℂ n (fun w => toC (f (inv (OnePoint.some w)))) w := by
      intro w hw
      by_cases h0 : w = 0
      · subst h0
        rw [hi0] at hw
        have this := atInf
        rw [chartAt_of_ne hw] at this
        exact this
      · have e : inv (OnePoint.some w) = OnePoint.some w⁻¹ := by rw [inv_coe, if_neg h0]
        rw [e] at hw
        have h1 := (c1 w⁻¹ hw).comp w (contDiffAt_inv ℂ h0)
        exact h1.congr_of_eventuallyEq ((near w h0).mono fun v hv => congrArg toC hv)
    have c4 : ∀ w : ℂ, f (inv (OnePoint.some w)) ≠ OnePoint.some 0 →
        ContDiffAt ℂ n (fun w => toC (inv (f (inv (OnePoint.some w))))) w := by
      intro w hw
      by_cases h0 : w = 0
      · subst h0
        rw [hi0] at hw
        have this := atInf
        by_cases e : f OnePoint.infty = OnePoint.infty
        · rw [e, chartAt_infty] at this
          exact this
        · rw [chartAt_of_ne e] at this
          have h0' : toC (f (inv (OnePoint.some 0))) ≠ 0 := by
            rw [hi0]
            exact toC_ne_zero hw e
          simp only [toC_inv]
          exact ContDiffAt.inv this h0'
      · have e : inv (OnePoint.some w) = OnePoint.some w⁻¹ := by rw [inv_coe, if_neg h0]
        rw [e] at hw
        have h1 := (c2 w⁻¹ hw).comp w (contDiffAt_inv ℂ h0)
        exact h1.congr_of_eventuallyEq
          ((near w h0).mono fun v hv => congrArg (fun y => toC (inv y)) hv)
    exact ⟨h.continuous, c1, c2, c3, c4⟩
  · rintro ⟨hc, c1, c2, c3, c4⟩ x
    induction x using OnePoint.rec with
    | infty =>
      refine hi.2 ⟨hc.continuousAt, ?_⟩
      by_cases e : f OnePoint.infty = OnePoint.infty
      · rw [e, chartAt_infty]
        exact c4 0 (by rw [hi0, e]; exact OnePoint.infty_ne_coe 0)
      · rw [chartAt_of_ne e]
        exact c3 0 (by rw [hi0]; exact e)
    | coe w =>
      refine (hx w).2 ⟨hc.continuousAt, ?_⟩
      by_cases e : f (OnePoint.some w) = OnePoint.infty
      · rw [e, chartAt_infty]
        exact c2 w (by rw [e]; exact OnePoint.infty_ne_coe 0)
      · rw [chartAt_of_ne e]
        exact c1 w e

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise
