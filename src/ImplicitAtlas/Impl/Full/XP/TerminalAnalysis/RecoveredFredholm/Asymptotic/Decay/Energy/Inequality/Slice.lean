import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-!
# Smoothness, periodicity and derivative identities along cylinder slices

Let `r` be a cylinder region, `ξ` a vector field that is smooth on the interior of the cylinder and
periodic in the angular direction `planeDir 0`, and `s` a point in the interior of the longitudinal
set.  Then the slice `t ↦ ξ !₂[t, s]` is smooth and `1`-periodic, and so are its first directional
derivatives `∂₀ ξ`, `∂₁ ξ` along the slice.

The derivative identities are the ones used in the energy–inequality step.  The derivative of the
slice is the angular directional derivative `∂₀ ξ`; the derivative *along* the slice of the
longitudinal derivative `∂₁ ξ` is the mixed derivative `∂₀∂₁ ξ` evaluated on the slice; and the two
mixed derivatives agree at interior points (Clairaut), which is what lets the energy–inequality step
replace `∂₀∂₁ ξ` by `∂₁∂₀ ξ`.  Observe that the derivative along the slice of the *angular* derivative
`∂₀ ξ` is the pure second derivative `∂₀∂₀ ξ`, which is **not** the mixed derivative: the mixed
derivative `∂₁∂₀ ξ` is obtained by differentiating `∂₀ ξ` *across* the slice.  `SliceRegression.lean`
checks on explicit fields that the two mixed derivatives are the ones identified here.
-/

open MeasureTheory Filter Set ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Topology ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

section Slice

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine slice curve `t ↦ !₂[t, s]` is smooth. -/
theorem slice_curve_contDiff (s : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => (!₂[t,s] : PlaneCoord)) := by
  have h : (fun t : ℝ => (!₂[t,s] : PlaneCoord)) = fun t => t • planeDir 0 + !₂[0,s] := by
    funext t; funext i; fin_cases i <;> simp [planeDir]
  rw [h]
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (planeDir 0)).contDiff.add contDiff_const

/-- Translating a slice point by `planeDir 0` shifts the angular coordinate by one period. -/
theorem slice_shift (t s : ℝ) : (!₂[t,s] : PlaneCoord) + planeDir 0 = !₂[t+1, s] := by
  funext i; fin_cases i <;> simp [planeDir]

/-- The slice curve `u ↦ !₂[u, s]` has velocity `planeDir 0`. -/
theorem slice_hasDerivAt_zero (t s : ℝ) :
    HasDerivAt (fun u : ℝ => (!₂[u,s] : PlaneCoord)) (planeDir 0) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [planeDir] using hasDerivAt_id t
  · simpa [planeDir] using hasDerivAt_const t s

/-- The transverse curve `v ↦ !₂[t, v]` has velocity `planeDir 1`. -/
theorem slice_hasDerivAt_one (t s : ℝ) :
    HasDerivAt (fun v : ℝ => (!₂[t,v] : PlaneCoord)) (planeDir 1) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [planeDir] using hasDerivAt_const s t
  · simpa [planeDir] using hasDerivAt_id s

/-- If `s` lies in the interior of the longitudinal set, every point of the slice lies in the
interior of the cylinder. -/
theorem slice_interior (r : CylinderRegion) (s t : ℝ)
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) :
    !₂[t,s] ∈ interior (cylinderDomain r) := by
  have h : (fun x : PlaneCoord => x 1) ⁻¹' interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r} ⊆
      cylinderDomain r := by
    intro x hx
    have hmem : x 1 ∈ {s : ℝ | !₂[0,s] ∈ cylinderDomain r} := interior_subset hx
    cases r <;> exact hmem
  apply interior_maximal h (isOpen_interior.preimage (continuous_apply 1))
  exact hs

/-- The derivative of a differentiable `1`-periodic function is `1`-periodic. -/
private theorem periodic_deriv_eq {f : ℝ → V} (hper : Function.Periodic f 1)
    (hf : ∀ t, DifferentiableAt ℝ f t) (t : ℝ) : deriv f (t + 1) = deriv f t := by
  have hshift : HasDerivAt (fun x : ℝ => x + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const 1
  have hfun : (f ∘ fun x : ℝ => x + 1) = f := funext fun x => hper x
  have h : HasDerivAt f (fderiv ℝ f (t + 1) 1) t := by
    have h2 := (hf (t + 1)).hasFDerivAt.comp_hasDerivAt t hshift
    rw [hfun] at h2
    exact h2
  have hb : deriv f (t + 1) = fderiv ℝ f (t + 1) 1 :=
    ((hf (t + 1)).hasFDerivAt).hasDerivAt.deriv
  exact hb.trans h.deriv.symm

private theorem slice_comp_contDiff (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) {s : ℝ}
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) :
    ContDiff ℝ ∞ (fun t : ℝ => ξ !₂[t,s]) :=
  contDiffOn_univ.mp (hξ.comp (contDiffOn_univ.mpr (slice_curve_contDiff s))
    (fun t _ => slice_interior r s t hs))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem slice_periodic (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hper : ∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x) {s : ℝ}
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) :
    Function.Periodic (fun t : ℝ => ξ !₂[t,s]) 1 := by
  intro t
  show ξ (!₂[t+1,s]) = ξ (!₂[t,s])
  rw [← slice_shift t s]
  exact hper _ (interior_subset (slice_interior r s t hs))

private theorem slice_deriv_zero (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) {s : ℝ}
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) (t : ℝ) :
    deriv (fun u : ℝ => ξ !₂[u,s]) t = fderiv ℝ ξ (!₂[t,s]) (planeDir 0) := by
  have hd : DifferentiableAt ℝ ξ (!₂[t,s]) :=
    (ContDiffOn.contDiffAt hξ (isOpen_interior.mem_nhds (slice_interior r s t hs))).differentiableAt
      (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt t (slice_hasDerivAt_zero t s)).deriv

private theorem slice_deriv_one (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) {s : ℝ}
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) (t : ℝ) :
    deriv (fun v : ℝ => ξ !₂[t,v]) s = fderiv ℝ ξ (!₂[t,s]) (planeDir 1) := by
  have hd : DifferentiableAt ℝ ξ (!₂[t,s]) :=
    (ContDiffOn.contDiffAt hξ (isOpen_interior.mem_nhds (slice_interior r s t hs))).differentiableAt
      (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt s (slice_hasDerivAt_one t s)).deriv

private theorem slice_dir_contDiffOn (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ ξ x (planeDir k)) (interior (cylinderDomain r)) :=
  (hξ.fderiv_of_isOpen isOpen_interior (by simp)).clm_apply contDiffOn_const

private theorem slice_dir_contDiff (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) {s : ℝ}
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) (k : Fin 2) :
    ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir k)) :=
  contDiffOn_univ.mp ((slice_dir_contDiffOn r ξ hξ k).comp
    (contDiffOn_univ.mpr (slice_curve_contDiff s)) (fun t _ => slice_interior r s t hs))

private theorem slice_dir_deriv (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) {s : ℝ}
    (hs : s ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain r}) (k : Fin 2) (t : ℝ) :
    deriv (fun u : ℝ => fderiv ℝ ξ !₂[u,s] (planeDir k)) t =
      fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir k)) (!₂[t,s]) (planeDir 0) := by
  have hd : DifferentiableAt ℝ (fun x => fderiv ℝ ξ x (planeDir k)) (!₂[t,s]) :=
    (ContDiffOn.contDiffAt (slice_dir_contDiffOn r ξ hξ k)
      (isOpen_interior.mem_nhds (slice_interior r s t hs))).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt t (slice_hasDerivAt_zero t s)).deriv

private theorem slice_clairaut (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r))) {x : PlaneCoord}
    (hx : x ∈ interior (cylinderDomain r)) :
    fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 0)) x (planeDir 1) =
      fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 1)) x (planeDir 0) := by
  have hDξ : ContDiffOn ℝ ∞ (fderiv ℝ ξ) (interior (cylinderDomain r)) :=
    hξ.fderiv_of_isOpen isOpen_interior (by simp)
  have hfd : HasFDerivAt (fderiv ℝ ξ) (fderiv ℝ (fderiv ℝ ξ) x) x :=
    (hDξ.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hev : ∀ᶠ y in nhds x, HasFDerivAt ξ (fderiv ℝ ξ y) y :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy =>
      (hξ.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hsymm := second_derivative_symmetric_of_eventually hev hfd
  have h0 := (hfd.clm_apply (hasFDerivAt_const (planeDir 0) x)).fderiv
  have h1 := (hfd.clm_apply (hasFDerivAt_const (planeDir 1) x)).fderiv
  simp only [h0, h1, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hsymm (planeDir 1) (planeDir 0)

/-- Slice regularity package: smoothness and periodicity of `ξ`, `∂₁ ξ`, `∂₀ ξ` along the slice,
together with the derivative identities used in the energy–inequality step. -/
theorem slice_smooth {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)))
    (hper : ∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x)
    {s : ℝ} (hs : s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})) :
    (ContDiff ℝ ∞ (fun t : ℝ => ξ !₂[t,s]) ∧ Function.Periodic (fun t : ℝ => ξ !₂[t,s]) 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) ∧
      Function.Periodic (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 0)) ∧
      Function.Periodic (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 0)) 1) ∧
    (deriv (fun t : ℝ => ξ !₂[t,s]) = (fun t => fderiv ℝ ξ !₂[t,s] (planeDir 0)) ∧
      deriv (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) =
        (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 0)) ∧
      (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 0)) !₂[t,s] (planeDir 1)) =
        (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 0))) := by
  have hmem : ∀ t : ℝ, !₂[t,s] ∈ interior (cylinderDomain r) := fun t => slice_interior r s t hs
  have c1 : ContDiff ℝ ∞ (fun t : ℝ => ξ !₂[t,s]) := slice_comp_contDiff r ξ hξ hs
  have c2 : Function.Periodic (fun t : ℝ => ξ !₂[t,s]) 1 := slice_periodic r ξ hper hs
  have c3 : ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) :=
    slice_dir_contDiff r ξ hξ hs 1
  have c5 : ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 0)) :=
    slice_dir_contDiff r ξ hξ hs 0
  have e1 : ∀ t : ℝ, deriv (fun u : ℝ => ξ !₂[u,s]) t = fderiv ℝ ξ (!₂[t,s]) (planeDir 0) :=
    fun t => slice_deriv_zero r ξ hξ hs t
  have e1' : ∀ t : ℝ, deriv (fun v : ℝ => ξ !₂[t,v]) s = fderiv ℝ ξ (!₂[t,s]) (planeDir 1) :=
    fun t => slice_deriv_one r ξ hξ hs t
  have hfD : ∀ t : ℝ, DifferentiableAt ℝ (fun u : ℝ => ξ !₂[u,s]) t :=
    fun t => c1.differentiable (by simp) t
  have c6 : Function.Periodic (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 0)) 1 := by
    intro t
    show fderiv ℝ ξ (!₂[t+1,s]) (planeDir 0) = fderiv ℝ ξ (!₂[t,s]) (planeDir 0)
    rw [← e1 (t+1), ← e1 t]
    exact periodic_deriv_eq c2 hfD t
  have c4 : Function.Periodic (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) 1 := by
    intro t
    show fderiv ℝ ξ (!₂[t+1,s]) (planeDir 1) = fderiv ℝ ξ (!₂[t,s]) (planeDir 1)
    rw [← e1' (t+1), ← e1' t]
    have hev : (fun v : ℝ => ξ !₂[t+1,v]) =ᶠ[nhds s] (fun v : ℝ => ξ !₂[t,v]) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hs) fun v hv => by
        show ξ (!₂[t+1,v]) = ξ (!₂[t,v])
        rw [← slice_shift t v]
        exact hper _ (interior_subset (slice_interior r v t hv))
    exact hev.deriv_eq
  exact ⟨⟨c1, c2, c3, c4, c5, c6⟩,
    ⟨funext fun t => slice_deriv_zero r ξ hξ hs t,
     funext fun t => slice_dir_deriv r ξ hξ hs 1 t,
     funext fun t => slice_clairaut r ξ hξ (hmem t)⟩⟩

end Slice
