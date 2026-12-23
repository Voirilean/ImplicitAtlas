import ImplicitAtlas.Specs.Full.HF.ArnoldFlow

/-! Coordinate invariance of nondegeneracy for the actual time-one map. -/
noncomputable section
open scoped Classical Manifold Topology ContDiff
open Filter
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

theorem castTangent {y z : X} (hyz : y = z) (u : TangentSpace 𝓘(ℝ,E) y) :
    (hyz ▸ u : TangentSpace 𝓘(ℝ,E) z) = (u : E) := by
  cases hyz
  rfl

theorem derivAtFixed {H : Hamiltonian M} (F : Flow H) (x : X)
    (hx : timeOne F x = x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (timeOne F) x : E →L[ℝ] E) =
      fderiv ℝ (fun y : E => chartAt E x (timeOne F ((chartAt E x).symm y))) (chartAt E x x) := by
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (timeOne F) x :=
    (F.slice 1 (by simp)).contMDiffAt.mdifferentiableAt (by simp)
  simp [mfderiv, hd, writtenInExtChartAt, hx, extChartAt, Function.comp_def]

theorem coordinateRegular [FiniteDimensional ℝ E] {H : Hamiltonian M} (F : Flow H) :
    Regular F ↔ timeOneRegular E F.evolution := by
  unfold Regular timeOneRegular
  constructor
  · intro h x hx v hv
    apply h x hx v
    rw [castTangent]
    change _ = (v : E)
    rw [derivAtFixed F x hx]
    exact hv
  · intro h x hx v hv
    apply h x hx v
    rw [castTangent] at hv
    change _ = (v : E) at hv
    change fderiv ℝ (fun y : E => chartAt E x (timeOne F ((chartAt E x).symm y))) (chartAt E x x) v = v
    rw [← derivAtFixed F x hx]
    exact hv

theorem coordinateRegularityStatement [FiniteDimensional ℝ E] (M : GW.ClosedSymplectic E X) :
    HF08CoordinateRegularity M :=
  fun _ F => coordinateRegular F

/-- The Jacobians of a genuine smooth local chart and its inverse compose to the identity. -/
theorem smoothChart_derivative_inverse (e : PartialHomeomorph X E) (x : X)
    (hx : x ∈ e.source)
    (he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) x)
    (hei : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → X) (e x)) :
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) x
    let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → X) (e x)
    B.comp A = ContinuousLinearMap.id ℝ E ∧ A.comp B = ContinuousLinearMap.id ℝ E := by
  dsimp
  constructor
  · rw [← mfderiv_comp x hei he]
    exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
      (f := id) (e.eventually_left_inverse hx)).trans mfderiv_id
  · have he' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) (e.symm (e x)) := by
      rwa [e.left_inv hx]
    have hc := mfderiv_comp (e x) he' hei
    rw [e.left_inv hx] at hc
    rw [← hc]
    exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
      (f := id) (e.eventually_right_inverse (e.map_source hx))).trans mfderiv_id

/-- The derivative in any smooth local coordinates is the conjugated intrinsic derivative. -/
theorem smoothChart_conjugation {H : Hamiltonian M} (F : Flow H) (x : X)
    (hf : timeOne F x = x) (e : PartialHomeomorph X E) (hx : x ∈ e.source)
    (he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) x)
    (hei : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → X) (e x)) :
    fderiv ℝ (fun y : E => e (timeOne F (e.symm y))) (e x) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) x).comp
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (timeOne F) x).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → X) (e x))) := by
  have hF : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (timeOne F) x :=
    (F.slice 1 (by simp)).contMDiffAt.mdifferentiableAt (by simp)
  have hF' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (timeOne F) (e.symm (e x)) := by
    rwa [e.left_inv hx]
  have hcomp := hF'.comp (e x) hei
  have he' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E)
      ((timeOne F ∘ e.symm) (e x)) := by
    simpa [Function.comp_def, e.left_inv hx, hf] using he
  have h1 := mfderiv_comp (e x) he' hcomp
  have h2 := mfderiv_comp (e x) hF' hei
  rw [e.left_inv hx] at h2
  rw [h2] at h1
  rw [show (timeOne F ∘ e.symm) (e x) = x by simp [Function.comp_def, e.left_inv hx, hf]] at h1
  simpa [mfderiv_eq_fderiv, Function.comp_def] using h1

/-- Similarity preserves the fixed-vector criterion. -/
theorem conjugate_fixedCriterion (A B D C : E →L[ℝ] E)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ E)
    (hAB : A.comp B = ContinuousLinearMap.id ℝ E)
    (hC : C = A.comp (D.comp B)) :
    (∀ v : E, D v = v → v = 0) ↔ (∀ v : E, C v = v → v = 0) := by
  have hba (v : E) : B (A v) = v := congrArg (fun f : E →L[ℝ] E => f v) hBA
  have hab (v : E) : A (B v) = v := congrArg (fun f : E →L[ℝ] E => f v) hAB
  have hc (v : E) : C v = A (D (B v)) := congrArg (fun f : E →L[ℝ] E => f v) hC
  constructor
  · intro h v hv
    have hb : D (B v) = B v := by
      rw [← hba (D (B v)), ← hc, hv]
    have h0 := h _ hb
    rw [← hab v, h0, map_zero]
  · intro h v hv
    have ha : C (A v) = A v := by rw [hc, hba, hv]
    have h0 := h _ ha
    rw [← hba v, h0, map_zero]

theorem smoothChart_fixedCriterion {H : Hamiltonian M} (F : Flow H) (x : X)
    (hf : timeOne F x = x) (e : PartialHomeomorph X E) (hx : x ∈ e.source)
    (he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) x)
    (hei : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → X) (e x)) :
    (∀ v : E, (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (timeOne F) x : E →L[ℝ] E) v = v → v = 0) ↔
      (∀ v : E, fderiv ℝ (fun y : E => e (timeOne F (e.symm y))) (e x) v = v → v = 0) := by
  let A := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : X → E) x
  let B := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → X) (e x)
  obtain ⟨hba, hab⟩ := smoothChart_derivative_inverse e x hx he hei
  exact conjugate_fixedCriterion (E := E) A B _ _ hba hab (smoothChart_conjugation F x hf e hx he hei)

end ImplicitAtlas.Full.HF
end

