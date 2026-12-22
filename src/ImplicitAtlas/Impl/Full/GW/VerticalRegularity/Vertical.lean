import ImplicitAtlas.Specs.Full.GW.ThickenedEquation
import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.EL.SobolevBundle

noncomputable section
open scoped Manifold ContDiff ENNReal
namespace ImplicitAtlas.Full.GW
open DM Filter Topology

def virtualDimension (g n realDimX : ℕ) (c : ℤ) : ℤ :=
  (6 * (g : ℤ) - 6 + 2 * (n : ℤ)) + (1 - (g : ℤ)) * (realDimX : ℤ) + 2 * c

theorem incidence_dimension (g n d ℓ : ℕ) (c e : ℤ) :
    AN.gwRegularDimension (6*(g:ℤ)-6+2*((n:ℤ)+ℓ)) g d c e ℓ =
      virtualDimension g n d c + e := by
  unfold AN.gwRegularDimension virtualDimension
  ring

section Derivative
variable {C U E Y Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def verticalRegular (F : U × E → Y) (p : U × E) (aut : Set (Equiv.Perm C)) : Prop :=
  F p = 0 ∧ Function.Surjective (fderiv ℝ F p) ∧ ∀ e ∈ aut, e = Equiv.refl C

/-- The second variable of B represents the moving fibre identification in local
coordinates. With B = dbar + perturbation, this is the full vertical derivative. -/
theorem moving_linearization (B : (U × E) × Z → Y) (φ : U → Z) (p : U × E)
    (hb : DifferentiableAt ℝ B (p, φ p.1)) (hφ : DifferentiableAt ℝ φ p.1) (v : U × E) :
    fderiv ℝ (fun q : U × E => B (q, φ q.1)) p v =
      fderiv ℝ B (p, φ p.1) (v, 0) +
      fderiv ℝ B (p, φ p.1) (0, fderiv ℝ φ p.1 v.1) := by
  let A := ContinuousLinearMap.fst ℝ U E
  have h := hb.hasFDerivAt.comp (f := fun q : U × E => (q, φ q.1)) p ((hasFDerivAt_id (𝕜 := ℝ) p).prod
    (hφ.hasFDerivAt.comp (f := ⇑A) p A.hasFDerivAt))
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact DFunLike.congr_fun h.fderiv v

/-- Appending the coefficient projection tests precisely the restricted derivative. -/
theorem augmented_onto (L : U × E →ₗ[ℝ] Y) (S : Submodule ℝ E) :
    Function.Surjective (fun v : U × E => (L v, S.mkQ v.2)) ↔
    ∀ y, ∃ v : U × E, L v = y ∧ v.2 ∈ S := by
  constructor
  · intro h y
    obtain ⟨v, hv⟩ := h (y, 0)
    exact ⟨v, congrArg Prod.fst hv, (Submodule.Quotient.mk_eq_zero S).mp (congrArg Prod.snd hv)⟩
  · rintro h ⟨y,q⟩
    obtain ⟨e, rfl⟩ := S.mkQ_surjective q
    obtain ⟨v, hv, hs⟩ := h (y - L (0,e))
    have hz : S.mkQ v.2 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
    exact ⟨v + (0,e), Prod.ext (by simp [hv]) (by simp [hs])⟩
end Derivative

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

abbrev Coeff (α : ι → ThickeningDatum g n atlas J) := ∀ i, (α i).E

def thickAut (a : ThickenedMap J β α) : Set (Equiv.Perm a.domain.curve.C) :=
  {τ | τ ∈ a.domain.curve.analyticAut ∧ (∀ k, τ (a.domain.mark k) = a.domain.mark k) ∧
    (∀ z, a.u (τ z) = a.u z) ∧ ∀ i z, a.φ i (τ z) = a.φ i z}

theorem thickAut_trivial [Nonempty ι] (a : StableThickened J β α) :
    ∀ τ ∈ thickAut a.1, τ = Equiv.refl _ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro τ h
  exact Equiv.ext fun z => a.φ_injective i (h.2.2.2 i z)

/-- At finite order we require C¹ and the geometric incidence conditions,
without requiring nearby maps to be infinitely differentiable. -/
def movingIdentification (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n)
    (u : A.curve.C → X) (φ : A.curve.C → d.C) : Prop :=
  u ⁻¹' d.D.bdry = ∅ ∧
  (∀ z, u z ∈ d.D.carrier → z ∉ specialPoints A ∧
    Function.Surjective (normalDerivative d.D A u z)) ∧
  ∃ (m : d.M) (f : MarkedCurve.Iso A (dropAux (n := n) (r := d.r) (d.family.obj m).val)),
    (∀ z, φ z = (d.family.realise m (f.hom z)).val) ∧
    (∀ z, u z ∈ d.D.carrier ↔ ∃ j : Fin d.r,
      f.hom z = (d.family.obj m).val.mark (Fin.natAdd n j))

end ImplicitAtlas.Full.GW
end
