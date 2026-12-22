import ImplicitAtlas.Specs.Full.GW.TameGeometry

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (M : ClosedSymplectic E X)

/-- The AN smooth two-form really gives a symplectic form at every point. -/
theorem ClosedSymplectic.fiber (x : X) : symplecticFiber (M.symp.omega x) := by
  constructor
  · intro v
    linarith [M.symp.skew x v v]
  · intro v hv
    apply (M.symp.flat x).injective
    rw [map_zero]
    exact LinearMap.ext hv

variable {M} (J : TameJ M)

theorem TameJ.fiber (x : X) : tameFiber (M.symp.omega x) (J.ac.endo x).toLinearMap :=
  ⟨J.ac.sq x, J.tame x⟩

theorem TameJ.I_smul (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    letI := J.fiberModule x
    Complex.I • v = J.ac.endo x v := by
  change Complex.I.re • v + Complex.I.im • J.ac.endo x v = J.ac.endo x v
  simp

/-- The derivative part of the unperturbed equation lands in the (0,1) bundle. -/
theorem normalizedDbar_antilinear {C : Type} (S : AN.NormalizingSurface)
    (ν : S.carrier → C) (u : C → X) (z : S.carrier) :
    AN.IsAntilinear (S.j z) (⇑(J.ac.endo (u (ν z)))) (normalizedDbar J S ν u z) :=
  AN.isAntilinear_antilinearPart (J.ac.endo (u (ν z))).toLinearMap (J.ac.sq _)
    (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ν) z))
    (fun v => by rw [S.j_sq]; exact map_neg _ v)

open AN.SingHom

/-- For a fixed J the cycle formula determines the functional uniquely,
without presupposing existence or independence of J. -/
theorem firstChernPairing_unique {φ ψ : H₂ X →ₗ[ℤ] ℤ}
    (hφ : IsFirstChernPairing J φ) (hψ : IsFirstChernPairing J ψ) : φ = ψ := by
  obtain ⟨F⟩ := hφ.1
  apply LinearMap.ext
  intro β
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective
    ((relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype) β
  have h := (hφ.2 F c.val c.property).trans (hψ.2 F c.val c.property).symm
  exact_mod_cast h

end ImplicitAtlas.Full.GW
end
