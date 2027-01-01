import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon Lemma 9.2.9 · 扰动的等变延拓 -/
theorem verify_XT3_GW_ATLAS_PERT_EXTEND :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ) (a : StableMap J β g n)
      (D : IncidenceDivisor V X) (r : ℕ) (hr : markedRange g n r) (F : ThickeningFamily g n r)
      (hp : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr)))
      (φ : a.domain.curve.C → F.C),
      MeetsExactly D a.domain a.u r →
      (∃ (e : ↥(a.u ⁻¹' D.carrier) ≃ Fin r)
          (hl : legalMarks a.domain.curve.ν (Fin.append a.domain.mark fun i => (e.symm i).val))
          (m₁ : F.M)
          (ι : MarkedCurve.Iso
            (MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
              (Fin.append a.domain.mark fun i => (e.symm i).val) hl a.domain.genus_eq)
            (F.obj m₁).val),
          ∀ x, φ x = (F.realise m₁ (ι.hom x)).val) →
      ∀ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
        IsPerturbation (unthickened (atlas := atlas) a) lam →
        (∃ O : Set a.domain.curve.N, IsOpen O ∧
          a.domain.curve.ν ⁻¹' (a.u ⁻¹' D.carrier) ⊆ O ∧ ∀ e, ∀ z ∈ O, lam e z = 0) →
        ∃ lamF : EquivariantPerturbation F J (freeObstruction F.Γ m),
          ∀ e, (datumOfExtension D hr F hp lamF).pulled a.domain a.u φ
            (freeObstructionIncl F.Γ m e) = lam e :=
  @ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main.proved
