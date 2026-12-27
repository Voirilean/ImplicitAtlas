import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_ASSEMBLY_CONTRACT :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → ∀ T : Bubbling.LimitMap S,
        PushesCurveClass S.C.val.curve.surface S.C.val.curve.ν T.u β →
        ∃ (b : StableMap J β g n) (p : S.C.val.curve.C → b.domain.curve.C),
          DM.Contraction
            (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks S.C.val (Fin.castAddEmb S.ℓ))
            b.domain p ∧
          ∀ z, T.u z = b.u (p z) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Basic.proved
