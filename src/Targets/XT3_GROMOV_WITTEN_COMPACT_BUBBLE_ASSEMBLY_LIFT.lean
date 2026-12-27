import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyLift.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_ASSEMBLY_LIFT :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → ∀ T : Bubbling.LimitMap S,
      ∀ (b : StableMap J β g n) (p : S.C.val.curve.C → b.domain.curve.C),
        DM.Contraction
          (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks S.C.val (Fin.castAddEmb S.ℓ))
          b.domain p →
        (∀ z, T.u z = b.u (p z)) →
        ∃ (ρ : DM.Rigidification b.domain)
          (w : Fin ρ.ℓ → S.C.val.curve.C)
          (hw : legalMarks S.C.val.curve.ν (Sum.elim S.C.val.mark w ∘ finSumFinEquiv.symm))
          (hCw : DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
            (DM.addMarks S.C.val ρ.ℓ w hw))
          (φ : ℕ → ℕ)
          (M_marks : ∀ k, ExtraMarks (a (S.idx (T.ψ (φ k)))) ρ.ℓ)
          (hz : ∀ k, legalMarks (a (S.idx (T.ψ (φ k)))).domain.curve.ν
            (Sum.elim (S.L (T.ψ (φ k))).curve.val.mark (M_marks k).y ∘ finSumFinEquiv.symm))
          (hLz : ∀ k, DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
            (DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k))),
          DM.stableRange g (n + ρ.ℓ) ∧
          StrictMono φ ∧
          DM.Contraction
            (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks
              (DM.addMarks S.C.val ρ.ℓ w hw)
              (finSumFinEquiv.symm.toEmbedding.trans
                ((Function.Embedding.sumMap (Fin.castAddEmb S.ℓ)
                  (Function.Embedding.refl (Fin ρ.ℓ))).trans
                  finSumFinEquiv.toEmbedding)))
            (rigidCentre b ρ).curve.val p ∧
          (letI := D.product g ((n + S.ℓ) + ρ.ℓ)
           ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
             graphClose
               (graph (a (S.idx (T.ψ (φ k)))).u
                 (intoUniversal
                   ⟨DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k), hLz k⟩))
               (graph T.u (intoUniversal ⟨DM.addMarks S.C.val ρ.ℓ w hw, hCw⟩)) ε) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyLift.Basic.proved
