import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC02A1_NODE (g n : ℕ) (hg : stableRange g n) (P : CurveFamilyData g n) (c : P.T)
    (hc : c ∉ P.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ (m : ℕ) (a : PartialHomeomorph P.T (ℂ × ℂ × (Fin m → ℂ)))
      (b : PartialHomeomorph P.B (ℂ × (Fin m → ℂ))),
      c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo P.F.proj a.source b.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin m → ℂ)) ω b b.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) ω b.symm b.target ∧
      ∀ y ∈ a.source, b (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g n hg P c hc

end
