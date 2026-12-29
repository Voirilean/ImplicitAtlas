import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.OrthoProjCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.L2Lower
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TripleGluingAnalytic

/-!
# C.13.5 · Three-piece linear Fredholm gluing and continuous orthogonal projection

Assembles the formal proof of `TripleGluingLinearStep` (Pardon `arXiv:1309.2370v6` §C.13.5,
pp. 197–199) from:
- `L2Lower.exists_tripleL2Lower_bound`: uniform `(3 / 4)` `L²` lower bound on preglued kernel
  sections `F.G τ x`.
- `TripleGluingAnalytic.exists_tripleAnalytic_bound`: uniform surjectivity of the stabilized
  glued operators `(D_τ ⊕ M_τ)` and `(1 / 4)` `L²` kernel approximation via Neumann series
  inversion of the three-piece approximate right inverse `T₀`.
- `OrthoProjCont.exists_continuous_tripleOrthoProj`: continuous family of `(stdAuxInnerProduct +
  F.inner τ)`-orthogonal projections `Ψ τ : D.K →L[ℝ] Aux D.n × F.W` with `(1 / 2)` lower bound
  and bijectivity onto `stabilizedKernel`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open ImplicitAtlas.Full.EL.FloerGluingAssoc

/-- Formal proof of `TripleGluingLinearStep` (Pardon `arXiv:1309.2370v6` §C.13.5). -/
theorem proved : TripleGluingLinearStep := by
  intro T p q r s k δ D
  obtain ⟨M₁, hM₁, hLower⟩ := exists_tripleL2Lower_bound D
  obtain ⟨M₂, hM₂, hAnalytic⟩ := exists_tripleAnalytic_bound D
  refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F hL₁ hL₂ hL'₂ hL'₁
  have h1 : M₁ ≤ L₁ := (le_max_left _ _).trans hL₁
  have h2 : M₁ + L₁ ≤ L₂ := (add_le_add_right (le_max_left _ _) _).trans hL₂
  have h3 : M₁ ≤ L'₂ := (le_max_left _ _).trans hL'₂
  have h4 : M₁ + L'₂ ≤ L'₁ := (add_le_add_right (le_max_left _ _) _).trans hL'₁
  have g1 : M₂ ≤ L₁ := (le_max_right _ _).trans hL₁
  have g2 : M₂ + L₁ ≤ L₂ := (add_le_add_right (le_max_right _ _) _).trans hL₂
  have g3 : M₂ ≤ L'₂ := (le_max_right _ _).trans hL'₂
  have g4 : M₂ + L'₂ ≤ L'₁ := (add_le_add_right (le_max_right _ _) _).trans hL'₁
  obtain ⟨hsurj, happrox⟩ := hAnalytic L₁ L₂ L'₂ L'₁ gL gR F g1 g2 g3 g4
  exact ⟨hsurj, exists_continuous_tripleOrthoProj F hsurj
    (hLower L₁ L₂ L'₂ L'₁ gL gR F h1 h2 h3 h4) happrox⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
