import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_ODD_OMEGA :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A),
    (∃ g : H, Odd (E.gen.gr g)) →
    (∀ (t : FlowTriple P) (_ : E.X.Supp t) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
      (h₁ : E.X.Supp (t.left k q hl)) (h₂ : E.X.Supp (t.right k q hr)),
      (∀ x, ω.ω (t.left k q hl) h₁ x = 0) ∨ (∀ y, ω.ω (t.right k q hr) h₂ y = 0)) ∧
    (∀ (t : FlowTriple P) (_ : E.X.Supp t) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
      (hn : k.val < t.n) (h' : E.X.Supp (t.omit k h0 hn)),
      ∀ x, ω.ω (t.omit k h0 hn) h' x = 0) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.odd_omega

end
