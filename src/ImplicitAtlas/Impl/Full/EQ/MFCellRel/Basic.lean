import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Diagram
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Reduce
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Tot
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.TotL
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.TotR
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.TotA
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocMatch

/-! Pardon, arXiv:1309.2370v6, §7.3: the composition laws of the relative chain complexes of an
augmented resolution cell. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-- Product associativity on the terms of the diagrams, from that of the canonical steps. -/
theorem termAssoc_of (hf : TotA c) : TermAssoc c := by
  intro T T₁ T₂ A₁ B C d₁ d₂ d₃ d₄ x x' y y' z z' u v w
  have eqs : ∀ (p : (Dg c).X.Strata A₁) (q : (Dg c).X.Strata B) (r : (Dg c).X.Strata C),
      FA.prodStratum (W := (Dg c).X) d₂ (FA.prodStratum (W := (Dg c).X) d₁ p q) r =
        FA.prodStratum (W := (Dg c).X) d₄ p (FA.prodStratum (W := (Dg c).X) d₃ q r) :=
    fun p q r => ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ p q r
  rw [rP_app, bP_app, rP_app, bP_app]
  refine assoc_formal _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [eqs x y z])
    (model_virtualRel_eq c T (eqs x y z).symm (eqs x' y' z').symm _ _)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (bd_obj_eq c T (eqs x y z).symm (eqs x' y' z').symm _ _)
    (eb_heq c T (eqs x y z).symm (eqs x' y' z').symm _ _ _ _) ?_
  rw [sub_neg_eq_add]
  exact hf d₁ d₂ d₃ d₄ u v w

/-- The matching of the composites of the product steps of a triple. -/
theorem asMatching : AsMatching c := by
  intro T T₁ T₂ A₁ B C d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
    _ _ _
  exact as_hmatching c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3

/-- The composition laws of the relative complexes of a cell. -/
theorem relCompositions : c.RelCompositions :=
  normalized c (compositions_of c (termFaceFace_of c (totFF c)) (termLeft_of c (totL c))
    (termRight_of c (totR c)) (termAssoc_of c (totA c (asMatching c))))

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
