import ImplicitAtlas.Specs.Full.FA.AugBoundaryProdSplit

noncomputable section

open CategoryTheory
open scoped DirectSum Classical TensorProduct

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

/-- The pointwise product-boundary conclusion restricted to a specified flag length. -/
noncomputable def ProdPointCaseStatement (Q : ℕ → Prop) : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B) (hT : c.F.X.Supp T)
    (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0),
    c.IsBasicClass T hT μ₀ x₀ →
    ∀ (μA : (augBd (c.coh A)).X 1) (xA : (augRel (c.coh A)).X 0),
    c.IsBasicClass A hA μA xA →
    ∀ (μB : (augBd (c.coh B)).X 1) (xB : (augRel (c.coh B)).X 0),
    c.IsBasicClass B hB μB xB →
    ∀ (νA : flagSum (c.below A hA) (0 + 1)), c.incl A hA (0 + 1) νA = μA →
    ∀ (νB : flagSum (c.below B hB) (0 + 1)), c.incl B hB (0 + 1) νB = μB →
    ∀ (κ₀ : flagSum (c.below T hT) (0 + 1)), flagD (c.below T hT) (0 + 1) κ₀ = 0 →
    ∀ (w : flagSum (bdDiag (c.coh T)) 0),
      (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
        c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w →
    ∀ (f : flagSum (c.below T hT) (0 + 1)),
      c.incl T hT (0 + 1) f =
        ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
          (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
            (xA ⊗ₜ[c.R] xB)) →
    ∀ hs : prodStratum c.F.X d (c.top A hA) (c.top B hB) ≠ c.top T hT,
      let s : {a : c.F.X.Strata T // a ≠ c.top T hT} :=
        ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩
      ∀ (p : ℕ) (σ : BarFlag {a : c.F.X.Strata T // a ≠ c.top T hT} p),
        σ (Fin.last p) = s → Q p → ∀ hc : (σ 0).1.codim = p + 1,
        ∀ x : ↥(closedStratum (c.subB.atlas T (σ 0).1).baseStrata ⟨(σ 0).1, le_refl _⟩),
          (c.subB.atlas T (σ 0).1).baseStrata.level x.val = ⟨(σ 0).1, le_refl _⟩ →
          ∃ y : ((virtualRel (closedA c.data T (le_refl (σ 0).1)) c.R
              (c.data.units T (σ 0).1)).obj (pointK x)).X (-1),
            (((virtualRel (closedA c.data T (le_refl (σ 0).1)) c.R
                (c.data.units T (σ 0).1)).res (fullSupport _) (pointK x)
                (Set.subset_univ _)).f 0).hom
              (((extendMap c.data T (le_refl (σ 0).1)
                  (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))).f 0).hom
                (compVal0 c T hT σ hc (κ₀ - SystemLift.eps T d.k.val • f))) =
            (((virtualRel (closedA c.data T (le_refl (σ 0).1)) c.R
                (c.data.units T (σ 0).1)).obj (pointK x)).d (-1) 0).hom y

abbrev ProdPointZeroStatement : Prop := ProdPointCaseStatement (fun p => p = 0)
abbrev ProdPointPositiveStatement : Prop := ProdPointCaseStatement (fun p => 0 < p)

end ImplicitAtlas.Full.FA.AugBoundaryProd

end
