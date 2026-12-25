import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# Bounded Banach realizations of the weighted cylindrical operator

The conclusion of `CylindricalEllipticAnalysis` without its Fredholm clause: the same fields as
`CylindricalFredholmRealization` except `fredholm`.  It separates the construction of the Banach
spaces and of the bounded operator from the Fredholm estimates (Pardon, arXiv:1309.2370v6,
Lemma B.5.2 and C.4; Lockhart-McOwen 1985).
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

/-- Banach realizations of the weighted source and target together with a bounded operator which
realizes `D` by the weak equations. -/
structure CylindricalBoundedRealization {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ) : Type 1 where
  (Xs : Type)
  (Xt : Type)
  [normedS : NormedAddCommGroup Xs]
  [spaceS : NormedSpace ℝ Xs]
  [completeS : CompleteSpace Xs]
  [normedT : NormedAddCommGroup Xt]
  [spaceT : NormedSpace ℝ Xt]
  [completeT : CompleteSpace Xt]
  relS : Xs → SrcTuple D → Prop
  relT : Xt → TgtTuple D → Prop
  isRealizationS : IsClassRealization Xs relS (srcSections D k δb δm) (srcNorm D k)
  isRealizationT : IsClassRealization Xt relT (tgtSections D k δb δm) (tgtNorm D k δb δm)
  op : Xs →L[ℝ] Xt
  realizes : ∀ x s η, relS x s → relT (op x) η → IsWeakImage D δb δm s η

attribute [instance] CylindricalBoundedRealization.normedS CylindricalBoundedRealization.spaceS
  CylindricalBoundedRealization.completeS CylindricalBoundedRealization.normedT
  CylindricalBoundedRealization.spaceT CylindricalBoundedRealization.completeT

end ImplicitAtlas.Full.EL
end
