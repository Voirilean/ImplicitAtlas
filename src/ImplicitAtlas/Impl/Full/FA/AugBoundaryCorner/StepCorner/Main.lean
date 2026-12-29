import ImplicitAtlas.Specs.Full.FA.AugCornerStepCornerParts
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.OrientMain
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Chain

/-!
# Entry point for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER`

Proves `StepCornerStatement` directly via the sign-correct relief-cycle matching
`Orient.CornerReliefMatch`, bypassing the locked `CornerSplitRel`/`ProdCornerRel`
intermediate predicates:
1. `OrientMain.proved` constructs the canonical chart reference map `mu0` and shows that
   any `CornerReliefMatch` against `orientCross ... (σ • c1) v` uniquely determines
   `α0 = orientCross ... c0 v`.
2. `Chain.proved` localizes `HasCornerBdDecomp` and `hloc1` into a `CornerReliefMatch`
   between `orientCross ... (σ • c1) v` and `[ζ0]`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts

theorem proved : StepCornerStatement := by
  intro c t s0 s1 u hlt hcodim hs1 hs0 p hx_lt u1 u0 r1 sec1 σ hσ W1 W0 hdecomp hbdv1
  rcases hbdv1.exists_ref with ⟨mu1, hmu1_ref, hloc1⟩
  rcases Orient.proved c t s0 s1 u hlt hcodim hs1 hs0 p hx_lt u1 u0
      r1 sec1 σ hσ mu1 hmu1_ref with ⟨mu0, hmu0_ref, horient⟩
  refine ⟨⟨mu0, hmu0_ref, ?_⟩⟩
  intro I y0 p0 hM0 a0 W0' hW0'_fst hW0_hom w c0 href0 v ζ0 hζ0
  rcases horient I y0 p0 w c0 href0 with ⟨c1, href1, hcrm_eq⟩
  have p1 : GA.Foot (closedA c.data t hs1).transitions ∅ I
      (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val.val
      ((closedA c.data t hs1).base (closedPt c t hs1 p (hx_lt.le.trans hlt.le))) :=
    (foot_closed (c.subB.atlas t u) (c.data.valid t u) ⟨s1, hs1⟩ ∅ I _ _).mpr
      ((foot_closed (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ∅ I _ _).mp p0)
  have hcrm :=
    Chain.proved c t s0 s1 u hlt hcodim hs1 hs0 p hx_lt u1 u0 σ hσ W1 W0
      hdecomp _ hloc1 I y0 p0 p1 hM0 a0 W0' hW0'_fst hW0_hom w c1 href1 v ζ0 hζ0
  exact hcrm_eq v _ hcrm

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner

end
