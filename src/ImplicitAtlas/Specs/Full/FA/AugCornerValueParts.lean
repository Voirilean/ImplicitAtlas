/-
Statements of the three flat children of `XT3_FLOER_AUG_BDRY_CORNER_VALUE`
(the corner value lemma for the boundary of the augmented virtual cochains,
Pardon, arXiv:1309.2370v6, (4.3.1), §7.2, §7.3 (7.3.3)–(7.3.5)):
the closure of the corner components, the case of chains of length one, and the
induction step from chains of length `p` to chains of length `p + 1`.
Statements only; shared by the three children and by the reduction of the parent card.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

/-- The hypothesis of `CornerValueStatement` on `W`: `W` represents `(-1)^{vdim} ω` on the top
atlas, through the interior and the boundary pinning values. -/
def ConeValueHyp (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0) : Prop :=
  ∀ z : ↥(VA.closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨c.top t h, le_refl _⟩),
    VA.IsConeValueAt (closedA c.data t (le_refl (c.top t h))) c.R
      (c.data.units t (c.top t h)) u W z
      (fun I y _ hy w l => ResolutionPinning.IntValue c.data (c.top t h)
        (c.Atl.atlas t (c.top t h)).atlas (c.ω.O t (c.top t h))
        (c.ω.isOrientation t (c.top t h)) (Resolution.incIdx c.e t (c.top t h))
        (fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
          (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩) z
        (GA.sectionValue (c.ω.O t (c.top t h)) c.R z.val (c.sigma t h)) I y hy w l)
      (fun I y _ w l => ResolutionPinning.BdValue c.data (c.top t h)
        (c.Atl.atlas t (c.top t h)).atlas (c.ω.O t (c.top t h))
        (c.ω.isOrientation t (c.top t h)) (Resolution.incIdx c.e t (c.top t h))
        (fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
          (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩) z
        (GA.sectionValue (c.ω.O t (c.top t h)) c.R z.val (c.sigma t h)) I y w l)

/-- The hypothesis of `CornerValueStatement` on `β`: `bdTop W.1 + D β` is supported below the
top stratum. -/
def BetaEq (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)) : Prop :=
  c.incl t h (0 + 1) κ =
    -(@id (flagSum (bdDiag (c.coh t)) (0 + 1))
        (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)) -
      flagD (bdDiag (c.coh t)) 0 β

/-- The component of `β` on the chain `τ`, enlarged to the atlas of `τ 0`, is a cycle at the
interior point `x` of `τ 0`: the first half of the conclusion of `CornerValueStatement`. -/
def ClosureAt (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)) : Prop :=
  ∀ (p : ℕ) (hp : 1 ≤ p) (τ : BarFlag (c.F.X.Strata t) p)
      (hτ : τ (Fin.last p) = c.top t h) (hc : (τ 0).codim = p)
      (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩)),
      (c.subB.atlas t (τ 0)).baseStrata.level x.val = ⟨τ 0, le_refl _⟩ →
      ∃ z : ((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
          (c.data.units t (τ 0))).obj (pointK x)).cycles 0,
        (((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
            (c.data.units t (τ 0))).obj (pointK x)).iCycles 0).hom z =
          (((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
              (c.data.units t (τ 0))).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom
            (((extendMap c.data t (le_refl (τ 0))
                (τ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
              (cornerComponent c t p hp τ hc β))

/-- `CornerValue.CornerValueStatement` at a fixed length `p`, for fixed `β` and `κ`. -/
def BodyAt (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)) (p : ℕ) : Prop :=
  ∀ (hp : 1 ≤ p) (τ : BarFlag (c.F.X.Strata t) p)
      (hτ : τ (Fin.last p) = c.top t h) (hc : (τ 0).codim = p)
      (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩)),
      (c.subB.atlas t (τ 0)).baseStrata.level x.val = ⟨τ 0, le_refl _⟩ →
      ∀ (u0 : GA.NormalProductLaws (closedA c.data t (le_refl (τ 0))) c.R),
      ∃ z : ((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
          (c.data.units t (τ 0))).obj (pointK x)).cycles 0,
        (((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
            (c.data.units t (τ 0))).obj (pointK x)).iCycles 0).hom z =
          (((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
              (c.data.units t (τ 0))).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom
            (((extendMap c.data t (le_refl (τ 0))
                (τ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
              (cornerComponent c t p hp τ hc β)) ∧
        IsRelValueAt (closedA c.data t (le_refl (τ 0))) c.R (c.data.units t (τ 0)) u0 x z
          (fun I y _ hy w l => ResolutionPinning.IntValue c.data (τ 0)
            (c.Atl.atlas t (τ 0)).atlas (c.ω.O t (τ 0))
            (c.ω.isOrientation t (τ 0)) (Resolution.incIdx c.e t (τ 0))
            (fun I => ⟨fun y => c.hc t (τ 0) I y.val,
              (c.hc t (τ 0) I).continuous.comp continuous_subtype_val⟩) x
            (cornerSign c t p •
              ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h p τ hτ x.val)) I y hy w l)

/-- **The closure of the corner components.**  For every chain `τ 0 < ⋯ < top` of length `p`
and every interior point `x` of `τ 0`, the component of `β` on `τ`, enlarged to the atlas of
`τ 0`, is a cycle at `x`. -/
def ClosureStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0), ConeValueHyp c t h u W →
    ∀ (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)),
      BetaEq c t h W β κ → ClosureAt c t h u W β κ

/-- **The case of chains of length one** (7.3.3): the component of `β` on a codimension one
stratum has the value `-(-1)^{vdim} ω|_{τ 0}`, the boundary value of `ω`. -/
def P1Statement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0), ConeValueHyp c t h u W →
    ∀ (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)),
      BetaEq c t h W β κ → ClosureAt c t h u W β κ → BodyAt c t h u W β κ 1

/-- **The induction step** (7.3.4)–(7.3.5): the value on chains of length `p + 1` follows from
the value on chains of length `p`. -/
def StepStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0), ConeValueHyp c t h u W →
    ∀ (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)),
      BetaEq c t h W β κ → ClosureAt c t h u W β κ →
      ∀ (p : ℕ) (hp : 1 ≤ p), BodyAt c t h u W β κ p → BodyAt c t h u W β κ (p + 1)

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
