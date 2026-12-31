import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Stratum
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Formal

/-! Pardon, arXiv:1309.2370v6, §7.3: after removing the degree shifts, the four composition laws
on the terms of the stratum diagrams are identities between canonical atlas steps, with the
Koszul signs of the codimensions and of the virtual dimension. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-! ### Identities between the canonical steps -/

/-- Face--face for the canonical atlas steps. -/
def TotFF : Prop :=
  ∀ {T X Y V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (a : FA.FaceDatum T X) (b : FA.FaceDatum T Y) (p : FA.FaceDatum X V) (q : FA.FaceDatum Y V),
    a.k.val < b.k.val → p.k.val = b.k.val - 1 → q.k.val = a.k.val →
    ∀ {s t : (Dg c).X.Strata V} (h : s ≤ t),
      HEq (tF c p s t h ≫ tF c a _ _ (faceStratum_mono (Dg c).X p h))
        (tF c q s t h ≫ tF c b _ _ (faceStratum_mono (Dg c).X q h))

/-- Face times product on the left, for the canonical atlas steps. -/
def TotL : Prop :=
  ∀ {T X Y X' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (e : FA.FaceDatum X X') (d' : FA.ProdDatum T' X' Y)
    (e' : FA.FaceDatum T T'), e'.k.val = e.k.val → d'.k.val + 1 = d.k.val →
    ∀ {x x' : (Dg c).X.Strata X'} {y y' : (Dg c).X.Strata Y} (h : x ≤ x') (k : y ≤ y'),
      HEq (HA.tensorMap (tF c e x x' h) (𝟙 (c.localModel Y y y' k).virtualRel) ≫
          tP c d _ _ (faceStratum_mono (Dg c).X e h) y y' k)
        (HA.shiftSign R (y.codim : ℤ) •
          (tP c d' x x' h y y' k ≫ tF c e' _ _ (prodStratum_mono (Dg c).X d' h k)))

/-- Face times product on the right, for the canonical atlas steps. -/
def TotR : Prop :=
  ∀ {T X Y Y' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (e : FA.FaceDatum Y Y') (d' : FA.ProdDatum T' X Y')
    (e' : FA.FaceDatum T T'), d'.k.val = d.k.val → e'.k.val = d.k.val + e.k.val →
    ∀ {x x' : (Dg c).X.Strata X} {y y' : (Dg c).X.Strata Y'} (h : x ≤ x') (k : y ≤ y'),
      HEq (HA.tensorMap (𝟙 (c.localModel X x x' h).virtualRel) (tF c e y y' k) ≫
          tP c d x x' h _ _ (faceStratum_mono (Dg c).X e k))
        (HA.shiftSign R X.vdim •
          (tP c d' x x' h y y' k ≫ tF c e' _ _ (prodStratum_mono (Dg c).X d' h k)))

/-- Product associativity for the canonical atlas steps. -/
def TotA : Prop :=
  ∀ {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
    (d₄ : FA.ProdDatum T A₁ T₂)
    {x x' : (Dg c).X.Strata A₁} {y y' : (Dg c).X.Strata B} {z z' : (Dg c).X.Strata C}
    (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
    HEq (HA.tensorMap (tP c d₁ x x' u y y' v) (𝟙 (c.localModel C z z' w).virtualRel) ≫
        tP c d₂ _ _ (prodStratum_mono (Dg c).X d₁ u v) z z' w)
      (HA.shiftSign R ((z.codim : ℤ) + A₁.vdim) •
        ((assocIso (c.localModel A₁ x x' u).virtualRel (c.localModel B y y' v).virtualRel
            (c.localModel C z z' w).virtualRel).hom ≫
          HA.tensorMap (𝟙 (c.localModel A₁ x x' u).virtualRel) (tP c d₃ y y' v z z' w) ≫
            tP c d₄ x x' u _ _ (prodStratum_mono (Dg c).X d₃ v w)))

/-! ### Removing the shifts -/

theorem model_virtualRel_eq (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    {S S' U U' : (Dg c).X.Strata T} (hS : S = S') (hU : U = U') (h : S ≤ U) (h' : S' ≤ U') :
    (c.localModel T S U h).virtualRel = (c.localModel T S' U' h').virtualRel := by
  subst hS; subst hU; rfl

theorem bd_obj_eq (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    {S S' U U' : (Dg c).X.Strata T} (hS : S = S') (hU : U = U') (h : S ≤ U) (h' : S' ≤ U') :
    (c.bdDiag T).obj S U h = (c.bdDiag T).obj S' U' h' := by
  subst hS; subst hU; rfl

theorem eb_heq (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    {S S' U U' : (Dg c).X.Strata T} (hS : S = S') (hU : U = U') (h : S ≤ U) (h' : S' ≤ U')
    (hnt : ¬ (S.codim = 0 ∧ U.codim = 0)) (hnt' : ¬ (S'.codim = 0 ∧ U'.codim = 0)) :
    HEq (eb c T S U h hnt) (eb c T S' U' h' hnt') := by
  subst hS; subst hU; rfl

theorem termFaceFace_of (hf : TotFF c) : TermFaceFace c := by
  intro T X Y V a b p q h₁ h₂ h₃ s t h
  have eqs := ResolutionPullback.Atlas.faceStratum_faceStratum (Dg c).X a b p q h₁ h₂ h₃
  rw [rF_app, bF_app, rF_app, bF_app]
  exact ff_formal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (model_virtualRel_eq c T (eqs s) (eqs t) _ _) (bd_obj_eq c T (eqs s) (eqs t) _ _)
    (by rw [eqs s]) (eb_heq c T (eqs s) (eqs t) _ _ _ _) (hf a b p q h₁ h₂ h₃ h)

theorem termLeft_of (hf : TotL c) : TermLeft c := by
  intro T X Y X' T' d e d' e' h₁ h₂ x x' y y' h k
  have eqs : ∀ (s : (Dg c).X.Strata X') (t : (Dg c).X.Strata Y),
      FA.prodStratum (W := (Dg c).X) d (FA.faceStratum (W := (Dg c).X) e s) t =
        FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (W := (Dg c).X) d' s t) :=
    fun s t => ResolutionPullback.Atlas.prodStratum_faceStratum_left (Dg c).X d e d' e' h₁ h₂ s t
  rw [rP_app, bF_app, rF_app, bP_app]
  have hX : X.vdim = X'.vdim + 1 := vdim_face e
  have hcx : ((FA.faceStratum (W := (Dg c).X) e x).codim : ℤ) = (x.codim : ℤ) + 1 := by
    rw [codim_faceStratum]; push_cast; ring
  exact left_formal _ _ _ _ _ _ _ _ _ _ _ (by omega) hcx (by rw [eqs x y])
    (model_virtualRel_eq c T (eqs x y) (eqs x' y') _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (bd_obj_eq c T (eqs x y) (eqs x' y') _ _) (eb_heq c T (eqs x y) (eqs x' y') _ _ _ _)
    (hf d e d' e' h₁ h₂ h k)

theorem termRight_of (hf : TotR c) : TermRight c := by
  intro T X Y Y' T' d e d' e' h₁ h₂ x x' y y' h k
  have eqs : ∀ (s : (Dg c).X.Strata X) (t : (Dg c).X.Strata Y'),
      FA.prodStratum (W := (Dg c).X) d s (FA.faceStratum (W := (Dg c).X) e t) =
        FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (W := (Dg c).X) d' s t) :=
    fun s t => ResolutionPullback.Atlas.prodStratum_faceStratum_right (Dg c).X d e d' e' h₁ h₂ s t
  rw [rP_app, bF_app, rF_app, bP_app]
  have hY : Y.vdim = Y'.vdim + 1 := vdim_face e
  have hcy : ((FA.faceStratum (W := (Dg c).X) e y).codim : ℤ) = (y.codim : ℤ) + 1 := by
    rw [codim_faceStratum]; push_cast; ring
  exact right_formal _ _ _ _ _ _ _ _ _ _ _ X.vdim (by omega) hcy (by omega) (by rw [eqs x y])
    (model_virtualRel_eq c T (eqs x y) (eqs x' y') _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (bd_obj_eq c T (eqs x y) (eqs x' y') _ _) (eb_heq c T (eqs x y) (eqs x' y') _ _ _ _)
    (hf d e d' e' h₁ h₂ h k)

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
