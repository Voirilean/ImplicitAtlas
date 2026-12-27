import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.Basic

/-!
# Equivariance of the canonical step of a subatlas inclusion on deformation spaces

The map of `CellSteps.atlasStep` is the composite of the identification with a deformation space of
the source atlas, the addition of the new obstruction coordinates with zero time ((4.2.1)) and the
inclusion of a stratum; each of the three is equivariant.
-/

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

theorem deformCast_deformAct {Z κ : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [DecidableEq κ] [Fintype κ] {e : ℤ} (Q : GA.Atlas Z κ e) {I I' J J' : Finset κ} (h : I = I')
    (h' : J = J') (g : GA.Gamma Q.lab Finset.univ) (p : ↥(VA.deform Q I J)) :
    CellSteps.deformCast Q h h' (VA.deformAct Q I J g p) =
      VA.deformAct Q I' J' g (CellSteps.deformCast Q h h' p) := by
  subst h h'
  rfl

section Atlas
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Z κ e} {S : Set κ} [Fintype ↥S]
  {hS : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S hS))

/-- The map of a subatlas inclusion on deformation spaces, with its new coordinates, is
equivariant. -/
theorem extend_equivariant (g' : GA.Gamma Q.lab Finset.univ) {U V : Finset ι} (hUV : U ⊆ V)
    {U' V' : Finset κ} (hU : GA.upSet S (U.map φ.idx.toEmbedding) = U')
    (hV : GA.upSet S (V.map φ.idx.toEmbedding) = V') (p p' : ↥(VA.deform P U V))
    (hp : p' = VA.deformAct P U V (oldElt φ g') p)
    (v : ∀ c : CellSteps.NewIdx S,
      GA.E (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) (Finset.univ : Finset Unit)) :
    CellSteps.deformCast Q hU hV (VA.extendDeformation Q S hS (U.map φ.idx.toEmbedding)
        (V.map φ.idx.toEmbedding) (Finset.map_subset_map.2 hUV)
        (deformTo φ U V _ _ (fun a => φ.mem_image U a) (fun a => φ.mem_image V a) p',
          CellSteps.newCLE Q.lab (fun c => newRho g' c (v c)))) =
      VA.deformAct Q U' V' g' (CellSteps.deformCast Q hU hV
        (VA.extendDeformation Q S hS (U.map φ.idx.toEmbedding)
          (V.map φ.idx.toEmbedding) (Finset.map_subset_map.2 hUV)
          (deformTo φ U V _ _ (fun a => φ.mem_image U a) (fun a => φ.mem_image V a) p,
            CellSteps.newCLE Q.lab v))) := by
  rw [← deformCast_deformAct]
  refine congrArg (CellSteps.deformCast Q hU hV) ?_
  have hg : gamEq (φ.fin Finset.univ Finset.univ φ.mem_univ) (oldElt φ g') =
      Adjoin.oldGroup S Q.lab g' := MulEquiv.apply_symm_apply _ _
  rw [hp, deformTo_act, hg, newCLE_newRho]
  exact VA.extendDeformation_equivariant Q S hS _ _ _ _ _ g'

variable {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
  (hφY : φY.Valid) {J J' : Type} (eJ : J ↪ J') (idx : CellSteps.NewIdx S → J') (R : Type)
  [CommRing R]
  (sd : (c : CellSteps.NewIdx S) →
    (VA.vectorMinus R (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1))
      (Finset.univ : Finset Unit)).X 0)

theorem atlasStep_g_equivariant (U V : Finset ι) (hUV : U ⊆ V) (U' V' : Finset κ)
    (hU : GA.upSet S (U.map φ.idx.toEmbedding) = U')
    (hV : GA.upSet S (V.map φ.idx.toEmbedding) = V')
    {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] (ψ : C(W, ↥(VA.deform P U V)))
    (T : Set W) (hψ : ∀ w, ψ w ∈ VA.supp P U V (VA.fullSupport X) → w ∉ T)
    (emb : C(↥(VA.deform Q U' V'), W')) (T' : Set W')
    (hemb : ∀ q, emb q ∉ T' → q ∈ VA.supp Q U' V' (VA.fullSupport Z))
    (F : ObsSpace) (χ : F.V ≃L[ℝ] GA.E P.lab Finset.univ)
    (g' : GA.Gamma Q.lab Finset.univ) (a : C(W', W'))
    (ha : ∀ q, emb (VA.deformAct Q U' V' g' q) = a (emb q)) (w w' : W)
    (hw : ψ w' = VA.deformAct P U V (oldElt φ g') (ψ w))
    (v : ∀ c : CellSteps.NewIdx S,
      GA.E (FA.CycleProduct.unitLabels (FA.labelAt Q.lab c.1)) (Finset.univ : Finset Unit)) :
    (CellSteps.atlasStep φ Y Y' φY hφY eJ idx R sd U V hUV U' V' hU hV ψ T hψ emb T' hemb F χ).g
        (w', fun c => newRho g' c (v c)) =
      a ((CellSteps.atlasStep φ Y Y' φY hφY eJ idx R sd U V hUV U' V' hU hV ψ T hψ emb T' hemb
        F χ).g (w, v)) :=
  (congrArg emb (extend_equivariant φ g' hUV hU hV (ψ w) (ψ w') hw v)).trans (ha _)

end Atlas

section Flow
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  (geom : AugmentationData Ab R)
include geom

theorem trans :
  ∀ (t : FA.FlowTriple P) (s u s' u' : D.X.Strata t) (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s')
    (r : u' ≤ u) (I : Type) (Y : MFSet I) (U V : Finset (FA.cornerIndex D Ab.index t u))
    (hUV : U ⊆ V) (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a),
    StepSymm (closedA geom t h).lab (closedA geom t i).lab
      (fun g => ⟨deformAct (closedA geom t h) U V g, continuous_deformAct _ U V g⟩)
      (fun g => ⟨deformAct (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩) g,
        continuous_deformAct _ _ _ g⟩)
      (CellSteps.transStep geom h i l r Y U V hUV j hj hjr) := by
  intro t s u s' u' h i l r I Y U V hUV j hj hjr
  refine ⟨fun g p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g _ p).mp hc),
    fun g' p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g' _ p).mp hc), fun c => ?_,
    fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund t u' c.1)
  · refine ⟨(oldElt (restrMap geom t (l.trans i) r) g' :), fun c => newRho g' c,
      fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · refine atlasStep_g_equivariant (restrMap geom t (l.trans i) r) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ g' _ ?_ x _ rfl v
      intro q
      exact Subtype.ext rfl
    · exact (obsStep_equivariant (restrMap geom t (l.trans i) r) g' x _ rfl v :)

theorem top :
  ∀ (t : FA.FlowTriple P) (s u s' u' : D.X.Strata t) (h : s ≤ u) (i : s' ≤ u') (lt : s < s')
    (r : u' ≤ u) (I : Type) (Y : MFSet I) (U V : Finset (FA.cornerIndex D Ab.index t u))
    (hUV : U ⊆ V) (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a),
    StepSymm (closedA geom t h).lab (closedA geom t i).lab
      (fun g => ⟨deformAct (closedA geom t h) U V g, continuous_deformAct _ U V g⟩)
      (fun g => boundaryAct (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩) g)
      (CellSteps.topStep geom h i lt r Y U V hUV j hj hjr) := by
  intro t s u s' u' h i lt r I Y U V hUV j hj hjr
  refine ⟨fun g p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g _ p).mp hc),
    fun g' p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g' _ p.val).mp hc), fun c => ?_,
    fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund t u' c.1)
  · refine ⟨(oldElt (restrMap geom t (lt.le.trans i) r) g' :), fun c => newRho g' c,
      fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · refine atlasStep_g_equivariant (restrMap geom t (lt.le.trans i) r) _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ g' _ ?_ x _ rfl v
      intro q
      exact Subtype.ext (Subtype.ext rfl)
    · exact (obsStep_equivariant (restrMap geom t (lt.le.trans i) r) g' x _ rfl v :)

theorem face :
  ∀ (T X : FA.FlowTriple P) (d : FA.FaceDatum T X) (s u : D.X.Strata X) (h : s ≤ u)
    (I I' : Type) (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφY : φY.Valid) (U V : Finset (FA.cornerIndex D Ab.index X u)) (hUV : U ⊆ V)
    (j : FA.cornerIndex D Ab.index X u →
      FA.cornerIndex D Ab.index T (FA.faceStratum D.X d u))
    (hj : Function.Injective j) (hjf : ∀ a, j a = FA.faceIdx Ab.index d u a),
    StepSymm (closedA geom X h).lab (closedA geom T (FA.faceStratum_mono D.X d h)).lab
      (fun g => ⟨deformAct (closedA geom X h) U V g, continuous_deformAct _ U V g⟩)
      (fun g => ⟨deformAct (closedA geom T (FA.faceStratum_mono D.X d h)) (U.map ⟨j, hj⟩)
        (V.map ⟨j, hj⟩) g, continuous_deformAct _ _ _ g⟩)
      (CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf) := by
  intro T X d s u h I I' Y Y' φY hφY U V hUV j hj hjf
  refine ⟨fun g p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g _ p).mp hc),
    fun g' p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g' _ p).mp hc), fun c => ?_,
    fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund T (FA.faceStratum D.X d u) c.1)
  · refine ⟨(oldElt (faceRestrMap geom d h) g' :), fun c => newRho g' c,
      fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · refine atlasStep_g_equivariant (faceRestrMap geom d h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ g' _ ?_ x _ rfl v
      intro q
      rfl
    · exact (obsStep_equivariant (faceRestrMap geom d h) g' x _ rfl v :)

end Flow

section Product
variable {N : ℕ} {P : FA.Generators.{0,0} (FA.SemiBase.stdSimplex N)}
  {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  {geom : AugmentationData Ab R} {T X Y : FA.FlowTriple P} {d : FA.ProdDatum T X Y}
  (pin : ProductInput geom d)

theorem prodStep :
  ∀ (sX uX : D.X.Strata X) (sY uY : D.X.Strata Y) (hX : sX ≤ uX) (hY : sY ≤ uY)
    (I : Type) (M : MFSet I) (U₁ V₁ : Finset (FA.cornerIndex D Ab.index X uX))
    (U₂ V₂ : Finset (FA.cornerIndex D Ab.index Y uY)) (h₁ : U₁ ⊆ V₁) (h₂ : U₂ ⊆ V₂)
    (j : FA.cornerIndex D Ab.index X uX ⊕ FA.cornerIndex D Ab.index Y uY →
      FA.cornerIndex D Ab.index T (FA.prodStratum D.X d uX uY))
    (hj : Function.Injective j) (hjp : ∀ a, j a = FA.prodIdx Ab.index d uX uY a),
    StepSymmProd (closedA geom X hX).lab (closedA geom Y hY).lab
      (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab
      (fun g => ⟨deformAct (closedA geom X hX) U₁ V₁ g, continuous_deformAct _ U₁ V₁ g⟩)
      (fun g => ⟨deformAct (closedA geom Y hY) U₂ V₂ g, continuous_deformAct _ U₂ V₂ g⟩)
      (fun g => ⟨deformAct (closedA geom T (FA.prodStratum_mono D.X d hX hY))
        ((productIndex U₁ U₂).map ⟨j, hj⟩) ((productIndex V₁ V₂).map ⟨j, hj⟩) g,
        continuous_deformAct _ _ _ g⟩)
      (CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp) := by
  intro sX uX sY uY hX hY I M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp
  refine ⟨fun g p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g _ p).mp hc),
    fun g p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g _ p).mp hc),
    fun g' p hp hc => hp ((deformAct_mem_supp_iff _ _ _ g' _ p).mp hc), fun c => ?_,
    fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund T (FA.prodStratum D.X d uX uY) c.1)
  · have hlab := (pin.exterior hX hY).isProduct.lab
    refine ⟨(VA.productGammaLeft hlab (oldElt (pin.ident hX hY) g') :),
      (VA.productGammaRight hlab (oldElt (pin.ident hX hY) g') :),
      fun c => newRho g' c, fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · refine atlasStep_g_equivariant (pin.ident hX hY) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ g' _ ?_ x _ ?_ v
      · intro q
        rfl
      · exact (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.prodDeform_act
          (pin.exterior hX hY).isProduct U₁ V₁ U₂ V₂ (oldElt (pin.ident hX hY) g') x).symm
    · exact (obsStep_equivariant (pin.ident hX hY) g' _ _ (obsE_equivariant hlab _ x) v :)

end Product

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry
end
