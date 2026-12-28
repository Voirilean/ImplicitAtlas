import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.GeomAbs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst.Main

/-!
# The product input of a `GeomContext` referred to the atlas of the product stratum
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

theorem val_equiv_cast {τ : Type} {S L : τ → Type} {Bs : ∀ t, Set (L t)}
    (e : ∀ t, S t ≃ ↥(Bs t)) {t t' : τ} (h : t = t') (x : S t) :
    (e t' (cast (congrArg S h) x)).val = cast (congrArg L h) (e t x).val := by
  subst h
  rfl

variable (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
  (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)

/-- The index map of the product atlas into the atlas of the product stratum. -/
def prodF : cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB →
    cornerIndex c.F.toFlowCategoryDiagram c.Atl.index T (prodStratum c.F.X d sA sB) :=
  fun a => Resolution.incIdx c.e T (prodStratum c.F.X d sA sB)
    (prodIdx c.subB.index d sA sB a)

theorem prodF_eq (a : cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB) :
    prodF c d sA sB a = prodIdx c.Atl.index d sA sB
      (Sum.map (Resolution.incIdx c.e A sA) (Resolution.incIdx c.e B sB) a) := by
  rcases a with a | b
  · exact Sigma.ext rfl (heq_of_eq (val_equiv_cast c.e (a.1.1.triple_ofLeft d).symm a.2))
  · exact Sigma.ext rfl (heq_of_eq (val_equiv_cast c.e (b.1.1.triple_ofRight d).symm b.2))

/-- The chart maps of the reference of a closed stratum atlas. -/
def stratumRef (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s)) :
    (closedA c.data t (le_refl s)).charts.space I ≃ₜ
      (c.Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx c.e t s)) :=
  Classical.choose (TransportInst.geomReference c t s) I

theorem stratumRef_apply (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s))
    (y : (closedA c.data t (le_refl s)).charts.space I) :
    stratumRef c t s I y = c.hc t s I y.val :=
  ((Classical.choose_spec (TransportInst.geomReference c t s)).1 I y).symm

theorem stratumRef_isRestriction (t : FlowTriple c.P) (s : c.F.X.Strata t) :
    IsRestriction (closedA c.data t (le_refl s)).toPre (c.Atl.atlas t s).atlas.toPre
      (Resolution.incIdx c.e t s) (fun x z => z = x.val) (stratumRef c t s) :=
  (Classical.choose_spec (TransportInst.geomReference c t s)).2

theorem exists_prodBase
    (x : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩) ×
      ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩)) :
    ∃ z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB),
      z.1 = c.F.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.1.val.val, x.2.val.val)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, total, _, _⟩ :=
    c.Atl.identification.prod_isRestrictionOfProd d sA sB
  exact total (x.1.val, x.2.val)

/-- The base map of the reference of the product input. -/
def prodBase
    (x : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩) ×
      ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩)) :
    CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB) :=
  Classical.choose (exists_prodBase c d sA sB x)

theorem prodBase_spec
    (x : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩) ×
      ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩)) :
    (prodBase c d sA sB x).1 = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.1.val.val, x.2.val.val)) :=
  Classical.choose_spec (exists_prodBase c d sA sB x)

theorem prodBase_surjective : Function.Surjective (prodBase c d sA sB) := by
  intro z
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, surj, _⟩ :=
    c.Atl.identification.prod_isRestrictionOfProd d sA sB
  obtain ⟨⟨u, v⟩, huv⟩ := surj z
  refine ⟨(⟨u, ((c.subB.atlas A sA).baseStrata.level u).property⟩,
    ⟨v, ((c.subB.atlas B sB).baseStrata.level v).property⟩), Subtype.ext ?_⟩
  exact (prodBase_spec c d sA sB _).trans huv.symm

/-- The chart maps of the reference of the product input. -/
def prodM (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB)) :
    ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).charts.space I ≃ₜ
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.charts.space
        (I.image (prodF c d sA sB)) :=
  prodRef (prodF_eq c d sA sB) ((c.prods d).input.exterior (le_refl sA) (le_refl sB)).chart
    (stratumRef c A sA) (stratumRef c B sB) (c.Atl.identification.prod d sA sB) I

theorem prodM_isRestriction :
    IsRestriction ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).toPre
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.toPre (prodF c d sA sB)
      (fun x z => z = prodBase c d sA sB x) (prodM c d sA sB) :=
  prodRef_isRestriction (prodF_eq c d sA sB) _ _ _ _
    ((c.prods d).input.exterior (le_refl sA) (le_refl sB)).isProduct
    (stratumRef_isRestriction c A sA) (stratumRef_isRestriction c B sB)
    (c.Atl.identification.prod_isRestrictionOfProd d sA sB) (prodBase c d sA sB)
    (prodBase_spec c d sA sB) (prodBase_surjective c d sA sB)

theorem prodM_isReference :
    IsReference ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (prodF c d sA sB)
      (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩) (prodBase c d sA sB) :=
  ⟨prodM c d sA sB, fun _ _ => rfl, prodM_isRestriction c d sA sB⟩

theorem hc_congr (t : FlowTriple c.P) (s : c.F.X.Strata t)
    {K K' : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s)} (e : K = K')
    {y : (c.subB.atlas t s).atlas.charts.space K}
    {y' : (c.subB.atlas t s).atlas.charts.space K'} (hy : HEq y y') :
    HEq (c.hc t s K y) (c.hc t s K' y') := by
  subst e
  rw [eq_of_heq hy]

theorem upSet_ident (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB))
    (K : Finset ↥(Set.range (prodIdx c.subB.index d sA sB)))
    (h : ∀ a, a ∈ I ↔ ((c.prods d).input.ident (le_refl sA) (le_refl sB)).idx a ∈ K) :
    GA.upSet (Set.range (prodIdx c.subB.index d sA sB)) K =
      I.image (prodIdx c.subB.index d sA sB) := by
  ext b
  rw [GA.mem_upSet, Finset.mem_image]
  constructor
  · rintro ⟨hb, hK⟩
    let φ := (c.prods d).input.ident (le_refl sA) (le_refl sB)
    refine ⟨φ.idx.symm ⟨b, hb⟩, (h _).2 ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact hK
    · rw [← (c.prods d).input.ident_idx (le_refl sA) (le_refl sB), Equiv.apply_symm_apply]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    have h1 := (h a).1 ha
    have h2 : ((c.prods d).input.ident (le_refl sA) (le_refl sB)).idx a =
        ⟨prodIdx c.subB.index d sA sB a, ⟨a, rfl⟩⟩ :=
      Subtype.ext ((c.prods d).input.ident_idx (le_refl sA) (le_refl sB) a)
    rwa [h2] at h1

theorem image_upSet_ident (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB))
    (K : Finset ↥(Set.range (prodIdx c.subB.index d sA sB)))
    (h : ∀ a, a ∈ I ↔ ((c.prods d).input.ident (le_refl sA) (le_refl sB)).idx a ∈ K) :
    (GA.upSet (Set.range (prodIdx c.subB.index d sA sB)) K).image
        (Resolution.incIdx c.e T (prodStratum c.F.X d sA sB)) =
      I.image (prodF c d sA sB) := by
  rw [upSet_ident c d sA sB I K h, Finset.image_image]
  rfl

/-- The identification of the product input is compatible with the two references. -/
theorem prodM_ident (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB))
    (K : Finset ↥(Set.range (prodIdx c.subB.index d sA sB)))
    (h : ∀ a, a ∈ I ↔ ((c.prods d).input.ident (le_refl sA) (le_refl sB)).idx a ∈ K)
    (y : ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).charts.space I) :
    HEq (prodM c d sA sB I y)
      (stratumRef c T (prodStratum c.F.X d sA sB) (GA.upSet _ K)
        (((c.prods d).input.ident (le_refl sA) (le_refl sB)).chart I K h y)) := by
  obtain ⟨I1, I2, rfl⟩ : ∃ I1 I2, I = productIndex I1 I2 :=
    ⟨I.toLeft, I.toRight, (productIndex_to I).symm⟩
  have h1 := (c.prods d).input.ident_chart (le_refl sA) (le_refl sB) I1 I2 K h y
  have h2 := c.hc_prod d sA sB I1 I2
    ((((c.prods d).input.exterior (le_refl sA) (le_refl sB)).chart I1 I2 y).1.val,
      (((c.prods d).input.exterior (le_refl sA) (le_refl sB)).chart I1 I2 y).2.val)
  have h0 := prodRef_heq (prodF_eq c d sA sB)
    ((c.prods d).input.exterior (le_refl sA) (le_refl sB)).chart
    (stratumRef c A sA) (stratumRef c B sB) (c.Atl.identification.prod d sA sB)
    I1 I2 _ rfl y y HEq.rfl
  refine h0.trans ?_
  rw [stratumRef_apply, stratumRef_apply, stratumRef_apply]
  refine h2.symm.trans ?_
  have e : (I1.disjSum I2).image (prodIdx c.subB.index d sA sB) =
      GA.upSet (Set.range (prodIdx c.subB.index d sA sB)) K := by
    rw [upSet_ident c d sA sB _ K h]
    congr 1
    ext s
    rcases s with a | b <;> simp [productIndex]
  exact hc_congr c T _ e h1.symm

/-- The identification of the product input is a homeomorphism of charts preserving the
boundaries. -/
theorem ident_homeo (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA ⊕
      cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB))
    (K : Finset ↥(Set.range (prodIdx c.subB.index d sA sB)))
    (h : ∀ a, a ∈ I ↔ ((c.prods d).input.ident (le_refl sA) (le_refl sB)).idx a ∈ K) :
    IsHomeomorph (((c.prods d).input.ident (le_refl sA) (le_refl sB)).chart I K h) ∧
      ∀ y, y ∈ ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).charts.bd I ↔
        ((c.prods d).input.ident (le_refl sA) (le_refl sB)).chart I K h y ∈
          ((closedA c.data T (le_refl (prodStratum c.F.X d sA sB))).restrict
            (Set.range (prodIdx c.subB.index d sA sB))
            ((c.prods d).input.valid (le_refl sA) (le_refl sB))).charts.bd K := by
  have E := image_upSet_ident c d sA sB I K h
  let ψ := (stratumRef c T (prodStratum c.F.X d sA sB)
      (GA.upSet (Set.range (prodIdx c.subB.index d sA sB)) K)).trans
    (chartCast (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.charts E)
  have key : ∀ y, ψ (((c.prods d).input.ident (le_refl sA) (le_refl sB)).chart I K h y) =
      prodM c d sA sB I y := fun y =>
    eq_of_heq ((chartCast_heq _ E _).trans (prodM_ident c d sA sB I K h y).symm)
  have hfun : ⇑(((c.prods d).input.ident (le_refl sA) (le_refl sB)).chart I K h) =
      ⇑((prodM c d sA sB I).trans ψ.symm) := by
    funext y
    apply ψ.injective
    exact (key y).trans (ψ.apply_symm_apply _).symm
  refine ⟨?_, fun y => ?_⟩
  · rw [hfun]
    exact Homeomorph.isHomeomorph _
  · obtain ⟨_, _, _, _, _, _, bdP, _⟩ := prodM_isRestriction c d sA sB
    obtain ⟨_, _, _, _, _, _, bdT, _⟩ :=
      stratumRef_isRestriction c T (prodStratum c.F.X d sA sB)
    refine (bdP I y).trans (Iff.trans ?_ (bdT _ _).symm)
    exact bd_congr _ E.symm ((heq_of_eq (key y).symm).trans (chartCast_heq _ E _))

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product
