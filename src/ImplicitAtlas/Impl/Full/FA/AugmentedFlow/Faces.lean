/-
FA04 support: the face maps (7.3.7) and the product maps (7.3.6).

Pardon, arXiv:1309.2370v6, Definition 7.3.2.  Both have degree one and factor through the
boundary complex: `C^•(X rel ∂)^+ → C^{•+1}(T rel ∂)^+` for a face, and
`C^•(A rel ∂)^+ ⊗ C^•(B rel ∂)^+ → C^{•+1}(T rel ∂)^+` for a product.  On terms they are the
identification of Definition 7.2.4 (ii), (iii) followed by (4.2.14); for products one first uses
the exterior product of Definition 6.3.2.  The naturality of these maps with respect to the
structure maps of the diagrams is the second input which is not constructed.  The orientation
signs are the fixed values of `Signs`, and the cycles of the added obstruction spaces are the
exterior products of the fixed cycles of the base indices.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Diagrams
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Signs
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Impl.Full.FA.PosetOfStrata.Codimension

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R)

/-- A morphism out of a tensor product of diagrams, given on the tensor products of the terms. -/
def tensorDiagramHom {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R (S × T))
    (app : ∀ (a b : S × T) (h : a ≤ b),
      HA.tensorCx (F.obj a.1 b.1 h.1) (G.obj a.2 b.2 h.2) ⟶ H.obj a b h)
    (nat : ∀ (a b c e : S × T) (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b),
      HA.tensorMap (F.map h.1 i.1 l.1 r.1) (G.map h.2 i.2 l.2 r.2) ≫ app c e i =
        app a b h ≫ H.map h i l r) : HA.DiagramHom (F.tensor G) H where
  app := app
  naturality h i l r := nat _ _ _ _ h i l r

/-! ### Dimensions and codimensions -/

theorem grade_total {a b : Z.cell 0} {x : P.gen a} {y : P.gen b}
    (h : (⟨a, x⟩ : P.total) = ⟨b, y⟩) : P.grade a x = P.grade b y := by
  cases h
  rfl

theorem vdim_face {T X : FlowTriple P} (d : FaceDatum T X) : T.vdim = X.vdim + 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  unfold FlowTriple.vdim
  rw [grade_total (T.omit_p_total k h0 hn), grade_total (T.omit_q_total k h0 hn),
    FlowTriple.omit_n]
  omega

theorem codim_faceStratum {T X : FlowTriple P} (d : FaceDatum T X) (s : D.X.Strata X) :
    (faceStratum D.X d s).codim = s.codim + 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact FModule.Strata.codim_innerFace ..

theorem codim_prodStratum {T X Y : FlowTriple P} (d : ProdDatum T X Y) (a : D.X.Strata X)
    (b : D.X.Strata Y) : (prodStratum D.X d a b).codim = a.codim + b.codim + 1 := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FModule.Strata.codim_product ..

theorem faceStratum_strictMono {T X : FlowTriple P} (d : FaceDatum T X) :
    StrictMono (faceStratum D.X d) := by
  intro s s' h
  refine lt_of_le_of_ne (faceStratum_mono D.X d h.le) fun e => ?_
  have e' := congrArg (fun u : D.X.Strata T => u.codim) e
  simp only at e'
  rw [codim_faceStratum, codim_faceStratum] at e'
  have := FModule.Strata.codim_strictAnti h
  omega

theorem prodStratum_strictMono {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    StrictMono (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2) := by
  intro x y h
  refine lt_of_le_of_ne (prodStratum_mono D.X d h.le.1 h.le.2) fun e => ?_
  have e' := congrArg (fun u : D.X.Strata T => u.codim) e
  simp only at e'
  rw [codim_prodStratum, codim_prodStratum] at e'
  have h1 := FModule.Strata.codim_antitone h.le.1
  have h2 := FModule.Strata.codim_antitone h.le.2
  apply h.ne
  have e1 : x.1 = y.1 := by
    by_contra c
    have := FModule.Strata.codim_strictAnti (lt_of_le_of_ne h.le.1 c)
    omega
  have e2 : x.2 = y.2 := by
    by_contra c
    have := FModule.Strata.codim_strictAnti (lt_of_le_of_ne h.le.2 c)
    omega
  exact Prod.ext e1 e2

/-! ### Faces -/

/-- The orientation sign of the face maps on the terms `(s,u)` of the cochain diagrams: a fixed
value, not data. -/
def AugmentationData.faceSign (_data : AugmentationData A R) {T X : FlowTriple P}
    (_ : FaceDatum T X) (_ _ : D.X.Strata X) : ℤˣ := faceSignValue

/-- The orientation sign of the face maps on the terms of the obstruction diagrams: a fixed value,
not data. -/
def AugmentationData.obsFaceSign (_data : AugmentationData A R) {T X : FlowTriple P}
    (_ : FaceDatum T X) (_ : D.X.Strata X) : ℤˣ := obsFaceSignValue

section Face

variable {T X : FlowTriple P} (d : FaceDatum T X)

/-- Definition 7.2.4 (ii): `A(X)_{≥ u}` on `X_{≤ s}` is a subatlas of the face. -/
def faceRestrMap {s u : D.X.Strata X} (h : s ≤ u) :
    AtlasMap (closedA data X h)
      ((closedA data T (faceStratum_mono D.X d h)).restrict (Set.range (faceIdx A.index d u))
        (data.faceValid d s u h)) :=
  restrictAtlasMap (A.atlas X u) (A.atlas T (faceStratum D.X d u)) (data.valid X u)
    (data.valid T (faceStratum D.X d u)) ⟨s, h⟩
    ⟨faceStratum D.X d s, faceStratum_mono D.X d h⟩ (A.atlas X u).atlas.toPre
    (fun I => ⟨fun y => y.val, continuous_subtype_val⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ hy => hy)
    (fun I J y x hf => (foot_closed (A.atlas X u) (data.valid X u) ⟨s, h⟩ I J y x).1 hf)
    (faceIdx A.index d u) (fun x y => y.1 = D.X.toFModuleData.faceMap d x.1) (data.ident.face d u)
    (data.ident.face_isRestriction d u)
    (fun I y => by
      change ((A.atlas T (faceStratum D.X d u)).chartLevel _ (data.ident.face d u I y.val)).1 ≤
        faceStratum D.X d s
      rw [data.ident.face_level d u]
      exact faceStratum_mono D.X d y.property)
    (by
      rw [A.baseStrata_eq, A.baseStrata_eq]
      change (D.stratification X).dim s = (D.stratification T).dim (faceStratum D.X d s)
      rw [D.stratification_dim, D.stratification_dim, codim_faceStratum]
      have v := vdim_face d
      unfold FlowTriple.vdim at v
      push_cast
      omega)
    (data.faceValid d s u h)

/-- Identification and enlargement along a face. -/
def faceVirtual {s u : D.X.Strata X} (h : s ≤ u) :
    relV data X h ⟶ relV data T (faceStratum_mono D.X d h) :=
  (data.faceSign d s u : ℤ) • faceComponent (closedA data X h)
    (closedA data T (faceStratum_mono D.X d h)) (data.units X u)
    (data.units T (faceStratum D.X d u)) (Set.range (faceIdx A.index d u))
    (data.faceValid d s u h) (fun a => data.units T (faceStratum D.X d u) a.val)
    (faceRestrMap data d h) (data.faceCycle d u).val (data.faceCycle d u).closed

/-- The face map on the term `(s,u)`. -/
def faceComp {s u : D.X.Strata X} (h : s ≤ u) :
    relTerm data X h ⟶ shiftCx (-1) (relTerm data T (faceStratum_mono D.X d h)) :=
  shiftMap (faceVirtual data d h) (s.codim : ℤ) ≫
    shiftCast (-1) ((faceStratum D.X d s).codim : ℤ) (s.codim : ℤ)
      (by rw [codim_faceStratum]; push_cast; ring) _

theorem not_isTopPair_face (s u : D.X.Strata X) :
    ¬ IsTopPair (faceStratum D.X d s) (faceStratum D.X d u) := fun h => by
  have := h.1
  rw [codim_faceStratum] at this
  omega

/-- Naturality of the face maps on terms. -/
structure FaceCoherent : Prop where
  natural : ∀ {a b c e : D.X.Strata X} (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b),
    relMap data X h i l r ≫ faceComp data d i =
      faceComp data d h ≫ shiftMap (relMap data T (faceStratum_mono D.X d h)
        (faceStratum_mono D.X d i) (faceStratum_mono D.X d l) (faceStratum_mono D.X d r)) (-1)

variable {data d} (hf : FaceCoherent data d) (cohX : Coherent data X) (cohT : Coherent data T)

/-- The face map of diagrams, into the boundary diagram of `T`. -/
def faceHom : HA.DiagramHom (relDiag cohX)
    (comapDiagram (faceStratum D.X d) (faceStratum_strictMono d)
      (shiftDiagram (-1) (bdDiag cohT))) where
  app a b h := faceComp data d h ≫ eqToHom (congrArg (shiftCx (-1))
    (bdTerm_of_not data T (faceStratum_mono D.X d h) (not_isTopPair_face d a b)).symm)
  naturality {a b c e} h i l r := by
    change relMap data X h i l r ≫ faceComp data d i ≫ eqToHom _ =
      (faceComp data d h ≫ eqToHom _) ≫ shiftMap (bdMap data T (faceStratum_mono D.X d h)
        (faceStratum_mono D.X d i) (faceStratum_mono D.X d l) (faceStratum_mono D.X d r)) (-1)
    rw [bdMap, dif_neg (not_isTopPair_face d c e), shiftMap_comp, shiftMap_comp,
      shiftMap_eqToHom, shiftMap_eqToHom, ← Category.assoc, hf.natural h i l r]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- (7.3.7), through `C^•(∂T)^+`. -/
def faceMap : augRel cohX ⟶ shiftCx (-1) (augBd cohT) :=
  HA.totalMap (faceHom hf cohX cohT) ≫
    reindexTotal (faceStratum D.X d) (faceStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT)) ≫
      totalShift (-1) (bdDiag cohT)

/-- (7.3.7): `C^•(X rel ∂)^+ → C^{• + 1}(T rel ∂)^+`. -/
def facePush : augRel cohX ⟶ shiftCx (-1) (augRel cohT) :=
  faceMap hf cohX cohT ≫ shiftMap (augArrow cohT) (-1)

end Face

/-! ### Products -/

section Product

variable {T X Y : FlowTriple P} (d : ProdDatum T X Y)

/-- The product atlases `A_{≥ u₁} ⊔ A_{≥ u₂} ⊆ A_{≥ u₁ × u₂}` on the closed strata, with their
exterior products (Definition 6.3.2).  The identification is the one of Definition 7.2.4 (iii) on
the charts and is the identity on the covering groups and on the obstruction spaces.  The cycles of
the new obstruction spaces and the orientation signs are not data: see `ProductInput.cycle`,
`ProductInput.sign` and `ProductInput.obsSign`. -/
structure ProductInput where
  atlas : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u'),
    GA.Atlas (↥(closedStratum (A.atlas X u).baseStrata ⟨s, h⟩) ×
        ↥(closedStratum (A.atlas Y u').baseStrata ⟨s', h'⟩))
      (cornerIndex D A.index X u ⊕ cornerIndex D A.index Y u')
      ((A.atlas X u).baseStrata.dim ⟨s, h⟩ + (A.atlas Y u').baseStrata.dim ⟨s', h'⟩)
  isProduct : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u'),
    ProductAtlasData (closedA data X h) (closedA data Y h') (atlas h h')
  units : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u'),
    GA.UnitsAt (atlas h h').lab R
  exterior : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u'),
    RelativeExteriorProduct (closedA data X h) (closedA data Y h') (atlas h h')
      (data.units X u) (data.units Y u') (units h h')
  valid : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u'),
    GA.RestrictionValid (closedA data T (prodStratum_mono D.X d h h'))
      (Set.range (prodIdx A.index d u u'))
  ident : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u'),
    AtlasMap (atlas h h')
      ((closedA data T (prodStratum_mono D.X d h h')).restrict (Set.range (prodIdx A.index d u u'))
        (valid h h'))
  ident_idx : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') a,
    ((ident h h').idx a).val = prodIdx A.index d u u' a
  /-- The identification is the one of Definition 7.2.4 (iii) on the charts. -/
  ident_chart : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u')
      (I : Finset (cornerIndex D A.index X u)) (J : Finset (cornerIndex D A.index Y u'))
      (K : Finset ↥(Set.range (prodIdx A.index d u u')))
      (hK : ∀ a, a ∈ productIndex I J ↔ (ident h h').idx a ∈ K)
      (z : (atlas h h').charts.space (productIndex I J)),
    HEq ((ident h h').chart (productIndex I J) K hK z).val
      (data.ident.prod d u u' I J
        (((exterior h h').chart I J z).1.val, ((exterior h h').chart I J z).2.val))
  /-- The identification is the identity on the covering groups. -/
  ident_gam : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') a
      (g : (atlas h h').lab.Γ a), HEq ((ident h h').gam a g) g
  /-- The identification is the identity on the obstruction spaces. -/
  ident_obs : ∀ {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') a
      (v : (atlas h h').lab.E a), HEq ((ident h h').obs a v) v

variable {data d} in
/-- The orientation sign `(-1)^{vdim X · codim s'}` of the product on the terms `(s,u)`,
`(s',u')` of the cochain diagrams: a fixed value, not data. -/
def ProductInput.sign (_pin : ProductInput data d) {s u : D.X.Strata X} {s' u' : D.X.Strata Y}
    (_ : s ≤ u) (_ : s' ≤ u') : ℤˣ := prodSignValue X.vdim s'.codim

variable {data d} in
/-- The orientation sign of the product on the terms of the obstruction diagrams: a fixed value,
not data. -/
def ProductInput.obsSign (_pin : ProductInput data d) (_ : D.X.Strata X) (_ : D.X.Strata Y) : ℤˣ :=
  obsProdSignValue

variable {data d} in
/-- The fundamental cycle of the obstruction spaces added along a product map: the exterior
product of the fixed cycles. -/
def ProductInput.cycle (_pin : ProductInput data d) (u : D.X.Strata X) (u' : D.X.Strata Y) :
    VectorCycle R (A.atlas T (prodStratum D.X d u u')).atlas.lab
      (Finset.univ \ GA.upSet (Set.range (prodIdx A.index d u u')) Finset.univ) :=
  data.cycleOn T (prodStratum D.X d u u') _

variable {data d} (pin : ProductInput data d)

/-- The exterior product, the identification and the enlargement. -/
def prodVirtual {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    HA.tensorCx (relV data X h) (relV data Y h') ⟶ relV data T (prodStratum_mono D.X d h h') :=
  (pin.sign h h' : ℤ) • prodComponent (closedA data X h) (closedA data Y h') (pin.atlas h h')
    (data.units X u) (data.units Y u') (pin.units h h') (pin.exterior h h')
    (closedA data T (prodStratum_mono D.X d h h')) (data.units T (prodStratum D.X d u u'))
    (Set.range (prodIdx A.index d u u')) (pin.valid h h')
    (fun a => data.units T (prodStratum D.X d u u') a.val) (pin.ident h h')
    (pin.cycle u u').val (pin.cycle u u').closed

/-- The product map on the terms `(s,u)`, `(s',u')`, with the Koszul sign of the shifts. -/
def prodComp {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    HA.tensorCx (relTerm data X h) (relTerm data Y h') ⟶
      shiftCx (-1) (relTerm data T (prodStratum_mono D.X d h h')) :=
  shiftTensor (s.codim : ℤ) (s'.codim : ℤ) (relV data X h) (relV data Y h') ≫
    shiftMap (prodVirtual pin h h') ((s.codim : ℤ) + s'.codim) ≫
      shiftCast (-1) ((prodStratum D.X d s s').codim : ℤ) ((s.codim : ℤ) + s'.codim)
        (by rw [codim_prodStratum]; push_cast; ring) _

theorem not_isTopPair_prod (s u : D.X.Strata X) (s' u' : D.X.Strata Y) :
    ¬ IsTopPair (prodStratum D.X d s s') (prodStratum D.X d u u') := fun h => by
  have := h.1
  rw [codim_prodStratum] at this
  omega

/-- Naturality of the product maps on terms. -/
structure ProductCoherent : Prop where
  natural : ∀ {a b c e : D.X.Strata X} {a' b' c' e' : D.X.Strata Y} (h : a ≤ b) (i : c ≤ e)
      (l : a ≤ c) (r : e ≤ b) (h' : a' ≤ b') (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b'),
    HA.tensorMap (relMap data X h i l r) (relMap data Y h' i' l' r') ≫ prodComp pin i i' =
      prodComp pin h h' ≫ shiftMap (relMap data T (prodStratum_mono D.X d h h')
        (prodStratum_mono D.X d i i') (prodStratum_mono D.X d l l')
        (prodStratum_mono D.X d r r')) (-1)

/-- The component of the product map into the boundary diagram of `T`. -/
def prodApp {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    HA.tensorCx (relTerm data X h) (relTerm data Y h') ⟶
      shiftCx (-1) (bdTerm data T (prodStratum_mono D.X d h h')) :=
  prodComp pin h h' ≫ eqToHom (congrArg (shiftCx (-1))
    (bdTerm_of_not data T (prodStratum_mono D.X d h h') (not_isTopPair_prod s u s' u')).symm)

theorem prodApp_natural (hp : ProductCoherent pin) {a b c e : D.X.Strata X}
    {a' b' c' e' : D.X.Strata Y} (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b) (h' : a' ≤ b')
    (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b') :
    HA.tensorMap (relMap data X h i l r) (relMap data Y h' i' l' r') ≫ prodApp pin i i' =
      prodApp pin h h' ≫ shiftMap (bdMap data T (prodStratum_mono D.X d h h')
        (prodStratum_mono D.X d i i') (prodStratum_mono D.X d l l')
        (prodStratum_mono D.X d r r')) (-1) := by
  unfold prodApp
  rw [bdMap, dif_neg (not_isTopPair_prod c e c' e'), shiftMap_comp, shiftMap_comp,
    shiftMap_eqToHom, shiftMap_eqToHom, ← Category.assoc, hp.natural h i l r h' i' l' r']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable {pin} (hp : ProductCoherent pin) (cohX : Coherent data X) (cohY : Coherent data Y)
  (cohT : Coherent data T)

/-- The product map of diagrams, into the boundary diagram of `T`. -/
def prodHom : HA.DiagramHom ((relDiag cohX).tensor (relDiag cohY))
    (comapDiagram (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
      (prodStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT))) :=
  tensorDiagramHom _ _ _ (fun _ _ h => prodApp pin h.1 h.2)
    (fun _ _ _ _ h i l r => prodApp_natural pin hp h.1 i.1 l.1 r.1 h.2 i.2 l.2 r.2)

/-- (7.3.6), through `C^•(∂T)^+`.  `hez` is the compatibility of the Eilenberg–Zilber maps with
the two diagrams (Appendix A.7). -/
def prodMap (hez : HA.EZCommutes (relDiag cohX) (relDiag cohY)) :
    HA.tensorCx (augRel cohX) (augRel cohY) ⟶ shiftCx (-1) (augBd cohT) :=
  HA.ezArrow hez ≫ HA.totalMap (prodHom hp cohX cohY cohT) ≫
    reindexTotal (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
      (prodStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT)) ≫
      totalShift (-1) (bdDiag cohT)

/-- (7.3.6): `C^•(X rel ∂)^+ ⊗ C^•(Y rel ∂)^+ → C^{• + 1}(T rel ∂)^+`. -/
def prodPush (hez : HA.EZCommutes (relDiag cohX) (relDiag cohY)) :
    HA.tensorCx (augRel cohX) (augRel cohY) ⟶ shiftCx (-1) (augRel cohT) :=
  prodMap hp cohX cohY cohT hez ≫ shiftMap (augArrow cohT) (-1)

end Product

end ImplicitAtlas.Full.FA.AugmentedFlow
end
