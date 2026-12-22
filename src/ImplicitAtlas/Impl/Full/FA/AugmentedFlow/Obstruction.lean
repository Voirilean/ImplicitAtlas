/-
FA04 support: the augmented obstruction space chains (Definition 7.3.3) and the map `s_*`
(7.3.10).

Pardon, arXiv:1309.2370v6, Definition 7.3.3: `C_•(E;A)^+` is the homotopy colimit of
`C_•(E;A_{≥ u})` over `s ≼ u`, the maps being multiplication by the fixed cycles of the
obstruction spaces which are added.  `s_*` is induced by (4.2.12) on the terms.  Both carry
face and product maps of degree zero; the compatibility of `s_*` with them is stated as a
predicate.  The orientation signs of these maps are part of the data.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Specs.Full.VA.GlobalObstructionPush
import ImplicitAtlas.Impl.Full.VA.VirtualTotal.Product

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

/-! ### Labels of the factors of a product -/

attribute [local instance] IndexLabel.group IndexLabel.normed IndexLabel.normedSpace in
/-- An isomorphism of finite sets of labels from equalities of the labels `(Γ_a, E_a, ρ_a)`. -/
def finIsoOfLabels {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {K : Finset κ} (idx : I ≃ K)
    (h : ∀ a : I, labelAt L a.val = labelAt M (idx a).val) : FinIso L I M K where
  idx := idx
  gam a := Classical.choose (indexLabel_iso (h a))
  obs a := Classical.choose (Classical.choose_spec (indexLabel_iso (h a)))
  obs_act a g v :=
    (Classical.choose_spec (Classical.choose_spec (indexLabel_iso (h a)))).2.2 g v

def univInlEquiv (ι κ : Type) [Fintype ι] [Fintype (Set.range (Sum.inl : ι → ι ⊕ κ))] :
    ↥(Finset.univ : Finset ι) ≃
      ↥(Finset.univ : Finset (Set.range (Sum.inl : ι → ι ⊕ κ))) :=
  (Equiv.subtypeUnivEquiv fun a => Finset.mem_univ a).trans
    ((Equiv.ofInjective Sum.inl Sum.inl_injective).trans
      (Equiv.subtypeUnivEquiv fun a => Finset.mem_univ a).symm)

def univInrEquiv (ι κ : Type) [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    [Fintype (Set.range (Sum.inl : ι → ι ⊕ κ))] :
    ↥(Finset.univ : Finset κ) ≃
      ↥(Finset.univ \ GA.upSet (Set.range (Sum.inl : ι → ι ⊕ κ)) Finset.univ) :=
  Equiv.ofBijective
    (fun b => ⟨Sum.inr b.val, by
      rw [Finset.mem_sdiff, GA.mem_upSet]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨⟨a, ha⟩, _⟩
      exact Sum.inl_ne_inr ha⟩)
    ⟨fun b c e => Subtype.ext (Sum.inr_injective (congrArg Subtype.val e)), fun c => by
      obtain ⟨c, hc⟩ := c
      cases c with
      | inl a =>
        have m : (Sum.inl a : ι ⊕ κ) ∈
            GA.upSet (Set.range (Sum.inl : ι → ι ⊕ κ)) Finset.univ :=
          GA.mem_upSet.2 ⟨⟨a, rfl⟩, Finset.mem_univ _⟩
        exact absurd m (Finset.mem_sdiff.1 hc).2
      | inr b => exact ⟨⟨b, Finset.mem_univ _⟩, rfl⟩⟩

/-! ### The augmented obstruction chains -/

section Obs

variable (t : FlowTriple P)

/-- `C_{-•}(E; A_{≥ u}) → C_{-•}(E; A_{≥ u'})` for `u' ≼ u`: multiplication by the fixed cycle of
`E_{A_{≥ u'} ∖ A_{≥ u}}`. -/
def obsMap {u' u : D.X.Strata t} (h : u' ≤ u) :
    vectorMinus R (A.atlas t u).atlas.lab Finset.univ ⟶
      vectorMinus R (A.atlas t u').atlas.lab Finset.univ :=
  vectorTransport ((restrMap data t (le_refl u') h).toLabelIso.fin Finset.univ Finset.univ
      (fun _ => by simp)) R ≫
    tensorCycle _ _ (data.restrCycle t u' u h).val (data.restrCycle t u' u h).closed ≫
    vectorProduct R (A.atlas t u').atlas.lab (Set.range (restrIdx A.index h))

/-- The laws of the maps of Definition 7.3.3. -/
structure ObsCoherent : Prop where
  obs_self : ∀ (u : D.X.Strata t), obsMap data t (le_refl u) = 𝟙 _
  obs_trans : ∀ {u'' u' u : D.X.Strata t} (h' : u'' ≤ u') (h : u' ≤ u),
    obsMap data t h ≫ obsMap data t h' = obsMap data t (h'.trans h)

variable {data t} (oc : ObsCoherent data t)

/-- The diagram of Definition 7.3.3. -/
def obsDiag : HA.Diagram R (D.X.Strata t) where
  obj _ b _ := vectorMinus R (A.atlas t b).atlas.lab Finset.univ
  map _ _ _ r := obsMap data t r
  map_id {_ b} _ := oc.obs_self b
  map_comp _ _ _ _ r _ r' := oc.obs_trans r' r

/-- `C_{-•}(E;A)^+`, Definition 7.3.3. -/
abbrev augObs : HA.ComplexOf R := HA.totalDiagram (obsDiag oc)

end Obs

/-! ### `s_*` -/

section Push

variable (t : FlowTriple P)

/-- The shift by `vdim - codim s` is the translation by the dimension of the closed stratum. -/
def translateShift (C : HA.ComplexOf R) (a b c : ℤ) (h : c = a - b) :
    shiftCx (-a) (shiftCx b C) ⟶ Offset.translate c C where
  f q := (C.XIsoOfEq (show q - -a - b = c + q by omega)).hom
  comm' i j _ := by
    change (C.XIsoOfEq _).hom ≫ C.d (c + i) (c + j) =
      C.d (i - -a - b) (j - -a - b) ≫ (C.XIsoOfEq _).hom
    rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- (4.2.12) on the term `(s,u)`. -/
def pushApp {s u : D.X.Strata t} (h : s ≤ u) :
    shiftCx (-t.vdim) (relTerm data t h) ⟶
      vectorMinus R (A.atlas t u).atlas.lab Finset.univ :=
  translateShift (relV data t h) t.vdim (s.codim : ℤ) ((A.atlas t u).baseStrata.dim ⟨s, h⟩)
      (by rw [A.baseStrata_eq]; exact D.stratification_dim t s) ≫
    Full.VA.virtualPush (closedA data t h) R (data.units t u)

/-- Naturality of (4.2.12) on terms. -/
structure PushCoherent : Prop where
  natural : ∀ {a b c e : D.X.Strata t} (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b),
    shiftMap (relMap data t h i l r) (-t.vdim) ≫ pushApp data t i =
      pushApp data t h ≫ obsMap data t r

variable {data t} (pc : PushCoherent data t) (coh : Coherent data t) (oc : ObsCoherent data t)

def pushHomDiag : HA.DiagramHom (shiftDiagram (-t.vdim) (relDiag coh)) (obsDiag oc) where
  app _ _ h := pushApp data t h
  naturality h i l r := pc.natural h i l r

/-- (7.3.10): `s_* : C^{vdim + •}_vir(X rel ∂)^+ → C_{-•}(E;A)^+`. -/
def sStar : shiftCx (-t.vdim) (augRel coh) ⟶ augObs oc :=
  totalUnshift (-t.vdim) (relDiag coh) ≫ HA.totalMap (pushHomDiag pc coh oc)

end Push

/-! ### Faces -/

section ObsFace

variable {T X : FlowTriple P} (d : FaceDatum T X)

/-- The face map on `C_{-•}(E; A_{≥ u})`. -/
def obsFaceApp (u : D.X.Strata X) :
    vectorMinus R (A.atlas X u).atlas.lab Finset.univ ⟶
      vectorMinus R (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ :=
  (data.obsFaceSign d u : ℤ) •
    (vectorTransport ((faceRestrMap data d (le_refl u)).toLabelIso.fin Finset.univ Finset.univ
        (fun _ => by simp)) R ≫
      tensorCycle _ _ (data.faceCycle d u).val (data.faceCycle d u).closed ≫
      vectorProduct R (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Set.range (faceIdx A.index d u)))

structure ObsFaceCoherent : Prop where
  natural : ∀ {c b : D.X.Strata X} (h : c ≤ b),
    obsMap data X h ≫ obsFaceApp data d c =
      obsFaceApp data d b ≫ obsMap data T (faceStratum_mono D.X d h)

variable {data d} (hf : ObsFaceCoherent data d) (ocX : ObsCoherent data X)
  (ocT : ObsCoherent data T)

def obsFaceHom : HA.DiagramHom (obsDiag ocX)
    (comapDiagram (faceStratum D.X d) (faceStratum_strictMono d) (obsDiag ocT)) where
  app _ b _ := obsFaceApp data d b
  naturality _ _ _ r := hf.natural r

/-- The face map `C_{-•}(E;A_X)^+ → C_{-•}(E;A_T)^+`. -/
def obsFace : augObs ocX ⟶ augObs ocT :=
  HA.totalMap (obsFaceHom hf ocX ocT) ≫
    reindexTotal (faceStratum D.X d) (faceStratum_strictMono d) (obsDiag ocT)

/-- `s_*` commutes with the face maps. -/
def SStarFace {cohX : Coherent data X} {cohT : Coherent data T} (fc : FaceCoherent data d)
    (pX : PushCoherent data X) (pT : PushCoherent data T) : Prop :=
  sStar pX cohX ocX ≫ obsFace hf ocX ocT =
    shiftMap (facePush fc cohX cohT) (-X.vdim) ≫
      unshiftCast (-X.vdim) (-1) (-T.vdim) (by rw [vdim_face d]; ring) _ ≫ sStar pT cohT ocT

end ObsFace

/-! ### Products -/

section ObsProduct

variable {T X Y : FlowTriple P} {d : ProdDatum T X Y} (pin : ProductInput data d)

theorem vdim_prod (d : ProdDatum T X Y) : T.vdim = X.vdim + Y.vdim + 1 := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  unfold FlowTriple.vdim
  rw [grade_total (T.left_p_total k q hl), grade_total (T.left_q_total k q hl),
    grade_total (T.right_p_total k q hr), grade_total (T.right_q_total k q hr),
    FlowTriple.left_n, FlowTriple.right_n]
  have := k.isLt
  omega

/-- The product `C_{-•}(E;A_{≥ u}) ⊗ C_{-•}(E;A_{≥ u'}) → C_{-•}(E;A_{≥ u × u'})`: the cross
product in the product atlas, the identification, and multiplication by the new cycle. -/
def obsProdApp (u : D.X.Strata X) (u' : D.X.Strata Y) :
    HA.tensorCx (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
        (vectorMinus R (A.atlas Y u').atlas.lab Finset.univ) ⟶
      vectorMinus R (A.atlas T (prodStratum D.X d u u')).atlas.lab Finset.univ :=
  (pin.obsSign u u' : ℤ) • (HA.tensorMap
      (vectorTransport (finIsoOfLabels
        (M := (pin.atlas (le_refl u) (le_refl u')).lab.restrict (Set.range Sum.inl))
        (univInlEquiv _ _) (fun a => by
          rw [show (pin.atlas (le_refl u) (le_refl u')).lab = _ from
            (pin.isProduct (le_refl u) (le_refl u')).1]
          rfl)) R)
      (vectorTransport (finIsoOfLabels (M := (pin.atlas (le_refl u) (le_refl u')).lab)
        (univInrEquiv _ _) (fun b => by
          rw [show (pin.atlas (le_refl u) (le_refl u')).lab = _ from
            (pin.isProduct (le_refl u) (le_refl u')).1]
          rfl)) R) ≫
    vectorProduct R (pin.atlas (le_refl u) (le_refl u')).lab (Set.range Sum.inl) ≫
    vectorTransport ((pin.ident (le_refl u) (le_refl u')).toLabelIso.fin Finset.univ Finset.univ
      (fun _ => by simp)) R ≫
    tensorCycle _ _ (pin.cycle u u').val (pin.cycle u u').closed ≫
    vectorProduct R (A.atlas T (prodStratum D.X d u u')).atlas.lab
      (Set.range (prodIdx A.index d u u')))

structure ObsProdCoherent : Prop where
  natural : ∀ {c b : D.X.Strata X} {c' b' : D.X.Strata Y} (h : c ≤ b) (h' : c' ≤ b'),
    HA.tensorMap (obsMap data X h) (obsMap data Y h') ≫ obsProdApp data pin c c' =
      obsProdApp data pin b b' ≫ obsMap data T (prodStratum_mono D.X d h h')

variable {data pin} (hp : ObsProdCoherent data pin) (ocX : ObsCoherent data X)
  (ocY : ObsCoherent data Y) (ocT : ObsCoherent data T)

def obsProdHom : HA.DiagramHom ((obsDiag ocX).tensor (obsDiag ocY))
    (comapDiagram (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
      (prodStratum_strictMono d) (obsDiag ocT)) :=
  tensorDiagramHom _ _ _ (fun _ b _ => obsProdApp data pin b.1 b.2)
    (fun _ _ _ _ _ _ _ r => hp.natural r.1 r.2)

/-- The product map `C_{-•}(E;A_X)^+ ⊗ C_{-•}(E;A_Y)^+ → C_{-•}(E;A_T)^+`. -/
def obsProd (hez : HA.EZCommutes (obsDiag ocX) (obsDiag ocY)) :
    HA.tensorCx (augObs ocX) (augObs ocY) ⟶ augObs ocT :=
  HA.ezArrow hez ≫ HA.totalMap (obsProdHom hp ocX ocY ocT) ≫
    reindexTotal (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
      (prodStratum_strictMono d) (obsDiag ocT)

/-- `s_*` commutes with the product maps. -/
def SStarProd {cohX : Coherent data X} {cohY : Coherent data Y} {cohT : Coherent data T}
    (pc : ProductCoherent pin) (pX : PushCoherent data X) (pY : PushCoherent data Y)
    (pT : PushCoherent data T) (hez : HA.EZCommutes (relDiag cohX) (relDiag cohY))
    (hez' : HA.EZCommutes (obsDiag ocX) (obsDiag ocY)) : Prop :=
  HA.tensorMap (sStar pX cohX ocX) (sStar pY cohY ocY) ≫ obsProd hp ocX ocY ocT hez' =
    shiftTensor (-X.vdim) (-Y.vdim) (augRel cohX) (augRel cohY) ≫
      shiftMap (prodPush pc cohX cohY cohT hez) (-X.vdim + -Y.vdim) ≫
        unshiftCast (-X.vdim + -Y.vdim) (-1) (-T.vdim) (by rw [vdim_prod d]; ring) _ ≫
          sStar pT cohT ocT

end ObsProduct

end ImplicitAtlas.Full.FA.AugmentedFlow
end
