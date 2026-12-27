import Mathlib
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Retr
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.ObsBounded
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodTwoOfThree
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning

/-!
# The obstruction-complex side of the augmented fundamental cycle

The fundamental class `fc t` of the augmented obstruction complex, its compatibility with the
products, the faces and the group action modulo boundaries, and the homotopy retraction of the
obstruction complex onto the line spanned by `fc t`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct DirectSum

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.RegularMatrixCoefficient

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! ## Transport along an isomorphism of complexes -/

section Transfer

variable {R : Type} [CommRing R] {K L : HA.ComplexOf R}

theorem iso_hom_inv_apply (e : K ≅ L) (i : ℤ) (x : K.X i) :
    (e.inv.f i).hom ((e.hom.f i).hom x) = x :=
  congrArg (fun m : K ⟶ K => (m.f i).hom x) e.hom_inv_id

theorem iso_inv_hom_apply (e : K ≅ L) (i : ℤ) (x : L.X i) :
    (e.hom.f i).hom ((e.inv.f i).hom x) = x :=
  congrArg (fun m : L ⟶ L => (m.f i).hom x) e.inv_hom_id

theorem transfer_boundary (e : K ≅ L) (a b : K.X 0) (y : L.X (-1))
    (h : (e.hom.f 0).hom a - (e.hom.f 0).hom b = (L.d (-1) 0).hom y) :
    ∃ y' : K.X (-1), a - b = (K.d (-1) 0).hom y' := by
  refine ⟨(e.inv.f (-1)).hom y, ?_⟩
  rw [comm_apply e.inv (-1) 0, ← h, map_sub, iso_hom_inv_apply, iso_hom_inv_apply]

end Transfer

/-! ## Vertex inclusions, reindexing and the Eilenberg–Zilber map -/

section Vertex

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
  [Fintype T]

theorem vertexIncl_reindex (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (s : S) :
    HA.vertexIncl (comapDiagram φ hφ G) s ≫ reindexTotal φ hφ G = HA.vertexIncl G (φ s) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show reindexSum φ hφ G q (HA.flagSumIn (comapDiagram φ hφ G) 0 q
      (HA.flagIn (comapDiagram φ hφ G) 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag s)
        (HA.castX (HA.flagValue (comapDiagram φ hφ G) (HA.vertexFlag s))
          (by simp : q = q + ((0 : ℕ) : ℤ)) x))) = _
  rw [reindexSum_in, reindexColumn_in]
  rfl

theorem vert_map (φ : S → T) (hφ : StrictMono φ) {F0 : HA.Diagram R S} {G : HA.Diagram R T}
    (u : HA.DiagramHom F0 (comapDiagram φ hφ G)) (s : S) (x : (F0.obj s s le_rfl).X 0) :
    ((HA.totalMap u ≫ reindexTotal φ hφ G).f 0).hom (((HA.vertexIncl F0 s).f 0).hom x) =
      ((HA.vertexIncl G (φ s)).f 0).hom (((u.app s s le_rfl).f 0).hom x) := by
  have h : HA.vertexIncl F0 s ≫ HA.totalMap u ≫ reindexTotal φ hφ G =
      u.app s s le_rfl ≫ HA.vertexIncl G (φ s) := by
    rw [← Category.assoc, AugmentedFlow.vertexIncl_totalMap, Category.assoc]
    exact congrArg (fun m => u.app s s le_rfl ≫ m) (vertexIncl_reindex φ hφ G s)
  exact congrArg (fun m => (m.f 0).hom x) h

/-- The only lattice path in `Δ⁰ × Δ⁰`. -/
def path00 : HA.LatticePath 0 0 where
  pos := fun _ => (0, 0)
  start := rfl
  stop := rfl
  step := fun k => Fin.elim0 k

instance : Subsingleton (HA.LatticePath 0 0) :=
  ⟨fun a b => by
    have h : a.pos = b.pos := funext fun k =>
      Prod.ext (@Subsingleton.elim (Fin 1) _ _ _) (@Subsingleton.elim (Fin 1) _ _ _)
    cases a
    cases b
    simp only at h
    subst h
    rfl⟩

theorem ezMap_vertex (F : HA.Diagram R S) (G : HA.Diagram R T) (u : S) (v : T)
    (x : (F.obj u u le_rfl).X 0) (y : (G.obj v v le_rfl).X 0) :
    HA.ezMap F G 0 (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) 0 0 0 (add_zero 0)
        (((HA.vertexIncl F u).f 0).hom x ⊗ₜ[R] ((HA.vertexIncl G v).f 0).hom y)) =
      ((HA.vertexIncl (F.tensor G) (u, v)).f 0).hom
        (HA.tensorIn (F.obj u u le_rfl) (G.obj v v le_rfl) 0 0 0 (add_zero 0) (x ⊗ₜ[R] y)) := by
  have hbi : HA.ezMap F G 0 (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) 0 0 0 (add_zero 0)
        (((HA.vertexIncl F u).f 0).hom x ⊗ₜ[R] ((HA.vertexIncl G v).f 0).hom y)) =
      HA.ezBilin F G 0 0 0 (add_zero 0) (((HA.vertexIncl F u).f 0).hom x)
        (((HA.vertexIncl G v).f 0).hom y) := by
    unfold HA.ezMap HA.tensorIn
    rw [DirectSum.toModule_lof]
    exact TensorProduct.lift.tmul _ _
  rw [hbi]
  have hcol : HA.ezBilin F G 0 0 0 (add_zero 0) (((HA.vertexIncl F u).f 0).hom x)
        (((HA.vertexIncl G v).f 0).hom y) =
      HA.flagSumIn (F.tensor G) 0 0
        (HA.ezColumn F G 0 0 0 (add_zero 0) 0 0
          (HA.flagIn F 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag u) x)
          (HA.flagIn G 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag v) y)) := by
    show HA.ezBilin F G 0 0 0 (add_zero 0)
        (HA.flagSumIn F 0 0 (HA.flagIn F 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag u) x))
        (HA.flagSumIn G 0 0 (HA.flagIn G 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag v) y)) = _
    unfold HA.ezBilin HA.flagSumIn
    rw [ImplicitAtlas.Full.XP.EZ.biDirectSum_lof]
    rfl
  rw [hcol]
  have hterm : HA.ezColumn F G 0 0 0 (add_zero 0) 0 0
        (HA.flagIn F 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag u) x)
        (HA.flagIn G 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag v) y) =
      HA.ezTerm F G 0 0 0 (add_zero 0) (HA.vertexFlag u) (HA.vertexFlag v) (x ⊗ₜ[R] y) := by
    unfold HA.ezColumn HA.flagIn
    rw [ImplicitAtlas.Full.XP.EZ.biDirectSum_lof]
    rfl
  rw [hterm]
  unfold HA.ezTerm
  rw [LinearMap.sum_apply, Fintype.sum_subsingleton _ path00, LinearMap.smul_apply]
  have hsign : HA.exchangeSign R (HA.parityOf (0 : ℤ)) (HA.parityOf ((0 : ℕ) : ℤ)) *
      (-1 : R) ^ path00.invCount = 1 := by
    have h1 : path00.invCount = 0 := rfl
    have h2 : HA.parityOf (0 : ℤ) = 0 := rfl
    rw [h1, h2, pow_zero, mul_one]
    unfold HA.exchangeSign
    rw [if_neg]
    rintro ⟨h, -⟩
    exact absurd h (by decide)
  rw [hsign, one_smul, LinearMap.comp_apply, LinearMap.comp_apply]
  have hemb : ∀ z, ((path00.embed F G (HA.vertexFlag u) (HA.vertexFlag v)).f
      (0 + ((0 + 0 : ℕ) : ℤ))).hom z = z := by
    intro z
    have h := (F.tensor G).map_id (a := (u, v)) (b := (u, v)) le_rfl
    exact congrArg (fun m => (m.f (0 + ((0 + 0 : ℕ) : ℤ))).hom z) h
  erw [hemb]
  rfl

end Vertex

/-! ## Fundamental cycles -/

section Cycles

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]

theorem fund_unique (L : GA.Labels.{0, 0} ι) (I : Finset ι) (hu : GA.UnitsAt L R)
    (x z : (vectorMinus R L I).X 0) (hx : IsFundCycle L I x) (hz : IsFundCycle L I z) :
    ∃ u : (vectorMinus R L I).X (-1), z - x = ((vectorMinus R L I).d (-1) 0).hom u := by
  obtain ⟨c, hc, hf⟩ := hx
  obtain ⟨c', hc', hf'⟩ := hz
  have hvc := Impl.Full.XP.Completion.UniversalFunctional.vectorClass R ι L I
  obtain ⟨hex, _, _⟩ := hvc hu
  have heq := hex.unique hf hf'
  set K := vectorChains R L I with hK
  set e := chainIndex (GA.dimE L I : ℤ) with he
  have hk : e.f (GA.dimE L I) = 0 := hkd L I
  have lift : ∀ (c : K.cycles (GA.dimE L I)) (x : (vectorMinus R L I).X 0),
      (K.iCycles (GA.dimE L I)).hom c = (K.extendXIso e hk).hom.hom x →
      ∃ cx : (vectorMinus R L I).cycles 0, ((vectorMinus R L I).iCycles 0).hom cx = x ∧
        (K.extendHomologyIso e hk).hom.hom (((vectorMinus R L I).homologyπ 0).hom cx) =
          (K.homologyπ (GA.dimE L I)).hom c := by
    intro c x hc
    let cx : (vectorMinus R L I).cycles 0 := (K.extendCyclesIso e hk).inv.hom c
    refine ⟨cx, ?_, ?_⟩
    · have h1 := congrArg (fun m => m.hom c) (HomologicalComplex.extendCyclesIso_inv_iCycles K e hk)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      refine h1.trans ?_
      rw [hc]
      exact congrArg (fun m => m.hom x) (K.extendXIso e hk).hom_inv_id
    · have h1 := congrArg (fun m => m.hom cx)
        (HomologicalComplex.homologyπ_extendHomologyIso_hom K e hk)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      refine h1.trans ?_
      exact congrArg (fun z => (K.homologyπ (GA.dimE L I)).hom z)
        (congrArg (fun m => m.hom c) (K.extendCyclesIso e hk).inv_hom_id)
  obtain ⟨cx, hcx, hφx⟩ := lift c x hc
  obtain ⟨cz, hcz, hφz⟩ := lift c' z hc'
  have hcls : ((vectorMinus R L I).homologyπ 0).hom cx =
      ((vectorMinus R L I).homologyπ 0).hom cz := by
    have h := hφx.trans (heq.trans hφz.symm)
    have h' := congrArg (fun w => (K.extendHomologyIso e hk).inv.hom w) h
    have hinv : ∀ w, (K.extendHomologyIso e hk).inv.hom
        ((K.extendHomologyIso e hk).hom.hom w) = w := fun w =>
      congrArg (fun m => m.hom w) (K.extendHomologyIso e hk).hom_inv_id
    rw [← hinv (((vectorMinus R L I).homologyπ 0).hom cx),
      ← hinv (((vectorMinus R L I).homologyπ 0).hom cz)]
    exact h'
  have h0 : ((vectorMinus R L I).homologyπ 0).hom (cz - cx) = 0 := by
    rw [map_sub, hcls, sub_self]
  obtain ⟨u, hu'⟩ := boundary_of_class_zero _ _ h0
  refine ⟨u, ?_⟩
  rw [hu', map_sub, hcx, hcz]

end Cycles

section Strata

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

theorem isFundCycle_obsMap {t : FlowTriple P} {u' u : D.X.Strata t} (h : u' ≤ u)
    (x : (vectorMinus R (A.atlas t u).atlas.lab Finset.univ).X 0)
    (hx : IsFundCycle (A.atlas t u).atlas.lab Finset.univ x) :
    IsFundCycle (A.atlas t u').atlas.lab Finset.univ (((obsMap data t h).f 0).hom x) := by
  let ψ := (restrMap data t (le_refl u') h).toLabelIso.fin Finset.univ Finset.univ
    (fun _ => by simp)
  exact isFundCycle_product (A.atlas t u').atlas.lab (Set.range (restrIdx A.index h))
    (data.units t u') _ (isFundCycle_transport ψ x hx)
    (data.restrCycle t u' u h).val (isFundCycle_of_vectorCycle _ _ (data.restrCycle t u' u h))

/-- Any fundamental cycle at any stratum gives the same class in the augmented obstruction
complex. -/
theorem vert_fund {t : FlowTriple P} (oc : ObsCoherent data t) (top : D.X.Strata t)
    (htop : ∀ a, a ≤ top) (etop : (vectorMinus R (A.atlas t top).atlas.lab Finset.univ).X 0)
    (hetop : IsFundCycle (A.atlas t top).atlas.lab Finset.univ etop) (s : D.X.Strata t)
    (z : (vectorMinus R (A.atlas t s).atlas.lab Finset.univ).X 0)
    (hz : IsFundCycle (A.atlas t s).atlas.lab Finset.univ z) :
    ∃ y : (augObs oc).X (-1),
      ((HA.vertexIncl (obsDiag oc) s).f 0).hom z -
        ((HA.vertexIncl (obsDiag oc) top).f 0).hom etop = ((augObs oc).d (-1) 0).hom y := by
  have same : ∀ (s : D.X.Strata t) (z1 z2 : (vectorMinus R (A.atlas t s).atlas.lab Finset.univ).X 0),
      IsFundCycle (A.atlas t s).atlas.lab Finset.univ z1 →
      IsFundCycle (A.atlas t s).atlas.lab Finset.univ z2 →
      ∃ y : (augObs oc).X (-1),
        ((HA.vertexIncl (obsDiag oc) s).f 0).hom z2 -
          ((HA.vertexIncl (obsDiag oc) s).f 0).hom z1 = ((augObs oc).d (-1) 0).hom y := by
    intro s z1 z2 h1 h2
    obtain ⟨u, hu⟩ := fund_unique _ _ (data.units t s) z1 z2 h1 h2
    refine ⟨((HA.vertexIncl (obsDiag oc) s).f (-1)).hom u, ?_⟩
    have e1 := congrArg ((HA.vertexIncl (obsDiag oc) s).f 0).hom hu
    rw [map_sub] at e1
    exact e1.trans (comm_apply (HA.vertexIncl (obsDiag oc) s) (-1) 0 u).symm
  by_cases hs : s = top
  · subst hs
    exact same s etop z hetop hz
  have hlt : s < top := lt_of_le_of_ne (htop s) hs
  obtain ⟨cx, hcx, _⟩ := fund_class _ _ (data.units t top) etop hetop
  have e := ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodTwoOfThree.vertex_edge_gen
    (R := R) (D := obsDiag oc) s top hlt 0
    ((((obsDiag oc).obj s top hlt.le).homologyπ 0).hom cx)
  rw [homologyMap_class, homologyMap_class, homologyMap_class, homologyMap_class] at e
  have h0 := sub_eq_zero.mpr e
  rw [← map_sub] at h0
  obtain ⟨y, hy⟩ := boundary_of_class_zero _ _ h0
  rw [map_sub, iCycles_cyclesMap, iCycles_cyclesMap, iCycles_cyclesMap,
    iCycles_cyclesMap] at hy
  have hcx' : (((obsDiag oc).obj s top hlt.le).iCycles 0).hom cx = etop := hcx
  have hid : (((obsDiag oc).map hlt.le le_rfl hlt.le le_rfl).f 0).hom etop = etop := by
    change ((obsMap data t (le_refl top)).f 0).hom etop = etop
    rw [oc.obs_self top]
    rfl
  have hob : (((obsDiag oc).map hlt.le le_rfl le_rfl hlt.le).f 0).hom etop =
      ((obsMap data t hlt.le).f 0).hom etop := rfl
  have hy' : ((augObs oc).d (-1) 0).hom y =
      ((HA.vertexIncl (obsDiag oc) top).f 0).hom etop -
        ((HA.vertexIncl (obsDiag oc) s).f 0).hom (((obsMap data t hlt.le).f 0).hom etop) := by
    rw [hcx', hid, hob] at hy
    exact hy
  obtain ⟨y1, hy1⟩ := same s _ z (isFundCycle_obsMap (data := data) hlt.le etop hetop) hz
  refine ⟨y1 - y, ?_⟩
  rw [map_sub, ← hy1, hy']
  abel

theorem isFundCycle_obsFace {T X : FlowTriple P} (d : FaceDatum T X) (u : D.X.Strata X)
    (x : (vectorMinus R (A.atlas X u).atlas.lab Finset.univ).X 0)
    (hx : IsFundCycle (A.atlas X u).atlas.lab Finset.univ x) :
    IsFundCycle (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ
      (((obsFaceApp data d u).f 0).hom x) := by
  unfold obsFaceApp
  rw [show (data.obsFaceSign d u : ℤ) = 1 from rfl, one_zsmul]
  let ψ := (faceRestrMap data d (le_refl u)).toLabelIso.fin Finset.univ Finset.univ
    (fun _ => by simp)
  exact isFundCycle_product (A.atlas T (faceStratum D.X d u)).atlas.lab
    (Set.range (faceIdx A.index d u)) (data.units T _) _ (isFundCycle_transport ψ x hx)
    (data.faceCycle d u).val (isFundCycle_of_vectorCycle _ _ (data.faceCycle d u))

theorem isFundCycle_obsProd {T X Y : FlowTriple P} {d : ProdDatum T X Y}
    (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y)
    (x : (vectorMinus R (A.atlas X u).atlas.lab Finset.univ).X 0)
    (hx : IsFundCycle (A.atlas X u).atlas.lab Finset.univ x)
    (y : (vectorMinus R (A.atlas Y v).atlas.lab Finset.univ).X 0)
    (hy : IsFundCycle (A.atlas Y v).atlas.lab Finset.univ y) :
    IsFundCycle (A.atlas T (prodStratum D.X d u v)).atlas.lab Finset.univ
      (((obsProdApp data pin u v).f 0).hom
        (HA.tensorIn (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
          (vectorMinus R (A.atlas Y v).atlas.lab Finset.univ) 0 0 0 (add_zero 0)
          (x ⊗ₜ[R] y))) := by
  have hu : GA.UnitsAt (pin.atlas (le_refl u) (le_refl v)).lab R := by
    rw [ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.prod_lab pin u v]
    exact unitsAt_productLabels.mpr ⟨data.units X u, data.units Y v⟩
  have h1 : IsFundCycle (pin.atlas (le_refl u) (le_refl v)).lab Finset.univ
      (((ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.prodQ pin u v).f 0).hom
        (HA.tensorIn (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
          (vectorMinus R (A.atlas Y v).atlas.lab Finset.univ) 0 0 0 (add_zero 0)
          (x ⊗ₜ[R] y))) := by
    unfold ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.prodQ
    change IsFundCycle _ _ (((vectorProduct R (pin.atlas (le_refl u) (le_refl v)).lab
        (Set.range Sum.inl)).f 0).hom
      (HA.tensorMapAux
        (vectorTransport (ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.chiL pin u v) R)
        (vectorTransport (ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.chiR pin u v) R) 0
        (HA.tensorIn _ _ 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))))
    rw [HA.tensorMapAux_in]
    exact isFundCycle_product _ _ hu _
      (isFundCycle_transport (ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.chiL pin u v) x hx) _
      (isFundCycle_transport (ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.chiR pin u v) y hy)
  rw [ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.obsProdApp_eq]
  let ψ := (pin.ident (le_refl u) (le_refl v)).toLabelIso.fin Finset.univ Finset.univ
    (fun _ => by simp)
  exact isFundCycle_product (A.atlas T (prodStratum D.X d u v)).atlas.lab
    (Set.range (prodIdx A.index d u v)) (data.units T _) _ (isFundCycle_transport ψ _ h1)
    (pin.cycle u v).val (isFundCycle_of_vectorCycle _ _ (pin.cycle u v))

theorem obsProd_vertex {T X Y : FlowTriple P} {d : ProdDatum T X Y} {pin : ProductInput data d}
    (hp : ObsProdCoherent data pin) (ocX : ObsCoherent data X) (ocY : ObsCoherent data Y)
    (ocT : ObsCoherent data T) (hez : HA.EZCommutes (obsDiag ocX) (obsDiag ocY))
    (u : D.X.Strata X) (v : D.X.Strata Y)
    (x : (vectorMinus R (A.atlas X u).atlas.lab Finset.univ).X 0)
    (y : (vectorMinus R (A.atlas Y v).atlas.lab Finset.univ).X 0) :
    ((obsProd hp ocX ocY ocT hez).f 0).hom
        (HA.tensorIn (augObs ocX) (augObs ocY) 0 0 0 (add_zero 0)
          (((HA.vertexIncl (obsDiag ocX) u).f 0).hom x ⊗ₜ[R]
            ((HA.vertexIncl (obsDiag ocY) v).f 0).hom y)) =
      ((HA.vertexIncl (obsDiag ocT) (prodStratum D.X d u v)).f 0).hom
        (((obsProdApp data pin u v).f 0).hom
          (HA.tensorIn (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
            (vectorMinus R (A.atlas Y v).atlas.lab Finset.univ) 0 0 0 (add_zero 0)
            (x ⊗ₜ[R] y))) := by
  change ((HA.totalMap (obsProdHom hp ocX ocY ocT) ≫
      reindexTotal (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
        (prodStratum_strictMono d) (obsDiag ocT)).f 0).hom
    (HA.ezMap (obsDiag ocX) (obsDiag ocY) 0
      (HA.tensorIn (HA.totalDiagram (obsDiag ocX)) (HA.totalDiagram (obsDiag ocY)) 0 0 0
        (add_zero 0) (((HA.vertexIncl (obsDiag ocX) u).f 0).hom x ⊗ₜ[R]
          ((HA.vertexIncl (obsDiag ocY) v).f 0).hom y))) = _
  erw [ezMap_vertex]
  exact vert_map _ _ _ (u, v) _

end Strata

/-! ## The fundamental class of the obstruction module -/

section Main

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} {subB : CornerAtlas F.toFlowCategoryDiagram}
  [∀ t, Finite (subB.index t)] {R : Type} [CommRing R] {data : AugmentationData subB R}
  {oc : ∀ t, ObsCoherent data t} {obsF : FModule (SuperComplex R) P}
  (obsIso : ∀ t, obsF.obj t ≅ augObs (oc t))

/-- The fundamental class of the obstruction module at `t`. -/
def fc (t : FlowTriple P) : (obsF.obj t).X 0 :=
  if h : F.X.Supp t then
    ((obsIso t).inv.f 0).hom
      (((HA.vertexIncl (obsDiag (oc t)) (FModule.Strata.top F.X t h)).f 0).hom
        (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ).val)
  else 0

theorem fc_spec (t : FlowTriple P) (h : F.X.Supp t) :
    ((obsIso t).hom.f 0).hom (fc obsIso t) =
      ((HA.vertexIncl (obsDiag (oc t)) (FModule.Strata.top F.X t h)).f 0).hom
        (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ).val := by
  unfold fc
  rw [dif_pos h]
  exact iso_inv_hom_apply (obsIso t) 0 _

theorem fc_closed (t : FlowTriple P) : ((obsF.obj t).d 0 1).hom (fc obsIso t) = 0 := by
  unfold fc
  split_ifs with h
  · have hc : (((obsDiag (oc t)).obj (FModule.Strata.top F.X t h) (FModule.Strata.top F.X t h)
          le_rfl).d 0 1).hom
        (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ).val = 0 :=
      (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ).closed
    rw [comm_apply (obsIso t).inv 0 1,
      comm_apply (HA.vertexIncl (obsDiag (oc t)) (FModule.Strata.top F.X t h)) 0 1]
    erw [hc]
    rw [map_zero, map_zero]
  · rw [map_zero]

/-- The obstruction complex retracts onto the line spanned by its fundamental class. -/
theorem retr_obs (t : FlowTriple P) (h : F.X.Supp t)
    (hcof : ∀ t, Cofibrant R (obsF.obj t)) :
    ∃ ρ : Retr (obsF.obj t), ρ.e = fc obsIso t := by
  set top := FModule.Strata.top F.X t h with htopdef
  have htop : ∀ a, a ≤ top := FModule.Strata.le_top F.X t h
  set e0 := (data.cycleOn t top Finset.univ).val with he0def
  have he0 : IsFundCycle (subB.atlas t top).atlas.lab Finset.univ e0 :=
    isFundCycle_of_vectorCycle _ _ (data.cycleOn t top Finset.univ)
  set v := ((HA.vertexIncl (obsDiag (oc t)) top).f 0).hom e0 with hv
  have hfc : fc obsIso t = ((obsIso t).inv.f 0).hom v := by
    unfold fc
    rw [dif_pos h]
  have hq : HA.isQuasiIso (HA.vertexIncl (obsDiag (oc t)) top) :=
    ImplicitAtlas.Impl.Full.XP.HocolimFiltration.vertexIncl_quasiIso (obsDiag (oc t)) top htop
      (fun h h' r => obsMap_quasiIso data t r)
  have hbound : ∀ i : ℤ,
      (∑ s : F.X.Strata t, (GA.dimE (subB.atlas t s).atlas.lab Finset.univ : ℤ)) < i →
      Subsingleton ((augObs (oc t)).X i) := by
    intro i hi
    have hz : ∀ (p : ℕ) (σ : HA.BarFlag (F.X.Strata t) p),
        Subsingleton ((HA.flagValue (obsDiag (oc t)) σ).X (i + (p : ℤ))) := by
      intro p σ
      have hle : (GA.dimE (subB.atlas t (σ (Fin.last p))).atlas.lab Finset.univ : ℤ) ≤
          ∑ s : F.X.Strata t, (GA.dimE (subB.atlas t s).atlas.lab Finset.univ : ℤ) :=
        Finset.single_le_sum
          (f := fun s : F.X.Strata t => (GA.dimE (subB.atlas t s).atlas.lab Finset.univ : ℤ))
          (fun s _ => Int.natCast_nonneg _) (Finset.mem_univ (σ (Fin.last p)))
      have hlt : (GA.dimE (subB.atlas t (σ (Fin.last p))).atlas.lab Finset.univ : ℤ) <
          i + (p : ℤ) := by
        have := Int.natCast_nonneg p
        omega
      have hzero : IsZero ((vectorMinus R (subB.atlas t (σ (Fin.last p))).atlas.lab
          Finset.univ).X (i + (p : ℤ))) :=
        HA.regrade_isZero_of_lt R _ (i + (p : ℤ))
          (vectorChains R (subB.atlas t (σ (Fin.last p))).atlas.lab Finset.univ) hlt
      exact ⟨fun a b => by
        have h0 := hzero.eq_of_src (𝟙 _) 0
        have ha := congrArg (fun m => m.hom a) h0
        have hb := congrArg (fun m => m.hom b) h0
        exact ha.trans hb.symm⟩
    refine ⟨fun a b => ?_⟩
    refine DFinsupp.ext fun p => DFinsupp.ext fun σ => ?_
    have := hz p σ
    exact Subsingleton.elim _ _
  have hexact : ∀ i j k : ℤ, i + 1 = j → j + 1 = k → j ≠ 0 → ∀ x : (augObs (oc t)).X j,
      ((augObs (oc t)).d j k).hom x = 0 → ∃ y, ((augObs (oc t)).d i j).hom y = x := by
    intro i j k hi hk hj x hx
    have hsub : Subsingleton ((augObs (oc t)).homology j) := by
      have : Subsingleton (((obsDiag (oc t)).obj top top le_rfl).homology j) :=
        subsingleton_vectorMinus_homology (subB.atlas t top).atlas.lab Finset.univ
          (data.units t top) j hj
      exact (hq j).2.subsingleton
    have hz : IsZero ((augObs (oc t)).homology j) := ModuleCat.isZero_of_subsingleton _
    have hE : (augObs (oc t)).ExactAt j :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hz
    rw [HomologicalComplex.exactAt_iff' _ i j k (by rw [CochainComplex.prev]; omega)
      (by rw [CochainComplex.next]; omega)] at hE
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hE x hx
    exact ⟨y, hy⟩
  have hgen : ∀ x : (augObs (oc t)).X 0, ((augObs (oc t)).d 0 1).hom x = 0 →
      ∃ (r : R) (y : (augObs (oc t)).X (-1)), x - r • v = ((augObs (oc t)).d (-1) 0).hom y :=
    fun x hx => augObs_generates (oc t) top htop e0 he0 x hx
  have hinj : ∀ (r : R) (y : (augObs (oc t)).X (-1)),
      r • v = ((augObs (oc t)).d (-1) 0).hom y → r = 0 := by
    intro r y hy
    obtain ⟨cx, hcx, hb⟩ := fund_class _ _ (data.units t top) e0 he0
    let cx' : ((obsDiag (oc t)).obj top top le_rfl).cycles 0 := cx
    have hcx' : (((obsDiag (oc t)).obj top top le_rfl).iCycles 0).hom cx' = e0 := hcx
    have hcv : ((augObs (oc t)).iCycles 0).hom
        ((HomologicalComplex.cyclesMap (HA.vertexIncl (obsDiag (oc t)) top) 0).hom cx') = v :=
      (iCycles_cyclesMap _ _).trans (congrArg _ hcx')
    have h0 : ((augObs (oc t)).homologyπ 0).hom
        (r • (HomologicalComplex.cyclesMap (HA.vertexIncl (obsDiag (oc t)) top) 0).hom cx') = 0 := by
      refine class_zero_of_boundary _ _ y ?_
      rw [map_smul, hcv, hy]
    have h1 : (HomologicalComplex.homologyMap (HA.vertexIncl (obsDiag (oc t)) top) 0).hom
        (r • (((obsDiag (oc t)).obj top top le_rfl).homologyπ 0).hom cx') = 0 := by
      rw [map_smul, homologyMap_class, ← map_smul]
      exact h0
    have h2 : r • (((obsDiag (oc t)).obj top top le_rfl).homologyπ 0).hom cx' = 0 :=
      (hq 0).1 (by rw [h1, map_zero])
    exact hb.1 (show r • ((vectorMinus R (subB.atlas t top).atlas.lab Finset.univ).homologyπ 0).hom cx
        = (0 : R) • ((vectorMinus R (subB.atlas t top).atlas.lab Finset.univ).homologyπ 0).hom cx by
      rw [zero_smul]; exact h2)
  refine retr_of_bounded (obsF.obj t) (hcof t)
    (∑ s : F.X.Strata t, (GA.dimE (subB.atlas t s).atlas.lab Finset.univ : ℤ)) ?_ ?_
    (fc obsIso t) (fc_closed obsIso t) ?_ ?_
  · intro i hi
    have := hbound i hi
    refine ⟨fun a b => ?_⟩
    have := congrArg ((obsIso t).inv.f i).hom
      (Subsingleton.elim (((obsIso t).hom.f i).hom a) (((obsIso t).hom.f i).hom b))
    rwa [iso_hom_inv_apply, iso_hom_inv_apply] at this
  · intro i j k hi hk hj x hx
    obtain ⟨y, hy⟩ := hexact i j k hi hk hj (((obsIso t).hom.f j).hom x)
      (by rw [comm_apply (obsIso t).hom j k, hx, map_zero])
    refine ⟨((obsIso t).inv.f i).hom y, ?_⟩
    rw [comm_apply (obsIso t).inv i j, hy, iso_hom_inv_apply]
  · intro x hx
    obtain ⟨r, y, hy⟩ := hgen (((obsIso t).hom.f 0).hom x)
      (by rw [comm_apply (obsIso t).hom 0 1, hx, map_zero])
    refine ⟨r, ((obsIso t).inv.f (-1)).hom y, ?_⟩
    rw [comm_apply (obsIso t).inv (-1) 0, ← hy, map_sub, map_smul, iso_hom_inv_apply, hfc]
  · intro r y hy
    refine hinj r (((obsIso t).hom.f (-1)).hom y) ?_
    rw [comm_apply (obsIso t).hom (-1) 0, ← hy, map_smul, hfc, iso_inv_hom_apply]

variable {coh : ∀ t, Coherent data t} {pc : ∀ t, PushCoherent data t}
  {faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
    ResolutionPinning.FaceData data coh oc pc d}
  {prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
    ResolutionPinning.ProdData data coh oc pc d}

/-- The fundamental classes are compatible with the products, up to boundaries. -/
theorem prod_fc
    (hp : ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods)
    {T X Y : FlowTriple P} (d : ProdDatum T X Y) (hX : F.X.Supp X) (hY : F.X.Supp Y)
    (hT : F.X.Supp T) :
    ∃ y : (obsF.obj T).X (-1),
      ((obsF.toFModuleData.prodMap d).f 0).hom
          (FreeResolution.tensorElem _ _ 0 0 0 rfl (fc obsIso X) (fc obsIso Y)) - fc obsIso T =
        ((obsF.obj T).d (-1) 0).hom y := by
  have h := hp.prod d 0 0 0 (add_zero 0) (fc obsIso X) (fc obsIso Y)
  rw [fc_spec obsIso X hX, fc_spec obsIso Y hY, obsProd_vertex] at h
  obtain ⟨y, hy⟩ := vert_fund (data := data) (oc T) (FModule.Strata.top F.X T hT)
    (FModule.Strata.le_top F.X T hT)
    (data.cycleOn T (FModule.Strata.top F.X T hT) Finset.univ).val
    (isFundCycle_of_vectorCycle _ _ (data.cycleOn T (FModule.Strata.top F.X T hT) Finset.univ))
    _ _ (isFundCycle_obsProd (data := data) (prods d).input _ _ _
      (isFundCycle_of_vectorCycle _ _ (data.cycleOn X (FModule.Strata.top F.X X hX) Finset.univ)) _
      (isFundCycle_of_vectorCycle _ _ (data.cycleOn Y (FModule.Strata.top F.X Y hY) Finset.univ)))
  refine transfer_boundary (obsIso T) _ _ y ?_
  rw [fc_spec obsIso T hT]
  exact (congrArg (fun w => w - _) h).trans hy

/-- The fundamental classes are compatible with the faces, up to boundaries. -/
theorem face_fc
    (hp : ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods)
    {T X : FlowTriple P} (d : FaceDatum T X) (hX : F.X.Supp X) (hT : F.X.Supp T) :
    ∃ y : (obsF.obj T).X (-1),
      ((obsF.toFModuleData.faceMap d).f 0).hom (fc obsIso X) - fc obsIso T =
        ((obsF.obj T).d (-1) 0).hom y := by
  have h : ((obsIso T).hom.f 0).hom (((obsF.toFModuleData.faceMap d).f 0).hom (fc obsIso X)) =
      ((obsFace (faces d).obsFace (oc X) (oc T)).f 0).hom
        (((obsIso X).hom.f 0).hom (fc obsIso X)) :=
    congrArg (fun m => (m.f 0).hom (fc obsIso X)) (hp.face d)
  rw [fc_spec obsIso X hX] at h
  have h' := h.trans (vert_map _ (faceStratum_strictMono d)
    (obsFaceHom (faces d).obsFace (oc X) (oc T)) (FModule.Strata.top F.X X hX) _)
  obtain ⟨y, hy⟩ := vert_fund (data := data) (oc T) (FModule.Strata.top F.X T hT)
    (FModule.Strata.le_top F.X T hT)
    (data.cycleOn T (FModule.Strata.top F.X T hT) Finset.univ).val
    (isFundCycle_of_vectorCycle _ _ (data.cycleOn T (FModule.Strata.top F.X T hT) Finset.univ))
    _ _ (isFundCycle_obsFace (data := data) d _ _
      (isFundCycle_of_vectorCycle _ _ (data.cycleOn X (FModule.Strata.top F.X X hX) Finset.univ)))
  refine transfer_boundary (obsIso T) _ _ y ?_
  rw [fc_spec obsIso T hT]
  exact (congrArg (fun w => w - _) h').trans hy

/-- The fundamental classes are compatible with the group action, up to boundaries. -/
theorem act_fc {Atl : EquivariantCornerAtlas F}
    {obsA : ∀ (g : H) (t : FlowTriple P), obsF.obj t ⟶ obsF.obj (F.gen.triple g t)}
    (g : H) (t : FlowTriple P) (h : F.X.Supp t) (hg : F.X.Supp (F.gen.triple g t))
    (φ : ResolutionPinning.ChartActFamily data g t) (nat : ResolutionPinning.ObsActNatural data φ)
    (heq : obsA g t ≫ (obsIso (F.gen.triple g t)).hom =
      (obsIso t).hom ≫ ResolutionPinning.obsActOf Atl data oc φ nat) :
    ∃ y : (obsF.obj (F.gen.triple g t)).X (-1),
      ((obsA g t).f 0).hom (fc obsIso t) - fc obsIso (F.gen.triple g t) =
        ((obsF.obj (F.gen.triple g t)).d (-1) 0).hom y := by
  have h1 : ((obsIso (F.gen.triple g t)).hom.f 0).hom (((obsA g t).f 0).hom (fc obsIso t)) =
      ((ResolutionPinning.obsActOf Atl data oc φ nat).f 0).hom
        (((obsIso t).hom.f 0).hom (fc obsIso t)) :=
    congrArg (fun m => (m.f 0).hom (fc obsIso t)) heq
  rw [fc_spec obsIso t h] at h1
  have h2 := h1.trans (vert_map _ (ResolutionPinning.strataAct_strictMono Atl g t)
    (ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs.actHom (Atl := Atl) oc φ nat)
    (FModule.Strata.top F.X t h) _)
  have hz : IsFundCycle (subB.atlas (F.gen.triple g t)
        (F.strataAct g (FModule.Strata.top F.X t h))).atlas.lab Finset.univ
      (((ResolutionPinning.obsActApp data φ (FModule.Strata.top F.X t h)).f 0).hom
        (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ).val) := by
    unfold ResolutionPinning.obsActApp
    exact isFundCycle_transport _ _
      (isFundCycle_of_vectorCycle _ _ (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ))
  obtain ⟨y, hy⟩ := vert_fund (data := data) (oc (F.gen.triple g t))
    (FModule.Strata.top F.X (F.gen.triple g t) hg) (FModule.Strata.le_top F.X _ hg)
    (data.cycleOn (F.gen.triple g t) (FModule.Strata.top F.X (F.gen.triple g t) hg)
      Finset.univ).val
    (isFundCycle_of_vectorCycle _ _ (data.cycleOn (F.gen.triple g t)
      (FModule.Strata.top F.X (F.gen.triple g t) hg) Finset.univ))
    _ _ hz
  refine transfer_boundary (obsIso (F.gen.triple g t)) _ _ y ?_
  rw [fc_spec obsIso _ hg]
  exact (congrArg (fun w => w - _) h2).trans hy

end Main

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
