import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Transfer
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

/-!
The action of `H` on the boundary cochains of the augmented resolution, and the preservation of
the fundamental class condition (Pardon, arXiv:1309.2370v6, Definition 7.5.3 (iv) and Remark
7.5.4).

The pinned action on the relative cochains comes from maps of the atlases of the closed strata.
On the top closed stratum these maps form an isomorphism of atlases over the action
homeomorphism, so the local description of the identification (4.3.1) is natural, and the pinned
identification over `g t` is the transport of the one over `t`.  Equivariance of the coherent
orientations then carries the fundamental section to the fundamental section.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open CategoryTheory MonoidalCategory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace AugAction

/-! ### Complexes -/

section Complex

variable {R : Type} [CommRing R]

/-- The embedding of a complex `Y` into `W ≅ X^{• - v}` used in (7.3.5). -/
def emb7 {W X Y : HA.ComplexOf R} (v : ℤ) (I : W ≅ shiftCx v X) (t : Y ⟶ X) (deg n : ℤ)
    (hn : n = deg - v) : Y.X n →ₗ[R] W.X deg :=
  (I.inv.f deg).hom.comp ((X.XIsoOfEq hn).hom.hom.comp (t.f n).hom)

theorem emb7_natural {W0 W1 X0 X1 Y0 Y1 : HA.ComplexOf R} (v v1 : ℤ) (h : v1 = v)
    (I0 : W0 ≅ shiftCx v X0) (I1 : W1 ≅ shiftCx v1 X1) (A : W0 ⟶ W1) (α : X0 ⟶ X1)
    (e : shiftCx v X1 = shiftCx v1 X1)
    (hA : A ≫ I1.hom = I0.hom ≫ shiftMap α v ≫ eqToHom e)
    (t0 : Y0 ⟶ X0) (t1 : Y1 ⟶ X1) (β : Y0 ⟶ Y1) (ht : t0 ≫ α = β ≫ t1)
    (deg n : ℤ) (hn : n = deg - v) (hn1 : n = deg - v1) (y : Y0.X n) :
    A.f deg (emb7 v I0 t0 deg n hn y) = emb7 v1 I1 t1 deg n hn1 (β.f n y) := by
  subst v1
  rw [eqToHom_refl, Category.comp_id] at hA
  have h1 : I0.inv ≫ A = shiftMap α v ≫ I1.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hA, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst hn
  have h2 := ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m deg) h1)
    ((t0.f (deg - v)).hom y)
  have h3 := ConcreteCategory.congr_hom
    (congrArg (fun m => HomologicalComplex.Hom.f m (deg - v)) ht) y
  change A.f deg (I0.inv.f deg ((t0.f (deg - v)) y)) =
    I1.inv.f deg ((t1.f (deg - v)) ((β.f (deg - v)) y))
  refine h2.trans ?_
  exact congrArg (fun z => (I1.inv.f deg).hom z) h3

theorem shiftMap_eqToHom_comm {C D : HA.ComplexOf R} (f : C ⟶ D) (k k' : ℤ) (h : k = k')
    (e1 : shiftCx k C = shiftCx k' C) (e2 : shiftCx k D = shiftCx k' D) :
    eqToHom e1 ≫ shiftMap f k' = shiftMap f k ≫ eqToHom e2 := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem cone_inl {K L K' L' : HA.ComplexOf R} (a : K ⟶ L) (a' : K' ⟶ L') (u : K ⟶ K')
    (v : L ⟶ L') (h : a ≫ v = u ≫ a') (p q : ℤ) (hpq : p + (-1) = q) :
    (CochainComplex.mappingCone.inl a).v p q hpq ≫
        (CochainComplex.mappingCone.map a a' u v h).f q =
      u.f p ≫ (CochainComplex.mappingCone.inl a').v p q hpq := by
  simp [CochainComplex.mappingCone.map, CochainComplex.mappingCone.inl_v_desc_f,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v]

theorem cone_inr {K L K' L' : HA.ComplexOf R} (a : K ⟶ L) (a' : K' ⟶ L') (u : K ⟶ K')
    (v : L ⟶ L') (h : a ≫ v = u ≫ a') (q : ℤ) :
    (CochainComplex.mappingCone.inr a).f q ≫ (CochainComplex.mappingCone.map a a' u v h).f q =
      v.f q ≫ (CochainComplex.mappingCone.inr a').f q := by
  simp [CochainComplex.mappingCone.map, CochainComplex.mappingCone.inr_f_desc_f]

theorem cone_leftInv {K L K' L' : HA.ComplexOf R} (a : K ⟶ L) (a' : K' ⟶ L') (u : K ⟶ K')
    (v : L ⟶ L') (h : a ≫ v = u ≫ a') (u' : K' ⟶ K) (v' : L' ⟶ L) (h' : a' ≫ v' = u' ≫ a)
    (hu : u ≫ u' = 𝟙 K) (hv : v ≫ v' = 𝟙 L) :
    CochainComplex.mappingCone.map a a' u v h ≫
      CochainComplex.mappingCone.map a' a u' v' h' = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  refine CochainComplex.mappingCone.ext_from _ (q + 1) q rfl ?_ ?_
  · rw [HomologicalComplex.comp_f, ← Category.assoc, cone_inl, Category.assoc, cone_inl,
      ← Category.assoc, ← HomologicalComplex.comp_f, hu, HomologicalComplex.id_f,
      HomologicalComplex.id_f, Category.id_comp, Category.comp_id]
  · rw [HomologicalComplex.comp_f, ← Category.assoc, cone_inr, Category.assoc, cone_inr,
      ← Category.assoc, ← HomologicalComplex.comp_f, hv, HomologicalComplex.id_f,
      HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

end Complex

/-! ### The vertex inclusions of the total complexes -/

section Vertex

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
  [Fintype T] (f : S → T) (hf : StrictMono f)

theorem vertex_reindex_mono (G : HA.Diagram R T) (s : S) :
    HA.vertexIncl (comapDiagram f hf G) s ≫ reindexTotal f hf G = HA.vertexIncl G (f s) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show reindexSum f hf G q (HA.vertexInclAux _ s q x) = HA.vertexInclAux G (f s) q x
  unfold HA.vertexInclAux
  simp only [LinearMap.comp_apply]
  rw [reindexSum_in, reindexColumn_in]
  have hv : pushFlag f hf (HA.vertexFlag s) = HA.vertexFlag (f s) := DFunLike.ext _ _ fun _ => rfl
  have key : ∀ (σ τ : HA.BarFlag T 0) (e : σ = τ) (m : ℤ)
      (z : (HA.flagValue G σ).X m) (w : (HA.flagValue G τ).X m), HEq z w →
      HA.flagIn G 0 m σ z = HA.flagIn G 0 m τ w := by
    intro σ τ e m z w h
    subst e
    rw [eq_of_heq h]
  exact congrArg (HA.flagSumIn G 0 q) (key _ _ hv _ _ _ HEq.rfl)

theorem vertex_total {F : HA.Diagram R S} {G : HA.Diagram R T}
    (u : HA.DiagramHom F (comapDiagram f hf G)) (s : S) :
    HA.vertexIncl F s ≫ HA.totalMap u ≫ reindexTotal f hf G =
      u.app s s le_rfl ≫ HA.vertexIncl G (f s) := by
  rw [← Category.assoc, vertexIncl_totalMap, Category.assoc, vertex_reindex_mono]

end Vertex

/-! ### Invertibility of the action -/

section Group

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  (ρ : GeneratorAction Z P H) {C : Type*} [Category C] (obj : FlowTriple P → C)
  (A : ∀ (g : H) (t : FlowTriple P), obj t ⟶ obj (ρ.triple g t))

theorem comp_eqToHom_of_heq {X Y : C} (f : X ⟶ Y) (e : Y = X) (h : HEq f (𝟙 X)) :
    f ≫ eqToHom e = 𝟙 X := by
  subst e
  rw [eq_of_heq h, eqToHom_refl, Category.comp_id]

theorem action_inverse (h1 : ∀ t, HEq (A 1 t) (𝟙 (obj t)))
    (hmul : ∀ (g h : H) (t), HEq (A (g * h) t) (A h t ≫ A g (ρ.triple h t)))
    (g : H) (t : FlowTriple P) (ht : ρ.triple g⁻¹ (ρ.triple g t) = t) :
    A g t ≫ (A g⁻¹ (ρ.triple g t) ≫ eqToHom (congrArg obj ht)) = 𝟙 _ ∧
      (A g⁻¹ (ρ.triple g t) ≫ eqToHom (congrArg obj ht)) ≫ A g t = 𝟙 _ := by
  have hco : ∀ (a b : H) (u : FlowTriple P), a = b → HEq (A a u) (A b u) := by
    intro a b u h
    subst h
    rfl
  constructor
  · rw [← Category.assoc]
    refine comp_eqToHom_of_heq _ _ ?_
    exact (hmul g⁻¹ g t).symm.trans ((hco _ _ t (inv_mul_cancel g)).trans (h1 t))
  · have key : ∀ (s : FlowTriple P) (hs : s = t),
        eqToHom (congrArg obj hs) ≫ A g t =
          A g s ≫ eqToHom (congrArg (fun u => obj (ρ.triple g u)) hs) := by
      intro s hs
      subst hs
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Category.assoc, key _ ht, ← Category.assoc]
    refine comp_eqToHom_of_heq _ _ ?_
    exact (hmul g g⁻¹ (ρ.triple g t)).symm.trans
      ((hco _ _ _ (mul_inv_cancel g)).trans (h1 _))

end Group

/-! ### The fundamental class over `g t` -/

section Class

open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega (actHomeo actHomeo_apply)

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  (inc : ∀ (t : FlowTriple P) (u : F.X.Strata t),
    cornerIndex F.toFlowCategoryDiagram subB.index t u →
      cornerIndex F.toFlowCategoryDiagram Atl.index t u)
  (hc : ∀ (t : FlowTriple P) (u : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u)),
    (subB.atlas t u).atlas.charts.space I ≃ₜ
      (Atl.atlas t u).atlas.charts.space (I.image (inc t u)))
  (hR : ∀ (t : FlowTriple P) (s : F.X.Strata t),
    IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre (inc t s)
      (fun x y => x = y) (hc t s))
  (hL : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 = ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
  {R : Type} [CommRing R] (data : AugmentationData subB R) (coh : ∀ t, Coherent data t)
  (g : H) (t : FlowTriple P) (φ : ChartActFamily data g t)
  (hφ : IsChartAct Atl inc hc data g t φ) (nat : RelActNatural Atl data φ)
  (s0 : F.X.Strata t) (hs0 : s0.codim = 0)

set_option maxHeartbeats 4000000 in
include hR hL hφ in
theorem class_step (s1 : F.X.Strata (F.gen.triple g t)) (hs1 : s1 = F.strataAct g s0)
    (hs1' : s1.codim = 0) (k k' : ℤ) (hk : k = -t.vdim) (hk' : k' = -(F.gen.triple g t).vdim)
    {bdF0 relF0 bdF1 relF1 : HA.ComplexOf R} (a0 : bdF0 ⟶ relF0) (a1 : bdF1 ⟶ relF1)
    (bdI0 : bdF0 ≅ shiftCx (-t.vdim) (augBd (coh t)))
    (relI0 : relF0 ≅ shiftCx (-t.vdim) (augRel (coh t)))
    (bdI1 : bdF1 ≅ shiftCx (-(F.gen.triple g t).vdim) (augBd (coh (F.gen.triple g t))))
    (relI1 : relF1 ≅ shiftCx (-(F.gen.triple g t).vdim) (augRel (coh (F.gen.triple g t))))
    (relA : relF0 ⟶ relF1) (bdA : bdF0 ⟶ bdF1)
    (er : shiftCx (-t.vdim) (augRel (coh (F.gen.triple g t))) =
      shiftCx (-(F.gen.triple g t).vdim) (augRel (coh (F.gen.triple g t))))
    (eb : shiftCx (-t.vdim) (augBd (coh (F.gen.triple g t))) =
      shiftCx (-(F.gen.triple g t).vdim) (augBd (coh (F.gen.triple g t))))
    (hrel : relA ≫ relI1.hom = relI0.hom ≫
      shiftMap (relActOf Atl data coh φ nat) (-t.vdim) ≫ eqToHom er)
    (hbd : bdA ≫ bdI1.hom = bdI0.hom ≫
      shiftMap (bdActOf Atl inc hc hR hL data g t φ hφ coh nat) (-t.vdim) ≫ eqToHom eb)
    (hsq : a0 ≫ relA = bdA ≫ a1) (bdA' : bdF1 ⟶ bdF0) (relA' : relF1 ⟶ relF0)
    (hbdA' : bdA ≫ bdA' = 𝟙 _) (hrelA' : relA ≫ relA' = 𝟙 _) (hsq' : a1 ≫ relA' = bdA' ≫ a0)
    (O0 : GA.OrientationSystem (CornerSpace F.toFlowCategoryDiagram t s0) ℤ)
    (e0 : GA.OrientationIdentification (Atl.atlas t s0).atlas ℤ O0)
    (ω0 : ∀ x, O0.fiber x) (hω0 : GA.IsSection O0 Set.univ (fun x => ω0 x.val))
    (O1 : GA.OrientationSystem (CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t) s1) ℤ)
    (e1 : GA.OrientationIdentification (Atl.atlas (F.gen.triple g t) s1).atlas ℤ O1)
    (ω1 : ∀ x, O1.fiber x) (hω1 : GA.IsSection O1 Set.univ (fun x => ω1 x.val))
    (θ1 : ∀ (x : CornerSpace F.toFlowCategoryDiagram t s0)
      (x1 : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t) s1),
      x1.val = F.act g t x.val → O0.fiber x ≃ₗ[ℤ] O1.fiber x1)
    (hinv : ∀ x x1 h, θ1 x x1 h (ω0 x) = ω1 x1)
    (hθv : ∀ (x : CornerSpace F.toFlowCategoryDiagram t s0)
      (I1 : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index t s0))
      (y : (Atl.atlas t s0).atlas.Regular I1)
      (hf : GA.Foot (Atl.atlas t s0).atlas.transitions ∅ I1 y.val
        ((Atl.atlas t s0).atlas.base x))
      (I' : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index (F.gen.triple g t) s1))
      (_ : HEq I' (I1.image (Atl.lift g t s0)))
      (f : C((Atl.atlas t s0).atlas.Regular I1,
        (Atl.atlas (F.gen.triple g t) s1).atlas.Regular I'))
      (_ : Function.Injective f) (_ : ∀ y'', HEq (f y'').val (Atl.chartAct g t s0 I1 y''.val))
      (x1 : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t) s1)
      (hx1 : x1.val = F.act g t x.val)
      (hf' : GA.Foot (Atl.atlas (F.gen.triple g t) s1).atlas.transitions ∅ I' (f y).val
        ((Atl.atlas (F.gen.triple g t) s1).atlas.base x1))
      (ψ : C(GA.E (Atl.atlas t s0).atlas.lab I1,
        GA.E (Atl.atlas (F.gen.triple g t) s1).atlas.lab I'))
      (_ : Function.Injective ψ) (_ : ψ 0 = 0)
      (_ : ∀ (e : GA.E (Atl.atlas t s0).atlas.lab I1) (a : ↥I1) (b : ↥I'),
        HEq b.val (Atl.lift g t s0 a.val) → HEq (ψ e b) (e a))
      (v : O0.fiber x) (w : GA.ObsLine (Atl.atlas t s0).atlas.lab I1 ℤ)
      (w' : GA.ObsLine (Atl.atlas (F.gen.triple g t) s1).atlas.lab I' ℤ)
      (_ : PushesTo ψ 0 0 (n := GA.dimE (Atl.atlas t s0).atlas.lab I1)
        (m := GA.dimE (Atl.atlas (F.gen.triple g t) s1).atlas.lab I') w w'),
      GermPush f y (e0 I1 x y hf v w) (e1 I' x1 (f y) hf' (θ1 x x1 hx1 v) w'))
    (hθs : ∀ (K : Set (CornerSpace F.toFlowCategoryDiagram t s0))
      (ν : ∀ x : ↥K, O0.fiber x.1), GA.IsSection O0 K ν →
      ∀ (K' : Set (CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t) s1))
        (μ : ∀ z : ↥K', O1.fiber z.1),
        (∀ z : ↥K', ∃ (x : ↥K) (h : z.1.val = F.act g t x.1.val),
          μ z = θ1 x.1 z.1 h (ν x)) → GA.IsSection O1 K' μ)
    (val0 : (CochainComplex.mappingCone a0).homology k →ₗ[R] ↥(GA.coeffSections O0 R))
    (val1 : (CochainComplex.mappingCone a1).homology k' →ₗ[R] ↥(GA.coeffSections O1 R))
    (hpin0 : ConePinned data s0 (Atl.atlas t s0).atlas O0 e0 (inc t s0)
      (mTop Atl inc hc data t s0) a0 k (augBdEmbed (coh t) s0 hs0 bdI0 k hk)
      (augRelEmbed (coh t) s0 hs0 relI0 k hk) val0)
    (huniq : ∀ v : (CochainComplex.mappingCone a1).homology k' →ₗ[R] ↥(GA.coeffSections O1 R),
      ConePinned data s1 (Atl.atlas (F.gen.triple g t) s1).atlas O1 e1
        (inc (F.gen.triple g t) s1) (mTop Atl inc hc data (F.gen.triple g t) s1) a1 k'
        (augBdEmbed (coh (F.gen.triple g t)) s1 hs1' bdI1 k' hk')
        (augRelEmbed (coh (F.gen.triple g t)) s1 hs1' relI1 k' hk') v → v = val1)
    (x : relF0.X k) (μ : bdF0.X (k + 1))
    (hz : ∃ z : (CochainComplex.mappingCone a0).cycles k,
      ((CochainComplex.mappingCone a0).iCycles k).hom z =
        ((CochainComplex.mappingCone.inl a0).v (k + 1) k (by omega)).hom (-μ) +
          ((CochainComplex.mappingCone.inr a0).f k).hom x ∧
      val0 (((CochainComplex.mappingCone a0).homologyπ k).hom z) =
        GA.oneSection O0 R ω0 hω0)
    (x' : relF1.X k') (μ' : bdF1.X (k' + 1)) (hx' : HEq x' ((relA.f k).hom x))
    (hμ' : HEq μ' ((bdA.f (k + 1)).hom μ)) :
    ∃ z : (CochainComplex.mappingCone a1).cycles k',
      ((CochainComplex.mappingCone a1).iCycles k').hom z =
        ((CochainComplex.mappingCone.inl a1).v (k' + 1) k' (by omega)).hom (-μ') +
          ((CochainComplex.mappingCone.inr a1).f k').hom x' ∧
      val1 (((CochainComplex.mappingCone a1).homologyπ k').hom z) =
        GA.oneSection O1 R ω1 hω1 := by
  subst s1
  have hkk : k = k' := by
    rw [hk, hk', ResolutionPullback.Orient.vdim_act F.gen g t]
  subst hkk
  have ex : x' = (relA.f k).hom x := eq_of_heq hx'
  have em : μ' = (bdA.f (k + 1)).hom μ := eq_of_heq hμ'
  subst ex em
  set σ := actHomeo Atl g t s0 with hσdef
  have hσ : ∀ y : CornerSpace F.toFlowCategoryDiagram t s0, (σ y).val = F.act g t y.val := by
    intro y
    rw [hσdef, actHomeo_apply]
    rfl
  let θ : ∀ y, O0.fiber y ≃ₗ[ℤ] O1.fiber (σ y) := fun y => θ1 y (σ y) (hσ y)
  have hθsec : PreservesSections O0 O1 σ θ := by
    intro K ν hν K' μ₁ Hμ
    refine hθs K ν hν K' μ₁ fun z => ?_
    obtain ⟨y, h, e⟩ := Hμ z
    have key : ∀ (w : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t) (F.strataAct g s0))
        (ew : σ y.val = w) (hw : w.val = F.act g t y.val.val),
        fiberCongr O1 ew (θ y.val (ν y)) = θ1 y.val w hw (ν y) := by
      intro w ew hw
      subst ew
      rfl
    exact ⟨y, by rw [← h]; exact hσ _, e.trans (key _ h _)⟩
  have hθval : ∀ y, ThetaValue Atl g t s0 O0 e0 O1 e1 y (θ y) := by
    intro y I1 y1 hf I' hI' f h1 h2 hf' ψ h3 h4 h5 v w w' hp
    exact hθv y I1 y1 hf I' hI' f h1 h2 (σ y) (hσ y) hf' ψ h3 h4 h5 v w w' hp
  let S := sectionsMap O0 O1 R σ θ hθsec
  let c := CochainComplex.mappingCone.map a0 a1 bdA relA hsq
  let c' := CochainComplex.mappingCone.map a1 a0 bdA' relA' hsq'
  have hcc : c ≫ c' = 𝟙 _ := cone_leftInv _ _ _ _ _ _ _ _ hbdA' hrelA'
  let val' := S.comp (val0.comp (HomologicalComplex.homologyMap c' k).hom)
  have hH : ∀ z : (CochainComplex.mappingCone a0).cycles k,
      (HomologicalComplex.homologyMap c' k).hom
          (((CochainComplex.mappingCone a1).homologyπ k).hom
            ((HomologicalComplex.cyclesMap c k).hom z)) =
        ((CochainComplex.mappingCone a0).homologyπ k).hom z := by
    intro z
    have h1 : (CochainComplex.mappingCone a0).homologyπ k ≫
        HomologicalComplex.homologyMap c k ≫ HomologicalComplex.homologyMap c' k =
          (CochainComplex.mappingCone a0).homologyπ k := by
      rw [← HomologicalComplex.homologyMap_comp, hcc, HomologicalComplex.homologyMap_id,
        Category.comp_id]
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc] at h1
    exact ConcreteCategory.congr_hom h1 z
  have hcyc : ∀ z : (CochainComplex.mappingCone a0).cycles k,
      ((CochainComplex.mappingCone a1).iCycles k).hom ((HomologicalComplex.cyclesMap c k).hom z) =
        (c.f k).hom (((CochainComplex.mappingCone a0).iCycles k).hom z) := fun z =>
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i c k) z
  have hinl : ∀ b : bdF0.X (k + 1),
      (c.f k).hom (((CochainComplex.mappingCone.inl a0).v (k + 1) k (by omega)).hom b) =
        ((CochainComplex.mappingCone.inl a1).v (k + 1) k (by omega)).hom
          ((bdA.f (k + 1)).hom b) := fun b =>
    ConcreteCategory.congr_hom (cone_inl a0 a1 bdA relA hsq (k + 1) k (by omega)) b
  have hinr : ∀ b : relF0.X k,
      (c.f k).hom (((CochainComplex.mappingCone.inr a0).f k).hom b) =
        ((CochainComplex.mappingCone.inr a1).f k).hom ((relA.f k).hom b) := fun b =>
    ConcreteCategory.congr_hom (cone_inr a0 a1 bdA relA hsq k) b
  have hval : ConePinned data (F.strataAct g s0) (Atl.atlas (F.gen.triple g t) _).atlas O1 e1
      (inc (F.gen.triple g t) _) (mTop Atl inc hc data (F.gen.triple g t) (F.strataAct g s0)) a1 k
      (augBdEmbed (coh (F.gen.triple g t)) (F.strataAct g s0) hs1' bdI1 k hk')
      (augRelEmbed (coh (F.gen.triple g t)) (F.strataAct g s0) hs1' relI1 k hk') val' := by
    obtain ⟨u0, hu0⟩ := hpin0
    refine ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      _ _ _ _ R, fun W' => ?_⟩
    let Φ := topIso Atl inc hc hR hL data g t s0 φ hφ
    let ec := coneIso Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
      ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ)
    haveI : IsIso ec := coneIso_isIso Φ R _ _ _ _ _
    set W := (HomologicalComplex.cyclesMap (inv ec) 0).hom W' with hWdef
    have hW : ((HA.cone ((virtualBoundaryArrow (closedA data (F.gen.triple g t)
          (F.strataAct_mono g (le_refl s0))) R (data.units _ (F.strataAct g s0))).app
          ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W' =
        (ec.f 0).hom (((HA.cone ((virtualBoundaryArrow (closedA data t (le_refl s0)) R
          (data.units t s0)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W) := by
      have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (inv ec) 0) W'
      have h2 : (inv ec).f 0 ≫ ec.f 0 = 𝟙 _ := by
        rw [← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f]
      refine Eq.trans ?_ (congrArg (fun z => (ec.f 0).hom z) h1).symm
      exact (ConcreteCategory.congr_hom h2 _).symm
    obtain ⟨z, hz1, hz2⟩ := hu0 W
    refine ⟨(HomologicalComplex.cyclesMap c k).hom z, ?_, fun x1 => ?_⟩
    · have hRt : relTop (coh t) s0 hs0 ≫ relActOf Atl data coh φ nat =
          phiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
            ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ) ≫
              relTop (coh (F.gen.triple g t)) (F.strataAct g s0) hs1' := by
        let A : HA.DiagramHom (relDiag (coh t))
            (comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
              (relDiag (coh (F.gen.triple g t)))) :=
          { app := fun a b h => relActApp Atl data φ a b h
            naturality := fun h i l r => nat _ _ _ _ h i l r }
        have h1 := vertex_total (F.strataAct g) (strataAct_strictMono Atl g t) A s0
        change (toShift (s0.codim : ℤ) (by omega) _ ≫ HA.vertexIncl (relDiag (coh t)) s0) ≫
            HA.totalMap A ≫ reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
              (relDiag (coh (F.gen.triple g t))) =
          phiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
            ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ) ≫
              toShift ((F.strataAct g s0).codim : ℤ) (by omega) _ ≫
                HA.vertexIncl (relDiag (coh (F.gen.triple g t))) (F.strataAct g s0)
        refine (Category.assoc _ _ _).trans ((congrArg (fun m => _ ≫ m) h1).trans
          ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
        refine congrArg (fun m => m ≫ HA.vertexIncl (relDiag (coh (F.gen.triple g t)))
          (F.strataAct g s0)) ?_
        change toShift (s0.codim : ℤ) (by omega) _ ≫ relActApp Atl data φ s0 s0 le_rfl = _
        unfold relActApp
        exact (toShift_natural _ _ _ (by omega) (by omega) _).symm
      have hBt : bdTop (coh t) s0 hs0 ≫ bdActOf Atl inc hc hR hL data g t φ hφ coh nat =
          bdPhiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
            ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ) ≫
              bdTop (coh (F.gen.triple g t)) (F.strataAct g s0) hs1' := by
        let B : HA.DiagramHom (bdDiag (coh t))
            (comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
              (bdDiag (coh (F.gen.triple g t)))) :=
          { app := fun a b h => bdActApp Atl inc hc hR hL data g t φ hφ a b h
            naturality := fun h i l r =>
              bdAct_natural Atl inc hc hR hL data g t φ hφ coh nat _ _ _ _ h i l r }
        have h1 := vertex_total (F.strataAct g) (strataAct_strictMono Atl g t) B s0
        have hab : IsTopPair s0 s0 := ⟨hs0, hs0⟩
        have hab' := top_act Atl g t hab
        have hBapp : B.app s0 s0 le_rfl =
            eqToHom (bdTerm_top data t (le_refl s0) hab) ≫
              bdPhiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
                ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ) ≫
              eqToHom (bdTerm_top data (F.gen.triple g t)
                (F.strataAct_mono g (le_refl s0)) hab').symm := by
          change bdActApp Atl inc hc hR hL data g t φ hφ s0 s0 le_rfl = _
          unfold bdActApp
          rw [dif_pos hab]
          rfl
        change (eqToHom (bdTerm_top data t (le_refl s0) ⟨hs0, hs0⟩).symm ≫
              HA.vertexIncl (bdDiag (coh t)) s0) ≫
            HA.totalMap B ≫ reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
              (bdDiag (coh (F.gen.triple g t))) =
          bdPhiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
            ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ) ≫
              eqToHom (bdTerm_top data (F.gen.triple g t)
                (F.strataAct_mono g (le_refl s0)) hab').symm ≫
                HA.vertexIncl (bdDiag (coh (F.gen.triple g t))) (F.strataAct g s0)
        rw [Category.assoc, h1, hBapp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        try rfl
      have hwR : ∀ w, (relA.f k).hom (augRelEmbed (coh t) s0 hs0 relI0 k hk w) =
          augRelEmbed (coh (F.gen.triple g t)) (F.strataAct g s0) hs1' relI1 k hk'
            (((phiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
              ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ)).f 0).hom w) := by
        intro w
        exact emb7_natural (-t.vdim) (-(F.gen.triple g t).vdim)
          (congrArg Neg.neg (ResolutionPullback.Orient.vdim_act F.gen g t)) relI0 relI1 relA
          (relActOf Atl data coh φ nat) er hrel _ _ _ hRt k 0 (by omega) (by omega) w
      have hwB : ∀ w, (bdA.f (k + 1)).hom (augBdEmbed (coh t) s0 hs0 bdI0 k hk w) =
          augBdEmbed (coh (F.gen.triple g t)) (F.strataAct g s0) hs1' bdI1 k hk'
            (((bdPhiZ Φ R (data.units t s0) (data.units (F.gen.triple g t) (F.strataAct g s0))
              ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ (corr_univ Φ)).f
                (0 + 1)).hom w) := by
        intro w
        exact emb7_natural (-t.vdim) (-(F.gen.triple g t).vdim)
          (congrArg Neg.neg (ResolutionPullback.Orient.vdim_act F.gen g t)) bdI0 bdI1 bdA
          (bdActOf Atl inc hc hR hL data g t φ hφ coh nat) eb hbd _ _ _ hBt (k + 1) 1
          (by omega) (by omega) w
      rw [hcyc, hz1, map_add, hinl, hinr, hwB, hwR, hW]
      try rfl
    · let Φ' := topIso Atl inc hc hR hL data g t s0 φ hφ
      obtain ⟨y, rfl⟩ : ∃ y, Φ'.σ y = x1 := ⟨Φ'.σ.symm x1, Φ'.σ.apply_symm_apply x1⟩
      have hsx : GA.sectionValue O1 R (σ y.val)
            (val' (((CochainComplex.mappingCone a1).homologyπ k).hom
              ((HomologicalComplex.cyclesMap c k).hom z))) =
          TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (θ y.val)
            (GA.sectionValue O0 R y.val
              (val0 (((CochainComplex.mappingCone a0).homologyπ k).hom z))) := by
        have hv : val' (((CochainComplex.mappingCone a1).homologyπ k).hom
              ((HomologicalComplex.cyclesMap c k).hom z)) =
            S (val0 (((CochainComplex.mappingCone a0).homologyπ k).hom z)) := by
          change S (val0 ((HomologicalComplex.homologyMap c' k).hom _)) = _
          rw [hH]
        rw [hv]
        exact sectionValue_sectionsMap O0 O1 R σ θ hθsec _ y.val
      have hsx' : GA.sectionValue O1 R (Φ'.σ y).val
            (val' (((CochainComplex.mappingCone a1).homologyπ k).hom
              ((HomologicalComplex.cyclesMap c k).hom z))) =
          TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (θ y.val)
            (GA.sectionValue O0 R y.val
              (val0 (((CochainComplex.mappingCone a0).homologyπ k).hom z))) := hsx
      refine isConeValueAt_transport Φ' R _ _ u0 _ W W' hW y _ _ _ _
        (fun I y' p hy p' hy' w c₁ Hv => ?_) (fun I y' p p' w c₁ Hv => ?_) (hz2 y)
      · refine int_transfer Atl inc hc hR hL data g t s0 φ hφ O0 e0 O1 e1 y (θ y.val)
          (hθval y.val) _ I y' hy p hy' w c₁ ?_
        rw [hsx'] at Hv
        exact Hv
      · refine bd_transfer Atl inc hc hR hL data g t s0 φ hφ O0 e0 O1 e1 y (θ y.val)
          (hθval y.val) _ I y' p w c₁ ?_
        rw [hsx'] at Hv
        exact Hv
  have huq := huniq val' hval
  obtain ⟨z, hz1, hzv⟩ := hz
  refine ⟨(HomologicalComplex.cyclesMap c k).hom z, ?_, ?_⟩
  · rw [hcyc, hz1, map_add, hinl, hinr, map_neg]
  · rw [← huq]
    change S (val0 ((HomologicalComplex.homologyMap c' k).hom _)) = _
    rw [hH, hzv]
    exact sectionsMap_oneSection O0 O1 R σ θ hθsec ω0 hω0 ω1 hω1 fun y => hinv _ _ _

end Class

end AugAction

open AugAction

/-- **The action of `H` preserves the fundamental class condition** (Pardon,
arXiv:1309.2370v6, Definition 7.5.3 (iv) and Remark 7.5.4).  The action on the relative cochains
lifts to the boundary cochains, and it carries representatives of the fundamental section over
`t` to representatives of the fundamental section over `g t`. -/
theorem augActionClass :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    (relF : FModule (SuperComplex R) P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) P)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (bdArrow : bdF ⟶ relF)
    (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t)),
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
    (∀ g t, ResolutionPinning.IsPinnedAct Atl (Resolution.incIdx e) hc data coh g t
      (relIso t) (relIso (F.gen.triple g t)) (relA g t)) →
    (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))) →
    (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))) →
    ∀ (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
    (∀ (t : FlowTriple P) (h : F.X.Supp t), Function.Bijective (val t h) ∧
      ResolutionPinning.ConePinned data
          (FModule.Strata.top F.X t h)
          (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
          (ω.O t (FModule.Strata.top F.X t h))
          (ω.isOrientation t (FModule.Strata.top F.X t h))
          (Resolution.incIdx e t (FModule.Strata.top F.X t h))
          (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
            (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
          (bdArrow.app t) (FreeResolution.cochainDegree t)
          (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
            ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
            (FreeResolution.cochainDegree t) rfl)
          (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
            ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
            (FreeResolution.cochainDegree t) rfl)
          (val t h) ∧
      ∀ val' : (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R),
        ResolutionPinning.ConePinned data
            (FModule.Strata.top F.X t h)
            (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
            (ω.O t (FModule.Strata.top F.X t h))
            (ω.isOrientation t (FModule.Strata.top F.X t h))
            (Resolution.incIdx e t (FModule.Strata.top F.X t h))
            (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
              (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
            (bdArrow.app t) (FreeResolution.cochainDegree t)
            (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
              (FreeResolution.cochainDegree t) rfl)
            (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
              (FreeResolution.cochainDegree t) rfl)
            val' → val' = val t h) →
    ∀ (g : H) (t : FlowTriple P) (h : F.X.Supp t) (h' : F.X.Supp (F.gen.triple g t)),
      ∃ bdA : bdF.obj t ⟶ bdF.obj (F.gen.triple g t),
        bdA ≫ bdArrow.app (F.gen.triple g t) = bdArrow.app t ≫ relA g t ∧
        ∀ (x : (relF.obj t).X (FreeResolution.cochainDegree t))
          (μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
          (∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
            ((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z =
              ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
                  (FreeResolution.cochainDegree t) (by omega)).hom (-(μ)) +
                ((CochainComplex.mappingCone.inr (bdArrow.app t)).f (FreeResolution.cochainDegree t)).hom x ∧
            val t h (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
                (FreeResolution.cochainDegree t)).hom z) =
              GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h)) →
          ∀ (x' : (relF.obj (F.gen.triple g t)).X (FreeResolution.cochainDegree (F.gen.triple g t)))
            (μ' : (bdF.obj (F.gen.triple g t)).X
              (FreeResolution.cochainDegree (F.gen.triple g t) + 1)),
            HEq x' (((relA g t).f (FreeResolution.cochainDegree t)).hom x) →
            HEq μ' ((bdA.f (FreeResolution.cochainDegree t + 1)).hom μ) →
            (∃ z : (CochainComplex.mappingCone (bdArrow.app (F.gen.triple g t))).cycles (FreeResolution.cochainDegree (F.gen.triple g t)),
              ((CochainComplex.mappingCone (bdArrow.app (F.gen.triple g t))).iCycles (FreeResolution.cochainDegree (F.gen.triple g t))).hom z =
                ((CochainComplex.mappingCone.inl (bdArrow.app (F.gen.triple g t))).v (FreeResolution.cochainDegree (F.gen.triple g t) + 1)
                    (FreeResolution.cochainDegree (F.gen.triple g t)) (by omega)).hom (-(μ')) +
                  ((CochainComplex.mappingCone.inr (bdArrow.app (F.gen.triple g t))).f (FreeResolution.cochainDegree (F.gen.triple g t))).hom x' ∧
              val (F.gen.triple g t) h' (((CochainComplex.mappingCone (bdArrow.app (F.gen.triple g t))).homologyπ
                  (FreeResolution.cochainDegree (F.gen.triple g t))).hom z) =
                GA.oneSection (ω.O (F.gen.triple g t) (FModule.Strata.top F.X (F.gen.triple g t) h')) R (ω.ω (F.gen.triple g t) h') (ω.ω_section (F.gen.triple g t) h')) := by
  intro Z P H _ F Atl B _ ω subB _ e hc hR hL R _ data _ _ _ _ coh _ _ relF relIso bdF bdIso
    bdArrow relA htop hpin h1 hmul val hval g t h h'
  have htop' : ∀ u, bdArrow.app u ≫ (relIso u).hom =
      (bdIso u).hom ≫ AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh u)) (-u.vdim) := by
    intro u
    rw [← htop u, Iso.hom_inv_id_assoc]
  have hmono : ∀ u, Mono (bdArrow.app u) := by
    intro u
    have := augArrow_shift_mono (coh u) (-u.vdim)
    have : Mono (bdArrow.app u ≫ (relIso u).hom) := by
      rw [htop' u]
      exact mono_comp _ _
    exact mono_of_mono _ (relIso u).hom
  have hact : ∀ (g : H) (u : FlowTriple P), ∃ bdA : bdF.obj u ⟶ bdF.obj (F.gen.triple g u),
      bdArrow.app u ≫ relA g u = bdA ≫ bdArrow.app (F.gen.triple g u) ∧
      ∃ (φ : ChartActFamily data g u)
        (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g u φ) (nat : RelActNatural Atl data φ)
        (er : shiftCx (-u.vdim) (augRel (coh (F.gen.triple g u))) =
          shiftCx (-(F.gen.triple g u).vdim) (augRel (coh (F.gen.triple g u))))
        (eb : shiftCx (-u.vdim) (augBd (coh (F.gen.triple g u))) =
          shiftCx (-(F.gen.triple g u).vdim) (augBd (coh (F.gen.triple g u)))),
        relA g u ≫ (relIso (F.gen.triple g u)).hom = (relIso u).hom ≫
            shiftMap (relActOf Atl data coh φ nat) (-u.vdim) ≫ eqToHom er ∧
          bdA ≫ (bdIso (F.gen.triple g u)).hom = (bdIso u).hom ≫
            shiftMap (bdActOf Atl (Resolution.incIdx e) hc hR hL data g u φ hφ coh nat)
              (-u.vdim) ≫ eqToHom eb := by
    intro g u
    obtain ⟨φ, hφ, nat, hrel⟩ := hpin g u
    have hv : -u.vdim = -(F.gen.triple g u).vdim :=
      (congrArg Neg.neg (ResolutionPullback.Orient.vdim_act F.gen g u)).symm
    have er : shiftCx (-u.vdim) (augRel (coh (F.gen.triple g u))) =
        shiftCx (-(F.gen.triple g u).vdim) (augRel (coh (F.gen.triple g u))) := by rw [hv]
    have eb : shiftCx (-u.vdim) (augBd (coh (F.gen.triple g u))) =
        shiftCx (-(F.gen.triple g u).vdim) (augBd (coh (F.gen.triple g u))) := by rw [hv]
    let bdA : bdF.obj u ⟶ bdF.obj (F.gen.triple g u) := (bdIso u).hom ≫
      shiftMap (bdActOf Atl (Resolution.incIdx e) hc hR hL data g u φ hφ coh nat) (-u.vdim) ≫
      eqToHom eb ≫ (bdIso (F.gen.triple g u)).inv
    have hbd : bdA ≫ (bdIso (F.gen.triple g u)).hom = (bdIso u).hom ≫
        shiftMap (bdActOf Atl (Resolution.incIdx e) hc hR hL data g u φ hφ coh nat) (-u.vdim) ≫
          eqToHom eb := by
      simp only [bdA, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨bdA, ?_, φ, hφ, nat, er, eb, hrel, hbd⟩
    refine (cancel_mono (relIso (F.gen.triple g u)).hom).1 ?_
    have hsq0 := bdActOf_square Atl (Resolution.incIdx e) hc hR hL data g u φ hφ coh nat
    calc (bdArrow.app u ≫ relA g u) ≫ (relIso (F.gen.triple g u)).hom
        = (bdArrow.app u ≫ (relIso u).hom) ≫
            shiftMap (relActOf Atl data coh φ nat) (-u.vdim) ≫ eqToHom er := by
          rw [Category.assoc, hrel, Category.assoc]
      _ = (bdIso u).hom ≫ (shiftMap (augArrow (coh u)) (-u.vdim) ≫
            shiftMap (relActOf Atl data coh φ nat) (-u.vdim)) ≫ eqToHom er := by
          rw [htop' u]
          simp only [Category.assoc]
      _ = (bdIso u).hom ≫ (shiftMap (bdActOf Atl (Resolution.incIdx e) hc hR hL data g u φ hφ
              coh nat) (-u.vdim) ≫
            shiftMap (augArrow (coh (F.gen.triple g u))) (-u.vdim)) ≫ eqToHom er := by
          rw [← shiftMap_comp, ← shiftMap_comp, hsq0]
      _ = (bdIso u).hom ≫ shiftMap (bdActOf Atl (Resolution.incIdx e) hc hR hL data g u φ hφ
              coh nat) (-u.vdim) ≫ eqToHom eb ≫
            shiftMap (augArrow (coh (F.gen.triple g u))) (-(F.gen.triple g u).vdim) := by
          rw [shiftMap_eqToHom_comm (augArrow (coh (F.gen.triple g u))) _ _ hv eb er]
          simp only [Category.assoc]
      _ = (bdA ≫ (bdIso (F.gen.triple g u)).hom) ≫
            shiftMap (augArrow (coh (F.gen.triple g u))) (-(F.gen.triple g u).vdim) := by
          rw [hbd]
          simp only [Category.assoc]
      _ = (bdA ≫ bdArrow.app (F.gen.triple g u)) ≫ (relIso (F.gen.triple g u)).hom :=
          (Category.assoc _ _ _).trans ((congrArg (fun m => bdA ≫ m)
            (htop' (F.gen.triple g u)).symm).trans (Category.assoc _ _ _).symm)
  obtain ⟨bdA, hsqA, φ, hφ, nat, er, eb, hrel, hbd⟩ := hact g t
  have ht : F.gen.triple g⁻¹ (F.gen.triple g t) = t := by
    rw [← GeneratorAction.triple_mul, inv_mul_cancel, GeneratorAction.triple_one]
  have hrinv := action_inverse F.gen (fun u => relF.obj u) relA h1 hmul g t ht
  set relA' := relA g⁻¹ (F.gen.triple g t) ≫ eqToHom (congrArg (fun u => relF.obj u) ht)
    with hrelA'
  obtain ⟨bdB, hsqB, _⟩ := hact g⁻¹ (F.gen.triple g t)
  set bdA' := bdB ≫ eqToHom (congrArg (fun u => bdF.obj u) ht) with hbdA'
  have hnat : ∀ (s : FlowTriple P) (hs : s = t),
      bdArrow.app s ≫ eqToHom (congrArg (fun u => relF.obj u) hs) =
        eqToHom (congrArg (fun u => bdF.obj u) hs) ≫ bdArrow.app t := by
    intro s hs
    subst hs
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hsq' : bdArrow.app (F.gen.triple g t) ≫ relA' = bdA' ≫ bdArrow.app t := by
    rw [hrelA', hbdA', ← Category.assoc, hsqB, Category.assoc, hnat _ ht, Category.assoc]
  have hbdinv : bdA ≫ bdA' = 𝟙 _ := by
    have := hmono t
    refine (cancel_mono (bdArrow.app t)).1 ?_
    rw [Category.assoc, ← hsq', ← Category.assoc, ← hsqA, Category.assoc, hrinv.1,
      Category.comp_id, Category.id_comp]
  refine ⟨bdA, hsqA.symm, fun x μ hz x' μ' hx' hμ' => ?_⟩
  have hs0 : (FModule.Strata.top F.X t h).codim = 0 :=
    (FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl
  have hs1' : (FModule.Strata.top F.X (F.gen.triple g t) h').codim = 0 :=
    (FModule.Strata.codim_eq_zero_iff _ _ h' _).mpr rfl
  have hs1 : FModule.Strata.top F.X (F.gen.triple g t) h' =
      F.strataAct g (FModule.Strata.top F.X t h) :=
    (ResolutionPullback.Orient.strataAct_top Atl g t h).symm
  exact class_step Atl (Resolution.incIdx e) hc hR hL data coh g t φ hφ nat
    (FModule.Strata.top F.X t h) hs0 _ hs1 hs1' (FreeResolution.cochainDegree t)
    (FreeResolution.cochainDegree (F.gen.triple g t)) rfl rfl (bdArrow.app t)
    (bdArrow.app (F.gen.triple g t)) (bdIso t) (relIso t) (bdIso _) (relIso _) (relA g t) bdA
    er eb hrel hbd hsqA bdA' relA' hbdinv hrinv.1 hsq'
    (ω.O t _) (ω.isOrientation t _) (ω.ω t h) (ω.ω_section t h)
    (ω.O (F.gen.triple g t) _) (ω.isOrientation (F.gen.triple g t) _)
    (ω.ω (F.gen.triple g t) h') (ω.ω_section (F.gen.triple g t) h')
    (fun x₀ x1 hx1 => (ω.θ g t h x₀).trans (fiberCongr (ω.O (F.gen.triple g t) _)
      (Subtype.ext hx1.symm)))
    (fun x₀ x1 hx1 => by
      change fiberCongr _ _ (ω.θ g t h x₀ (ω.ω t h x₀)) = _
      rw [ω.invariant]
      exact fiberCongr_section _ (ω.ω (F.gen.triple g t) h') _)
    (fun x₀ I1 y hf I' hI' f hf1 hf2 x1 hx1 hf' ψ hψ1 hψ2 hψ3 v w w' hp =>
      ω.theta_pinned.theta_value g t h x₀ I1 y hf I' hI' f hf1 hf2 x1 hx1 hf' ψ hψ1 hψ2 hψ3 v
        _ (fiberCongr_heq _ _ _).symm w w' hp)
    (fun K ν hν K' μ₁ Hμ => ω.theta_pinned.theta_section g t h K ν hν K' μ₁ fun z => by
      obtain ⟨x₁, hz₁, ez⟩ := Hμ z
      exact ⟨x₁, hz₁.symm, by rw [ez]; exact fiberCongr_heq _ _ _⟩)
    (val t h) (val (F.gen.triple g t) h') (hval t h).2.1 (hval (F.gen.triple g t) h').2.2
    x μ hz x' μ' hx' hμ'

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
