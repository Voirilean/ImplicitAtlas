import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Rep
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Slices
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Scalar
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Translate
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Dimension
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Finset

/-!
# Point values under `faceComponent` (Pardon, Lemma 4.3.2 and (4.2.14))
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap rho_heq kap kap_symm_heq)
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar (castSp castSp_heq obs_gen)
open scoped TensorProduct Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral

section Algebra

variable (R : Type) [CommRing R]

theorem cancel_tensor {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (u : N) (hu : Function.Bijective (fun r : R => r • u)) (a b : M)
    (h : a ⊗ₜ[R] u = b ⊗ₜ[R] u) : a = b := by
  let β : R ≃ₗ[R] N := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N u) hu
  have h1 := congrArg (fun t => TensorProduct.rid R M
    (TensorProduct.map LinearMap.id β.symm.toLinearMap t)) h
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul] at h1
  have e1 : β.symm u = 1 := by
    rw [β.symm_apply_eq]
    exact (one_smul R u).symm
  rwa [e1, one_smul, one_smul] at h1

theorem cls_of_iCycles (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (c : K.X n)
    (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0) (z : K.cycles n)
    (e : (K.iCycles n).hom z = c) : DiagPoint.cls K n c hc = (K.homologyπ n).hom z := by
  unfold DiagPoint.cls
  exact congrArg _ (DiagPoint.iCycles_inj K n ((DiagPoint.iCycles_lift K n c hc).trans e.symm))

theorem homologyMap_comp_apply {K L M : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (g : L ⟶ M) (n : ℕ) (a : K.homology n) :
    (HomologicalComplex.homologyMap (f ≫ g) n).hom a =
      (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom a) := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

theorem eqToHom_homologyMap {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) {n m : ℕ}
    (h : n = m) :
    eqToHom (congrArg (fun k => K.homology k) h) ≫ HomologicalComplex.homologyMap f m =
      HomologicalComplex.homologyMap f n ≫ eqToHom (congrArg (fun k => L.homology k) h) := by
  subst h
  simp

theorem extend_inv_regrade {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) {s s' : ℤ}
    (hs : s = s') {n m : ℕ} (hnm : n = m) (hN : (chainIndex s).f n = 0)
    (hN' : (chainIndex s').f m = 0) :
    (K.extendHomologyIso (chainIndex s) hN).inv ≫ HomologicalComplex.homologyMap
        ((HA.regradeFunctor R s).map f ≫
          eqToHom (congrArg (fun k => (HA.regradeFunctor R k).obj L) hs)) 0 =
      HomologicalComplex.homologyMap f n ≫ eqToHom (congrArg (fun k => L.homology k) hnm) ≫
        (L.extendHomologyIso (chainIndex s') hN').inv := by
  subst hs
  subst hnm
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  change _ ≫ HomologicalComplex.homologyMap (HomologicalComplex.extendMap f (chainIndex s)) 0 = _
  have key : (K.extendCyclesIso (chainIndex s) hN).inv ≫
        HomologicalComplex.cyclesMap (HomologicalComplex.extendMap f (chainIndex s)) 0 =
      HomologicalComplex.cyclesMap f n ≫ (L.extendCyclesIso (chainIndex s) hN').inv := by
    rw [← cancel_mono ((L.extend (chainIndex s)).iCycles 0)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.extendCyclesIso_inv_iCycles,
      HomologicalComplex.extendCyclesIso_inv_iCycles_assoc,
      HomologicalComplex.extendMap_f f (chainIndex s) hN, Iso.inv_hom_id_assoc,
      HomologicalComplex.cyclesMap_i_assoc]
  rw [← cancel_epi (K.homologyπ n), ← Category.assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_inv, Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, key, Category.assoc,
    ← HomologicalComplex.homologyπ_extendHomologyIso_inv, ← Category.assoc,
    ← HomologicalComplex.homologyπ_naturality, Category.assoc]

theorem regrade_rep (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (n : ℕ) (j : ℤ)
    (hk : (chainIndex m).f n = j) (z : (K.extend (chainIndex m)).X j) (c : K.cycles n)
    (hc : (K.iCycles n).hom c = (K.extendXIso (chainIndex m) hk).hom.hom z) :
    ∃ zc : (K.extend (chainIndex m)).cycles j,
      ((K.extend (chainIndex m)).iCycles j).hom zc = z ∧
      ((K.extend (chainIndex m)).homologyπ j).hom zc =
        (K.extendHomologyIso (chainIndex m) hk).inv.hom ((K.homologyπ n).hom c) := by
  refine ⟨(K.extendCyclesIso (chainIndex m) hk).inv.hom c, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom
      (HomologicalComplex.extendCyclesIso_inv_iCycles K (chainIndex m) hk) c).trans ?_
    change (K.extendXIso (chainIndex m) hk).inv.hom ((K.iCycles n).hom c) = z
    rw [hc]
    exact Iso.hom_inv_id_apply (K.extendXIso (chainIndex m) hk) z
  · exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_extendHomologyIso_inv K (chainIndex m) hk) c).symm

theorem extendXIso_castX (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (n : ℕ) (j : ℤ)
    (h : (chainIndex m).f n = j) (w : (K.extend (chainIndex m)).X ((chainIndex m).f n)) :
    (K.extendXIso (chainIndex m) h).hom.hom (HA.castX (K.extend (chainIndex m)) h w) =
      (K.extendXIso (chainIndex m) rfl).hom.hom w := by
  subst h
  rfl

theorem castX_castX (C : HA.ComplexOf R) {a b : ℤ} (h : a = b) (h' : b = a) (w : C.X a) :
    HA.castX C h' (HA.castX C h w) = w := by
  subst h
  rfl

theorem fund_cycle {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι)
    (C : Finset ι) (z : (vectorMinus R L C).X 0) (hz : CycleProduct.IsFund R L C z) :
    ∃ (zc : (vectorMinus R L C).cycles 0)
      (t : (vectorChains R L C).homology (GA.dimE L C))
      (hk : (chainIndex (GA.dimE L C : ℤ)).f (GA.dimE L C) = 0),
      IsVectorFundamental R L C t ∧ ((vectorMinus R L C).iCycles 0).hom zc = z ∧
        ((vectorMinus R L C).homologyπ 0).hom zc =
          (((vectorChains R L C).extendHomologyIso (chainIndex (GA.dimE L C : ℤ)) hk).inv).hom
            t := by
  obtain ⟨_, c, hc, hf⟩ := hz
  have hk : (chainIndex (GA.dimE L C : ℤ)).f (GA.dimE L C) = 0 := by
    show (GA.dimE L C : ℤ) - (GA.dimE L C : ℤ) = 0
    omega
  have h0 : (0 : ℤ) = (chainIndex (GA.dimE L C : ℤ)).f (GA.dimE L C) := hk.symm
  have hc' : ((vectorChains R L C).iCycles (GA.dimE L C)).hom c =
      ((vectorChains R L C).extendXIso (chainIndex (GA.dimE L C : ℤ)) hk).hom.hom z := by
    refine hc.trans ?_
    have e1 := extendXIso_castX R (vectorChains R L C) (GA.dimE L C : ℤ) (GA.dimE L C) 0 hk
      (HA.castX (vectorMinus R L C) h0 z)
    refine Eq.trans ?_ (e1.symm.trans ?_)
    · rfl
    · exact congrArg _ (castX_castX R (vectorMinus R L C) h0 hk z)
  obtain ⟨zc, h1, h2⟩ := regrade_rep R (vectorChains R L C) (GA.dimE L C : ℤ) (GA.dimE L C) 0 hk
    z c hc'
  exact ⟨zc, _, hk, hf, h1, h2⟩

theorem tensorCycle_natural {C C' V : HA.ComplexOf R} (f : C ⟶ C') (z : V.X 0)
    (hz : (V.d 0 1).hom z = 0) :
    f ≫ tensorCycle C' V z hz = tensorCycle C V z hz ≫ HA.tensorMap f (𝟙 V) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (HA.tensorMapAux_in f (𝟙 V) i i 0 (add_zero i) x z).symm

theorem heq_pointCross {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (l : HA.RelativeShuffleLeibniz R) (u : U) (v : V) {p p' q q' : ℕ} (hp : p = p') (hq : q = q')
    (a : HA.pointH R u p) (a' : HA.pointH R u p') (ha : HEq a a') (b : HA.pointH R v q)
    (b' : HA.pointH R v q') (hb : HEq b b') :
    HEq (HA.pointCross R l u v p q (a ⊗ₜ[R] b)) (HA.pointCross R l u v p' q' (a' ⊗ₜ[R] b')) := by
  subst hp
  subst hq
  rw [eq_of_heq ha, eq_of_heq hb]

theorem heq_smul_of_heq {A B : ModuleCat.{0} R} (h : A = B) (a : A) (b : B) (hab : HEq a b)
    (r : R) : HEq (r • a) (r • b) := by
  subst h
  rw [eq_of_heq hab]

theorem dep_congr {α : Type} {β : α → Type} (f : ∀ a, β a) {a a' : α} (h : a = a') :
    HEq (f a) (f a') := by
  subst h
  rfl

end Algebra

section Geometry

variable (R : Type) [CommRing R]

theorem ref_homeo {X Z ι μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [DecidableEq ι] [DecidableEq μ] {d d' : ℤ}
    (A : GA.Atlas X ι d) (pA : GA.Atlas Z μ d') (f : ι → μ)
    (h : ∀ I, A.charts.space I ≃ₜ pA.charts.space (I.image f)) (i : X → Z)
    (hr : IsRestriction A.toPre pA.toPre f (fun x z => z = i x) h) : ∃ t : X ≃ₜ Z, i = t := by
  refine ⟨A.base.trans ((h ∅).trans
    ((castSp pA (Finset.image_empty f)).trans pA.base.symm)), funext fun x => ?_⟩
  change i x = pA.base.symm (castSp pA (Finset.image_empty f) (h ∅ (A.base x)))
  rw [← pA.base.symm_apply_apply (i x)]
  refine congrArg (fun w => pA.base.symm w) (eq_of_heq ?_)
  have hb : HEq (h ∅ (A.base x)) (pA.base (i x)) := hr.2.2.2.2.2.2.2.2.2.2 x (i x) rfl
  exact hb.symm.trans (castSp_heq pA _ _).symm

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι]
  [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R)

theorem rep_of_slice (K : KSet X) (I : Finset ι) (n : ℕ) (hN : (chainIndex (chainShift A)).f n = 0)
    (b : (sliceChains A R I K).X n)
    (hb : (sliceChains A R I K).d n ((ComplexShape.down ℕ).next n) b = 0) :
    ∃ zx : ((virtualRel A R h).obj K).cycles 0,
      (((virtualRel A R h).obj K).iCycles 0).hom zx =
        ((HA.vertexIncl (relDiagram A R h K) I).f 0).hom
          (((twistedChains A R I I K).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I K).f n).hom b)) := by
  obtain ⟨zc, h1, _⟩ := Stokes.ext_inv_cls (twistedChains A R I I K) (chainShift A) n hN _
    (DiagPoint.map_cycle _ _ (sliceChainMap A R I K) b hb)
  exact ⟨HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h K) I) 0 zc,
    (LongExact.iCycles_map _ 0 zc).trans
      (congrArg (fun t => ((HA.vertexIncl (relDiagram A R h K) I).f 0).hom t) h1)⟩

theorem rep_class (K : KSet X) (I : Finset ι) (n : ℕ) (hN : (chainIndex (chainShift A)).f n = 0)
    (b : (sliceChains A R I K).X n)
    (hb : (sliceChains A R I K).d n ((ComplexShape.down ℕ).next n) b = 0)
    (zx : ((virtualRel A R h).obj K).cycles 0)
    (hzx : (((virtualRel A R h).obj K).iCycles 0).hom zx =
      ((HA.vertexIncl (relDiagram A R h K) I).f 0).hom
        (((twistedChains A R I I K).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I K).f n).hom b))) :
    (((virtualRel A R h).obj K).homologyπ 0).hom zx =
      (relVertexClass A R h I K n hN).hom
        ((HomologicalComplex.homologyMap (sliceChainMap A R I K) n).hom
          (DiagPoint.cls _ n b hb)) := by
  obtain ⟨zc, h1, h2⟩ := Stokes.ext_inv_cls (twistedChains A R I I K) (chainShift A) n hN _
    (DiagPoint.map_cycle _ _ (sliceChainMap A R I K) b hb)
  have e : zx = HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h K) I) 0 zc := by
    apply LongExact.iCycles_injective 0
    refine hzx.trans (Eq.trans ?_ (LongExact.iCycles_map _ 0 zc).symm)
    exact congrArg (fun t => ((HA.vertexIncl (relDiagram A R h K) I).f 0).hom t) h1.symm
  rw [e, DiagPoint.map_cls _ _ _ b hb (DiagPoint.map_cycle _ _ _ b hb)]
  refine (LongExact.map_π (HA.vertexIncl (relDiagram A R h K) I) 0 zc).symm.trans ?_
  exact congrArg (fun u => (HomologicalComplex.homologyMap
    (HA.vertexIncl (relDiagram A R h K) I) 0).hom u) h2.symm

theorem evalChains_smul (L : GA.Labels.{0, 0} ι) (J : Finset ι)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C)) (ω : GA.ObsLine L J R)
    (r : R) : evalChains L J C ρ (r • ω) = r • evalChains L J C ρ ω := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (TensorProduct.rid R (C.X n)) (TensorProduct.map LinearMap.id
      (Module.Dual.eval R (GA.ObsLine L J R) (r • ω)) (fixedVal R L J C ρ n z)) =
    r • (TensorProduct.rid R (C.X n)) (TensorProduct.map LinearMap.id
      (Module.Dual.eval R (GA.ObsLine L J R) ω) (fixedVal R L J C ρ n z))
  rw [map_smul, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul]

theorem evalChains_comp_smul (L : GA.Labels.{0, 0} ι) (J : Finset ι)
    (C D : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C)) (ω : GA.ObsLine L J R)
    (r : R) (g : C ⟶ D) (n : ℕ) (b : (fixedChains R L J C ρ).X n) :
    ((evalChains L J C ρ (r • ω) ≫ g).f n).hom b =
      r • ((evalChains L J C ρ ω ≫ g).f n).hom b := by
  change (g.f n).hom (((evalChains L J C ρ (r • ω)).f n).hom b) =
    r • (g.f n).hom (((evalChains L J C ρ ω).f n).hom b)
  rw [evalChains_smul]
  exact map_smul (g.f n).hom r _

theorem obsCross_smul (u : GA.NormalProductLaws A R) (I : Finset ι) (r : R)
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R) :
    obsCross A R u I (r • w) v = r • obsCross A R u I w v := by
  unfold obsCross
  rw [← TensorProduct.smul_tmul', map_smul]

end Geometry

section Forward

variable (R : Type) [CommRing R] {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (Φ : Fwd P Q)
  (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

theorem vertexClass_phiZ (I : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') {n m : ℕ}
    (hnm : n = m) (hN : (chainIndex (chainShift P)).f n = 0)
    (hN' : (chainIndex (chainShift Q)).f m = 0)
    (a : (twistedChains P R I I Z).homology n) :
    (HomologicalComplex.homologyMap (phiZ Φ R hP hQ Z Z' hZ) 0).hom
        ((relVertexClass P R hP I Z n hN).hom a) =
      (relVertexClass Q R hQ (emb Φ I) Z' m hN').hom
        ((eqToHom (congrArg (fun k => (twistedChains Q R (emb Φ I) (emb Φ I) Z').homology k)
          hnm)).hom
          ((HomologicalComplex.homologyMap (twisted Φ R I I Z Z' hZ) n).hom a)) := by
  have key : relVertexClass P R hP I Z n hN ≫
        HomologicalComplex.homologyMap (phiZ Φ R hP hQ Z Z' hZ) 0 =
      HomologicalComplex.homologyMap (twisted Φ R I I Z Z' hZ) n ≫
        eqToHom (congrArg (fun k => (twistedChains Q R (emb Φ I) (emb Φ I) Z').homology k) hnm) ≫
        relVertexClass Q R hQ (emb Φ I) Z' m hN' := by
    have h1 := extend_inv_regrade R (twisted Φ R I I Z Z' hZ)
      (show chainShift P = chainShift Q from Φ.toAtlasMap.total_eq) hnm hN hN'
    unfold relVertexClass
    rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, phiZ_vertex,
      HomologicalComplex.homologyMap_comp, ← Category.assoc]
    refine (congrArg (fun k => k ≫ HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram Q R hQ Z') (emb Φ I)) 0) h1).trans ?_
    simp only [Category.assoc]
  exact ConcreteCategory.congr_hom key a

end Forward

theorem proved : FaceComponentValueStatement := by
  intro X Y Z Z' ι κ μ μ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e d' e' R _ P Q hP hQ S _ hS
    hQS φ hhomeo hobs z hz pA O eA heA hloA fA mA iA hrefA pB O' eB heB hloB fB mB iB hrefB fP mP
    hfP hmP x x' hbase sA sB hagree uP uQ y0 hy0
  obtain ⟨hA, hmA, hrA⟩ := hrefA
  obtain ⟨hB, hmB, hrB⟩ := hrefB
  obtain ⟨tA, rfl⟩ := ref_homeo P pA fA hA iA hrA
  obtain ⟨tB, rfl⟩ := ref_homeo Q pB fB hB iB hrB
  have hdA : d = d' := reference_dim P pA fA hA _ hrA x
  have hdB : e = e' := reference_dim Q pB fB hB _ hrB x'
  have hde : d = e := φ.dim_eq
  subst hdA
  subst hdB
  subst hde
  -- the forward map
  have h0 : ∀ a : ι, a ∈ (∅ : Finset ι) ↔ φ.idx a ∈ (∅ : Finset ↥S) := by simp
  let Φ : Fwd P (Q.restrict S hS) :=
    { toAtlasMap := φ
      σ := P.base.trans (((hhomeo ∅ ∅ h0).1.homeomorph _).trans (Q.restrict S hS).base.symm)
      foot_of := foot_of_injective φ (fun I K h => (hhomeo I K h).1.injective)
      base := fun _ _ => ((Q.restrict S hS).base.apply_symm_apply _).symm }
  have hσ : Φ.σ x = x' := by
    apply (Q.restrict S hS).base.injective
    rw [← Φ.base h0 x]
    exact eq_of_heq (hbase h0)
  have hZ : Corr Φ (pointK x) (pointK x') := fun w => by
    show Φ.σ w ∈ ({x'} : Set Y) ↔ w ∈ ({x} : Set X)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, ← hσ]
    exact Φ.σ.injective.eq_iff
  have hZ0 : Corr Φ (fullSupport X) (fullSupport Y) := fun _ =>
    Iff.intro (fun _ => trivial) (fun _ => trivial)
  -- references
  obtain ⟨hloP, OP, eP, heP, θP, _, hPgen⟩ :=
    refScalar P pA fA tA hA hrA R hP O eA heA hloA mA hmA
  obtain ⟨hloQ, OQ, eQ, heQ, θQ, hQval, _⟩ :=
    refScalar Q pB fB tB hB hrB R hQ O' eB heB hloB mB hmB
  obtain ⟨I, y, p, hy, hag⟩ := hagree
  obtain ⟨w0, hw0, hgen⟩ := hPgen x I y p hy
  obtain ⟨c0, hc0⟩ := hgen sA
  have hcB := (hag w0 c0).1 hc0
  obtain ⟨zP, hzPres, hzPval⟩ := hy0
  -- representative on the source
  obtain ⟨jaP, hjaP, -⟩ :=
    (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved X ι d P R hP OP hloP uP eP heP).2
  obtain ⟨hN, b, hb, zx, hzx, hcls, hζ⟩ := exists_rel_rep P R hP (LongExact.cone_data P R hP)
    OP uP eP jaP heP hloP hjaP x I y p hy zP
  have hvalP : ∀ (r : R) (v : GA.ObsLine P.lab (Finset.univ \ I) R),
      (HomologicalComplex.homologyMap
          (evalChains P.lab Finset.univ _ (sliceChainAct P R I (pointK x))
              (obsCross P R uP I (r • w0) v) ≫
            toPoint (sliceSupport P I (pointK x)) (y, 0)
              (slice_point_mem P I (pointK x) x (Set.mem_singleton x) y p))
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom (DiagPoint.cls _ _ b hb) =
        r • HA.pointCross R uP.leibniz y (0 : GA.E P.lab (Finset.univ \ I)) (GA.regDim P I)
          (GA.dimE P.lab (Finset.univ \ I)) (c0 ⊗ₜ[R] v) := by
    intro r v
    obtain ⟨ζ, hζ1⟩ := hζ w0 v
    have h1 := hzPval I y p hy hN b zx hzx hcls w0 c0 hc0 v ζ hζ1
    refine (DiagPoint.map_cls _ _ _ b hb (DiagPoint.map_cycle _ _ _ b hb)).trans ?_
    refine (cls_of_iCycles R _ _ _ _ (r • ζ) ?_).trans ?_
    · rw [map_smul, hζ1, obsCross_smul]
      exact (evalChains_comp_smul R _ _ _ _ _ _ r _ _ b).symm
    · rw [map_smul, h1]
  -- the transported chart
  let τ : C(P.Regular I, Q.Regular (GA.upSet S (emb Φ I))) := regMap Φ I
  have pQ' : GA.Foot (Q.restrict S hS).transitions ∅ (emb Φ I) (regMap Φ I y).val
      ((Q.restrict S hS).base x') := by
    have h1 := φ.chart_foot ∅ ∅ h0 I (emb Φ I) (memEmb Φ I) _ _ p
    rw [← hσ, ← Φ.base h0 x]
    exact h1
  have pQ : GA.Foot Q.transitions ∅ (GA.upSet S (emb Φ I)) (τ y).val (Q.base x') :=
    ImplicitAtlas.Full.VA.restrict_foot Q S hS pQ'
  have hyQ' : (regMap Φ I y).val ∉ (Q.restrict S hS).charts.bd (emb Φ I) := fun h =>
    hy (((hhomeo I _ (memEmb Φ I)).2 y.val).2 h)
  have hyQ : (τ y).val ∉ Q.charts.bd (GA.upSet S (emb Φ I)) := hyQ'
  -- obstruction spaces
  let ψ : GA.E P.lab I ≃ₜ GA.E Q.lab (GA.upSet S (emb Φ I)) :=
    (obsEq (finI Φ I)).toHomeomorph.trans (ImplicitAtlas.Full.VA.reindex Q.lab S (emb Φ I))
  have hψ0 : ψ 0 = 0 := by
    change ImplicitAtlas.Full.VA.reindex Q.lab S (emb Φ I) (obsEq (finI Φ I) 0) = 0
    rw [map_zero]
    rfl
  have hψm : Set.MapsTo ψ {0}ᶜ {0}ᶜ := fun u hu hh =>
    hu (Set.mem_singleton_iff.mpr
      (ψ.injective ((Set.mem_singleton_iff.mp hh).trans hψ0.symm)))
  have hψ : ∀ (v : GA.E P.lab I) (b' : ↥(GA.upSet S (emb Φ I))),
      ∃ a : ↥I, fP a.1 = fB b'.1 ∧ HEq (ψ v b') (v a) := by
    intro v b'
    obtain ⟨hbS, hbK⟩ := GA.mem_upSet.1 b'.property
    have ha : Φ.idx.symm ⟨b'.val, hbS⟩ ∈ I :=
      (memEmb Φ I _).2 (by rw [Φ.idx.apply_symm_apply]; exact hbK)
    refine ⟨⟨_, ha⟩, ?_, ?_⟩
    · rw [hfP]
      change fB (φ.idx (φ.idx.symm ⟨b'.val, hbS⟩)).val = fB b'.val
      rw [φ.idx.apply_symm_apply]
    · have e1 : (finI Φ I).idx ⟨_, ha⟩ = ⟨⟨b'.val, hbS⟩, hbK⟩ :=
        Subtype.ext (Φ.idx.apply_symm_apply _)
      change HEq (obsEq (finI Φ I) v ⟨⟨b'.val, hbS⟩, hbK⟩) (v ⟨_, ha⟩)
      refine (dep_congr (obsEq (finI Φ I) v) e1.symm).trans ?_
      rw [obsEq_apply]
      exact hobs _ _
  have hdim : GA.dimE P.lab I = GA.dimE Q.lab (GA.upSet S (emb Φ I)) :=
    (dimE_eq (finI Φ I)).trans (ImplicitAtlas.Full.VA.dimE_restrict Q.lab S (emb Φ I))
  have hnQ : GA.regDim P I = GA.regDim Q (GA.upSet S (emb Φ I)) := by
    unfold GA.regDim
    rw [hdim]
  -- reference chart of the source in `pB`
  have hT : I.image fP = (GA.upSet S (emb Φ I)).image fB := by
    have hJ : GA.upSet S (emb Φ I) = I.image (fun a => (φ.idx a).val) := by
      ext k
      rw [GA.mem_upSet, Finset.mem_image]
      constructor
      · rintro ⟨hk, hh⟩
        refine ⟨φ.idx.symm ⟨k, hk⟩,
          (memEmb Φ I _).2 (by rw [Φ.idx.apply_symm_apply]; exact hh), ?_⟩
        rw [φ.idx.apply_symm_apply]
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(φ.idx a).property, (memEmb Φ I a).1 ha⟩
    rw [hJ, Finset.image_image]
    exact Finset.image_congr (fun a _ => hfP a)
  have hgT : ∀ a : ↥I, fP a.1 ∈ (GA.upSet S (emb Φ I)).image fB := fun a =>
    hT ▸ Finset.mem_image_of_mem fP a.2
  let mP' : C(P.charts.space I, pB.charts.space ((GA.upSet S (emb Φ I)).image fB)) :=
    ⟨fun w => mB (GA.upSet S (emb Φ I)) (Φ.chart I _ (memEmb Φ I) w),
      (mB _).continuous.comp (Φ.chart I _ _).continuous⟩
  have hmP' : ∀ w, HEq (mP I w) (mP' w) := fun w => hmP I _ (memEmb Φ I) w
  let χ' : C(Q.Regular (GA.upSet S (emb Φ I)),
      pB.Regular ((GA.upSet S (emb Φ I)).image fB)) :=
    ⟨fun w => ⟨hB _ w.val, (hrB.2.2.2.2.2.1 _ w.val).1 w.property⟩,
      Continuous.subtype_mk ((hB _).continuous.comp continuous_subtype_val) _⟩
  have hχ'0 : ∀ w, (χ' w).val = mB _ w.val := fun w => (hmB _ w.val).symm
  have hinj : Function.Injective (mB (GA.upSet S (emb Φ I))) := fun a b' hab =>
    (hB _).injective (by rw [← hmB, ← hmB]; exact hab)
  have hRV := (refValue_iff_RV R pB O' eB P fP mP (tB x') sB I y hy w0 c0).1 hcB
  have hRV' := RV_cast R pB O' eB P I _ _ hT fP (fun a => Finset.mem_image_of_mem fP a.2) hgT
    (mP I) mP' hmP' (tB x') sB y hy w0 c0 hRV
  have hτm : Set.MapsTo τ {y}ᶜ {τ y}ᶜ := fun w hw hh => by
    apply hw
    have h1 : (τ w).val = (τ y).val := congrArg Subtype.val (Set.mem_singleton_iff.mp hh)
    exact Set.mem_singleton_iff.mpr
      (Subtype.ext ((hhomeo I _ (memEmb Φ I)).1.injective h1))
  have hRVQ := RV_transfer R pB O' eB P Q I (GA.upSet S (emb Φ I)) _ fP hgT fB
    (fun b' => Finset.mem_image_of_mem fB b'.2) mP' (mB _) τ χ' hχ'0 hinj (fun _ => rfl) ψ hψ0
    hψ hdim hnQ (tB x') sB y hy hyQ w0 c0 hψm hτm hRV'
  have hval := hQval x' _ (τ y) pQ hyQ sB _ _
    ((refValue_iff_RV R pB O' eB Q fB mB (tB x') sB _ (τ y) hyQ _ _).2 hRVQ)
  let η := eQ (GA.upSet S (emb Φ I)) x' (τ y) pQ (θQ x' sB)
  have hW : (obsT P Q I _ ψ hψm hdim R).hom w0 =
      obsReindex Q.lab S (emb Φ I) R ((obsLineIso (finI Φ I) R).hom.hom w0) := by
    apply eq_of_heq
    refine HEq.trans (b := HA.pointMap R (0 : GA.E P.lab I)
      (0 : GA.E Q.lab (GA.upSet S (emb Φ I))) (GA.dimE P.lab I) ⟨ψ, ψ.continuous⟩ hψm w0)
      (heq_eqToHom _ _) (HEq.symm ?_)
    refine (rho_heq (A := Q) (S := S) (R := R) (emb Φ I) _).trans ?_
    refine (heq_pointMap rfl rfl (reindexMap Q.lab S (emb Φ I))
      (reindexMap_mapsTo Q.lab S (emb Φ I)) (reindexMap_mapsTo Q.lab S (emb Φ I))
      (dimE_eq (finI Φ I)).symm (obsLineIso_heq (finI Φ I) R w0)).trans ?_
    exact heq_of_eq (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp (R := R)
      (0 : GA.E P.lab I) (0 : GA.E (Q.lab.restrict S) (emb Φ I))
      (0 : GA.E Q.lab (GA.upSet S (emb Φ I))) (GA.dimE P.lab I) (obsMapC (finI Φ I))
      (reindexMap Q.lab S (emb Φ I)) (obsMapC_mapsTo (finI Φ I))
      (reindexMap_mapsTo Q.lab S (emb Φ I)) w0).symm
  have hηW : (eqToHom (GA.chartLine_of_not_bd Q _ (τ y) hyQ R)).hom
        (η (obsReindex Q.lab S (emb Φ I) R ((obsLineIso (finI Φ I) R).hom.hom w0))) =
      (pointT P Q I _ τ y (τ y) hτm hnQ R).hom c0 := by
    rw [← hW]
    exact hval
  have hηpm : HEq (η (obsReindex Q.lab S (emb Φ I) R ((obsLineIso (finI Φ I) R).hom.hom w0)))
      (HA.pointMap R y (regMap Φ I y) (GA.regDim P I) (regMap Φ I) hτm c0) :=
    (heq_eqToHom (GA.chartLine_of_not_bd Q _ (τ y) hyQ R) _).symm.trans
      ((heq_of_eq hηW).trans (heq_eqToHom _ _))
  -- the product
  let u' := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    ↥S Y _ (Q.restrict S hS) R
  obtain ⟨zc, t, hk, ht, hzc, hzt⟩ := fund_cycle R Q.lab (Finset.univ \ GA.upSet S Finset.univ)
    z hz
  have hN1 := Pair.Squares.chainDeg_zero (Q.restrict S hS) (emb Φ I) (regMap Φ I y)
  have hN2 := Pair.Squares.chainDeg_zero Q (GA.upSet S (emb Φ I)) (τ y)
  have hnm : GA.regDim P I + GA.dimE P.lab (Finset.univ \ I) =
      GA.regDim (Q.restrict S hS) (emb Φ I) +
        GA.dimE (Q.restrict S hS).lab (Finset.univ \ emb Φ I) := by
    have h1 : GA.regDim P I = GA.regDim (Q.restrict S hS) (emb Φ I) := by
      unfold GA.regDim
      rw [dimE_eq (finI Φ I)]
    rw [h1, dimE_eq (finC Φ I)]
  let clsb := DiagPoint.cls (sliceChains P R I (pointK x)) _ b hb
  let c := (eqToHom (congrArg (fun k => (sliceChains (Q.restrict S hS) R (emb Φ I) (pointK x')).homology
      k) hnm)).hom
    ((HomologicalComplex.homologyMap (sliceTw Φ R I (pointK x) (pointK x') hZ) _).hom clsb)
  let xc := (HomologicalComplex.cyclesMap
    (phiZ Φ R hP hQS (pointK x) (pointK x') hZ) 0).hom zP
  have hxc : (((virtualRel (Q.restrict S hS) R hQS).obj (pointK x')).homologyπ 0).hom xc =
      (relVertexClass (Q.restrict S hS) R hQS (emb Φ I) (pointK x') _ hN1).hom
        ((HomologicalComplex.homologyMap
          (sliceChainMap (Q.restrict S hS) R (emb Φ I) (pointK x')) _).hom c) := by
    have h1 : (((virtualRel (Q.restrict S hS) R hQS).obj (pointK x')).homologyπ 0).hom xc =
        (HomologicalComplex.homologyMap (phiZ Φ R hP hQS (pointK x) (pointK x') hZ) 0).hom
          ((((virtualRel P R hP).obj (pointK x)).homologyπ 0).hom zP) :=
      (LongExact.map_π (phiZ Φ R hP hQS (pointK x) (pointK x') hZ) 0 zP).symm
    rw [h1, hcls, rep_class R P hP (pointK x) I _ hN b hb zx hzx]
    refine (vertexClass_phiZ R Φ hP hQS I (pointK x) (pointK x') hZ hnm hN hN1 _).trans ?_
    refine congrArg (fun u => (relVertexClass (Q.restrict S hS) R hQS (emb Φ I) (pointK x') _
      hN1).hom u) ?_
    have h3 : HomologicalComplex.homologyMap (sliceTw Φ R I (pointK x) (pointK x') hZ)
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) ≫
          HomologicalComplex.homologyMap
            (sliceChainMap (Q.restrict S hS) R (emb Φ I) (pointK x')) _ =
        HomologicalComplex.homologyMap (sliceChainMap P R I (pointK x)) _ ≫
          HomologicalComplex.homologyMap (twisted Φ R I I (pointK x) (pointK x') hZ) _ := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral.slice_natural]
    have h5 := ConcreteCategory.congr_hom h3.symm clsb
    have h6 := ConcreteCategory.congr_hom (eqToHom_homologyMap R
      (sliceChainMap (Q.restrict S hS) R (emb Φ I) (pointK x')) hnm)
      ((HomologicalComplex.homologyMap (sliceTw Φ R I (pointK x) (pointK x') hZ) _).hom clsb)
    exact (congrArg (fun u => (eqToHom (congrArg (fun k => (twistedChains (Q.restrict S hS) R
      (emb Φ I) (emb Φ I) (pointK x')).homology k) hnm)).hom u) h5).trans h6.symm
  let G := tensorCycle ((virtualRel (Q.restrict S hS) R hQS).obj (pointK x'))
      (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) z hz.1 ≫
    extendVirtualRel Q R hQ S hS hQS (pointK x')
  let zQ := (HomologicalComplex.cyclesMap G 0).hom xc
  have hzQres : (((virtualRel Q R hQ).obj (pointK x')).iCycles 0).hom zQ =
      (((virtualRel Q R hQ).res (fullSupport _) (pointK x') (Set.subset_univ _)).f 0).hom
        (((faceComponent P Q hP hQ S hS hQS φ z hz.1).f 0).hom y0) := by
    have hsq : faceComponent P Q hP hQ S hS hQS φ z hz.1 ≫
          (virtualRel Q R hQ).res (fullSupport Y) (pointK x') (Set.subset_univ _) =
        (virtualRel P R hP).res (fullSupport X) (pointK x) (Set.subset_univ _) ≫
          phiZ Φ R hP hQS (pointK x) (pointK x') hZ ≫ G := by
      have e1 : virtualTransport φ R hP hQS =
          phiZ Φ R hP hQS (fullSupport X) (fullSupport Y) hZ0 := rfl
      have e2 := tensorCycle_natural R ((virtualRel (Q.restrict S hS) R hQS).res (fullSupport Y)
        (pointK x') (Set.subset_univ _))
        (V := vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) z hz.1
      unfold faceComponent
      rw [e1, Category.assoc, Category.assoc,
        ← extendVirtualRel_res Q R hQ S hS hQS (fullSupport Y) (pointK x') (Set.subset_univ _),
        ← Category.assoc (tensorCycle _ _ z hz.1) (HA.tensorMap _ _), ← e2, Category.assoc,
        ← Category.assoc (phiZ Φ R hP hQS _ _ hZ0),
        ← phiZ_res Φ R hP hQS (fullSupport X) (pointK x) (Set.subset_univ _) (fullSupport Y)
          (pointK x') (Set.subset_univ _) hZ0 hZ, Category.assoc]
    have h1 := congrArg (fun f => (f.f 0).hom y0) hsq
    have h2 : (((virtualRel Q R hQ).obj (pointK x')).iCycles 0).hom zQ =
        (G.f 0).hom ((((virtualRel (Q.restrict S hS) R hQS).obj (pointK x')).iCycles 0).hom xc) :=
      LongExact.iCycles_map G 0 xc
    have h3 : (((virtualRel (Q.restrict S hS) R hQS).obj (pointK x')).iCycles 0).hom xc =
        ((phiZ Φ R hP hQS (pointK x) (pointK x') hZ).f 0).hom
          ((((virtualRel P R hP).obj (pointK x)).iCycles 0).hom zP) :=
      LongExact.iCycles_map _ 0 zP
    refine h2.trans (Eq.trans ?_ h1.symm)
    rw [h3, hzPres]
    rfl
  have hzQ : (((virtualRel Q R hQ).obj (pointK x')).iCycles 0).hom zQ =
      ((extendVirtualRel Q R hQ S hS hQS (pointK x')).f 0).hom
        (HA.tensorIn ((virtualRel (Q.restrict S hS) R hQS).obj (pointK x'))
          (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) 0 0 0 (by omega)
          (((((virtualRel (Q.restrict S hS) R hQS).obj (pointK x')).iCycles 0).hom xc) ⊗ₜ[R]
            (((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).iCycles
              0).hom zc))) := by
    rw [hzc]
    exact LongExact.iCycles_map G 0 xc
  obtain ⟨c', hc'1, hc'2⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct.proved
      Y κ _ Q R hQ OQ hloQ eQ heQ S hS uQ u' (emb Φ I) (pointK x') x' (Set.mem_singleton x')
      (regMap Φ I y) pQ' hyQ' hyQ hN1 hN2 c zc t hk ht hzt xc hxc zQ hzQ
  have hprem := hc'2 η (by
    intro w₁ v₁
    obtain ⟨w, rfl⟩ : ∃ w, (obsLineIso (finI Φ I) R).hom.hom w = w₁ :=
      ⟨(obsLineIso (finI Φ I) R).toLinearEquiv.symm w₁,
        (obsLineIso (finI Φ I) R).toLinearEquiv.apply_symm_apply w₁⟩
    obtain ⟨v, rfl⟩ : ∃ v, (obsLineIso (finC Φ I) R).hom.hom v = v₁ :=
      ⟨(obsLineIso (finC Φ I) R).toLinearEquiv.symm v₁,
        (obsLineIso (finC Φ I) R).toLinearEquiv.apply_symm_apply v₁⟩
    obtain ⟨r, hr⟩ := hw0.2 w
    change r • w0 = w at hr
    subst hr
    rw [ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral.obsCross_natural Φ R uP u' I
      (r • w0) v]
    have hsl : sliceIncl Φ I (y, 0) = (regMap Φ I y, 0) := Prod.ext rfl (map_zero (obsEq (finC Φ I)))
    have hreg : Set.MapsTo (regMap Φ I) {y}ᶜ {regMap Φ I y}ᶜ := hτm
    have hobm : Set.MapsTo (obsMapC (finC Φ I)) {0}ᶜ {0}ᶜ := obsMapC_mapsTo (finC Φ I)
    have hfg : Set.MapsTo (sliceIncl Φ I) {(y, 0)}ᶜ {(regMap Φ I y, 0)}ᶜ := by
      intro m hm hh
      apply hm
      have h1 := Set.mem_singleton_iff.mp hh
      refine Set.mem_singleton_iff.mpr (Prod.ext ?_ ?_)
      · have h2 : regMap Φ I m.1 = regMap Φ I y := congrArg Prod.fst h1
        have h3 : (regMap Φ I m.1).val = (regMap Φ I y).val := congrArg Subtype.val h2
        exact Subtype.ext ((hhomeo I _ (memEmb Φ I)).1.injective h3)
      · have h2 : obsEq (finC Φ I) m.2 = 0 := congrArg Prod.snd h1
        exact (obsEq (finC Φ I)).injective (h2.trans (map_zero _).symm)
    have hev := ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral.eval_natural Φ R I (pointK x) (pointK x') hZ (obsCross P R uP I (r • w0) v)
      (y, 0) (slice_point_mem P I (pointK x) x (Set.mem_singleton x) y p) (regMap Φ I y, 0) hsl
      (slice_point_mem (Q.restrict S hS) (emb Φ I) (pointK x') x' (Set.mem_singleton x')
        (regMap Φ I y) pQ') hfg
    have h2 := (homologyMap_comp_apply R _ _
      (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) clsb).symm.trans
      ((ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.homologyMap f
        (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))) hev) clsb).trans
        (homologyMap_comp_apply R _ _ (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) clsb))
    replace h2 := (h2.trans (congrArg _ (hvalP r v))).trans (map_smul _ r _)
    have h3 := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R uP.leibniz y
      (0 : GA.E P.lab (Finset.univ \ I)) (regMap Φ I y)
      (0 : GA.E (Q.restrict S hS).lab (Finset.univ \ emb Φ I)) (regMap Φ I) (obsMapC (finC Φ I))
      hreg hobm hfg (GA.regDim P I) (GA.dimE P.lab (Finset.univ \ I)) c0 v
    replace h2 := h2.trans (congrArg (fun u => r • u) h3)
    beta_reduce at h2
    rw [← map_smul, TensorProduct.smul_tmul'] at h2
    have h4 := ConcreteCategory.congr_hom (eqToHom_homologyMap R
      (evalChains (Q.restrict S hS).lab Finset.univ _
          (sliceChainAct (Q.restrict S hS) R (emb Φ I) (pointK x'))
          ((obsLineIso (finU Φ) R).hom.hom (obsCross P R uP I (r • w0) v)) ≫
        toPoint (sliceSupport (Q.restrict S hS) (emb Φ I) (pointK x')) (regMap Φ I y, 0)
          (slice_point_mem (Q.restrict S hS) (emb Φ I) (pointK x') x' (Set.mem_singleton x')
            (regMap Φ I y) pQ')) hnm)
      ((HomologicalComplex.homologyMap (sliceTw Φ R I (pointK x) (pointK x') hZ)
        (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom clsb)
    apply eq_of_heq
    refine (heq_of_eq h4).trans ((heq_eqToHom _ _).trans ((heq_of_eq h2).trans ?_))
    refine heq_pointCross R uP.leibniz _ _ (by
        unfold GA.regDim
        rw [dimE_eq (finI Φ I)]) (dimE_eq (finC Φ I)) _ _ ?_ _ _
      (obsLineIso_heq (finC Φ I) R v).symm
    refine HEq.symm ?_
    refine (heq_eqToHom _ _).trans ((kap_symm_heq (A := Q) (S := S) hS (emb Φ I) (regMap Φ I y)
      _).trans ?_)
    rw [map_smul, map_smul, map_smul]
    refine heq_smul_of_heq R ?_ _ _ hηpm r
    rw [GA.chartLine_of_not_bd Q _ (τ y) hyQ R]
    unfold GA.interiorLine
    exact congrArg (fun k => HA.pointH R (regMap Φ I y) k) hnQ.symm)
  -- the value of the class of the target
  obtain ⟨jaQ, hjaQ, -⟩ :=
    (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved Y κ _ Q R hQ OQ hloQ uQ eQ heQ).2
  have key : pointValue Q R hQ (LongExact.cone_data Q R hQ) OQ jaQ x' zQ = θQ x' sB := by
    obtain ⟨b', hb', hc'b⟩ := DiagPoint.cls_surj _ _ c'
    obtain ⟨zx', hzx'⟩ := rep_of_slice R Q hQ (pointK x') _ _ hN2 b' hb'
    have hcl' : (((virtualRel Q R hQ).obj (pointK x')).homologyπ 0).hom zQ =
        (((virtualRel Q R hQ).obj (pointK x')).homologyπ 0).hom zx' := by
      rw [rep_class R Q hQ (pointK x') _ _ hN2 b' hb' zx' hzx', ← hc'b]
      exact hc'1
    have hpv : pointValue Q R hQ (LongExact.cone_data Q R hQ) OQ jaQ x' zx' =
        pointValue Q R hQ (LongExact.cone_data Q R hQ) OQ jaQ x' zQ := by
      unfold pointValue
      rw [hcl']
    have hE : ∀ w₂, eQ (GA.upSet S (emb Φ I)) x' (τ y) pQ
        (pointValue Q R hQ (LongExact.cone_data Q R hQ) OQ jaQ x' zQ) w₂ = η w₂ := by
      intro w₂
      obtain ⟨u, uR, _, _, huR⟩ := obs_gen ℤ R Q.lab (Finset.univ \ GA.upSet S (emb Φ I))
      obtain ⟨ζ, hζ'⟩ := lift_cycle (slicePair Q R (GA.upSet S (emb Φ I)) (τ y)) _ _
        (DiagPoint.map_cycle _ _
          (evalChains Q.lab Finset.univ _
              (sliceChainAct Q R (GA.upSet S (emb Φ I)) (pointK x'))
              (obsCross Q R uQ (GA.upSet S (emb Φ I)) w₂ uR) ≫
            toPoint (sliceSupport Q (GA.upSet S (emb Φ I)) (pointK x')) (τ y, 0)
              (slice_point_mem Q (GA.upSet S (emb Φ I)) (pointK x') x' (Set.mem_singleton x')
                (τ y) pQ)) b' hb')
      have h1 := value_eq_of_rep Q R hQ (LongExact.cone_data Q R hQ) OQ uQ eQ jaQ hjaQ x' _
        (τ y) pQ hyQ hN2 b' zx' hzx' w₂ uR ζ hζ'
      rw [hpv] at h1
      have h2 := hprem w₂ uR
      rw [hc'b] at h2
      have h2' := (cls_of_iCycles R _ _ _ _ ζ hζ').symm.trans
        ((DiagPoint.map_cls _ _ _ b' hb' (DiagPoint.map_cycle _ _ _ b' hb')).symm.trans h2)
      have h3 := (DiagPoint.cross_bij Q R (GA.upSet S (emb Φ I)) uQ (τ y) hyQ).1 (h1.symm.trans h2')
      have h4 := cancel_tensor R uR huR _ _ h3
      exact (ModuleCat.mono_iff_injective
        (eqToHom (GA.chartLine_of_not_bd Q _ (τ y) hyQ R))).mp inferInstance h4
    exact (eQ (GA.upSet S (emb Φ I)) x' (τ y) pQ).injective (LinearMap.ext hE)
  refine ⟨zQ, hzQres, ?_⟩
  intro J2 y2 p2 hy2 hN2' b2 zx2 hzx2 hcl2 w cJ href v ζ hζ2
  have h1 := value_eq_of_rep Q R hQ (LongExact.cone_data Q R hQ) OQ uQ eQ jaQ hjaQ x' J2 y2 p2
    hy2 hN2' b2 zx2 hzx2 w v ζ hζ2
  refine h1.trans ?_
  have h2 : pointValue Q R hQ (LongExact.cone_data Q R hQ) OQ jaQ x' zx2 = θQ x' sB := by
    rw [← key]
    unfold pointValue
    rw [hcl2]
  rw [h2, hQval x' J2 y2 p2 hy2 sB w cJ href]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral

end
