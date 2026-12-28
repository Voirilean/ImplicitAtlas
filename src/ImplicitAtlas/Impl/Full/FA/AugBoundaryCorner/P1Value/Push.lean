import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Presheaf

/-!
The pushforward of a lower closed stratum into the boundary of a higher one, over arbitrary
compact sets: on twisted chains, on the total complexes and on the diagonal slices.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal (flagShift_flagSumMap)
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

/-- Evaluation of the orientation line commutes with maps of fixed twisted chains. -/
theorem fixedMap_evalChains {ι : Type} [DecidableEq ι] {L : GA.Labels.{0,0} ι} {J : Finset ι}
    {R : Type} [CommRing R] {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (ρ : GA.Gamma L J → (C ⟶ C)) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (hf : ∀ g, ρ g ≫ f = f ≫ σ g) (ω : GA.ObsLine L J R) :
    fixedMap R L J C ρ D σ f hf ≫ evalChains L J D σ ω = evalChains L J C ρ ω ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change TensorProduct.rid R (D.X n)
      (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
        (TensorProduct.map (f.f n).hom LinearMap.id (fixedVal R L J C ρ n z))) =
    (f.f n).hom (TensorProduct.rid R (C.X n)
      (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
        (fixedVal R L J C ρ n z)))
  generalize fixedVal R L J C ρ n z = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

section Push

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
  (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
  (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)

include hts hK in
theorem push_supp (I J : Finset ι) (p : ↥(deform (closedAtlas SA hv t) I J))
    (hp : inclStratum SA hv I J hts.le p ∈ supp (closedAtlas SA hv s) I J K1) :
    p ∈ supp (closedAtlas SA hv t) I J K0 := by
  obtain ⟨h0, x, hx, hf⟩ := hp
  have hf' := (foot_closed SA hv s _ _ _ _).1 hf
  have hlev : SA.baseStrata.level x.val ≤ t := by
    rw [← level_of_base SA J _ x.val hf']
    exact p.val.2.2.property
  exact ⟨h0, ⟨x.val, hlev⟩, hK x hx hlev, (foot_closed SA hv t _ _ _ _).2 hf'⟩

/-! ### Twisted chains -/

def pushRaw (I J : Finset ι) :
    HA.singularPair R (supp (closedAtlas SA hv t) I J K0)ᶜ ⟶
      HA.singularPair R (boundarySupport (closedAtlas SA hv s) I J K1)ᶜ :=
  HA.pairMap R _ _ (inclStratumBdy SA hv hts I J)
    (fun p hp hq => hp (push_supp SA hv hts K0 K1 hK I J p hq))

def relRaw (I J : Finset ι) :
    HA.singularPair R (supp (closedAtlas SA hv t) I J K0)ᶜ ⟶
      HA.singularPair R (supp (closedAtlas SA hv s) I J K1)ᶜ :=
  HA.pairMap R _ _ (inclStratum SA hv I J hts.le)
    (fun p hp hq => hp (push_supp SA hv hts K0 K1 hK I J p hq))

theorem pushRaw_equivariant (I J : Finset ι) (g : GA.Gamma SA.atlas.lab Finset.univ) :
    deformChainAct (closedAtlas SA hv t) R I J K0 g ≫ pushRaw SA hv R hts K0 K1 hK I J =
      pushRaw SA hv R hts K0 K1 hK I J ≫
        boundaryChainAct (closedAtlas SA hv s) R I J K1 g := by
  unfold pushRaw deformChainAct boundaryChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem relRaw_equivariant (I J : Finset ι) (g : GA.Gamma SA.atlas.lab Finset.univ) :
    deformChainAct (closedAtlas SA hv t) R I J K0 g ≫ relRaw SA hv R hts K0 K1 hK I J =
      relRaw SA hv R hts K0 K1 hK I J ≫
        deformChainAct (closedAtlas SA hv s) R I J K1 g := by
  unfold relRaw deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

def pushFix (I J : Finset ι) :
    twistedChains (closedAtlas SA hv t) R I J K0 ⟶
      boundaryChains (closedAtlas SA hv s) R I J K1 :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv t) R I J K0)
    _ (boundaryChainAct (closedAtlas SA hv s) R I J K1)
    (pushRaw SA hv R hts K0 K1 hK I J) (pushRaw_equivariant SA hv R hts K0 K1 hK I J)

def relFix (I J : Finset ι) :
    twistedChains (closedAtlas SA hv t) R I J K0 ⟶
      twistedChains (closedAtlas SA hv s) R I J K1 :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv t) R I J K0)
    _ (deformChainAct (closedAtlas SA hv s) R I J K1)
    (relRaw SA hv R hts K0 K1 hK I J) (relRaw_equivariant SA hv R hts K0 K1 hK I J)

/-! ### Regraded vertex maps -/

variable (k : ℤ) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + k)

def pushVert (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m →ₗ[R]
      ((boundaryK (closedAtlas SA hv s) R I J).obj K1).X m' :=
  regradeShift (fun i => ((pushFix SA hv R hts K0 K1 hK I J).f i).hom)
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

def relVert (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m →ₗ[R]
      ((partialRel (closedAtlas SA hv s) R I J).obj K1).X m' :=
  regradeShift (fun i => ((relFix SA hv R hts K0 K1 hK I J).f i).hom)
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

theorem pushVert_d (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
    (hm : m1 = m + 1) (x : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((boundaryK (closedAtlas SA hv s) R I J).obj K1).d m' m1'
        (pushVert SA hv R hts K0 K1 hK k hk I J m m' e x) =
      pushVert SA hv R hts K0 K1 hK k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv t) R I J).obj K0).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((pushFix SA hv R hts K0 K1 hK I J).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem relVert_d (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
    (hm : m1 = m + 1) (x : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((partialRel (closedAtlas SA hv s) R I J).obj K1).d m' m1'
        (relVert SA hv R hts K0 K1 hK k hk I J m m' e x) =
      relVert SA hv R hts K0 K1 hK k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv t) R I J).obj K0).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((relFix SA hv R hts K0 K1 hK I J).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem pushVert_transfer {I J I' J' : Finset ι} (x1 : I ⊆ I') (x2 : I' ⊆ J') (x3 : J' ⊆ J)
    (m m' : ℤ) (e : m' = m + k) (z : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((boundaryTransfer (closedAtlas SA hv s) R I J x1 x2 x3).app K1).f m'
        (pushVert SA hv R hts K0 K1 hK k hk I J m m' e z) =
      pushVert SA hv R hts K0 K1 hK k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv t) R I J x1 x2 x3).app K0).f m z) := by
  refine regradeShift_natural _ _
    (twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0)
    (boundaryChainTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1)
    (fun i y => ?_) _ _ _ _ _ z
  have e' : pushFix SA hv R hts K0 K1 hK I J ≫
        boundaryChainTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1 =
      twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0 ≫
        pushFix SA hv R hts K0 K1 hK I' J' := by
    unfold pushFix twistedTransfer boundaryChainTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold pushRaw boundaryRawTransfer rawTransfer
    erw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

theorem relVert_transfer {I J I' J' : Finset ι} (x1 : I ⊆ I') (x2 : I' ⊆ J') (x3 : J' ⊆ J)
    (m m' : ℤ) (e : m' = m + k) (z : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((relTransfer (closedAtlas SA hv s) R I J x1 x2 x3).app K1).f m'
        (relVert SA hv R hts K0 K1 hK k hk I J m m' e z) =
      relVert SA hv R hts K0 K1 hK k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv t) R I J x1 x2 x3).app K0).f m z) := by
  refine regradeShift_natural _ _
    (twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0)
    (twistedTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1)
    (fun i y => ?_) _ _ _ _ _ z
  have e' : relFix SA hv R hts K0 K1 hK I J ≫
        twistedTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1 =
      twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0 ≫
        relFix SA hv R hts K0 K1 hK I' J' := by
    unfold relFix twistedTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold relRaw rawTransfer
    erw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

/-! ### Total complexes -/

variable (h : GA.UnitsAt SA.atlas.lab R)

def pushTot (q q' : ℤ) (hq : q' = q + k) :
    HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q →ₗ[R]
      HA.flagSum (bdDiagram (closedAtlas SA hv s) R h K1) q' :=
  flagShift _ _ k (fun I J _ m m' e => pushVert SA hv R hts K0 K1 hK k hk I J m m' e) q q' hq

def relTot (q q' : ℤ) (hq : q' = q + k) :
    HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q →ₗ[R]
      HA.flagSum (relDiagram (closedAtlas SA hv s) R h K1) q' :=
  flagShift _ _ k (fun I J _ m m' e => relVert SA hv R hts K0 K1 hK k hk I J m m' e) q q' hq

theorem pushTot_d (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q) :
    HA.flagD (bdDiagram (closedAtlas SA hv s) R h K1) q'
        (pushTot SA hv R hts K0 K1 hK k hk h q q' hq x) =
      pushTot SA hv R hts K0 K1 hK k hk h (q+1) (q'+1) (by omega)
        (HA.flagD (relDiagram (closedAtlas SA hv t) R h K0) q x) := by
  refine flagShift_flagD k _
    (fun I J _ m m' m1 m1' e e1 hm y => pushVert_d SA hv R hts K0 K1 hK k hk I J m m' m1 m1'
      e e1 hm y)
    (fun I J I' J' e0 e' x1 x2 p p' ep y => ?_) q q' (q+1) (q'+1) hq rfl rfl x
  change transitionWeight SA.atlas.lab R h J J' •
        ((boundaryTransfer (closedAtlas SA hv s) R I J x1 e' x2).app K1).f p'
          (pushVert SA hv R hts K0 K1 hK k hk I J p p' ep y) =
      pushVert SA hv R hts K0 K1 hK k hk I' J' p p' ep
        (transitionWeight SA.atlas.lab R h J J' •
          ((relTransfer (closedAtlas SA hv t) R I J x1 e' x2).app K0).f p y)
  rw [map_smul, pushVert_transfer]

theorem relTot_d (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q) :
    HA.flagD (relDiagram (closedAtlas SA hv s) R h K1) q'
        (relTot SA hv R hts K0 K1 hK k hk h q q' hq x) =
      relTot SA hv R hts K0 K1 hK k hk h (q+1) (q'+1) (by omega)
        (HA.flagD (relDiagram (closedAtlas SA hv t) R h K0) q x) := by
  refine flagShift_flagD k _
    (fun I J _ m m' m1 m1' e e1 hm y => relVert_d SA hv R hts K0 K1 hK k hk I J m m' m1 m1'
      e e1 hm y)
    (fun I J I' J' e0 e' x1 x2 p p' ep y => ?_) q q' (q+1) (q'+1) hq rfl rfl x
  change transitionWeight SA.atlas.lab R h J J' •
        ((relTransfer (closedAtlas SA hv s) R I J x1 e' x2).app K1).f p'
          (relVert SA hv R hts K0 K1 hK k hk I J p p' ep y) =
      relVert SA hv R hts K0 K1 hK k hk I' J' p p' ep
        (transitionWeight SA.atlas.lab R h J J' •
          ((relTransfer (closedAtlas SA hv t) R I J x1 e' x2).app K0).f p y)
  rw [map_smul, relVert_transfer]

theorem castX_vert {C D : HA.ComplexOf R} (g : ∀ (m m' : ℤ), m' = m + k → (C.X m →ₗ[R] D.X m'))
    (m m' n n' : ℤ) (em : m' = m + k) (en : n' = n + k) (u : m = n) (u' : m' = n')
    (w : C.X m) : HA.castX D u' (g m m' em w) = g n n' en (HA.castX C u w) := by
  subst u
  subst u'
  rfl

theorem pushTot_vertex (I : Finset ι) (m m' : ℤ) (e : m' = m + k)
    (y : ((partialRel (closedAtlas SA hv t) R I I).obj K0).X m) :
    pushTot SA hv R hts K0 K1 hK k hk h m m' e
        (((HA.vertexIncl (relDiagram (closedAtlas SA hv t) R h K0) I).f m).hom y) =
      ((HA.vertexIncl (bdDiagram (closedAtlas SA hv s) R h K1) I).f m').hom
        (pushVert SA hv R hts K0 K1 hK k hk I I m m' e y) := by
  change pushTot SA hv R hts K0 K1 hK k hk h m m' e
      (HA.flagSumIn _ 0 m (HA.flagIn _ 0 (m + ((0:ℕ):ℤ)) (HA.vertexFlag I)
        (HA.castX (HA.flagValue (relDiagram (closedAtlas SA hv t) R h K0) (HA.vertexFlag I))
          (by simp) y))) =
    HA.flagSumIn _ 0 m' (HA.flagIn _ 0 (m' + ((0:ℕ):ℤ)) (HA.vertexFlag I)
        (HA.castX (HA.flagValue (bdDiagram (closedAtlas SA hv s) R h K1) (HA.vertexFlag I))
          (by simp) (pushVert SA hv R hts K0 K1 hK k hk I I m m' e y)))
  unfold pushTot
  rw [flagShift_in]
  refine congrArg (fun z => HA.flagSumIn _ 0 m' (HA.flagIn _ 0 (m' + ((0:ℕ):ℤ))
    (HA.vertexFlag I) z)) ?_
  exact (castX_vert R k
    (C := HA.flagValue (relDiagram (closedAtlas SA hv t) R h K0) (HA.vertexFlag I))
    (D := HA.flagValue (bdDiagram (closedAtlas SA hv s) R h K1) (HA.vertexFlag I))
    (fun a b eab => pushVert SA hv R hts K0 K1 hK k hk I I a b eab)
    m m' (m + ((0:ℕ):ℤ)) (m' + ((0:ℕ):ℤ)) e (by omega) (by simp) (by simp) y).symm

/-! ### Restriction and the boundary arrow -/

variable (L0 : KSet ↥(closedStratum SA.baseStrata t)) (L1 : KSet ↥(closedStratum SA.baseStrata s))
  (hL : ∀ z ∈ L1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ L0.1)
  (h0 : L0.1 ⊆ K0.1) (h1 : L1.1 ⊆ K1.1)

theorem pushTot_res (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q) :
    HA.flagSumMap (bdDiagramRes (closedAtlas SA hv s) R h K1 L1 h1) q'
        (pushTot SA hv R hts K0 K1 hK k hk h q q' hq x) =
      pushTot SA hv R hts L0 L1 hL k hk h q q' hq
        (HA.flagSumMap (relDiagramRes (closedAtlas SA hv t) R h K0 L0 h0) q x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0)
    (boundaryRestrict (closedAtlas SA hv s) R I J K1 L1 h1) (fun i z => ?_) _ _ _ _ _ y
  have e' : pushFix SA hv R hts K0 K1 hK I J ≫
        boundaryRestrict (closedAtlas SA hv s) R I J K1 L1 h1 =
      twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0 ≫
        pushFix SA hv R hts L0 L1 hL I J := by
    unfold pushFix twistedRestrict boundaryRestrict
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold pushRaw rawRestrict boundaryRawRestrict
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') z

theorem relTot_res (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q) :
    HA.flagSumMap (relDiagramRes (closedAtlas SA hv s) R h K1 L1 h1) q'
        (relTot SA hv R hts K0 K1 hK k hk h q q' hq x) =
      relTot SA hv R hts L0 L1 hL k hk h q q' hq
        (HA.flagSumMap (relDiagramRes (closedAtlas SA hv t) R h K0 L0 h0) q x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0)
    (twistedRestrict (closedAtlas SA hv s) R I J K1 L1 h1) (fun i z => ?_) _ _ _ _ _ y
  have e' : relFix SA hv R hts K0 K1 hK I J ≫
        twistedRestrict (closedAtlas SA hv s) R I J K1 L1 h1 =
      twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0 ≫
        relFix SA hv R hts L0 L1 hL I J := by
    unfold relFix twistedRestrict
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold relRaw rawRestrict
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') z

theorem pushFix_incl (I J : Finset ι) :
    pushFix SA hv R hts K0 K1 hK I J ≫ boundaryChainIncl (closedAtlas SA hv s) R I J K1 =
      relFix SA hv R hts K0 K1 hK I J := by
  unfold pushFix relFix boundaryChainIncl
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold pushRaw relRaw rawBoundaryIncl
  erw [HA.pairMap_comp]
  rfl

theorem boundaryArrow_pushVert (I J : Finset ι) (m m' : ℤ) (e : m' = m + k)
    (y : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    (((boundaryArrow (closedAtlas SA hv s) R I J).app K1).f m').hom
        (pushVert SA hv R hts K0 K1 hK k hk I J m m' e y) =
      relVert SA hv R hts K0 K1 hK k hk I J m m' e y := by
  unfold pushVert relVert
  by_cases hm : m ≤ SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  · have hi : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) -
        (((SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - m).toNat : ℕ) : ℤ) =
          m := by omega
    erw [regradeShift_eq _ _ _ _ _ _ _ hi, regradeShift_eq _ _ _ _ _ _ _ hi]
    unfold boundaryArrow
    change ((HomologicalComplex.extendMap (boundaryChainIncl (closedAtlas SA hv s) R I J K1)
      (chainIndex (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))).f m').hom _ = _
    rw [HomologicalComplex.extendMap_f (i := (SA.baseStrata.dim t +
        (GA.dimE SA.atlas.lab Finset.univ : ℤ) - m).toNat) (i' := m') (h := by
          change SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - _ = m'
          omega)]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [iso_hom_inv]
    refine congrArg _ ?_
    exact ConcreteCategory.congr_hom (congrArg
      (fun φ : twistedChains (closedAtlas SA hv t) R I J K0 ⟶
          twistedChains (closedAtlas SA hv s) R I J K1 => φ.f _)
      (pushFix_incl SA hv R hts K0 K1 hK I J)) _
  · have hm' : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) < m := by omega
    unfold regradeShift
    simp only [dif_neg hm]
    exact map_zero _

/-- The boundary arrow of the pushforward into the boundary is the relative pushforward. -/
theorem pushTot_arrow (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q) :
    HA.flagSumMap (bdDiagramArrow (closedAtlas SA hv s) R h K1) q'
        (pushTot SA hv R hts K0 K1 hK k hk h q q' hq x) =
      relTot SA hv R hts K0 K1 hK k hk h q q' hq x := by
  have key : (HA.flagSumMap (bdDiagramArrow (closedAtlas SA hv s) R h K1) q').comp
      (pushTot SA hv R hts K0 K1 hK k hk h q q' hq) =
        relTot SA hv R hts K0 K1 hK k hk h q q' hq := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.comp_apply]
    unfold pushTot relTot
    rw [flagShift_in, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in]
    refine congrArg (fun z => HA.flagSumIn (relDiagram (closedAtlas SA hv s) R h K1) p q'
      (HA.flagIn (relDiagram (closedAtlas SA hv s) R h K1) p (q' + (p : ℤ)) σ z)) ?_
    exact boundaryArrow_pushVert SA hv R hts K0 K1 hK k hk _ _ _ _ _ y
  exact LinearMap.congr_fun key x

end Push

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value
