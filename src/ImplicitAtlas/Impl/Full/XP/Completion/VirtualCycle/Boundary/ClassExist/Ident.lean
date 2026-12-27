import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Basic

/-!
The boundary identification `H⁰_vir(∂X) ≅ i_* o_{∂X}` (Pardon arXiv:1309.2370v6, Theorem 4.3.4
for `∂X`), in the construction of the mainline `Cone.Pair.BoundaryId`, but with the formula of the
identification exported: it is the relative identification of the boundary atlas, read on `X`
through the chain isomorphism `bdIso`.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains

theorem ident : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
    GA.LocallyOrientable A →
    ∀ (u : GA.NormalProductLaws A R) (ucross : GA.NormalProductLaws (dA A) R)
      (j : HA.KArrow (HA.degreeZero (virtualRel (dA A) R h))
        (orientationComplex Obd (dA A).boundary))
      (_ : IsRelativeOrientationIdentification (dA A) R h Obd ucross eb j),
    ∃ (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd))),
      IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb ∧
      ∀ K : KSet X, zerothMap jb K =
        HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) ≫
          HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1 ≫
          (pre A Obd.openModule K.1).symm.toModuleIso.hom := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb _ u ucross j hj
  let ψ : ∀ K : KSet X, ((virtualBoundary A R h).obj K).homology 0 ⟶
      (boundarySections A R Obd).obj K := fun K =>
    HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) ≫
      HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1 ≫
      (pre A Obd.openModule K.1).symm.toModuleIso.hom
  have hψ : ∀ (K L : KSet X) (hKL : L.1 ⊆ K.1),
      HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0 ≫ ψ L =
        ψ K ≫ (boundarySections A R Obd).res K L hKL := by
    intro K L hKL
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have s1 : (HomologicalComplex.homologyMap (bdIso A R h L).hom 0).hom
          ((HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0).hom a) =
        (HomologicalComplex.homologyMap
          ((virtualRel (dA A) R h).res (bdK A K) (bdK A L) (bdK_mono A hKL)) 0).hom
          ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom a) := by
      have e0 := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (bdIso_res A R h K L hKL)
      simp only [HomologicalComplex.homologyMap_comp] at e0
      exact hom_eq_apply e0 a
    have s2 : ∀ b, (zerothMap j (bdK A L)).hom ((HomologicalComplex.homologyMap
          ((virtualRel (dA A) R h).res (bdK A K) (bdK A L) (bdK_mono A hKL)) 0).hom b) =
        (HA.aroundRes (vanishingOpen Obd (dA A).boundary) (bdK_mono A hKL)).hom
          ((zerothMap j (bdK A K)).hom b) := fun b =>
      hom_eq_apply (zerothMap_natural j (bdK A K) (bdK A L) (bdK_mono A hKL)) b
    have s3 : ∀ t, (HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A L).1).hom
          ((HA.aroundRes (vanishingOpen Obd ∅) (bdK_mono A hKL)).hom t) =
        (HA.aroundRes Obd.openModule (bdK_mono A hKL)).hom
          ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom t) := fun t =>
      hom_eq_apply (HA.aroundRes_stalkMap (vanishingIncl Obd ∅) (bdK_mono A hKL)) t
    have s4 := fun t => pre_symm_res A Obd.openModule (S := K.1) (T := L.1) hKL t
    change (pre A Obd.openModule L.1).symm
          ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A L).1).hom
            ((zerothMap j (bdK A L)).hom
              ((HomologicalComplex.homologyMap (bdIso A R h L).hom 0).hom
                ((HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0).hom
                  a)))) =
        (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) hKL).hom
          ((pre A Obd.openModule K.1).symm
            ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom
              ((zerothMap j (bdK A K)).hom
                ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom a))))
    rw [s1, s2]
    exact (congrArg (pre A Obd.openModule L.1).symm (s3 _)).trans (s4 _).symm
  let jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) :=
    { app := fun K => (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ K)
      naturality := fun K L hKL => by
        change (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
              (HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0) ≫
            (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ L) =
          (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ K) ≫
            (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
              ((boundarySections A R Obd).res K L hKL)
        rw [← Functor.map_comp, ← Functor.map_comp, hψ] }
  have hjb : ∀ K : KSet X, zerothMap jb K = ψ K := by
    intro K
    unfold zerothMap
    change _ ≫ ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ K)).f 0
      ≫ _ = ψ K
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨jb, ⟨fun K => ?_, ?_⟩, hjb⟩
  · rw [hjb]
    have b1 : Function.Bijective (HomologicalComplex.homologyMap (bdIso A R h K).hom 0) :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).mapIso
        (bdIso A R h K)).toLinearEquiv.bijective
    have b2 : Function.Bijective (zerothMap j (bdK A K)) := hj.1 (bdK A K)
    have b3 : Function.Bijective (HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1) :=
      vanishingIncl_empty_bijective Obd (bdK A K).1
    have b4 : Function.Bijective (pre A Obd.openModule K.1).symm :=
      (pre A Obd.openModule K.1).symm.bijective
    exact b4.comp (b3.comp (b2.comp b1))
  intro I K M hM z a hz x hx y p hM' w v ζ a' haa hζ
  subst hM'
  have haa' : a = a' := eq_of_heq haa
  rw [← haa'] at hζ
  have hN : (chainIndex (chainShift (dA A))).f
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 0 := by
    have h1 : d + (GA.dimE A.lab Finset.univ : ℤ) -
        ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 1 := hM
    change d - 1 + (GA.dimE A.lab Finset.univ : ℤ) -
      ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0
    omega
  let N : ℕ := GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)
  -- the chain over `∂X` as a chain of the boundary atlas
  let σa := ((swapChains A R I K).f N).hom a
  let W := ((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa
  have hW : ((chainFwd A R I I K (bdK A K) (mem_bdK A K)).f N).hom
      (((boundarySliceChainMap A R I K).f N).hom a) = W :=
    hom_eq_apply (congrArg (fun φ => HomologicalComplex.Hom.f φ N) (slice_square A R I K)) a
  let X0 : ((boundaryK A R I I).obj K).X 1 :=
    ((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
      (((boundarySliceChainMap A R I K).f N).hom a)
  let Y : ((partialRel (dA A) R I I).obj (bdK A K)).X 0 :=
    ((twistedChains (dA A) R I I (bdK A K)).extendXIso (chainIndex (chainShift (dA A))) hN).inv.hom
      W
  have hsh : shF A R I I K (bdK A K) (mem_bdK A K) 0 1 rfl X0 = Y := by
    refine (regradeShift_eq _ _ _ 1 0 _ N hM X0).trans ?_
    have h0 : ((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).hom.hom X0 =
        ((boundarySliceChainMap A R I K).f N).hom a :=
      hom_eq_apply (Iso.inv_hom_id _) _
    exact congrArg ((twistedChains (dA A) R I I (bdK A K)).extendXIso
      (chainIndex (chainShift (dA A))) hN).inv.hom ((congrArg _ h0).trans hW)
  let z' := (HomologicalComplex.cyclesMap (bdIso A R h K).hom 0).hom z
  have hz' : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom z' =
      HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Y := by
    have h0 : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom z' =
        fwd A R h K 0 ((((virtualBoundary A R h).obj K).iCycles 0).hom z) :=
      hom_eq_apply (HomologicalComplex.cyclesMap_i (bdIso A R h K).hom 0) z
    have h2 := eq_of_heq hz
    have h1 : (((virtualBoundary A R h).obj K).iCycles 0).hom z =
        HA.vertexInclAux (bdDiagram A R h K) I (0 + 1) X0 := h2
    rw [h0, h1, fwd_vertex]
    exact congrArg (HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0) hsh
  have hdY : (((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom Y = 0 := by
    have h0 : (((virtualRel (dA A) R h).obj (bdK A K)).d 0 1).hom
        ((((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom z') = 0 :=
      hom_eq_apply (HomologicalComplex.iCycles_d ((virtualRel (dA A) R h).obj (bdK A K)) 0 1) z'
    have h1 := hom_eq_apply
      ((HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I).comm 0 1) Y
    have h2 : (((virtualRel (dA A) R h).obj (bdK A K)).d 0 1).hom
          (HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Y) =
        HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 1
          ((((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom Y) := h1
    rw [hz', h2] at h0
    exact vertexInclAux_injective (relDiagram (dA A) R h (bdK A K)) I 1
      (h0.trans (map_zero _).symm)
  have hd : (sliceChains (dA A) R I (bdK A K)).d N ((ComplexShape.down ℕ).next N) σa = 0 := by
    refine next_cycle _ N σa fun k hk => ?_
    have hk1 : (chainIndex (chainShift (dA A))).f k = 1 := by
      have h1 : (d - 1 + (GA.dimE A.lab Finset.univ : ℤ)) - (N : ℤ) = 0 := hN
      change d - 1 + (GA.dimE A.lab Finset.univ : ℤ) - (k : ℤ) = 1
      omega
    have h2 : (((twistedChains (dA A) R I I (bdK A K)).d N k).hom W) = 0 := by
      have e1 := HomologicalComplex.extend_d_eq (twistedChains (dA A) R I I (bdK A K))
        (chainIndex (chainShift (dA A))) hN hk1
      have e2 := (hom_eq_apply e1 Y).symm.trans hdY
      have e3 : ((twistedChains (dA A) R I I (bdK A K)).extendXIso
            (chainIndex (chainShift (dA A))) hN).hom.hom Y = W :=
        hom_eq_apply (Iso.inv_hom_id _) W
      have e4 : ((twistedChains (dA A) R I I (bdK A K)).extendXIso
            (chainIndex (chainShift (dA A))) hk1).inv.hom
          (((twistedChains (dA A) R I I (bdK A K)).d N k).hom W) = 0 := by
        rw [← e3]
        exact e2
      have e5 := congrArg ((twistedChains (dA A) R I I (bdK A K)).extendXIso
        (chainIndex (chainShift (dA A))) hk1).hom.hom e4
      rw [map_zero] at e5
      exact (hom_eq_apply (Iso.inv_hom_id _) _).symm.trans e5
    have h3 : ((sliceChainMap (dA A) R I (bdK A K)).f k).hom
        (((sliceChains (dA A) R I (bdK A K)).d N k).hom σa) = 0 :=
      (hom_eq_apply ((sliceChainMap (dA A) R I (bdK A K)).comm N k) σa).symm.trans h2
    exact sliceChainMap_injective (dA A) R I (bdK A K) k (h3.trans (map_zero _).symm)
  obtain ⟨zc, hzc0⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
    (sliceChains (dA A) R I (bdK A K)) N σa hd
  have hzc : ((sliceChains (dA A) R I (bdK A K)).iCycles N).hom zc = σa := hzc0
  let c := ((sliceChains (dA A) R I (bdK A K)).homologyπ N).hom zc
  -- the vertex class of `c` is the class of `z`
  have hclass : (relVertexClass (dA A) R h I (bdK A K) N hN).hom
        ((HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N).hom c) =
      (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom z' := by
    let w0 := (HomologicalComplex.cyclesMap (sliceChainMap (dA A) R I (bdK A K)) N).hom zc
    have c1 : (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N).hom c =
        ((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w0 :=
      hom_eq_apply (HomologicalComplex.homologyπ_naturality
        (sliceChainMap (dA A) R I (bdK A K)) N) zc
    have hw0 : ((twistedChains (dA A) R I I (bdK A K)).iCycles N).hom w0 = W :=
      (hom_eq_apply (HomologicalComplex.cyclesMap_i
        (sliceChainMap (dA A) R I (bdK A K)) N) zc).trans
          (congrArg ((sliceChainMap (dA A) R I (bdK A K)).f N).hom hzc)
    let c1' := ((twistedChains (dA A) R I I (bdK A K)).extendCyclesIso
      (chainIndex (chainShift (dA A))) hN).inv.hom w0
    have c2 : ((twistedChains (dA A) R I I (bdK A K)).extendHomologyIso
          (chainIndex (chainShift (dA A))) hN).inv.hom
          (((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w0) =
        ((((partialRel (dA A) R I I).obj (bdK A K))).homologyπ 0).hom c1' :=
      hom_eq_apply (HomologicalComplex.homologyπ_extendHomologyIso_inv
        (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w0
    have c3 : (HomologicalComplex.cyclesMap
        (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c1' = z' := by
      apply (ModuleCat.mono_iff_injective
        (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0)).mp inferInstance
      have d1 : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom
            ((HomologicalComplex.cyclesMap
              (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c1') =
          HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0
            ((((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom c1') :=
        hom_eq_apply (HomologicalComplex.cyclesMap_i
          (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0) c1'
      have d2 : (((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom c1' = Y :=
        (hom_eq_apply (HomologicalComplex.extendCyclesIso_inv_iCycles
          (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w0).trans
          (congrArg _ hw0)
      rw [d1, d2, hz']
    have c4 : (HomologicalComplex.homologyMap
          (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom
          ((((partialRel (dA A) R I I).obj (bdK A K)).homologyπ 0).hom c1') =
        (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom
          ((HomologicalComplex.cyclesMap
            (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c1') :=
      hom_eq_apply (HomologicalComplex.homologyπ_naturality
        (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0) c1'
    rw [c1]
    exact (congrArg (HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c2).trans
      (c4.trans (congrArg _ c3))
  -- the value of `jb` is the value of `j`
  have hval : boundaryValueAt A R Obd K x hx (zerothMap jb K
        ((((virtualBoundary A R h).obj K).homologyπ 0).hom z)) =
      valueAt Obd (dA A).boundary (bdK A K) x hx (zerothMap j (bdK A K)
        (relVertexClass (dA A) R h I (bdK A K) N hN
          (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N c))) := by
    have v1 : (HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom
          ((((virtualBoundary A R h).obj K).homologyπ 0).hom z) =
        (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom z' :=
      hom_eq_apply (HomologicalComplex.homologyπ_naturality (bdIso A R h K).hom 0) z
    rw [hjb]
    change GA.boundaryDirectIso A Obd x
        ((HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule)
          (Set.singleton_subset_iff.mpr hx)).hom
          ((pre A Obd.openModule K.1).symm
            ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom
              ((zerothMap j (bdK A K)).hom
                ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom
                  ((((virtualBoundary A R h).obj K).homologyπ 0).hom z)))))) =
      (HA.aroundStalkMap (vanishingIncl Obd ∅) {x}).hom
        ((HA.aroundRes (vanishingOpen Obd ∅) (Set.singleton_subset_iff.mpr hx)).hom
          ((zerothMap j (bdK A K)).hom
            ((relVertexClass (dA A) R h I (bdK A K) N hN).hom
              ((HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N).hom c))))
    rw [v1, hclass, boundaryDirectIso_pre A Obd K.1 x hx, LinearEquiv.apply_symm_apply]
    exact (hom_eq_apply (HA.aroundRes_stalkMap (vanishingIncl Obd ∅)
      (show ({x} : Set ↥A.boundary) ⊆ (bdK A K).1 from Set.singleton_subset_iff.mpr hx)) _).symm
  -- the local formula for the boundary atlas
  let y' : (dA A).Regular I :=
    GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I y
  have p' : GA.Foot (dA A).transitions ∅ I y'.val ((dA A).base x) :=
    (GA.foot_boundary_iff A (I := ∅) (J := I) y'.val ((dA A).base x)).mpr p
  have hy' : y'.val ∉ (dA A).charts.bd I := fun h0 => h0
  have H : ∀ (n : ℕ) (en : GA.regDim (dA A) I = n)
      (hn : (chainIndex (chainShift (dA A))).f (n + GA.dimE A.lab (Finset.univ \ I)) = 0)
      (c' : (sliceChains (dA A) R I (bdK A K)).homology (n + GA.dimE A.lab (Finset.univ \ I))),
      HomologicalComplex.homologyMap
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p'))
          (n + GA.dimE A.lab (Finset.univ \ I)) c' =
        HA.pointCross R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I)) n
          (GA.dimE A.lab (Finset.univ \ I))
          (GA.Impl.BoundaryExact.castPt R y' en
            ((eqToHom (GA.chartLine_of_not_bd (dA A) I y' hy' R)).hom
              (eb I x y' p' (valueAt Obd (dA A).boundary (bdK A K) x hx
                (zerothMap j (bdK A K) (relVertexClass (dA A) R h I (bdK A K)
                  (n + GA.dimE A.lab (Finset.univ \ I)) hn
                  (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K))
                    (n + GA.dimE A.lab (Finset.univ \ I)) c')))) w)) ⊗ₜ[R] v) := by
    intro n en
    subst en
    intro hn c'
    exact hj.2 I (bdK A K) x hx y' p' hy' hn c' w v
  have H' := H (GA.regDim A I - 1)
    (GA.Impl.BoundaryExact.regDim_boundaryAtlas A (GA.boundaryRestrictionValid A) I) hN c
  rw [← hval] at H'
  let s := boundaryValueAt A R Obd K x hx (zerothMap jb K
    ((((virtualBoundary A R h).obj K).homologyπ 0).hom z))
  let t := (GA.boundaryFiber A hb O Obd e he eb heb x).symm s
  have hfib : eb I x y' p' s w =
      GA.Impl.BoundaryExact.edgeLine A (GA.boundaryRestrictionValid A) R I y'
        (e I x.val y.val p t w) := by
    have h0 : GA.boundaryFiber A hb O Obd e he eb heb x t = s := LinearEquiv.apply_symm_apply _ _
    rw [GA.boundaryFiber_chart A hb O Obd e he eb heb x I y' p'] at h0
    rw [← h0]
    change (eb I x y' p') ((eb I x y' p').symm _) w = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let g := (eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom (e I x.val y.val p t w)
  have hcast : GA.Impl.BoundaryExact.castPt R y'
        (GA.Impl.BoundaryExact.regDim_boundaryAtlas A (GA.boundaryRestrictionValid A) I)
        ((eqToHom (GA.chartLine_of_not_bd (dA A) I y' hy' R)).hom (eb I x y' p' s w)) =
      HA.pointHomeomorph R
        (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I) y
        (GA.regDim A I - 1) g := by
    rw [hfib, GA.Impl.BoundaryExact.edgeLine_apply]
    refine (congrArg (GA.Impl.BoundaryExact.castPt R y' _) (eqToHom_mpr _ _)).trans ?_
    refine (castPt_cancel R y' _ _).trans ?_
    exact congrArg (HA.pointHomeomorph R
      (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I) y
      (GA.regDim A I - 1)) (mpr_eqToHom (GA.chartLine_of_bd A I y.val y.property R) _)
  rw [hcast] at H'
  -- compare the two local classes
  have hcross := ImplicitAtlas.Full.GA.Impl.BoundaryExact.crossLeftHomeomorph R u.leibniz
    (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I) y
    (0 : GA.E A.lab (Finset.univ \ I)) (GA.regDim A I - 1)
    (GA.dimE A.lab (Finset.univ \ I)) g v
  let Φ := (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I).prodCongr
    (Homeomorph.refl (GA.E A.lab (Finset.univ \ I)))
  have hLHS : HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x hx y' p')) N c =
      HA.pointHomeomorph R Φ (y, (0 : GA.E A.lab (Finset.univ \ I))) N
        (((boundarySlicePair A R I y).homologyπ N).hom ζ) := by
    let swapPair : boundarySlicePair A R I y ⟶
        slicePair (dA A) R I y' :=
      HA.pairMap R _ _ ⟨Φ, Φ.continuous⟩ (fun m hm hc => hm (Φ.injective hc))
    have hsq : swapChains A R I K ≫
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p')) =
        (evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
          toPoint (boundarySliceSupport A I K) (y, 0)
            (boundarySlice_point_mem A I K x.val hx y p)) ≫ swapPair := by
      have e1 : swapChains A R I K ≫
            evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) =
          evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
            swapRaw A R I K :=
        evalChains_natural _ _ _ _ _ _ _ _ _
      have e2 : swapRaw A R I K ≫ toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p') =
          toPoint (boundarySliceSupport A I K) (y, 0)
            (boundarySlice_point_mem A I K x.val hx y p) ≫ swapPair := by
        dsimp only [swapPair]
        unfold swapRaw toPoint
        rw [HA.pairMap_comp, HA.pairMap_comp]
        exact VA.RelativePartial.pairCongr fun m => rfl
      rw [← Category.assoc, e1, Category.assoc, e2, ← Category.assoc]
    have l1 : (HomologicalComplex.cyclesMap
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p')) N).hom zc =
        (HomologicalComplex.cyclesMap swapPair N).hom ζ := by
      apply (ModuleCat.mono_iff_injective ((slicePair (dA A) R I y').iCycles N)).mp inferInstance
      refine (hom_eq_apply (HomologicalComplex.cyclesMap_i _ N) zc).trans ?_
      refine Eq.trans ?_ (hom_eq_apply (HomologicalComplex.cyclesMap_i swapPair N) ζ).symm
      refine (congrArg ((evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x hx y' p')).f N).hom hzc).trans ?_
      refine (hom_eq_apply (congrArg (fun φ => HomologicalComplex.Hom.f φ N) hsq) a).trans ?_
      exact congrArg (swapPair.f N).hom hζ.symm
    have l2 := hom_eq_apply (HomologicalComplex.homologyπ_naturality
      (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
          (obsCross A R u I w v) ≫
        toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
          (slice_point_mem (dA A) I (bdK A K) x hx y' p')) N) zc
    have l3 := hom_eq_apply (HomologicalComplex.homologyπ_naturality swapPair N) ζ
    exact l2.trans ((congrArg ((slicePair (dA A) R I y').homologyπ N).hom l1).trans l3.symm)
  apply (HA.pointHomeomorph R Φ (y, (0 : GA.E A.lab (Finset.univ \ I))) N).injective
  exact hLHS.symm.trans (H'.trans hcross.symm)


end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist
end
