import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Assembly

/-!
# Reading the value of an exterior product from its representative
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique chg_smul)
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ]
  {d e d' : ℤ}

/-- A restriction identity of complexes, evaluated on a degree zero tensor. Stated for arbitrary
complexes so that no atlas construction is unfolded. -/
theorem tensor_restrict_apply {R : Type} [CommRing R] {A A' B B' C D : HA.ComplexOf R}
    (f : A ⟶ A') (g : B ⟶ B') (φ : HA.tensorCx A' B' ⟶ C) (ψ : HA.tensorCx A B ⟶ D)
    (ρ : D ⟶ C) (h : HA.tensorMap f g ≫ φ = ψ ≫ ρ) (a : A.X 0) (b : B.X 0) :
    (φ.f 0).hom (HA.tensorIn A' B' 0 0 0 (add_zero 0) ((f.f 0).hom a ⊗ₜ[R] (g.f 0).hom b)) =
      (ρ.f 0).hom ((ψ.f 0).hom (HA.tensorIn A B 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) := by
  have key := congrArg (fun m => (m.f 0).hom (HA.tensorIn A B 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) h
  refine Eq.trans ?_ key
  exact (congrArg (φ.f 0).hom (HA.tensorMapAux_in f g 0 0 0 (add_zero 0) a b)).symm

/-- A restriction identity of K-complexes at degree zero: changing the ambient set along an
equality. Stated for an abstract `KComplex` so that no atlas construction is unfolded. -/
theorem kres_eq {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]
    (F : HA.KComplex R Z) {N N' M : KSet Z} (hN : N = N')
    (hMN : M.1 ⊆ N.1) (hMN' : M.1 ⊆ N'.1) (z : (F.obj N).X 0) :
    (((F.res N M hMN).f 0).hom z) =
      (((F.res N' M hMN').f 0).hom (((eqToHom (congrArg F.obj hN)).f 0).hom z)) := by
  subst hN
  rfl

/-- The end of the argument for arbitrary atlases: the representative of the product class reads
the value. -/
theorem prod_tail (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (hP : GA.UnitsAt P.lab R) (T : RelativeExteriorProduct A B P hA hB hP)
    (uP : GA.NormalProductLaws P R) (xA : X) (xB : Y)
    (yA : ((virtualRel A R hA).obj (fullSupport X)).X 0)
    (yB : ((virtualRel B R hB).obj (fullSupport Y)).X 0)
    (zA : ((virtualRel A R hA).obj (pointK xA)).cycles 0)
    (zB : ((virtualRel B R hB).obj (pointK xB)).cycles 0)
    (hzA : (((virtualRel A R hA).res (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
      (((virtualRel A R hA).obj (pointK xA)).iCycles 0).hom zA)
    (hzB : (((virtualRel B R hB).res (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
      (((virtualRel B R hB).obj (pointK xB)).iCycles 0).hom zB)
    (IA : Finset ι) (IB : Finset κ)
    (zcA : ((partialRel A R IA IA).obj (pointK xA)).cycles 0)
    (zcB : ((partialRel B R IB IB).obj (pointK xB)).cycles 0)
    (hzAc : (((virtualRel A R hA).obj (pointK xA)).homologyπ 0).hom zA =
      (((virtualRel A R hA).obj (pointK xA)).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R hA (pointK xA)) IA) 0).hom
          zcA))
    (hzBc : (((virtualRel B R hB).obj (pointK xB)).homologyπ 0).hom zB =
      (((virtualRel B R hB).obj (pointK xB)).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram B R hB (pointK xB)) IB) 0).hom
          zcB))
    (y0 : P.Regular (productIndex IA IB))
    (pP : GA.Foot P.transitions ∅ (productIndex IA IB) y0.val (P.base (xA, xB)))
    (hy0 : y0.val ∉ P.charts.bd (productIndex IA IB))
    (hxM : (xA, xB) ∈ (productSupport (pointK xA) (pointK xB)).1) (n : ℕ)
    (hn : GA.regDim P (productIndex IA IB) +
      GA.dimE P.lab (Finset.univ \ productIndex IA IB) = n)
    (hNP : (chainIndex (chainShift P)).f n = 0)
    (bP : (sliceChains P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB))).X n)
    (hbPe : ((T.partialProduct IA IA IB IB (pointK xA) (pointK xB)).f 0).hom
        (HA.tensorIn ((partialRel A R IA IA).obj (pointK xA))
          ((partialRel B R IB IB).obj (pointK xB)) 0 0 0 (add_zero 0)
          ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA ⊗ₜ[R]
            (((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB)) =
      (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
          (productSupport (pointK xA) (pointK xB))).extendXIso (chainIndex (chainShift P)) hNP).inv.hom
        (((sliceChainMap P R (productIndex IA IB)
          (productSupport (pointK xA) (pointK xB))).f _).hom bP)))
    (wP : GA.ObsLine P.lab (productIndex IA IB) R) (hwP : Function.Surjective (fun r : R => r • wP))
    (vP0 : GA.ObsLine P.lab (Finset.univ \ productIndex IA IB) R)
    (hvP0 : Function.Surjective (fun r : R => r • vP0))
    (ζP : (slicePair P R (productIndex IA IB) y0).cycles n)
    (hζP : ((slicePair P R (productIndex IA IB) y0).iCycles n).hom ζP =
      ((evalChains P.lab Finset.univ _
          (sliceChainAct P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
          (obsCross P R uP (productIndex IA IB) wP vP0) ≫
        toPoint (sliceSupport P (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
          (y0, 0) (slice_point_mem P (productIndex IA IB)
            (productSupport (pointK xA) (pointK xB)) (xA, xB) hxM y0 pP)).f n).hom bP)
    (cP : GA.interiorLine P (productIndex IA IB) y0 R)
    (hcP : ((slicePair P R (productIndex IA IB) y0).homologyπ n).hom ζP =
      crossN R uP.leibniz y0 (0 : GA.E P.lab (Finset.univ \ productIndex IA IB))
        (GA.regDim P (productIndex IA IB))
        (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) n hn cP vP0)
    (pA : GA.Atlas Z μ d') (f : ι ⊕ κ → μ) (g : X × Y ≃ₜ Z)
    (hc : ∀ I : Finset (ι ⊕ κ), P.charts.space I ≃ₜ pA.charts.space (I.image f))
    (hr : IsRestriction P.toPre pA.toPre f (fun x z => z = g x) hc) (hdim : d + e = d')
    (O : GA.OrientationSystem Z ℤ) (oe : GA.OrientationIdentification pA ℤ O)
    (he : GA.CompatibleIdentification pA ℤ O oe) (hlo : GA.LocallyOrientable pA)
    (m : ∀ I : Finset (ι ⊕ κ), C(P.charts.space I, pA.charts.space (I.image f)))
    (hm : ∀ I y, m I y = hc I y) (v : O.fiber (g (xA, xB)))
    (hRef : RefValue P R pA O oe f m (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] v) (productIndex IA IB) y0 hy0
      wP cP) (k : ℤ) :
    HasRefValueAt P R hP uP pA O oe f m (xA, xB) (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • v))
      (k • ((eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f 0).hom
        (((T.rel (fullSupport _) (fullSupport _)).f 0).hom
          (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X))
            ((virtualRel B R hB).obj (fullSupport Y)) 0 0 0 (add_zero 0) (yA ⊗ₜ[R] yB)))) := by
  have hps : productSupport (pointK xA) (pointK xB) = pointK (xA, xB) := by
    apply Subtype.ext
    change ({xA} : Set _) ×ˢ ({xB} : Set _) = {(xA, xB)}
    exact Set.singleton_prod_singleton
  let zxA := (HomologicalComplex.cyclesMap
    (HA.vertexIncl (relDiagram A R hA (pointK xA)) IA) 0).hom zcA
  let zxB := (HomologicalComplex.cyclesMap
    (HA.vertexIncl (relDiagram B R hB (pointK xB)) IB) 0).hom zcB
  have hzxAi : (((virtualRel A R hA).obj (pointK xA)).iCycles 0).hom zxA =
      ((HA.vertexIncl (relDiagram A R hA (pointK xA)) IA).f 0).hom
        ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA) :=
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.iCycles_map _ 0 zcA
  have hzxBi : (((virtualRel B R hB).obj (pointK xB)).iCycles 0).hom zxB =
      ((HA.vertexIncl (relDiagram B R hB (pointK xB)) IB).f 0).hom
        ((((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB) :=
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.iCycles_map _ 0 zcB
  have hzxPc := tensor_cycle ((virtualRel A R hA).obj (pointK xA))
    ((virtualRel B R hB).obj (pointK xB))
    ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB)))
    (T.rel (pointK xA) (pointK xB)) _ _
    (ConcreteCategory.congr_hom (((virtualRel A R hA).obj (pointK xA)).iCycles_d 0 1) zxA)
    (ConcreteCategory.congr_hom (((virtualRel B R hB).obj (pointK xB)).iCycles_d 0 1) zxB)
  have hzAc' := tensor_cycle ((virtualRel A R hA).obj (pointK xA))
    ((virtualRel B R hB).obj (pointK xB))
    ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB)))
    (T.rel (pointK xA) (pointK xB)) _ _
    (ConcreteCategory.congr_hom (((virtualRel A R hA).obj (pointK xA)).iCycles_d 0 1) zA)
    (ConcreteCategory.congr_hom (((virtualRel B R hB).obj (pointK xB)).iCycles_d 0 1) zB)
  let zxP := HomologicalComplex.cyclesMk (C := ModuleCat R)
    ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
    (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzxPc
  let zPa := HomologicalComplex.cyclesMk (C := ModuleCat R)
    ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
    (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzAc'
  have hzxPi := HomologicalComplex.i_cyclesMk (C := ModuleCat R)
    ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
    (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzxPc
  have hzPai := HomologicalComplex.i_cyclesMk (C := ModuleCat R)
    ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
    (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzAc'
  have hclsM : (((virtualRel P R hP).obj
        (productSupport (pointK xA) (pointK xB))).homologyπ 0).hom zPa =
      (((virtualRel P R hP).obj
        (productSupport (pointK xA) (pointK xB))).homologyπ 0).hom zxP :=
    tensor_class ((virtualRel A R hA).obj (pointK xA))
      ((virtualRel B R hB).obj (pointK xB))
      ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB)))
      (T.rel (pointK xA) (pointK xB)) zA zxA zB zxB hzAc hzBc zPa zxP hzPai hzxPi
  have hzx : (((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))).iCycles 0).hom
      zxP = ((HA.vertexIncl (relDiagram P R hP (productSupport (pointK xA) (pointK xB)))
          (productIndex IA IB)).f 0).hom
        (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
            (productSupport (pointK xA) (pointK xB))).extendXIso (chainIndex (chainShift P))
              hNP).inv.hom
          (((sliceChainMap P R (productIndex IA IB)
            (productSupport (pointK xA) (pointK xB))).f _).hom bP)) := by
    refine Eq.trans hzxPi ?_
    refine Eq.trans (congrArg₂ (fun a b => ((T.rel (pointK xA) (pointK xB)).f 0).hom
        (HA.tensorIn ((virtualRel A R hA).obj (pointK xA))
          ((virtualRel B R hB).obj (pointK xB)) 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) hzxAi hzxBi) ?_
    refine Eq.trans (rel_vertex T IA IB (pointK xA) (pointK xB) _ _) ?_
    exact congrArg ((HA.vertexIncl (relDiagram P R hP (productSupport (pointK xA) (pointK xB)))
      (productIndex IA IB)).f 0).hom hbPe
  have hresf : ∀ (N : KSet (X × Y)) (hN : N = fullSupport _) (M : KSet (X × Y))
      (hMN : M.1 ⊆ N.1) (z : ((virtualRel P R hP).obj N).X 0),
      (((virtualRel P R hP).res N M hMN).f 0).hom z =
        (((virtualRel P R hP).res (fullSupport _) M (Set.subset_univ _)).f 0).hom
          (((eqToHom (congrArg (virtualRel P R hP).obj hN)).f 0).hom z) := by
    intro N hN M hMN z
    exact kres_eq (virtualRel P R hP) hN hMN (Set.subset_univ _) z
  have hrr := tensor_restrict_apply
    ((virtualRel A R hA).res (fullSupport X) (pointK xA) (Set.subset_univ _))
    ((virtualRel B R hB).res (fullSupport Y) (pointK xB) (Set.subset_univ _))
    (T.rel (pointK xA) (pointK xB)) (T.rel (fullSupport X) (fullSupport Y)) _
    (T.rel_restrict (show (pointK xA).1 ⊆ (fullSupport X).1 from Set.subset_univ _)
      (show (pointK xB).1 ⊆ (fullSupport Y).1 from Set.subset_univ _)) yA yB
  have hzPa := hzPai.trans ((congrArg₂ (fun a b => ((T.rel (pointK xA) (pointK xB)).f 0).hom
        (HA.tensorIn ((virtualRel A R hA).obj (pointK xA))
          ((virtualRel B R hB).obj (pointK xB)) 0 0 0 (add_zero 0) (a ⊗ₜ[R] b)))
      hzA.symm hzB.symm).trans (hrr.trans (hresf _ productSupport_fullSupport _
        (productSupport_mono (Set.subset_univ _) (Set.subset_univ _)) _)))
  obtain ⟨b', zx', zPa', hzx1, hzPa', hclsx, hζ'⟩ := transport_rep P R hP uP _ (xA, xB) hps
    (productIndex IA IB) y0 pP hxM _ hNP bP zxP hzx zPa hclsM _ hzPa wP vP0 ζP hζP
  have hloP := locallyOrientable_ref P pA f g hc hr hdim hlo
  obtain ⟨O', e', he'⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists _ _ _ P R
      hP hloP
  obtain ⟨-, hexa⟩ := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _
    P R hP O' hloP uP e' he'
  obtain ⟨ja, hja, -⟩ := hexa
  have φc := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_data P R hP
  let v' : (pullbackOrientation g O).fiber (xA, xB) :=
    (pullbackFiber g O (xA, xB)).symm (k • v)
  have hv' : pullbackFiber g O (xA, xB) v' = k • v :=
    (pullbackFiber g O (xA, xB)).apply_symm_apply (k • v)
  let θ0 : O'.fiber (xA, xB) :=
    thetaX P R
      (pullbackOrientation g O)
      (ec P pA f g hc hr hdim O oe) O' e' (xA, xB)
      ((1 : R) ⊗ₜ[ℤ] v')
  have hRV : RefValue P R pA O oe f m (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • v))
      (productIndex IA IB) y0 hy0 wP ((k : R) • cP) := by
    have h := refValue_zsmul P R pA O oe f m (g (xA, xB)) _ (productIndex IA IB) y0 hy0 wP cP k hRef
    rw [← TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul R k cP] at h
    exact h
  have hread : ∀ (I : Finset _) (y : P.Regular I)
      (p : GA.Foot P.transitions ∅ I y.val (P.base (xA, xB))) (hy : y.val ∉ P.charts.bd I)
      (w : GA.ObsLine P.lab I R) (r : GA.interiorLine P I y R),
      RefValue P R pA O oe f m (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • v)) I y hy w r →
      (eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom (e' I (xA, xB) y p θ0 w) = r :=
    fun I y p hy w r h =>
      refValue_read P pA f g hc hr hdim O oe he R O' e' he' m hm
        (xA, xB) I y p hy v' 1 ((1 : R) ⊗ₜ[ℤ] (k • v)) (by rw [hv']) w r h
  have hzxk : (((virtualRel P R hP).obj (pointK (xA, xB))).iCycles 0).hom (k • zx') =
      ((HA.vertexIncl (relDiagram P R hP (pointK (xA, xB))) (productIndex IA IB)).f 0).hom
        (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
            (pointK (xA, xB))).extendXIso (chainIndex (chainShift P)) hNP).inv.hom
          (((sliceChainMap P R (productIndex IA IB) (pointK (xA, xB))).f _).hom (k • b'))) := by
    simp only [map_zsmul, hzx1]
  have hζk : ((slicePair P R (productIndex IA IB) y0).iCycles _).hom (k • ζP) =
      ((evalChains P.lab Finset.univ _
          (sliceChainAct P R (productIndex IA IB) (pointK (xA, xB)))
          (obsCross P R uP (productIndex IA IB) wP vP0) ≫
        toPoint (sliceSupport P (productIndex IA IB) (pointK (xA, xB))) (y0, 0)
          (slice_point_mem P (productIndex IA IB) (pointK (xA, xB)) (xA, xB)
            (Set.mem_singleton _) y0 pP)).f _).hom (k • b') := by
    simp only [map_zsmul, hζ']
  have hck : ((slicePair P R (productIndex IA IB) y0).homologyπ _).hom (k • ζP) =
      crossN R uP.leibniz y0 (0 : GA.E P.lab (Finset.univ \ productIndex IA IB))
        (GA.regDim P (productIndex IA IB))
        (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) _ hn ((k : R) • cP) vP0 := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul R, hcP, crossN_smul_left]
  have hpv : pointValue P R hP φc O' ja (xA, xB) (k • zx') = θ0 :=
    pointValue_of_rep P R hP φc O' uP e' ja hja (xA, xB) (productIndex IA IB) y0 pP hy0 _ hn
      hNP (k • b') (k • zx') hzxk wP hwP vP0 hvP0 (k • ζP) hζk ((k : R) • cP) hck θ0
      (hread _ _ _ _ _ _ hRV)
  refine ⟨k • zPa', ?_, ?_⟩
  · simp only [map_zsmul, hzPa']
  · refine rel_value_of_pointValue P R hP φc O' uP e' ja hja (xA, xB) (k • zPa') θ0 ?_ _ hread
    have hk : (((virtualRel P R hP).obj (pointK (xA, xB))).homologyπ 0).hom (k • zPa') =
        (((virtualRel P R hP).obj (pointK (xA, xB))).homologyπ 0).hom (k • zx') := by
      simp only [map_zsmul, hclsx]
    refine Eq.trans ?_ hpv
    unfold pointValue
    rw [hk]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
