import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Chain
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeHomology

/-!
# The exterior product on vertex chains and on homology classes
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund (ezMap_vertex vert_map)

section Complexes

variable {R : Type} [CommRing R] (C D E : HA.ComplexOf R) (f : HA.tensorCx C D ⟶ E)

theorem tensor_cycle (a : C.X 0) (b : D.X 0) (ha : (C.d 0 1).hom a = 0)
    (hb : (D.d 0 1).hom b = 0) :
    (E.d 0 1).hom ((f.f 0).hom (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) = 0 := by
  have h := ConcreteCategory.congr_hom (f.comm 0 1)
    (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))
  change (E.d 0 1).hom ((f.f 0).hom (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) =
    (f.f 1).hom (((HA.tensorCx C D).d 0 1).hom
      (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) at h
  have hd : ((HA.tensorCx C D).d 0 1).hom (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b)) =
      0 := by
    change ((HA.tensorCx C D).d 0 (0 + 1)).hom
      (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b)) = 0
    rw [HA.tensorCx_d]
    change HA.tensorD C D 0 (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b)) = 0
    rw [HA.tensorD_in]
    have ha' : C.d 0 (0 + 1) a = 0 := ha
    have hb' : D.d 0 (0 + 1) b = 0 := hb
    rw [ha', hb', TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero,
      smul_zero, add_zero]
  rw [h, hd, map_zero]

theorem tensor_boundary (a a' : C.X 0) (b b' : D.X 0) (u : C.X (-1))
    (hu : (C.d (-1) 0).hom u = a - a') (v : D.X (-1)) (hv : (D.d (-1) 0).hom v = b - b')
    (hb : (D.d 0 1).hom b = 0) (ha' : (C.d 0 1).hom a' = 0) :
    ∃ w : E.X (-1), (E.d (-1) 0).hom w =
      (f.f 0).hom (HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b)) -
        (f.f 0).hom (HA.tensorIn C D 0 0 0 (add_zero 0) (a' ⊗ₜ[R] b')) := by
  set t : HA.tensorTerm C D (-1) :=
    HA.tensorIn C D (-1) (-1) 0 (by omega) (u ⊗ₜ[R] b) +
      HA.tensorIn C D (-1) 0 (-1) (by omega) (a' ⊗ₜ[R] v) with ht
  refine ⟨(f.f (-1)).hom t, ?_⟩
  have h := ConcreteCategory.congr_hom (f.comm (-1) 0) t
  change (E.d (-1) 0).hom ((f.f (-1)).hom t) =
    (f.f 0).hom (((HA.tensorCx C D).d (-1) 0).hom t) at h
  have hd : ((HA.tensorCx C D).d (-1) 0).hom t =
      HA.tensorIn C D 0 0 0 (add_zero 0) (a ⊗ₜ[R] b) -
        HA.tensorIn C D 0 0 0 (add_zero 0) (a' ⊗ₜ[R] b') := by
    have d1 : ((HA.tensorCx C D).d (-1) (-1 + 1)).hom
          (HA.tensorIn C D (-1) (-1) 0 (by omega) (u ⊗ₜ[R] b)) =
        HA.tensorIn C D (-1 + 1) (-1 + 1) 0 (by omega) ((a - a') ⊗ₜ[R] b) := by
      rw [HA.tensorCx_d]
      change HA.tensorD C D (-1) (HA.tensorIn C D (-1) (-1) 0 (by omega) (u ⊗ₜ[R] b)) = _
      rw [HA.tensorD_in]
      have hb' : D.d 0 (0 + 1) b = 0 := hb
      have hu' : C.d (-1) (-1 + 1) u = a - a' := hu
      rw [hb', hu', TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
    have d2 : ((HA.tensorCx C D).d (-1) (-1 + 1)).hom
          (HA.tensorIn C D (-1) 0 (-1) (by omega) (a' ⊗ₜ[R] v)) =
        HA.tensorIn C D (-1 + 1) 0 (-1 + 1) (by omega) (a' ⊗ₜ[R] (b - b')) := by
      rw [HA.tensorCx_d]
      change HA.tensorD C D (-1) (HA.tensorIn C D (-1) 0 (-1) (by omega) (a' ⊗ₜ[R] v)) = _
      rw [HA.tensorD_in]
      have ha'' : C.d 0 (0 + 1) a' = 0 := ha'
      have hv' : D.d (-1) (-1 + 1) v = b - b' := hv
      have hs : HA.shiftSign R 0 = 1 := rfl
      rw [ha'', hv', TensorProduct.zero_tmul, map_zero, zero_add, hs, one_smul]
    have d1' : ((HA.tensorCx C D).d (-1) 0).hom
          (HA.tensorIn C D (-1) (-1) 0 (by omega) (u ⊗ₜ[R] b)) =
        HA.tensorIn C D 0 0 0 (add_zero 0) ((a - a') ⊗ₜ[R] b) := d1
    have d2' : ((HA.tensorCx C D).d (-1) 0).hom
          (HA.tensorIn C D (-1) 0 (-1) (by omega) (a' ⊗ₜ[R] v)) =
        HA.tensorIn C D 0 0 0 (add_zero 0) (a' ⊗ₜ[R] (b - b')) := d2
    rw [ht, map_add, d1', d2', TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, map_sub]
    abel
  rw [h, hd, map_sub]

/-- A chain map out of a tensor product respects homology classes of degree zero cycles. -/
theorem tensor_class (zA zA' : C.cycles 0) (zB zB' : D.cycles 0)
    (hA : C.homologyπ 0 zA = C.homologyπ 0 zA') (hB : D.homologyπ 0 zB = D.homologyπ 0 zB')
    (z z' : E.cycles 0)
    (hz : (E.iCycles 0).hom z = (f.f 0).hom (HA.tensorIn C D 0 0 0 (add_zero 0)
      ((C.iCycles 0).hom zA ⊗ₜ[R] (D.iCycles 0).hom zB)))
    (hz' : (E.iCycles 0).hom z' = (f.f 0).hom (HA.tensorIn C D 0 0 0 (add_zero 0)
      ((C.iCycles 0).hom zA' ⊗ₜ[R] (D.iCycles 0).hom zB'))) :
    E.homologyπ 0 z = E.homologyπ 0 z' := by
  rw [HA.CompactCech.NormConeSeq.homologyπ_eq_iff_boundary] at hA hB ⊢
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  have hb : (D.d 0 1).hom ((D.iCycles 0).hom zB) = 0 :=
    ConcreteCategory.congr_hom (D.iCycles_d 0 1) zB
  have ha' : (C.d 0 1).hom ((C.iCycles 0).hom zA') = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d 0 1) zA'
  obtain ⟨w, hw⟩ := tensor_boundary C D E f _ _ _ _ u hu v hv hb ha'
  refine ⟨w, ?_⟩
  change (E.d (-1) 0).hom w = (E.iCycles 0).hom z - (E.iCycles 0).hom z'
  rw [hw, hz, hz']

end Complexes

section Vertex

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {dA dB : ℤ}
  {A : GA.Atlas X ι dA} {B : GA.Atlas Y κ dB} {P : GA.Atlas (X × Y) (ι ⊕ κ) (dA + dB)}
  {R : Type} [CommRing R]
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}

/-- The exterior product on two vertex chains is the partial product at the product vertex. -/
theorem rel_vertex (T : RelativeExteriorProduct A B P hA hB hP) (I : Finset ι) (J : Finset κ)
    (K : KSet X) (L : KSet Y) (x : ((partialRel A R I I).obj K).X 0)
    (y : ((partialRel B R J J).obj L).X 0) :
    ((T.rel K L).f 0).hom (HA.tensorIn ((virtualRel A R hA).obj K) ((virtualRel B R hB).obj L)
        0 0 0 (add_zero 0)
        (((HA.vertexIncl (relDiagram A R hA K) I).f 0).hom x ⊗ₜ[R]
          ((HA.vertexIncl (relDiagram B R hB L) J).f 0).hom y)) =
      ((HA.vertexIncl (relDiagram P R hP (productSupport K L)) (productIndex I J)).f 0).hom
        (((T.partialProduct I I J J K L).f 0).hom
          (HA.tensorIn ((partialRel A R I I).obj K) ((partialRel B R J J).obj L) 0 0 0
            (add_zero 0) (x ⊗ₜ[R] y))) := by
  obtain ⟨h, u, hu, heq⟩ := T.rel_induced K L
  have hr := congrArg (fun m => (m.f 0).hom
    (HA.tensorIn ((virtualRel A R hA).obj K) ((virtualRel B R hB).obj L) 0 0 0 (add_zero 0)
      (((HA.vertexIncl (relDiagram A R hA K) I).f 0).hom x ⊗ₜ[R]
        ((HA.vertexIncl (relDiagram B R hB L) J).f 0).hom y))) heq
  have hL : ((HA.tensorMap (eqToHom (virtualRel_obj A R hA K))
        (eqToHom (virtualRel_obj B R hB L))).f 0).hom
      (HA.tensorIn ((virtualRel A R hA).obj K) ((virtualRel B R hB).obj L) 0 0 0 (add_zero 0)
        (((HA.vertexIncl (relDiagram A R hA K) I).f 0).hom x ⊗ₜ[R]
          ((HA.vertexIncl (relDiagram B R hB L) J).f 0).hom y)) =
      HA.tensorIn ((virtualRel A R hA).obj K) ((virtualRel B R hB).obj L) 0 0 0 (add_zero 0)
        (((HA.vertexIncl (relDiagram A R hA K) I).f 0).hom x ⊗ₜ[R]
          ((HA.vertexIncl (relDiagram B R hB L) J).f 0).hom y) :=
    HA.tensorMapAux_in _ _ 0 0 0 (add_zero 0) _ _
  refine (congrArg ((T.rel K L).f 0).hom hL.symm).trans (hr.trans ?_)
  change ((HA.totalMap u ≫ reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
      productIndex_strictMono (relDiagram P R hP (productSupport K L))).f 0).hom
    (HA.ezMap (relDiagram A R hA K) (relDiagram B R hB L) 0
      (HA.tensorIn (HA.totalDiagram (relDiagram A R hA K))
        (HA.totalDiagram (relDiagram B R hB L)) 0 0 0 (add_zero 0)
        (((HA.vertexIncl (relDiagram A R hA K) I).f 0).hom x ⊗ₜ[R]
          ((HA.vertexIncl (relDiagram B R hB L) J).f 0).hom y))) = _
  erw [ezMap_vertex]
  refine (vert_map _ _ _ (I, J) _).trans ?_
  rw [hu (I, J) (I, J) le_rfl]
  rfl

end Vertex

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
