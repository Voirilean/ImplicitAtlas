import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Cycle
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

/-! Lifting a family of slice cochains to the stratified complex, and its image under the
comparison map (6.2.6)–(6.2.7). -/

open CategoryTheory
open scoped DirectSum TensorProduct Classical
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)
  (h : GA.UnitsAt SA.atlas.lab R)

/-- A slice cochain of the closed stratum `s`, read as an element of the stratified complex. -/
def liftT (s : S) (q : ℤ) : (sliceC SA hv I R K s).X q →ₗ[R] StratumTerm SA hv R h K q :=
  (stratumIn SA hv R h K s q).comp
    (((TensorProduct.mk R (HA.flagSum (stratumDiagram SA hv R h K s) q) (lineR SA R s)).flip
        (((1 : R) ⊗ₜ[ℤ] lineGen SA s) : lineR SA R s)).comp
      ((HA.vertexInclAux (stratumDiagram SA hv R h K s) I q).comp
        ((sliceToVertex SA hv I R K s).f q).hom))

theorem liftT_apply (s : S) (q : ℤ) (g : (sliceC SA hv I R K s).X q) :
    liftT SA hv I R K h s q g =
      stratumIn SA hv R h K s q
        (HA.vertexInclAux (stratumDiagram SA hv R h K s) I q
            ((sliceToVertex SA hv I R K s).f q g) ⊗ₜ[R]
          (((1 : R) ⊗ₜ[ℤ] lineGen SA s) : lineR SA R s)) := rfl

theorem stratumD_liftT (s : S) (g : (sliceC SA hv I R K s).X 0) :
    stratumD SA hv R h K 0 (liftT SA hv I R K h s 0 g) =
      liftT SA hv I R K h s (0+1) ((sliceC SA hv I R K s).d 0 (0+1) g) +
        ∑ t : S, liftT SA hv I R K h t (0+1) (pC SA hv I R K s t 0 (0+1) rfl g) := by
  have e1 : HA.flagD (stratumDiagram SA hv R h K s) 0
      (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
        ((sliceToVertex SA hv I R K s).f 0 g)) =
      HA.vertexInclAux (stratumDiagram SA hv R h K s) I (0+1)
        ((sliceToVertex SA hv I R K s).f (0+1) ((sliceC SA hv I R K s).d 0 (0+1) g)) := by
    rw [flagD_vertex]
    exact congrArg _ (ConcreteCategory.congr_hom
      ((sliceToVertex SA hv I R K s).comm 0 (0+1)) g)
  have e0 : HA.shiftSign R 0 = 1 := by
    simp [HA.shiftSign, HA.parityOf]
  rw [liftT_apply, stratumD_tmul, e1, e0, one_smul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => ?_)
  split_ifs with h'
  · have e2 : coboundaryR SA R h'.1 h'.2 (((1 : R) ⊗ₜ[ℤ] lineGen SA s) : lineR SA R s) =
        ((cc SA s t : ℤ) : R) • (((1 : R) ⊗ₜ[ℤ] lineGen SA t) : lineR SA R t) := by
      rw [coboundaryR_tmul, coboundary_lineGen, TensorProduct.tmul_smul]
      exact (Int.cast_smul_eq_zsmul R _ _).symm
    have e3 : pushOp SA hv R h K h'.1 1 h'.2 0 (0+1) rfl
        (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
          ((sliceToVertex SA hv I R K s).f 0 g)) =
        HA.vertexInclAux (stratumDiagram SA hv R h K t) I (0+1)
          ((sliceToVertex SA hv I R K t).f (0+1)
            (slicePush SA hv I R K h'.1 1 h'.2 0 (0+1) rfl g)) := by
      unfold pushOp
      erw [flagShift_vertex]
      exact congrArg _ (sliceToVertex_push SA hv I R K h'.1 1 h'.2 0 (0+1) rfl g).symm
    have e4 : pC SA hv I R K s t 0 (0+1) rfl g =
        ((cc SA s t : ℤ) : R) • slicePush SA hv I R K h'.1 1 h'.2 0 (0+1) rfl g := by
      unfold pC
      rw [dif_pos h']
      rfl
    rw [e2, e3, e4, map_smul, liftT_apply, TensorProduct.tmul_smul, map_smul]
  · rw [show pC SA hv I R K s t 0 (0+1) rfl = 0 from dif_neg h', LinearMap.zero_apply, map_zero]

theorem stratumD_sum (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0) :
    stratumD SA hv R h K 0 (∑ s, liftT SA hv I R K h s 0 (w s)) = 0 := by
  rw [map_sum, Finset.sum_congr rfl (fun s _ => stratumD_liftT SA hv I R K h s (w s)),
    Finset.sum_add_distrib]
  rw [show (∑ s, ∑ t, liftT SA hv I R K h t (0+1) (pC SA hv I R K s t 0 (0+1) rfl (w s))) =
      ∑ t, ∑ s, liftT SA hv I R K h t (0+1) (pC SA hv I R K s t 0 (0+1) rfl (w s)) from
    Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← map_sum, ← map_add, hw t, map_zero]

/-! ## The image under the comparison map -/

/-- The regraded slice complex of the whole space. -/
abbrev topC : ComplexOf R :=
  (HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
    (sliceChains SA.atlas R I K)

/-- The regraded slice complex of the boundary. -/
abbrev bdyC : ComplexOf R :=
  (HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
    (boundarySliceChains SA.atlas R I K)

/-- The slice map of the whole space. -/
def topToVertex : topC SA I R K ⟶ (partialRel SA.atlas R I I).obj K :=
  (HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
    (sliceChainMap SA.atlas R I K)

/-- The slice map of the boundary. -/
def bdyToVertex : bdyC SA I R K ⟶ (boundaryK SA.atlas R I I).obj K :=
  (HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
    (boundarySliceChainMap SA.atlas R I K)

/-- The weighted pushforward of a top stratum on slice cochains. -/
def topG (s : S) (w : StratumWeight SA s) (hk : SA.baseStrata.dim s + 0 = d) :
    (sliceC SA hv I R K s).X 0 →ₗ[R] (topC SA I R K).X 0 :=
  regradeShift (fun i => ((slTop SA hv I R K w).f i).hom) (sdeg SA s)
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) 0 0 (by unfold sdeg; omega)

/-- The weighted pushforward of a boundary stratum on slice cochains. -/
def bdyG (s : S) (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s)
    (hk : SA.baseStrata.dim s + 1 + 0 = d) :
    (sliceC SA hv I R K s).X 0 →ₗ[R] (bdyC SA I R K).X (0+1) :=
  regradeShift (fun i => ((slBdy SA hv I R K w hs).f i).hom) (sdeg SA s)
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) 0 (0+1) (by unfold sdeg; omega)

/-- A boundary cochain and a relative cochain, as an element of the absolute cone. -/
def absPair : (((boundaryK SA.atlas R I I).obj K).X (0+1) ×
      ((partialRel SA.atlas R I I).obj K).X 0) →ₗ[R]
    ((absDiagram SA.atlas R h K).obj I I le_rfl).X 0 where
  toFun p := p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem topOp_vertex (s : S) (w : StratumWeight SA s) (hk : SA.baseStrata.dim s + 0 = d)
    (g : (sliceC SA hv I R K s).X 0) :
    topOp SA hv R h K w 0 hk 0 0 (add_zero _).symm
      (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
        ((sliceToVertex SA hv I R K s).f 0 g)) =
    HA.vertexInclAux (absDiagram SA.atlas R h K) I 0
      (absPair SA I R K h (0, (topToVertex SA I R K).f 0 (topG SA hv I R K s w hk g))) := by
  unfold topOp
  erw [flagShift_vertex]
  refine congrArg _ ?_
  have n := regradeShift_natural (fun i => ((slTop SA hv I R K w).f i).hom)
    (fun i => ((fixTop SA hv I I R K s (onDeform SA hv R w I I) (onDeform_lc SA hv R w I I)
      (fun g p => onDeform_inv SA hv R w I I g p)).f i).hom)
    (sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s)) (sliceChainMap SA.atlas R I K)
    (fun i x => ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.f i) (slTop_slice SA hv I R K w)) x)
    (sdeg SA s) (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) 0 0 (by unfold sdeg; omega) g
  exact congrArg (((partialIncl SA.atlas R I I).app K).f 0).hom n.symm

theorem bdyOp_vertex (s : S) (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s)
    (hk : SA.baseStrata.dim s + 1 + 0 = d) (g : (sliceC SA hv I R K s).X 0) :
    bdyOp SA hv R h K hs w 0 hk 0 0 (add_zero _).symm
      (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
        ((sliceToVertex SA hv I R K s).f 0 g)) =
    HA.vertexInclAux (absDiagram SA.atlas R h K) I 0
      (absPair SA I R K h
        ((bdyToVertex SA I R K).f (0+1) (bdyG SA hv I R K s hs w hk g), 0)) := by
  unfold bdyOp
  erw [flagShift_vertex]
  refine congrArg _ ?_
  have n := regradeShift_natural (fun i => ((slBdy SA hv I R K w hs).f i).hom)
    (fun i => ((fixBdy SA hv I I R K hs (onDeform SA hv R w I I) (onDeform_lc SA hv R w I I)
      (fun g p => onDeform_inv SA hv R w I I g p)).f i).hom)
    (sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s))
    (boundarySliceChainMap SA.atlas R I K)
    (fun i x => ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.f i) (slBdy_slice SA hv I R K w hs)) x)
    (sdeg SA s) (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) 0 (0+1) (by unfold sdeg; omega) g
  have e0 : HA.shiftSign R 0 = 1 := by
    simp [HA.shiftSign, HA.parityOf]
  unfold bdyComp
  rw [e0, one_smul]
  exact congrArg (LinearMap.inl R _ _) n.symm

variable (F : StratumFrames SA)

/-- The top-dimensional part of the image of a family of slice cochains. -/
def projB (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) : (topC SA I R K).X 0 :=
  if ht : SA.baseStrata.dim s = d then
    topG SA hv I R K s (F.weight SA s ht (lineGen SA s)) (by omega) (w s)
  else 0

/-- The boundary part of the image of a family of slice cochains. -/
def projA (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) : (bdyC SA I R K).X (0+1) :=
  if hs : s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1 then
    ∑ t : S, if h' : s ≤ t ∧ SA.baseStrata.dim t = d then
      ((cc SA s t : ℤ) : R) • bdyG SA hv I R K s hs.1
        (StratumWeight.restrict h'.1 (F.weight SA t h'.2 (lineGen SA t))) (by omega) (w s)
    else 0
  else 0

/-- The image of the family in the absolute cone of the diagonal vertex. -/
def projG (w : ∀ s, (sliceC SA hv I R K s).X 0) :
    ((absDiagram SA.atlas R h K).obj I I le_rfl).X 0 :=
  absPair SA I R K h ((bdyToVertex SA I R K).f (0+1) (∑ s, projA SA hv I R K F w s),
    (topToVertex SA I R K).f 0 (∑ s, projB SA hv I R K F w s))

theorem topSummand_liftT (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) :
    topSummand SA hv R h K F s 0
      (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
          ((sliceToVertex SA hv I R K s).f 0 (w s)) ⊗ₜ[R]
        (((1 : R) ⊗ₜ[ℤ] lineGen SA s) : lineR SA R s)) =
    HA.vertexInclAux (absDiagram SA.atlas R h K) I 0
      (absPair SA I R K h (0, (topToVertex SA I R K).f 0 (projB SA hv I R K F w s))) := by
  refine ((liftLine_tmul _ _ _ _).trans (one_smul _ _)).trans ?_
  unfold topPart projB
  split_ifs with ht
  · change topOp SA hv R h K (F.weight SA s ht (lineGen SA s)) 0 (by omega) 0 0 (add_zero _).symm
      (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
        ((sliceToVertex SA hv I R K s).f 0 (w s))) = _
    exact topOp_vertex SA hv I R K h s _ _ (w s)
  · rw [map_zero, show (absPair SA I R K h (0, 0)) = 0 from map_zero _, map_zero]
    rfl

theorem bdySummand_liftT (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) :
    bdySummand SA hv R h K F s 0
      (HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
          ((sliceToVertex SA hv I R K s).f 0 (w s)) ⊗ₜ[R]
        (((1 : R) ⊗ₜ[ℤ] lineGen SA s) : lineR SA R s)) =
    HA.vertexInclAux (absDiagram SA.atlas R h K) I 0
      (absPair SA I R K h ((bdyToVertex SA I R K).f (0+1) (projA SA hv I R K F w s), 0)) := by
  have zero : (absPair SA I R K h ((bdyToVertex SA I R K).f (0+1) 0, 0)) = 0 := by
    rw [map_zero]
    exact map_zero (absPair SA I R K h)
  refine ((liftLine_tmul _ _ _ _).trans (one_smul _ _)).trans ?_
  unfold bdyPart projA
  split_ifs with hs
  swap
  · rw [zero, map_zero]
    rfl
  set γ := HA.vertexInclAux (stratumDiagram SA hv R h K s) I 0
    ((sliceToVertex SA hv I R K s).f 0 (w s)) with hγ
  have pairSum : ∀ a : S → (bdyC SA I R K).X (0+1),
      absPair SA I R K h ((bdyToVertex SA I R K).f (0+1) (∑ t, a t), 0) =
        ∑ t, absPair SA I R K h ((bdyToVertex SA I R K).f (0+1) (a t), 0) := by
    intro a
    rw [← map_sum, map_sum]
    refine congrArg _ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum, Finset.sum_const_zero]
  refine Eq.trans ?_ (congrArg (HA.vertexInclAux (absDiagram SA.atlas R h K) I 0)
    (pairSum _)).symm
  simp only [map_sum, AddMonoidHom.finset_sum_apply, LinearMap.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h'
  swap
  · rw [zero, map_zero]
    rfl
  have hd : SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := by omega
  have e := coboundary_lineGen SA h'.1 hd
  change ((bdyOpHom SA hv R h K s hs.1 0 (by omega) 0 0 (add_zero _).symm).comp
    ((StratumWeight.restrict h'.1).comp (F.weight SA t h'.2)))
    (SA.orientData.coboundary h'.1 hd (lineGen SA s)) γ = _
  rw [e, map_zsmul, LinearMap.smul_apply]
  change (cc SA s t) • bdyOp SA hv R h K hs.1
    (StratumWeight.restrict h'.1 (F.weight SA t h'.2 (lineGen SA t))) 0 (by omega) 0 0
      (add_zero _).symm γ = _
  rw [hγ, bdyOp_vertex, Int.cast_smul_eq_zsmul, map_zsmul ((bdyToVertex SA I R K).f (0+1)).hom,
    ← map_zsmul (HA.vertexInclAux (absDiagram SA.atlas R h K) I 0),
    ← map_zsmul (absPair SA I R K h)]
  refine congrArg _ (congrArg _ (Prod.ext rfl ?_))
  simp only [Prod.smul_snd, smul_zero]

theorem stratumProjection_sum (w : ∀ s, (sliceC SA hv I R K s).X 0) :
    stratumProjection SA hv R h K F 0 (∑ s, liftT SA hv I R K h s 0 (w s)) =
      HA.vertexInclAux (absDiagram SA.atlas R h K) I 0 (projG SA hv I R K h F w) := by
  have one : ∀ s, stratumProjection SA hv R h K F 0 (liftT SA hv I R K h s 0 (w s)) =
      HA.vertexInclAux (absDiagram SA.atlas R h K) I 0
        (absPair SA I R K h ((bdyToVertex SA I R K).f (0+1) (projA SA hv I R K F w s),
          (topToVertex SA I R K).f 0 (projB SA hv I R K F w s))) := by
    intro s
    rw [liftT_apply, stratumProjection_in, bdySummand_liftT, topSummand_liftT, ← map_add,
      ← map_add]
    refine congrArg _ (congrArg _ (Prod.ext ?_ ?_))
    · exact add_zero _
    · exact zero_add _
  rw [map_sum, Finset.sum_congr rfl (fun s _ => one s), ← map_sum, ← map_sum]
  unfold projG
  refine congrArg _ (congrArg _ (Prod.ext ?_ ?_))
  · rw [Prod.fst_sum, map_sum]
  · rw [Prod.snd_sum]
    exact (map_sum ((topToVertex SA I R K).f 0).hom (fun s => projB SA hv I R K F w s)
      Finset.univ).symm

/-- The image of a closed family is closed. -/
theorem projG_cycle (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0) :
    ((absDiagram SA.atlas R h K).obj I I le_rfl).d 0 (0+1) (projG SA hv I R K h F w) = 0 := by
  apply ImplicitAtlas.Impl.Full.XP.HocolimFiltration.vertexIncl_injective
    (absDiagram SA.atlas R h K) I (0+1)
  rw [map_zero, ← flagD_vertex, ← stratumProjection_sum]
  have c := ConcreteCategory.congr_hom ((stratumProjectionMap SA hv R h K F hA hI).comm 0 (0+1))
    (∑ s, liftT SA hv I R K h s 0 (w s))
  simp only [ModuleCat.comp_apply] at c
  rw [stratumTotal_d] at c
  refine c.trans ?_
  change stratumProjection SA hv R h K F (0+1)
    (stratumD SA hv R h K 0 (∑ s, liftT SA hv I R K h s 0 (w s))) = 0
  rw [stratumD_sum SA hv I R K h w hw, map_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
