import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Specs.Full.XP.HoferLocalCompactReduction
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.StagePair.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.Base.Basic

/-!
# [FH93] Compactness of zeroth-order perturbations along an end-fixed unitary loop

This is the reduction of `FloerUnitaryLoopCompact` (`XT3_FA2_HOFER_LOCAL_FH93_COMPACT`) to two
flat child cards:

* `XT3_FA2_HOFER_LOCAL_FH93_COMPACT_STAGE` (`FloerStagePairCompact`): the zeroth-order
  compactness of the conjugated difference of two modelled linearizations whose Floer stages
  agree with their Hamiltonians, almost complex structures and maps outside a bounded axial
  strip, with models matched through a periodic, smooth, complex-linear, symplectic,
  end-identity transport of the fibres.
* `XT3_FA2_HOFER_LOCAL_FH93_COMPACT_BASE` (`FloerUnitaryLoopBasepoint`): the operator path of a
  unitary loop starts at the base operator.

The reduction identifies `L.path s` with `Ψ_s⁻¹ ∘ op_s ∘ Φ_s` via `FloerDataFamily.path_eq`,
builds the comparison of the base models with the models at `s` from
`FloerDataFamily.entry_rep`/`src_rep` and `exit_rep`/`tgt_rep`, converts the agreement of the
stages outside `endCut` from `FloerUnitaryLoop.end_fixed`, obtains completeness of `Ws s` and
`Ys s` from the realization property of the models, and applies `FloerStagePairCompact`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

private theorem conj_symm {W W' Y Y' : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (D : W' →L[ℝ] Y') (e : W ≃L[ℝ] W') (f : Y ≃L[ℝ] Y') :
    conjugated D e.symm f.symm =
      (f.symm : Y' →L[ℝ] Y).comp ((D : W' →L[ℝ] Y').comp (e : W →L[ℝ] W')) := by
  simp [conjugated]

theorem proved : FloerUnitaryLoopCompact := by
  intro T p q k δ m L s
  let R : ℕ := max m.R L.family.R
  let st₀ : FloerStage T p q k δ R := m.stage.enlarge (le_max_left _ _)
  let st₁ : FloerStage T p q k (L.family.weight s) R :=
    (L.family.stage s).enlarge (le_max_right _ _)
  -- norms on the model spaces of the family
  letI : NormedAddCommGroup (L.family.Ws s) := L.family.normedWs s
  letI : NormedSpace ℝ (L.family.Ws s) := L.family.spaceWs s
  letI : NormedAddCommGroup (L.family.Ys s) := L.family.normedYs s
  letI : NormedSpace ℝ (L.family.Ys s) := L.family.spaceYs s
  -- completeness of the model spaces of the family
  haveI : CompleteSpace (L.family.Ws s) :=
    Carrier.completeSpace (S := sourceSpace (L.family.src s).choice)
      (L.family.src s).isRealization
  haveI : CompleteSpace (L.family.Ys s) :=
    Carrier.completeSpace (S := targetSpace (L.family.tgt s).choice)
      (L.family.tgt s).isRealization
  have hfix : ∀ y : PlaneCoord, L.endCut ≤ |y 1| →
      st₀.path.H (y 1) = st₁.path.H (y 1) ∧
      st₀.path.J (y 1) = st₁.path.J (y 1) ∧
      floerPoint st₀.map y = floerPoint st₁.map y := by
    intro y hy
    obtain ⟨hH, hJ, hmap⟩ := L.end_fixed s y hy
    exact ⟨hH.symm, hJ.symm, hmap.symm⟩
  have hsrc : ∀ (w : m.W) (ξ : PlaneCoord → T.E), m.src.rel w ξ →
      (L.family.src s).rel (L.family.Φ s w)
        (fun y => L.family.srcTransport s y (ξ y)) := by
    intro w ξ hξ
    exact L.family.src_rep s w ξ (L.family.entry_rep w ξ hξ)
  have htgt : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel w η →
      (L.family.tgt s).rel (L.family.Ψ s w)
        (fun y => (L.family.srcTransport s y : T.E →L[ℝ] T.E).comp (η y)) := by
    intro w η hη
    have h1 := L.family.tgt_rep s w η (L.family.exit_rep w η hη)
    have hfun : (fun y => (L.family.tgtTransport s y : T.E →L[ℝ] T.E).comp (η y)) =
        fun y => (L.family.srcTransport s y : T.E →L[ℝ] T.E).comp (η y) := by
      funext y
      rw [L.transport_eq s y]
    rwa [hfun] at h1
  have hmain := StagePair.proved T p q k δ (L.family.weight s) R st₀ st₁
    (L.weight_const s) L.endCut hfix
    m.W m.Y (L.family.Ws s) (L.family.Ys s)
    m.src m.tgt m.op m.models
    (L.family.src s) (L.family.tgt s) (L.family.op s) (L.family.models s)
    (L.family.Φ s) (L.family.Ψ s) (L.family.srcTransport s)
    (L.transport_periodic s) (L.transport_smooth_in_y s) (L.transport_complex s)
    (L.transport_symp s) (L.transport_end_id s) hsrc htgt
  have hPs : (L.path s).val =
      (L.family.Ψ s).symm.toContinuousLinearMap.comp
        ((L.family.op s).comp (L.family.Φ s).toContinuousLinearMap) := by
    rw [L.family.path_eq s]
    exact conj_symm (L.family.op s) (L.family.Φ s) (L.family.Ψ s)
  have hP0 : (L.path 0).val = m.op := Base.proved T p q k δ m L
  rw [hPs, hP0]
  exact hmain

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction
