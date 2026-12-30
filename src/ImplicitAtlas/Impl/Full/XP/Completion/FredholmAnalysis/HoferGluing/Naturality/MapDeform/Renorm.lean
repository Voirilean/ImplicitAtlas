import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.LinearAlgebra

/-! # Changing the fixed Banach spaces of an arbitrary geometric transport -/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet


open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

-- Generalization of ChoiceIndep.Tube.Ctrl.Anal.renormTubeDeformFamily
-- to transports of arbitrary data, used with both the broken and the glued norms.
private theorem conjugated_trans {W₁ Y₁ W₂ Y₂ W₃ Y₃ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    (D : W₁ →L[ℝ] Y₁) (e₁ : W₁ ≃L[ℝ] W₂) (f₁ : Y₁ ≃L[ℝ] Y₂)
    (e₂ : W₂ ≃L[ℝ] W₃) (f₂ : Y₂ ≃L[ℝ] Y₃) :
    conjugated (conjugated D e₁ f₁) e₂ f₂ = conjugated D (e₁.trans e₂) (f₁.trans f₂) := by
  ext w
  rfl


def renorm {m m' : FloerModelledDatum T p q k δ} (F : FloerTransport m m')
    {W' Y' : Type}
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    (eW : F.W ≃L[ℝ] W') (eY : F.Y ≃L[ℝ] Y') :
    FloerTransport m m' :=
  let df := F.geometric.some
  letI := df.normedWs
  letI := df.spaceWs
  letI := df.normedYs
  letI := df.spaceYs
  let entry := F.entry.trans eW
  let exit := F.exit.trans eY
  let entry' := F.entry'.trans eW
  let exit' := F.exit'.trans eY
  let conj := mkConjugation' m.op entry exit m.fredholm
  let conj' := mkConjugation' m'.op entry' exit' m'.fredholm
  let conjMap : (F.W →L[ℝ] F.Y) → (W' →L[ℝ] Y') :=
    fun D => conjugated D eW eY
  have hconj_cont : Continuous conjMap := by
    have h1 : Continuous (fun D : F.W →L[ℝ] F.Y =>
        D.comp eW.symm.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℝ W' F.W F.Y).flip
        eW.symm.toContinuousLinearMap).continuous
    have h2 : Continuous (fun D : W' →L[ℝ] F.Y =>
        eY.toContinuousLinearMap.comp D) :=
      (ContinuousLinearMap.compL ℝ W' F.Y Y' eY.toContinuousLinearMap).continuous
    exact h2.comp h1
  let path' : Path (⟨conjugated m.op entry exit, conj.fredholm⟩ : Locus W' Y')
      (⟨conjugated m'.op entry' exit', conj'.fredholm⟩ : Locus W' Y') :=
    { toFun := fun t =>
        ⟨conjMap (F.path t).1,
          (mkConjugation' (F.path t).1 eW eY (F.path t).2).fredholm⟩
      continuous_toFun :=
        (hconj_cont.comp (continuous_subtype_val.comp F.path.continuous)).subtype_mk _
      source' := Subtype.ext (by
        change conjMap (F.path 0).1 = conjugated m.op entry exit
        rw [F.path.source]
        exact conjugated_trans m.op F.entry F.exit eW eY)
      target' := Subtype.ext (by
        change conjMap (F.path 1).1 = conjugated m'.op entry' exit'
        rw [F.path.target]
        exact conjugated_trans m'.op F.entry' F.exit' eW eY) }
  let dataFam' : FloerDataFamily m m' W' Y' entry exit entry' exit'
      (fun t => (path' t).1) :=
    { weight := df.weight
      continuous_weight := df.continuous_weight
      weight_zero := df.weight_zero
      weight_one := df.weight_one
      R := df.R
      stage := df.stage
      path_zero := df.path_zero
      map_zero := df.map_zero
      path_one := df.path_one
      map_one := df.map_one
      minWeight := df.minWeight
      minWeight_pos := df.minWeight_pos
      minWeight_le := df.minWeight_le
      continuous_data := df.continuous_data
      Ws := df.Ws
      normedWs := df.normedWs
      spaceWs := df.spaceWs
      Ys := df.Ys
      normedYs := df.normedYs
      spaceYs := df.spaceYs
      src := df.src
      tgt := df.tgt
      op := df.op
      models := df.models
      Φ := fun t => eW.symm.trans (df.Φ t)
      Ψ := fun t => eY.symm.trans (df.Ψ t)
      srcTransport := df.srcTransport
      tgtTransport := df.tgtTransport
      srcTransport_zero := df.srcTransport_zero
      tgtTransport_zero := df.tgtTransport_zero
      continuous_srcTransport := df.continuous_srcTransport
      continuous_tgtTransport := df.continuous_tgtTransport
      src_rep := fun t w ξ h => df.src_rep t (eW.symm w) ξ h
      tgt_rep := fun t w η h => df.tgt_rep t (eY.symm w) η h
      entry_rep := fun w ξ h => by
        have : eW.symm (entry w) = F.entry w := eW.symm_apply_apply _
        change (df.src 0).rel (df.Φ 0 (eW.symm (entry w))) ξ
        rw [this]
        exact df.entry_rep w ξ h
      exit_rep := fun w η h => by
        have : eY.symm (exit w) = F.exit w := eY.symm_apply_apply _
        change (df.tgt 0).rel (df.Ψ 0 (eY.symm (exit w))) η
        rw [this]
        exact df.exit_rep w η h
      entry_rep' := fun w ξ h => by
        have : eW.symm (entry' w) = F.entry' w := eW.symm_apply_apply _
        change (df.src 1).rel (df.Φ 1 (eW.symm (entry' w))) ξ
        rw [this]
        exact df.entry_rep' w ξ h
      exit_rep' := fun w η h => by
        have : eY.symm (exit' w) = F.exit' w := eY.symm_apply_apply _
        change (df.tgt 1).rel (df.Ψ 1 (eY.symm (exit' w))) η
        rw [this]
        exact df.exit_rep' w η h
      path_eq := fun t => by
        change conjugated (F.path t).1 eW eY =
          conjugated (df.op t) (eW.symm.trans (df.Φ t)).symm
            (eY.symm.trans (df.Ψ t)).symm
        rw [df.path_eq t]
        ext w
        rfl }
  { W := W'
    Y := Y'
    entry := entry
    exit := exit
    entry' := entry'
    exit' := exit'
    conj := conj
    conj' := conj'
    path := path'
    geometric := ⟨dataFam'⟩ }

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
