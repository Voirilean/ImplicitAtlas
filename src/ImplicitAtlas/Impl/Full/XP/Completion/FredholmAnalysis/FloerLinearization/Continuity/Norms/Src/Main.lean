import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Setup
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Patch
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.TailBand

/-!
# Continuity of the pulled-back source norms under geometric trivializations (C.13)

Assembles the patch norm continuity (`Patch.lean`) and full tail norm continuity (`TailFar.lean`
and `TailBand.lean`) into `FloerGeometricSrcNormsContinuous`.
-/

noncomputable section

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Metric Set
open scoped Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src

/-- **C.13 · Source half of norm continuity under geometric trivializations**:
given the local and tail multiplier continuity hypotheses `hl` and `ht`, for every geometric
trivialization `g` over an open `U` in `FloerOperatorTopology` and every `x₁ ∈ U`, the pulled-back
source norms `‖g.toTrivialization.srcIso x w‖` vary continuously with `x` uniformly in `w : g.W`. -/
theorem proved (hl : FloerLocalMultiplierContinuity) (ht : FloerTailMultiplierContinuity) :
    FloerGeometricSrcNormsContinuous := by
  intro T p q k δ x₀ U _ _ g x₁ ε hε
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  let c₀ := g.toTrivialization.srcRef.choice
  let N_terms : ℝ := (c₀.m : ℝ) + 2
  have hN_pos : 0 < N_terms := by positivity
  have hεN : 0 < ε / N_terms := div_pos hε hN_pos
  have hpatch : ∀ j : Fin c₀.m,
      ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
        ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong x₀.1.raw), ξ ∈ c₀.sourceCarrier →
          let base := x₀.castPoint (c₀.patch j).base
          let dim := (c₀.patch j).dim
          let fr : T.E ≃L[ℝ] (Fin dim → ℝ) := x₀.targetEquiv.symm.trans (c₀.patch j).frame
          let ζx : PlaneCoord → T.E := fun y =>
            x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
          let ζ₁ : PlaneCoord → T.E := fun y =>
            x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
          chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x.1.castMap base dim fr ζx -
             castPatchExpr x₁.1.castMap base dim fr ζ₁) ≤ (ε / N_terms) * c₀.sourceNorm ξ :=
    fun j => patch_diff_continuous hl g x₁ j hεN
  choose O_p hO_p_open hx₁_p hpatch_bound using hpatch
  have htail : ∀ b : Bool,
      ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
        ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong x₀.1.raw), ξ ∈ c₀.sourceCarrier →
          let A := x₀.castTube b (c₀.tube b)
          let ζx : PlaneCoord → T.E := fun y =>
            x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
          let ζ₁ : PlaneCoord → T.E := fun y =>
            x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
          floerTailNorm k δ c₀.cut
            (fun y => castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) ≤
            (ε / N_terms) * c₀.sourceNorm ξ :=
    fun b => tail_diff_continuous hl ht g x₁ b hεN
  choose O_t hO_t_open hx₁_t htail_bound using htail
  let O_tot : Set (FloerParameterFiber T p q k δ) :=
    (⋂ j : Fin c₀.m, O_p j) ∩ (⋂ b : Bool, O_t b)
  have hO_tot_open : IsOpen O_tot :=
    (isOpen_iInter_of_finite hO_p_open).inter (isOpen_iInter_of_finite hO_t_open)
  have hx₁_tot : x₁.1 ∈ O_tot :=
    ⟨mem_iInter.2 hx₁_p, mem_iInter.2 hx₁_t⟩
  filter_upwards [(hO_tot_open.preimage continuous_subtype_val).mem_nhds hx₁_tot] with x hx w
  obtain ⟨ξ, hξ_rel⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
  have hξ_mem : ξ ∈ c₀.sourceCarrier := g.toTrivialization.srcRef.isRealization.rep_mem w ξ hξ_rel
  have hw_norm : ‖w‖ = c₀.sourceNorm ξ := g.toTrivialization.srcRef.isRealization.norm_rep w ξ hξ_rel
  have hrel_x := g.toTrivialization.src_rep x w ξ hξ_rel
  have hrel_1 := g.toTrivialization.src_rep x₁ w ξ hξ_rel
  have hnorm_x : ‖g.toTrivialization.srcIso x w‖ =
      (g.toTrivialization.srcModel x).choice.sourceNorm
        (floerTransportSection (g.toTrivialization.srcTransport x) ξ) :=
    (g.toTrivialization.srcModel x).isRealization.norm_rep _ _ hrel_x
  have hnorm_1 : ‖g.toTrivialization.srcIso x₁ w‖ =
      (g.toTrivialization.srcModel x₁).choice.sourceNorm
        (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ) :=
    (g.toTrivialization.srcModel x₁).isRealization.norm_rep _ _ hrel_1
  have hmem_x := (g.toTrivialization.srcModel x).isRealization.rep_mem _ _ hrel_x
  have hmem_1 := (g.toTrivialization.srcModel x₁).isRealization.rep_mem _ _ hrel_1
  have hcast_x := cast_sourceNorm_eq x₀ x.1 c₀ (g.toTrivialization.srcModel x).choice
    (g.same_src_choice x) (floerTransportSection (g.toTrivialization.srcTransport x) ξ)
  have hcast_1 := cast_sourceNorm_eq x₀ x₁.1 c₀ (g.toTrivialization.srcModel x₁).choice
    (g.same_src_choice x₁) (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ)
  have hcarr_x := cast_sourceCarrier_mem x₀ x.1 c₀ (g.toTrivialization.srcModel x).choice
    (g.same_src_choice x) hmem_x
  have hcarr_1 := cast_sourceCarrier_mem x₀ x₁.1 c₀ (g.toTrivialization.srcModel x₁).choice
    (g.same_src_choice x₁) hmem_1
  rw [hnorm_x, hnorm_1, hcast_x, hcast_1, hw_norm]
  let ζx : PlaneCoord → T.E := fun y =>
    x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
  let ζ₁ : PlaneCoord → T.E := fun y =>
    x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
  let fr : ∀ j : Fin c₀.m, T.E ≃L[ℝ] (Fin (c₀.patch j).dim → ℝ) := fun j =>
    x₀.targetEquiv.symm.trans (c₀.patch j).frame
  have hsub_split :
      |((∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2
          (castPatchExpr x.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζx)) +
        (∑ b : Bool, floerTailNorm k δ c₀.cut
          (castTubeExpr x.1.castMap b (x₀.castTube b (c₀.tube b)) ζx))) -
       ((∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2
          (castPatchExpr x₁.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζ₁)) +
        (∑ b : Bool, floerTailNorm k δ c₀.cut
          (castTubeExpr x₁.1.castMap b (x₀.castTube b (c₀.tube b)) ζ₁)))| ≤
      (∑ j : Fin c₀.m,
        |chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζx) -
         chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x₁.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζ₁)|) +
      (∑ b : Bool,
        |floerTailNorm k δ c₀.cut (castTubeExpr x.1.castMap b (x₀.castTube b (c₀.tube b)) ζx) -
         floerTailNorm k δ c₀.cut (castTubeExpr x₁.1.castMap b (x₀.castTube b (c₀.tube b)) ζ₁)|) := by
    have heq :
        ((∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζx)) +
          (∑ b : Bool, floerTailNorm k δ c₀.cut
            (castTubeExpr x.1.castMap b (x₀.castTube b (c₀.tube b)) ζx))) -
        ((∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x₁.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζ₁)) +
          (∑ b : Bool, floerTailNorm k δ c₀.cut
            (castTubeExpr x₁.1.castMap b (x₀.castTube b (c₀.tube b)) ζ₁))) =
        (∑ j : Fin c₀.m,
          (chartSobolevNormVec (c₀.patch j).region k 2
              (castPatchExpr x.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζx) -
           chartSobolevNormVec (c₀.patch j).region k 2
              (castPatchExpr x₁.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζ₁))) +
        (∑ b : Bool,
          (floerTailNorm k δ c₀.cut (castTubeExpr x.1.castMap b (x₀.castTube b (c₀.tube b)) ζx) -
           floerTailNorm k δ c₀.cut (castTubeExpr x₁.1.castMap b (x₀.castTube b (c₀.tube b)) ζ₁))) := by
      simp only [Finset.sum_sub_distrib]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  refine hsub_split.trans ?_
  have hp_sum : (∑ j : Fin c₀.m,
      |chartSobolevNormVec (c₀.patch j).region k 2
          (castPatchExpr x.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζx) -
       chartSobolevNormVec (c₀.patch j).region k 2
          (castPatchExpr x₁.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζ₁)|) ≤
      (c₀.m : ℝ) * ((ε / N_terms) * c₀.sourceNorm ξ) := by
    have h1 : ∀ j : Fin c₀.m,
        |chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζx) -
         chartSobolevNormVec (c₀.patch j).region k 2
            (castPatchExpr x₁.1.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζ₁)| ≤
        (ε / N_terms) * c₀.sourceNorm ξ := fun j =>
      (abs_sub_sobolevNormVec_le (c₀.patch j).isOpen_region (hcarr_x.1 j) (hcarr_1.1 j)).trans
        (hpatch_bound j x (mem_iInter.1 hx.1 j) ξ hξ_mem)
    exact (Finset.sum_le_sum fun j _ => h1 j).trans (by simp [nsmul_eq_mul])
  have ht_sum : (∑ b : Bool,
      |floerTailNorm k δ c₀.cut (castTubeExpr x.1.castMap b (x₀.castTube b (c₀.tube b)) ζx) -
       floerTailNorm k δ c₀.cut (castTubeExpr x₁.1.castMap b (x₀.castTube b (c₀.tube b)) ζ₁)|) ≤
      2 * ((ε / N_terms) * c₀.sourceNorm ξ) := by
    have h1 : ∀ b : Bool,
        |floerTailNorm k δ c₀.cut (castTubeExpr x.1.castMap b (x₀.castTube b (c₀.tube b)) ζx) -
         floerTailNorm k δ c₀.cut (castTubeExpr x₁.1.castMap b (x₀.castTube b (c₀.tube b)) ζ₁)| ≤
        (ε / N_terms) * c₀.sourceNorm ξ := fun b =>
      (abs_sub_floerTailNorm_le (hcarr_x.2 b) (hcarr_1.2 b)).trans
        (htail_bound b x (mem_iInter.1 hx.2 b) ξ hξ_mem)
    exact (Finset.sum_le_sum fun b _ => h1 b).trans (by simp [nsmul_eq_mul])
  refine (add_le_add hp_sum ht_sum).trans (le_of_eq ?_)
  dsimp only [N_terms]
  field_simp [hN_pos.ne']
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src
end
