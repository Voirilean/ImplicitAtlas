import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.ContractPath
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.CutoffLoop
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.SmoothLoop

/-!
# Proof of `FloerStageLoopDeformSmooth` (`XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_DEFORM`)

Assembles the four-step 2D continuous deformation of a constant-weight Floer stage loop based at
a smooth end-constant datum `m.stage`:
1. `reparam_stage_homotopy`: reparametrize in `s` so the loop is constant on `[0, 1/3] ∪ [2/3, 1]`.
2. `contractPath_homotopy`: contract `(γ s).path` to `m.stage.path` at a uniform lower weight `δ'`
   and cutoff `R' = max R m.R`.
3. `cutoffLoop_homotopy`: uniformly cut off `(γ s).map` outside a large tubular strip `|y 1| ≤ S₁`
   while fixing `m.stage.map` on `[0, 1/3] ∪ [2/3, 1]`.
4. `smoothLoop_homotopy`: apply fixed-`η` 3D mollification and linear tubular blending to obtain a
   jointly smooth, end-fixed, constant-`(H, J)` loop satisfying `FloerSmoothEndFixedMapLoop`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff unitInterval

theorem proved : FloerStageLoopDeformSmooth := by
  intro T p q k δ δ₀ R m hm_sm hδ₀_pos hδ₀_le γ hγ hγ0p hγ0m hγ1p hγ1m
  letI : TopologicalSpace (FloerStage T p q k δ₀ R) := FloerStage.standard T p q k δ₀ R
  -- Step 1: Reparametrize `γ` in `s` at weight `δ₀` so `γ₁` is constant `m.stage` on `[0,1/3] ∪ [2/3,1]`.
  obtain ⟨hΓ1_cont, hΓ1_0, hΓ1_s0, hΓ1_s1, hΓ1_le, hΓ1_ge⟩ := reparam_stage_homotopy γ hγ
  dsimp only at hΓ1_0 hΓ1_s0 hΓ1_s1 hΓ1_le hΓ1_ge
  let γ₁ : unitInterval → FloerStage T p q k δ₀ R := fun s => γ (reparamMap (1, s))
  have hγ₁_cont : @Continuous unitInterval (FloerStage T p q k δ₀ R) inferInstance
      (FloerStage.standard T p q k δ₀ R) γ₁ :=
    hΓ1_cont.comp (continuous_const.prod_mk continuous_id)
  -- Step 2: Contract `(γ₁ s).path` to `m.stage.path` at uniform weight `0 < δ' ≤ δ₀` and `R'`.
  obtain ⟨δ', hδ'_pos, hδ'_le, R', hRR', hmRR', Γ₂, hΓ2_cont, hΓ2_0, hΓ2_1, hΓ2_fix⟩ :=
    contractPath_homotopy m hδ₀_pos hδ₀_le γ₁ hγ₁_cont
  -- Lift Step 1 homotopy `Γ₁` to `(δ', R')` via `shrinkEnlargeStage`.
  letI : TopologicalSpace (FloerStage T p q k δ' R') := FloerStage.standard T p q k δ' R'
  let Γ₁' : unitInterval × unitInterval → FloerStage T p q k δ' R' :=
    fun z => shrinkEnlargeStage hδ'_pos hδ'_le hRR' (γ (reparamMap z))
  have hΓ1'_cont : Continuous Γ₁' :=
    (continuous_shrinkEnlarge_loop hδ'_pos hδ'_le hRR' γ hγ).comp continuous_reparamMap
  have hmatch12 : ∀ s : unitInterval, Γ₁' (1, s) = Γ₂ (0, s) := fun s =>
    floerStage_ext (hΓ2_0 s).1.symm (hΓ2_0 s).2.symm
  -- Step 3: Cutoff `(γ₂ s).map` where `γ₂ s := Γ₂ (1, s)` has constant path `m.stage.path`.
  let γ₂ : unitInterval → FloerStage T p q k δ' R' := fun s => Γ₂ (1, s)
  have hγ₂_cont : Continuous γ₂ := hΓ2_cont.comp (continuous_const.prod_mk continuous_id)
  have hsmall' : m.stage.path.admissible k δ' :=
    m.stage.path.shrink m.stage.small hδ'_pos (hδ'_le.trans hδ₀_le)
  have hleft' : ∀ s : ℝ, s ≤ -(R' : ℝ) → m.stage.path.H s = q.H ∧ m.stage.path.J s = m.stage.path.minus :=
    fun s hs => m.stage.left s (hs.trans (neg_le_neg (Nat.cast_le.mpr hmRR')))
  have hright' : ∀ s : ℝ, (R' : ℝ) ≤ s → m.stage.path.H s = p.H ∧ m.stage.path.J s = m.stage.path.plus :=
    fun s hs => m.stage.right s ((Nat.cast_le.mpr hmRR').trans hs)
  obtain ⟨S_m, hS_m⟩ := hm_sm.2
  obtain ⟨S₁, hS₁_ge, Γ₃, hΓ3_cont, hΓ3_path, hΓ3_0, hΓ3_base, hΓ3_const⟩ :=
    cutoffLoop_homotopy m.stage.path hsmall' hleft' hright' m.stage.map S_m hS_m
      γ₂ hγ₂_cont (fun s => (hΓ2_1 s).1)
  have hmatch23 : ∀ s : unitInterval, Γ₂ (1, s) = Γ₃ (0, s) := fun s =>
    floerStage_ext ((hΓ2_1 s).1.trans (hΓ3_path 0 s).symm) (hΓ3_0 s).symm
  -- Step 4: Smooth `γ₃ s := Γ₃ (1, s)` via 3D mollification + tubular blend.
  let γ₃ : unitInterval → FloerStage T p q k δ' R' := fun s => Γ₃ (1, s)
  have hγ₃_cont : Continuous γ₃ := hΓ3_cont.comp (continuous_const.prod_mk continuous_id)
  have hγ₂_le : ∀ s : unitInterval, (s : ℝ) ≤ 1 / 3 → (γ₂ s).map = m.stage.map := fun s hs => by
    rw [(hΓ2_1 s).2]; change (γ (reparamMap (1, s))).map = m.stage.map; rw [hΓ1_le s hs, hγ0m]
  have hγ₂_ge : ∀ s : unitInterval, 2 / 3 ≤ (s : ℝ) → (γ₂ s).map = m.stage.map := fun s hs => by
    rw [(hΓ2_1 s).2]; change (γ (reparamMap (1, s))).map = m.stage.map; rw [hΓ1_ge s hs, hγ1m]
  obtain ⟨endCut, u, Γ₄, hΓ4_cont, hΓ4_path, hΓ4_0, hΓ4_1, hΓ4_ends, hu_loop⟩ :=
    smoothLoop_homotopy m hm_sm hδ'_pos (hδ'_le.trans hδ₀_le) hmRR' S₁
      ((le_max_right S_m 1).trans hS₁_ge) γ₃ hγ₃_cont
      (fun s => hΓ3_path 1 s)
      (fun s hs => hΓ3_base 1 s (hγ₂_le s hs))
      (fun s hs => hΓ3_base 1 s (hγ₂_ge s hs))
      hΓ3_const
  have hmatch34 : ∀ s : unitInterval, Γ₃ (1, s) = Γ₄ (0, s) := fun s =>
    floerStage_ext ((hΓ3_path 1 s).trans (hΓ4_path 0 s).symm) (hΓ4_0 s).symm
  -- Step 5: Concatenate `Γ₁'`, `Γ₂`, `Γ₃`, `Γ₄` along `r`.
  let baseStage : FloerStage T p q k δ' R' :=
    shrinkEnlargeStage hδ'_pos (hδ'_le.trans hδ₀_le) hmRR' m.stage
  have hΓ1'_s0 : ∀ r : unitInterval, Γ₁' (r, 0) = baseStage := fun r =>
    floerStage_ext (by change (γ (reparamMap (r, 0))).path = m.stage.path; rw [hΓ1_s0 r, hγ0p])
      (by change (γ (reparamMap (r, 0))).map = m.stage.map; rw [hΓ1_s0 r, hγ0m])
  have hΓ1'_s1 : ∀ r : unitInterval, Γ₁' (r, 1) = baseStage := fun r =>
    floerStage_ext (by change (γ (reparamMap (r, 1))).path = m.stage.path; rw [hΓ1_s1 r, hγ1p])
      (by change (γ (reparamMap (r, 1))).map = m.stage.map; rw [hΓ1_s1 r, hγ1m])
  have hΓ2_s0 : ∀ r : unitInterval, Γ₂ (r, 0) = baseStage := fun r => by
    have h0p : (γ₁ 0).path = m.stage.path := by change (γ (reparamMap (1, 0))).path = _; rw [hΓ1_s0 1, hγ0p]
    have h0m : (γ₁ 0).map = m.stage.map := by change (γ (reparamMap (1, 0))).map = _; rw [hΓ1_s0 1, hγ0m]
    exact floerStage_ext (hΓ2_fix r 0 h0p).1 ((hΓ2_fix r 0 h0p).2.trans h0m)
  have hΓ2_s1 : ∀ r : unitInterval, Γ₂ (r, 1) = baseStage := fun r => by
    have h1p : (γ₁ 1).path = m.stage.path := by change (γ (reparamMap (1, 1))).path = _; rw [hΓ1_s1 1, hγ1p]
    have h1m : (γ₁ 1).map = m.stage.map := by change (γ (reparamMap (1, 1))).map = _; rw [hΓ1_s1 1, hγ1m]
    exact floerStage_ext (hΓ2_fix r 1 h1p).1 ((hΓ2_fix r 1 h1p).2.trans h1m)
  have hΓ3_s0 : ∀ r : unitInterval, Γ₃ (r, 0) = baseStage := fun r =>
    floerStage_ext (hΓ3_path r 0) (hΓ3_base r 0 (hγ₂_le 0 (by norm_num)))
  have hΓ3_s1 : ∀ r : unitInterval, Γ₃ (r, 1) = baseStage := fun r =>
    floerStage_ext (hΓ3_path r 1) (hΓ3_base r 1 (hγ₂_ge 1 (by norm_num)))
  have hΓ4_s0 : ∀ r : unitInterval, Γ₄ (r, 0) = baseStage := fun r =>
    floerStage_ext (hΓ4_path r 0) (hΓ4_ends r).1
  have hΓ4_s1 : ∀ r : unitInterval, Γ₄ (r, 1) = baseStage := fun r =>
    floerStage_ext (hΓ4_path r 1) (hΓ4_ends r).2
  let Γ₁₂ := concatHomotopy Γ₁' Γ₂
  let Γ₃₄ := concatHomotopy Γ₃ Γ₄
  let Γ := concatHomotopy Γ₁₂ Γ₃₄
  have hΓ₁₂_cont : Continuous Γ₁₂ := continuous_concatHomotopy hΓ1'_cont hΓ2_cont hmatch12
  have hΓ₃₄_cont : Continuous Γ₃₄ := continuous_concatHomotopy hΓ3_cont hΓ4_cont hmatch34
  have hΓ_cont : Continuous Γ := continuous_concatHomotopy hΓ₁₂_cont hΓ₃₄_cont fun s => by
    dsimp only [Γ₁₂, Γ₃₄]; rw [concatHomotopy_one, concatHomotopy_zero]; exact hmatch23 s
  refine ⟨δ', hδ'_pos, hδ'_le, R', endCut, u, Γ, hΓ_cont, fun s => ?_, fun s => ?_,
    fun r => ?_, fun r => ?_, hu_loop⟩
  · have h : Γ (0, s) = Γ₁' (0, s) := by
      dsimp only [Γ, Γ₁₂]; rw [concatHomotopy_zero, concatHomotopy_zero]
    rw [h]; exact ⟨by change (γ (reparamMap (0, s))).path = _; rw [hΓ1_0 s],
      by change (γ (reparamMap (0, s))).map = _; rw [hΓ1_0 s]⟩
  · have h : Γ (1, s) = Γ₄ (1, s) := by
      dsimp only [Γ, Γ₃₄]; rw [concatHomotopy_one, concatHomotopy_one]
    rw [h]; exact ⟨hΓ4_path 1 s, hΓ4_1 s⟩
  · have h : Γ (r, 0) = baseStage := concatHomotopy_endpoints Γ₁₂ Γ₃₄
      (concatHomotopy_endpoints Γ₁' Γ₂ hΓ1'_s0 hΓ2_s0)
      (concatHomotopy_endpoints Γ₃ Γ₄ hΓ3_s0 hΓ4_s0) r
    rw [h]; exact ⟨rfl, rfl⟩
  · have h : Γ (r, 1) = baseStage := concatHomotopy_endpoints Γ₁₂ Γ₃₄
      (concatHomotopy_endpoints Γ₁' Γ₂ hΓ1'_s1 hΓ2_s1)
      (concatHomotopy_endpoints Γ₃ Γ₄ hΓ3_s1 hΓ4_s1) r
    rw [h]; exact ⟨rfl, rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
