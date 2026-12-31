import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.NodeNeckOscillation

/-!
# Node-Neck Oscillation Control and Continuous/Holomorphic Extension (`XT3_HF_TRAJ_DM_UNIQUE_CONT_NODE`)

Exports `proved : ImplicitAtlas.Full.HF.TrajDMUniqueContSplit.NodeExtensionStep` by assembling:
1. `global_holomorphic_extension_N` (Hurwitz injectivity/constancy dichotomy + Riemann removable
   singularity across all branch points of `N₀`),
2. `node_neck_match_and_limit` (node-chart branch matching via `sphere_compl_two_balls_isConnected`,
   monotonicity of `IsThreeMarkMap`, and model neck connectedness, plus full sequence convergence
   at every node), and
3. Quotient descent along the normalization `ν₀ : N₀ → C₀`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.Basic

/-- Proof of `NodeExtensionStep` (`XT3_HF_TRAJ_DM_UNIQUE_CONT_NODE`). -/
theorem proved : NodeExtensionStep := by
  intro hIso hEU n hn P t b₀ b hb f_sm hSm
  obtain ⟨g, hg_hol, hg_agree⟩ := global_holomorphic_extension_N hIso hn hb hSm
  have hmatch : ∀ x y : (P.obj b₀).val.curve.N,
      (P.obj b₀).val.curve.ν x = (P.obj b₀).val.curve.ν y → g x = g y := by
    intro x y hν
    by_cases hx : x ∈ (P.obj b₀).val.curve.branchPoints
    · set q : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val
      have hq_proj : P.F.proj q = b₀ := (P.realise b₀ _).property
      have hq_nsm : q ∉ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
        fun hsm => ((mem_smoothLocus_iff_not_mem_branchPoints P b₀ x).1 hsm) hx
      have hres := (node_neck_match_and_limit hn hb hSm hg_hol.continuous hg_agree hq_proj hq_nsm).1
      exact hres x y rfl (by simp [q, hν])
    · have hxy : x = y := by
        by_contra hne
        exact hx ⟨y, hne, hν⟩
      rw [hxy]
  obtain ⟨f, hf_eq⟩ := (GW.branchMatching_iff (P.obj b₀).val.curve.ν
    (P.obj b₀).val.curve.ν_surjective g).1 hmatch
  have hf_cont : Continuous f := by
    rw [(P.obj b₀).val.curve.isQuotientMap.continuous_iff, ← hf_eq]
    exact hg_hol.continuous
  have hf_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν) := by
    rw [← hf_eq]
    exact hg_hol
  have hf_sm : ∀ x : (P.obj b₀).val.curve.C,
      (P.realise b₀ x).val ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) →
      f x = f_sm (P.realise b₀ x) := by
    intro x hxsm
    obtain ⟨u, rfl⟩ := (P.obj b₀).val.curve.ν_surjective x
    have hunb : u ∉ (P.obj b₀).val.curve.branchPoints :=
      (mem_smoothLocus_iff_not_mem_branchPoints P b₀ u).1 hxsm
    have h1 : f ((P.obj b₀).val.curve.ν u) = g u := (congrFun hf_eq u).symm
    rw [h1, hg_agree u hunb]
  refine ⟨f, hf_cont, hf_hol, hf_sm, fun z z₀ hz₀ hz_proj hz_lim => ?_⟩
  by_cases hz₀_sm : z₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)
  · have h1 := hSm.1 z z₀ hz₀ hz₀_sm hz_proj hz_lim
    have heq : f ((P.realise b₀).symm ⟨z₀, hz₀⟩) = f_sm ⟨z₀, hz₀⟩ := by
      have hsm' : (P.realise b₀ ((P.realise b₀).symm ⟨z₀, hz₀⟩)).val ∈
          P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
        simpa [(P.realise b₀).apply_symm_apply] using hz₀_sm
      rw [hf_sm _ hsm', (P.realise b₀).apply_symm_apply]
    rwa [heq]
  · obtain ⟨u, hu⟩ := (P.obj b₀).val.curve.ν_surjective ((P.realise b₀).symm ⟨z₀, hz₀⟩)
    have hu_val : (P.realise b₀ ((P.obj b₀).val.curve.ν u)).val = z₀ := by
      rw [hu, (P.realise b₀).apply_symm_apply]
    have hlim := (node_neck_match_and_limit hn hb hSm hg_hol.continuous hg_agree hz₀ hz₀_sm).2
      u hu_val z hz_proj hz_lim
    have hfu : f ((P.realise b₀).symm ⟨z₀, hz₀⟩) = g u := by
      rw [← hu]
      exact (congrFun hf_eq u).symm
    rwa [hfu]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.Basic
