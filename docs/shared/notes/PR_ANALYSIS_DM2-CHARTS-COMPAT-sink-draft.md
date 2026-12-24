# PR_ANALYSIS_DM2-CHARTS-COMPAT · 汇点草稿（sink draft）与子卡陈述

本笔记由卡片 PR_ANALYSIS_DM2-CHARTS-COMPAT 的拆分会话保存，供后续认领 COMPAT（汇点）或子卡 PROJ-OPEN / INJECTIVE / BIHOLO 的工作者复用。

## 1. 汇点 `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredCurveFamilies/Charts/Compat/Basic.lean`

下面这份 `versalPatch_of_classification` 的证明体已通过远程类型检查（把 BIHOLO 陈述作为假设放入 scratch 检查，job 81ef2fee-34c5-41db-9743-e713b369f368 PASSED）。
它只依赖 `…Charts.Compat.Biholo.Basic.local_inverse` 的陈述，与三张子卡的证明无关；子卡完成后可直接上传使用。

`lean
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic

/-!
# PR_ANALYSIS_DM2-CHARTS-COMPAT · Deligne–Mumford 1969 §1 Lemma (1.4), Prop. (1.5); Pardon (B.1.3), Def. 9.2.1 (iv)

A holomorphic curve-family patch that carries a local classification of every holomorphic stable
curve family against every isomorphism of fibres is versal: each local classification is locally
biholomorphic near the centre, and its inverse is the pair of partial homeomorphisms required by
`VersalPatch`.
-/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic

/-- Deligne–Mumford 1969 §1 Lemma 1.4 and Prop. 1.5; Pardon Def. 9.2.1 (iv) and (B.1.3): a
holomorphic patch `P` that has a local classification of every holomorphic family `Q` at every
point, against every isomorphism of the central fibres, is versal. -/
theorem versalPatch_of_classification (g n : ℕ) (P : CurvePatch g n)
    (hP : ImplicitAtlas.Full.WT.HolomorphicPatch P)
    (huniv : ∀ (Q : CurveFamilyData g n) (b : P.B) (c : Q.B)
      (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification (P.toData hP) Q b c e)) :
    VersalPatch P := by
  refine ⟨hP, fun Q hQ => ?_⟩
  intro b c e
  obtain ⟨L⟩ := huniv (Q.toData hQ) b c e
  obtain ⟨gb, w, hcs, hsub, hgf, hws, hwt, hwu, hgb, hgbs, hw, hws'⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic.local_inverse
      g n (P.toData hP) Q hQ b c e L
  have hreal : ∀ (a : Q.B) (x : (Q.obj a).val.curve.C), Q.F.proj ((Q.realise a x).val) = a :=
    fun a x => (Q.realise a x).property
  have hbc : gb c = b := by rw [hgf hcs]; exact L.base_eq
  refine ⟨gb.symm, w.symm, ?_, ?_, ?_, ?_, hgbs, hgb, hws', hw, ?_, ?_⟩
  · have hb : b ∈ gb.target := by
      rw [← hbc]; exact gb.map_source hcs
    exact hb
  · rw [← hbc, gb.left_inv hcs]
  · rw [PartialHomeomorph.symm_source, PartialHomeomorph.symm_source]
    exact hwt
  · rw [PartialHomeomorph.symm_target, PartialHomeomorph.symm_target]
    exact hws
  · intro x
    have hmem : (Q.realise c (e.hom x)).val ∈ w.source := by
      rw [hws, Set.mem_preimage, hreal]
      exact hcs
    have h1 : (P.realise b x).val = w ((Q.realise c (e.hom x)).val) := by
      rw [hwu hmem]
      exact (L.central x).symm
    rw [h1]
    exact w.left_inv hmem
  · intro a ha
    have haT : a ∈ gb.target := gb.symm_source ▸ ha
    obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ gb.source, L.f a' = a :=
      ⟨gb.symm a, gb.map_target haT, by rw [← hgf (gb.map_target haT)]; exact gb.right_inv haT⟩
    have hsymm : gb.symm (L.f a') = a' := by rw [← hgf ha']; exact gb.left_inv ha'
    rw [hsymm]
    obtain ⟨i', hi'⟩ := L.fibre a' (hsub ha')
    refine ⟨i'.symm, fun x => ?_⟩
    have hx : i'.hom (i'.symm.hom x) = x := i'.hom.apply_symm_apply x
    have hmem : (Q.realise a' (i'.symm.hom x)).val ∈ w.source := by
      rw [hws, Set.mem_preimage, hreal]
      exact ha'
    have h1 : (P.realise (L.f a') x).val = w ((Q.realise a' (i'.symm.hom x)).val) := by
      calc (P.realise (L.f a') x).val
          = (P.realise (L.f a') (i'.hom (i'.symm.hom x))).val := by rw [hx]
        _ = L.u ((Q.realise a' (i'.symm.hom x)).val) := (hi' _).symm
        _ = w ((Q.realise a' (i'.symm.hom x)).val) := (hwu hmem).symm
    rw [h1]
    exact w.left_inv hmem

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic
end

`

## 2. 子卡陈述（与 stubFiles / 目标文件一致）

### PROJ-OPEN（`…/Charts/Compat/ProjOpen/Basic.lean`）

`lean
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# PR_ANALYSIS_DM2-CHARTS-COMPAT-PROJ-OPEN · Deligne–Mumford 1969 §1, proof of Prop. (1.5)

The projection of a holomorphic nodal family of stable curves is an open map: it is a submersion
at the smooth points and the node chart is `(x, y, s) ↦ (x * y, s)`.
-/
noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-- Deligne–Mumford 1969 §1 (proof of Prop. 1.5), Pardon (B.1.3): the projection
`Q.F.proj : Q.T → Q.B` of a holomorphic nodal family of stable curves is an open map. -/
theorem proj_isOpenMap (g n : ℕ) (Q : ImplicitAtlas.Full.DM.CurveFamilyData g n) :
    IsOpenMap Q.F.proj := by
  sorry

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic
end

`

### INJECTIVE（`…/Charts/Compat/Injective/Basic.lean`）

`lean
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-!
# PR_ANALYSIS_DM2-CHARTS-COMPAT-INJECTIVE · Deligne–Mumford 1969 §1, Prop. (1.5)

The classifying map of a local classification is injective near the central point: the family
projection is open, the group is finite, and the classification is universal on the central fibre.
-/
noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic

/-- Deligne–Mumford 1969 §1 Prop. 1.5, Pardon (B.1.3): the base map `L.f` of a local
classification of a holomorphic family `Q` with finite group action is injective on an open
neighbourhood `V` of `c` with `V ⊆ L.U`. -/
theorem f_injective_near_c (g n : ℕ) (P : ImplicitAtlas.Full.DM.CurveFamilyData g n)
    (Q : ImplicitAtlas.Full.DM.CurvePatch g n) (hQ : ImplicitAtlas.Full.WT.HolomorphicPatch Q)
    (b : P.B) (c : Q.B) (e : ImplicitAtlas.Full.GW.MarkedCurve.Iso (P.obj b).val (Q.obj c).val)
    (L : ImplicitAtlas.Full.DM.LocalClassification P (Q.toData hQ) b c e) :
    ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L.U ∧ Set.InjOn L.f V := by
  sorry

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic
end

`

### BIHOLO（`…/Charts/Compat/Biholo/Basic.lean`）

`lean
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Osgood.Basic

/-!
# PR_ANALYSIS_DM2-CHARTS-COMPAT-BIHOLO · Deligne–Mumford 1969 §1, Prop. (1.5)

A local classification whose base map is injective near the centre is locally biholomorphic: it
restricts to a pair of mutually inverse partial homeomorphisms over an open neighbourhood of the
centre, with holomorphic maps and holomorphic inverses (Osgood's theorem plus the inverse function
theorem in charts).
-/
noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic

/-- Deligne–Mumford 1969 §1 Prop. 1.5, Pardon (B.1.3): the local classification `L` of `Q` into
`P` is locally biholomorphic near `c`. There are partial homeomorphisms `gb : Q.B → P.B` (extending
`L.f`) and `w : Q.T → P.T` (extending `L.u`), inverse to holomorphic maps, with `w` defined over
the whole preimage of the source of `gb` and mapping it onto the preimage of its target. -/
theorem local_inverse (g n : ℕ) (P : ImplicitAtlas.Full.DM.CurveFamilyData g n)
    (Q : ImplicitAtlas.Full.DM.CurvePatch g n) (hQ : ImplicitAtlas.Full.WT.HolomorphicPatch Q)
    (b : P.B) (c : Q.B) (e : ImplicitAtlas.Full.GW.MarkedCurve.Iso (P.obj b).val (Q.obj c).val)
    (L : ImplicitAtlas.Full.DM.LocalClassification P (Q.toData hQ) b c e) :
    ∃ (gb : PartialHomeomorph Q.B P.B) (w : PartialHomeomorph Q.T P.T),
      c ∈ gb.source ∧ gb.source ⊆ L.U ∧ Set.EqOn (⇑gb) L.f gb.source ∧
      w.source = Q.F.proj ⁻¹' gb.source ∧ w.target = P.F.proj ⁻¹' gb.target ∧
      Set.EqOn (⇑w) L.u w.source ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n) 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n)
        ω gb gb.source ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n) 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n)
        ω gb.symm gb.target ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n) 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n)
        ω w w.source ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n) 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n)
        ω w.symm w.target := by
  sorry

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic
end

`

## 3. 组装要点（汇点证明体中已体现）

- `gb.symm : PartialHomeomorph P.B Q.B` 作为 `CurvePatch.compatible` 的 `f`，`w.symm : PartialHomeomorph P.T Q.T` 作为 `u`；
- `f b = c`：`gb c = b` 来自 `Set.EqOn gb L.f gb.source` 与 `L.base_eq`；`u` 在中心点上的值来自 `L.central` 与 `w.left_inv`；
- 纤维条件：对 `a ∈ f.source` 取 `a' = gb.symm a`，用 `L.fibre a'` 得到 `i' : MarkedCurve.Iso`，所求同构取 `i'.symm`，并用 `i'.hom.apply_symm_apply` 与 `w.left_inv`；
- 注意方向：`rw [← hgf (gb.map_target haT)]`（`hgf : gb a' = L.f a'`，目标形如 `L.f (gb.symm a) = a`）。
