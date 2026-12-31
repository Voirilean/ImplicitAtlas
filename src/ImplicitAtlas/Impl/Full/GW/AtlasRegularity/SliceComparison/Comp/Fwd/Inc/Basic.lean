import ImplicitAtlas.Specs.Full.GW.SliceFwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Reduction
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.GlobalExclusion
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalUnique

/-!
# SliceComparison Comp Fwd: Local Transverse Intersections and Exact Preimages

Combines `Reduction.open_separation`, `Reduction.incidence_of_exact_cover`,
`GlobalExclusion.eventually_cover_by_nhds`, and `LocalUnique.exists_local_unique_nhd` to prove
`ImplicitAtlas.Full.GW.SliceFwdStages.SliceFwdIncidence`.
-/

noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceFwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Reduction
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.GlobalExclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalUnique

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Basic

set_option maxHeartbeats 800000

theorem proved : SliceFwdIncidence := by
  intro V X _ _ _ _ M atlas J β D g n _ hol Idx _ data _ _ _ _ _ _ A B _ _ a _ _ S _ _ _ h
  obtain ⟨U_sep, hU_sep_o, hU_sep_mem, hU_sep⟩ := open_separation S h
  have hev_cov : ∀ i : ↥B, ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ q : S.P.F.fibre t.val.base, t.val.map q ∈ (FinFam data B i).D.carrier →
        ∃ j : Fin (FinFam data B i).r, q = t.val.pts (S.index ⟨i, j⟩) := by
    intro i
    choose W hWo hWmem hWuniq using fun j => exists_local_unique_nhd S hol h i j
    have hglob := eventually_cover_by_nhds S h i W hWo hWmem
    filter_upwards [hglob, eventually_all.2 hWuniq] with t ht_glob ht_uniq q hqD
    obtain ⟨j, hjW⟩ := ht_glob q hqD
    exact ⟨j, ht_uniq j q hjW hqD⟩
  have hev_all : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      t ∈ U_sep ∧ ∀ i : ↥B,
        ∀ q : S.P.F.fibre t.val.base, t.val.map q ∈ (FinFam data B i).D.carrier →
          ∃ j : Fin (FinFam data B i).r, q = t.val.pts (S.index ⟨i, j⟩) :=
    Filter.Eventually.and (hU_sep_o.mem_nhds hU_sep_mem) (eventually_all.2 hev_cov)
  obtain ⟨U, hU_sub, hU_o, hU_mem⟩ := mem_nhds_iff.1 hev_all
  refine ⟨U, hU_o, hU_mem, fun t ht i => ?_⟩
  obtain ⟨ht_sep, ht_cov⟩ := hU_sub ht
  obtain ⟨hinj, hmark⟩ := hU_sep t ht_sep i
  exact incidence_of_exact_cover S t i hinj hmark (ht_cov i)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Basic
