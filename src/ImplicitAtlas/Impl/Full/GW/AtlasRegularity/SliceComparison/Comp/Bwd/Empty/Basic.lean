import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Center.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalUniq
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalSurj

/-!
# Proof of `XT3_GW_REG_SLICE_COMP_BWD_EMPTY` (Pardon B.1.9 Local Inverse, `IsEmpty ↥B`)

Combines:
1. `LocalUniq.local_left_injective` (open neighborhood `W₀` of `⟨S.center, hc⟩` on which
   `S.Same` is left-injective);
2. `TransverseNhds.exists_transverse_nhds` (open neighborhood `W₁` of `⟨S.center, hc⟩` on which
   every auxiliary mark hits `S.stab.D` transversely inside adapted charts `dc`);
3. `LocalSurj.local_surj_at` (open neighborhood `V' ∋ y` in `τ B` lifting into any open
   neighborhood `U_sol` of `t ∈ W₁` with `S.Same t y`)

to construct the continuous local inverse `bwd : ThickenedMapSpace J β (FinFam data B) → S.Solutions`
on an open neighborhood `V ∋ a.classOf` when `IsEmpty ↥B`.
-/

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalUniq
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.TransverseNhds
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalSurj

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Basic

/-- Continuous local inverse on an open neighborhood of `a.classOf` for `IsEmpty ↥B`,
assuming `PerturbedC1Close`. -/
theorem proved : SliceHomeoBwdEmpty := by
  intro hC1 E X _ _ _ _ M atlas J β D g n hD hol Idx _ data hCh c hChern τ hTop hT2
    A B hAB hs a hx hlocus S hAssem hReg hEmpty hc
  haveI : IsEmpty ↥B := hEmpty
  letI : TopologicalSpace (ThickenedMapSpace J β (FinFam data B)) := τ B
  let t₀ : S.Solutions := ⟨S.center, hc⟩
  -- 1. Center matching from `XT3_GW_REG_SLICE_COMP_CENTER`.
  have hsame₀ : S.Same t₀ a.classOf :=
    (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Center.Basic.proved
      M atlas J β D g n hD hol Idx data hCh c hChern τ hTop hT2 A B hAB hs a hx hlocus S hAssem hReg).2 hc
  -- 2. Local left-injectivity of `S.Same` on an open neighborhood `W₀ ∋ t₀`.
  have htriv : ∀ e ∈ thickAut a.val, e = Equiv.refl _ :=
    empty_thickAut_trivial data hAB hs a hx hlocus
  obtain ⟨W₀, hW₀_open, ht₀_W₀, hW₀_uniq⟩ :=
    local_left_injective S hol hAssem htriv hc
  -- 3. Open transverse neighborhood `W₁ ∋ t₀` with adapted codimension-2 charts `dc`.
  obtain ⟨W₁, dc, hW₁_open, ht₀_W₁, hW₁_trans⟩ :=
    exists_transverse_nhds S hol hAssem hC1 hc
  let W : Set S.Solutions := W₀ ∩ W₁
  have hW_open : IsOpen W := hW₀_open.inter hW₁_open
  have ht₀_W : t₀ ∈ W := ⟨ht₀_W₀, ht₀_W₁⟩
  -- 4. Gromov presentation of `τ B` via `emptyEquiv`.
  have hPres : PresentsGromov D J β g n
      (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := FinFam data B)) (τ B)) :=
    (hTop B).2 hEmpty
  -- 5. Local surjectivity at `(t₀, a.classOf)` into `W` gives the open domain `V ∋ a.classOf`.
  obtain ⟨V, hV_open, ha_V, hV_surj⟩ :=
    local_surj_at hD hol hC1 S hAssem (τ B) hPres dc t₀ (hW₁_trans t₀ ht₀_W₁)
      a.classOf hsame₀ W hW_open ht₀_W
  -- 6. Define `bwd` by choosing the unique lift in `W`.
  let bwd : ThickenedMapSpace J β (FinFam data B) → S.Solutions :=
    fun y => if hy : y ∈ V then (hV_surj y hy).choose else t₀
  have hbwd_spec : ∀ y (hy : y ∈ V), bwd y ∈ W ∧ S.Same (bwd y) y := fun y hy => by
    dsimp only [bwd]; rw [dif_pos hy]; exact (hV_surj y hy).choose_spec
  refine ⟨V, hV_open, ha_V, bwd, ?_, ?_, fun y hy => (hbwd_spec y hy).2⟩
  · -- Continuity of `bwd` on `V` via `local_surj_at` + uniqueness on `W₀`.
    rw [continuousOn_iff]
    intro y hy U_sol hU_open hby_U
    have hby_W : bwd y ∈ W := (hbwd_spec y hy).1
    have hby_same : S.Same (bwd y) y := (hbwd_spec y hy).2
    obtain ⟨V', hV'_open, hy_V', hV'_surj⟩ :=
      local_surj_at hD hol hC1 S hAssem (τ B) hPres dc (bwd y) (hW₁_trans (bwd y) hby_W.2)
        y hby_same (U_sol ∩ W) (hU_open.inter hW_open) ⟨hby_U, hby_W⟩
    refine ⟨V', hV'_open, hy_V', ?_⟩
    rintro y' ⟨hy'_V', hy'_V⟩
    obtain ⟨t', ⟨ht'_U, ht'_W⟩, ht'_same⟩ := hV'_surj y' hy'_V'
    have hby'_W : bwd y' ∈ W := (hbwd_spec y' hy'_V).1
    have hby'_same : S.Same (bwd y') y' := (hbwd_spec y' hy'_V).2
    have heq : bwd y' = t' := hW₀_uniq (bwd y') hby'_W.1 t' ht'_W.1 y' hby'_same ht'_same
    show bwd y' ∈ U_sol
    rw [heq]; exact ht'_U
  · -- Center normalization: `bwd a.classOf = t₀`.
    exact hW₀_uniq (bwd a.classOf) (hbwd_spec a.classOf ha_V).1.1 t₀ ht₀_W₀ a.classOf
      (hbwd_spec a.classOf ha_V).2 hsame₀

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Basic
end
