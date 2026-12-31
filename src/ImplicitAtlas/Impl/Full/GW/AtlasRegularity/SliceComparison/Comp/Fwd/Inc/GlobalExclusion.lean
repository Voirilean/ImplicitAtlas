import ImplicitAtlas.Specs.Full.GW.SliceFwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph

/-!
# Global Exclusion Outside Local Neighborhoods of Central Divisor Points

Given open neighborhoods `W j ⊆ S.P.T` of the `r_i` central intersection points
`(S.center.pts (S.index ⟨i, j⟩)).1`, every solution `t` in an open neighborhood of
`⟨S.center, h⟩` in `S.Solutions` has all its `D_i`-intersections inside `⋃ j, W j`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.GlobalExclusion

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

/-- Eventually near `⟨S.center, h⟩`, every intersection of `t.val.map` with `(α i).D.carrier`
lies in `⋃ j, W j`. -/
theorem eventually_cover_by_nhds (h : S.center.IsModuliPoint S.input) (i : ι)
    (W : Fin (α i).r → Set S.P.T)
    (hWo : ∀ j, IsOpen (W j))
    (hWmem : ∀ j, (S.center.pts (S.index ⟨i, j⟩)).1 ∈ W j) :
    ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ q : S.P.F.fibre t.val.base, t.val.map q ∈ (α i).D.carrier → ∃ j, q.1 ∈ W j := by
  classical
  haveI : T2Space X := M.hausdorff
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  haveI : T2Space S.P.B := S.P.geom.base_hausdorff
  by_contra hnot
  let bad : Set S.Solutions :=
    {t | ¬ ∀ q : S.P.F.fibre t.val.base, t.val.map q ∈ (α i).D.carrier → ∃ j, q.1 ∈ W j}
  have hneBot : (𝓝 (⟨S.center, h⟩ : S.Solutions) ⊓ 𝓟 bad).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    by_contra hempty
    apply hnot
    filter_upwards [hU] with t ht
    by_contra hbad
    exact hempty ⟨t, ht, hbad⟩
  let U : Ultrafilter S.Solutions := Ultrafilter.of (𝓝 ⟨S.center, h⟩ ⊓ 𝓟 bad)
  have hU_le : (U : Filter S.Solutions) ≤ 𝓝 ⟨S.center, h⟩ :=
    (Ultrafilter.of_le _).trans inf_le_left
  have hU_bad : ∀ᶠ t in (U : Filter S.Solutions), t ∈ bad :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self bad)
  have htv : Tendsto (fun t : S.Solutions => t.val) U (𝓝 S.center) :=
    (continuous_subtype_val.tendsto _).comp hU_le
  have hbase : Tendsto (fun t : S.Solutions => t.val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp htv
  have hch : ∀ t : S.Solutions, ∃ q : S.P.F.fibre t.val.base,
      t ∈ bad → t.val.map q ∈ (α i).D.carrier ∧ ∀ j, q.1 ∉ W j := by
    intro t
    by_cases ht : t ∈ bad
    · have ht' := ht
      dsimp only [bad, mem_setOf_eq] at ht'
      push_neg at ht'
      obtain ⟨q, hqD, hqW⟩ := ht'
      exact ⟨q, fun _ => ⟨hqD, hqW⟩⟩
    · exact ⟨Classical.choice (Graph.nonempty_fibre (I := S.input) t.val.base),
        fun h' => (ht h').elim⟩
  choose q hq using hch
  have hq' : ∀ᶠ t in (U : Filter S.Solutions),
      t.val.map (q t) ∈ (α i).D.carrier ∧ ∀ j, (q t).1 ∉ W j := by
    filter_upwards [hU_bad] with t ht using hq t ht
  haveI : LocallyCompactSpace S.P.B :=
    ChartedSpace.locallyCompactSpace (BaseModel g (n + S.stab.ℓ)) S.P.B
  obtain ⟨Kc, hKc, hKn⟩ := exists_compact_mem_nhds S.s
  have hmem : (U.map (fun t : S.Solutions => (q t).1) : Filter S.P.T) ≤ 𝓟 (S.P.F.proj ⁻¹' Kc) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hbase.eventually hKn] with t ht
    show S.P.F.proj (q t).1 ∈ Kc
    rw [(q t).2]
    exact ht
  obtain ⟨p, -, hp⟩ := (S.P.proper Kc hKc).ultrafilter_le_nhds _ hmem
  have hqp : Tendsto (fun t : S.Solutions => (q t).1) U (𝓝 p) := hp
  have hcs : (S.P.geom.norm S.s).IsSmooth 𝓘(ℝ, V) S.center.map := h.choose_spec.1
  obtain ⟨hps, hmap⟩ := Graph.tendsto_map (I := S.input) U (fun t : S.Solutions => t.val) S.center
    (Graph.continuous_map S.center hcs) htv q hqp
  have hD : S.center.map ⟨p, hps⟩ ∈ (α i).D.carrier :=
    (α i).D.compact.isClosed.mem_of_tendsto hmap (hq'.mono fun t ht => ht.1)
  let z0 : a.domain.curve.C := S.iso.hom.symm ((S.P.realise S.s).symm ⟨p, hps⟩)
  have hz0 : S.P.realise S.s (S.iso.hom z0) = ⟨p, hps⟩ := by
    have h1 : S.iso.hom z0 = (S.P.realise S.s).symm ⟨p, hps⟩ := S.iso.hom.apply_symm_apply _
    rw [h1, Homeomorph.apply_symm_apply]
  have hz0D : a.u z0 ∈ (α i).D.carrier := by
    have hcm : S.center.map (S.P.realise S.s (S.iso.hom z0)) = a.u z0 := by
      show a.u (S.iso.hom.symm ((S.P.realise S.s).symm (S.P.realise S.s (S.iso.hom z0)))) = a.u z0
      rw [Homeomorph.symm_apply_apply]
      exact congrArg a.u (S.iso.hom.symm_apply_apply z0)
    rw [← hcm, hz0]
    exact hD
  let j0 : Fin (α i).r := S.enumerate i ⟨z0, hz0D⟩
  have hp_eq : p = (S.center.pts (S.index ⟨i, j0⟩)).1 := by
    dsimp only [Slice.center]
    rw [S.index.symm_apply_apply]
    have h1 : ((S.enumerate i).symm j0).val = z0 := by
      simp [j0]
    rw [h1, hz0]
  have hpW : p ∈ W j0 := hp_eq ▸ hWmem j0
  have hfalse : ∀ᶠ t in (U : Filter S.Solutions), False := by
    filter_upwards [hqp.eventually ((hWo j0).mem_nhds hpW), hq'] with t h1 h2
    exact h2.2 j0 h1
  exact (Filter.eventually_false_iff_eq_bot.1 hfalse ▸ U.neBot').ne rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.GlobalExclusion
