import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdNonemptyStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.TransverseTrack

/-!
# Local Continuous Tracking for Nonempty Thickenings (`NonemptyTrack`)

Assembles `PatchPullback` and `TransverseTrack` to prove
`ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages.NonemptyTrack`:
given `Nonempty ↥B`, selects `i₀ : ↥B`, builds local holomorphic curve patches `pd i` for all
`i : ↥B`, tracks the stabilizing marks `S.stab.y k` and the pairwise separated hypersurface
intersection points `(S.enumerate i).symm j` continuously into `(pd i₀).Q.T` on a finite
intersection open neighborhood `V₀ ∋ a.classOf`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.TransverseTrack

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.Basic

/-- In a `T2Space`, any finite injective family of points can be separated by pairwise disjoint
open neighborhoods. -/
private lemma t2_fin_disjoint_open {T : Type*} [TopologicalSpace T] [T2Space T]
    {r : ℕ} (p : Fin r → T) (hp : Function.Injective p) :
    ∃ W : Fin r → Set T, (∀ j, IsOpen (W j)) ∧ (∀ j, p j ∈ W j) ∧
      Pairwise (fun j₁ j₂ => Disjoint (W j₁) (W j₂)) := by
  have hsep : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      ∃ U V : Set T, IsOpen U ∧ IsOpen V ∧ p j₁ ∈ U ∧ p j₂ ∈ V ∧ Disjoint U V :=
    fun j₁ j₂ hne => t2_separation (hp.ne hne)
  choose U V hU hV hpU hpV hdisj using hsep
  refine ⟨fun j => (⋂ (j' : Fin r) (h : j ≠ j'), U j j' h) ∩
      (⋂ (j' : Fin r) (h : j' ≠ j), V j' j h), ?_, ?_, ?_⟩
  · intro j
    exact (isOpen_iInter_of_finite fun j' => isOpen_iInter_of_finite fun h => hU j j' h).inter
      (isOpen_iInter_of_finite fun j' => isOpen_iInter_of_finite fun h => hV j' j h)
  · intro j
    exact ⟨mem_iInter.mpr fun j' => mem_iInter.mpr fun h => hpU j j' h,
      mem_iInter.mpr fun j' => mem_iInter.mpr fun h => hpV j' j h⟩
  · intro j₁ j₂ hne
    refine (hdisj j₁ j₂ hne).mono ?_ ?_
    · exact Set.inter_subset_left.trans ((iInter_subset _ j₂).trans (iInter_subset _ hne))
    · exact Set.inter_subset_right.trans ((iInter_subset _ j₁).trans (iInter_subset _ hne))

set_option maxHeartbeats 1200000 in
theorem proved : NonemptyTrack := by
  intro hC1 E X _ _ _ _ M atlas J β D g n _ hol Idx _ data _ _ _ τ hTop _ _ B _ _ a _ _ S _ _
  dsimp only
  intro hne
  let α := FinFam data B
  obtain ⟨i₀⟩ := hne
  obtain ⟨gm, hτ_eq⟩ := (hTop B).1 ⟨i₀⟩
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology (J := J) (β := β) (α := α) gm
  let pd : ∀ i : ↥B, PatchData α a i := fun i => Classical.choice (exists_patchData hol a i)
  have hopen_eq : ∀ s : Set (ThickenedMapSpace J β α),
      @IsOpen _ (τ B) s ↔ IsOpen s := by
    intro s; rw [hτ_eq]
  have hcont_eq : ∀ {Y : Type} [TopologicalSpace Y]
      (f : ThickenedMapSpace J β α → Y) (s : Set (ThickenedMapSpace J β α)),
      @ContinuousOn _ _ (τ B) _ f s ↔ ContinuousOn f s := by
    intro Y _ f s; rw [hτ_eq]
  -- 1. Track stabilizing marks S.stab.y k
  have hstab : ∀ k : Fin S.stab.ℓ,
      ∃ (V_tr : Set (ThickenedMapSpace J β α))
        (track : ThickenedMapSpace J β α → (pd i₀).Q.T),
        @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V_tr ∧
        a.classOf ∈ V_tr ∧
        @ContinuousOn _ _ (thickenedTopology (J := J) (β := β) (α := α) gm) _ track V_tr ∧
        track a.classOf = (pd i₀).u (a.val.φ i₀ (S.stab.y k)) ∧
        ∀ y ∈ V_tr, ∀ r : StableThickened J β α, r.classOf = y →
          ∃ z : r.val.domain.curve.C,
            (pd i₀).u (r.val.φ i₀ z) = track y ∧ r.val.u z ∈ S.stab.D.interior := by
    intro k
    obtain ⟨_, V_tr, track, _, _, _, hVopen, haV, _, hcont, hcenter, htr⟩ :=
      exists_unique_transverse_track hC1 gm pd i₀ S.stab.D S.stab.transverse
        (S.stab.y k) (S.stab.hits k) Set.univ isOpen_univ (mem_univ _)
    exact ⟨V_tr, track, hVopen, haV, hcont, hcenter, fun y hy r hr =>
      let ⟨z, _, heq, hint, _⟩ := htr y hy r hr; ⟨z, heq, hint⟩⟩
  choose V_stab w_tr hVstab_open ha_Vstab hw_cont hw_center hw_track using hstab
  -- 2. Separate and track hypersurface intersection points (S.enumerate i).symm j
  letI : T2Space (pd i₀).Q.T := (pd i₀).Q.geom.total_hausdorff
  have hsep_i : ∀ i : ↥B,
      ∃ W_req : Fin (α i).r → Set (pd i₀).Q.T,
        (∀ j, IsOpen (W_req j)) ∧
        (∀ j, (pd i₀).u (a.val.φ i₀ ((S.enumerate i).symm j).val) ∈ W_req j) ∧
        Pairwise (fun j₁ j₂ => Disjoint (W_req j₁) (W_req j₂)) := by
    intro i
    refine t2_fin_disjoint_open
      (fun j => (pd i₀).u (a.val.φ i₀ ((S.enumerate i).symm j).val)) ?_
    intro j₁ j₂ heq
    dsimp only at heq
    rw [(pd i₀).hκ_a, (pd i₀).hκ_a] at heq
    have hz : ((S.enumerate i).symm j₁).val = ((S.enumerate i).symm j₂).val :=
      (pd i₀).κ_a.hom.injective (((pd i₀).Q.realise (pd i₀).b₀).injective (Subtype.ext heq))
    exact (S.enumerate i).symm.injective (Subtype.ext hz)
  choose W_req hWreq_open hWreq_mem hWreq_disj using hsep_i
  have hint_ij : ∀ (i : ↥B) (j : Fin (α i).r),
      ∃ (W_p : Set (pd i₀).Q.T) (V_tr : Set (ThickenedMapSpace J β α))
        (track : ThickenedMapSpace J β α → (pd i₀).Q.T),
        W_p ⊆ W_req i j ∧
        @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V_tr ∧
        a.classOf ∈ V_tr ∧
        @ContinuousOn _ _ (thickenedTopology (J := J) (β := β) (α := α) gm) _ track V_tr ∧
        track a.classOf = (pd i₀).u (a.val.φ i₀ ((S.enumerate i).symm j).val) ∧
        ∀ y ∈ V_tr, ∀ r : StableThickened J β α, r.classOf = y →
          ∃ z : r.val.domain.curve.C,
            (pd i₀).u (r.val.φ i₀ z) ∈ W_p ∧
            (pd i₀).u (r.val.φ i₀ z) = track y ∧
            r.val.u z ∈ (α i).D.interior := by
    intro i j
    have hTi : TransverseToDivisor (α i).D a.val.domain a.val.u :=
      ((meetsExactly_iff (α i).D a.val.domain a.val.u (α i).r).mp (a.val.incident i)).1
    have hzj_int : a.val.u ((S.enumerate i).symm j).val ∈ (α i).D.interior :=
      ⟨((S.enumerate i).symm j).property, fun hbd =>
        Set.eq_empty_iff_forall_not_mem.mp hTi.2.1 ((S.enumerate i).symm j).val hbd⟩
    obtain ⟨W_p, V_tr, track, _, _, hsub, hVopen, haV, _, hcont, hcenter, htr⟩ :=
      exists_unique_transverse_track hC1 gm pd i₀ (α i).D hTi
        ((S.enumerate i).symm j).val hzj_int (W_req i j) (hWreq_open i j) (hWreq_mem i j)
    exact ⟨W_p, V_tr, track, hsub, hVopen, haV, hcont, hcenter, fun y hy r hr =>
      let ⟨z, hW, heq, hint, _⟩ := htr y hy r hr; ⟨z, hW, heq, hint⟩⟩
  choose W_int V_int x_tr hWint_sub hVint_open ha_Vint hx_cont hx_center hx_track using hint_ij
  -- 3. Assemble V₀ and verify all requirements
  let V₀ : Set (ThickenedMapSpace J β α) :=
    V_patch pd ∩ (⋂ k : Fin S.stab.ℓ, V_stab k) ∩ (⋂ i : ↥B, ⋂ j : Fin (α i).r, V_int i j)
  have hV₀_open : @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V₀ :=
    ((isOpen_V_patch gm pd).inter (isOpen_iInter_of_finite hVstab_open)).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hVint_open i))
  have ha_V₀ : a.classOf ∈ V₀ :=
    ⟨⟨a_mem_V_patch pd, mem_iInter.mpr ha_Vstab⟩,
      mem_iInter.mpr fun i => mem_iInter.mpr (ha_Vint i)⟩
  refine ⟨i₀, (pd i₀).Q, (pd i₀).hQ, V₀, (hopen_eq V₀).mpr hV₀_open, ha_V₀,
    baseMap pd i₀, fun y k => w_tr k y, fun y i j => x_tr i j y,
    (pd i₀).u, (pd i₀).u.source, ?_, ?_, ?_, (pd i₀).u.open_source, (pd i₀).u.continuousOn, ?_, ?_⟩
  · exact (hcont_eq _ _).mpr ((continuousOn_baseMap gm pd i₀).mono
      (Set.inter_subset_left.trans Set.inter_subset_left))
  · intro k
    exact (hcont_eq _ _).mpr ((hw_cont k).mono
      ((Set.inter_subset_left.trans Set.inter_subset_right).trans (iInter_subset _ k)))
  · intro i j
    exact (hcont_eq _ _).mpr ((hx_cont i j).mono
      (Set.inter_subset_right.trans ((iInter_subset _ i).trans (iInter_subset _ j))))
  · intro y hy r hr
    have hy_patch : y ∈ V_patch pd := hy.1.1
    refine ⟨fun z => hy_patch ((fun i => r.val.φ i z), r.val.u z) (hr ▸ ⟨z, rfl⟩) i₀, ?_⟩
    obtain ⟨κ, hκ⟩ := exists_fibre_iso pd i₀ hy_patch r hr
    refine ⟨κ, hκ, ?_, ?_⟩
    · intro k
      have hy_k : y ∈ V_stab k := mem_iInter.mp hy.1.2 k
      obtain ⟨z, heq, hint⟩ := hw_track k y hy_k r hr
      exact ⟨z, heq.symm.trans (hκ z), hint⟩
    · intro i
      have htrk : ∀ j : Fin (α i).r,
          ∃ z : r.val.domain.curve.C,
            (pd i₀).u (r.val.φ i₀ z) ∈ W_int i j ∧
            (pd i₀).u (r.val.φ i₀ z) = x_tr i j y ∧
            r.val.u z ∈ (α i).D.interior :=
        fun j => hx_track i j y (mem_iInter.mp (mem_iInter.mp hy.2 i) j) r hr
      choose z_j hz_W hz_eq hz_int using htrk
      let f : Fin (α i).r → ↥(r.val.u ⁻¹' (α i).D.carrier) := fun j => ⟨z_j j, (hz_int j).1⟩
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ hfj
        by_contra hne_j
        have hzeq : z_j j₁ = z_j j₂ := congrArg Subtype.val hfj
        have hmem1 : (pd i₀).u (r.val.φ i₀ (z_j j₁)) ∈ W_req i j₁ :=
          hWint_sub i j₁ (hz_W j₁)
        have hmem2 : (pd i₀).u (r.val.φ i₀ (z_j j₁)) ∈ W_req i j₂ :=
          hzeq ▸ hWint_sub i j₂ (hz_W j₂)
        exact Set.disjoint_left.mp (hWreq_disj i hne_j) hmem1 hmem2
      obtain ⟨e₀⟩ :=
        ((meetsExactly_iff (α i).D r.val.domain r.val.u (α i).r).mp (r.val.incident i)).2
      have hcomp_bij : Function.Bijective (e₀ ∘ f) :=
        Finite.injective_iff_bijective.mp (e₀.injective.comp hf_inj)
      have hf_bij : Function.Bijective f := (e₀.bijective.of_comp_iff' f).mp hcomp_bij
      refine ⟨(Equiv.ofBijective f hf_bij).symm, fun j => ?_⟩
      show x_tr i j y = ((pd i₀).Q.realise (baseMap pd i₀ y) (κ.hom (f j).val)).val
      exact (hz_eq j).symm.trans (hκ (z_j j))
  · rw [baseMap_center pd i₀]
    refine ⟨(pd i₀).κ_a, (pd i₀).hκ_a, ?_, ?_⟩
    · intro k
      dsimp only
      rw [hw_center k, (pd i₀).hκ_a]
    · intro i j
      dsimp only
      rw [hx_center i j, (pd i₀).hκ_a]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.Basic
end
