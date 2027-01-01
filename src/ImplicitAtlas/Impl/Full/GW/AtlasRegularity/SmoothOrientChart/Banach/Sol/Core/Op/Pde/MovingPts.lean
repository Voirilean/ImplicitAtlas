import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.PullbackDiffeo
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.VarySmoothOne
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.LocalIntersection

/-!
# `C¹` Moving Intersections and Open Neighborhood `N_pts` of Central Marks

Given `setup : SmoothSliceSetup x`, `triv : SmoothFibreTriv setup`, and `fd : FibreDiffeo setup triv`:
1. Uses `exists_vary_contMDiffOn_one` + `local_moving_intersection` (at `l = 0`) to construct
   `C¹` moving intersection branches `z_mov : M.U → Fin r → N` with local uniqueness in open
   neighborhoods `O_k ∋ z₀ k`.
2. Builds `N_pts : Set (Fin r → P.T)` (intersected with the `χ = 1` neighborhood from
   `setup.S_assembled`) and proves:
   - `pts_unique`: any `GWTuple` over `b ∈ V_B_pts` with `u ∈ U_pts`, `t.pts ∈ N_pts`, and
     `t.map (t.pts k) ∈ (Dpt k).interior` satisfies `(t.pts k).1 = fd.ψ b (z_mov u k)`;
   - `z_mov_eq_moving`: at `b = S.s`, `z_mov` agrees with `setup.moving` on an open neighborhood
     of `0 ∈ M.U`, so `(S.lift i).lift` recovers `setup.ch.φ u i`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section MovingPts

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Bundled `C¹` moving intersections and `N_pts` uniqueness data. -/
structure MovingPtsData (fd : FibreDiffeo setup triv) where
  V_B_pts : Set setup.S.P.B
  isOpen_V_B_pts : IsOpen V_B_pts
  s_mem_V_B_pts : setup.S.s ∈ V_B_pts
  V_B_pts_sub : V_B_pts ⊆ fd.V_B
  U_pts : Set setup.M.U
  isOpen_U_pts : IsOpen U_pts
  zero_mem_U_pts : (0 : setup.M.U) ∈ U_pts
  U_pts_sub : U_pts ⊆ setup.ch.toCoordinates.radius
  z_mov : setup.M.U → Fin (∑ i, (α i).r) → setup.a.val.domain.curve.N
  z_mov_zero : ∀ k, (centralEmb setup (z_mov 0 k)) = (setup.S.center.pts k).1
  z_mov_contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ, setup.M.U) 𝓘(ℝ, ℂ) 1 (fun u => z_mov u k) U_pts
  N_pts : Set (Fin (∑ i, (α i).r) → setup.S.P.T)
  isOpen_N_pts : IsOpen N_pts
  center_mem_N_pts : (fun k => (setup.S.center.pts k).1) ∈ N_pts
  pts_mem_N_pts : ∀ b ∈ V_B_pts, ∀ u ∈ U_pts, (fun k => fd.ψ b (z_mov u k)) ∈ N_pts
  pts_unique : ∀ b ∈ V_B_pts, ∀ u ∈ U_pts,
    ∀ q : Fin (∑ i, (α i).r) → setup.S.P.T,
      q ∈ N_pts →
      (∀ k, setup.S.P.F.proj (q k) = b) →
      (∀ k, vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν (triv.π_N (q k))) ∈
        (setup.S.input.Dpt k).interior) →
      ∀ k, q k = fd.ψ b (z_mov u k)
  chi_one : ∃ χ : setup.S.P.B × (Fin (∑ i, (α i).r) → setup.S.P.T) → ℝ,
    (∀ b ∈ V_B_pts, ∀ q ∈ N_pts, χ (b, q) = 1) ∧
    (∀ b q, χ (b, q) ≠ 0 → ∀ i, (b, fun j => q (setup.S.index ⟨i, j⟩)) ∈ (setup.S.lift i).domain) ∧
    (∀ e b q hq z xpt v,
      setup.S.lam.pullback e b q hq z xpt v = χ (b, q) • setup.S.sum q e b z xpt v)
  lift_eq_ch_φ : ∀ u ∈ U_pts, ∀ i c,
    setup.S.lifting (fun k => fd.ψ setup.S.s (z_mov u k)) i
      (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val =
    setup.ch.φ u i c

/-- Construct `MovingPtsData fd` using `exists_vary_contMDiffOn_one`, `local_moving_intersection`,
`setup.S_assembled`, and `setup.moving`. -/
theorem buildMovingPtsData (fd : FibreDiffeo setup triv) :
    Nonempty (MovingPtsData fd) := by
  classical
  let P := setup.S.P
  let s := setup.S.s
  let c := setup.ch.toCoordinates
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.smooth
  obtain ⟨R₁, hR₁_open, h0R₁, hR₁_sub, hvary⟩ :=
    exists_vary_contMDiffOn_one setup.M c
  -- For each `k : Fin r`, lift the central intersection point `S.center.pts k` to `z₀ k : N`.
  let z₀ : Fin (∑ i, (α i).r) → setup.a.val.domain.curve.N :=
    fun k => triv.π_N (setup.S.center.pts k).1
  have hz₀_emb : ∀ k, centralEmb setup (z₀ k) = (setup.S.center.pts k).1 := fun k => by
    have hproj : P.F.proj (setup.S.center.pts k).1 = s := (setup.S.center.pts k).2
    obtain ⟨z, hz⟩ := centralEmb_surj_fibre setup hproj
    have hz' : z₀ k = z := by simp only [z₀, ← hz, π_N_centralEmb]
    rw [hz', hz]
  have hz₀_ν : ∀ k, setup.a.val.domain.curve.ν (z₀ k) =
      ((setup.S.enumerate (setup.S.index.symm k).1).symm (setup.S.index.symm k).2).val := fun k => by
    have h1 := hz₀_emb k
    unfold centralEmb Slice.center at h1
    dsimp only at h1
    exact setup.S.iso.hom.injective ((P.realise s).injective (Subtype.ext h1))
  have hz₀_car : ∀ k, setup.a.val.u (setup.a.val.domain.curve.ν (z₀ k)) ∈
      (α (setup.S.index.symm k).1).D.carrier := fun k => by
    rw [hz₀_ν k]
    exact ((setup.S.enumerate (setup.S.index.symm k).1).symm (setup.S.index.symm k).2).property
  have hloc := fun k : Fin (∑ i, (α i).r) =>
    local_moving_intersection (l := 0) setup.M c (α (setup.S.index.symm k).1)
      (setup.a.val.incident (setup.S.index.symm k).1) (hz₀_car k) hR₁_open h0R₁ hvary
  choose R_loc V_loc z_mov hR_open h0R hR_sub hV_open hzV hz0 hz_sm hprop using hloc
  -- Extract open product neighborhood `V_χ ×ˢ N_χ` where `χ = 1` from `setup.S_assembled`.
  obtain ⟨χ, hχ1, hχdom, hχpull⟩ := setup.S_assembled
  rw [nhds_prod_eq] at hχ1
  obtain ⟨V_χ, hVχ_nhds, N_χ, hNχ_nhds, hVχNχ⟩ := Filter.mem_prod_iff.mp hχ1
  obtain ⟨V_χ', hVχ'_sub, hVχ'_open, hs_Vχ'⟩ := mem_nhds_iff.mp hVχ_nhds
  obtain ⟨N_χ', hNχ'_sub, hNχ'_open, hc_Nχ'⟩ := mem_nhds_iff.mp hNχ_nhds
  -- Build `N_pts` ensuring each `q k ∈ triv.W_T`, `triv.π_N (q k) ∈ V_loc k`, and `q ∈ N_χ'`.
  let N_pts : Set (Fin (∑ i, (α i).r) → P.T) :=
    N_χ' ∩ ⋂ k, (fun q : Fin (∑ i, (α i).r) → P.T => q k) ⁻¹' (triv.W_T ∩ triv.π_N ⁻¹' V_loc k)
  have hN_pts_open : IsOpen N_pts :=
    hNχ'_open.inter (isOpen_iInter_of_finite fun k =>
      (triv.contMDiffOn_π_N.continuousOn.isOpen_inter_preimage triv.isOpen_W_T (hV_open k)).preimage
        (continuous_apply k))
  have hcenter_N_pts : (fun k => (setup.S.center.pts k).1) ∈ N_pts := by
    refine ⟨hc_Nχ', mem_iInter.mpr fun k => ⟨?_, ?_⟩⟩
    · show (setup.S.center.pts k).1 ∈ triv.W_T
      rw [← hz₀_emb k]; exact centralEmb_mem_W_T setup triv (z₀ k)
    · exact hzV k
  -- Continuity of `(b, u) ↦ (fun k => fd.ψ b (z_mov k u))` at `(s, 0)` pulls back `N_pts` to `V_B_pts × U_pts`.
  let U_loc : Set setup.M.U := R₁ ∩ ⋂ k, R_loc k
  have hU_loc_open : IsOpen U_loc := hR₁_open.inter (isOpen_iInter_of_finite hR_open)
  have h0_U_loc : (0 : setup.M.U) ∈ U_loc := ⟨h0R₁, mem_iInter.mpr h0R⟩
  have hpts_cont : ContinuousAt
      (fun p : P.B × setup.M.U => fun k => fd.ψ p.1 (z_mov k p.2)) (s, 0) := by
    rw [continuousAt_pi]
    intro k
    have hψ_at : ContinuousAt (fun q : P.B × setup.a.val.domain.curve.N => fd.ψ q.1 q.2) (s, z₀ k) :=
      (fd.ψ_smooth.continuousOn.continuousAt
        ((fd.isOpen_V_B.prod isOpen_univ).mem_nhds ⟨fd.s_mem_V_B, mem_univ _⟩))
    have hz_at : ContinuousAt (z_mov k) 0 :=
      (hz_sm k).continuousOn.continuousAt ((hR_open k).mem_nhds (h0R k))
    have hpair : ContinuousAt (fun p : P.B × setup.M.U => (p.1, z_mov k p.2)) (s, 0) :=
      continuousAt_fst.prod (ContinuousAt.comp (f := Prod.snd) hz_at continuousAt_snd)
    have h0k : (s, z_mov k 0) = (s, z₀ k) := by rw [hz0 k]
    exact ContinuousAt.comp (f := fun p : P.B × setup.M.U => (p.1, z_mov k p.2)) (h0k ▸ hψ_at) hpair
  have hpts0 : (fun k => fd.ψ s (z_mov k 0)) = fun k => (setup.S.center.pts k).1 := funext fun k => by
    rw [hz0 k, fd.ψ_central, ← hz₀_emb k]; rfl
  have hpre_nhds : (fun p : P.B × setup.M.U => fun k => fd.ψ p.1 (z_mov k p.2)) ⁻¹' N_pts ∈
      𝓝 (s, (0 : setup.M.U)) :=
    hpts_cont.preimage_mem_nhds (hN_pts_open.mem_nhds (by rwa [hpts0]))
  rw [nhds_prod_eq] at hpre_nhds
  obtain ⟨V_p, hVp_nhds, U_p, hUp_nhds, hVpUp⟩ := Filter.mem_prod_iff.mp hpre_nhds
  obtain ⟨V_p', hVp'_sub, hVp'_open, hs_Vp'⟩ := _root_.mem_nhds_iff.mp hVp_nhds
  obtain ⟨U_p', hUp'_sub, hUp'_open, h0_Up'⟩ := _root_.mem_nhds_iff.mp hUp_nhds
  -- Also ensure agreement with `setup.moving` on a neighborhood `U_mov` of `0`.
  obtain ⟨y_mov, hy0, hy_cont, hy_ev⟩ := setup.moving
  have hν_eq_ev : ∀ᶠ u in 𝓝 (0 : setup.M.U), ∀ k,
      setup.a.val.domain.curve.ν (z_mov k u) =
        y_mov u (setup.S.index.symm k).1 (setup.S.index.symm k).2 := by
    have hfin : ∀ k : Fin (∑ i, (α i).r), ∀ᶠ u in 𝓝 (0 : setup.M.U),
        setup.a.val.domain.curve.ν (z_mov k u) =
          y_mov u (setup.S.index.symm k).1 (setup.S.index.symm k).2 := by
      intro k
      set i := (setup.S.index.symm k).1
      set j := (setup.S.index.symm k).2
      have hν_inv_open : IsOpen (setup.a.val.domain.curve.ν '' V_loc k) :=
        setup.a.val.domain.curve.isQuotientMap.isOpen_preimage.mp
          (by rw [Set.preimage_image_eq _ (ν_injective setup)]; exact hV_open k)
      have hy0_mem : y_mov 0 i j ∈ setup.a.val.domain.curve.ν '' V_loc k :=
        ⟨z₀ k, hzV k, (hz₀_ν k).trans (hy0 i j).symm⟩
      filter_upwards [hy_ev, (hR_open k).mem_nhds (h0R k),
        (hy_cont i j).preimage_mem_nhds (hν_inv_open.mem_nhds hy0_mem)] with u hu_mov hu_R hu_V
      obtain ⟨z', hz'V, hz'eq⟩ := hu_V
      have hz'eq' : setup.a.val.domain.curve.ν z' = y_mov u i j := hz'eq
      have hcar : vary c u (setup.a.val.domain.curve.ν z') ∈ (α i).D.carrier := by
        rw [hz'eq']
        have hrange := (hu_mov i).1
        have hmem : y_mov u i j ∈ Set.range (y_mov u i) := ⟨j, rfl⟩
        rw [hrange] at hmem
        exact hmem
      have hz'_eq_mov : z' = z_mov k u := ((hprop k u hu_R).2.2.1 z' hz'V).mp hcar
      rw [← hz'eq', hz'_eq_mov]
    exact Filter.eventually_all.mpr hfin
  obtain ⟨U_mov, hUmov_sub, hUmov_open, h0_Umov⟩ := _root_.mem_nhds_iff.mp (hy_ev.and hν_eq_ev)
  let V_B_pts : Set P.B := fd.V_B ∩ V_χ' ∩ V_p'
  let U_pts : Set setup.M.U := U_loc ∩ U_p' ∩ U_mov
  refine ⟨{
    V_B_pts := V_B_pts
    isOpen_V_B_pts := (fd.isOpen_V_B.inter hVχ'_open).inter hVp'_open
    s_mem_V_B_pts := ⟨⟨fd.s_mem_V_B, hs_Vχ'⟩, hs_Vp'⟩
    V_B_pts_sub := fun _ h => h.1.1
    U_pts := U_pts
    isOpen_U_pts := (hU_loc_open.inter hUp'_open).inter hUmov_open
    zero_mem_U_pts := ⟨⟨h0_U_loc, h0_Up'⟩, h0_Umov⟩
    U_pts_sub := fun _ h => hR₁_sub h.1.1.1
    z_mov := fun u k => z_mov k u
    z_mov_zero := fun k => by dsimp only; rw [hz0 k, hz₀_emb k]
    z_mov_contMDiffOn := fun k => (hz_sm k).mono fun u hu => mem_iInter.mp hu.1.1.2 k
    N_pts := N_pts
    isOpen_N_pts := hN_pts_open
    center_mem_N_pts := hcenter_N_pts
    pts_mem_N_pts := fun b hb u hu => hVpUp (mk_mem_prod (hVp'_sub hb.2) (hUp'_sub hu.1.2))
    pts_unique := fun b hb u hu q hq hproj hint k => by
      have hqk := mem_iInter.mp hq.2 k
      have hπV : triv.π_N (q k) ∈ V_loc k := hqk.2
      have hcar : vary c u (setup.a.val.domain.curve.ν (triv.π_N (q k))) ∈
          (α (setup.S.index.symm k).1).D.carrier :=
        (hint k).1
      have hz_eq : triv.π_N (q k) = z_mov k u :=
        ((hprop k u (mem_iInter.mp hu.1.1.2 k)).2.2.1 _ hπV).mp hcar
      dsimp only
      rw [← hz_eq]
      exact (fd.ψ_π_N b hb.1.1 (q k) (hproj k)).symm
    chi_one := ⟨χ, fun b hb q hq => hVχNχ (mk_mem_prod (hVχ'_sub hb.1.2) (hNχ'_sub hq.1)),
      hχdom, hχpull⟩
    lift_eq_ch_φ := fun u hu i c₀ => by
      have hmov := (hUmov_sub hu.2).1 i
      have hνeq := (hUmov_sub hu.2).2
      have hpts_eq : (fun j => fd.ψ s (z_mov (setup.S.index ⟨i, j⟩) u)) =
          listPoints P s (fun j => setup.S.iso.hom (y_mov u i j)) := by
        funext j
        rw [fd.ψ_central]
        have hj := hνeq (setup.S.index ⟨i, j⟩)
        unfold listPoints
        dsimp only
        rw [hj]
        generalize hp : setup.S.index.symm (setup.S.index ⟨i, j⟩) = p
        have hp_eq : p = ⟨i, j⟩ := hp ▸ Equiv.symm_apply_apply _ _
        subst hp_eq
        rfl
      unfold Slice.lifting
      rw [hpts_eq]
      exact hmov.2.2.2 c₀
  }⟩

end MovingPts

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
