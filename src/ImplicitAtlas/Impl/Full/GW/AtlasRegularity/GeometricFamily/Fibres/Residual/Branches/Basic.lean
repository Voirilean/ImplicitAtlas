import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.GlobalUnique

/-!
# Proof of `ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual.Branches`

Assembles the uniform tube-entry radius (`TubeEntry`), the `p`-independent local branch
IFT (`LocalIFT` + `DiskReg`), and global branch uniqueness (`GlobalUnique`) to produce
a uniform radius `R > 0` and moving intersection-point selections `t : Picks S p`
satisfying `Window S p t R` for all `p` in a neighborhood of `0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open Set Topology Filter Metric AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.Basic
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches

theorem proved : Branches := by
  intro I g S hg hS
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg_zero_mem_Ω hg
  obtain ⟨R_tube, hR_tube, hTube_ev⟩ := uniform_tube_entry S hg hS
  obtain ⟨C, hC_pos, hSob_ev⟩ := hS.1
  have hSp_ev : ∀ᶠ p in 𝓝 (0 : g.D.P), S.SpacesAt p := hS.2
  -- Extract per-branch local IFT data, global capture radius, and branch-openness neighborhoods.
  have hper : ∀ i : Fin I.r,
      ∃ (j : Fin g.c.m) (z₀ : PlaneCoord) (r₀ : ℝ) (_ : 0 < r₀)
        (_ : closedBall z₀ r₀ ⊆ disk 1)
        (ζ : C1Ball z₀ r₀ I.R → PlaneCoord)
        (ΩW : Set (C1Ball z₀ r₀ I.R)) (Uz : Set PlaneCoord)
        (R_i : ℝ),
        0 < R_i ∧
        IsOpen ΩW ∧ (0 : C1Ball z₀ r₀ I.R) ∈ ΩW ∧
        IsOpen Uz ∧ z₀ ∈ Uz ∧ Uz ⊆ ball z₀ r₀ ∧
        ContDiffOn ℝ 1 ζ ΩW ∧
        (∀ w : C1Ball z₀ r₀ I.R, ‖w‖ < C * R_i → w ∈ ΩW) ∧
        (∀ᶠ p in 𝓝 (0 : g.D.P),
          (∀ w : C1Ball z₀ r₀ I.R, ‖w‖ < C * R_i → (g.c.pos p j (ζ w)).val ∈ g.branch i) ∧
          (∀ ξ : S.X p, ‖ξ‖ < R_i →
            ∀ q : g.D.C p, q.val ∈ g.branch i →
              g.tube.exp (g.u p q) (S.fld p ξ q) ∈ (g.D.S.input.Dpt i).interior →
              q ∈ g.c.pos p j '' Uz)) ∧
        (∀ w ∈ ΩW, ζ w ∈ Uz ∧
          ∀ (p : g.D.P), p ∈ g.D.Ω →
            ∀ (v : g.Field p),
              (∀ z ∈ ball z₀ r₀, g.coreField p v j z = c1Eval w z) →
              g.tube.exp (g.u p (g.c.pos p j (ζ w))) (v (g.c.pos p j (ζ w))) ∈
                (g.D.S.input.Dpt i).interior ∧
              IsTransverseAt 𝓘(ℝ, ℂ)
                (fun q => g.tube.exp (g.u p ((g.D.norm p).ν q)) (v ((g.D.norm p).ν q)))
                (g.c.patch p j (ζ w)) (g.D.S.input.Dpt i) ∧
              (∀ z ∈ Uz, g.tube.exp (g.u p (g.c.pos p j z)) (v (g.c.pos p j z)) ∈
                (g.D.S.input.Dpt i).interior → z = ζ w)) := by
    intro i
    obtain ⟨j, z₀, r₀, hr₀, hsub, ζ, ΩW, Uz, hpos₀, hΩW_open, h0_ΩW, hUz_open, hz₀_Uz,
      hUz_ball, hζ0, hζ_c1, hbranch⟩ := exists_localBranchData hg i
    have hUz1 : Uz ⊆ disk 1 := hUz_ball.trans (ball_subset_closedBall.trans hsub)
    obtain ⟨R_cap, hR_cap, hCap_ev⟩ := global_branch_capture S hg hS i hpos₀ hUz_open hz₀_Uz hUz1
    -- Open neighborhood `Vp × Vz` of `(0, z₀)` mapped into `g.branch i` by `g.c.fromDisk j`.
    have hz₀2 : z₀ ∈ disk 2 := Metric.ball_subset_ball (by norm_num) (hUz1 hz₀_Uz)
    have hfrom_cont : ContinuousAt (g.c.fromDisk j) (0, z₀) :=
      (hg.2.1.1 j).2.2.1.continuousOn.continuousAt
        (((hg_isOpen_Ω hg).prod isOpen_ball).mem_nhds ⟨h0Ω, hz₀2⟩)
    have hmem_br : g.c.fromDisk j (0, z₀) ∈ g.branch i := by
      change (g.c.pos 0 j z₀).val ∈ g.branch i
      rw [hpos₀]
      exact (hg.2.2.2.2.2.1 i).2.1
    have hpre_br : g.c.fromDisk j ⁻¹' g.branch i ∈ 𝓝 ((0 : g.D.P), z₀) :=
      hfrom_cont.preimage_mem_nhds ((hg.2.2.2.2.2.1 i).1.mem_nhds hmem_br)
    obtain ⟨Vp, hVp_nhds, Vz, hVz_nhds, hVpVz⟩ := mem_nhds_prod_iff.mp hpre_br
    -- Choose `ρ > 0` such that `ball 0 ρ ⊆ ΩW` and `ζ '' ball 0 ρ ⊆ Vz`.
    have hζ_cont0 : ContinuousAt ζ 0 :=
      hζ_c1.continuousOn.continuousAt (hΩW_open.mem_nhds h0_ΩW)
    have hW_nhds : ΩW ∩ ζ ⁻¹' Vz ∈ 𝓝 (0 : C1Ball z₀ r₀ I.R) :=
      inter_mem (hΩW_open.mem_nhds h0_ΩW) (hζ_cont0.preimage_mem_nhds (hζ0.symm ▸ hVz_nhds))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hW_nhds
    let R_i := min R_cap (ρ / (2 * C))
    have hR_i : 0 < R_i := lt_min hR_cap (by positivity)
    have hCR_lt : C * R_i < ρ := by
      have h1 : R_i ≤ ρ / (2 * C) := min_le_right _ _
      have h2 : C * R_i ≤ C * (ρ / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      have h3 : C * (ρ / (2 * C)) = ρ / 2 := by field_simp [hC_pos.ne']; ring
      linarith
    have hball_sub : ∀ w : C1Ball z₀ r₀ I.R, ‖w‖ < C * R_i → w ∈ ΩW ∧ ζ w ∈ Vz := by
      intro w hw
      have hmem : w ∈ Metric.ball (0 : C1Ball z₀ r₀ I.R) ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hw.trans hCR_lt
      exact hρ_sub hmem
    refine ⟨j, z₀, r₀, hr₀, hsub, ζ, ΩW, Uz, R_i, hR_i, hΩW_open, h0_ΩW, hUz_open, hz₀_Uz,
      hUz_ball, hζ_c1, fun w hw => (hball_sub w hw).1, ?_, hbranch⟩
    filter_upwards [hVp_nhds, hCap_ev] with p hpV hpCap
    refine ⟨fun w hw => hVpVz (show (p, ζ w) ∈ Vp ×ˢ Vz from ⟨hpV, (hball_sub w hw).2⟩), ?_⟩
    intro ξ hξ q hq_br hq_int
    exact hpCap ξ (hξ.trans_le (min_le_left _ _)) q hq_br hq_int
  choose j z₀ r₀ hr₀ hsub ζ ΩW Uz R_i hR_i hΩW_open h0_ΩW hUz_open hz₀_Uz hUz_ball
    hζ_c1 hW_in hP_ev hbranch using hper
  obtain ⟨R_br, hR_br_pos, hR_br_le⟩ := exists_pos_le_fin R_i hR_i
  let R := min R_tube R_br
  have hR_pos : 0 < R := lt_min hR_tube hR_br_pos
  refine ⟨R, hR_pos, ?_⟩
  have hP_all : ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ i : Fin I.r,
        (∀ w : C1Ball (z₀ i) (r₀ i) I.R, ‖w‖ < C * R_i i → (g.c.pos p (j i) (ζ i w)).val ∈ g.branch i) ∧
        (∀ ξ : S.X p, ‖ξ‖ < R_i i →
          ∀ q : g.D.C p, q.val ∈ g.branch i →
            g.tube.exp (g.u p q) (S.fld p ξ q) ∈ (g.D.S.input.Dpt i).interior →
            q ∈ g.c.pos p (j i) '' Uz i) :=
    Filter.eventually_all.mpr hP_ev
  filter_upwards [(hg_isOpen_Ω hg).mem_nhds h0Ω, hTube_ev, hSob_ev, hSp_ev, hP_all] with
    p hpΩ hpTube hpSob hpSp hpBr
  let embed : ∀ i : Fin I.r, S.X p →L[ℝ] C1Ball (z₀ i) (r₀ i) I.R := fun i =>
    coreEmbed S hg (hsub i) hC_pos.le hpSp (fun ξ z hz l hl => (hpSob ξ).2.1 (j i) z hz l hl)
  let u_p : Fin I.r → S.X p → PlaneCoord := fun i x => ζ i (embed i x)
  let t : Picks S p := fun x i => g.c.pos p (j i) (u_p i x)
  refine ⟨t, ?_, ?_⟩
  · intro x hxR
    have hx_tube : ‖x‖ < R_tube := hxR.trans_le (min_le_left _ _)
    have hx_i : ∀ i : Fin I.r, ‖x‖ < R_i i := fun i =>
      hxR.trans_le ((min_le_right _ _).trans (hR_br_le i))
    have hnorm_emb : ∀ i : Fin I.r, ‖embed i x‖ < C * R_i i := fun i =>
      (coreEmbed_norm_le S hg (hsub i) hC_pos.le hpSp
        (fun ξ z hz l hl => (hpSob ξ).2.1 (j i) z hz l hl) x).trans_lt
        (mul_lt_mul_of_pos_left (hx_i i) hC_pos)
    have hemb_ΩW : ∀ i : Fin I.r, embed i x ∈ ΩW i := fun i => hW_in i _ (hnorm_emb i)
    have hcore_eq : ∀ i : Fin I.r, ∀ z ∈ ball (z₀ i) (r₀ i),
        g.coreField p (S.fld p x) (j i) z = c1Eval (embed i x) z := fun i z hz =>
      (c1Eval_coreEmbed S hg (hsub i) hC_pos.le hpSp
        (fun ξ z hz l hl => (hpSob ξ).2.1 (j i) z hz l hl) x (ball_subset_closedBall hz)).symm
    have hbr_x : ∀ i : Fin I.r, (t x i).val ∈ g.branch i := fun i =>
      (hpBr i).1 (embed i x) (hnorm_emb i)
    have hloc_x : ∀ i : Fin I.r,
        u_p i x ∈ Uz i ∧
        (moving S p t x).map (t x i) ∈ (g.D.S.input.Dpt i).interior ∧
        IsTransverseAt 𝓘(ℝ, ℂ) (fun q => (moving S p t x).map ((g.D.norm p).ν q))
          (g.c.patch p (j i) (u_p i x)) (g.D.S.input.Dpt i) ∧
        (∀ z ∈ Uz i, g.tube.exp (g.u p (g.c.pos p (j i) z)) (S.fld p x (g.c.pos p (j i) z)) ∈
          (g.D.S.input.Dpt i).interior → z = u_p i x) := by
      intro i
      obtain ⟨hu_Uz, hspec⟩ := hbranch i (embed i x) (hemb_ΩW i)
      obtain ⟨hint, htr, huniq⟩ := hspec p hpΩ (S.fld p x) (hcore_eq i)
      exact ⟨hu_Uz, hint, htr, huniq⟩
    refine ⟨⟨hpΩ, hxR, hpTube x hx_tube, ?_⟩, ?_, ?_⟩
    · -- Unique intersection point on `g.branch i`
      intro i
      refine ⟨t x i, ⟨hbr_x i, (hloc_x i).2.1⟩, ?_⟩
      rintro q ⟨hq_br, hq_int⟩
      obtain ⟨z', hz'Uz, rfl⟩ := (hpBr i).2 x (hx_i i) q hq_br hq_int
      have hz'_eq : z' = u_p i x := (hloc_x i).2.2.2 z' hz'Uz hq_int
      rw [hz'_eq]
    · -- Regularity `(t x i).val ∈ g.D.reg`
      intro i
      have hu2 : u_p i x ∈ disk 2 :=
        Metric.ball_subset_ball (by norm_num)
          (hsub i (ball_subset_closedBall (hUz_ball i (hloc_x i).1)))
      exact (((hg.2.1.2 p hpΩ).2.2.2.1 (j i)).2 (u_p i x) hu2).1
    · -- Branch, interior incidence, and transversality
      intro i
      exact ⟨hbr_x i, (hloc_x i).2.1, g.c.patch p (j i) (u_p i x), rfl, (hloc_x i).2.2.1⟩
  · -- Differentiability at `0` and disk representation on `𝓝 0`
    intro i
    refine ⟨j i, u_p i, ?_, ?_⟩
    · have hζ_diff : DifferentiableAt ℝ (ζ i) (embed i 0) := by
        rw [map_zero]
        exact ((hζ_c1 i).contDiffAt ((hΩW_open i).mem_nhds (h0_ΩW i))).differentiableAt le_rfl
      exact hζ_diff.comp 0 (embed i).differentiableAt
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : S.X p) hR_pos) ?_
      intro x hx
      have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hx_i : ‖x‖ < R_i i := hxR.trans_le ((min_le_right _ _).trans (hR_br_le i))
      have hnorm_emb : ‖embed i x‖ < C * R_i i :=
        (coreEmbed_norm_le S hg (hsub i) hC_pos.le hpSp
          (fun ξ z hz l hl => (hpSob ξ).2.1 (j i) z hz l hl) x).trans_lt
          (mul_lt_mul_of_pos_left hx_i hC_pos)
      have hu_Uz : u_p i x ∈ Uz i := (hbranch i (embed i x) (hW_in i _ hnorm_emb)).1
      exact ⟨hsub i (ball_subset_closedBall (hUz_ball i hu_Uz)), rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.Basic
end
