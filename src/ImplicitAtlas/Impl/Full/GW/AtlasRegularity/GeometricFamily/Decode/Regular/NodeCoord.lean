import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeDisc

/-!
# Local coordinates near a node preimage on the normalization

Establishes the smooth branch coordinate `ζ : ℂ → ℂ` and local cylindrical lift `ψ : ℂ → PlaneCoord`
around any node preimage `z₀` on `(g.D.norm p).surface`, together with the `O(‖w‖⁻¹)` bound on
`fderiv ℝ ψ w`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Metric Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

/-- Local coordinate data around a node preimage `z₀` on `(g.D.norm p).surface`. -/
structure NodeCoordData {I : Context} (g : G I) (p : g.D.P) (z₀ : g.D.Riem p) where
  j : Fin g.D.N
  ha : p.1 j = 0
  hν₀ : (g.D.norm p).ν z₀ = g.c.pair p j 0
  b : Bool
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_le : ρ ≤ 1
  c₁ : ℝ
  c₂ : ℝ
  hc₁_pos : 0 < c₁
  hc₂_pos : 0 < c₂
  ζ : ℂ → ℂ
  hφ_tgt : ∀ w ∈ ball 0 ρ, w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) z₀).target
  hζ_sm : ContDiffOn ℝ ∞ ζ (ball 0 ρ)
  hζ_zero : ζ 0 = 0
  hζ_lower : ∀ w ∈ ball 0 ρ, c₁ * ‖w‖ ≤ ‖ζ w‖
  hζ_upper : ∀ w ∈ ball 0 ρ, ‖ζ w‖ ≤ c₂ * ‖w‖
  hζ_deriv : ∀ w ∈ ball 0 ρ, ‖fderiv ℝ ζ w‖ ≤ c₂
  hζ_lt_exp : ∀ w ∈ ball 0 ρ, ‖ζ w‖ < Real.exp (-1)
  hpair : ∀ w ∈ ball 0 ρ,
    (g.D.norm p).ν ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) =
      g.c.pair p j (if b then (ζ w, 0) else (0, ζ w))
  hreg : ∀ w ∈ ball 0 ρ \ {0},
    ((g.D.norm p).ν ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀))).val ∈ g.D.reg
  hmid : ∀ w ∈ ball 0 ρ \ {0},
    (g.D.norm p).ν ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) ∈ g.c.middle p 1
  hcyl : ∀ w ∈ ball 0 ρ \ {0},
    ∃ y : PlaneCoord, valid 0 (y 1) ∧ y ∈ wide 0 ∧ y 1 = -Real.log ‖ζ w‖ ∧
      g.c.cyl p j b y = (extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀) ∧
      disc y = ζ w ∧
      ∃ ψ : ℂ → PlaneCoord, ContDiffAt ℝ ∞ ψ w ∧ ψ w = y ∧
        (∀ᶠ w' in 𝓝 w,
          g.c.cyl p j b (ψ w') =
            (extChartAt 𝓘(ℝ, ℂ) z₀).symm (w' + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) ∧
        ‖fderiv ℝ ψ w‖ ≤ c₂ / (c₁ * ‖w‖)

/-- Existence of local branch coordinates and cylindrical lifts near any node preimage `z₀`. -/
theorem exists_nodeCoordData {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z₀ : g.D.Riem p}
    (hnotreg : ((g.D.norm p).ν z₀).val ∉ g.D.reg) :
    Nonempty (NodeCoordData g p z₀) := by
  classical
  letI := g.D.S.P.geom.total
  let IC := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
  obtain ⟨hxy_pair_sm, hnode_p⟩ := hg.2.2.1
  obtain ⟨hreg_iff, hdisj, hnode_j⟩ := hnode_p p hp
  obtain ⟨j, ha, hν₀⟩ := (hreg_iff ((g.D.norm p).ν z₀)).1 hnotreg
  obtain ⟨hxy_sm, hpair_sm⟩ := hxy_pair_sm j
  obtain ⟨_, hpair_open, hxy_left, _⟩ := hnode_j j
  rw [ha] at hpair_open hxy_left
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let Φ : ℂ → g.D.Riem p := fun w => φ.symm (w + φ z₀)
  have hΦ0 : Φ 0 = z₀ := by
    simp only [Φ, zero_add]; exact φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have h0_tgt : (0 : ℂ) + φ z₀ ∈ φ.target := by
    rw [zero_add]; exact mem_extChartAt_target (I := 𝓘(ℝ, ℂ)) z₀
  have htgt_nhds : (fun w : ℂ => w + φ z₀) ⁻¹' φ.target ∈ 𝓝 (0 : ℂ) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds h0_tgt)
  have hΦ_cont : ContinuousAt Φ 0 :=
    ContinuousAt.comp (g := (extChartAt 𝓘(ℝ, ℂ) z₀).symm) (f := fun w : ℂ => w + φ z₀)
      ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds h0_tgt))
      ((continuous_id.add continuous_const).continuousAt)
  have hpair_nhds : (fun w : ℂ => (g.D.norm p).ν (Φ w)) ⁻¹' (g.c.pair p j '' ann 0 2) ∈ 𝓝 (0 : ℂ) := by
    have h0mem : (g.D.norm p).ν (Φ 0) ∈ g.c.pair p j '' ann 0 2 := by
      rw [hΦ0, hν₀]; exact ⟨0, ⟨by simp, by norm_num, by norm_num⟩, rfl⟩
    exact (((g.D.norm p).continuous.continuousAt).comp hΦ_cont).preimage_mem_nhds
      (hpair_open.mem_nhds h0mem)
  have hlift_nhds : {w : ℂ | (g.D.norm p).ν (Φ w) = g.c.pair p j 0 → w = 0} ∈ 𝓝 (0 : ℂ) := by
    obtain ⟨z₁, z₂, hne12, htwo⟩ := (g.D.norm p).two_lifts (g.c.pair p j 0) (by rwa [← hν₀])
    have hz₀_cases := (htwo z₀).1 hν₀
    let z_other : g.D.Riem p := if z₀ = z₁ then z₂ else z₁
    have hz_other_ne : z₀ ≠ z_other := by
      dsimp only [z_other]; split_ifs with h
      · exact h ▸ hne12
      · exact h
    have hmem_other : Φ ⁻¹' ({z_other}ᶜ) ∈ 𝓝 (0 : ℂ) :=
      hΦ_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by simp [hΦ0, hz_other_ne]))
    filter_upwards [htgt_nhds, hmem_other] with w hw_tgt hw_ne hνw
    have hcases := (htwo (Φ w)).1 hνw
    have hΦw_eq : Φ w = z₀ := by
      dsimp only [z_other] at hw_ne
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hw_ne
      rcases hz₀_cases with rfl | rfl
      · simp only [↓reduceIte] at hw_ne; exact hcases.resolve_right hw_ne
      · simp only [hne12.symm, ↓reduceIte] at hw_ne; exact hcases.resolve_left hw_ne
    have h1 : w + φ z₀ = φ z₀ := by
      have := congrArg φ hΦw_eq
      rwa [φ.right_inv hw_tgt] at this
    exact add_left_eq_self.1 h1
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem htgt_nhds (Filter.inter_mem hpair_nhds hlift_nhds))
  let ζ_pair : ℂ → ℂ × ℂ := fun w => g.c.xy j ((g.D.norm p).ν (Φ w)).val
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ (ball 0 ρ₀) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).comp
      (contMDiffOn_id.add contMDiffOn_const) (fun w hw => (hρ₀_sub hw).1)
  have hνΦ_sm : ContMDiffOn 𝓘(ℝ, ℂ) IC ∞ (fun w => ((g.D.norm p).ν (Φ w)).val) (ball 0 ρ₀) :=
    (g.D.norm p).smooth.comp_contMDiffOn hΦ_sm
  have hζ_pair_ann : ∀ w ∈ ball 0 ρ₀, ζ_pair w ∈ ann 0 2 ∧
      (g.D.norm p).ν (Φ w) = g.c.pair p j (ζ_pair w) := by
    intro w hw
    obtain ⟨z, hz_ann, hz_eq⟩ := (hρ₀_sub hw).2.1
    dsimp only at hz_eq
    have hxy_z : ζ_pair w = z := by dsimp only [ζ_pair]; rw [← hz_eq]; exact hxy_left z hz_ann
    rw [hxy_z]; exact ⟨hz_ann, hz_eq.symm⟩
  have hζ_pair_sm : ContDiffOn ℝ ∞ ζ_pair (ball 0 ρ₀) := by
    refine contMDiffOn_iff_contDiffOn.1 (hxy_sm.comp hνΦ_sm fun w hw => ?_)
    obtain ⟨z, hz_ann, hz_eq⟩ := (hρ₀_sub hw).2.1
    exact ⟨p, hp, z, by rwa [ha], congrArg Subtype.val hz_eq⟩
  have hζ_pair_ne : ∀ w ∈ ball 0 ρ₀ \ {0}, ζ_pair w ≠ 0 := fun w hw h0 =>
    hw.2 ((hρ₀_sub hw.1).2.2 (by rw [(hζ_pair_ann w hw.1).2, h0]))
  have hbranch : ∃ b : Bool, ∀ w ∈ ball 0 ρ₀,
      ζ_pair w = if b then ((ζ_pair w).1, 0) else (0, (ζ_pair w).2) := by
    let S := ball (0 : ℂ) ρ₀ \ {0}
    let U₁ : Set ℂ := ball 0 ρ₀ ∩ {w | (ζ_pair w).1 ≠ 0}
    let U₂ : Set ℂ := ball 0 ρ₀ ∩ {w | (ζ_pair w).2 ≠ 0}
    have h1_open : IsOpen U₁ :=
      (continuous_fst.comp_continuousOn hζ_pair_sm.continuousOn).isOpen_inter_preimage isOpen_ball isOpen_ne
    have h2_open : IsOpen U₂ :=
      (continuous_snd.comp_continuousOn hζ_pair_sm.continuousOn).isOpen_inter_preimage isOpen_ball isOpen_ne
    have hcov : S ⊆ U₁ ∪ U₂ := by
      intro w hw
      by_cases h1 : (ζ_pair w).1 ≠ 0
      · exact Or.inl ⟨hw.1, h1⟩
      · push_neg at h1; exact Or.inr ⟨hw.1, fun h2 => hζ_pair_ne w hw (Prod.ext h1 h2)⟩
    have hζ0 : ζ_pair 0 = 0 := by
      dsimp only [ζ_pair]; rw [hΦ0, hν₀]; exact hxy_left 0 ⟨by simp, by norm_num, by norm_num⟩
    have hor : S ⊆ U₁ ∨ S ⊆ U₂ := by
      by_contra hnot; push_neg at hnot
      obtain ⟨hnot1, hnot2⟩ := hnot
      obtain ⟨w₁, hw₁S, hw₁not⟩ := not_subset.1 hnot1
      obtain ⟨w₂, hw₂S, hw₂not⟩ := not_subset.1 hnot2
      have hw₁U₂ : w₁ ∈ S ∩ U₂ := ⟨hw₁S, (hcov hw₁S).resolve_left hw₁not⟩
      have hw₂U₁ : w₂ ∈ S ∩ U₁ := ⟨hw₂S, (hcov hw₂S).resolve_right hw₂not⟩
      obtain ⟨w, hwS, ⟨_, hw1⟩, ⟨_, hw2⟩⟩ :=
        (isPreconnected_ball_diff_zero hρ₀_pos) U₁ U₂ h1_open h2_open hcov ⟨w₂, hw₂U₁⟩ ⟨w₁, hw₁U₂⟩
      rcases mul_eq_zero.1 (hζ_pair_ann w hwS.1).1.1 with h | h
      · exact hw1 h
      · exact hw2 h
    rcases hor with hsub | hsub
    · refine ⟨true, fun w hw => ?_⟩
      simp only [↓reduceIte]
      by_cases hw0 : w = 0
      · subst hw0; simp [hζ0]
      · exact Prod.ext rfl ((mul_eq_zero.1 (hζ_pair_ann w hw).1.1).resolve_left (hsub ⟨hw, hw0⟩).2)
    · refine ⟨false, fun w hw => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hw0 : w = 0
      · subst hw0; simp [hζ0]
      · exact Prod.ext ((mul_eq_zero.1 (hζ_pair_ann w hw).1.1).resolve_right (hsub ⟨hw, hw0⟩).2) rfl
  obtain ⟨b, hb⟩ := hbranch
  let ζ : ℂ → ℂ := fun w => if b then (ζ_pair w).1 else (ζ_pair w).2
  have hζ_sm : ContDiffOn ℝ ∞ ζ (ball 0 ρ₀) := by
    cases b
    · exact contDiff_snd.comp_contDiffOn hζ_pair_sm
    · exact contDiff_fst.comp_contDiffOn hζ_pair_sm
  have hζ_zero : ζ 0 = 0 := by
    have h0 : ζ_pair 0 = 0 := by
      dsimp only [ζ_pair]; rw [hΦ0, hν₀]; exact hxy_left 0 ⟨by simp, by norm_num, by norm_num⟩
    cases b <;> simp [ζ, h0]
  have hpair_eq : ∀ w ∈ ball 0 ρ₀,
      (g.D.norm p).ν (Φ w) = g.c.pair p j (if b then (ζ w, 0) else (0, ζ w)) := by
    intro w hw; rw [(hζ_pair_ann w hw).2, hb w hw]; cases b <;> rfl
  have hζ_inj : Function.Injective (fderiv ℝ ζ 0) := by
    let ι_b : ℂ → g.D.P × (ℂ × ℂ) := fun z => (p, if b then (z, 0) else (0, z))
    let h_b : ℂ → g.D.S.P.T := fun z => (g.c.pair p j (if b then (z, 0) else (0, z))).val
    have hι_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, g.D.P × (ℂ × ℂ)) ∞ ι_b (ball 0 2) := by
      refine contMDiffOn_iff_contDiffOn.2 (contDiffOn_const.prod ?_)
      cases b
      · exact contDiffOn_const.prod contDiffOn_id
      · exact contDiffOn_id.prod contDiffOn_const
    have hι_maps : MapsTo ι_b (ball 0 2) {t | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2} := by
      intro z hz; rw [mem_ball_zero_iff] at hz; refine ⟨hp, ?_⟩
      cases b <;> simpa [ι_b, ann, ha, ← Complex.norm_eq_abs] using hz
    have hh_md : MDifferentiableAt 𝓘(ℝ, ℂ) IC h_b 0 :=
      ((hpair_sm.comp hι_sm hι_maps).contMDiffAt (isOpen_ball.mem_nhds (by simp))).mdifferentiableAt (by simp)
    have hζ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ 0 :=
      (contMDiffAt_iff_contDiffAt.2 (hζ_sm.contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos)))).mdifferentiableAt (by simp)
    have hev_comp : (fun w => ((g.D.norm p).ν (Φ w)).val) =ᶠ[𝓝 (0 : ℂ)] (h_b ∘ ζ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos)] with w hw
      exact congrArg Subtype.val (hpair_eq w hw)
    have hcomp_eq : mfderiv 𝓘(ℝ, ℂ) IC (fun w => ((g.D.norm p).ν (Φ w)).val) 0 =
        (mfderiv 𝓘(ℝ, ℂ) IC h_b 0).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ 0) := by
      rw [hev_comp.mfderiv_eq]
      have hh_md' : MDifferentiableAt 𝓘(ℝ, ℂ) IC h_b (ζ 0) := by rwa [hζ_zero]
      have hc := mfderiv_comp (0 : ℂ) hh_md' hζ_md
      rwa [hζ_zero] at hc
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ 0 :=
      (hΦ_sm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))).mdifferentiableAt (by simp)
    have hΦ_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ 0) := by
      have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ :=
        (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞)).mdifferentiableAt (by simp)
      have hleft : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ 0) =
          ContinuousLinearMap.id ℝ ℂ := by
        have hφ_md' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (Φ 0) := by rwa [hΦ0]
        have hc := mfderiv_comp (0 : ℂ) hφ_md' hΦ_md
        rw [hΦ0] at hc; rw [← hc]
        have hev : (φ ∘ Φ) =ᶠ[𝓝 (0 : ℂ)] (fun w => w + φ z₀) := by
          filter_upwards [htgt_nhds] with w hw; exact φ.right_inv hw
        rw [hev.mfderiv_eq, mfderiv_eq_fderiv]; ext v; simp [fderiv_add_const]
      intro u v huv
      have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀) huv
      simpa using (DFunLike.congr_fun hleft u).symm.trans (this.trans (DFunLike.congr_fun hleft v))
    have hνΦ_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) IC (fun w => ((g.D.norm p).ν (Φ w)).val) 0) := by
      have hc := mfderiv_comp (0 : ℂ) (((g.D.norm p).smooth (Φ 0)).mdifferentiableAt (by simp)) hΦ_md
      rw [hΦ0] at hc
      change Function.Injective (mfderiv 𝓘(ℝ, ℂ) IC ((fun z => ((g.D.norm p).ν z).val) ∘ Φ) 0)
      rw [hc]; exact ((g.D.norm p).immersion z₀).comp hΦ_inj
    have hmf_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ 0) := fun u v huv =>
      hνΦ_inj (by rw [hcomp_eq]; exact congrArg (mfderiv 𝓘(ℝ, ℂ) IC h_b 0) huv)
    rwa [mfderiv_eq_fderiv] at hmf_inj
  let L0 : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ ζ 0).toLinearMap hζ_inj).toContinuousLinearEquiv
  have hL0_inv_pos : 0 < ‖(L0.symm : ℂ →L[ℝ] ℂ)‖ := norm_pos_iff.2 fun h => by
    have h0 : L0.symm (1 : ℂ) = 0 := by
      change ((L0.symm : ℂ →L[ℝ] ℂ) : ℂ → ℂ) 1 = 0; rw [h]; rfl
    have h1 := congrArg L0 h0
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  let c₀ : ℝ := (2 * ‖(L0.symm : ℂ →L[ℝ] ℂ)‖)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.2 (by positivity)
  have hL0_lower : ∀ v : ℂ, 2 * c₀ * ‖v‖ ≤ ‖fderiv ℝ ζ 0 v‖ := fun v => by
    have h1 : ‖v‖ ≤ ‖(L0.symm : ℂ →L[ℝ] ℂ)‖ * ‖L0 v‖ := by
      simpa using (L0.symm : ℂ →L[ℝ] ℂ).le_opNorm (L0 v)
    change 2 * c₀ * ‖v‖ ≤ ‖L0 v‖
    have h2 : 2 * c₀ * ‖v‖ = ‖v‖ / ‖(L0.symm : ℂ →L[ℝ] ℂ)‖ := by
      dsimp only [c₀]; field_simp [hL0_inv_pos.ne']; ring
    rw [h2, div_le_iff₀ hL0_inv_pos]; linarith
  have hζ_cd0 : ContDiffAt ℝ ∞ ζ 0 := hζ_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
  have hζ_fd0 : HasFDerivAt ζ (fderiv ℝ ζ 0) 0 := (hζ_cd0.differentiableAt (by simp)).hasFDerivAt
  have hsmall_rem : ∀ᶠ w in 𝓝 (0 : ℂ), ‖ζ w - fderiv ℝ ζ 0 w‖ ≤ c₀ * ‖w‖ :=
    (hζ_fd0.isLittleO.bound hc₀_pos).mono fun w hw => by simpa [hζ_zero] using hw
  let c₂ : ℝ := ‖fderiv ℝ ζ 0‖ + 1
  have hfd_bd : ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ ζ w‖ ≤ c₂ := by
    have hcont : ContinuousAt (fderiv ℝ ζ) 0 :=
      (hζ_sm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds (fderiv ℝ ζ 0) zero_lt_one)] with w hw
    rw [dist_eq_norm] at hw
    change ‖fderiv ℝ ζ w‖ ≤ ‖fderiv ℝ ζ 0‖ + 1
    linarith [norm_sub_norm_le (fderiv ℝ ζ w) (fderiv ℝ ζ 0)]
  have hζ_lt_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), ‖ζ w‖ < Real.exp (-1) :=
    hζ_fd0.continuousAt.norm.eventually (Iio_mem_nhds (by simpa [hζ_zero] using Real.exp_pos (-1)))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
      (Filter.inter_mem hsmall_rem (Filter.inter_mem hfd_bd hζ_lt_nhds)))
  let ρ : ℝ := min ρ₁ 1
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos zero_lt_one
  have hρ_sub_ρ₁ : ball (0 : ℂ) ρ ⊆ ball 0 ρ₁ := ball_subset_ball (min_le_left _ _)
  have hρ_sub_ρ₀ : ball (0 : ℂ) ρ ⊆ ball 0 ρ₀ := fun w hw => (hρ₁_sub (hρ_sub_ρ₁ hw)).1
  have hζ_lower : ∀ w ∈ ball 0 ρ, c₀ * ‖w‖ ≤ ‖ζ w‖ := fun w hw => by
    have htri := norm_sub_norm_le (fderiv ℝ ζ 0 w) (ζ w)
    rw [norm_sub_rev] at htri
    have hrem : ‖ζ w - fderiv ℝ ζ 0 w‖ ≤ c₀ * ‖w‖ := (hρ₁_sub (hρ_sub_ρ₁ hw)).2.1
    linarith [hrem, hL0_lower w]
  have hζ_upper : ∀ w ∈ ball 0 ρ, ‖ζ w‖ ≤ c₂ * ‖w‖ := fun w hw => by
    have hmv := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderivWithin_le
      ((hζ_sm.mono hρ_sub_ρ₀).differentiableOn (by simp))
      (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx]; exact (hρ₁_sub (hρ_sub_ρ₁ hx)).2.2.1)
      (mem_ball_self hρ_pos) hw
    simpa [hζ_zero] using hmv
  refine ⟨{
    j := j, ha := ha, hν₀ := hν₀, b := b, ρ := ρ, hρ_pos := hρ_pos, hρ_le := min_le_right _ _,
    c₁ := c₀, c₂ := c₂, hc₁_pos := hc₀_pos, hc₂_pos := by positivity, ζ := ζ,
    hφ_tgt := fun w hw => (hρ₀_sub (hρ_sub_ρ₀ hw)).1,
    hζ_sm := hζ_sm.mono hρ_sub_ρ₀, hζ_zero := hζ_zero,
    hζ_lower := hζ_lower, hζ_upper := hζ_upper,
    hζ_deriv := fun w hw => (hρ₁_sub (hρ_sub_ρ₁ hw)).2.2.1,
    hζ_lt_exp := fun w hw => (hρ₁_sub (hρ_sub_ρ₁ hw)).2.2.2,
    hpair := fun w hw => hpair_eq w (hρ_sub_ρ₀ hw),
    hreg := fun w hw => by
      by_contra hnot
      obtain ⟨l, hal, hql⟩ := (hreg_iff ((g.D.norm p).ν (Φ w))).1 hnot
      have hlj : j = l := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj j l hne)
          (by rw [ha]; exact (hρ₀_sub (hρ_sub_ρ₀ hw.1)).2.1)
          (by change (g.D.norm p).ν (Φ w) ∈ _; rw [hql, hal]
              exact ⟨0, ⟨by simp, by norm_num, by norm_num⟩, rfl⟩)
      subst hlj; exact hw.2 ((hρ₀_sub (hρ_sub_ρ₀ hw.1)).2.2 hql),
    hmid := fun w hw => by
      refine ⟨j, if b then (ζ w, 0) else (0, ζ w), ?_, (hpair_eq w (hρ_sub_ρ₀ hw.1)).symm⟩
      have hlt : ‖ζ w‖ < 1 :=
        ((hρ₁_sub (hρ_sub_ρ₁ hw.1)).2.2.2).trans (Real.exp_lt_one_iff.2 (by norm_num))
      cases b <;> simpa [ann, ha, ← Complex.norm_eq_abs] using hlt,
    hcyl := fun w hw => exists_cyl_lift hg hp ha b hc₀_pos (by positivity)
      (fun w' hw' => (hρ₀_sub (hρ_sub_ρ₀ hw')).1) hζ_lower
      (fun w' hw' => (hρ₁_sub (hρ_sub_ρ₁ hw')).2.2.1)
      (fun w' hw' => (hρ₁_sub (hρ_sub_ρ₁ hw')).2.2.2)
      (fun w' hw' => hpair_eq w' (hρ_sub_ρ₀ hw'))
      (fun _ _ => rfl) hw
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
