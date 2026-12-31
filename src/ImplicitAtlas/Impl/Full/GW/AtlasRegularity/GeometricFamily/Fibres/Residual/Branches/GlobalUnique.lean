import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.LocalIFT

/-!
# Global branch uniqueness and open disk-image neighborhoods

Proves that for sufficiently small `p ∈ g.D.Ω` and `‖ξ‖ < R`, any `q : g.D.C p` with
`q.val ∈ g.branch i` and `g.tube.exp (g.u p q) (S.fld p ξ q) ∈ (g.D.S.input.Dpt i).interior`
must lie in `g.c.pos p j '' Uz`, where `(j, z₀, Uz)` is the local IFT neighborhood around
the center intersection point `centerPt hg i`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open Set Topology Filter Metric AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- Every incidence divisor carrier in `g.D.S.input.Dpt i` is closed in `I.X`. -/
lemma isClosed_dpt_carrier {I : Context} (g : G I) (i : Fin I.r) :
    IsClosed (g.D.S.input.Dpt i).carrier := by
  letI : T2Space I.X := I.M.hausdorff
  exact ((FinFam I.data I.B (g.D.S.index.symm i).1).D.compact).isClosed

/-- For any open `Uz ⊆ disk 2`, the image `g.c.fromDisk j '' (g.D.Ω ×ˢ Uz)` is open in
`g.D.S.P.T`. -/
lemma isOpen_fromDisk_image {I : Context} {g : G I} (hg : g.Good)
    (j : Fin g.c.m) {Uz : Set PlaneCoord} (hUz : IsOpen Uz) (hUz2 : Uz ⊆ disk 2) :
    IsOpen (g.c.fromDisk j '' (g.D.Ω ×ˢ Uz)) := by
  have hca := hg.2.1.1 j
  have hopen_big : IsOpen (g.c.fromDisk j '' (g.D.Ω ×ˢ disk 2)) := hca.1
  have hlinv : LeftInvOn (g.c.coord j) (g.c.fromDisk j) (g.D.Ω ×ˢ disk 2) := hca.2.1
  have hcont_coord : ContinuousOn (g.c.coord j) (g.c.fromDisk j '' (g.D.Ω ×ˢ disk 2)) :=
    hca.2.2.2.continuousOn
  have heq : g.c.fromDisk j '' (g.D.Ω ×ˢ Uz) =
      (g.c.fromDisk j '' (g.D.Ω ×ˢ disk 2)) ∩ (g.c.coord j) ⁻¹' (g.D.Ω ×ˢ Uz) := by
    ext x
    constructor
    · rintro ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
      refine ⟨⟨⟨p, z⟩, ⟨hp, hUz2 hz⟩, rfl⟩, ?_⟩
      change g.c.coord j (g.c.fromDisk j (p, z)) ∈ g.D.Ω ×ˢ Uz
      rw [hlinv ⟨hp, hUz2 hz⟩]
      exact ⟨hp, hz⟩
    · rintro ⟨⟨⟨p, z⟩, ⟨hp, hz2⟩, rfl⟩, hmem⟩
      change g.c.coord j (g.c.fromDisk j (p, z)) ∈ g.D.Ω ×ˢ Uz at hmem
      rw [hlinv ⟨hp, hz2⟩] at hmem
      exact ⟨⟨p, z⟩, hmem, rfl⟩
  rw [heq]
  exact hcont_coord.isOpen_inter_preimage hopen_big ((hg_isOpen_Ω hg).prod hUz)

/-- Global uniqueness on `g.branch i`: for `p` near `0` and `‖ξ‖ < R`, any point `q : g.D.C p`
in `g.branch i` mapped into `(Dpt i).interior` must lie in `g.c.pos p j '' Uz`. -/
lemma global_branch_capture {I : Context} {g : G I} (S : FiberSpaces g)
    (hg : g.Good) (hS : S.Good) (i : Fin I.r)
    {j : Fin g.c.m} {z₀ : PlaneCoord} {Uz : Set PlaneCoord}
    (hpos₀ : g.c.pos 0 j z₀ = centerPt hg i)
    (hUz_open : IsOpen Uz) (hz₀_Uz : z₀ ∈ Uz) (hUz1 : Uz ⊆ disk 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ ξ : S.X p, ‖ξ‖ < R →
        ∀ q : g.D.C p, q.val ∈ g.branch i →
          g.tube.exp (g.u p q) (S.fld p ξ q) ∈ (g.D.S.input.Dpt i).interior →
          q ∈ g.c.pos p j '' Uz := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg_zero_mem_Ω hg
  obtain ⟨C, hC_pos, hSob_ev⟩ := hS.1
  by_contra hno
  push_neg at hno
  -- Build a contradicting sequence `(p_n, ξ_n, q_n)` with `p_n → 0`, `‖ξ_n‖ → 0`, and
  -- `SobolevBound` + `p_n ∈ g.D.Ω` holding for all `n`.
  have hgood_p : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω ∧
      ∀ ξ : S.X p, ∀ k : Fin g.c.m, ∀ z ∈ disk 1, ∀ l : ℕ, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) k) z‖ ≤ C * ‖ξ‖ := by
    filter_upwards [(hg_isOpen_Ω hg).mem_nhds h0Ω, hSob_ev] with p hp hsp
    exact ⟨hp, fun ξ k z hz l hl => (hsp ξ).2.1 k z hz l hl⟩
  obtain ⟨δ₀, hδ₀, hball_good⟩ := Metric.eventually_nhds_iff_ball.mp hgood_p
  have hseq : ∀ n : ℕ, ∃ (p : g.D.P) (ξ : S.X p) (q : g.D.C p),
      p ∈ Metric.ball (0 : g.D.P) (min δ₀ (1 / ((n : ℝ) + 1))) ∧
      ‖ξ‖ < 1 / ((n : ℝ) + 1) ∧
      q.val ∈ g.branch i ∧
      g.tube.exp (g.u p q) (S.fld p ξ q) ∈ (g.D.S.input.Dpt i).interior ∧
      q ∉ g.c.pos p j '' Uz := by
    intro n
    have hrn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hfreq := hno (1 / ((n : ℝ) + 1)) hrn
    rw [Filter.not_eventually, Filter.frequently_iff] at hfreq
    obtain ⟨p, hp_ball, hnot⟩ := hfreq (Metric.ball_mem_nhds 0 (lt_min hδ₀ hrn))
    push_neg at hnot
    obtain ⟨ξ, hξ, q, hq_br, hq_int, hq_not⟩ := hnot
    exact ⟨p, ξ, q, hp_ball, hξ, hq_br, hq_int, hq_not⟩
  choose p ξ q hp_ball hξ hq_br hq_int hq_not using hseq
  have hp_Ω : ∀ n, p n ∈ g.D.Ω := fun n =>
    (hball_good (p n) (Metric.ball_subset_ball (min_le_left _ _) (hp_ball n))).1
  have hp_sob : ∀ n, ∀ k : Fin g.c.m, ∀ z ∈ disk 1,
      ‖g.coreField (p n) (S.fld (p n) (ξ n)) k z‖ ≤ C * ‖ξ n‖ := by
    intro n k z hz
    have h0 := (hball_good (p n) (Metric.ball_subset_ball (min_le_left _ _) (hp_ball n))).2
      (ξ n) k z hz 0 (by have := hg_k_ge_six hg; omega)
    simpa [norm_iteratedFDeriv_zero] using h0
  -- Each `q n` lies in `g.c.core (p n) ⊆ g.c.disks (p n) 1`, hence in some core disk `k n`.
  have hdisk : ∀ n, ∃ (k : Fin g.c.m) (z : PlaneCoord), z ∈ disk 1 ∧ q n = g.c.pos (p n) k z := by
    intro n
    have hcore := ((hg.2.2.2.2.2.2 (p n) (hp_Ω n)).1 i (q n) (subset_closure (hq_br n))).1
    rcases core_subset_disks_one hg (hp_Ω n) hcore with ⟨k, z, hz, hqz⟩
    exact ⟨k, z, hz, hqz.symm⟩
  choose k z hz hqz using hdisk
  -- Pigeonhole on the finite type `Fin g.c.m`: some `k₀` occurs infinitely often.
  have hfreq_k : ∃ k₀ : Fin g.c.m, ∃ᶠ n in atTop, k n = k₀ := by
    by_contra hnone
    push_neg at hnone
    have hev : ∀ k₀ : Fin g.c.m, ∀ᶠ n in atTop, k n ≠ k₀ := fun k₀ => by
      simpa [Filter.not_frequently] using hnone k₀
    have hall : ∀ᶠ n in atTop, ∀ k₀ : Fin g.c.m, k n ≠ k₀ := Filter.eventually_all.mpr hev
    obtain ⟨n, hn⟩ := hall.exists
    exact hn (k n) rfl
  obtain ⟨k₀, hk₀_freq⟩ := hfreq_k
  obtain ⟨φ, hφ_mono, hφ_k⟩ := Filter.extraction_of_frequently_atTop hk₀_freq
  -- Extract a convergent subsequence of `z (φ n)` in the compact `closedBall 0 1`.
  have hz_cb : ∀ n, z (φ n) ∈ closedBall (0 : PlaneCoord) 1 := fun n =>
    Metric.ball_subset_closedBall (hz (φ n))
  obtain ⟨zstar, hzstar_cb, ψ, hψ_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : PlaneCoord) 1).tendsto_subseq hz_cb
  let idx : ℕ → ℕ := fun n => φ (ψ n)
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  have hidx_top : Tendsto idx atTop atTop := hidx_mono.tendsto_atTop
  have hp_lim : Tendsto (fun n => p (idx n)) atTop (𝓝 (0 : g.D.P)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (p (idx n)) 0 < 1 / ((idx n : ℝ) + 1) :=
      (Metric.mem_ball.mp (hp_ball (idx n))).trans_le (min_le_right _ _)
    have h2 : (N : ℝ) + 1 ≤ (idx n : ℝ) + 1 := by
      have : N ≤ idx n := hn.trans (hidx_mono.id_le n)
      exact_mod_cast Nat.succ_le_succ this
    exact h1.trans_le ((one_div_le_one_div_of_le (by positivity) h2).trans hN.le)
  have hzstar2 : zstar ∈ disk 2 := by
    have hle : ‖zstar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzstar_cb
    have hlt : ‖zstar‖ < 2 := by linarith
    simpa [disk, Metric.mem_ball, dist_zero_right] using hlt
  -- Consequence A: `(g.c.pos 0 k₀ zstar).val ∈ closure (g.branch i)`.
  have hfrom_cont : ContinuousAt (g.c.fromDisk k₀) (0, zstar) :=
    (hg.2.1.1 k₀).2.2.1.continuousOn.continuousAt
      (((hg_isOpen_Ω hg).prod isOpen_ball).mem_nhds ⟨h0Ω, hzstar2⟩)
  have hq_lim : Tendsto (fun n => (q (idx n)).val) atTop (𝓝 (g.c.pos 0 k₀ zstar).val) := by
    have h1 : Tendsto (fun n => g.c.fromDisk k₀ (p (idx n), z (idx n))) atTop
        (𝓝 (g.c.fromDisk k₀ (0, zstar))) := hfrom_cont.tendsto.comp (hp_lim.prod_mk_nhds hz_lim)
    refine h1.congr fun n => ?_
    change (g.c.pos (p (idx n)) k₀ (z (idx n))).val = (q (idx n)).val
    rw [hqz (idx n), hφ_k (ψ n)]
  have hcl_br : (g.c.pos 0 k₀ zstar).val ∈ closure (g.branch i) :=
    mem_closure_of_tendsto hq_lim (Eventually.of_forall fun n => hq_br (idx n))
  -- Consequence B: `g.u 0 (g.c.pos 0 k₀ zstar) ∈ (g.D.S.input.Dpt i).carrier`.
  let w_seq : ℕ → I.R := fun n =>
    g.coreField (p (idx n)) (S.fld (p (idx n)) (ξ (idx n))) k₀ (z (idx n))
  have hw_lim : Tendsto w_seq atTop (𝓝 (0 : I.R)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => C * (1 / ((idx n : ℝ) + 1)))
      (fun n => norm_nonneg _) (fun n => ?_) ?_
    · exact (hp_sob (idx n) k₀ (z (idx n)) (hz (idx n))).trans
        (mul_le_mul_of_nonneg_left (hξ (idx n)).le hC_pos.le)
    · have h1 : Tendsto (fun n : ℕ => 1 / ((idx n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_top
      simpa using h1.const_mul C
  let F_exp : PlaneCoord × I.R → I.X := fun t =>
    g.tube.exp (g.u 0 (g.c.pos 0 k₀ t.1)) ((g.frame k₀ t.1).symm t.2)
  have hF_cont : ContinuousAt F_exp (zstar, 0) := by
    have hψ_cont : ContinuousAt
        (fun t : PlaneCoord × I.R =>
          (⟨g.u 0 (g.c.pos 0 k₀ t.1), (g.frame k₀ t.1).symm t.2⟩ : I.TX)) (zstar, 0) :=
      (hg.2.2.2.2.1.2.1 k₀).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hzstar2, trivial⟩)
    have hexp_cont : ContinuousAt (fun t : I.TX => g.tube.exp t.1 t.2)
        ⟨g.u 0 (g.c.pos 0 k₀ zstar), (g.frame k₀ zstar).symm 0⟩ := by
      simpa using hg.2.2.2.1.2.2.1.continuousOn.continuousAt
        (hg.2.2.2.1.1.mem_nhds (hg.2.2.2.1.2.2.2.2.2.1 (g.u 0 (g.c.pos 0 k₀ zstar))).1)
    exact ContinuousAt.comp (g := fun t : I.TX => g.tube.exp t.1 t.2)
      (f := fun t : PlaneCoord × I.R =>
        (⟨g.u 0 (g.c.pos 0 k₀ t.1), (g.frame k₀ t.1).symm t.2⟩ : I.TX))
      hexp_cont hψ_cont
  have hexp_lim : Tendsto
      (fun n => g.tube.exp (g.u (p (idx n)) (q (idx n))) (S.fld (p (idx n)) (ξ (idx n)) (q (idx n))))
      atTop (𝓝 (g.u 0 (g.c.pos 0 k₀ zstar))) := by
    have h1 : Tendsto (fun n => F_exp (z (idx n), w_seq n)) atTop (𝓝 (F_exp (zstar, 0))) :=
      hF_cont.tendsto.comp (hz_lim.prod_mk_nhds hw_lim)
    have hF0 : F_exp (zstar, 0) = g.u 0 (g.c.pos 0 k₀ zstar) := by
      simp [F_exp, (hg.2.2.2.1.2.2.2.2.2.1 _).2.1]
    rw [hF0] at h1
    refine h1.congr fun n => ?_
    have hz2 : z (idx n) ∈ disk 2 := Metric.ball_subset_ball (by norm_num) (hz (idx n))
    have hu_eq : g.u (p (idx n)) (g.c.pos (p (idx n)) k₀ (z (idx n))) =
        g.u 0 (g.c.pos 0 k₀ (z (idx n))) :=
      (hg.2.2.2.2.1.2.2 (p (idx n)) (hp_Ω (idx n))).2.1 k₀ (z (idx n)) hz2
    have hq_eq : q (idx n) = g.c.pos (p (idx n)) k₀ (z (idx n)) := by
      rw [hqz (idx n), hφ_k (ψ n)]
    have hv_eq : (g.frame k₀ (z (idx n))).symm (w_seq n) =
        S.fld (p (idx n)) (ξ (idx n)) (q (idx n)) := by
      simp [w_seq, G.coreField, hq_eq]
    simp [F_exp, hq_eq, hu_eq, hv_eq]
  have hu_car : g.u 0 (g.c.pos 0 k₀ zstar) ∈ (g.D.S.input.Dpt i).carrier :=
    (isClosed_dpt_carrier g i).mem_of_tendsto hexp_lim
      (Eventually.of_forall fun n => (hq_int (idx n)).1)
  -- Consequence C: `g.c.pos 0 k₀ zstar = g.c.pos 0 j z₀` by `g.Labels.1 i`.
  have hpos_eq : g.c.pos 0 k₀ zstar = g.c.pos 0 j z₀ := by
    rw [hpos₀]
    let q_s : g.D.S.P.F.fibre g.D.S.s :=
      ⟨(g.c.pos 0 k₀ zstar).val, hg_base_zero hg ▸ (g.c.pos 0 k₀ zstar).property⟩
    have hmap_eq : g.D.S.center.map q_s = g.u 0 (g.c.pos 0 k₀ zstar) :=
      (hg.2.2.2.2.1.1 q_s (g.c.pos 0 k₀ zstar) rfl).symm
    have hqs_eq : q_s = g.D.S.center.pts i :=
      (hg.2.2.2.2.2.1 i).2.2 q_s hcl_br (hmap_eq ▸ hu_car)
    exact Subtype.ext (show q_s.val = (g.D.S.center.pts i).val from congrArg Subtype.val hqs_eq)
  -- Contradiction: `g.c.fromDisk j '' (g.D.Ω ×ˢ Uz)` is an open neighborhood of `(g.c.pos 0 j z₀).val`.
  have hUz2 : Uz ⊆ disk 2 := hUz1.trans (Metric.ball_subset_ball (by norm_num))
  have hopen_img := isOpen_fromDisk_image hg j hUz_open hUz2
  have hmem_img : (g.c.pos 0 k₀ zstar).val ∈ g.c.fromDisk j '' (g.D.Ω ×ˢ Uz) := by
    rw [hpos_eq]
    exact ⟨(0, z₀), ⟨h0Ω, hz₀_Uz⟩, rfl⟩
  have hev_img := hq_lim.eventually (hopen_img.mem_nhds hmem_img)
  obtain ⟨n, ⟨p', z'⟩, ⟨hp'Ω, hz'Uz⟩, hval_eq⟩ := hev_img.exists
  change (g.c.pos p' j z').val = (q (idx n)).val at hval_eq
  have hbase_eq : g.D.base p' = g.D.base (p (idx n)) := by
    have h1 := (g.c.pos p' j z').property
    have h2 := (q (idx n)).property
    change g.D.S.P.F.proj (g.c.pos p' j z').val = g.D.base p' at h1
    change g.D.S.P.F.proj (q (idx n)).val = g.D.base (p (idx n)) at h2
    rw [← h1, hval_eq, h2]
  have hp_eq : p' = p (idx n) := by
    have hlinv := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    calc p' = g.D.inv (g.D.base p') := (hlinv hp'Ω).symm
      _ = g.D.inv (g.D.base (p (idx n))) := congrArg g.D.inv hbase_eq
      _ = p (idx n) := hlinv (hp_Ω (idx n))
  have hq_in : q (idx n) ∈ g.c.pos (p (idx n)) j '' Uz := by
    refine ⟨z', hz'Uz, Subtype.ext ?_⟩
    subst hp_eq
    exact hval_eq
  exact hq_not (idx n) hq_in

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
end
