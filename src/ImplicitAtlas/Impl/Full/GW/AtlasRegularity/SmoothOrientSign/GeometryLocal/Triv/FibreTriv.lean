import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.Tubular
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

/-!
# Local `C¹` fibre trivialization near a smooth fibre of a Hausdorff curve patch

Given a holomorphic `CurvePatch g k` with `T2Space Q.T` and a smooth central fibre `b₀`
(`(Q.obj b₀).val.curve.nodes = ∅`), constructs an open base neighborhood `U_B ∋ b₀`, an open
total-space neighborhood `W_T ⊇ Q.F.proj ⁻¹' U_B`, and a `C¹` retraction
`π_N : Q.T → (Q.obj b₀).val.curve.N` on `W_T` that agrees with the normalization inverse on
`Q.F.fibre b₀` and restricts to a bijection on `Q.F.fibre b` for every `b ∈ U_B`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

private lemma isManifold_real_of_complex' {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] :
    IsManifold 𝓘(ℝ, E) ∞ M := by
  haveI : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, E)) he he'
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using h.1
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using
        (h1.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
    · have h2 : ContDiffOn ℂ ω (e.symm.trans e').symm (e.symm.trans e').target := by
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using h.2
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using
        (h2.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  exact {}

private lemma contMDiffOn_real_of_hol {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω f s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s := by
  intro x hx
  have h1 := (contMDiffAt_iff.mp (hf.contMDiffAt (hs.mem_nhds hx)))
  have h2 : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x f) (extChartAt 𝓘(ℂ, E) x x) := by
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h1.2
  have h3 : ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f) (extChartAt 𝓘(ℝ, E) x x) :=
    (h2.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  refine (contMDiffAt_iff.mpr ⟨h1.1, ?_⟩).contMDiffWithinAt
  simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h3

private lemma smooth_of_no_nodes {g k : ℕ} (Q : CurvePatch g k) (b₀ : Q.B)
    (hnodes : (Q.obj b₀).val.curve.nodes = ∅) (p : Q.T) (hp : Q.F.proj p = b₀) :
    p ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) := by
  by_contra hnot
  obtain ⟨z, w, hne, hzw⟩ := (Q.geom.norm b₀).two_lifts ⟨p, hp⟩ hnot
  let z' := (Q.norm b₀).symm z
  let w' := (Q.norm b₀).symm w
  have hne' : z' ≠ w' := fun h => hne ((Q.norm b₀).symm.injective h)
  have hνz : Q.realise b₀ ((Q.obj b₀).val.curve.ν z') = ⟨p, hp⟩ := by
    rw [Q.descent b₀ z', (Q.norm b₀).apply_symm_apply z]
    exact (hzw z).2 (Or.inl rfl)
  have hνw : Q.realise b₀ ((Q.obj b₀).val.curve.ν w') = ⟨p, hp⟩ := by
    rw [Q.descent b₀ w', (Q.norm b₀).apply_symm_apply w]
    exact (hzw w).2 (Or.inr rfl)
  have hνeq : (Q.obj b₀).val.curve.ν z' = (Q.obj b₀).val.curve.ν w' :=
    (Q.realise b₀).injective (hνz.trans hνw.symm)
  have hmem : (Q.obj b₀).val.curve.ν z' ∈ (Q.obj b₀).val.curve.nodes :=
    ⟨z', w', hne', rfl, hνeq.symm⟩
  rw [hnodes] at hmem
  exact hmem

private lemma exists_bump_supported_in {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ f : SmoothBumpFunction 𝓘(ℝ, E) p, tsupport f ⊆ U := by
  let φ := chartAt E p
  have hUp : IsOpen (φ.source ∩ U) := φ.open_source.inter hU
  have hpU : p ∈ φ.source ∩ U := ⟨mem_chart_source E p, hp⟩
  have hImg_open : IsOpen (φ '' (φ.source ∩ U)) :=
    φ.isOpen_image_of_subset_source hUp inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hImg_open (φ p) (mem_image_of_mem φ hpU)
  have hcb_sub : Metric.closedBall (φ p) (r / 2) ⊆ φ '' (φ.source ∩ U) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcb_tgt : Metric.closedBall (φ p) (r / 2) ⊆ φ.target := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := hcb_sub hz
    exact φ.map_source hq.1
  let f : SmoothBumpFunction 𝓘(ℝ, E) p :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith
      closedBall_subset := by
        simpa [extChartAt, φ, modelWithCornersSelf_coe, range_id] using hcb_tgt }
  refine ⟨f, ?_⟩
  let K : Set M := φ.symm '' Metric.closedBall (φ p) (r / 2)
  have hK_sub : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hcb_sub hz
    rw [φ.left_inv hq.1]
    exact hq.2
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (φ p) (r / 2)).image_of_continuousOn
      (φ.continuousOn_symm.mono hcb_tgt)
  have hsupp_sub : Function.support f ⊆ K := fun q hq => by
    have hqs : q ∈ φ.source := f.support_subset_source hq
    have hmem : φ q ∈ Metric.ball (φ p) (r / 2) := by
      have hq' := f.support_eq_inter_preimage ▸ hq
      simpa [extChartAt, φ, f] using hq'.2
    exact ⟨φ q, Metric.ball_subset_closedBall hmem, φ.left_inv hqs⟩
  exact (closure_minimal hsupp_sub hK_comp.isClosed).trans hK_sub

set_option maxHeartbeats 2400000 in
/-- Local `C¹` fibre trivialization near a smooth fibre `b₀` of a Hausdorff `CurvePatch`. -/
theorem exists_fibre_triv {g k : ℕ} (Q : CurvePatch g k) [T2Space Q.T]
    (hQ : CurvePatchHolomorphic Q) (b₀ : Q.B)
    (hnodes : (Q.obj b₀).val.curve.nodes = ∅) :
    ∃ (U_B : Set Q.B) (W_T : Set Q.T) (π_N : Q.T → (Q.obj b₀).val.curve.N),
      IsOpen U_B ∧ b₀ ∈ U_B ∧
      IsOpen W_T ∧ (∀ b ∈ U_B, ∀ q : Q.T, Q.F.proj q = b → q ∈ W_T) ∧
      ContMDiffOn 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) 1 π_N W_T ∧
      (∀ c : (Q.obj b₀).val.curve.C,
        (Q.obj b₀).val.curve.ν (π_N (Q.realise b₀ c).val) = c) ∧
      (∀ b ∈ U_B, Function.Bijective (fun q : Q.F.fibre b => π_N q.val)) := by
  classical
  let N := (Q.obj b₀).val.curve.N
  let C := (Q.obj b₀).val.curve.C
  haveI : IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := isManifold_real_of_complex'
  haveI : IsManifold 𝓘(ℝ, BaseModel g k) ∞ Q.B := isManifold_real_of_complex'
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ N := isManifold_real_of_complex
  have hν_inj : Function.Injective (Q.obj b₀).val.curve.ν := fun a b h => by
    by_contra hne
    have hmem : (Q.obj b₀).val.curve.ν a ∈ (Q.obj b₀).val.curve.nodes :=
      ⟨a, b, hne, rfl, h.symm⟩
    rw [hnodes] at hmem
    exact hmem
  let eν : N ≃ C :=
    Equiv.ofBijective (Q.obj b₀).val.curve.ν ⟨hν_inj, (Q.obj b₀).val.curve.ν_surjective⟩
  have hinv_cont : Continuous eν.symm := by
    refine (Q.obj b₀).val.curve.isQuotientMap.continuous_iff.2 ?_
    have he : eν.symm ∘ (Q.obj b₀).val.curve.ν = id := funext eν.symm_apply_apply
    rw [he]
    exact continuous_id
  haveI : ConnectedSpace C := (Q.obj b₀).val.curve.connected
  haveI : ConnectedSpace N := eν.symm.surjective.connectedSpace hinv_cont
  haveI : Nonempty N := inferInstance
  -- Step 1: Tubular retraction of N in Euclidean space.
  obtain ⟨K_dim, ι, V_euc, R_ret, hι_smooth, hV_open, hι_mem, hR_c1, hR_left⟩ :=
    exists_tubular_retraction (N := N)
  let E := EuclideanSpace ℝ (Fin K_dim)
  -- Step 2: Local holomorphic retractions at every point of the central fibre.
  have hloc_ret : ∀ p : Q.F.fibre b₀,
      ∃ (W : Set Q.T) (r : Q.T → N),
        IsOpen W ∧ p.val ∈ W ∧
        ContMDiffOn 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) ∞ r W ∧
        ∀ z : N, (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val ∈ W →
          r (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val = z := by
    intro p
    have hsm : p.val ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) :=
      smooth_of_no_nodes Q b₀ hnodes p.val p.property
    obtain ⟨triv⟩ := exists_localFibreTriv Q b₀ p.val p.property hsm
    obtain ⟨ψ, hψ_val, hψ_hol, _⟩ := triv.lift_norm_hol hQ triv.b₀_mem
    let r : Q.T → N := fun q => (Q.norm b₀).symm (ψ (triv.coord q))
    have hnorm_symm_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Q.norm b₀).symm :=
      (Q.norm b₀).symm.contMDiff
    have hr_hol : ContMDiffOn 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, ℂ) ω r triv.W_T := fun q hq => by
      have hc : ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, ℂ) ω triv.coord q :=
        triv.coord_hol.contMDiffAt (triv.W_T_open.mem_nhds hq)
      have hψa : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ (triv.coord q) :=
        hψ_hol.contMDiffAt (Metric.isOpen_ball.mem_nhds (triv.W_T_coord q hq))
      exact ((hnorm_symm_hol.contMDiffAt).comp q (hψa.comp q hc)).contMDiffWithinAt
    refine ⟨triv.W_T, r, triv.W_T_open, triv.p_mem,
      contMDiffOn_real_of_hol triv.W_T_open hr_hol, ?_⟩
    intro z hzW
    let q := (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val
    have hq_proj : Q.F.proj q = b₀ := (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).property
    have hcoord_mem : triv.coord q ∈ Metric.ball (0 : ℂ) triv.R := triv.W_T_coord q hzW
    have h1 : ((Q.geom.norm b₀).ν (ψ (triv.coord q))).val = q := by
      have hΦ := triv.Φ_coord q hzW
      rw [hq_proj] at hΦ
      exact (hψ_val (triv.coord q) hcoord_mem).trans hΦ
    have h2 : ((Q.geom.norm b₀).ν (Q.norm b₀ z)).val = q := by
      exact congrArg Subtype.val (Q.descent b₀ z).symm
    have hν_eq : (Q.geom.norm b₀).ν (ψ (triv.coord q)) = (Q.geom.norm b₀).ν (Q.norm b₀ z) :=
      Subtype.ext (h1.trans h2.symm)
    have hsm_q : q ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) :=
      smooth_of_no_nodes Q b₀ hnodes q hq_proj
    have hψ_eq : ψ (triv.coord q) = Q.norm b₀ z :=
      (Q.geom.norm b₀).unique_lift _ _ (h1.symm ▸ hsm_q) hν_eq
    change (Q.norm b₀).symm (ψ (triv.coord q)) = z
    rw [hψ_eq, (Q.norm b₀).symm_apply_apply z]
  choose W_loc r_loc hW_open hp_W hr_smooth hr_central using hloc_ret
  -- Step 3: Finite partition of unity on Q.F.fibre b₀ and gluing into E.
  have hbump : ∀ p : Q.F.fibre b₀,
      ∃ b : SmoothBumpFunction 𝓘(ℝ, TotalModel g k) p.val, tsupport b ⊆ W_loc p :=
    fun p => exists_bump_supported_in p.val (hW_open p) (hp_W p)
  choose bump hbump_supp using hbump
  have hfib_comp : IsCompact (Q.F.fibre b₀) := Q.proper {b₀} isCompact_singleton
  have hpos_open : ∀ p : Q.F.fibre b₀, IsOpen {q : Q.T | 0 < bump p q} :=
    fun p => isOpen_lt continuous_const (bump p).continuous
  have hfib_cov : Q.F.fibre b₀ ⊆ ⋃ p : Q.F.fibre b₀, {q : Q.T | 0 < bump p q} := fun q hq => by
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    change 0 < bump ⟨q, hq⟩ q
    have h1 : bump ⟨q, hq⟩ q = 1 := (bump ⟨q, hq⟩).eventuallyEq_one.self_of_nhds
    rw [h1]
    exact zero_lt_one
  obtain ⟨s, hs⟩ := hfib_comp.elim_finite_subcover (fun p : Q.F.fibre b₀ => {q : Q.T | 0 < bump p q})
    hpos_open hfib_cov
  let S_sum : Q.T → ℝ := fun q => ∑ p ∈ s, bump p q
  have hS_smooth : ContMDiff 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℝ) ∞ S_sum :=
    ContMDiff.sum fun p _ => (bump p).contMDiff
  let W_pos : Set Q.T := {q : Q.T | 0 < S_sum q}
  have hW_pos_open : IsOpen W_pos := isOpen_lt continuous_const hS_smooth.continuous
  have hfib_sub_pos : Q.F.fibre b₀ ⊆ W_pos := fun q hq => by
    obtain ⟨p, hp_s, hp_pos⟩ := mem_iUnion₂.mp (hs hq)
    exact Finset.sum_pos' (fun p' _ => (bump p').nonneg) ⟨p, hp_s, hp_pos⟩
  have hterm_smooth : ∀ p : Q.F.fibre b₀,
      ContMDiff 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, E) ∞ (fun q => bump p q • ι (r_loc p q)) := fun p q => by
    by_cases hq : q ∈ tsupport (bump p)
    · have hqW : q ∈ W_loc p := hbump_supp p hq
      exact (bump p).contMDiff.contMDiffAt.smul
        ((hι_smooth.contMDiffAt).comp q ((hr_smooth p).contMDiffAt ((hW_open p).mem_nhds hqW)))
    · have hev : (fun q' => bump p q' • ι (r_loc p q')) =ᶠ[𝓝 q] fun _ => (0 : E) := by
        filter_upwards [(isClosed_tsupport (bump p)).isOpen_compl.mem_nhds hq] with q' hq'
        have h0 : bump p q' = 0 := by
          by_contra hne
          exact hq' (subset_tsupport _ hne)
        simp [h0]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let f : Q.T → E := fun q => (S_sum q)⁻¹ • ∑ p ∈ s, bump p q • ι (r_loc p q)
  have hf_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, E) ∞ f W_pos := fun q hq => by
    have hinv : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℝ) ∞ (fun q' => (S_sum q')⁻¹) q :=
      ((contDiffAt_id (x := S_sum q)).inv (ne_of_gt (show 0 < S_sum q from hq))).contMDiffAt.comp q
        hS_smooth.contMDiffAt
    have hsum : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, E) ∞
        (fun q' => ∑ p ∈ s, bump p q' • ι (r_loc p q')) q :=
      (ContMDiff.sum fun p _ => hterm_smooth p).contMDiffAt
    exact (hinv.smul hsum).contMDiffWithinAt
  have hf_central : ∀ z : N, f (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val = ι z := fun z => by
    let q := (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val
    have hq_fib : q ∈ Q.F.fibre b₀ := (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).property
    have hS_pos : 0 < S_sum q := hfib_sub_pos hq_fib
    have hsum_eq : ∑ p ∈ s, bump p q • ι (r_loc p q) = S_sum q • ι z := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb0 : bump p q = 0
      · simp [hb0]
      · have hqW : q ∈ W_loc p := hbump_supp p (subset_tsupport _ hb0)
        rw [hr_central p z hqW]
    show (S_sum q)⁻¹ • ∑ p ∈ s, bump p q • ι (r_loc p q) = ι z
    rw [hsum_eq, inv_smul_smul₀ (ne_of_gt hS_pos)]
  -- Step 4: Compose with tubular retraction R_ret.
  let W₁ : Set Q.T := W_pos ∩ f ⁻¹' V_euc
  have hW₁_open : IsOpen W₁ :=
    hf_smooth.continuousOn.isOpen_inter_preimage hW_pos_open hV_open
  have hfib_sub_W₁ : Q.F.fibre b₀ ⊆ W₁ := fun q hq => by
    obtain ⟨c, hc⟩ := (Q.realise b₀).surjective ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := (Q.obj b₀).val.curve.ν_surjective c
    have hqeq : q = (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val := congrArg Subtype.val hc.symm
    refine ⟨hfib_sub_pos hq, ?_⟩
    show f q ∈ V_euc
    rw [hqeq, hf_central z]
    exact hι_mem z
  let π_N : Q.T → N := fun q => R_ret (f q)
  have hπ_c1 : ContMDiffOn 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) 1 π_N W₁ := fun q hq => by
    have hf1 : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, E) 1 f q :=
      (hf_smooth.contMDiffAt (hW_pos_open.mem_nhds hq.1)).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hR1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 R_ret (f q) :=
      hR_c1.contMDiffAt (hV_open.mem_nhds hq.2)
    exact (hR1.comp q hf1).contMDiffWithinAt
  have hπ_central_N : ∀ z : N, π_N (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val = z := fun z => by
    simp only [π_N, hf_central z, hR_left z]
  have hπ_central_C : ∀ c : C, (Q.obj b₀).val.curve.ν (π_N (Q.realise b₀ c).val) = c := fun c => by
    obtain ⟨z, rfl⟩ := (Q.obj b₀).val.curve.ν_surjective c
    rw [hπ_central_N z]
  -- Step 5: H(q) = (Q.F.proj q, π_N q) is a local homeomorphism at every p ∈ Q.F.fibre b₀.
  let H : Q.T → Q.B × N := fun q => (Q.F.proj q, π_N q)
  have hH_loc : ∀ p ∈ Q.F.fibre b₀,
      ∃ V : Set Q.T, IsOpen V ∧ p ∈ V ∧ V ⊆ W₁ ∧ Set.InjOn H V ∧ IsOpen (H '' V) := by
    intro p hp
    let φT := chartAt (TotalModel g k) p
    let φB := chartAt (BaseModel g k) b₀
    let φN := chartAt ℂ (π_N p)
    let x₀ : TotalModel g k := φT p
    let y₀ : BaseModel g k × ℂ := (φB b₀, φN (π_N p))
    let Ψ : TotalModel g k → BaseModel g k × ℂ :=
      fun x => (φB (Q.F.proj (φT.symm x)), φN (π_N (φT.symm x)))
    have hpW₁ : p ∈ W₁ := hfib_sub_W₁ hp
    have hproj_c1 : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) 1 Q.F.proj p :=
      (Q.geom.projection.contMDiffAt).of_le (by simp)
    have hπ_c1_p : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) 1 π_N p :=
      hπ_c1.contMDiffAt (hW₁_open.mem_nhds hpW₁)
    have hφT_symm_c1 : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, TotalModel g k) 1 φT.symm x₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, TotalModel g k)) (x := p)).contMDiffAt
        (φT.open_target.mem_nhds (mem_chart_target _ p))
    have hφT_symm_x₀ : φT.symm x₀ = p := φT.left_inv (mem_chart_source _ p)
    have hΨ1_c1 : ContDiffAt ℝ 1 (fun x => φB (Q.F.proj (φT.symm x))) x₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, BaseModel g k) 1 φB (Q.F.proj (φT.symm x₀)) := by
        rw [hφT_symm_x₀, hp]
        exact (contMDiffOn_chart (I := 𝓘(ℝ, BaseModel g k)) (x := b₀)).contMDiffAt
          (φB.open_source.mem_nhds (mem_chart_source _ b₀))
      have h2 : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) 1 Q.F.proj (φT.symm x₀) := by
        rw [hφT_symm_x₀]; exact hproj_c1
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp x₀ (h2.comp x₀ hφT_symm_c1))
    have hΨ2_c1 : ContDiffAt ℝ 1 (fun x => φN (π_N (φT.symm x))) x₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φN (π_N (φT.symm x₀)) := by
        rw [hφT_symm_x₀]
        exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := π_N p)).contMDiffAt
          (φN.open_source.mem_nhds (mem_chart_source _ (π_N p)))
      have h2 : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) 1 π_N (φT.symm x₀) := by
        rw [hφT_symm_x₀]; exact hπ_c1_p
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp x₀ (h2.comp x₀ hφT_symm_c1))
    have hΨ_c1 : ContDiffAt ℝ 1 Ψ x₀ := hΨ1_c1.prod hΨ2_c1
    -- Identify fderiv ℝ Ψ x₀ with (mfderiv Q.F.proj p, mfderiv π_N p) and show injectivity.
    have hΨ_inj : Function.Injective (fderiv ℝ Ψ x₀) := by
      intro v₁ v₂ hv
      have hsub : fderiv ℝ Ψ x₀ (v₁ - v₂) = 0 := by
        rw [map_sub, hv, sub_self]
      suffices hzero : ∀ v : TotalModel g k, fderiv ℝ Ψ x₀ v = 0 → v = 0 by
        exact sub_eq_zero.mp (hzero (v₁ - v₂) hsub)
      intro v hv0
      have hv1 : fderiv ℝ (fun x => φB (Q.F.proj (φT.symm x))) x₀ v = 0 := by
        have h := congrArg Prod.fst hv0
        have hf1 : DifferentiableAt ℝ (fun x => φB (Q.F.proj (φT.symm x))) x₀ :=
          hΨ1_c1.differentiableAt le_rfl
        have hf2 : DifferentiableAt ℝ (fun x => φN (π_N (φT.symm x))) x₀ :=
          hΨ2_c1.differentiableAt le_rfl
        have hfd := (hf1.hasFDerivAt.prod hf2.hasFDerivAt).fderiv
        rw [hfd] at h
        simpa using h
      have hv2 : fderiv ℝ (fun x => φN (π_N (φT.symm x))) x₀ v = 0 := by
        have h := congrArg Prod.snd hv0
        have hf1 : DifferentiableAt ℝ (fun x => φB (Q.F.proj (φT.symm x))) x₀ :=
          hΨ1_c1.differentiableAt le_rfl
        have hf2 : DifferentiableAt ℝ (fun x => φN (π_N (φT.symm x))) x₀ :=
          hΨ2_c1.differentiableAt le_rfl
        have hfd := (hf1.hasFDerivAt.prod hf2.hasFDerivAt).fderiv
        rw [hfd] at h
        simpa using h
      -- v is in Q.F.vertical at p.
      have hvert : (show TangentSpace 𝓘(ℝ, TotalModel g k) p from v) ∈
          Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) p := by
        change mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj p v = 0
        have hm := (hproj_c1.mdifferentiableAt le_rfl).mfderiv
        rw [hm]
        have hbp : Q.F.proj p = b₀ := hp
        simp only [writtenInExtChartAt, extChartAt, φT, φB, x₀, Function.comp_def,
          modelWithCornersSelf_coe, range_id, fderivWithin_univ, hbp] at hv1 ⊢
        exact hv1
      -- Lift p to normalization and apply spans.
      obtain ⟨w₀, hw₀⟩ := (Q.geom.norm b₀).onto ⟨p, hp⟩
      have hw₀_val : ((Q.geom.norm b₀).ν w₀).val = p := congrArg Subtype.val hw₀
      have hsm_p : p ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) :=
        smooth_of_no_nodes Q b₀ hnodes p hp
      have hvert_w : (show TangentSpace 𝓘(ℝ, TotalModel g k) ((Q.geom.norm b₀).ν w₀).val from v) ∈
          Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ((Q.geom.norm b₀).ν w₀).val := by
        rw [hw₀_val]; exact hvert
      obtain ⟨u, hu⟩ := (Q.geom.norm b₀).spans w₀ (hw₀_val.symm ▸ hsm_p) v hvert_w
      -- Differentiate π_N ∘ (Q.geom.norm b₀).ν = (Q.norm b₀).symm at w₀.
      have hπ_norm : ∀ w, π_N ((Q.geom.norm b₀).ν w).val = (Q.norm b₀).symm w := fun w => by
        let z := (Q.norm b₀).symm w
        have hdes : ((Q.geom.norm b₀).ν w).val = (Q.realise b₀ ((Q.obj b₀).val.curve.ν z)).val := by
          have := Q.descent b₀ z
          rw [(Q.norm b₀).apply_symm_apply w] at this
          exact congrArg Subtype.val this.symm
        rw [hdes, hπ_central_N z]
      have hν_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k)
          (fun w => ((Q.geom.norm b₀).ν w).val) w₀ :=
        (Q.geom.norm b₀).smooth.mdifferentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) w₀
      have hπ_diff_w₀ : MDifferentiableAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) π_N
          ((Q.geom.norm b₀).ν w₀).val := by
        rw [hw₀_val]; exact hπ_c1_p.mdifferentiableAt le_rfl
      have hcomp_deriv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Q.norm b₀).symm w₀ u =
          mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) π_N ((Q.geom.norm b₀).ν w₀).val
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun w => ((Q.geom.norm b₀).ν w).val) w₀ u) := by
        have hfun : (Q.norm b₀).symm = (π_N ∘ fun w => ((Q.geom.norm b₀).ν w).val) :=
          funext fun w => (hπ_norm w).symm
        rw [hfun, mfderiv_comp w₀ hπ_diff_w₀ hν_diff]
        rfl
      have hdπ_v : mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) π_N p v = 0 := by
        have hm := (hπ_c1_p.mdifferentiableAt le_rfl).mfderiv
        rw [hm]
        simpa [writtenInExtChartAt, extChartAt, φT, φN, x₀, Function.comp_def,
          modelWithCornersSelf_coe, range_id, fderivWithin_univ] using hv2
      have hdu0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Q.norm b₀).symm w₀ u = 0 := by
        rw [hcomp_deriv, hu]
        change mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) π_N ((Q.geom.norm b₀).ν w₀).val v = 0
        rw [hw₀_val]
        exact hdπ_v
      -- (Q.norm b₀).symm is a diffeomorphism so its mfderiv is injective.
      have hns_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Q.norm b₀).symm w₀ :=
        ((contMDiffOn_real_of_hol isOpen_univ (Q.norm b₀).symm.contMDiff.contMDiffOn).contMDiffAt
          (isOpen_univ.mem_nhds (mem_univ w₀))).mdifferentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      have hn_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Q.norm b₀) ((Q.norm b₀).symm w₀) :=
        ((contMDiffOn_real_of_hol isOpen_univ (Q.norm b₀).contMDiff.contMDiffOn).contMDiffAt
          (isOpen_univ.mem_nhds (mem_univ _))).mdifferentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      have hcomp_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((Q.norm b₀) ∘ (Q.norm b₀).symm) w₀ =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) w₀) := by
        have hid : ((Q.norm b₀) ∘ (Q.norm b₀).symm) = id := funext (Q.norm b₀).apply_symm_apply
        rw [hid, mfderiv_id]
      have hu0 : u = 0 := by
        have := congrArg (fun L => L u) (mfderiv_comp w₀ hn_diff hns_diff)
        rw [hcomp_id] at this
        have h1 : u = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Q.norm b₀) ((Q.norm b₀).symm w₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Q.norm b₀).symm w₀ u) := this
        rw [hdu0, map_zero] at h1
        exact h1
      have hv_eq : (show TangentSpace 𝓘(ℝ, TotalModel g k) ((Q.geom.norm b₀).ν w₀).val from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun w => ((Q.geom.norm b₀).ν w).val) w₀ u) = 0 := by
        rw [hu0, map_zero]
      have hv_eq' := hu.symm.trans hv_eq
      simpa [hw₀_val] using hv_eq'
    have hdim : Module.finrank ℝ (TotalModel g k) = Module.finrank ℝ (BaseModel g k × ℂ) := by
      simp only [TotalModel, BaseModel, Module.finrank_prod, Module.finrank_pi_fintype,
        Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ x₀) :=
      ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΨ_inj⟩
    let eΨ : TotalModel g k ≃L[ℝ] BaseModel g k × ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ Ψ x₀ : TotalModel g k →ₗ[ℝ] BaseModel g k × ℂ)
        hΨ_bij).toContinuousLinearEquiv
    have hΨ_strict : HasStrictFDerivAt Ψ (eΨ : TotalModel g k →L[ℝ] BaseModel g k × ℂ) x₀ :=
      hΨ_c1.hasStrictFDerivAt le_rfl
    let hloc := hΨ_strict.toPartialHomeomorph Ψ
    have hx₀_src : x₀ ∈ hloc.source := hΨ_strict.mem_toPartialHomeomorph_source
    have hπ_pre_open : IsOpen (W₁ ∩ π_N ⁻¹' φN.source) :=
      hπ_c1.continuousOn.isOpen_inter_preimage hW₁_open φN.open_source
    let U_base : Set Q.T :=
      (W₁ ∩ π_N ⁻¹' φN.source) ∩ φT.source ∩ (Q.F.proj ⁻¹' φB.source)
    have hU_base_open : IsOpen U_base :=
      (hπ_pre_open.inter φT.open_source).inter (φB.open_source.preimage Q.F.proj_continuous)
    have hp_U_base : p ∈ U_base :=
      ⟨⟨⟨hpW₁, mem_chart_source ℂ (π_N p)⟩, mem_chart_source _ p⟩, by
        change Q.F.proj p ∈ φB.source
        rw [show Q.F.proj p = b₀ from hp]
        exact mem_chart_source _ b₀⟩
    let S_x : Set (TotalModel g k) :=
      hloc.source ∩ φT.target ∩ (φT '' U_base)
    have hS_x_open : IsOpen S_x :=
      (hloc.open_source.inter φT.open_target).inter
        (φT.isOpen_image_of_subset_source hU_base_open (fun _ h => h.1.2))
    have hx₀_S : x₀ ∈ S_x :=
      ⟨⟨hx₀_src, mem_chart_target _ p⟩, mem_image_of_mem φT hp_U_base⟩
    let V : Set Q.T := U_base ∩ φT ⁻¹' S_x
    have hV_open : IsOpen V :=
      φT.isOpen_inter_preimage hS_x_open |> fun h => by
        have hsub : V = U_base ∩ (φT.source ∩ φT ⁻¹' S_x) := by
          ext q; simp only [V, mem_inter_iff, mem_preimage]; exact ⟨fun ⟨a, b⟩ => ⟨a, a.1.2, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
        rw [hsub]
        exact hU_base_open.inter h
    have hp_V : p ∈ V := ⟨hp_U_base, hx₀_S⟩
    have hV_sub_W₁ : V ⊆ W₁ := fun _ h => h.1.1.1.1
    have hΨ_eq_H : ∀ q ∈ V, Ψ (φT q) = (φB (Q.F.proj q), φN (π_N q)) := fun q hq => by
      simp only [Ψ, φT.left_inv hq.1.1.2]
    have hInj : Set.InjOn H V := fun q₁ hq₁ q₂ hq₂ hH => by
      have hΨeq : Ψ (φT q₁) = Ψ (φT q₂) := by
        rw [hΨ_eq_H q₁ hq₁, hΨ_eq_H q₂ hq₂]
        have h1 : Q.F.proj q₁ = Q.F.proj q₂ := congrArg Prod.fst hH
        have h2 : π_N q₁ = π_N q₂ := congrArg Prod.snd hH
        rw [h1, h2]
      have hloc_eq : hloc (φT q₁) = hloc (φT q₂) := hΨeq
      have hφeq : φT q₁ = φT q₂ := hloc.injOn hq₁.2.1.1 hq₂.2.1.1 hloc_eq
      exact φT.injOn hq₁.1.1.2 hq₂.1.1.2 hφeq
    have hOpenImg : IsOpen (H '' V) := by
      have hImg_eq : H '' V =
          (φB.source ×ˢ φN.source) ∩ (fun z : Q.B × N => (φB z.1, φN z.2)) ⁻¹' (hloc '' S_x) := by
        ext ⟨b, z⟩
        constructor
        · rintro ⟨q, hq, hHq⟩
          have hb : Q.F.proj q = b := congrArg Prod.fst hHq
          have hz : π_N q = z := congrArg Prod.snd hHq
          refine ⟨⟨hb ▸ hq.1.2, hz ▸ hq.1.1.1.2⟩, ?_⟩
          refine ⟨φT q, hq.2, ?_⟩
          change Ψ (φT q) = (φB b, φN z)
          rw [hΨ_eq_H q hq, hb, hz]
        · rintro ⟨⟨hbS, hzS⟩, ⟨x, hxS, hxEq⟩⟩
          obtain ⟨q, hqU, rfl⟩ := hxS.2
          have hqV : q ∈ V := ⟨hqU, hxS⟩
          refine ⟨q, hqV, Prod.ext ?_ ?_⟩
          · have h1 : φB (Q.F.proj q) = φB b := by
              have := congrArg Prod.fst hxEq
              simpa [hloc, Ψ, φT.left_inv hqU.1.2] using this
            exact φB.injOn hqU.2 hbS h1
          · have h2 : φN (π_N q) = φN z := by
              have := congrArg Prod.snd hxEq
              simpa [hloc, Ψ, φT.left_inv hqU.1.2] using this
            exact φN.injOn hqU.1.1.2 hzS h2
      rw [hImg_eq]
      have hloc_S_open : IsOpen (hloc '' S_x) :=
        hloc.isOpen_image_of_subset_source hS_x_open (fun _ h => h.1.1)
      have hprod_cont : ContinuousOn (fun z : Q.B × N => (φB z.1, φN z.2))
          (φB.source ×ˢ φN.source) :=
        (φB.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prod
          (φN.continuousOn.comp continuousOn_snd (fun _ h => h.2))
      exact hprod_cont.isOpen_inter_preimage (φB.open_source.prod φN.open_source) hloc_S_open
    exact ⟨V, hV_open, hp_V, hV_sub_W₁, hInj, hOpenImg⟩
  -- Step 6: Finite cover of Q.F.fibre b₀ by local homeomorphism neighborhoods V_p.
  choose V_loc hV_loc_open hp_V_loc hV_sub_W₁ hV_inj hV_img_open using hH_loc
  obtain ⟨t_fin, ht_cov⟩ := hfib_comp.elim_finite_subcover
    (fun p : Q.F.fibre b₀ => V_loc p.val p.property)
    (fun p => hV_loc_open p.val p.property)
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hp_V_loc q hq⟩)
  let U_cov : Set Q.T := ⋃ p ∈ t_fin, V_loc p.val p.property
  have hU_cov_open : IsOpen U_cov := isOpen_biUnion fun p _ => hV_loc_open p.val p.property
  have hU_cov_sub_W₁ : U_cov ⊆ W₁ := iUnion₂_subset fun p _ => hV_sub_W₁ p.val p.property
  -- Step 7: Shrink base around b₀ using properness of Q.F.proj inside chartAt b₀.
  let φB := chartAt (BaseModel g k) b₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp φB.open_target (φB b₀) (mem_chart_target _ b₀)
  let K_B : Set Q.B := φB.symm '' Metric.closedBall (φB b₀) (δ / 2)
  have hcb_tgt : Metric.closedBall (φB b₀) (δ / 2) ⊆ φB.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub
  have hK_B_comp : IsCompact K_B :=
    (isCompact_closedBall (φB b₀) (δ / 2)).image_of_continuousOn
      (φB.continuousOn_symm.mono hcb_tgt)
  have hK_B_sub_src : K_B ⊆ φB.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φB.map_target (hcb_tgt hz)
  have hK_T_comp : IsCompact (Q.F.proj ⁻¹' K_B) := Q.proper K_B hK_B_comp
  -- Step 7a: Find δ₁ ∈ (0, δ/2) so that proj ⁻¹' ball_B(δ₁) ⊆ U_cov.
  have hBad1_comp : IsCompact ((Q.F.proj ⁻¹' K_B) \ U_cov) :=
    hK_T_comp.diff hU_cov_open
  have hBad1_img_comp : IsCompact ((fun q => φB (Q.F.proj q)) '' ((Q.F.proj ⁻¹' K_B) \ U_cov)) :=
    hBad1_comp.image_of_continuousOn
      ((φB.continuousOn.comp Q.F.proj_continuous.continuousOn (fun q hq => hK_B_sub_src hq.1)))
  have hb₀_not_Bad1 : φB b₀ ∉ (fun q => φB (Q.F.proj q)) '' ((Q.F.proj ⁻¹' K_B) \ U_cov) := by
    rintro ⟨q, ⟨hqK, hqNot⟩, hqEq⟩
    have hq_proj : Q.F.proj q = b₀ :=
      φB.injOn (hK_B_sub_src hqK) (mem_chart_source _ b₀) hqEq
    exact hqNot (ht_cov hq_proj)
  obtain ⟨r₁, hr₁_pos, hr₁_disj⟩ := Metric.isOpen_iff.mp
    hBad1_img_comp.isClosed.isOpen_compl (φB b₀) hb₀_not_Bad1
  let δ₁ : ℝ := min (δ / 2) (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)
  let K_B₁ : Set Q.B := φB.symm '' Metric.closedBall (φB b₀) δ₁
  have hcb₁_sub : Metric.closedBall (φB b₀) δ₁ ⊆ Metric.closedBall (φB b₀) (δ / 2) :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hK_B₁_sub_KB : K_B₁ ⊆ K_B := image_subset _ hcb₁_sub
  have hK_B₁_comp : IsCompact K_B₁ :=
    (isCompact_closedBall (φB b₀) δ₁).image_of_continuousOn
      (φB.continuousOn_symm.mono (hcb₁_sub.trans hcb_tgt))
  have hK_T₁_comp : IsCompact (Q.F.proj ⁻¹' K_B₁) := Q.proper K_B₁ hK_B₁_comp
  have hK_T₁_sub_Ucov : Q.F.proj ⁻¹' K_B₁ ⊆ U_cov := fun q hq => by
    by_contra hnot
    have hq1 : q ∈ (Q.F.proj ⁻¹' K_B) \ U_cov := ⟨hK_B₁_sub_KB hq, hnot⟩
    obtain ⟨z, hz, hz_eq⟩ := hq
    have hφq : φB (Q.F.proj q) = z := by rw [← hz_eq, φB.right_inv (hcb_tgt (hcb₁_sub hz))]
    have hmem_ball : φB (Q.F.proj q) ∈ Metric.ball (φB b₀) r₁ := by
      rw [hφq]
      exact Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hz
    exact hr₁_disj hmem_ball ⟨q, hq1, rfl⟩
  -- Step 7b: Find δ₂ ∈ (0, δ₁) so that H is injective on every fibre over ball_B(δ₂).
  let K_T₁ : Set Q.T := Q.F.proj ⁻¹' K_B₁
  have hH_cont_KT₁ : ContinuousOn H K_T₁ :=
    Q.F.proj_continuous.continuousOn.prod
      (hπ_c1.continuousOn.mono (hK_T₁_sub_Ucov.trans hU_cov_sub_W₁))
  let PairEq : Set (Q.T × Q.T) :=
    {r ∈ K_T₁ ×ˢ K_T₁ | φB (Q.F.proj r.1) = φB (Q.F.proj r.2) ∧ π_N r.1 = π_N r.2}
  have hPairEq_comp : IsCompact PairEq := by
    have h1 : IsCompact (K_T₁ ×ˢ K_T₁) := hK_T₁_comp.prod hK_T₁_comp
    have hcont1 : ContinuousOn (fun r : Q.T × Q.T => φB (Q.F.proj r.1)) (K_T₁ ×ˢ K_T₁) :=
      φB.continuousOn.comp (Q.F.proj_continuous.comp continuous_fst).continuousOn
        (fun r hr => hK_B_sub_src (hK_B₁_sub_KB hr.1))
    have hcont2 : ContinuousOn (fun r : Q.T × Q.T => φB (Q.F.proj r.2)) (K_T₁ ×ˢ K_T₁) :=
      φB.continuousOn.comp (Q.F.proj_continuous.comp continuous_snd).continuousOn
        (fun r hr => hK_B_sub_src (hK_B₁_sub_KB hr.2))
    have hcont3 : ContinuousOn (fun r : Q.T × Q.T => π_N r.1) (K_T₁ ×ˢ K_T₁) :=
      (hπ_c1.continuousOn.mono (hK_T₁_sub_Ucov.trans hU_cov_sub_W₁)).comp
        continuousOn_fst (fun _ h => h.1)
    have hcont4 : ContinuousOn (fun r : Q.T × Q.T => π_N r.2) (K_T₁ ×ˢ K_T₁) :=
      (hπ_c1.continuousOn.mono (hK_T₁_sub_Ucov.trans hU_cov_sub_W₁)).comp
        continuousOn_snd (fun _ h => h.2)
    have hF_cont : ContinuousOn (fun r : Q.T × Q.T =>
        ((φB (Q.F.proj r.1), π_N r.1), (φB (Q.F.proj r.2), π_N r.2))) (K_T₁ ×ˢ K_T₁) :=
      (hcont1.prod hcont3).prod (hcont2.prod hcont4)
    have hdiag_closed : IsClosed {p : (BaseModel g k × N) × (BaseModel g k × N) | p.1 = p.2} :=
      isClosed_diagonal
    have hEq_set : PairEq = (K_T₁ ×ˢ K_T₁) ∩
        (fun r : Q.T × Q.T => ((φB (Q.F.proj r.1), π_N r.1), (φB (Q.F.proj r.2), π_N r.2))) ⁻¹'
        {p : (BaseModel g k × N) × (BaseModel g k × N) | p.1 = p.2} := by
      ext r
      simp only [PairEq, mem_setOf_eq, mem_inter_iff, mem_preimage, Prod.ext_iff]
    rw [hEq_set]
    exact h1.of_isClosed_subset
      (hF_cont.preimage_isClosed_of_isClosed h1.isClosed hdiag_closed) inter_subset_left
  let DiagOpen : Set (Q.T × Q.T) :=
    ⋃ p ∈ t_fin, (V_loc p.val p.property) ×ˢ (V_loc p.val p.property)
  have hDiagOpen : IsOpen DiagOpen :=
    isOpen_biUnion fun p _ => (hV_loc_open p.val p.property).prod (hV_loc_open p.val p.property)
  have hBad2_comp : IsCompact (PairEq \ DiagOpen) := hPairEq_comp.diff hDiagOpen
  have hBad2_img_comp : IsCompact ((fun r : Q.T × Q.T => φB (Q.F.proj r.1)) '' (PairEq \ DiagOpen)) :=
    hBad2_comp.image_of_continuousOn
      (φB.continuousOn.comp (Q.F.proj_continuous.comp continuous_fst).continuousOn
        (fun r hr => hK_B_sub_src (hK_B₁_sub_KB hr.1.1.1)))
  have hb₀_not_Bad2 : φB b₀ ∉ (fun r : Q.T × Q.T => φB (Q.F.proj r.1)) '' (PairEq \ DiagOpen) := by
    rintro ⟨⟨q₁, q₂⟩, ⟨⟨⟨hq₁K, hq₂K⟩, hφeq, hπeq⟩, hnotD⟩, hq₁b₀⟩
    have hp₁ : Q.F.proj q₁ = b₀ :=
      φB.injOn (hK_B_sub_src (hK_B₁_sub_KB hq₁K)) (mem_chart_source _ b₀) hq₁b₀
    have hp₂ : Q.F.proj q₂ = b₀ :=
      φB.injOn (hK_B_sub_src (hK_B₁_sub_KB hq₂K)) (mem_chart_source _ b₀) (hφeq.symm.trans hq₁b₀)
    -- On Q.F.fibre b₀, π_N is injective.
    obtain ⟨c₁, hc₁⟩ := (Q.realise b₀).surjective ⟨q₁, hp₁⟩
    obtain ⟨c₂, hc₂⟩ := (Q.realise b₀).surjective ⟨q₂, hp₂⟩
    have hc₁_eq : (Q.realise b₀ c₁).val = q₁ := congrArg Subtype.val hc₁
    have hc₂_eq : (Q.realise b₀ c₂).val = q₂ := congrArg Subtype.val hc₂
    have hc_eq : c₁ = c₂ := by
      have h1 := hπ_central_C c₁
      have h2 := hπ_central_C c₂
      rw [hc₁_eq] at h1; rw [hc₂_eq] at h2
      rw [← h1, ← h2, hπeq]
    have hq_eq : q₁ = q₂ := by rw [← hc₁_eq, ← hc₂_eq, hc_eq]
    obtain ⟨p, hp_t, hp_V⟩ := mem_iUnion₂.mp (ht_cov hp₁)
    exact hnotD (mem_iUnion₂.mpr ⟨p, hp_t, hp_V, hq_eq ▸ hp_V⟩)
  obtain ⟨r₂, hr₂_pos, hr₂_disj⟩ := Metric.isOpen_iff.mp
    hBad2_img_comp.isClosed.isOpen_compl (φB b₀) hb₀_not_Bad2
  let δ₂ : ℝ := min δ₁ r₂
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos hr₂_pos
  let U_B : Set Q.B := φB.symm '' Metric.ball (φB b₀) δ₂
  have hball₂_sub_tgt : Metric.ball (φB b₀) δ₂ ⊆ φB.target :=
    ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hcb₁_sub).trans hcb_tgt
  have hU_B_open : IsOpen U_B :=
    φB.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball₂_sub_tgt
  have hb₀_mem_UB : b₀ ∈ U_B :=
    ⟨φB b₀, Metric.mem_ball_self hδ₂_pos, φB.left_inv (mem_chart_source _ b₀)⟩
  have hU_B_sub_KB₁ : U_B ⊆ K_B₁ :=
    image_subset _ (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (min_le_left _ _)))
  -- Step 8: Verify all properties on U_B and W_T := W₁.
  refine ⟨U_B, W₁, π_N, hU_B_open, hb₀_mem_UB, hW₁_open, ?_, hπ_c1, hπ_central_C, ?_⟩
  · intro b hb q hq
    exact hU_cov_sub_W₁ (hK_T₁_sub_Ucov (show Q.F.proj q ∈ K_B₁ from hq ▸ hU_B_sub_KB₁ hb))
  · intro b hb
    constructor
    · -- Injectivity on Q.F.fibre b.
      intro q₁ q₂ hπeq
      have hq₁K : q₁.val ∈ K_T₁ := by
        change Q.F.proj q₁.val ∈ K_B₁; rw [q₁.property]; exact hU_B_sub_KB₁ hb
      have hq₂K : q₂.val ∈ K_T₁ := by
        change Q.F.proj q₂.val ∈ K_B₁; rw [q₂.property]; exact hU_B_sub_KB₁ hb
      have hPair : (q₁.val, q₂.val) ∈ PairEq :=
        ⟨⟨hq₁K, hq₂K⟩, by rw [q₁.property, q₂.property], hπeq⟩
      have hInDiag : (q₁.val, q₂.val) ∈ DiagOpen := by
        by_contra hnot
        obtain ⟨z, hz, rfl⟩ := hb
        have hφb : φB (Q.F.proj q₁.val) = z := by
          rw [q₁.property, φB.right_inv (hball₂_sub_tgt hz)]
        have hmem_r₂ : φB (Q.F.proj q₁.val) ∈ Metric.ball (φB b₀) r₂ := by
          rw [hφb]
          exact Metric.ball_subset_ball (min_le_right _ _) hz
        exact hr₂_disj hmem_r₂ ⟨(q₁.val, q₂.val), ⟨hPair, hnot⟩, rfl⟩
      obtain ⟨p, _, hq₁V, hq₂V⟩ := mem_iUnion₂.mp hInDiag
      have hHeq : H q₁.val = H q₂.val := Prod.ext (q₁.property.trans q₂.property.symm) hπeq
      exact Subtype.ext (hV_inj p.val p.property hq₁V hq₂V hHeq)
    · -- Surjectivity on Q.F.fibre b via clopenness + connectedness of N.
      let S_b : Set N := Set.range (fun q : Q.F.fibre b => π_N q.val)
      have hS_ne : S_b.Nonempty := by
        obtain ⟨c⟩ := (Q.obj b).val.curve.connected.toNonempty
        exact ⟨π_N (Q.realise b c).val, Q.realise b c, rfl⟩
      have hfib_b_comp : IsCompact (Q.F.fibre b) := Q.proper {b} isCompact_singleton
      have hS_closed : IsClosed S_b := by
        have hEq : S_b = π_N '' Q.F.fibre b := by
          ext z; simp [S_b]
        rw [hEq]
        refine (hfib_b_comp.image_of_continuousOn
          (hπ_c1.continuousOn.mono fun q hq =>
            hU_cov_sub_W₁ (hK_T₁_sub_Ucov (show Q.F.proj q ∈ K_B₁ from hq ▸ hU_B_sub_KB₁ hb)))).isClosed
      have hS_open : IsOpen S_b := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨q, rfl⟩
        have hqU : q.val ∈ U_cov := hK_T₁_sub_Ucov (by
          change Q.F.proj q.val ∈ K_B₁; rw [q.property]; exact hU_B_sub_KB₁ hb)
        obtain ⟨p, _, hqV⟩ := mem_iUnion₂.mp hqU
        have hImgOpen : IsOpen (H '' V_loc p.val p.property) := hV_img_open p.val p.property
        have hSliceOpen : IsOpen {z' : N | (b, z') ∈ H '' V_loc p.val p.property} :=
          hImgOpen.preimage (continuous_const.prod_mk continuous_id)
        have hSliceMem : π_N q.val ∈ {z' : N | (b, z') ∈ H '' V_loc p.val p.property} :=
          ⟨q.val, hqV, Prod.ext q.property rfl⟩
        have hSliceSub : {z' : N | (b, z') ∈ H '' V_loc p.val p.property} ⊆ S_b := by
          rintro z' ⟨q', _, hHq'⟩
          exact ⟨⟨q', congrArg Prod.fst hHq'⟩, congrArg Prod.snd hHq'⟩
        exact Filter.mem_of_superset (hSliceOpen.mem_nhds hSliceMem) hSliceSub
      have hS_univ : S_b = Set.univ :=
        (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
      intro z
      have : z ∈ S_b := hS_univ.symm ▸ mem_univ z
      exact this

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv
end
