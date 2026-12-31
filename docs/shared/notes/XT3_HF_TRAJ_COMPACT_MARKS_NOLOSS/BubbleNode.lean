import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleNode

/-!
# Persistent-Node Bubbling Step for Floer Activity

Adapts `GW.GromovBubbling.NoLoss.Step.BubbleNode` to `FloerMarkedSeq D x` and `floerActivityOn`
/ `chartActivityMeasure`:
1. `exists_bubble_persistent_node_with_marks`: unified `P'`-bound given `r_add` extra marks in a
   persistent-node neighborhood `W` and branch-wise Courant–Lebesgue bounds
   `B_b true + B_b false ≤ m₀ / 2 + h / 8`.
2. `exists_bubble_persistent_node_ordered`: 3-mark / 6-mark split when `h / 16 ≤ m_b true`.
3. `exists_bubble_persistent_node`: diagonal branch-activity stabilization via
   `PatchLift.two_branches_activity_eq` and coordinate-swap reduction to the ordered case.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleNode

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore
  (node_chart_setup)
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleSingle
  (not_mem_smooth_of_node mark_mem_nodalSmooth exists_disjoint_orbit_nhds)
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleNode
  (not_disjoint_images_of_tendsto_zero)
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift

private lemma annulus_zero_eq_ball_sdiff {r : ℝ} :
    annulus 0 r = Metric.ball (0 : ℂ) r \ {0} := by
  ext z
  simp only [annulus, zero_div, Set.mem_setOf_eq, Set.mem_diff, Metric.mem_ball,
    dist_zero_right, Set.mem_singleton_iff, norm_pos_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

private lemma markedCurveIso_hom_continuous {g m : ℕ} {C₁ C₂ : MarkedCurve g m}
    (e : MarkedCurve.Iso C₁ C₂) : Continuous e.hom := by
  rw [C₁.curve.isQuotientMap.continuous_iff]
  have heq : (e.hom ∘ C₁.curve.ν) = (C₂.curve.ν ∘ e.lift) := funext e.hom_ν
  rw [heq]
  exact C₂.curve.isQuotientMap.continuous.comp e.lift.continuous

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

/-! ### Section 1: Unified `P'`-Bound for Persistent-Node Extra Marks -/

set_option maxHeartbeats 1200000 in
private theorem exists_bubble_persistent_node_with_marks
    {A_ch : DM.CurveCharts} (hData : Genus0DMData D.curves A_ch)
    {h : ℝ} (_hh : 0 < h)
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (_hq₀ : ENNReal.ofReal h ≤ concentration S₀ q₀)
    (_hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    (P : CurvePatch 0 (2 + S₀.r)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).markedCurve.val)
    {md : ℕ}
    (A : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
    (B : PartialHomeomorph P.B (ℂ × (Fin md → ℂ)))
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (_hy0_A : y0 ∈ A.source) (_hA0 : A y0 = 0)
    (hAB : Set.MapsTo P.F.proj A.source B.source)
    (hA_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A A.source)
    (hAs_hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω A.symm A.target)
    (hB_hol : ContMDiffOn 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × (Fin md → ℂ)) ω B B.source)
    (hBs_hol : ContMDiffOn 𝓘(ℂ, ℂ × (Fin md → ℂ)) 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) ω B.symm B.target)
    (hAid : ∀ y ∈ A.source, B (P.F.proj y) = ((A y).1 * (A y).2.1, (A y).2.2))
    (hAball : ∀ v : ℂ × ℂ × (Fin md → ℂ), ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → ‖v.2.2‖ < R₀ → v ∈ A.target)
    (hB_in_src : ∀ k, b k ∈ B.source ∧ ‖(B (b k)).2‖ < R₀ ∧ (B (b k)).1 = 0)
    {W : Set P.T} (hW_open : IsOpen W) (hy0_W : y0 ∈ W)
    (hW_sub : ∀ y ∈ W, y ∈ A.source ∧ ‖(A y).1‖ < R₀ ∧ ‖(A y).2.1‖ < R₀ ∧ ‖(A y).2.2‖ < R₀)
    (hW_of_coord : ∀ k, ∀ v : ℂ × ℂ × (Fin md → ℂ),
      ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → v.2.2 = (B (b k)).2 → A.symm v ∈ W)
    {Ψ_b : Bool → ℕ → ℂ → P.T}
    (hΨ_eq : ∀ k z,
      Ψ_b true k z = A.symm (z, 0, (B (b k)).2) ∧
      Ψ_b false k z = A.symm (0, z, (B (b k)).2))
    {σ_b : Bool → ∀ k, ℂ → (S₀.rep (φ k)).1.2.tree.Preimage}
    (hσ_b_eq : ∀ flg k (V : Set ℂ), MeasurableSet V → V ⊆ annulus 0 R₀ →
      chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) V =
        floerActivityOn σ (S₀.rep (φ k)).1.2.toData
          {p | ∃ t ∈ V, (S₀.L (φ k)).point p = P.total (Ψ_b flg k t)})
    {r_add : ℕ}
    (mark_flg : Fin r_add → Bool)
    (mark_z : ℕ → Fin r_add → ℂ)
    (hmark_ann : ∀ k i, mark_z k i ∈ annulus 0 R₀)
    (hmark_inj : ∀ k, Function.Injective (fun i : Fin r_add => Ψ_b (mark_flg i) k (mark_z k i)))
    (hmark_disj : ∀ k (i : Fin r_add) (j : Fin (2 + S₀.r)),
      Ψ_b (mark_flg i) k (mark_z k i) ≠ P.F.mark j (b k))
    (B_b : Bool → ℝ)
    (hB_nonneg : ∀ flg, 0 ≤ B_b flg)
    (hB_sum : B_b true + B_b false ≤ (concentration S₀ q₀).toReal / 2 + h / 8)
    (hbound_disc : ∀ (flg : Bool) (k : ℕ) (i_bad : Option (Fin r_add))
      {r₁ δ : ℝ}, 0 < δ → δ < r₁ →
      4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₁ / δ)) < 1 / 4000 →
      ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 r₁) →
      Set.InjOn f (Metric.ball 0 r₁) →
      f '' Metric.ball 0 r₁ ⊆ annulus 0 R₀ →
      (∀ i : Fin r_add, mark_flg i = flg → i_bad ≠ some i →
        mark_z k i ∉ f '' Metric.ball 0 r₁) →
      chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) (f '' Metric.ball 0 δ) ≤
        ENNReal.ofReal (B_b flg))
    (hbound_ann : ∀ (flg : Bool) (k : ℕ)
      {c' r₁ δ : ℝ}, 0 ≤ c' → 0 < δ → δ < r₁ →
      4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₁ / δ)) < 1 / 4000 →
      ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (annulus c' r₁) →
      Set.InjOn f (annulus c' r₁) →
      f '' annulus c' r₁ ⊆ annulus 0 R₀ →
      (∀ i : Fin r_add, mark_flg i = flg →
        mark_z k i ∉ f '' annulus c' r₁) →
      chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) (f '' annulus c' δ) ≤
        ENNReal.ofReal (B_b flg)) :
    ∃ (S' : FloerMarkedSeq D x)
      (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
      (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
      (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
        Continuous π) ∧
      (∀ m (p : (S'.rep m).1.2.tree.Preimage),
        π ((S'.L m).point p) =
          (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
        π p = q₀ →
        concentration (subSeq S' ψ hψ) p ≤
          ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
  classical
  letI : MetricSpace (DM.PointedClasses 0 (2 + S₀.r)) := D.curves.points 0 (2 + S₀.r)
  let m₀ : ℝ := (concentration S₀ q₀).toReal
  let τ_b : Bool → P.T → ℂ := fun flg y => cond flg (A y).1 (A y).2.1
  have hτ_hol : ∀ flg, ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ) ω (τ_b flg) W := by
    intro flg; cases flg
    · exact (contDiff_fst.comp contDiff_snd).contMDiff.comp_contMDiffOn (hA_hol.mono fun y hy => (hW_sub y hy).1)
    · exact contDiff_fst.contMDiff.comp_contMDiffOn (hA_hol.mono fun y hy => (hW_sub y hy).1)
  have hΨ_targ : ∀ flg k z, z ∈ annulus 0 R₀ →
      (cond flg (z, (0 : ℂ), (B (b k)).2) ((0 : ℂ), z, (B (b k)).2)) ∈ A.target := by
    intro flg k z hz
    cases flg
    · exact hAball (0, z, (B (b k)).2) (by simpa using hR₀_pos) hz.2 (hB_in_src k).2.1
    · exact hAball (z, 0, (B (b k)).2) hz.2 (by simpa using hR₀_pos) (hB_in_src k).2.1
  have hΨ_proj : ∀ flg k z, z ∈ annulus 0 R₀ → P.F.proj (Ψ_b flg k z) = b k := by
    intro flg k z hz
    have htarg := hΨ_targ flg k z hz
    have hsrc : Ψ_b flg k z ∈ A.source := by
      cases flg
      · dsimp only [cond_false] at htarg; rw [(hΨ_eq k z).2]; exact A.map_target htarg
      · dsimp only [cond_true] at htarg; rw [(hΨ_eq k z).1]; exact A.map_target htarg
    have hBeq : B (P.F.proj (Ψ_b flg k z)) = B (b k) := by
      rw [hAid _ hsrc]
      cases flg
      · dsimp only [cond_false] at htarg; rw [(hΨ_eq k z).2, A.right_inv htarg]
        ext <;> simp [(hB_in_src k).2.2]
      · dsimp only [cond_true] at htarg; rw [(hΨ_eq k z).1, A.right_inv htarg]
        ext <;> simp [(hB_in_src k).2.2]
    exact B.injOn (hAB hsrc) (hB_in_src k).1 hBeq
  have hΨ_prop : ∀ flg k z, z ∈ annulus 0 R₀ →
      P.F.proj (Ψ_b flg k z) = b k ∧ Ψ_b flg k z ∈ NodalSmooth P ∧
        Ψ_b flg k z ∈ W ∧ τ_b flg (Ψ_b flg k z) = z := by
    intro flg k z hz
    have htarg := hΨ_targ flg k z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by simpa [annulus] using hz.1)
    have hproj := hΨ_proj flg k z hz
    refine ⟨hproj, ?_, ?_, ?_⟩
    · cases flg
      · dsimp only [cond_false] at htarg; rw [(hΨ_eq k z).2]
        exact mem_smooth_of_node P A B hAB hAs_hol hB_hol hBs_hol hAid htarg (Or.inr hz_ne)
      · dsimp only [cond_true] at htarg; rw [(hΨ_eq k z).1]
        exact mem_smooth_of_node P A B hAB hAs_hol hB_hol hBs_hol hAid htarg (Or.inl hz_ne)
    · cases flg
      · rw [(hΨ_eq k z).2]
        exact hW_of_coord k (0, z, (B (b k)).2) (by simpa using hR₀_pos) hz.2 rfl
      · rw [(hΨ_eq k z).1]
        exact hW_of_coord k (z, 0, (B (b k)).2) hz.2 (by simpa using hR₀_pos) rfl
    · cases flg
      · dsimp only [cond_false] at htarg; show (A (Ψ_b false k z)).2.1 = z
        rw [(hΨ_eq k z).2, A.right_inv htarg]
      · dsimp only [cond_true] at htarg; show (A (Ψ_b true k z)).1 = z
        rw [(hΨ_eq k z).1, A.right_inv htarg]
  have hΨ_hol : ∀ flg k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω (Ψ_b flg k) (annulus 0 R₀) := by
    intro flg k; cases flg
    · have heq : Ψ_b false k = A.symm ∘ (fun z => ((0 : ℂ), z, (B (b k)).2)) := by
        ext z; exact (hΨ_eq k z).2
      rw [heq]
      exact hAs_hol.comp (contDiff_const.prod (contDiff_id.prod contDiff_const)).contMDiff.contMDiffOn
        (fun z hz => hΨ_targ false k z hz)
    · have heq : Ψ_b true k = A.symm ∘ (fun z => (z, (0 : ℂ), (B (b k)).2)) := by
        ext z; exact (hΨ_eq k z).1
      rw [heq]
      exact hAs_hol.comp (contDiff_id.prod (contDiff_const.prod contDiff_const)).contMDiff.contMDiffOn
        (fun z hz => hΨ_targ true k z hz)
  have hΨ_inj : ∀ flg k, Set.InjOn (Ψ_b flg k) (annulus 0 R₀) := by
    intro flg k z₁ hz₁ z₂ hz₂ h
    have h1 := congrArg (τ_b flg) h
    rw [(hΨ_prop flg k z₁ hz₁).2.2.2, (hΨ_prop flg k z₂ hz₂).2.2.2] at h1
    exact h1
  let y_nd : ℕ → P.T := fun k => A.symm (0, 0, (B (b k)).2)
  have hy_nd_targ : ∀ k, ((0 : ℂ), (0 : ℂ), (B (b k)).2) ∈ A.target := fun k =>
    hAball (0, 0, (B (b k)).2) (by simpa using hR₀_pos) (by simpa using hR₀_pos) (hB_in_src k).2.1
  have hy_nd_proj : ∀ k, P.F.proj (y_nd k) = b k := fun k => by
    have hsrc : y_nd k ∈ A.source := A.map_target (hy_nd_targ k)
    have hBeq : B (P.F.proj (y_nd k)) = B (b k) := by
      rw [hAid _ hsrc, A.right_inv (hy_nd_targ k)]
      ext <;> simp [(hB_in_src k).2.2]
    exact B.injOn (hAB hsrc) (hB_in_src k).1 hBeq
  have hfibre_split' : ∀ k (y : P.T), y ∈ W → P.F.proj y = b k →
      y = y_nd k ∨
      (y ∈ Ψ_b true k '' annulus 0 R₀ ∧ (A y).1 ≠ 0) ∨
      (y ∈ Ψ_b false k '' annulus 0 R₀ ∧ (A y).2.1 ≠ 0) := by
    intro k y hyW hproj
    have hyA := hW_sub y hyW
    have hBeq : ((A y).1 * (A y).2.1, (A y).2.2) = B (b k) := by rw [← hproj, ← hAid y hyA.1]
    have hmul : (A y).1 * (A y).2.1 = 0 := by
      have := congrArg Prod.fst hBeq; rwa [(hB_in_src k).2.2] at this
    have hs_eq : (A y).2.2 = (B (b k)).2 := (Prod.ext_iff.mp hBeq).2
    by_cases h1 : (A y).1 = 0
    · by_cases h2 : (A y).2.1 = 0
      · left
        have hAy : A y = (0, 0, (B (b k)).2) := Prod.ext h1 (Prod.ext h2 hs_eq)
        rw [← A.left_inv hyA.1, hAy]
      · right; right
        refine ⟨⟨(A y).2.1, ⟨by simpa [annulus] using norm_pos_iff.mpr h2, hyA.2.2.1⟩, ?_⟩, h2⟩
        rw [(hΨ_eq k _).2, ← hs_eq, ← h1]
        exact A.left_inv hyA.1
    · have h2 : (A y).2.1 = 0 := (mul_eq_zero.mp hmul).resolve_left h1
      right; left
      refine ⟨⟨(A y).1, ⟨by simpa [annulus] using norm_pos_iff.mpr h1, hyA.2.1⟩, ?_⟩, h1⟩
      rw [(hΨ_eq k _).1, ← hs_eq, ← h2]
      exact A.left_inv hyA.1
  -- Build the `r_add` extra marks on `(S₀.L (φ k)).presentation.marked.curve.C`.
  let z_pt : ∀ k, Fin r_add → (S₀.L (φ k)).presentation.marked.curve.C := fun k i =>
    (e k).hom ((P.realise (b k)).symm
      ⟨Ψ_b (mark_flg i) k (mark_z k i), hΨ_proj (mark_flg i) k (mark_z k i) (hmark_ann k i)⟩)
  have hz_legal : ∀ k, GW.legalMarks (S₀.L (φ k)).presentation.marked.curve.ν
      (Sum.elim (S₀.L (φ k)).markedCurve.val.mark (z_pt k) ∘
        (finSumFinEquiv (m := 2 + S₀.r) (n := r_add)).symm) := by
    intro k
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ h_eq
      obtain ⟨u₁, rfl⟩ := (finSumFinEquiv (m := 2 + S₀.r) (n := r_add)).surjective i₁
      obtain ⟨u₂, rfl⟩ := (finSumFinEquiv (m := 2 + S₀.r) (n := r_add)).surjective i₂
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h_eq
      rcases u₁ with p₁ | j₁ <;> rcases u₂ with p₂ | j₂
      · simp only [Sum.elim_inl] at h_eq
        exact congrArg (fun u => finSumFinEquiv (Sum.inl u)) ((S₀.L (φ k)).markedCurve.val.legal.1 h_eq)
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h_eq
        have hmark_eq : P.F.mark p₁ (b k) = Ψ_b (mark_flg j₂) k (mark_z k j₂) := by
          have h1 : (P.obj (b k)).val.mark p₁ =
              (P.realise (b k)).symm
                ⟨Ψ_b (mark_flg j₂) k (mark_z k j₂), hΨ_proj (mark_flg j₂) k (mark_z k j₂) (hmark_ann k j₂)⟩ := by
            apply (e k).hom.injective
            rw [(e k).hom_mark p₁]
            exact h_eq
          have h2 := congrArg (fun u => (P.realise (b k) u).val) h1
          dsimp only at h2
          rw [(P.realise (b k)).apply_symm_apply] at h2
          exact (P.mark (b k) p₁).symm.trans h2
        exact hmark_disj k j₂ p₁ hmark_eq.symm
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h_eq
        have hmark_eq : P.F.mark p₂ (b k) = Ψ_b (mark_flg j₁) k (mark_z k j₁) := by
          have h1 : (P.obj (b k)).val.mark p₂ =
              (P.realise (b k)).symm
                ⟨Ψ_b (mark_flg j₁) k (mark_z k j₁), hΨ_proj (mark_flg j₁) k (mark_z k j₁) (hmark_ann k j₁)⟩ := by
            apply (e k).hom.injective
            rw [(e k).hom_mark p₂]
            exact h_eq.symm
          have h2 := congrArg (fun u => (P.realise (b k) u).val) h1
          dsimp only at h2
          rw [(P.realise (b k)).apply_symm_apply] at h2
          exact (P.mark (b k) p₂).symm.trans h2
        exact hmark_disj k j₁ p₂ hmark_eq.symm
      · simp only [Sum.elim_inr] at h_eq
        have h1 := (P.realise (b k)).symm.injective ((e k).hom.injective h_eq)
        exact congrArg (fun u => finSumFinEquiv (Sum.inr u)) (hmark_inj k (congrArg Subtype.val h1))
    · intro i
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := 2 + S₀.r) (n := r_add)).surjective i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases u with p | j
      · simpa using (S₀.L (φ k)).markedCurve.val.legal.2 p
      · simp only [Sum.elim_inr]
        rintro ⟨w₁, w₂, hne, hw₁, hw₂⟩
        have hlift : ∀ w, (S₀.L (φ k)).presentation.marked.curve.ν w = z_pt k j →
            (P.geom.norm (b k)).ν (P.norm (b k) ((e k).lift.symm w)) =
              ⟨Ψ_b (mark_flg j) k (mark_z k j), hΨ_proj (mark_flg j) k (mark_z k j) (hmark_ann k j)⟩ := by
          intro w hw
          rw [← P.descent]
          have h1 : (P.obj (b k)).val.curve.ν ((e k).lift.symm w) =
              (P.realise (b k)).symm
                ⟨Ψ_b (mark_flg j) k (mark_z k j), hΨ_proj (mark_flg j) k (mark_z k j) (hmark_ann k j)⟩ := by
            apply (e k).hom.injective
            rw [(e k).hom_ν, Diffeomorph.apply_symm_apply]
            exact hw
          rw [h1, (P.realise (b k)).apply_symm_apply]
        have h1 := hlift w₁ hw₁
        have h2 := hlift w₂ hw₂
        have hsm : ((P.geom.norm (b k)).ν (P.norm (b k) ((e k).lift.symm w₁))).val ∈ NodalSmooth P := by
          rw [h1]; exact (hΨ_prop (mark_flg j) k (mark_z k j) (hmark_ann k j)).2.1
        have heq_n := (P.geom.norm (b k)).unique_lift _ _ hsm (h1.trans h2.symm)
        exact hne ((e k).lift.symm.injective ((P.norm (b k)).injective heq_n))
  -- Extract convergent extended `FloerMarkedSeq` (automatically rigid in genus 0!).
  obtain ⟨θ, hθ, L', C_lim', hconv', π, hπ_cont, hL'_pres, hπ_u, hπ_p, hmark_new⟩ :=
    exists_extended_floerMarkedSeq hData S₀ r_add φ z_pt hz_legal
  let φ_sub : ℕ → ℕ := fun k => φ (θ k)
  have hφ_sub : StrictMono φ_sub := hφ.comp hθ
  let S' : FloerMarkedSeq D x :=
    { idx := fun k => S₀.idx (φ_sub k)
      mono := S₀.mono.comp hφ_sub
      rep := fun k => S₀.rep (φ_sub k)
      rep_eq := fun k => S₀.rep_eq (φ_sub k)
      r := S₀.r + r_add
      r_pos := by have := S₀.r_pos; omega
      L := L'
      C_lim := C_lim'
      rigid := genus0_stable_rigid C_lim'
      conv := hconv' }
  let idx_m : Fin r_add → Fin (2 + S'.r) := fun i => ⟨2 + S₀.r + i.val, by dsimp [S']; omega⟩
  refine ⟨S', π, φ_sub, hφ_sub, fun _ => rfl, hπ_cont, hπ_p, ?_⟩
  -- Prove the concentration bound for every subsequence `ψ` and every `p` with `π p = q₀`.
  intro ψ hψ p hp_eq
  let S'' : FloerMarkedSeq D x := subSeq S' ψ hψ
  by_cases hp0 : concentration S'' p = 0
  · rw [hp0]; exact zero_le _
  have hp_pos : 0 < concentration S'' p := pos_iff_ne_zero.mpr hp0
  obtain ⟨P', hP', hP'_top, b'0, y'_0, φ', hφ', b', _, hy'_fib, hy'_tot, hstab'0, hb', hstab'_b, ⟨e'⟩⟩ :=
    exists_rigid_patch_lift hData S'' hp_pos
  let seq : ℕ → ℕ := fun k => θ (ψ (φ' k))
  have hseq : StrictMono seq := (hθ.comp hψ).comp hφ'
  have hb_seq : Tendsto (fun k => b (seq k)) atTop (𝓝 b0) := hb.comp hseq.tendsto_atTop
  have hπ_p0 : π (P'.total y'_0) = P.total y0 := by rw [hy'_tot, hy0_tot, hp_eq]
  have hpres_k : ∀ k, (S''.L (φ' k)).presentation = (S₀.L (φ (seq k))).presentation :=
    fun k => hL'_pres (ψ (φ' k))
  have hmark_pos : ∀ k (i : Fin r_add),
      (P.realise (b (seq k))
        ((e (seq k)).symm.hom
          (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k))
            ((S''.L (φ' k)).markedCurve.val.mark (idx_m i))))).val =
        Ψ_b (mark_flg i) (seq k) (mark_z (seq k) i) := by
    intro k i
    have hm := hmark_new (ψ (φ' k)) i
    change (P.realise (b (seq k))
      ((e (seq k)).symm.hom
        (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k))
          ((L' (ψ (φ' k))).markedCurve.val.mark (idx_m i))))).val = _
    rw [hm]
    simp only [cast_cast, cast_eq, seq, z_pt, MarkedCurve.Iso.symm, Equiv.symm_apply_apply,
      (P.realise (b (seq k))).apply_symm_apply]
  obtain ⟨O'_W, N_W, hO'_W_open, hy'_OW, hO'_W_maps⟩ :=
    eventually_maps_into_source_open (D := D) (rep := fun k => S₀.rep (φ (seq k)))
      (L := fun k => S₀.L (φ (seq k)))
      (L' := fun k => S''.L (φ' k))
      hpres_k hP_top hP'_top hy0_fib hstab0 hb_seq
      (fun k => e (seq k)) e' π hπ_cont
      (fun k u => by
        have h := hπ_u (ψ (φ' k)) (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k)) u)
        have hcast_eq : ∀ (P₁ P₂ : FloerCurvePresentation (S₀.rep (φ (seq k))).1.2.tree)
            (h1 : P₁ = P₂) (v : P₁.marked.curve.C)
            (A₁ : FloerAuxMarks (S₀.rep (φ (seq k))).1.2.tree S'.r)
            (hA₁ : A₁.presentation = P₁) (hA₂ : A₁.presentation = P₂),
            π (intoUniversal A₁.markedCurve (cast (congrArg (fun q => q.marked.curve.C) hA₁.symm) v)) =
              π (intoUniversal A₁.markedCurve
                (cast (congrArg (fun q => q.marked.curve.C) hA₂.symm)
                  (cast (congrArg (fun q => q.marked.curve.C) h1) v))) := by
          rintro _ _ rfl _ _ rfl _; rfl
        have h1 := hcast_eq _ _ (hpres_k k) u (S''.L (φ' k)) rfl (hpres_k k)
        simpa only [cast_eq] using h1.trans h)
      hπ_p0 hW_open hy0_W
  obtain ⟨B'_disj, hB'_disj_open, hb'0_disj, hB'_disj⟩ :=
    exists_disjoint_orbit_nhds P' hstab'0
  let W_true : Set P.T := {y ∈ W | (A y).1 ≠ 0}
  let W_false : Set P.T := {y ∈ W | (A y).2.1 ≠ 0}
  have hW_true_open : IsOpen W_true := by
    have h1 := A.continuousOn.isOpen_inter_preimage A.open_source
      ((isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage continuous_fst)
    convert hW_open.inter h1 using 1
    ext y; exact ⟨fun h => ⟨h.1, (hW_sub y h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hW_false_open : IsOpen W_false := by
    have h1 := A.continuousOn.isOpen_inter_preimage A.open_source
      ((isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage (continuous_fst.comp continuous_snd))
    convert hW_open.inter h1 using 1
    ext y; exact ⟨fun h => ⟨h.1, (hW_sub y h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  -- Connected smooth chart helper: maps entirely into branch `true` or branch `false`.
  have hbranch_of_conn : ∀ (k : ℕ) (hk_NW : N_W ≤ k) {D' : Set ℂ} (hD'_conn : IsPreconnected D')
      (hD'_ne : D'.Nonempty) {Φ' : ℂ → P'.T}
      (hΦ'_cont : ContinuousOn Φ' D')
      (hΦ'_prop : ∀ w ∈ D', P'.F.proj (Φ' w) = b' k ∧ Φ' w ∈ NodalSmooth P' ∧ Φ' w ∈ O'_W),
      ∃ flg : Bool, ∀ w (hw : w ∈ D'),
        fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1 ∈
          Ψ_b flg (seq k) '' annulus 0 R₀ := by
    intro k hk_NW D' hD'_conn hD'_ne Φ' hΦ'_cont hΦ'_prop
    let g_ft : {y' : P'.T // P'.F.proj y' = b' k} → P.T := fun y' =>
      fibreTransfer (hpres_k k) (e (seq k)) (e' k) y'.1 y'.2
    have hg_cont : Continuous g_ft := by
      have hcast_cont : Continuous (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k))) :=
        (by rintro _ _ rfl; exact continuous_id :
          ∀ (P₁ P₂ : FloerCurvePresentation (S₀.rep (φ (seq k))).1.2.tree) (h : P₁ = P₂),
            Continuous (cast (congrArg (fun q => q.marked.curve.C) h))) _ _ (hpres_k k)
      exact continuous_subtype_val.comp ((P.realise (b (seq k))).continuous.comp
        ((markedCurveIso_hom_continuous (e (seq k)).symm).comp
          (hcast_cont.comp ((markedCurveIso_hom_continuous (e' k)).comp (P'.realise (b' k)).symm.continuous))))
    let Φ'_sub : ℂ → {y' : P'.T // P'.F.proj y' = b' k} := fun w =>
      if hw : w ∈ D' then ⟨Φ' w, (hΦ'_prop w hw).1⟩
      else ⟨Φ' hD'_ne.some, (hΦ'_prop _ hD'_ne.some_mem).1⟩
    have hΦ'_sub_cont : ContinuousOn Φ'_sub D' := by
      rw [continuousOn_iff_continuous_restrict]
      have h1 : Continuous (fun w : D' =>
          (⟨Φ' w.1, (hΦ'_prop w.1 w.2).1⟩ : {y' : P'.T // P'.F.proj y' = b' k})) :=
        Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hΦ'_cont) _
      refine h1.congr fun w => ?_
      simp [Φ'_sub, w.2]
    let f_ext : ℂ → P.T := g_ft ∘ Φ'_sub
    have hf_ext_eq : ∀ w (hw : w ∈ D'),
        f_ext w = fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1 := by
      intro w hw; simp [f_ext, g_ft, Φ'_sub, hw]
    let S_img : Set P.T := f_ext '' D'
    have hS_conn : IsPreconnected S_img :=
      hD'_conn.image f_ext (hg_cont.comp_continuousOn hΦ'_sub_cont)
    have hS_sub : S_img ⊆ W_true ∪ W_false := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hf_ext_eq w hw]
      have hft_W := hO'_W_maps k hk_NW (Φ' w) (hΦ'_prop w hw).2.2 (hΦ'_prop w hw).1
      have hft_proj := fibreTransfer_proj (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1
      have hft_sm := (fibreTransfer_mem_nodalSmooth_iff (hpres_k k) (e (seq k)) (e' k)
        (Φ' w) (hΦ'_prop w hw).1).mpr (hΦ'_prop w hw).2.1
      rcases hfibre_split' (seq k) _ hft_W hft_proj with hnd | ⟨_, h1⟩ | ⟨_, h2⟩
      · exfalso; rw [hnd] at hft_sm
        exact not_mem_smooth_of_node A B hAB hAid (hy_nd_targ (seq k)) hft_sm
      · left; exact ⟨hft_W, h1⟩
      · right; exact ⟨hft_W, h2⟩
    have hS_disj : Disjoint (S_img ∩ W_true) (S_img ∩ W_false) := by
      rw [Set.disjoint_left]
      rintro y ⟨⟨w, hw, rfl⟩, hy1⟩ ⟨_, hy2⟩
      rw [hf_ext_eq w hw] at hy1 hy2
      have hproj := fibreTransfer_proj (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1
      have hmul : (A (fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1)).1 *
          (A (fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1)).2.1 = 0 := by
        have h1 := hAid _ (hW_sub _ hy1.1).1
        rw [hproj] at h1
        have h2 := congrArg Prod.fst h1
        rw [(hB_in_src (seq k)).2.2] at h2
        exact h2.symm
      exact mul_ne_zero hy1.2 hy2.2 hmul
    have hcases : S_img ⊆ W_true ∨ S_img ⊆ W_false := by
      by_cases h1 : (S_img ∩ W_true).Nonempty
      · by_cases h2 : (S_img ∩ W_false).Nonempty
        · exfalso
          obtain ⟨y, hyS, hy1, hy2⟩ := hS_conn W_true W_false hW_true_open hW_false_open hS_sub h1 h2
          exact Set.disjoint_left.mp hS_disj ⟨hyS, hy1⟩ ⟨hyS, hy2⟩
        · left; intro y hy; rcases hS_sub hy with ht | hf
          · exact ht
          · exact absurd ⟨y, hy, hf⟩ h2
      · right; intro y hy; rcases hS_sub hy with ht | hf
        · exact absurd ⟨y, hy, ht⟩ h1
        · exact hf
    rcases hcases with hsub_t | hsub_f
    · refine ⟨true, fun w hw => ?_⟩
      have hy_t : fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1 ∈ W_true := by
        rw [← hf_ext_eq w hw]; exact hsub_t ⟨w, hw, rfl⟩
      have hproj := fibreTransfer_proj (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1
      rcases hfibre_split' (seq k) _ hy_t.1 hproj with hnd | ⟨him, _⟩ | ⟨_, h2⟩
      · exfalso
        have hsm := (fibreTransfer_mem_nodalSmooth_iff (hpres_k k) (e (seq k)) (e' k)
          (Φ' w) (hΦ'_prop w hw).1).mpr (hΦ'_prop w hw).2.1
        rw [hnd] at hsm; exact not_mem_smooth_of_node A B hAB hAid (hy_nd_targ (seq k)) hsm
      · exact him
      · exfalso
        have h1 := hAid _ (hW_sub _ hy_t.1).1; rw [hproj] at h1
        have hm := congrArg Prod.fst h1; rw [(hB_in_src (seq k)).2.2] at hm
        exact mul_ne_zero hy_t.2 h2 hm.symm
    · refine ⟨false, fun w hw => ?_⟩
      have hy_f : fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1 ∈ W_false := by
        rw [← hf_ext_eq w hw]; exact hsub_f ⟨w, hw, rfl⟩
      have hproj := fibreTransfer_proj (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_prop w hw).1
      rcases hfibre_split' (seq k) _ hy_f.1 hproj with hnd | ⟨_, h1⟩ | ⟨him, _⟩
      · exfalso
        have hsm := (fibreTransfer_mem_nodalSmooth_iff (hpres_k k) (e (seq k)) (e' k)
          (Φ' w) (hΦ'_prop w hw).1).mpr (hΦ'_prop w hw).2.1
        rw [hnd] at hsm; exact not_mem_smooth_of_node A B hAB hAid (hy_nd_targ (seq k)) hsm
      · exfalso
        have h2 := hAid _ (hW_sub _ hy_f.1).1; rw [hproj] at h2
        have hm := congrArg Prod.fst h2; rw [(hB_in_src (seq k)).2.2] at hm
        exact mul_ne_zero h1 hy_f.2 hm.symm
      · exact him
  have hinj_m : Function.Injective (fun i : Fin r_add => P'.F.mark (idx_m i) b'0) := by
    intro i₁ i₂ heq
    have h1 := P'.F.distinct b'0 heq
    have h2 : 2 + S₀.r + i₁.val = 2 + S₀.r + i₂.val := congrArg Fin.val h1
    exact Fin.ext (by omega)
  by_cases hy'_sm : y'_0 ∈ NodalSmooth P'
  · -- Case A: `y'_0 ∈ NodalSmooth P'`.
    obtain ⟨Φ', τ', W', B'0, r', hr'_pos, hW'_open, hy'_W', hB'0_open, hb'0_B'0,
      hτ'_hol, hτ'_0, hΦ'_cont, hΦ'_0, hΦ'_inv, hΦ'_prop⟩ :=
      exists_smooth_coords_holo P' y'_0 hy'_sm
    let i_bad : Option (Fin r_add) :=
      if h : ∃ i : Fin r_add, P'.F.mark (idx_m i) b'0 = y'_0 then some h.choose else none
    have hi_good : ∀ i : Fin r_add, i_bad ≠ some i → P'.F.mark (idx_m i) b'0 ≠ y'_0 := by
      intro i hne heq
      have hex : ∃ j : Fin r_add, P'.F.mark (idx_m j) b'0 = y'_0 := ⟨i, heq⟩
      have hbad : i_bad = some hex.choose := dif_pos hex
      have hch : hex.choose = i := hinj_m (hex.choose_spec.trans heq.symm)
      exact hne (hbad.trans (congrArg some hch))
    haveI : T2Space P'.T := P'.geom.total_hausdorff
    have hsep_ex : ∀ i : Fin r_add, ∃ U V : Set P'.T,
        IsOpen U ∧ IsOpen V ∧ y'_0 ∈ U ∧
        (i_bad ≠ some i → P'.F.mark (idx_m i) b'0 ∈ V ∧ Disjoint U V) := by
      intro i
      by_cases hgood : i_bad ≠ some i
      · obtain ⟨U, V, hU, hV, hyU, hmV, hUV⟩ := t2_separation (hi_good i hgood).symm
        exact ⟨U, V, hU, hV, hyU, fun _ => ⟨hmV, hUV⟩⟩
      · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.mem_univ _, fun h => absurd h hgood⟩
    choose U_sep V_sep hU_sep_open hV_sep_open hy'_U_sep hsep_prop using hsep_ex
    let U_good : Set P'.T := O'_W ∩ W' ∩ ⋂ i : Fin r_add, U_sep i
    have hU_good_open : IsOpen U_good :=
      (hO'_W_open.inter hW'_open).inter (isOpen_iInter_of_finite hU_sep_open)
    have hy'_U_good : y'_0 ∈ U_good := ⟨⟨hy'_OW, hy'_W'⟩, Set.mem_iInter.mpr hy'_U_sep⟩
    have hpre_nhds : (fun q : P'.B × ℂ => Φ' q.1 q.2) ⁻¹' U_good ∈ 𝓝 (b'0, (0 : ℂ)) := by
      have hΦ'_cont' : ContinuousAt (fun q : P'.B × ℂ => Φ' q.1 q.2) (b'0, 0) := by rwa [hy'_fib] at hΦ'_cont
      have hΦ'_0' : Φ' b'0 0 = y'_0 := by rwa [hy'_fib] at hΦ'_0
      exact hΦ'_cont' (hU_good_open.mem_nhds (by show Φ' b'0 0 ∈ U_good; rwa [hΦ'_0']))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
    obtain ⟨B_sub, hB_sub_nhds, D_sub, hD_sub_nhds, hBD_sub⟩ := hpre_nhds
    obtain ⟨B_open, hB_open_sub, hB_open, hb'0_B⟩ := mem_nhds_iff.mp hB_sub_nhds
    obtain ⟨r₁', hr₁'_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hD_sub_nhds
    let r₁ : ℝ := min r' r₁'
    have hr₁ : 0 < r₁ := lt_min hr'_pos hr₁'_pos
    let B₁ : Set P'.B := B'_disj ∩ B'0 ∩ B_open ∩
      ⋂ i : Fin r_add, if i_bad ≠ some i then P'.F.mark (idx_m i) ⁻¹' V_sep i else Set.univ
    have hB₁_open : IsOpen B₁ := by
      refine ((hB'_disj_open.inter hB'0_open).inter hB_open).inter
        (isOpen_iInter_of_finite fun i => ?_)
      split_ifs
      · exact (hV_sep_open i).preimage (P'.F.mark_continuous _)
      · exact isOpen_univ
    have hb'0_B₁ : b'0 ∈ B₁ := by
      refine ⟨⟨⟨hb'0_disj, hy'_fib ▸ hb'0_B'0⟩, hb'0_B⟩, Set.mem_iInter.mpr fun i => ?_⟩
      split_ifs with hgood
      · exact (hsep_prop i hgood).1
      · trivial
    obtain ⟨δ, hδ_pos, hδ_lt, hη_small⟩ := exists_delta_of_r_pos hr₁
    let O'_small : Set P'.T := {y' ∈ W' | P'.F.proj y' ∈ B₁ ∧ τ' y' ∈ Metric.ball (0 : ℂ) δ}
    have hO'_small_open : IsOpen O'_small := by
      have h1 : IsOpen (W' ∩ τ' ⁻¹' Metric.ball (0 : ℂ) δ) :=
        hτ'_hol.continuousOn.isOpen_inter_preimage hW'_open Metric.isOpen_ball
      have h2 := h1.inter (hB₁_open.preimage P'.F.proj_continuous)
      convert h2 using 1
      ext y'; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
    have hy'_small : y'_0 ∈ O'_small := ⟨hy'_W', hy'_fib ▸ hb'0_B₁, by
      rw [hτ'_0]; exact Metric.mem_ball_self hδ_pos⟩
    refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small hφ' ?_
    filter_upwards [eventually_ge_atTop N_W, hb' (hB₁_open.mem_nhds hb'0_B₁)] with k hk_NW hk_B₁
    have hΦ'_k := hΦ'_prop (b' k) hk_B₁.1.1.2
    have hr₁_sub_r' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r' :=
      Metric.ball_subset_ball (min_le_left r' r₁')
    have hr₁_sub_r₁' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₁' :=
      Metric.ball_subset_ball (min_le_right r' r₁')
    have hmaps_U : ∀ w ∈ Metric.ball (0 : ℂ) r₁, Φ' (b' k) w ∈ U_good := fun w hw =>
      hBD_sub (Set.mk_mem_prod (hB_open_sub hk_B₁.1.2) (hball_sub (hr₁_sub_r₁' hw)))
    obtain ⟨flg, hmaps_flg⟩ := hbranch_of_conn k hk_NW (convex_ball 0 r₁).isPreconnected
      ⟨0, Metric.mem_ball_self hr₁⟩ (hΦ'_k.2.1.continuousOn.mono hr₁_sub_r')
      (fun w hw => ⟨(hΦ'_k.1 w (hr₁_sub_r' hw)).1, (hΦ'_k.1 w (hr₁_sub_r' hw)).2.1,
        (hmaps_U w hw).1.1⟩)
    obtain ⟨f_k, hf_diff, hf_inj, hf_sub, _, hf_omit, hf_act⟩ :=
      transfer_chart_to_source (hpres_k k) hP hP' (hstab_b (seq k)) (hstab'_b k)
        (e (seq k)) (e' k) (isOpen_annulus 0 R₀) (hτ_hol flg)
        (hΨ_hol flg (seq k)) (hΨ_inj flg (seq k)) (hΨ_prop flg (seq k))
        (hσ_b_eq flg (seq k))
        Metric.isOpen_ball (hΦ'_k.2.1.mono hr₁_sub_r') (hΦ'_k.2.2.mono hr₁_sub_r')
        (fun w hw => ⟨(hΦ'_k.1 w (hr₁_sub_r' hw)).1, (hΦ'_k.1 w (hr₁_sub_r' hw)).2.1⟩)
        hmaps_flg
    have hmu_le : chartActivityMeasure (S₀.rep (φ (seq k))).1.2 (annulus 0 R₀) (σ_b flg (seq k))
        (f_k '' Metric.ball (0 : ℂ) δ) ≤ ENNReal.ofReal (m₀ / 2 + h / 8) := by
      have h1 := hbound_disc flg (seq k) i_bad hδ_pos hδ_lt hη_small hf_diff hf_inj hf_sub
        (fun i hflg hgood =>
          hf_omit (idx_m i) (mark_z (seq k) i) (hmark_ann (seq k) i)
            (by
              rintro ⟨w, hw, heq⟩
              have hmV : P'.F.mark (idx_m i) (b' k) ∈ V_sep i := by
                have hi := Set.mem_iInter.mp hk_B₁.2 i
                simpa [hgood] using hi
              exact Set.disjoint_left.mp (hsep_prop i hgood).2
                (Set.mem_iInter.mp (hmaps_U w hw).2 i) (heq ▸ hmV))
            (by rw [hmark_pos k i, hflg]))
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      cases flg <;> linarith only [hB_nonneg true, hB_nonneg false, hB_sum]
    have hsub_set :
        {w : (S''.rep (φ' k)).1.2.tree.Preimage | (S''.L (φ' k)).point w ∈ P'.total '' O'_small} ⊆
        {w : (S''.rep (φ' k)).1.2.tree.Preimage | ∃ t ∈ Metric.ball (0 : ℂ) δ,
          (S''.L (φ' k)).point w = P'.total (Φ' (b' k) t)} := by
      rintro w ⟨y', hy'_s, htot_eq⟩
      have hproj_eq : P'.F.proj y' = b' k :=
        proj_eq_of_total_eq_intoUniversal (S''.L (φ' k)).markedCurve P' hP'_top hB'_disj
          hk_B₁.1.1.1 (e' k) hy'_s.2.1.1.1.1 htot_eq
      refine ⟨τ' y', hy'_s.2.2, ?_⟩
      rw [← htot_eq]; congr 1
      rw [← hproj_eq, hΦ'_inv y' hy'_s.1]
    exact (floerActivityOn_mono _ hsub_set).trans
      ((hf_act (Metric.ball 0 δ) Metric.isOpen_ball (Metric.ball_subset_ball hδ_lt.le)).le.trans hmu_le)
  · -- Case B: `y'_0 ∉ NodalSmooth P'`.
    have hg'_stab : stableRange 0 (2 + S'.r) := by unfold stableRange; have := S'.r_pos; omega
    obtain ⟨md', A', B', R'₀, hR'₀_pos, hy'_A', hA'0, hA'B', hA'_hol, hA's_hol,
      hB'_hol, hB's_hol, hA'id, hA'ball, hB'ball⟩ :=
      node_chart_setup hg'_stab P' hP' y'_0 hy'_sm
    haveI : T2Space P'.T := P'.geom.total_hausdorff
    have hsep_ex : ∀ i : Fin r_add, ∃ U V : Set P'.T,
        IsOpen U ∧ IsOpen V ∧ y'_0 ∈ U ∧ P'.F.mark (idx_m i) b'0 ∈ V ∧ Disjoint U V := fun i =>
      t2_separation (fun h => hy'_sm (h ▸ mark_mem_nodalSmooth P' b'0 (idx_m i)))
    choose U_sep V_sep hU_sep_open hV_sep_open hy'_U_sep hm_V_sep hUV_sep using hsep_ex
    let U_good : Set P'.T := O'_W ∩ A'.source ∩ ⋂ i : Fin r_add, U_sep i
    have hU_good_open : IsOpen U_good :=
      (hO'_W_open.inter A'.open_source).inter (isOpen_iInter_of_finite hU_sep_open)
    have hy'_U_good : y'_0 ∈ U_good := ⟨⟨hy'_OW, hy'_A'⟩, Set.mem_iInter.mpr hy'_U_sep⟩
    have hA's_pre : A'.symm ⁻¹' U_good ∈ 𝓝 (0 : ℂ × ℂ × (Fin md' → ℂ)) := by
      have h0A' : (0 : ℂ × ℂ × (Fin md' → ℂ)) ∈ A'.target := by
        have := A'.map_source hy'_A'; rwa [hA'0] at this
      have hcont0 : ContinuousAt A'.symm 0 :=
        A'.continuousOn_symm.continuousAt (A'.open_target.mem_nhds h0A')
      exact hcont0 (hU_good_open.mem_nhds (by
        show A'.symm 0 ∈ U_good; rw [← hA'0, A'.left_inv hy'_A']; exact hy'_U_good))
    obtain ⟨r_u, hr_u, hru_sub⟩ := Metric.mem_nhds_iff.mp hA's_pre
    let r₁ : ℝ := min R'₀ r_u
    have hr₁ : 0 < r₁ := lt_min hR'₀_pos hr_u
    obtain ⟨δ, hδ_pos, hδ_lt, hη_small⟩ := exists_delta_of_r_pos hr₁
    let B₁ : Set P'.B := B'_disj ∩ B'.source ∩
      (B'.source ∩ B' ⁻¹' {p | ‖p.1‖ < δ * r₁ ∧ ‖p.2‖ < r₁}) ∩
      ⋂ i : Fin r_add, P'.F.mark (idx_m i) ⁻¹' V_sep i
    have hB₁_open : IsOpen B₁ := by
      refine ((hB'_disj_open.inter B'.open_source).inter ?_).inter
        (isOpen_iInter_of_finite fun i => (hV_sep_open i).preimage (P'.F.mark_continuous _))
      exact B'.continuousOn.isOpen_inter_preimage B'.open_source
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
    have hb'0_B' : b'0 ∈ B'.source := hy'_fib ▸ hA'B' hy'_A'
    have hB'0 : B' b'0 = 0 := by
      have h1 := hA'id y'_0 hy'_A'; rw [hy'_fib, hA'0] at h1; simpa using h1
    have hb'0_B₁ : b'0 ∈ B₁ := by
      refine ⟨⟨⟨hb'0_disj, hb'0_B'⟩, hb'0_B', ?_⟩, Set.mem_iInter.mpr hm_V_sep⟩
      show ‖(B' b'0).1‖ < δ * r₁ ∧ ‖(B' b'0).2‖ < r₁
      rw [hB'0]; exact ⟨by simpa using mul_pos hδ_pos hr₁, by simpa using hr₁⟩
    let O'_small : Set P'.T := {y' ∈ A'.source |
      ‖(A' y').1‖ < δ ∧ ‖(A' y').2.1‖ < δ ∧ ‖(A' y').2.2‖ < r₁ ∧ P'.F.proj y' ∈ B₁}
    have hO'_small_open : IsOpen O'_small := by
      have h1 : IsOpen (A'.source ∩ A' ⁻¹'
          ({v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.1‖ < δ} ∩
            ({v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.2.1‖ < δ} ∩
              {v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.2.2‖ < r₁}))) :=
        A'.continuousOn.isOpen_inter_preimage A'.open_source
          ((isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const (y := δ))).inter
            ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) (continuous_const (y := δ))).inter
              (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) (continuous_const (y := r₁)))))
      have h2 := h1.inter (hB₁_open.preimage P'.F.proj_continuous)
      have heq : O'_small =
          (A'.source ∩ A' ⁻¹'
            ({v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.1‖ < δ} ∩
              ({v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.2.1‖ < δ} ∩
                {v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.2.2‖ < r₁}))) ∩
          P'.F.proj ⁻¹' B₁ := by
        ext y'
        simp only [O'_small, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
        tauto
      rw [heq]
      exact h2
    have hy'_small : y'_0 ∈ O'_small := ⟨hy'_A', by rw [hA'0]; simpa using hδ_pos,
      by rw [hA'0]; simpa using hδ_pos, by rw [hA'0]; simpa using hr₁, hy'_fib ▸ hb'0_B₁⟩
    have hpolydisc_U : ∀ v : ℂ × ℂ × (Fin md' → ℂ),
        ‖v.1‖ < r₁ → ‖v.2.1‖ < r₁ → ‖v.2.2‖ < r₁ →
        v ∈ A'.target ∧ A'.symm v ∈ U_good := by
      intro v hv1 hv2 hv3
      have htarg : v ∈ A'.target :=
        hA'ball v (hv1.trans_le (min_le_left _ _)) (hv2.trans_le (min_le_left _ _))
          (hv3.trans_le (min_le_left _ _))
      have hnorm : ‖v‖ < r_u := by
        have h1 : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by simp [Prod.norm_def]
        rw [h1]
        exact max_lt (hv1.trans_le (min_le_right _ _))
          (max_lt (hv2.trans_le (min_le_right _ _)) (hv3.trans_le (min_le_right _ _)))
      exact ⟨htarg, hru_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)⟩
    by_cases hfreq_nz' : ∃ᶠ k in atTop, (B' (b' k)).1 ≠ 0
    · -- Subcase B1: Smoothing node in `P'`.
      obtain ⟨ψ_nz, hψ_nz, hnz'⟩ := Filter.extraction_of_frequently_atTop hfreq_nz'
      refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small
        (hφ'.comp hψ_nz) ?_
      filter_upwards [hψ_nz.tendsto_atTop (eventually_ge_atTop N_W),
        (hb'.comp hψ_nz.tendsto_atTop) (hB₁_open.mem_nhds hb'0_B₁)] with j hj_NW hj_B₁
      set k := ψ_nz j
      set t' : ℂ := (B' (b' k)).1
      set s' : Fin md' → ℂ := (B' (b' k)).2
      set c' : ℝ := ‖t'‖
      have hc'_pos : 0 < c' := norm_pos_iff.mpr (hnz' j)
      have hc'_lt : c' < δ * r₁ := hj_B₁.1.2.2.1
      have hs'_lt : ‖s'‖ < r₁ := hj_B₁.1.2.2.2
      let Φ'_k : ℂ → P'.T := fun w => A'.symm (w, t' / w, s')
      have hΦ'_targ : ∀ w ∈ annulus c' r₁,
          (w, t' / w, s') ∈ A'.target ∧ Φ'_k w ∈ U_good := by
        intro w hw
        have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (div_nonneg hc'_pos.le hr₁.le) hw.1
        have hdiv : ‖t' / w‖ < r₁ := by
          rw [norm_div, div_lt_iff₀ hw_pos]
          have := (div_lt_iff₀ hr₁).mp hw.1
          linarith only [this]
        exact hpolydisc_U (w, t' / w, s') hw.2 hdiv hs'_lt
      have hΦ'_prop : ∀ w ∈ annulus c' r₁,
          P'.F.proj (Φ'_k w) = b' k ∧ Φ'_k w ∈ NodalSmooth P' ∧ Φ'_k w ∈ O'_W := by
        intro w hw
        have htarg := (hΦ'_targ w hw).1
        have hsrc : Φ'_k w ∈ A'.source := A'.map_target htarg
        have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg hc'_pos.le hr₁.le) hw.1)
        have hproj : P'.F.proj (Φ'_k w) = b' k := by
          have hBeq : B' (P'.F.proj (Φ'_k w)) = B' (b' k) := by
            rw [hA'id _ hsrc, A'.right_inv htarg]
            ext; exact mul_div_cancel₀ t' hw_ne; rfl
          exact B'.injOn (hA'B' hsrc) hj_B₁.1.1.2 hBeq
        exact ⟨hproj,
          mem_smooth_of_node P' A' B' hA'B' hA's_hol hB'_hol hB's_hol hA'id htarg (Or.inl hw_ne),
          (hΦ'_targ w hw).2.1.1⟩
      have hΦ'_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S'.r)) ω Φ'_k (annulus c' r₁) := by
        have hinv : ContDiffOn ℂ ω (fun w : ℂ => t' / w) (annulus c' r₁) := fun w hw => by
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg hc'_pos.le hr₁.le) hw.1)
          exact (contDiffAt_const.div contDiffAt_id hw_ne).contDiffWithinAt
        exact hA's_hol.comp (contDiffOn_id.prod (hinv.prod contDiffOn_const)).contMDiffOn
          (fun w hw => (hΦ'_targ w hw).1)
      have hΦ'_inj : Set.InjOn Φ'_k (annulus c' r₁) := fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := congrArg (fun y => (A' y).1) heq
        dsimp only [Φ'_k] at h1
        rw [A'.right_inv (hΦ'_targ w₁ hw₁).1, A'.right_inv (hΦ'_targ w₂ hw₂).1] at h1
        exact h1
      have hann_ne : (annulus c' r₁).Nonempty := by
        have hc_div : c' / r₁ < r₁ := by rw [div_lt_iff₀ hr₁]; nlinarith only [hc'_lt, hδ_lt, hr₁]
        refine ⟨(((c' / r₁ + r₁) / 2 : ℝ) : ℂ), ?_⟩
        have hpos : 0 < (c' / r₁ + r₁) / 2 := by positivity
        rw [annulus, Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        constructor <;> linarith only [hc_div]
      obtain ⟨flg, hmaps_flg⟩ := hbranch_of_conn k hj_NW
        (isConnected_annulus hc'_pos.le hr₁ hann_ne).isPreconnected hann_ne
        hΦ'_hol.continuousOn hΦ'_prop
      obtain ⟨f_k, hf_diff, hf_inj, hf_sub, _, hf_omit, hf_act⟩ :=
        transfer_chart_to_source (hpres_k k) hP hP' (hstab_b (seq k)) (hstab'_b k)
          (e (seq k)) (e' k) (isOpen_annulus 0 R₀) (hτ_hol flg)
          (hΨ_hol flg (seq k)) (hΨ_inj flg (seq k)) (hΨ_prop flg (seq k))
          (hσ_b_eq flg (seq k))
          (isOpen_annulus c' r₁) hΦ'_hol hΦ'_inj
          (fun w hw => ⟨(hΦ'_prop w hw).1, (hΦ'_prop w hw).2.1⟩)
          hmaps_flg
      have hmu_le : chartActivityMeasure (S₀.rep (φ (seq k))).1.2 (annulus 0 R₀) (σ_b flg (seq k))
          (f_k '' annulus c' δ) ≤ ENNReal.ofReal (m₀ / 2 + h / 8) := by
        have h1 := hbound_ann flg (seq k) hc'_pos.le hδ_pos hδ_lt hη_small hf_diff hf_inj hf_sub
          (fun i hflg =>
            hf_omit (idx_m i) (mark_z (seq k) i) (hmark_ann (seq k) i)
              (by
                rintro ⟨w, hw, heq⟩
                exact Set.disjoint_left.mp (hUV_sep i)
                  (Set.mem_iInter.mp (hΦ'_targ w hw).2.2 i)
                  (heq ▸ Set.mem_iInter.mp hj_B₁.2 i))
              (by rw [hmark_pos k i, hflg]))
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        cases flg <;> linarith only [hB_nonneg true, hB_nonneg false, hB_sum]
      have hsub_set :
          {w : (S''.rep (φ' k)).1.2.tree.Preimage | (S''.L (φ' k)).point w ∈ P'.total '' O'_small} ⊆
          {w : (S''.rep (φ' k)).1.2.tree.Preimage | ∃ z ∈ annulus c' δ,
            (S''.L (φ' k)).point w = P'.total (Φ'_k z)} := by
        rintro w ⟨y', hy'_s, htot_eq⟩
        have hproj_eq : P'.F.proj y' = b' k :=
          proj_eq_of_total_eq_intoUniversal (S''.L (φ' k)).markedCurve P' hP'_top hB'_disj
            hj_B₁.1.1.1 (e' k) hy'_s.2.2.2.2.1.1.1 htot_eq
        have hBeq : ((A' y').1 * (A' y').2.1, (A' y').2.2) = (t', s') := by
          rw [← hA'id y' hy'_s.1, hproj_eq]
        have hmul : (A' y').1 * (A' y').2.1 = t' := congrArg Prod.fst hBeq
        have hs_eq : (A' y').2.2 = s' := (Prod.ext_iff.mp hBeq).2
        have hz_ne : (A' y').1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact (hnz' j) hmul.symm
        have hz_ann : (A' y').1 ∈ annulus c' δ := by
          refine ⟨?_, hy'_s.2.1⟩
          rw [div_lt_iff₀ hδ_pos]
          have h1 : ‖(A' y').1‖ * ‖(A' y').2.1‖ = c' := by rw [← norm_mul, hmul]
          have h2 : 0 < ‖(A' y').1‖ := norm_pos_iff.mpr hz_ne
          nlinarith only [hy'_s.2.2.1, h1, h2]
        refine ⟨(A' y').1, hz_ann, ?_⟩
        rw [← htot_eq]; congr 1
        have hdiv : t' / (A' y').1 = (A' y').2.1 := by rw [← hmul, mul_div_cancel_left₀ _ hz_ne]
        show y' = A'.symm ((A' y').1, t' / (A' y').1, s')
        rw [hdiv, ← hs_eq, A'.left_inv hy'_s.1]
      exact (floerActivityOn_mono _ hsub_set).trans
        ((hf_act (annulus c' δ) (isOpen_annulus c' δ)
          (annulus_mono hc'_pos.le hδ_pos hδ_lt.le)).le.trans hmu_le)
    · -- Subcase B2: Persistent node in `P'` (`∀ᶠ k, (B' (b' k)).1 = 0`).
      have hev_zero' : ∀ᶠ k in atTop, (B' (b' k)).1 = 0 := by simpa [Filter.Frequently] using hfreq_nz'
      refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small hφ' ?_
      filter_upwards [eventually_ge_atTop N_W, hb' (hB₁_open.mem_nhds hb'0_B₁), hev_zero'] with
        k hk_NW hk_B₁ hk_z'
      set s' : Fin md' → ℂ := (B' (b' k)).2
      have hs'_lt : ‖s'‖ < r₁ := hk_B₁.1.2.2.2
      let y'_nd : P'.T := A'.symm (0, 0, s')
      have hy'_nd_targ : ((0 : ℂ), (0 : ℂ), s') ∈ A'.target ∧ y'_nd ∈ U_good :=
        hpolydisc_U (0, 0, s') (by simpa using hr₁) (by simpa using hr₁) hs'_lt
      have hy'_nd_proj : P'.F.proj y'_nd = b' k := by
        have hsrc : y'_nd ∈ A'.source := A'.map_target hy'_nd_targ.1
        have hBeq : B' (P'.F.proj y'_nd) = B' (b' k) := by
          rw [hA'id _ hsrc, A'.right_inv hy'_nd_targ.1]; ext <;> simp [hk_z', s']
        exact B'.injOn (hA'B' hsrc) hk_B₁.1.1.2 hBeq
      have hft_nd : fibreTransfer (hpres_k k) (e (seq k)) (e' k) y'_nd hy'_nd_proj = y_nd (seq k) := by
        have hW_nd := hO'_W_maps k hk_NW y'_nd hy'_nd_targ.2.1.1 hy'_nd_proj
        have hproj_nd := fibreTransfer_proj (hpres_k k) (e (seq k)) (e' k) y'_nd hy'_nd_proj
        have hnsm : fibreTransfer (hpres_k k) (e (seq k)) (e' k) y'_nd hy'_nd_proj ∉ NodalSmooth P := by
          rw [fibreTransfer_mem_nodalSmooth_iff]
          exact not_mem_smooth_of_node A' B' hA'B' hA'id hy'_nd_targ.1
        rcases hfibre_split' (seq k) _ hW_nd hproj_nd with hnd | ⟨⟨z, hz, hz_eq⟩, _⟩ | ⟨⟨z, hz, hz_eq⟩, _⟩
        · exact hnd
        · exact absurd (hz_eq ▸ (hΨ_prop true (seq k) z hz).2.1) hnsm
        · exact absurd (hz_eq ▸ (hΨ_prop false (seq k) z hz).2.1) hnsm
      let Φ'_1 : ℂ → P'.T := fun w => A'.symm (w, 0, s')
      let Φ'_2 : ℂ → P'.T := fun w => A'.symm (0, w, s')
      have hΦ'_1_targ : ∀ w ∈ annulus 0 r₁, (w, (0 : ℂ), s') ∈ A'.target ∧ Φ'_1 w ∈ U_good :=
        fun w hw => hpolydisc_U (w, 0, s') hw.2 (by simpa using hr₁) hs'_lt
      have hΦ'_2_targ : ∀ w ∈ annulus 0 r₁, ((0 : ℂ), w, s') ∈ A'.target ∧ Φ'_2 w ∈ U_good :=
        fun w hw => hpolydisc_U (0, w, s') (by simpa using hr₁) hw.2 hs'_lt
      have hΦ'_1_prop : ∀ w ∈ annulus 0 r₁,
          P'.F.proj (Φ'_1 w) = b' k ∧ Φ'_1 w ∈ NodalSmooth P' ∧ Φ'_1 w ∈ O'_W := by
        intro w hw
        have htarg := (hΦ'_1_targ w hw).1
        have hsrc : Φ'_1 w ∈ A'.source := A'.map_target htarg
        have hw_ne : w ≠ 0 := norm_pos_iff.mp (by simpa [annulus] using hw.1)
        have hproj : P'.F.proj (Φ'_1 w) = b' k := by
          have hBeq : B' (P'.F.proj (Φ'_1 w)) = B' (b' k) := by
            rw [hA'id _ hsrc, A'.right_inv htarg]; ext <;> simp [hk_z', s']
          exact B'.injOn (hA'B' hsrc) hk_B₁.1.1.2 hBeq
        exact ⟨hproj,
          mem_smooth_of_node P' A' B' hA'B' hA's_hol hB'_hol hB's_hol hA'id htarg (Or.inl hw_ne),
          (hΦ'_1_targ w hw).2.1.1⟩
      have hΦ'_2_prop : ∀ w ∈ annulus 0 r₁,
          P'.F.proj (Φ'_2 w) = b' k ∧ Φ'_2 w ∈ NodalSmooth P' ∧ Φ'_2 w ∈ O'_W := by
        intro w hw
        have htarg := (hΦ'_2_targ w hw).1
        have hsrc : Φ'_2 w ∈ A'.source := A'.map_target htarg
        have hw_ne : w ≠ 0 := norm_pos_iff.mp (by simpa [annulus] using hw.1)
        have hproj : P'.F.proj (Φ'_2 w) = b' k := by
          have hBeq : B' (P'.F.proj (Φ'_2 w)) = B' (b' k) := by
            rw [hA'id _ hsrc, A'.right_inv htarg]; ext <;> simp [hk_z', s']
          exact B'.injOn (hA'B' hsrc) hk_B₁.1.1.2 hBeq
        exact ⟨hproj,
          mem_smooth_of_node P' A' B' hA'B' hA's_hol hB'_hol hB's_hol hA'id htarg (Or.inr hw_ne),
          (hΦ'_2_targ w hw).2.1.1⟩
      have hΦ'_1_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S'.r)) ω Φ'_1 (annulus 0 r₁) :=
        hA's_hol.comp (contDiff_id.prod (contDiff_const.prod contDiff_const)).contMDiff.contMDiffOn
          (fun w hw => (hΦ'_1_targ w hw).1)
      have hΦ'_2_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S'.r)) ω Φ'_2 (annulus 0 r₁) :=
        hA's_hol.comp (contDiff_const.prod (contDiff_id.prod contDiff_const)).contMDiff.contMDiffOn
          (fun w hw => (hΦ'_2_targ w hw).1)
      have hΦ'_1_inj : Set.InjOn Φ'_1 (annulus 0 r₁) := fun w₁ hw₁ w₂ hw₂ h => by
        have h1 := congrArg (fun y => (A' y).1) h; dsimp only [Φ'_1] at h1
        rw [A'.right_inv (hΦ'_1_targ w₁ hw₁).1, A'.right_inv (hΦ'_1_targ w₂ hw₂).1] at h1; exact h1
      have hΦ'_2_inj : Set.InjOn Φ'_2 (annulus 0 r₁) := fun w₁ hw₁ w₂ hw₂ h => by
        have h1 := congrArg (fun y => (A' y).2.1) h; dsimp only [Φ'_2] at h1
        rw [A'.right_inv (hΦ'_2_targ w₁ hw₁).1, A'.right_inv (hΦ'_2_targ w₂ hw₂).1] at h1; exact h1
      have hann_ne : (annulus 0 r₁).Nonempty := ⟨((r₁ / 2 : ℝ) : ℂ), by
        rw [annulus, zero_div, Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        constructor <;> linarith only [hr₁]⟩
      obtain ⟨flg₁, hmaps₁⟩ := hbranch_of_conn k hk_NW
        (isConnected_annulus le_rfl hr₁ hann_ne).isPreconnected hann_ne
        hΦ'_1_hol.continuousOn hΦ'_1_prop
      obtain ⟨flg₂, hmaps₂⟩ := hbranch_of_conn k hk_NW
        (isConnected_annulus le_rfl hr₁ hann_ne).isPreconnected hann_ne
        hΦ'_2_hol.continuousOn hΦ'_2_prop
      obtain ⟨f₁, hf₁_diff, hf₁_inj, hf₁_sub, hf₁_eq, hf₁_omit, hf₁_act⟩ :=
        transfer_chart_to_source (hpres_k k) hP hP' (hstab_b (seq k)) (hstab'_b k)
          (e (seq k)) (e' k) (isOpen_annulus 0 R₀) (hτ_hol flg₁)
          (hΨ_hol flg₁ (seq k)) (hΨ_inj flg₁ (seq k)) (hΨ_prop flg₁ (seq k))
          (hσ_b_eq flg₁ (seq k))
          (isOpen_annulus 0 r₁) hΦ'_1_hol hΦ'_1_inj
          (fun w hw => ⟨(hΦ'_1_prop w hw).1, (hΦ'_1_prop w hw).2.1⟩)
          hmaps₁
      obtain ⟨f₂, hf₂_diff, hf₂_inj, hf₂_sub, hf₂_eq, hf₂_omit, hf₂_act⟩ :=
        transfer_chart_to_source (hpres_k k) hP hP' (hstab_b (seq k)) (hstab'_b k)
          (e (seq k)) (e' k) (isOpen_annulus 0 R₀) (hτ_hol flg₂)
          (hΨ_hol flg₂ (seq k)) (hΨ_inj flg₂ (seq k)) (hΨ_prop flg₂ (seq k))
          (hσ_b_eq flg₂ (seq k))
          (isOpen_annulus 0 r₁) hΦ'_2_hol hΦ'_2_inj
          (fun w hw => ⟨(hΦ'_2_prop w hw).1, (hΦ'_2_prop w hw).2.1⟩)
          hmaps₂
      -- Opposite-branch dichotomy: `flg₁ ≠ flg₂` by `not_disjoint_images_of_tendsto_zero`!
      have hflg_ne : flg₁ ≠ flg₂ := by
        intro heq_flg
        subst heq_flg
        let g_ft : {y' : P'.T // P'.F.proj y' = b' k} → P.T := fun y' =>
          fibreTransfer (hpres_k k) (e (seq k)) (e' k) y'.1 y'.2
        have hg_cont : Continuous g_ft := by
          have hcast_cont : Continuous (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k))) :=
            (by rintro _ _ rfl; exact continuous_id :
              ∀ (P₁ P₂ : FloerCurvePresentation (S₀.rep (φ (seq k))).1.2.tree) (h : P₁ = P₂),
                Continuous (cast (congrArg (fun q => q.marked.curve.C) h))) _ _ (hpres_k k)
          exact continuous_subtype_val.comp ((P.realise (b (seq k))).continuous.comp
            ((markedCurveIso_hom_continuous (e (seq k)).symm).comp
              (hcast_cont.comp ((markedCurveIso_hom_continuous (e' k)).comp (P'.realise (b' k)).symm.continuous))))
        have hτ_cont_nd : ContinuousAt (τ_b flg₁) (y_nd (seq k)) :=
          (hτ_hol flg₁).continuousOn.continuousAt
            (hW_open.mem_nhds (hW_of_coord (seq k) (0, 0, (B (b (seq k))).2)
              (by simpa using hR₀_pos) (by simpa using hR₀_pos) rfl))
        have hτ_nd_zero : τ_b flg₁ (y_nd (seq k)) = 0 := by
          cases flg₁
          · show (A (y_nd (seq k))).2.1 = 0; rw [A.right_inv (hy_nd_targ (seq k))]
          · show (A (y_nd (seq k))).1 = 0; rw [A.right_inv (hy_nd_targ (seq k))]
        have hft_tend : ∀ (Φ' : ℂ → P'.T)
            (hΦ'_t : Tendsto Φ' (𝓝[≠] (0 : ℂ)) (𝓝 y'_nd))
            (hΦ'_p : ∀ w ∈ annulus 0 r₁, P'.F.proj (Φ' w) = b' k)
            (f : ℂ → ℂ)
            (hf_eq_ft : ∀ w (hw : w ∈ annulus 0 r₁),
              Ψ_b flg₁ (seq k) (f w) = fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ' w) (hΦ'_p w hw))
            (hf_s : f '' annulus 0 r₁ ⊆ annulus 0 R₀),
            Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          intro Φ' hΦ'_t hΦ'_p f hf_eq_ft hf_s
          have hann_mem : annulus 0 r₁ ∈ 𝓝[≠] (0 : ℂ) := by
            rw [annulus_zero_eq_ball_sdiff]
            exact Filter.inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)))
              self_mem_nhdsWithin
          let Φ'_sub : ℂ → {y' : P'.T // P'.F.proj y' = b' k} := fun w =>
            if h : P'.F.proj (Φ' w) = b' k then ⟨Φ' w, h⟩ else ⟨y'_nd, hy'_nd_proj⟩
          have hsub_tend : Tendsto Φ'_sub (𝓝[≠] (0 : ℂ)) (𝓝 ⟨y'_nd, hy'_nd_proj⟩) := by
            rw [tendsto_subtype_rng]
            exact hΦ'_t.congr' (Filter.mem_of_superset hann_mem fun w hw => by simp [Φ'_sub, hΦ'_p w hw])
          have hcomp : Tendsto (fun w => τ_b flg₁ (g_ft (Φ'_sub w))) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
            have h1 : ContinuousAt (fun u => τ_b flg₁ (g_ft u)) ⟨y'_nd, hy'_nd_proj⟩ :=
              hτ_cont_nd.comp_of_eq hg_cont.continuousAt hft_nd
            have h2 := h1.tendsto.comp hsub_tend
            change Tendsto (fun w => τ_b flg₁ (g_ft (Φ'_sub w))) (𝓝[≠] (0 : ℂ))
              (𝓝 (τ_b flg₁ (g_ft ⟨y'_nd, hy'_nd_proj⟩))) at h2
            rwa [show g_ft ⟨y'_nd, hy'_nd_proj⟩ = y_nd (seq k) from hft_nd, hτ_nd_zero] at h2
          refine hcomp.congr' (Filter.mem_of_superset hann_mem fun w hw => ?_)
          have hp := hΦ'_p w hw
          have hgeq : g_ft (Φ'_sub w) = Ψ_b flg₁ (seq k) (f w) := by
            simp only [Φ'_sub, dif_pos hp]; exact (hf_eq_ft w hw).symm
          change τ_b flg₁ (g_ft (Φ'_sub w)) = f w
          rw [hgeq, (hΨ_prop flg₁ (seq k) (f w) (hf_s ⟨w, hw, rfl⟩)).2.2.2]
        have hΦ'_1_tend : Tendsto Φ'_1 (𝓝[≠] (0 : ℂ)) (𝓝 y'_nd) := by
          have hcont0 := A'.continuousOn_symm.continuousAt (A'.open_target.mem_nhds hy'_nd_targ.1)
          have harg : ContinuousAt (fun w : ℂ => (w, (0 : ℂ), s')) 0 :=
            continuousAt_id.prod (continuousAt_const.prod continuousAt_const)
          exact (hcont0.comp_of_eq harg rfl).tendsto.mono_left nhdsWithin_le_nhds
        have hΦ'_2_tend : Tendsto Φ'_2 (𝓝[≠] (0 : ℂ)) (𝓝 y'_nd) := by
          have hcont0 := A'.continuousOn_symm.continuousAt (A'.open_target.mem_nhds hy'_nd_targ.1)
          have harg : ContinuousAt (fun w : ℂ => ((0 : ℂ), w, s')) 0 :=
            continuousAt_const.prod (continuousAt_id.prod continuousAt_const)
          exact (hcont0.comp_of_eq harg rfl).tendsto.mono_left nhdsWithin_le_nhds
        have ht1 := hft_tend Φ'_1 hΦ'_1_tend (fun w hw => (hΦ'_1_prop w hw).1) f₁ hf₁_eq hf₁_sub
        have ht2 := hft_tend Φ'_2 hΦ'_2_tend (fun w hw => (hΦ'_2_prop w hw).1) f₂ hf₂_eq hf₂_sub
        have hdisj_f : Disjoint (f₁ '' annulus 0 r₁) (f₂ '' annulus 0 r₁) := by
          rw [Set.disjoint_left]
          rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hfeq⟩
          have h1 : fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ'_1 w₁) (hΦ'_1_prop w₁ hw₁).1 =
              fibreTransfer (hpres_k k) (e (seq k)) (e' k) (Φ'_2 w₂) (hΦ'_2_prop w₂ hw₂).1 := by
            rw [← hf₁_eq w₁ hw₁, ← hf₂_eq w₂ hw₂, hfeq]
          have h2 : Φ'_1 w₁ = Φ'_2 w₂ := fibreTransfer_injective _ _ _ _ _ h1
          have h3 := congrArg (fun y => (A' y).1) h2; dsimp only [Φ'_1, Φ'_2] at h3
          rw [A'.right_inv (hΦ'_1_targ w₁ hw₁).1, A'.right_inv (hΦ'_2_targ w₂ hw₂).1] at h3
          exact norm_pos_iff.mp (by simpa [annulus] using hw₁.1) h3
        exact not_disjoint_images_of_tendsto_zero hr₁ hf₁_diff hf₂_diff hf₁_inj hf₂_inj ht1 ht2 hdisj_f
      have hmu₁ : chartActivityMeasure (S₀.rep (φ (seq k))).1.2 (annulus 0 R₀) (σ_b flg₁ (seq k))
          (f₁ '' annulus 0 δ) ≤ ENNReal.ofReal (B_b flg₁) :=
        hbound_ann flg₁ (seq k) le_rfl hδ_pos hδ_lt hη_small hf₁_diff hf₁_inj hf₁_sub
          (fun i hflg =>
            hf₁_omit (idx_m i) (mark_z (seq k) i) (hmark_ann (seq k) i)
              (by rintro ⟨w, hw, heq⟩
                  exact Set.disjoint_left.mp (hUV_sep i)
                    (Set.mem_iInter.mp (hΦ'_1_targ w hw).2.2 i)
                    (heq ▸ Set.mem_iInter.mp hk_B₁.2 i))
              (by rw [hmark_pos k i, hflg]))
      have hmu₂ : chartActivityMeasure (S₀.rep (φ (seq k))).1.2 (annulus 0 R₀) (σ_b flg₂ (seq k))
          (f₂ '' annulus 0 δ) ≤ ENNReal.ofReal (B_b flg₂) :=
        hbound_ann flg₂ (seq k) le_rfl hδ_pos hδ_lt hη_small hf₂_diff hf₂_inj hf₂_sub
          (fun i hflg =>
            hf₂_omit (idx_m i) (mark_z (seq k) i) (hmark_ann (seq k) i)
              (by rintro ⟨w, hw, heq⟩
                  exact Set.disjoint_left.mp (hUV_sep i)
                    (Set.mem_iInter.mp (hΦ'_2_targ w hw).2.2 i)
                    (heq ▸ Set.mem_iInter.mp hk_B₁.2 i))
              (by rw [hmark_pos k i, hflg]))
      -- Combine the two branches + finite node preimage via `PatchLift.two_branches_activity_eq`!
      let E_O' : Set (S''.rep (φ' k)).1.2.tree.Preimage :=
        {w | (S''.L (φ' k)).point w ∈ P'.total '' O'_small}
      let E₁' : Set (S''.rep (φ' k)).1.2.tree.Preimage :=
        {w | ∃ z ∈ annulus 0 δ, (S''.L (φ' k)).point w = P'.total (Φ'_1 z)}
      let E₂' : Set (S''.rep (φ' k)).1.2.tree.Preimage :=
        {w | ∃ z ∈ annulus 0 δ, (S''.L (φ' k)).point w = P'.total (Φ'_2 z)}
      let F_nd' : Set (S''.rep (φ' k)).1.2.tree.Preimage :=
        {w | (S''.L (φ' k)).point w = P'.total y'_nd}
      have hE_O'_sub : E_O' ⊆ E₁' ∪ E₂' ∪ F_nd' := by
        rintro w ⟨y', hy'_s, htot_eq⟩
        have hproj_eq : P'.F.proj y' = b' k :=
          proj_eq_of_total_eq_intoUniversal (S''.L (φ' k)).markedCurve P' hP'_top hB'_disj
            hk_B₁.1.1.1 (e' k) hy'_s.2.2.2.2.1.1.1 htot_eq
        have hBeq : ((A' y').1 * (A' y').2.1, (A' y').2.2) = (0, s') := by
          rw [← hA'id y' hy'_s.1, hproj_eq]; exact Prod.ext hk_z' rfl
        have hmul : (A' y').1 * (A' y').2.1 = 0 := congrArg Prod.fst hBeq
        have hs_eq : (A' y').2.2 = s' := (Prod.ext_iff.mp hBeq).2
        by_cases h1 : (A' y').1 = 0
        · by_cases h2 : (A' y').2.1 = 0
          · right
            have hAy' : A' y' = (0, 0, s') := Prod.ext h1 (Prod.ext h2 hs_eq)
            change (S''.L (φ' k)).point w = P'.total y'_nd
            rw [← htot_eq]; congr 1; rw [← A'.left_inv hy'_s.1, hAy']
          · left; right
            refine ⟨(A' y').2.1, ⟨by simpa [annulus] using norm_pos_iff.mpr h2, hy'_s.2.2.1⟩, ?_⟩
            rw [← htot_eq]; congr 1
            show y' = A'.symm (0, (A' y').2.1, s')
            rw [← h1, ← hs_eq, A'.left_inv hy'_s.1]
        · have h2 : (A' y').2.1 = 0 := (mul_eq_zero.mp hmul).resolve_left h1
          left; left
          refine ⟨(A' y').1, ⟨by simpa [annulus] using norm_pos_iff.mpr h1, hy'_s.2.1⟩, ?_⟩
          rw [← htot_eq]; congr 1
          show y' = A'.symm ((A' y').1, 0, s')
          rw [← h2, ← hs_eq, A'.left_inv hy'_s.1]
      have hdisj_Φ' : Disjoint (Φ'_1 '' annulus 0 δ) (Φ'_2 '' annulus 0 δ) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h⟩
        have h1 := congrArg (fun y => (A' y).1) h; dsimp only [Φ'_1, Φ'_2] at h1
        have hw₁_r := annulus_mono le_rfl hδ_pos hδ_lt.le hw₁
        have hw₂_r := annulus_mono le_rfl hδ_pos hδ_lt.le hw₂
        rw [A'.right_inv (hΦ'_1_targ w₁ hw₁_r).1, A'.right_inv (hΦ'_2_targ w₂ hw₂_r).1] at h1
        exact norm_pos_iff.mp (by simpa [annulus] using hw₁.1) h1.symm
      have hsplit_eq := two_branches_activity_eq (S''.L (φ' k)) P' hP' (b' k)
        (hstab'_b k) (e' k) y'_nd hy'_nd_proj
        (isOpen_annulus 0 δ) (isOpen_annulus 0 δ)
        (hΦ'_1_hol.mono (annulus_mono le_rfl hδ_pos hδ_lt.le))
        (hΦ'_2_hol.mono (annulus_mono le_rfl hδ_pos hδ_lt.le))
        (hΦ'_1_inj.mono (annulus_mono le_rfl hδ_pos hδ_lt.le))
        (hΦ'_2_inj.mono (annulus_mono le_rfl hδ_pos hδ_lt.le))
        (fun z hz => ⟨(hΦ'_1_prop z (annulus_mono le_rfl hδ_pos hδ_lt.le hz)).1,
          (hΦ'_1_prop z (annulus_mono le_rfl hδ_pos hδ_lt.le hz)).2.1⟩)
        (fun z hz => ⟨(hΦ'_2_prop z (annulus_mono le_rfl hδ_pos hδ_lt.le hz)).1,
          (hΦ'_2_prop z (annulus_mono le_rfl hδ_pos hδ_lt.le hz)).2.1⟩)
        hdisj_Φ' (E_set := E₁' ∪ E₂' ∪ F_nd') Set.subset_union_left Subset.rfl
      have he1_eq := hf₁_act (annulus 0 δ) (isOpen_annulus 0 δ) (annulus_mono le_rfl hδ_pos hδ_lt.le)
      have he2_eq := hf₂_act (annulus 0 δ) (isOpen_annulus 0 δ) (annulus_mono le_rfl hδ_pos hδ_lt.le)
      have hsum_B : ENNReal.ofReal (B_b flg₁) + ENNReal.ofReal (B_b flg₂) ≤
          ENNReal.ofReal (m₀ / 2 + h / 8) := by
        rw [← ENNReal.ofReal_add (hB_nonneg flg₁) (hB_nonneg flg₂)]
        refine ENNReal.ofReal_le_ofReal ?_
        cases flg₁ <;> cases flg₂
        · exact absurd rfl hflg_ne
        · linarith only [hB_sum]
        · exact hB_sum
        · exact absurd rfl hflg_ne
      calc floerActivityOn σ (S''.rep (φ' k)).1.2.toData E_O'
          ≤ floerActivityOn σ (S''.rep (φ' k)).1.2.toData (E₁' ∪ E₂' ∪ F_nd') :=
            floerActivityOn_mono _ hE_O'_sub
        _ = floerActivityOn σ (S''.rep (φ' k)).1.2.toData E₁' +
            floerActivityOn σ (S''.rep (φ' k)).1.2.toData E₂' := hsplit_eq
        _ = chartActivityMeasure (S₀.rep (φ (seq k))).1.2 (annulus 0 R₀) (σ_b flg₁ (seq k)) (f₁ '' annulus 0 δ) +
            chartActivityMeasure (S₀.rep (φ (seq k))).1.2 (annulus 0 R₀) (σ_b flg₂ (seq k)) (f₂ '' annulus 0 δ) :=
            congrArg₂ (· + ·) he1_eq he2_eq
        _ ≤ ENNReal.ofReal (B_b flg₁) + ENNReal.ofReal (B_b flg₂) := add_le_add hmu₁ hmu₂
        _ ≤ ENNReal.ofReal (m₀ / 2 + h / 8) := hsum_B

/-! ### Section 2: Ordered Persistent-Node Bubbling (`h / 16 ≤ m_true`) -/

set_option maxHeartbeats 800000 in
private theorem exists_bubble_persistent_node_ordered
    {A_ch : DM.CurveCharts} (hData : Genus0DMData D.curves A_ch)
    {h : ℝ} (hh : 0 < h)
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (hq₀ : ENNReal.ofReal h ≤ concentration S₀ q₀)
    (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    (P : CurvePatch 0 (2 + S₀.r)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).markedCurve.val)
    {md : ℕ}
    (A : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
    (B : PartialHomeomorph P.B (ℂ × (Fin md → ℂ)))
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hy0_A : y0 ∈ A.source) (hA0 : A y0 = 0)
    (hAB : Set.MapsTo P.F.proj A.source B.source)
    (hA_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A A.source)
    (hAs_hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω A.symm A.target)
    (hB_hol : ContMDiffOn 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × (Fin md → ℂ)) ω B B.source)
    (hBs_hol : ContMDiffOn 𝓘(ℂ, ℂ × (Fin md → ℂ)) 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) ω B.symm B.target)
    (hAid : ∀ y ∈ A.source, B (P.F.proj y) = ((A y).1 * (A y).2.1, (A y).2.2))
    (hAball : ∀ v : ℂ × ℂ × (Fin md → ℂ), ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → ‖v.2.2‖ < R₀ → v ∈ A.target)
    (hB_in_src : ∀ k, b k ∈ B.source ∧ ‖(B (b k)).2‖ < R₀ ∧ (B (b k)).1 = 0)
    {W : Set P.T} (hW_open : IsOpen W) (hy0_W : y0 ∈ W)
    (hW_sub : ∀ y ∈ W, y ∈ A.source ∧ ‖(A y).1‖ < R₀ ∧ ‖(A y).2.1‖ < R₀ ∧ ‖(A y).2.2‖ < R₀)
    (hW_of_coord : ∀ k, ∀ v : ℂ × ℂ × (Fin md → ℂ),
      ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → v.2.2 = (B (b k)).2 → A.symm v ∈ W)
    {Ψ_b : Bool → ℕ → ℂ → P.T}
    (hΨ_eq : ∀ k z,
      Ψ_b true k z = A.symm (z, 0, (B (b k)).2) ∧
      Ψ_b false k z = A.symm (0, z, (B (b k)).2))
    {σ_b : Bool → ∀ k, ℂ → (S₀.rep (φ k)).1.2.tree.Preimage}
    (hσ_b_emb : ∀ flg k, Topology.IsOpenEmbedding (fun z : annulus 0 R₀ => σ_b flg k z.1))
    (hσ_b_eq : ∀ flg k (V : Set ℂ), MeasurableSet V → V ⊆ annulus 0 R₀ →
      chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) V =
        floerActivityOn σ (S₀.rep (φ k)).1.2.toData
          {p | ∃ t ∈ V, (S₀.L (φ k)).point p = P.total (Ψ_b flg k t)})
    {m_b : Bool → ℝ}
    (hm_nonneg : ∀ flg, 0 ≤ m_b flg)
    (hm_sum : m_b true + m_b false = (concentration S₀ q₀).toReal)
    (hm_true_ge : h / 16 ≤ m_b true)
    (h_tot_b : ∀ flg, ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) Set.univ ≤
        ENNReal.ofReal (m_b flg + h / 64))
    (h_near_b : ∀ flg, ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal (m_b flg - h / 64) ≤
        chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) (Metric.ball 0 ρ)) :
    ∃ (S' : FloerMarkedSeq D x)
      (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
      (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
      (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
        Continuous π) ∧
      (∀ m (p : (S'.rep m).1.2.tree.Preimage),
        π ((S'.L m).point p) =
          (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
        π p = q₀ →
        concentration (subSeq S' ψ hψ) p ≤
          ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
  classical
  have hbranch_marks : ∀ flg : Bool, h / 16 ≤ m_b flg →
      ∀ᶠ k in atTop,
        ∃ (z3 : Fin 3 → ℂ),
          (∀ i, z3 i ∈ annulus 0 R₀) ∧
          Function.Injective z3 ∧
          (∀ i (j : Fin (2 + S₀.r)), Ψ_b flg k (z3 i) ≠ P.F.mark j (b k)) ∧
          (∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
            ∀ {r₁ δ : ℝ} (hδ : 0 < δ) (hδr : δ < r₁)
              (hη : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₁ / δ)) < 1 / 4000)
              {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r₁))
              (hinj : Set.InjOn f (Metric.ball 0 r₁))
              (homit₁ : z3 j₁ ∉ f '' Metric.ball 0 r₁)
              (homit₂ : z3 j₂ ∉ f '' Metric.ball 0 r₁),
              chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) (f '' Metric.ball 0 δ) ≤
                ENNReal.ofReal (m_b flg / 2 + h / 32)) ∧
          (∀ {c' r₁ δ : ℝ} (hc' : 0 ≤ c') (hδ : 0 < δ) (hδr : δ < r₁)
              (hη : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₁ / δ)) < 1 / 4000)
              {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (annulus c' r₁))
              (hinj : Set.InjOn f (annulus c' r₁))
              (homit : ∀ i : Fin 3, z3 i ∉ f '' annulus c' r₁),
              chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k) (f '' annulus c' δ) ≤
                ENNReal.ofReal (m_b flg / 2 + h / 32)) := by
    intro flg hm_ge
    let M_b : ℝ := m_b flg / 2 + h / 64
    let E_b : ℝ := m_b flg + h / 64
    have hM_pos : 0 < M_b := by dsimp only [M_b]; linarith only [hm_ge, hh]
    have hME : M_b ≤ E_b := by dsimp only [M_b, E_b]; linarith only [hm_ge, hh]
    filter_upwards [h_tot_b flg, h_near_b flg (R₀ / 50) (by positivity)] with k hk_tot hk_near
    set μ := chartActivityMeasure (S₀.rep (φ k)).1.2 (annulus 0 R₀) (σ_b flg k)
    have hcap_0 : ENNReal.ofReal M_b ≤ μ (Metric.ball 0 (R₀ / 50)) :=
      (ENNReal.ofReal_le_ofReal (by dsimp only [M_b]; linarith only [hm_ge, hh])).trans hk_near
    have hμ_fin : μ Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk_tot
    have hμ_sing : ∀ z : ℂ, μ {z} = 0 :=
      chartActivityMeasure_singleton (S₀.rep (φ k)).1.2 (isOpen_annulus 0 R₀) (hσ_b_emb flg k)
    obtain ⟨c_ctr, r_k, hc_ctr, hr_pos, hr_le, hcap, hmin, hr_rad⟩ :=
      exists_min_radius_disc hμ_fin hμ_sing hR₀_pos hM_pos
        (hcap_0.trans (measure_mono (Metric.ball_subset_ball (by linarith only [hR₀_pos]))))
    have hr_small' : r_k ≤ R₀ / 40 := by
      have h1 := hr_rad (R₀ / 50) (by positivity) hcap_0
      linarith only [h1, hR₀_pos]
    have hc_le : ‖c_ctr‖ ≤ R₀ / 8 := by
      have hnot_disj : ¬ Disjoint (Metric.ball c_ctr r_k) (Metric.ball (0 : ℂ) (R₀ / 50)) := by
        intro hdisj
        have hsum : μ (Metric.ball c_ctr r_k) + μ (Metric.ball (0 : ℂ) (R₀ / 50)) ≤
            ENNReal.ofReal E_b := by
          rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
          exact (measure_mono (Set.subset_univ _)).trans hk_tot
        have hsum' : ENNReal.ofReal (M_b + M_b) ≤ ENNReal.ofReal E_b := by
          rw [ENNReal.ofReal_add hM_pos.le hM_pos.le]
          exact (add_le_add hcap hcap_0).trans hsum
        have hle := (ENNReal.ofReal_le_ofReal_iff (by dsimp only [E_b]; linarith only [hm_ge, hh])).mp hsum'
        dsimp only [M_b, E_b] at hle
        linarith only [hle, hh]
      rw [Set.not_disjoint_iff] at hnot_disj
      obtain ⟨w, hw1, hw2⟩ := hnot_disj
      rw [Metric.mem_ball, dist_eq_norm] at hw1
      rw [Metric.mem_ball, dist_zero_right] at hw2
      have htri : ‖c_ctr‖ ≤ ‖c_ctr - w‖ + ‖w‖ := by
        simpa [sub_add_cancel] using norm_add_le (c_ctr - w) w
      rw [norm_sub_rev] at htri
      linarith only [htri, hw1, hw2, hr_small', hR₀_pos]
    let F_marks : Finset ℂ :=
      Finset.univ.image (fun j : Fin (2 + S₀.r) => cond flg (A (P.F.mark j (b k))).1 (A (P.F.mark j (b k))).2.1)
    obtain ⟨α, hα_norm, hα_pos, hα_notF, hα_sep⟩ :=
      exists_three_marks_avoiding c_ctr hr_pos le_rfl (by linarith only [norm_nonneg c_ctr, hr_pos]) F_marks
    let z3 : Fin 3 → ℂ := fun i => c_ctr + (r_k : ℂ) * α i
    have hz3_ann : ∀ i, z3 i ∈ annulus 0 R₀ := by
      intro i
      refine ⟨by simpa [annulus] using hα_pos i, ?_⟩
      have htri : ‖z3 i‖ ≤ ‖c_ctr‖ + ‖(r_k : ℂ) * α i‖ := norm_add_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at htri
      have := hα_norm i
      nlinarith only [htri, hc_le, hr_small', hr_pos, this, hR₀_pos]
    have hz3_inj : Function.Injective z3 := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 : α i₁ = α i₂ := by
        have hsub : (r_k : ℂ) * (α i₁ - α i₂) = 0 := by linear_combination heq
        have hr_ne : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hr_ne)
      have hsep := hα_sep i₁ i₂ hne
      rw [h1, sub_self, norm_zero] at hsep
      linarith only [hsep]
    have hz3_disj : ∀ i (j : Fin (2 + S₀.r)), Ψ_b flg k (z3 i) ≠ P.F.mark j (b k) := by
      intro i j heq
      apply hα_notF i
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      have htarg : (cond flg (z3 i, (0 : ℂ), (B (b k)).2) ((0 : ℂ), z3 i, (B (b k)).2)) ∈ A.target := by
        cases flg
        · exact hAball (0, z3 i, (B (b k)).2) (by simpa using hR₀_pos) (hz3_ann i).2 (hB_in_src k).2.1
        · exact hAball (z3 i, 0, (B (b k)).2) (hz3_ann i).2 (by simpa using hR₀_pos) (hB_in_src k).2.1
      rw [← heq]
      cases flg
      · dsimp only [cond_false] at htarg
        show (A (Ψ_b false k (z3 i))).2.1 = z3 i
        rw [(hΨ_eq k _).2, A.right_inv htarg]
      · dsimp only [cond_true] at htarg
        show (A (Ψ_b true k (z3 i))).1 = z3 i
        rw [(hΨ_eq k _).1, A.right_inv htarg]
    refine ⟨z3, hz3_ann, hz3_inj, hz3_disj, ?_, ?_⟩
    · intro j₁ j₂ hj_ne r₁ δ hδ hδr hη f hf hinj homit₁ homit₂
      have h1 := mu_image_le_of_min_radius_disc hR₀_pos hM_pos hME hk_tot hc_le hr_pos hr_small'
        hcap hmin (hα_sep j₁ j₂ hj_ne) hδ hδr hη hf hinj homit₁ homit₂
      exact h1.trans (max_le (ENNReal.ofReal_le_ofReal (by dsimp only [M_b]; linarith only [hh]))
        (ENNReal.ofReal_le_ofReal (by dsimp only [M_b, E_b]; linarith only [hh])))
    · intro c' r₁ δ hc' hδ hδr hη f hf hinj homit
      have h1 := mu_image_le_of_min_radius hR₀_pos hM_pos hME hk_tot hc_le hr_pos hr_small'
        hcap hmin hα_sep hc' hδ hδr hη hf hinj homit
      exact h1.trans (max_le (ENNReal.ofReal_le_ofReal (by dsimp only [M_b]; linarith only [hh]))
        (ENNReal.ofReal_le_ofReal (by dsimp only [M_b, E_b]; linarith only [hh])))
  by_cases hfalse_small : m_b false < h / 16
  · -- Subcase 1: `m_b false < h / 16`, add 3 marks on branch `true`.
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.inter_mem (hbranch_marks true hm_true_ge) (h_tot_b false))
    let sh : ℕ → ℕ := fun k => k + N
    have hsh : StrictMono sh := fun _ _ h => Nat.add_lt_add_right h N
    have hsh_ge : ∀ k, N ≤ sh k := fun k => Nat.le_add_left N k
    choose z3 hz3_ann hz3_inj hz3_disj hz3_disc hz3_ann_b using fun k => (hN (sh k) (hsh_ge k)).1
    let B_b : Bool → ℝ := fun flg => cond flg (m_b true / 2 + h / 32) (m_b false + h / 32)
    have hB_sum : B_b true + B_b false ≤ (concentration S₀ q₀).toReal / 2 + h / 8 := by
      simp only [B_b, cond_true, cond_false]; linarith only [hm_sum, hfalse_small, hh]
    exact exists_bubble_persistent_node_with_marks hData hh S₀ hq₀ hq₀_lt_top
      P hP hP_top (hφ.comp hsh) hy0_fib hy0_tot hstab0 (hb.comp hsh.tendsto_atTop)
      (fun k => hstab_b (sh k)) (fun k => e (sh k))
      A B hR₀_pos hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid hAball
      (fun k => hB_in_src (sh k)) hW_open hy0_W hW_sub (fun k => hW_of_coord (sh k))
      (Ψ_b := fun flg k => Ψ_b flg (sh k)) (fun k => hΨ_eq (sh k))
      (σ_b := fun flg k => σ_b flg (sh k)) (fun flg k => hσ_b_eq flg (sh k))
      (r_add := 3) (fun _ => true) z3 hz3_ann
      (fun k i₁ i₂ h => hz3_inj k (by
        have ht₁ := hAball (z3 k i₁, 0, (B (b (sh k))).2) (hz3_ann k i₁).2 (by simpa using hR₀_pos) (hB_in_src (sh k)).2.1
        have ht₂ := hAball (z3 k i₂, 0, (B (b (sh k))).2) (hz3_ann k i₂).2 (by simpa using hR₀_pos) (hB_in_src (sh k)).2.1
        have h1 := congrArg (fun y => (A y).1) h; dsimp only at h1
        rw [(hΨ_eq (sh k) _).1, (hΨ_eq (sh k) _).1, A.right_inv ht₁, A.right_inv ht₂] at h1
        exact h1))
      hz3_disj B_b (fun flg => by cases flg <;> simp [B_b] <;> linarith only [hm_nonneg true, hm_nonneg false, hh])
      hB_sum
      (fun flg k i_bad r₁ δ hδ hδr hη f hf hinj _ homit => by
        cases flg
        · exact (measure_mono (Set.subset_univ _)).trans
            ((hN (sh k) (hsh_ge k)).2.trans (ENNReal.ofReal_le_ofReal (by simp only [B_b, cond_false]; linarith only [hh])))
        · have hex2 : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ i_bad ≠ some j₁ ∧ i_bad ≠ some j₂ := by
            cases i_bad with
            | none => exact ⟨0, 1, by decide, by decide, by decide⟩
            | some j =>
              fin_cases j
              · exact ⟨1, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
          obtain ⟨j₁, j₂, hj_ne, hj₁, hj₂⟩ := hex2
          exact hz3_disc k j₁ j₂ hj_ne hδ hδr hη hf hinj (homit j₁ rfl hj₁) (homit j₂ rfl hj₂))
      (fun flg k c' r₁ δ hc' hδ hδr hη f hf hinj _ homit => by
        cases flg
        · exact (measure_mono (Set.subset_univ _)).trans
            ((hN (sh k) (hsh_ge k)).2.trans (ENNReal.ofReal_le_ofReal (by simp only [B_b, cond_false]; linarith only [hh])))
        · exact hz3_ann_b k hc' hδ hδr hη hf hinj (fun i => homit i rfl))
  · -- Subcase 2: `h / 16 ≤ m_b false`, add 6 marks (3 on `true`, 3 on `false`).
    push_neg at hfalse_small
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Filter.inter_mem (hbranch_marks true hm_true_ge) (hbranch_marks false hfalse_small))
    let sh : ℕ → ℕ := fun k => k + N
    have hsh : StrictMono sh := fun _ _ h => Nat.add_lt_add_right h N
    have hsh_ge : ∀ k, N ≤ sh k := fun k => Nat.le_add_left N k
    choose zT hzT_ann hzT_inj hzT_disj hzT_disc hzT_ann_b using fun k => (hN (sh k) (hsh_ge k)).1
    choose zF hzF_ann hzF_inj hzF_disj hzF_disc hzF_ann_b using fun k => (hN (sh k) (hsh_ge k)).2
    let mark_flg : Fin 6 → Bool := fun i => decide (i.val < 3)
    let mark_z : ℕ → Fin 6 → ℂ := fun k i =>
      if h : i.val < 3 then zT k ⟨i.val, h⟩ else zF k ⟨i.val - 3, by omega⟩
    let B_b : Bool → ℝ := fun flg => m_b flg / 2 + h / 32
    have hB_sum : B_b true + B_b false ≤ (concentration S₀ q₀).toReal / 2 + h / 8 := by
      simp only [B_b]; linarith only [hm_sum, hh]
    have hmark_ann : ∀ k i, mark_z k i ∈ annulus 0 R₀ := fun k i => by
      simp only [mark_z]; split_ifs with hi
      · exact hzT_ann k ⟨i.val, hi⟩
      · exact hzF_ann k ⟨i.val - 3, by omega⟩
    have hmark_inj : ∀ k, Function.Injective (fun i : Fin 6 => Ψ_b (mark_flg i) (sh k) (mark_z k i)) := by
      intro k i₁ i₂ h
      have ht1 : ∀ z ∈ annulus 0 R₀, (z, (0 : ℂ), (B (b (sh k))).2) ∈ A.target := fun z hz =>
        hAball (z, 0, (B (b (sh k))).2) hz.2 (by simpa using hR₀_pos) (hB_in_src (sh k)).2.1
      have ht2 : ∀ z ∈ annulus 0 R₀, ((0 : ℂ), z, (B (b (sh k))).2) ∈ A.target := fun z hz =>
        hAball (0, z, (B (b (sh k))).2) (by simpa using hR₀_pos) hz.2 (hB_in_src (sh k)).2.1
      by_cases hi₁ : i₁.val < 3 <;> by_cases hi₂ : i₂.val < 3
      · have h1 := congrArg (fun y => (A y).1) h
        simp only [mark_flg, mark_z, decide_eq_true_eq.mpr hi₁, decide_eq_true_eq.mpr hi₂,
          dif_pos hi₁, dif_pos hi₂] at h1
        rw [(hΨ_eq (sh k) _).1, (hΨ_eq (sh k) _).1,
          A.right_inv (ht1 _ (hzT_ann k _)), A.right_inv (ht1 _ (hzT_ann k _))] at h1
        exact Fin.ext (by simpa using congrArg Fin.val (hzT_inj k h1))
      · exfalso
        have h1 := congrArg (fun y => (A y).1) h
        simp only [mark_flg, mark_z, decide_eq_true_eq.mpr hi₁, decide_eq_false_iff_not.mpr hi₂,
          dif_pos hi₁, dif_neg hi₂] at h1
        rw [(hΨ_eq (sh k) _).1, (hΨ_eq (sh k) _).2,
          A.right_inv (ht1 _ (hzT_ann k _)), A.right_inv (ht2 _ (hzF_ann k _))] at h1
        exact norm_pos_iff.mp (by simpa [annulus] using (hzT_ann k ⟨i₁.val, hi₁⟩).1) h1
      · exfalso
        have h1 := congrArg (fun y => (A y).1) h
        simp only [mark_flg, mark_z, decide_eq_false_iff_not.mpr hi₁, decide_eq_true_eq.mpr hi₂,
          dif_neg hi₁, dif_pos hi₂] at h1
        rw [(hΨ_eq (sh k) _).2, (hΨ_eq (sh k) _).1,
          A.right_inv (ht2 _ (hzF_ann k _)), A.right_inv (ht1 _ (hzT_ann k _))] at h1
        exact norm_pos_iff.mp (by simpa [annulus] using (hzT_ann k ⟨i₂.val, hi₂⟩).1) h1.symm
      · have h1 := congrArg (fun y => (A y).2.1) h
        simp only [mark_flg, mark_z, decide_eq_false_iff_not.mpr hi₁, decide_eq_false_iff_not.mpr hi₂,
          dif_neg hi₁, dif_neg hi₂] at h1
        rw [(hΨ_eq (sh k) _).2, (hΨ_eq (sh k) _).2,
          A.right_inv (ht2 _ (hzF_ann k _)), A.right_inv (ht2 _ (hzF_ann k _))] at h1
        have hv : i₁.val - 3 = i₂.val - 3 := by simpa using congrArg Fin.val (hzF_inj k h1)
        exact Fin.ext (by omega)
    have hmark_disj : ∀ k (i : Fin 6) (j : Fin (2 + S₀.r)),
        Ψ_b (mark_flg i) (sh k) (mark_z k i) ≠ P.F.mark j (b (sh k)) := by
      intro k i j
      by_cases hi : i.val < 3
      · simp only [mark_flg, mark_z, decide_eq_true_eq.mpr hi, dif_pos hi]
        exact hzT_disj k ⟨i.val, hi⟩ j
      · simp only [mark_flg, mark_z, decide_eq_false_iff_not.mpr hi, dif_neg hi]
        exact hzF_disj k ⟨i.val - 3, by omega⟩ j
    exact exists_bubble_persistent_node_with_marks hData hh S₀ hq₀ hq₀_lt_top
      P hP hP_top (hφ.comp hsh) hy0_fib hy0_tot hstab0 (hb.comp hsh.tendsto_atTop)
      (fun k => hstab_b (sh k)) (fun k => e (sh k))
      A B hR₀_pos hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid hAball
      (fun k => hB_in_src (sh k)) hW_open hy0_W hW_sub (fun k => hW_of_coord (sh k))
      (Ψ_b := fun flg k => Ψ_b flg (sh k)) (fun k => hΨ_eq (sh k))
      (σ_b := fun flg k => σ_b flg (sh k)) (fun flg k => hσ_b_eq flg (sh k))
      (r_add := 6) mark_flg mark_z hmark_ann hmark_inj hmark_disj B_b
      (fun flg => by simp [B_b]; linarith only [hm_nonneg flg, hh]) hB_sum
      (fun flg k i_bad r₁ δ hδ hδr hη f hf hinj _ homit => by
        cases flg
        · let embF : Fin 3 → Fin 6 := fun j => ⟨j.val + 3, by omega⟩
          have hex2 : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ i_bad ≠ some (embF j₁) ∧ i_bad ≠ some (embF j₂) := by
            cases i_bad with
            | none => exact ⟨0, 1, by decide, by decide, by decide⟩
            | some i =>
              fin_cases i
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨1, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
          obtain ⟨j₁, j₂, hj_ne, hj₁, hj₂⟩ := hex2
          have ho₁ : zF k j₁ ∉ f '' Metric.ball 0 r₁ := by
            have := homit (embF j₁) (by simp [mark_flg, embF]) hj₁
            simpa [mark_z, embF] using this
          have ho₂ : zF k j₂ ∉ f '' Metric.ball 0 r₁ := by
            have := homit (embF j₂) (by simp [mark_flg, embF]) hj₂
            simpa [mark_z, embF] using this
          exact hzF_disc k j₁ j₂ hj_ne hδ hδr hη hf hinj ho₁ ho₂
        · let embT : Fin 3 → Fin 6 := fun j => ⟨j.val, by omega⟩
          have hex2 : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ i_bad ≠ some (embT j₁) ∧ i_bad ≠ some (embT j₂) := by
            cases i_bad with
            | none => exact ⟨0, 1, by decide, by decide, by decide⟩
            | some i =>
              fin_cases i
              · exact ⟨1, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
          obtain ⟨j₁, j₂, hj_ne, hj₁, hj₂⟩ := hex2
          have ho₁ : zT k j₁ ∉ f '' Metric.ball 0 r₁ := by
            have := homit (embT j₁) (by simp [mark_flg, embT, j₁.isLt]) hj₁
            simpa [mark_z, embT, j₁.isLt] using this
          have ho₂ : zT k j₂ ∉ f '' Metric.ball 0 r₁ := by
            have := homit (embT j₂) (by simp [mark_flg, embT, j₂.isLt]) hj₂
            simpa [mark_z, embT, j₂.isLt] using this
          exact hzT_disc k j₁ j₂ hj_ne hδ hδr hη hf hinj ho₁ ho₂)
      (fun flg k c' r₁ δ hc' hδ hδr hη f hf hinj _ homit => by
        cases flg
        · exact hzF_ann_b k hc' hδ hδr hη hf hinj (fun j => by
            let i : Fin 6 := ⟨j.val + 3, by omega⟩
            have := homit i (by simp [mark_flg, i])
            simpa [mark_z, i] using this)
        · exact hzT_ann_b k hc' hδ hδr hη hf hinj (fun j => by
            let i : Fin 6 := ⟨j.val, by omega⟩
            have := homit i (by simp [mark_flg, i, j.isLt])
            simpa [mark_z, i, j.isLt] using this))

/-! ### Section 3: Main Persistent-Node Bubbling Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Persistent-node bubbling** for `FloerMarkedSeq`: if `y0 ∉ NodalSmooth P` and
`∀ᶠ k, (B (b k)).1 = 0` in a node chart `(md, A, B, R₀_init)`, then there exists `S'` with
forgetful map `π` such that every subsequence has concentration `≤ m₀ / 2 + h / 8` at every `p`
with `π p = q₀`. -/
theorem exists_bubble_persistent_node
    {A_ch : DM.CurveCharts} (hData : Genus0DMData D.curves A_ch)
    {h : ℝ} (hh : 0 < h)
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (hq₀ : ENNReal.ofReal h ≤ concentration S₀ q₀)
    (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      concentration (subSeq S₀ ψ hψ) q₀ = concentration S₀ q₀)
    (P : CurvePatch 0 (2 + S₀.r)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).markedCurve.val)
    {md : ℕ}
    (A : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
    (B : PartialHomeomorph P.B (ℂ × (Fin md → ℂ)))
    {R₀_init : ℝ} (hR₀_init : 0 < R₀_init)
    (hy0_A : y0 ∈ A.source) (hA0 : A y0 = 0)
    (hAB : Set.MapsTo P.F.proj A.source B.source)
    (hA_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A A.source)
    (hAs_hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω A.symm A.target)
    (hB_hol : ContMDiffOn 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × (Fin md → ℂ)) ω B B.source)
    (hBs_hol : ContMDiffOn 𝓘(ℂ, ℂ × (Fin md → ℂ)) 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) ω B.symm B.target)
    (hAid : ∀ y ∈ A.source, B (P.F.proj y) = ((A y).1 * (A y).2.1, (A y).2.2))
    (hAball : ∀ v : ℂ × ℂ × (Fin md → ℂ), ‖v.1‖ < R₀_init → ‖v.2.1‖ < R₀_init → ‖v.2.2‖ < R₀_init → v ∈ A.target)
    (hev_zero : ∀ᶠ k in atTop, (B (b k)).1 = 0) :
    ∃ (S' : FloerMarkedSeq D x)
      (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
      (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
      (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
        Continuous π) ∧
      (∀ m (p : (S'.rep m).1.2.tree.Preimage),
        π ((S'.L m).point p) =
          (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
        π p = q₀ →
        concentration (subSeq S' ψ hψ) p ≤
          ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
  classical
  letI : MetricSpace (DM.PointedClasses 0 (2 + S₀.r)) := D.curves.points 0 (2 + S₀.r)
  let m₀ : ℝ := (concentration S₀ q₀).toReal
  have hm₀_ge : h ≤ m₀ := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rwa [ENNReal.toReal_ofReal hh.le] at h1
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le hh hm₀_ge
  obtain ⟨δ_W, φ_u, hδ_W, hφ_u, hball_upper⟩ :=
    exists_ballActivity_upper_subseq (subSeq S₀ φ hφ) (by rwa [hstab_q₀ φ hφ])
      (by positivity : (0 : ℝ) < h / 64)
  obtain ⟨B_disj, hB_disj_open, hb0_disj, hB_disj⟩ := exists_disjoint_orbit_nhds P hstab0
  have hU_open : IsOpen (P.total ⁻¹' Metric.ball q₀ δ_W ∩ P.F.proj ⁻¹' B_disj ∩ A.source) :=
    ((Metric.isOpen_ball.preimage hP_top.2.2.1).inter
      (hB_disj_open.preimage P.F.proj_continuous)).inter A.open_source
  have hy0_U : y0 ∈ P.total ⁻¹' Metric.ball q₀ δ_W ∩ P.F.proj ⁻¹' B_disj ∩ A.source :=
    ⟨⟨by show P.total y0 ∈ Metric.ball q₀ δ_W; rw [hy0_tot]; exact Metric.mem_ball_self hδ_W,
      by show P.F.proj y0 ∈ B_disj; rw [hy0_fib]; exact hb0_disj⟩, hy0_A⟩
  have h0A : (0 : ℂ × ℂ × (Fin md → ℂ)) ∈ A.target := by
    have := A.map_source hy0_A; rwa [hA0] at this
  have hAs_pre : A.symm ⁻¹' (P.total ⁻¹' Metric.ball q₀ δ_W ∩ P.F.proj ⁻¹' B_disj ∩ A.source) ∈
      𝓝 (0 : ℂ × ℂ × (Fin md → ℂ)) :=
    (A.continuousOn_symm.continuousAt (A.open_target.mem_nhds h0A))
      (hU_open.mem_nhds (by show A.symm 0 ∈ _; rw [← hA0, A.left_inv hy0_A]; exact hy0_U))
  obtain ⟨r_U, hr_U, hr_U_sub⟩ := Metric.mem_nhds_iff.mp hAs_pre
  let R_base : ℝ := min R₀_init r_U
  have hR_base_pos : 0 < R_base := lt_min hR₀_init hr_U
  have hb0_B : b0 ∈ B.source := hy0_fib ▸ hAB hy0_A
  have hB0 : B b0 = 0 := by
    have h1 := hAid y0 hy0_A; rw [hy0_fib, hA0] at h1; simpa using h1
  let B₁ : Set P.B := B_disj ∩ B.source ∩ (B.source ∩ B ⁻¹' {p | ‖p.2‖ < R_base})
  have hB₁_open : IsOpen B₁ :=
    (hB_disj_open.inter B.open_source).inter
      (B.continuousOn.isOpen_inter_preimage B.open_source
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hb0_B₁ : b0 ∈ B₁ := ⟨⟨hb0_disj, hb0_B⟩, hb0_B, by
    show ‖(B b0).2‖ < R_base; rw [hB0]; simpa using hR_base_pos⟩
  have hev_base : ∀ᶠ k in atTop,
      b (φ_u k) ∈ B₁ ∧ (B (b (φ_u k))).1 = 0 ∧
      ballActivity (subSeq S₀ φ hφ) q₀ δ_W (φ_u k) ≤ ENNReal.ofReal (m₀ + h / 64) :=
    Filter.inter_mem ((hb.comp hφ_u.tendsto_atTop).eventually (hB₁_open.mem_nhds hb0_B₁))
      (Filter.inter_mem (hφ_u.tendsto_atTop.eventually hev_zero)
        (Eventually.of_forall fun k => by have h1 := hball_upper k; rwa [hstab_q₀ φ hφ] at h1))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_base
  let idx₁ : ℕ → ℕ := fun k => φ_u (k + N₁)
  have hidx₁ : StrictMono idx₁ := fun _ _ hlt => hφ_u (Nat.add_lt_add_right hlt N₁)
  have hidx₁_ok : ∀ k, b (idx₁ k) ∈ B₁ ∧ (B (b (idx₁ k))).1 = 0 ∧
      floerActivityOn σ (S₀.rep (φ (idx₁ k))).1.2.toData
        {w | dist ((S₀.L (φ (idx₁ k))).point w) q₀ < δ_W} ≤
        ENNReal.ofReal (m₀ + h / 64) := fun k => hN₁ (k + N₁) (Nat.le_add_left N₁ k)
  let Ψ_b : Bool → ℕ → ℂ → P.T := fun flg k z =>
    cond flg (A.symm (z, 0, (B (b (idx₁ k))).2)) (A.symm (0, z, (B (b (idx₁ k))).2))
  have hΨ_targ : ∀ flg k z, z ∈ annulus 0 R_base →
      (cond flg (z, (0 : ℂ), (B (b (idx₁ k))).2) ((0 : ℂ), z, (B (b (idx₁ k))).2)) ∈ A.target := by
    intro flg k z hz
    have hs := (hidx₁_ok k).1.2.2
    cases flg
    · exact hAball (0, z, (B (b (idx₁ k))).2) (by simpa using hR₀_init)
        (hz.2.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _))
    · exact hAball (z, 0, (B (b (idx₁ k))).2) (hz.2.trans_le (min_le_left _ _))
        (by simpa using hR₀_init) (hs.trans_le (min_le_left _ _))
  have hΨ_proj : ∀ flg k z, z ∈ annulus 0 R_base → P.F.proj (Ψ_b flg k z) = b (idx₁ k) := by
    intro flg k z hz
    have htarg := hΨ_targ flg k z hz
    have hsrc : Ψ_b flg k z ∈ A.source := by cases flg <;> exact A.map_target htarg
    have hBeq : B (P.F.proj (Ψ_b flg k z)) = B (b (idx₁ k)) := by
      rw [hAid _ hsrc]
      cases flg
      · dsimp only [cond_false] at htarg
        simp only [Ψ_b, cond_false]
        rw [A.right_inv htarg]
        exact Prod.ext (by simp [(hidx₁_ok k).2.1]) rfl
      · dsimp only [cond_true] at htarg
        simp only [Ψ_b, cond_true]
        rw [A.right_inv htarg]
        exact Prod.ext (by simp [(hidx₁_ok k).2.1]) rfl
    exact B.injOn (hAB hsrc) (hidx₁_ok k).1.1.2 hBeq
  have hΨ_sm : ∀ flg k z, z ∈ annulus 0 R_base → Ψ_b flg k z ∈ NodalSmooth P := by
    intro flg k z hz
    have htarg := hΨ_targ flg k z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by simpa [annulus] using hz.1)
    cases flg
    · dsimp only [cond_false] at htarg
      exact mem_smooth_of_node P A B hAB hAs_hol hB_hol hBs_hol hAid htarg (Or.inr hz_ne)
    · dsimp only [cond_true] at htarg
      exact mem_smooth_of_node P A B hAB hAs_hol hB_hol hBs_hol hAid htarg (Or.inl hz_ne)
  have hΨ_hol : ∀ flg k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω (Ψ_b flg k) (annulus 0 R_base) := by
    intro flg k; cases flg
    · exact hAs_hol.comp (contDiff_const.prod (contDiff_id.prod contDiff_const)).contMDiff.contMDiffOn
        (fun z hz => hΨ_targ false k z hz)
    · exact hAs_hol.comp (contDiff_id.prod (contDiff_const.prod contDiff_const)).contMDiff.contMDiffOn
        (fun z hz => hΨ_targ true k z hz)
  have hΨ_inj : ∀ flg k, Set.InjOn (Ψ_b flg k) (annulus 0 R_base) := by
    intro flg k z₁ hz₁ z₂ hz₂ h
    cases flg
    · have h1 := congrArg (fun y => (A y).2.1) h
      have ht1 := hΨ_targ false k z₁ hz₁; have ht2 := hΨ_targ false k z₂ hz₂
      dsimp only [cond_false] at ht1 ht2; simp only [Ψ_b, cond_false] at h1
      rw [A.right_inv ht1, A.right_inv ht2] at h1; exact h1
    · have h1 := congrArg (fun y => (A y).1) h
      have ht1 := hΨ_targ true k z₁ hz₁; have ht2 := hΨ_targ true k z₂ hz₂
      dsimp only [cond_true] at ht1 ht2; simp only [Ψ_b, cond_true] at h1
      rw [A.right_inv ht1, A.right_inv ht2] at h1; exact h1
  -- Extract canonical chart lifts `σ_b flg k : ℂ → Preimage` on `annulus 0 R_base`!
  have hσ_ex : ∀ flg k, ∃ σ_pre : ℂ → (S₀.rep (φ (idx₁ k))).1.2.tree.Preimage,
      Topology.IsOpenEmbedding (fun z : annulus 0 R_base => σ_pre z.1) ∧
      (∀ V : Set ℂ, MeasurableSet V → V ⊆ annulus 0 R_base →
        chartActivityMeasure (S₀.rep (φ (idx₁ k))).1.2 (annulus 0 R_base) σ_pre V =
          floerActivityOn σ (S₀.rep (φ (idx₁ k))).1.2.toData
            {p | ∃ t ∈ V, (S₀.L (φ (idx₁ k))).point p = P.total (Ψ_b flg k t)}) := by
    intro flg k
    obtain ⟨σ_pre, hemb, _, _, heq⟩ :=
      disc_activity_measure_eq (S₀.L (φ (idx₁ k))) P hP (b (idx₁ k)) (hstab_b (idx₁ k))
        (e (idx₁ k)) (isOpen_annulus 0 R_base) (hΨ_hol flg k) (hΨ_inj flg k)
        (fun z hz => ⟨hΨ_proj flg k z hz, hΨ_sm flg k z hz⟩)
    exact ⟨σ_pre, hemb, heq⟩
  choose σ_b hσ_b_emb hσ_b_eq using hσ_ex
  let μ_b : Bool → ℕ → Measure ℂ := fun flg k =>
    chartActivityMeasure (S₀.rep (φ (idx₁ k))).1.2 (annulus 0 R_base) (σ_b flg k)
  let r_seq : ℕ → ℝ := fun j => min R_base (1 / ((j : ℝ) + 1))
  have hr_seq_pos : ∀ j, 0 < r_seq j := fun j => lt_min hR_base_pos (by positivity)
  have hr_seq_le : ∀ j, r_seq j ≤ R_base := fun j => min_le_left _ _
  have hr_seq_anti : Antitone r_seq := fun j₁ j₂ hj =>
    min_le_min_left R_base (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1))
  let W_r : ℝ → Set P.T := fun r =>
    {y ∈ A.source | ‖(A y).1‖ < r ∧ ‖(A y).2.1‖ < r ∧ ‖(A y).2.2‖ < R_base ∧ P.F.proj y ∈ B_disj}
  have hW_r_open : ∀ r, IsOpen (W_r r) := fun r => by
    have h1 := A.continuousOn.isOpen_inter_preimage A.open_source
      ((isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const (y := r))).inter
        ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) (continuous_const (y := r))).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) (continuous_const (y := R_base)))))
    have h2 := h1.inter (hB_disj_open.preimage P.F.proj_continuous)
    convert h2 using 1
    ext y
    exact ⟨fun ⟨hA, ha1, ha2, ha3, hB⟩ => ⟨⟨hA, ha1, ha2, ha3⟩, hB⟩,
      fun ⟨⟨hA, ha1, ha2, ha3⟩, hB⟩ => ⟨hA, ha1, ha2, ha3, hB⟩⟩
  have hW_r_ball : ∀ r ≤ R_base, ∀ y ∈ W_r r, P.total y ∈ Metric.ball q₀ δ_W := by
    intro r hr y hy
    have hnorm : ‖A y‖ < r_U := by
      have h1 : ‖A y‖ = max ‖(A y).1‖ (max ‖(A y).2.1‖ ‖(A y).2.2‖) := by simp [Prod.norm_def]
      rw [h1]
      exact max_lt (hy.2.1.trans_le (hr.trans (min_le_right _ _)))
        (max_lt (hy.2.2.1.trans_le (hr.trans (min_le_right _ _)))
          (hy.2.2.2.1.trans_le (min_le_right _ _)))
    have hmem := hr_U_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
    simpa [A.left_inv hy.1] using hmem.1.1
  -- Exact activity splitting on `W_r r` for `0 < r ≤ R_base`.
  have hE_split : ∀ (r : ℝ) (hr_pos : 0 < r) (hr_le : r ≤ R_base) (k : ℕ),
      floerActivityOn σ (S₀.rep (φ (idx₁ k))).1.2.toData
        {w | (S₀.L (φ (idx₁ k))).point w ∈ P.total '' W_r r} =
      μ_b true k (annulus 0 r) + μ_b false k (annulus 0 r) := by
    intro r hr_pos hr_le k
    let y_nd : P.T := A.symm (0, 0, (B (b (idx₁ k))).2)
    have hy_nd_targ : ((0 : ℂ), (0 : ℂ), (B (b (idx₁ k))).2) ∈ A.target :=
      hAball _ (by simpa using hR₀_init) (by simpa using hR₀_init)
        ((hidx₁_ok k).1.2.2.trans_le (min_le_left _ _))
    have hy_nd_proj : P.F.proj y_nd = b (idx₁ k) := by
      have hsrc := A.map_target hy_nd_targ
      have hBeq : B (P.F.proj y_nd) = B (b (idx₁ k)) := by
        rw [hAid _ hsrc, A.right_inv hy_nd_targ]; ext <;> simp [(hidx₁_ok k).2.1]
      exact B.injOn (hAB hsrc) (hidx₁_ok k).1.1.2 hBeq
    have hann_sub : annulus 0 r ⊆ annulus 0 R_base := annulus_mono le_rfl hr_pos hr_le
    have hdisj : Disjoint (Ψ_b true k '' annulus 0 r) (Ψ_b false k '' annulus 0 r) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, h⟩
      have h1 := congrArg (fun y => (A y).1) h
      have ht1 := hΨ_targ true k z₁ (hann_sub hz₁); have ht2 := hΨ_targ false k z₂ (hann_sub hz₂)
      dsimp only [cond_true] at ht1; dsimp only [cond_false] at ht2
      simp only [Ψ_b, cond_true, cond_false] at h1
      rw [A.right_inv ht1, A.right_inv ht2] at h1
      exact norm_pos_iff.mp (by simpa [annulus] using hz₁.1) h1.symm
    rw [hσ_b_eq true k _ (isOpen_annulus 0 r).measurableSet hann_sub,
      hσ_b_eq false k _ (isOpen_annulus 0 r).measurableSet hann_sub]
    refine two_branches_activity_eq (S₀.L (φ (idx₁ k))) P hP (b (idx₁ k))
      (hstab_b (idx₁ k)) (e (idx₁ k)) y_nd hy_nd_proj
      (isOpen_annulus 0 r) (isOpen_annulus 0 r)
      ((hΨ_hol true k).mono hann_sub) ((hΨ_hol false k).mono hann_sub)
      ((hΨ_inj true k).mono hann_sub) ((hΨ_inj false k).mono hann_sub)
      (fun z hz => ⟨hΨ_proj true k z (hann_sub hz), hΨ_sm true k z (hann_sub hz)⟩)
      (fun z hz => ⟨hΨ_proj false k z (hann_sub hz), hΨ_sm false k z (hann_sub hz)⟩)
      hdisj ?_ ?_
    · rintro w (⟨z, hz, hw⟩ | ⟨z, hz, hw⟩)
      · refine ⟨Ψ_b true k z, ?_, hw.symm⟩
        have htarg := hΨ_targ true k z (hann_sub hz); dsimp only [cond_true] at htarg
        have hproj := hΨ_proj true k z (hann_sub hz)
        refine ⟨A.map_target htarg, ?_, ?_, ?_, hproj.symm ▸ (hidx₁_ok k).1.1.1⟩
        · simp only [Ψ_b, cond_true]; rw [A.right_inv htarg]; exact hz.2
        · simp only [Ψ_b, cond_true]; rw [A.right_inv htarg]; simpa using hr_pos
        · simp only [Ψ_b, cond_true]; rw [A.right_inv htarg]; exact (hidx₁_ok k).1.2.2
      · refine ⟨Ψ_b false k z, ?_, hw.symm⟩
        have htarg := hΨ_targ false k z (hann_sub hz); dsimp only [cond_false] at htarg
        have hproj := hΨ_proj false k z (hann_sub hz)
        refine ⟨A.map_target htarg, ?_, ?_, ?_, hproj.symm ▸ (hidx₁_ok k).1.1.1⟩
        · simp only [Ψ_b, cond_false]; rw [A.right_inv htarg]; simpa using hr_pos
        · simp only [Ψ_b, cond_false]; rw [A.right_inv htarg]; exact hz.2
        · simp only [Ψ_b, cond_false]; rw [A.right_inv htarg]; exact (hidx₁_ok k).1.2.2
    · rintro w ⟨y, hyW, htot_eq⟩
      have hproj_eq : P.F.proj y = b (idx₁ k) :=
        proj_eq_of_total_eq_intoUniversal (S₀.L (φ (idx₁ k))).markedCurve P hP_top hB_disj
          (hidx₁_ok k).1.1.1 (e (idx₁ k)) hyW.2.2.2.2 htot_eq
      have hBeq : ((A y).1 * (A y).2.1, (A y).2.2) = B (b (idx₁ k)) := by rw [← hproj_eq, ← hAid y hyW.1]
      have hmul : (A y).1 * (A y).2.1 = 0 := by
        have := congrArg Prod.fst hBeq; rwa [(hidx₁_ok k).2.1] at this
      have hs_eq : (A y).2.2 = (B (b (idx₁ k))).2 := (Prod.ext_iff.mp hBeq).2
      by_cases h1 : (A y).1 = 0
      · by_cases h2 : (A y).2.1 = 0
        · right
          have hAy : A y = (0, 0, (B (b (idx₁ k))).2) := Prod.ext h1 (Prod.ext h2 hs_eq)
          change (S₀.L (φ (idx₁ k))).point w = P.total y_nd
          rw [← htot_eq]; congr 1; rw [← A.left_inv hyW.1, hAy]
        · left; right
          refine ⟨(A y).2.1, ⟨by simpa [annulus] using norm_pos_iff.mpr h2, hyW.2.2.1⟩, ?_⟩
          rw [← htot_eq]; congr 1
          simp only [Ψ_b, cond_false]; rw [← h1, ← hs_eq, A.left_inv hyW.1]
      · have h2 : (A y).2.1 = 0 := (mul_eq_zero.mp hmul).resolve_left h1
        left; left
        refine ⟨(A y).1, ⟨by simpa [annulus] using norm_pos_iff.mpr h1, hyW.2.1⟩, ?_⟩
        rw [← htot_eq]; congr 1
        simp only [Ψ_b, cond_true]; rw [← h2, ← hs_eq, A.left_inv hyW.1]
  let C_top : ℝ := m₀ + h / 64
  have hC_top_pos : 0 < C_top := by positivity
  have he_le_top : ∀ flg j k, μ_b flg k (annulus 0 (r_seq j)) ≤ ENNReal.ofReal C_top := by
    intro flg j k
    have hsum_le : μ_b true k (annulus 0 (r_seq j)) + μ_b false k (annulus 0 (r_seq j)) ≤
        ENNReal.ofReal C_top := by
      rw [← hE_split (r_seq j) (hr_seq_pos j) (hr_seq_le j) k]
      refine (floerActivityOn_mono _ ?_).trans (hidx₁_ok k).2.2
      rintro w ⟨y, hyW, htot_eq⟩
      have hball := hW_r_ball (r_seq j) (hr_seq_le j) y hyW
      simpa [Metric.mem_ball, htot_eq] using hball
    cases flg
    · exact le_add_self.trans hsum_le
    · exact le_self_add.trans hsum_le
  -- Diagonal subsequence via compactness of `ℕ → Set.Icc 0 C_top × Set.Icc 0 C_top`.
  let seq_pt : ℕ → (ℕ → Set.Icc (0 : ℝ) C_top × Set.Icc (0 : ℝ) C_top) := fun k j =>
    (⟨(μ_b true k (annulus 0 (r_seq j))).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal hC_top_pos.le (he_le_top true j k)⟩,
     ⟨(μ_b false k (annulus 0 (r_seq j))).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal hC_top_pos.le (he_le_top false j k)⟩)
  haveI : FirstCountableTopology (Set.Icc (0 : ℝ) C_top) :=
    UniformSpace.firstCountableTopology _
  haveI : FirstCountableTopology (Set.Icc (0 : ℝ) C_top × Set.Icc (0 : ℝ) C_top) :=
    inferInstance
  haveI : FirstCountableTopology (ℕ → Set.Icc (0 : ℝ) C_top × Set.Icc (0 : ℝ) C_top) :=
    inferInstance
  have hcomp : IsCompact (Set.univ : Set (ℕ → Set.Icc (0 : ℝ) C_top × Set.Icc (0 : ℝ) C_top)) :=
    isCompact_univ
  obtain ⟨L_lim, -, φ_d, hφ_d, hlim⟩ := hcomp.tendsto_subseq (fun k => Set.mem_univ (seq_pt k))
  let L_b : Bool → ℕ → ℝ := fun flg j => cond flg (L_lim j).1.1 (L_lim j).2.1
  have hL_tend : ∀ flg j,
      Tendsto (fun k => (μ_b flg (φ_d k) (annulus 0 (r_seq j))).toReal) atTop (𝓝 (L_b flg j)) := by
    intro flg j
    have hj := (tendsto_pi_nhds.mp hlim) j
    cases flg
    · exact continuous_subtype_val.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hj)
    · exact continuous_subtype_val.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hj)
  have hL_nonneg : ∀ flg j, 0 ≤ L_b flg j := fun flg j => by
    cases flg; exact (L_lim j).2.2.1; exact (L_lim j).1.2.1
  have hL_anti : ∀ flg, Antitone (L_b flg) := by
    intro flg j₁ j₂ hj
    refine le_of_tendsto_of_tendsto (hL_tend flg j₂) (hL_tend flg j₁) (Eventually.of_forall fun k => ?_)
    have hmono : μ_b flg (φ_d k) (annulus 0 (r_seq j₂)) ≤ μ_b flg (φ_d k) (annulus 0 (r_seq j₁)) :=
      measure_mono (annulus_mono le_rfl (hr_seq_pos j₂) (hr_seq_anti hj))
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top flg j₁ (φ_d k))) hmono
  let m_b : Bool → ℝ := fun flg => ⨅ j : ℕ, L_b flg j
  have hm_nonneg : ∀ flg, 0 ≤ m_b flg := fun flg => Real.iInf_nonneg (hL_nonneg flg)
  have hm_tend : ∀ flg, Tendsto (L_b flg) atTop (𝓝 (m_b flg)) := fun flg =>
    tendsto_atTop_ciInf (hL_anti flg) ⟨0, Set.forall_mem_range.mpr (hL_nonneg flg)⟩
  have hm_sum : m_b true + m_b false = m₀ := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hconc_eq : concentration (subSeq S₀ (φ ∘ idx₁ ∘ φ_d) ((hφ.comp hidx₁).comp hφ_d)) q₀ =
          ENNReal.ofReal m₀ := by
        rw [hstab_q₀ (φ ∘ idx₁ ∘ φ_d) ((hφ.comp hidx₁).comp hφ_d), ENNReal.ofReal_toReal hq₀_lt_top]
      have hlt : concentration (subSeq S₀ (φ ∘ idx₁ ∘ φ_d) ((hφ.comp hidx₁).comp hφ_d)) q₀ <
          ENNReal.ofReal (m₀ + ε) := by
        rw [hconc_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hm₀_pos, hε])).mpr (by linarith only [hε])
      obtain ⟨δ, hδ, hliminf_lt⟩ : ∃ δ > 0,
          liminf (ballActivity (subSeq S₀ (φ ∘ idx₁ ∘ φ_d) ((hφ.comp hidx₁).comp hφ_d)) q₀ δ) atTop <
            ENNReal.ofReal (m₀ + ε) := by
        by_contra hall; push_neg at hall
        exact not_le.mpr hlt (le_iInf₂ hall)
      have hpre_δ : A.symm ⁻¹' (P.total ⁻¹' Metric.ball q₀ δ) ∈ 𝓝 (0 : ℂ × ℂ × (Fin md → ℂ)) :=
        (A.continuousOn_symm.continuousAt (A.open_target.mem_nhds h0A))
          ((Metric.isOpen_ball.preimage hP_top.2.2.1).mem_nhds
            (by show P.total (A.symm 0) ∈ Metric.ball q₀ δ
                rw [← hA0, A.left_inv hy0_A, hy0_tot]; exact Metric.mem_ball_self hδ))
      obtain ⟨r_δ, hr_δ, hr_δ_sub⟩ := Metric.mem_nhds_iff.mp hpre_δ
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr_δ
      have hrj_lt : r_seq j < r_δ := (min_le_right _ _).trans_lt hj
      have hs_small : ∀ᶠ k in atTop, ‖(B (b (idx₁ (φ_d k)))).2‖ < r_δ := by
        have hBt := (B.continuousOn.continuousAt (B.open_source.mem_nhds hb0_B)).tendsto.comp
          (hb.comp (hidx₁.comp hφ_d).tendsto_atTop)
        rw [hB0] at hBt
        have h0_eq : ‖((0 : ℂ × (Fin md → ℂ)).2)‖ = 0 := by simp
        exact (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hBt
          (h0_eq.symm ▸ Iio_mem_nhds hr_δ)
      have hfreq_lt : ∃ᶠ k in atTop,
          ballActivity (subSeq S₀ (φ ∘ idx₁ ∘ φ_d) ((hφ.comp hidx₁).comp hφ_d)) q₀ δ k <
            ENNReal.ofReal (m₀ + ε) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hliminf_lt
      have hfreq_sum : ∃ᶠ k in atTop,
          (μ_b true (φ_d k) (annulus 0 (r_seq j))).toReal +
          (μ_b false (φ_d k) (annulus 0 (r_seq j))).toReal ≤ m₀ + ε := by
        refine (hfreq_lt.and_eventually hs_small).mono fun k ⟨hk_lt, hk_s⟩ => ?_
        have hsub : {w : (S₀.rep (φ (idx₁ (φ_d k)))).1.2.tree.Preimage |
            (S₀.L (φ (idx₁ (φ_d k)))).point w ∈ P.total '' W_r (r_seq j)} ⊆
            {w | dist ((S₀.L (φ (idx₁ (φ_d k)))).point w) q₀ < δ} := by
          rintro w ⟨y, hyW, htot_eq⟩
          have hproj_eq : P.F.proj y = b (idx₁ (φ_d k)) :=
            proj_eq_of_total_eq_intoUniversal (S₀.L (φ (idx₁ (φ_d k)))).markedCurve P hP_top hB_disj
              (hidx₁_ok (φ_d k)).1.1.1 (e (idx₁ (φ_d k))) hyW.2.2.2.2 htot_eq
          have hs_eq : (A y).2.2 = (B (b (idx₁ (φ_d k)))).2 := by
            have := congrArg (Prod.snd : ℂ × (Fin md → ℂ) → Fin md → ℂ) (hAid y hyW.1)
            rw [hproj_eq] at this; exact this.symm
          have hnorm : ‖A y‖ < r_δ := by
            have h1 : ‖A y‖ = max ‖(A y).1‖ (max ‖(A y).2.1‖ ‖(A y).2.2‖) := by simp [Prod.norm_def]
            rw [h1, hs_eq]
            exact max_lt (hyW.2.1.trans hrj_lt) (max_lt (hyW.2.2.1.trans hrj_lt) hk_s)
          have hmem := hr_δ_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
          simpa [A.left_inv hyW.1, Metric.mem_ball, htot_eq] using hmem
        have hle_enn : μ_b true (φ_d k) (annulus 0 (r_seq j)) +
            μ_b false (φ_d k) (annulus 0 (r_seq j)) ≤ ENNReal.ofReal (m₀ + ε) := by
          rw [← hE_split (r_seq j) (hr_seq_pos j) (hr_seq_le j) (φ_d k)]
          exact (floerActivityOn_mono _ hsub).trans hk_lt.le
        have hfinT := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top true j (φ_d k))
        have hfinF := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top false j (φ_d k))
        rw [← ENNReal.toReal_add hfinT hfinF]
        exact ENNReal.toReal_le_of_le_ofReal (by linarith only [hm₀_pos, hε]) hle_enn
      have hLj_le : L_b true j + L_b false j ≤ m₀ + ε :=
        le_of_tendsto_of_frequently ((hL_tend true j).add (hL_tend false j)) hfreq_sum
      have hm_le_Lj : m_b true + m_b false ≤ L_b true j + L_b false j :=
        add_le_add (ciInf_le ⟨0, Set.forall_mem_range.mpr (hL_nonneg true)⟩ j)
          (ciInf_le ⟨0, Set.forall_mem_range.mpr (hL_nonneg false)⟩ j)
      exact hm_le_Lj.trans hLj_le
    · have hLj_ge : ∀ j, m₀ ≤ L_b true j + L_b false j := by
        intro j
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hy0_Wj : y0 ∈ W_r (r_seq j) :=
          ⟨hy0_A, by rw [hA0]; simpa using hr_seq_pos j,
            by rw [hA0]; simpa using hr_seq_pos j,
            by rw [hA0]; simpa using hR_base_pos, hy0_fib ▸ hb0_disj⟩
        have hev_ge := eventually_activity_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top
          hP_top.2.2.2.1 hy0_tot ((hφ.comp hidx₁).comp hφ_d) (hW_r_open (r_seq j)) hy0_Wj hε hm₀_pos
        have hev_real : ∀ᶠ k in atTop, m₀ - ε ≤
            (μ_b true (φ_d k) (annulus 0 (r_seq j))).toReal +
            (μ_b false (φ_d k) (annulus 0 (r_seq j))).toReal := by
          filter_upwards [hev_ge] with k hk
          change ENNReal.ofReal (m₀ - ε) ≤
            floerActivityOn σ (S₀.rep (φ (idx₁ (φ_d k)))).1.2.toData
              {w | (S₀.L (φ (idx₁ (φ_d k)))).point w ∈ P.total '' W_r (r_seq j)} at hk
          rw [hE_split (r_seq j) (hr_seq_pos j) (hr_seq_le j) (φ_d k)] at hk
          have hfinT := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top true j (φ_d k))
          have hfinF := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top false j (φ_d k))
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinT, hfinF⟩) hk
          rw [ENNReal.toReal_add hfinT hfinF] at h1
          by_cases hsub_nn : 0 ≤ m₀ - ε
          · rwa [ENNReal.toReal_ofReal hsub_nn] at h1
          · linarith only [hsub_nn, ENNReal.toReal_nonneg (a := μ_b true (φ_d k) (annulus 0 (r_seq j))),
              ENNReal.toReal_nonneg (a := μ_b false (φ_d k) (annulus 0 (r_seq j)))]
        have hle := ge_of_tendsto ((hL_tend true j).add (hL_tend false j)) hev_real
        linarith only [hle]
      exact ge_of_tendsto ((hm_tend true).add (hm_tend false)) (Eventually.of_forall hLj_ge)
  -- Pick `j₀` so `L_b flg j₀ < m_b flg + h / 128` for both `flg`.
  have hev_j0 : ∀ᶠ j in atTop,
      L_b true j < m_b true + h / 128 ∧ L_b false j < m_b false + h / 128 :=
    Filter.inter_mem
      ((hm_tend true).eventually (Iio_mem_nhds (by linarith only [hh] : m_b true < m_b true + h / 128)))
      ((hm_tend false).eventually (Iio_mem_nhds (by linarith only [hh] : m_b false < m_b false + h / 128)))
  obtain ⟨j₀, hj₀_T, hj₀_F⟩ := hev_j0.exists
  let R₀ : ℝ := r_seq j₀
  have hR₀_pos : 0 < R₀ := hr_seq_pos j₀
  have hR₀_le : R₀ ≤ R_base := hr_seq_le j₀
  have hs_R₀ : ∀ᶠ k in atTop, ‖(B (b (idx₁ (φ_d k)))).2‖ < R₀ := by
    have hBt := (B.continuousOn.continuousAt (B.open_source.mem_nhds hb0_B)).tendsto.comp
      (hb.comp (hidx₁.comp hφ_d).tendsto_atTop)
    rw [hB0] at hBt
    have h0_eq : ‖((0 : ℂ × (Fin md → ℂ)).2)‖ = 0 := by simp
    exact (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hBt
      (h0_eq.symm ▸ Iio_mem_nhds hR₀_pos)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hs_R₀
  let idx₂ : ℕ → ℕ := fun k => φ_d (k + N₂)
  have hidx₂ : StrictMono idx₂ := fun _ _ hlt => hφ_d (Nat.add_lt_add_right hlt N₂)
  let W_fin : Set P.T :=
    {y ∈ A.source | ‖(A y).1‖ < R₀ ∧ ‖(A y).2.1‖ < R₀ ∧ ‖(A y).2.2‖ < R₀ ∧ P.F.proj y ∈ B_disj}
  have hW_fin_open : IsOpen W_fin := by
    have h1 := A.continuousOn.isOpen_inter_preimage A.open_source
      ((isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const (y := R₀))).inter
        ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) (continuous_const (y := R₀))).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) (continuous_const (y := R₀)))))
    have h2 := h1.inter (hB_disj_open.preimage P.F.proj_continuous)
    convert h2 using 1
    ext y
    exact ⟨fun ⟨hA, ha1, ha2, ha3, hB⟩ => ⟨⟨hA, ha1, ha2, ha3⟩, hB⟩,
      fun ⟨⟨hA, ha1, ha2, ha3⟩, hB⟩ => ⟨hA, ha1, ha2, ha3, hB⟩⟩
  have hy0_W_fin : y0 ∈ W_fin :=
    ⟨hy0_A, by rw [hA0]; simpa using hR₀_pos, by rw [hA0]; simpa using hR₀_pos,
      by rw [hA0]; simpa using hR₀_pos, hy0_fib ▸ hb0_disj⟩
  have hW_fin_of_coord : ∀ k, ∀ v : ℂ × ℂ × (Fin md → ℂ),
      ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → v.2.2 = (B (b (idx₁ (idx₂ k)))).2 → A.symm v ∈ W_fin := by
    intro k v hv1 hv2 hv3
    have hs_lt : ‖v.2.2‖ < R₀ := hv3 ▸ hN₂ (k + N₂) (Nat.le_add_left N₂ k)
    have htarg : v ∈ A.target :=
      hAball v (hv1.trans_le (hR₀_le.trans (min_le_left _ _)))
        (hv2.trans_le (hR₀_le.trans (min_le_left _ _)))
        (hs_lt.trans_le (hR₀_le.trans (min_le_left _ _)))
    have hnorm : ‖v‖ < r_U := by
      have h1 : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by simp [Prod.norm_def]
      rw [h1]
      exact max_lt (hv1.trans_le (hR₀_le.trans (min_le_right _ _)))
        (max_lt (hv2.trans_le (hR₀_le.trans (min_le_right _ _)))
          (hs_lt.trans_le (hR₀_le.trans (min_le_right _ _))))
    have hmem := hr_U_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
    refine ⟨A.map_target htarg, ?_, ?_, ?_, hmem.1.2⟩
    · rw [A.right_inv htarg]; exact hv1
    · rw [A.right_inv htarg]; exact hv2
    · rw [A.right_inv htarg]; exact hs_lt
  have hsub_R0 : annulus 0 R₀ ⊆ annulus 0 R_base := annulus_mono le_rfl hR₀_pos hR₀_le
  have hσ_b_emb_R0 : ∀ flg k,
      Topology.IsOpenEmbedding (fun z : annulus 0 R₀ => σ_b flg (idx₂ k) z.1) := by
    intro flg k
    have hincl : Topology.IsOpenEmbedding
        (fun z : annulus 0 R₀ => (⟨z.1, hsub_R0 z.2⟩ : annulus 0 R_base)) := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.subtype_mk _) (fun z₁ z₂ h => Subtype.ext (Subtype.mk.inj h)) ?_
      intro U hU
      obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.1 hU
      have himg : (fun z : annulus 0 R₀ => (⟨z.1, hsub_R0 z.2⟩ : annulus 0 R_base)) ''
          ((Subtype.val : annulus 0 R₀ → ℂ) ⁻¹' U₀) =
          (Subtype.val : annulus 0 R_base → ℂ) ⁻¹' (U₀ ∩ annulus 0 R₀) := by
        ext ⟨z, hz⟩; simp [Set.mem_image]
      rw [himg]
      exact (hU₀.inter (isOpen_annulus 0 R₀)).preimage continuous_subtype_val
    exact (hσ_b_emb flg (idx₂ k)).comp hincl
  have hσ_b_eq_R0 : ∀ flg k (V : Set ℂ), MeasurableSet V → V ⊆ annulus 0 R₀ →
      chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R₀) (σ_b flg (idx₂ k)) V =
        floerActivityOn σ (S₀.rep (φ (idx₁ (idx₂ k)))).1.2.toData
          {p | ∃ t ∈ V, (S₀.L (φ (idx₁ (idx₂ k)))).point p = P.total (Ψ_b flg (idx₂ k) t)} := by
    intro flg k V hVm hVR0
    calc chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R₀) (σ_b flg (idx₂ k)) V
        = floerActivityOn σ (S₀.rep (φ (idx₁ (idx₂ k)))).1.2.toData
            ((σ_b flg (idx₂ k)) '' (V ∩ annulus 0 R₀)) :=
          chartActivityMeasure_apply _ (isOpen_annulus 0 R₀) (hσ_b_emb_R0 flg k) hVm
      _ = floerActivityOn σ (S₀.rep (φ (idx₁ (idx₂ k)))).1.2.toData
            ((σ_b flg (idx₂ k)) '' (V ∩ annulus 0 R_base)) := by
          rw [Set.inter_eq_left.2 hVR0, Set.inter_eq_left.2 (hVR0.trans hsub_R0)]
      _ = chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R_base) (σ_b flg (idx₂ k)) V :=
          (chartActivityMeasure_apply _ (isOpen_annulus 0 R_base) (hσ_b_emb flg (idx₂ k)) hVm).symm
      _ = floerActivityOn σ (S₀.rep (φ (idx₁ (idx₂ k)))).1.2.toData
            {p | ∃ t ∈ V, (S₀.L (φ (idx₁ (idx₂ k)))).point p = P.total (Ψ_b flg (idx₂ k) t)} :=
          hσ_b_eq flg (idx₂ k) V hVm (hVR0.trans hsub_R0)
  have h_tot_fin : ∀ flg, ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R₀) (σ_b flg (idx₂ k)) Set.univ ≤
        ENNReal.ofReal (m_b flg + h / 64) := by
    intro flg
    have hlt_j0 : L_b flg j₀ < m_b flg + h / 64 := by cases flg <;> linarith only [hj₀_T, hj₀_F, hh]
    have hev := ((hL_tend flg j₀).comp (tendsto_add_atTop_nat N₂)) (Iio_mem_nhds hlt_j0)
    filter_upwards [hev] with k hk
    have h1 : chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R₀) (σ_b flg (idx₂ k)) Set.univ =
        μ_b flg (idx₂ k) (annulus 0 R₀) := by
      rw [chartActivityMeasure_apply _ (isOpen_annulus 0 R₀) (hσ_b_emb_R0 flg k) MeasurableSet.univ,
        Set.univ_inter,
        chartActivityMeasure_apply _ (isOpen_annulus 0 R_base) (hσ_b_emb flg (idx₂ k)) (isOpen_annulus 0 R₀).measurableSet,
        Set.inter_eq_left.2 hsub_R0]
    rw [h1]
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top flg j₀ (idx₂ k))
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hk.le
  have h_near_fin : ∀ flg, ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal (m_b flg - h / 64) ≤
        chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R₀) (σ_b flg (idx₂ k)) (Metric.ball 0 ρ) := by
    intro flg ρ hρ
    obtain ⟨j₁, hj₁⟩ := exists_nat_one_div_lt hρ
    let j := max j₀ j₁
    have hrj_le_R₀ : r_seq j ≤ R₀ := hr_seq_anti (le_max_left j₀ j₁)
    have hrj_lt_ρ : r_seq j < ρ := (min_le_right _ _).trans_lt
      (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right j₀ j₁) 1)) hj₁)
    have hm_le_L : m_b flg ≤ L_b flg j := ciInf_le ⟨0, Set.forall_mem_range.mpr (hL_nonneg flg)⟩ j
    have hev := ((hL_tend flg j).comp (tendsto_add_atTop_nat N₂))
      (Ioi_mem_nhds (show m_b flg - h / 64 < L_b flg j by linarith only [hm_le_L, hh]))
    filter_upwards [hev] with k hk
    have hsub : annulus 0 (r_seq j) ⊆ Metric.ball (0 : ℂ) ρ ∩ annulus 0 R₀ := fun z hz =>
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hz.2.trans hrj_lt_ρ,
        annulus_mono le_rfl (hr_seq_pos j) hrj_le_R₀ hz⟩
    have hle_loc : μ_b flg (idx₂ k) (annulus 0 (r_seq j)) ≤
        chartActivityMeasure (S₀.rep (φ (idx₁ (idx₂ k)))).1.2 (annulus 0 R₀) (σ_b flg (idx₂ k)) (Metric.ball 0 ρ) := by
      rw [chartActivityMeasure_apply _ (isOpen_annulus 0 R_base) (hσ_b_emb flg (idx₂ k))
            (isOpen_annulus 0 (r_seq j)).measurableSet,
        Set.inter_eq_left.2 (annulus_mono le_rfl (hr_seq_pos j) (hr_seq_le j)),
        chartActivityMeasure_apply _ (isOpen_annulus 0 R₀) (hσ_b_emb_R0 flg k) Metric.isOpen_ball.measurableSet]
      exact floerActivityOn_mono _ (Set.image_mono hsub)
    refine le_trans ?_ hle_loc
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le_top flg j (idx₂ k))
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hk.le
  by_cases htrue_ge : h / 16 ≤ m_b true
  · exact exists_bubble_persistent_node_ordered hData hh S₀ hq₀ hq₀_lt_top
      P hP hP_top ((hφ.comp hidx₁).comp hidx₂) hy0_fib hy0_tot hstab0
      (hb.comp (hidx₁.comp hidx₂).tendsto_atTop)
      (fun k => hstab_b (idx₁ (idx₂ k))) (fun k => e (idx₁ (idx₂ k)))
      A B hR₀_pos hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid
      (fun v hv1 hv2 hv3 => hAball v (hv1.trans_le (hR₀_le.trans (min_le_left _ _)))
        (hv2.trans_le (hR₀_le.trans (min_le_left _ _)))
        (hv3.trans_le (hR₀_le.trans (min_le_left _ _))))
      (fun k => ⟨(hidx₁_ok (idx₂ k)).1.1.2, hN₂ (k + N₂) (Nat.le_add_left N₂ k), (hidx₁_ok (idx₂ k)).2.1⟩)
      hW_fin_open hy0_W_fin (fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩) hW_fin_of_coord
      (Ψ_b := fun flg k => Ψ_b flg (idx₂ k)) (fun _ _ => ⟨rfl, rfl⟩)
      (σ_b := fun flg k => σ_b flg (idx₂ k)) hσ_b_emb_R0 hσ_b_eq_R0
      hm_nonneg hm_sum htrue_ge h_tot_fin h_near_fin
  · have hfalse_ge : h / 16 ≤ m_b false := by linarith only [hm₀_ge, hm_sum, htrue_ge, hh]
    let swapH : Homeomorph (ℂ × ℂ × (Fin md → ℂ)) (ℂ × ℂ × (Fin md → ℂ)) :=
      { toFun := fun v => (v.2.1, v.1, v.2.2)
        invFun := fun v => (v.2.1, v.1, v.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let A_sw : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)) := A.transHomeomorph swapH
    have hsw_hol : ContMDiff 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω swapH :=
      ((contDiff_fst.comp contDiff_snd).prod (contDiff_fst.prod (contDiff_snd.comp contDiff_snd))).contMDiff
    have hA_sw_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A_sw A_sw.source :=
      hsw_hol.comp_contMDiffOn hA_hol
    have hAs_sw_hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω A_sw.symm A_sw.target :=
      hAs_hol.comp hsw_hol.contMDiffOn (fun v hv => hv)
    exact exists_bubble_persistent_node_ordered hData hh S₀ hq₀ hq₀_lt_top
      P hP hP_top ((hφ.comp hidx₁).comp hidx₂) hy0_fib hy0_tot hstab0
      (hb.comp (hidx₁.comp hidx₂).tendsto_atTop)
      (fun k => hstab_b (idx₁ (idx₂ k))) (fun k => e (idx₁ (idx₂ k)))
      A_sw B hR₀_pos hy0_A (by simp [A_sw, swapH, hA0]) hAB hA_sw_hol hAs_sw_hol
      hB_hol hBs_hol
      (fun y hy => by
        have h1 := hAid y hy
        change B (P.F.proj y) = ((A y).2.1 * (A y).1, (A y).2.2)
        rw [mul_comm]; exact h1)
      (fun v hv1 hv2 hv3 => hAball (v.2.1, v.1, v.2.2)
        (hv2.trans_le (hR₀_le.trans (min_le_left _ _)))
        (hv1.trans_le (hR₀_le.trans (min_le_left _ _)))
        (hv3.trans_le (hR₀_le.trans (min_le_left _ _))))
      (fun k => ⟨(hidx₁_ok (idx₂ k)).1.1.2, hN₂ (k + N₂) (Nat.le_add_left N₂ k), (hidx₁_ok (idx₂ k)).2.1⟩)
      hW_fin_open hy0_W_fin
      (fun y hy => ⟨hy.1, hy.2.2.1, hy.2.1, hy.2.2.2.1⟩)
      (fun k v hv1 hv2 hv3 => hW_fin_of_coord k (v.2.1, v.1, v.2.2) hv2 hv1 hv3)
      (Ψ_b := fun flg k => Ψ_b (!flg) (idx₂ k))
      (fun _ _ => ⟨rfl, rfl⟩)
      (σ_b := fun flg k => σ_b (!flg) (idx₂ k))
      (fun flg => hσ_b_emb_R0 (!flg))
      (fun flg => hσ_b_eq_R0 (!flg))
      (m_b := fun flg => m_b (!flg))
      (fun flg => hm_nonneg (!flg))
      (by simp only [Bool.not_true, Bool.not_false]; linarith only [hm_sum])
      hfalse_ge
      (fun flg => h_tot_fin (!flg))
      (fun flg => h_near_fin (!flg))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleNode
end
