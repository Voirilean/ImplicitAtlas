import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.EnergyBranch

/-!
# Universal Curve Patch Data

Extracts a holomorphic `DM.CurvePatch 0 (2 + S.r)` centered at `Dom.L_lim.markedCurve` from
`Genus0DMData` and sets up the holomorphic disc lifts `qLim` and `qSeq`.
-/

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

section Patch

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
  {C0 : FloerInteriorC0Limit S Dom ML}

/-- A holomorphic curve patch around `Dom.L_lim.markedCurve` carrying a tail of the `C0`
subsequence together with explicit marked-curve isomorphisms. -/
structure LimPatch (S : FloerMarkedSeq D x) (Dom : FloerDomainLimit S)
    (ML : FloerMorseLimit S Dom) (C0 : FloerInteriorC0Limit S Dom ML) where
  P : DM.CurvePatch 0 (2 + S.r)
  hhol : GW.CurvePatchHolomorphic P
  htot : letI := D.curves.points 0 (2 + S.r); Continuous P.total
  b0 : P.B
  e0 : GW.MarkedCurve.Iso (P.obj b0).val Dom.L_lim.markedCurve.val
  idx : ℕ → ℕ
  idx_mono : StrictMono idx
  b : ℕ → P.B
  b_tendsto : Tendsto b atTop (𝓝 b0)
  e : ∀ m, GW.MarkedCurve.Iso (P.obj (b m)).val
    (S.L (Dom.ψ₁ (ML.ψ₂ (C0.ψ₃ (idx m))))).markedCurve.val

/-- Construct a `LimPatch` from `Genus0DMData`. -/
theorem exists_limPatch {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (hDC : D.curves = C) :
    Nonempty (LimPatch S Dom ML C0) := by
  subst hDC
  have hsr : DM.stableRange 0 (2 + S.r) := by
    unfold DM.stableRange; have := S.r_pos; omega
  letI := D.curves.curves 0 (2 + S.r)
  letI := D.curves.points 0 (2 + S.r)
  obtain ⟨-, -, -, -, -, hx, -, -⟩ := hData.atlas S.r hsr
  have hhol := hData.holomorphic S.r hsr
    (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)
  have hx' := hx (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)
  generalize A 0 (2 + S.r) hsr
    (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve) = P at hx' hhol
  obtain ⟨⟨b0, hb0⟩, -, hbo, htc, -⟩ := hx'
  have he0 : Nonempty (GW.MarkedCurve.Iso (P.obj b0).val Dom.L_lim.markedCurve.val) := by
    obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ (P.obj b0) Dom.L_lim.markedCurve).1
      (show DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) (P.obj b0) = _ from hb0)
    obtain ⟨e, -⟩ := (DM.iso_mem_iff).1 hf
    exact ⟨e⟩
  haveI : (𝓝 b0).IsCountablyGenerated := by
    rw [← (chartAt (DM.BaseModel 0 (2 + S.r)) b0).symm_map_nhds_eq (mem_chart_source _ b0)]
    haveI : (𝓝 (chartAt (DM.BaseModel 0 (2 + S.r)) b0 b0)).IsCountablyGenerated :=
      Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated
    exact Filter.map.isCountablyGenerated _ _
  obtain ⟨V, hV⟩ := (𝓝 b0).exists_antitone_basis
  let sub0 : ℕ → ℕ := fun m => Dom.ψ₁ (ML.ψ₂ (C0.ψ₃ m))
  have hsub0_mono : StrictMono sub0 := Dom.ψ₁_mono.comp (ML.ψ₂_mono.comp C0.ψ₃_mono)
  let y : ℕ → DM.StableClasses 0 (2 + S.r) :=
    fun m => DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) (S.L (sub0 m)).markedCurve
  have hy_conv : Tendsto y atTop
      (𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)) := by
    rw [Dom.base_eq]
    exact S.conv.comp hsub0_mono.tendsto_atTop
  have hy : ∀ k, ∀ᶠ m in atTop, y m ∈ P.base '' V k := by
    intro k
    refine hy_conv.eventually (p := fun t => t ∈ P.base '' V k) ?_
    show P.base '' V k ∈ 𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)
    rw [← hb0]
    exact hbo.image_mem_nhds (hV.toHasBasis.mem_of_mem trivial)
  let μ : ℕ → ℕ := fun m => Nat.findGreatest (fun k => y m ∈ P.base '' V k) m
  let b : ℕ → P.B := fun m => if h : y m ∈ P.base '' V (μ m) then h.choose else b0
  have hb : ∀ k, ∀ᶠ m in atTop, b m ∈ V k ∧ P.base (b m) = y m := by
    intro k
    filter_upwards [hy k, eventually_ge_atTop k] with m hm hmk
    have h1 : k ≤ μ m := Nat.le_findGreatest hmk hm
    have h2 : y m ∈ P.base '' V (μ m) :=
      Nat.findGreatest_spec (P := fun k => y m ∈ P.base '' V k) hmk hm
    have h3 : b m = h2.choose := dif_pos h2
    rw [h3]
    exact ⟨hV.antitone h1 h2.choose_spec.1, h2.choose_spec.2⟩
  have hb_tendsto : Tendsto b atTop (𝓝 b0) :=
    hV.toHasBasis.tendsto_right_iff.2 fun k _ => (hb k).mono fun _ h => h.1
  have hev : ∀ᶠ m in atTop,
      Nonempty (GW.MarkedCurve.Iso (P.obj (b m)).val (S.L (sub0 m)).markedCurve.val) := by
    filter_upwards [hb 0] with m hm
    obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ (P.obj (b m)) (S.L (sub0 m)).markedCurve).1 hm.2
    obtain ⟨e, -⟩ := (DM.iso_mem_iff).1 hf
    exact ⟨e⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  exact ⟨{
    P := P
    hhol := hhol
    htot := htc
    b0 := b0
    e0 := Classical.choice he0
    idx := fun m => m + M₀
    idx_mono := fun _ _ h => Nat.add_lt_add_right h M₀
    b := fun m => b (m + M₀)
    b_tendsto := hb_tendsto.comp (tendsto_add_atTop_nat M₀)
    e := fun m => Classical.choice (hM₀ (m + M₀) (Nat.le_add_left M₀ m))
  }⟩

namespace LimPatch

variable (LP : LimPatch S Dom ML C0)

def ρ (m : ℕ) : ℕ := ML.ψ₂ (C0.ψ₃ (LP.idx m))

theorem ρ_mono : StrictMono LP.ρ :=
  ML.ψ₂_mono.comp (C0.ψ₃_mono.comp LP.idx_mono)

def sub (m : ℕ) : ℕ := Dom.ψ₁ (LP.ρ m)

theorem sub_mono : StrictMono LP.sub :=
  Dom.ψ₁_mono.comp LP.ρ_mono

def rep (m : ℕ) : FloerTrajectory σ γm γp (S.rep (LP.sub m)).1.1 :=
  (S.rep (LP.sub m)).1.2

def qLim (Dc : DiscChart LP.P LP.b0) (z : ℂ) : Dom.tree.Preimage :=
  Dom.L_lim.presentation.normal (LP.e0.lift (Dc.lam LP.b0 z))

def qSeq (Dc : DiscChart LP.P LP.b0) (m : ℕ) (z : ℂ) : (LP.rep m).tree.Preimage :=
  (S.L (LP.sub m)).presentation.normal ((LP.e m).lift (Dc.lam (LP.b m) z))

theorem point_qLim (Dc : DiscChart LP.P LP.b0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) :
    Dom.L_lim.point (LP.qLim Dc z) = LP.P.total (Dc.ψ z LP.b0) := by
  unfold FloerAuxMarks.point qLim
  rw [← Dom.L_lim.presentation.commute, Homeomorph.symm_apply_apply]
  change GW.intoUniversal Dom.L_lim.markedCurve
    (Dom.L_lim.markedCurve.val.curve.ν (LP.e0.lift (Dc.lam LP.b0 z))) = _
  rw [← LP.e0.hom_ν]
  exact (intoUniversal_iso LP.e0 _).trans (by rw [← total_pt, Dc.pt_lam LP.b0 Dc.mem_V z hz])

theorem point_qSeq (Dc : DiscChart LP.P LP.b0) {m : ℕ} (hm : LP.b m ∈ Dc.V)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) :
    (S.L (LP.sub m)).point (LP.qSeq Dc m z) = LP.P.total (Dc.ψ z (LP.b m)) := by
  unfold FloerAuxMarks.point qSeq
  rw [← (S.L (LP.sub m)).presentation.commute, Homeomorph.symm_apply_apply]
  change GW.intoUniversal (S.L (Dom.ψ₁ (ML.ψ₂ (C0.ψ₃ (LP.idx m))))).markedCurve
    ((S.L (Dom.ψ₁ (ML.ψ₂ (C0.ψ₃ (LP.idx m))))).markedCurve.val.curve.ν
      ((LP.e m).lift (Dc.lam (LP.b m) z))) = _
  rw [← (LP.e m).hom_ν]
  exact (intoUniversal_iso (LP.e m) _).trans (by rw [← total_pt, Dc.pt_lam (LP.b m) hm z hz])

theorem qLim_contOn (Dc : DiscChart LP.P LP.b0) :
    ContinuousOn (LP.qLim Dc) (Metric.ball (0 : ℂ) Dc.r) :=
  Dom.L_lim.presentation.normal.continuous.comp_continuousOn
    (LP.e0.lift.continuous.comp_continuousOn (Dc.hol_lam LP.b0 Dc.mem_V).continuousOn)

theorem qSeq_contOn (Dc : DiscChart LP.P LP.b0) {m : ℕ} (hm : LP.b m ∈ Dc.V) :
    ContinuousOn (LP.qSeq Dc m) (Metric.ball (0 : ℂ) Dc.r) :=
  (S.L (LP.sub m)).presentation.normal.continuous.comp_continuousOn
    ((LP.e m).lift.continuous.comp_continuousOn (Dc.hol_lam (LP.b m) hm).continuousOn)

theorem qLim_branch_const (Dc : DiscChart LP.P LP.b0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) :
    (LP.qLim Dc z).1 = (LP.qLim Dc 0).1 := by
  by_contra hne
  have hconn : IsPreconnected ((fun w => (LP.qLim Dc w).1) '' Metric.ball (0 : ℂ) Dc.r) :=
    (convex_ball (0 : ℂ) Dc.r).isPreconnected.image _
      (continuous_fst.comp_continuousOn (LP.qLim_contOn Dc))
  let U : Set Dom.tree.Branch := {y | y = (LP.qLim Dc 0).1}
  let V : Set Dom.tree.Branch := {y | y ≠ (LP.qLim Dc 0).1}
  obtain ⟨_, -, hyU, hyV⟩ := hconn U V (isOpen_discrete U) (isOpen_discrete V)
    (fun y _ => em (y = (LP.qLim Dc 0).1))
    ⟨_, ⟨0, Metric.mem_ball_self Dc.pos, rfl⟩, rfl⟩
    ⟨_, ⟨z, hz, rfl⟩, hne⟩
  exact hyV hyU

theorem qSeq_branch_const (Dc : DiscChart LP.P LP.b0) {m : ℕ} (hm : LP.b m ∈ Dc.V)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) :
    (LP.qSeq Dc m z).1 = (LP.qSeq Dc m 0).1 := by
  by_contra hne
  have hconn : IsPreconnected ((fun w => (LP.qSeq Dc m w).1) '' Metric.ball (0 : ℂ) Dc.r) :=
    (convex_ball (0 : ℂ) Dc.r).isPreconnected.image _
      (continuous_fst.comp_continuousOn (LP.qSeq_contOn Dc hm))
  let U : Set (LP.rep m).tree.Branch := {y | y = (LP.qSeq Dc m 0).1}
  let V : Set (LP.rep m).tree.Branch := {y | y ≠ (LP.qSeq Dc m 0).1}
  obtain ⟨_, -, hyU, hyV⟩ := hconn U V (isOpen_discrete U) (isOpen_discrete V)
    (fun y _ => em (y = (LP.qSeq Dc m 0).1))
    ⟨_, ⟨0, Metric.mem_ball_self Dc.pos, rfl⟩, rfl⟩
    ⟨_, ⟨z, hz, rfl⟩, hne⟩
  exact hyV hyU

theorem qSeq_hol (Dc : DiscChart LP.P LP.b0) {m : ℕ} (hm : LP.b m ∈ Dc.V) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (LP.qSeq Dc m z).2) (Metric.ball (0 : ℂ) Dc.r) := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (LP.e m).lift (Dc.lam (LP.b m) z))
      (Metric.ball (0 : ℂ) Dc.r) :=
    (LP.e m).lift.contMDiff.comp_contMDiffOn (Dc.hol_lam (LP.b m) hm)
  exact ((S.L (LP.sub m)).presentation.forwardHolomorphic (LP.qSeq Dc m 0).1).comp h1
    (fun z hz => LP.qSeq_branch_const Dc hm hz)

theorem qSeq_injOn (Dc : DiscChart LP.P LP.b0) {m : ℕ} (hm : LP.b m ∈ Dc.V) :
    Set.InjOn (fun z => (LP.qSeq Dc m z).2) (Metric.ball (0 : ℂ) Dc.r) := by
  intro z₁ hz₁ z₂ hz₂ h
  have hfst : (LP.qSeq Dc m z₁).1 = (LP.qSeq Dc m z₂).1 :=
    (LP.qSeq_branch_const Dc hm hz₁).trans (LP.qSeq_branch_const Dc hm hz₂).symm
  have hpair : LP.qSeq Dc m z₁ = LP.qSeq Dc m z₂ := Prod.ext hfst h
  have hl := (LP.e m).lift.injective ((S.L (LP.sub m)).presentation.normal.injective hpair)
  exact Dc.injOn_lam hm hz₁ hz₂ hl

end LimPatch

end Patch

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
