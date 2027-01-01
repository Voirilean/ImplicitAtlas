import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

/-! Total-space assembly of the preglued family `g.u` and continuity of the neck
pregluing vector `neckVec` at every point of the central-fibre neck annulus. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context}

open Classical in
/-- Assemble `g.u p` over `g.D.Ω` into a map on the total space `g.D.S.P.T`. -/
def totalMap (g : G I) (w : g.D.S.P.T) : I.X :=
  let p := g.D.inv (g.D.S.P.F.proj w)
  if h : g.D.S.P.F.proj w = g.D.base p then
    g.u p ⟨w, h⟩
  else
    g.u 0 ((g.D.norm 0).ν (Classical.choice (g.D.norm 0).surface.nonempty))

private theorem u_congr {g : G I} {p₁ p₂ : g.D.P} (hp : p₁ = p₂)
    {q₁ : g.D.C p₁} {q₂ : g.D.C p₂} (hq : q₁.val = q₂.val) :
    g.u p₁ q₁ = g.u p₂ q₂ := by
  subst hp
  exact congrArg (g.u p₁) (Subtype.ext hq)

theorem totalMap_apply {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (q : g.D.C p) :
    totalMap g q.val = g.u p q := by
  have hproj : g.D.S.P.F.proj q.val = g.D.base p := q.property
  have hinv : g.D.inv (g.D.S.P.F.proj q.val) = p := by
    rw [hproj]
    exact hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
  have hbase : g.D.S.P.F.proj q.val = g.D.base (g.D.inv (g.D.S.P.F.proj q.val)) := by
    rw [hinv, hproj]
  unfold totalMap
  dsimp only
  rw [dif_pos hbase]
  exact u_congr hinv rfl

/-- The pregluing vector in tube coordinates at node `j`, written on `(a, z)`. -/
def neckVec (g : G I) (j : Fin g.D.N) (a : ℂ) (z : ℂ × ℂ) : I.V :=
  if a = 0 then
    branch g j true z.1 + branch g j false z.2
  else
    g.blend.χ (length a - (-Real.log ‖z.1‖)) • branch g j true z.1 +
    g.blend.χ (length a - (-Real.log ‖z.2‖)) • branch g j false z.2

private theorem log_add_mul {a : ℂ} (ha : a ≠ 0) {z : ℂ × ℂ} (hz : z.1 * z.2 = a) :
    -Real.log ‖z.1‖ + -Real.log ‖z.2‖ = 6 * length a := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (hz.symm ▸ ha)
  have h : Real.log ‖a‖ = Real.log ‖z.1‖ + Real.log ‖z.2‖ := by
    rw [← hz, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]
  unfold length
  linarith

theorem preglue_eq_exp_neckVec {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) {z : ℂ × ℂ} (hz : z ∈ ann (p.1 j) 1) :
    g.u p (g.c.pair p j z) = g.tube.exp (g.node j) (neckVec g j (p.1 j) z) := by
  have hP := (hg.2.2.2.2.1.2.2 p hp).2.2.2 j
  have hN := (hg.2.2.1.2 p hp).2.2 j
  by_cases ha : p.1 j = 0
  · by_cases hz0 : z = 0
    · rw [hz0, hP.1 ha]
      simp only [neckVec, if_pos ha, Prod.fst_zero, Prod.snd_zero, branch_zero hg, add_zero]
      exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1.symm
    · have hmul : z.1 * z.2 = 0 := hz.1.trans ha
      have hcase : (z.1 ≠ 0 ∧ z.2 = 0) ∨ (z.2 ≠ 0 ∧ z.1 = 0) := by
        rcases mul_eq_zero.mp hmul with h1 | h2
        · refine Or.inr ⟨?_, h1⟩
          intro h2
          exact hz0 (Prod.ext h1 h2)
        · refine Or.inl ⟨?_, h2⟩
          intro h1
          exact hz0 (Prod.ext h1 h2)
      have hbranch : ∀ (b : Bool) (t : ℂ), t ≠ 0 → ‖t‖ < 1 → z = inc b t →
          g.u p (g.c.pair p j z) = g.tube.exp (g.node j) (neckVec g j (p.1 j) z) := by
        intro b t ht ht1 hzeq
        obtain ⟨y, hy, hy1⟩ := disc_surj ht
        have hpos : 0 < y 1 := by
          rw [hy1]
          have := Real.log_neg (norm_pos_iff.mpr ht) ht1
          linarith
        have hvalid : valid (p.1 j) (y 1) := ⟨hpos.le, Or.inl ha⟩
        have hwide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
        have hend : g.c.endPt p j b y = g.c.pair p j z := by
          rw [(hN.2.2.2 b).2 y hwide |>.1, ha, box_zero, hy, hzeq]
        rw [← hend, (hP.2 b y hvalid).1]
        congr 1
        have hbr := old_eq_branch hg j b (y := y) (by linarith)
        simp only [G.flat, if_pos ha, hbr, hy, neckVec, if_pos ha, hzeq]
        cases b <;> simp [inc, branch_zero hg]
      rcases hcase with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact hbranch true z.1 h1 hz.2.1 (Prod.ext rfl h2)
      · exact hbranch false z.2 h2 hz.2.2 (Prod.ext h1 rfl)
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (hz.1.symm ▸ ha)
    obtain ⟨y, hy, hy1⟩ := disc_surj h1
    have hlog1 : 0 < -Real.log ‖z.1‖ := by
      have := Real.log_neg (norm_pos_iff.mpr h1) hz.2.1
      linarith
    have hlog2 : 0 < -Real.log ‖z.2‖ := by
      have := Real.log_neg (norm_pos_iff.mpr h2) hz.2.2
      linarith
    have hsum := log_add_mul ha hz.1
    have hy1_pos : 0 < y 1 := by linarith
    have hy1_lt : y 1 < 6 * length (p.1 j) := by linarith
    have hvalid : valid (p.1 j) (y 1) := ⟨hy1_pos.le, Or.inr hy1_lt.le⟩
    have hwide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
    have hbox : box (p.1 j) true y = z := by
      simp only [box, ite_true, hy]
      exact Prod.ext rfl (by rw [← hz.1, mul_div_cancel_left₀ _ h1])
    have hend : g.c.endPt p j true y = g.c.pair p j z := by
      rw [((hN.2.2.2 true).2 y hwide).1, hbox]
    rw [← hend, (hP.2 true y hvalid).1]
    congr 1
    have hlen : 0 ≤ length (p.1 j) := by linarith [hN.1 ha]
    simp only [G.flat, if_neg ha]
    rw [preglue_eq_sum g.blend hlen]
    have hseam_eq : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0) =
        ((seam (p.1 j) y) 1, (seam (p.1 j) y) 0) := rfl
    rw [hseam_eq]
    have hseam1 : (seam (p.1 j) y) 1 = -Real.log ‖z.2‖ := by
      change 6 * length (p.1 j) - y 1 = -Real.log ‖z.2‖
      linarith
    have hseam_disc : disc (seam (p.1 j) y) = z.2 := by
      rw [disc_seam ha y, hy, ← hz.1, mul_div_cancel_left₀ _ h1]
    have hbr1 := old_eq_branch hg j true (y := y) (by linarith)
    have hbr2 := old_eq_branch hg j false (y := seam (p.1 j) y) (by linarith)
    simp only [Bool.not_true]
    rw [hbr1, hy, hbr2, hseam_disc, hy1, hseam1]
    simp only [neckVec, if_neg ha]

theorem neckVec_zero_mem_expDom {g : G I} (hg : g.Good) (j : Fin g.D.N)
    {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ ann 0 1) : neckVec g j 0 z₀ ∈ expDom g (g.node j) := by
  by_cases h0 : z₀ = 0
  · simp only [neckVec, if_pos rfl, h0, Prod.fst_zero, Prod.snd_zero, branch_zero hg, add_zero]
    exact zero_dom hg (g.node j)
  · rcases mul_eq_zero.mp hz₀.1 with h1 | h2
    · have hEq : neckVec g j 0 z₀ = branch g j false z₀.2 := by
        simp [neckVec, h1, branch_zero hg]
      rw [hEq]
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (branch_target hg j false hz₀.2.2)).2.1
    · have hEq : neckVec g j 0 z₀ = branch g j true z₀.1 := by
        simp [neckVec, h2, branch_zero hg]
      rw [hEq]
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (branch_target hg j true hz₀.2.1)).2.1

theorem tendsto_neckVec {g : G I} (hg : g.Good) (j : Fin g.D.N)
    {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ ann 0 1) :
    Tendsto (fun t : g.D.P × (ℂ × ℂ) => neckVec g j (t.1.1 j) t.2)
      (𝓝[{t : g.D.P × (ℂ × ℂ) | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 1}] (0, z₀))
      (𝓝 (neckVec g j 0 z₀)) := by
  set S : Set (g.D.P × (ℂ × ℂ)) := {t | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 1}
  have hc1 : ContinuousAt (fun t : g.D.P × (ℂ × ℂ) => branch g j true t.2.1) (0, z₀) :=
    ContinuousAt.comp (g := branch g j true) (f := fun t : g.D.P × (ℂ × ℂ) => t.2.1)
      (x := ((0 : g.D.P), z₀))
      (branch_smooth hg j true hz₀.2.1).continuousAt
      (continuous_fst.comp continuous_snd).continuousAt
  have hc2 : ContinuousAt (fun t : g.D.P × (ℂ × ℂ) => branch g j false t.2.2) (0, z₀) :=
    ContinuousAt.comp (g := branch g j false) (f := fun t : g.D.P × (ℂ × ℂ) => t.2.2)
      (x := ((0 : g.D.P), z₀))
      (branch_smooth hg j false hz₀.2.2).continuousAt
      (continuous_snd.comp continuous_snd).continuousAt
  by_cases h0 : z₀ = 0
  · subst h0
    have hval : neckVec g j 0 (0 : ℂ × ℂ) = 0 := by
      simp [neckVec, branch_zero hg]
    rw [hval, tendsto_zero_iff_norm_tendsto_zero]
    have hsum : Tendsto (fun t : g.D.P × (ℂ × ℂ) =>
        ‖branch g j true t.2.1‖ + ‖branch g j false t.2.2‖) (𝓝[S] (0, (0 : ℂ × ℂ))) (𝓝 0) := by
      have ht1 : Tendsto (fun t : g.D.P × (ℂ × ℂ) => ‖branch g j true t.2.1‖)
          (𝓝[S] (0, (0 : ℂ × ℂ))) (𝓝 0) := by
        simpa [branch_zero hg] using hc1.norm.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t : g.D.P × (ℂ × ℂ) => ‖branch g j false t.2.2‖)
          (𝓝[S] (0, (0 : ℂ × ℂ))) (𝓝 0) := by
        simpa [branch_zero hg] using hc2.norm.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht1.add ht2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun t => ?_) hsum
    by_cases ha : t.1.1 j = 0
    · simp only [neckVec, if_pos ha]
      exact norm_add_le _ _
    · simp only [neckVec, if_neg ha]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)
      · rw [norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)
  · have hcoord : ContinuousAt (fun t : g.D.P × (ℂ × ℂ) => t.1.1 j) (0, z₀) :=
      ((continuous_apply j).comp continuous_fst).comp continuous_fst |>.continuousAt
    have hside : ∀ (b : Bool), cmp b z₀ ≠ 0 → cmp (!b) z₀ = 0 →
        Tendsto (fun t : g.D.P × (ℂ × ℂ) => neckVec g j (t.1.1 j) t.2)
          (𝓝[S] (0, z₀)) (𝓝 (neckVec g j 0 z₀)) := by
      intro b hne hze
      set M : ℝ := -Real.log ‖cmp b z₀‖ + 1
      have hcb : ContinuousAt (fun t : g.D.P × (ℂ × ℂ) => cmp b t.2) (0, z₀) :=
        ((contDiff_cmp b).continuous.comp continuous_snd).continuousAt
      have hev_ne : ∀ᶠ t : g.D.P × (ℂ × ℂ) in 𝓝 ((0 : g.D.P), z₀), cmp b t.2 ≠ 0 :=
        hcb.eventually_ne hne
      have hev_log : ∀ᶠ t : g.D.P × (ℂ × ℂ) in 𝓝 ((0 : g.D.P), z₀), -Real.log ‖cmp b t.2‖ < M := by
        have hcont : ContinuousAt (fun t : g.D.P × (ℂ × ℂ) => -Real.log ‖cmp b t.2‖) (0, z₀) :=
          ((hcb.norm.log (norm_ne_zero_iff.mpr hne)).neg)
        exact hcont.eventually (Iio_mem_nhds (by dsimp [M]; linarith))
      have hev_a : ∀ᶠ t : g.D.P × (ℂ × ℂ) in 𝓝 ((0 : g.D.P), z₀),
          ‖t.1.1 j‖ < Real.exp (-6 * (M + 1)) := by
        have h0a : (0 : g.D.P).1 j = 0 := rfl
        exact hcoord.norm.eventually
          (Iio_mem_nhds (by change ‖(0 : g.D.P).1 j‖ < _; rw [h0a, norm_zero]; exact Real.exp_pos _))
      have hev_eq : ∀ᶠ t : g.D.P × (ℂ × ℂ) in 𝓝[S] ((0 : g.D.P), z₀),
          neckVec g j (t.1.1 j) t.2 = branch g j b (cmp b t.2) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_ne,
          nhdsWithin_le_nhds hev_log, nhdsWithin_le_nhds hev_a] with t ht htne htlog hta
        by_cases ha : t.1.1 j = 0
        · have hother : cmp (!b) t.2 = 0 := by
            cases b
            · exact (mul_eq_zero.mp (ht.2.1.trans ha)).resolve_right htne
            · exact (mul_eq_zero.mp (ht.2.1.trans ha)).resolve_left htne
          cases b
          · simp [Plumbing.Preglue.Basic.cmp] at hother
            simp [neckVec, ha, Plumbing.Preglue.Basic.cmp, hother, branch_zero hg]
          · simp [Plumbing.Preglue.Basic.cmp] at hother
            simp [neckVec, ha, Plumbing.Preglue.Basic.cmp, hother, branch_zero hg]
        · have hlen_gt : M + 1 < length (t.1.1 j) := by
            have hlog_lt : Real.log ‖t.1.1 j‖ < -6 * (M + 1) := by
              rw [← Real.log_exp (-6 * (M + 1))]
              exact Real.log_lt_log (norm_pos_iff.mpr ha) hta
            rw [length, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
            linarith
          have hsum := log_add_mul ha ht.2.1
          have hMpos : 0 < M := by
            have hlt : Real.log ‖cmp b z₀‖ < 0 := by
              cases b
              · exact Real.log_neg (norm_pos_iff.mpr hne) hz₀.2.2
              · exact Real.log_neg (norm_pos_iff.mpr hne) hz₀.2.1
            change 0 < -Real.log ‖cmp b z₀‖ + 1
            linarith
          cases b
          · change -Real.log ‖t.2.2‖ < M at htlog
            simp only [neckVec, if_neg ha, Plumbing.Preglue.Basic.cmp, Bool.false_eq_true, ite_false]
            rw [g.blend.zero_of_nonpos _ (by linarith), g.blend.one_of_one_le _ (by linarith),
              zero_smul, one_smul, zero_add]
          · change -Real.log ‖t.2.1‖ < M at htlog
            simp only [neckVec, if_neg ha, Plumbing.Preglue.Basic.cmp, ite_true]
            rw [g.blend.one_of_one_le _ (by linarith), g.blend.zero_of_nonpos _ (by linarith),
              one_smul, zero_smul, add_zero]
      have hval : neckVec g j 0 z₀ = branch g j b (cmp b z₀) := by
        cases b
        · simp [Plumbing.Preglue.Basic.cmp] at hze
          simp [neckVec, Plumbing.Preglue.Basic.cmp, hze, branch_zero hg]
        · simp [Plumbing.Preglue.Basic.cmp] at hze
          simp [neckVec, Plumbing.Preglue.Basic.cmp, hze, branch_zero hg]
      rw [hval]
      refine Tendsto.congr' (hev_eq.mono fun _ h => h.symm) ?_
      cases b
      · exact hc2.tendsto.mono_left nhdsWithin_le_nhds
      · exact hc1.tendsto.mono_left nhdsWithin_le_nhds
    rcases mul_eq_zero.mp hz₀.1 with h1 | h2
    · exact hside false (fun h2 => h0 (Prod.ext h1 h2)) h1
    · exact hside true (fun h1 => h0 (Prod.ext h1 h2)) h2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass
end
