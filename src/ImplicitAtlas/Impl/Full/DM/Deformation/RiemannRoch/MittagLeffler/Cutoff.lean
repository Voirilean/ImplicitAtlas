import ImplicitAtlas.Specs.Full.DM.MittagLefflerData

/-!
# Cut-off principal parts for a finite divisor

Knöppel, *Riemann surfaces*, §9.2.3 and the proof of Theorem 9.2.2: choose a coordinate disc at
`p` avoiding the other points of the (finite) divisor, and multiply the principal part
`(z - c)^{-E p}` by a radial cut-off.  The resulting section is smooth in the `E`-frame at every
point of `M`, and its `E`-coefficient at `p` is the cut-off itself, with value `1` at `p`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set Metric
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- A coordinate disc at `p` avoiding the other points of the finite divisor. -/
theorem exists_poleChart [T2Space M] (D : M → ℤ) (hD : (Function.support D).Finite) (p : M) :
    Nonempty (PoleChart D p) := by
  set e := chartAt ℂ p with he
  set F : Set M := Function.support D \ {p} with hF
  have hFc : IsClosed F := (hD.subset diff_subset).isClosed
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Fᶜ) := e.isOpen_inter_preimage_symm hFc.isOpen_compl
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' Fᶜ := by
    refine ⟨mem_chart_target ℂ p, ?_⟩
    rw [mem_preimage, he, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  have hsub : closedBall (e p) (2 * (ε/4)) ⊆ e.target ∩ e.symm ⁻¹' Fᶜ :=
    (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨⟨ε/4, by positivity, fun z hz => (hsub hz).1, fun z hz hne => ?_⟩⟩
  by_contra h
  exact (hsub hz).2 ⟨h, hne⟩

/-- The radial cut-off is smooth of every order. -/
theorem radial_smooth (r : ℝ) (c : ℂ) :
    ContDiff ℝ ∞ (fun w => (beta r (Complex.normSq (w - c)) : ℂ)) := by
  have hβ : ContDiff ℝ ∞ (beta r) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hn : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    have e : (fun w : ℂ => Complex.normSq w) = fun w => Complex.reCLM w * Complex.reCLM w
        + Complex.imCLM w * Complex.imCLM w := by
      funext w; simp [Complex.normSq_apply]
    rw [e]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Complex.ofRealCLM.contDiff.comp (hβ.comp (hn.comp (contDiff_id.sub contDiff_const)))

/-- At the pole the cut-off principal section has the smooth `E`-coefficient `radial`, which is `1`
at the centre. -/
theorem raw_center (D E : M → ℤ) (p : M) (A : PoleChart D p) :
    SmoothCoeff E (A.raw D E p) p (A.radial D p) ∧ A.radial D p (chartAt ℂ p p) = 1 := by
  refine ⟨⟨(radial_smooth A.r (chartAt ℂ p p)).contDiffAt, ?_⟩, ?_⟩
  · filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    have h1 : (chartAt ℂ p).symm z ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hz
    have h2 : chartAt ℂ p ((chartAt ℂ p).symm z) = z := (chartAt ℂ p).right_inv hz
    unfold PoleChart.raw PoleChart.radial bump
    rw [if_pos h1, h2, mul_comm]
  · unfold PoleChart.radial
    rw [sub_self, map_zero, beta_one A.pos (by positivity), Complex.ofReal_one]

/-- The cut-off principal section is smooth in the `E`-frame at every point. -/
theorem raw_smooth [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] (D E : M → ℤ) (p : M)
    (hne : ∀ x, x ≠ p → E x = D x) (A : PoleChart D p) (x : M) :
    ∃ H, SmoothCoeff E (A.raw D E p) x H := by
  by_cases hxp : x = p
  · subst x
    exact ⟨_, (raw_center D E p A).1⟩
  have hsub : closedBall (chartAt ℂ p p) A.r ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_closedBall (by linarith [A.pos])).trans A.chart_sub
  set K : Set M := (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) A.r with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ p).continuousOn_symm.mono hsub)).isClosed
  have hcont : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
    (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  have hx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  by_cases hxK : x ∈ K
  · obtain ⟨s, hs, hsx⟩ := hxK
    have hsrc : x ∈ (chartAt ℂ p).source := hsx ▸ (chartAt ℂ p).map_target (hsub hs)
    have hD : D x = 0 := by
      have h := A.avoids s (closedBall_subset_closedBall (by linarith [A.pos]) hs)
      rw [hsx] at h
      exact h hxp
    have hE : E x = 0 := (hne x hxp).trans hD
    have hdom : chartAt ℂ x x ∈ dom p x :=
      ⟨mem_chart_target ℂ x, by rw [mem_preimage, hx]; exact hsrc⟩
    have hτ := tr_analytic p x hdom
    have hτ0 : tr p x (chartAt ℂ x x) - chartAt ℂ p p ≠ 0 := by
      refine sub_ne_zero.2 fun h => hxp ?_
      have h' : chartAt ℂ p x = chartAt ℂ p p := by
        unfold tr at h; rwa [hx] at h
      exact (chartAt ℂ p).injOn hsrc (mem_chart_source ℂ p) h'
    refine ⟨fun z => A.radial D p (tr p x z) * (tr p x z - chartAt ℂ p p) ^ (-E p), ?_, ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun z => A.radial D p (tr p x z)) (chartAt ℂ x x) :=
        (radial_smooth A.r (chartAt ℂ p p)).contDiffAt.comp _
          ((hτ.contDiffAt (n := ∞)).restrict_scalars ℝ)
      have hz : AnalyticAt ℂ (fun w : ℂ => w ^ (-E p))
          (tr p x (chartAt ℂ x x) - chartAt ℂ p p) :=
        (differentiableOn_zpow (-E p) ({0}ᶜ : Set ℂ) (Or.inl (by simp))).analyticAt
          (isOpen_compl_singleton.mem_nhds hτ0)
      have h2 : AnalyticAt ℂ (fun z => (tr p x z - chartAt ℂ p p) ^ (-E p)) (chartAt ℂ x x) :=
        hz.comp_of_eq (hτ.sub analyticAt_const) rfl
      exact h1.mul ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ)
    · filter_upwards [(isOpen_dom p x).mem_nhds hdom] with z hz
      have h1 : (chartAt ℂ x).symm z ∈ (chartAt ℂ p).source := hz.2
      rw [hE, neg_zero, zpow_zero, one_mul]
      unfold PoleChart.raw PoleChart.radial bump tr
      rw [if_pos h1]
  · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
    have hev : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (chartAt ℂ x).symm z ∈ Kᶜ :=
      hcont.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds (by rw [hx]; exact hxK))
    filter_upwards [hev] with z hz
    unfold PoleChart.raw
    rw [bump_supp A.pos _ hz, Complex.ofReal_zero, zero_mul, mul_zero]

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
end
