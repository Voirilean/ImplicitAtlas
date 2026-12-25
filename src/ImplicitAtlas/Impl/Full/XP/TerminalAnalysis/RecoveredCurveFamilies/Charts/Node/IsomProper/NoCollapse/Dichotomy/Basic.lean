import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart.Basic

/-!
# A limit of fibre isomorphisms which hits a node is constant on the branch

Deligne–Mumford 1969, §1, Theorem (1.11).  Let `f` be the limit at the smooth points of the
central fibre of isomorphisms between nearby fibres.  Near a smooth point sent to a node, read the
isomorphisms in node coordinates `X Y = τ` along holomorphic discs.  If the limit of `Y` were not
identically zero, Hurwitz's theorem would give zeros of the `Y`-coordinates of the isomorphisms;
there `τ` vanishes, so the `X`-coordinate vanishes identically and a smooth point would be sent to
a node.  Hence both coordinates vanish in the limit, `f` is locally the node, and connectedness of
the branch finishes the proof.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart

/-! ### Facts on holomorphic functions on a disc -/

/-- **Hurwitz.** If the locally uniform limit of holomorphic functions has a zero at the centre of
the disc and is not identically zero, then the functions eventually have zeros in the disc. -/
theorem eventually_exists_zero {h : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hlim : TendstoLocallyUniformlyOn h G atTop (ball (0 : ℂ) r))
    (hh : ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball (0 : ℂ) r))
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) r)) (h0 : G 0 = 0)
    (hne : ¬ EqOn G 0 (ball (0 : ℂ) r)) :
    ∀ᶠ k in atTop, ∃ w ∈ ball (0 : ℂ) r, h k w = 0 := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hGa : AnalyticAt ℂ G 0 := hG.analyticAt (isOpen_ball.mem_nhds h0b)
  have hiso : ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z ≠ 0 := by
    refine hGa.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz => hne ?_
    exact (hG.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected h0b hz
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨ρ₀, hρ₀, hρ⟩ := Metric.eventually_nhds_iff_ball.1 hiso
  set ρ : ℝ := min ρ₀ r / 2 with hρdef
  have hρpos : 0 < ρ := by
    have := lt_min hρ₀ hr
    positivity
  have hρ1 : ρ < ρ₀ := by
    have h1 := min_le_left ρ₀ r
    have h2 := lt_min hρ₀ hr
    rw [hρdef]; linarith
  have hρ2 : ρ < r := by
    have h1 := min_le_right ρ₀ r
    have h2 := lt_min hρ₀ hr
    rw [hρdef]; linarith
  have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, z ∈ ball (0 : ℂ) r ∧ G z ≠ 0 := by
    intro z hz
    have hz' : ‖z‖ = ρ := mem_sphere_zero_iff_norm.1 hz
    refine ⟨mem_ball_zero_iff.2 (by rw [hz']; exact hρ2), ?_⟩
    refine hρ z (mem_ball_zero_iff.2 (by rw [hz']; exact hρ1)) ?_
    intro h
    rw [mem_singleton_iff] at h
    rw [h, norm_zero] at hz'
    exact hρpos.ne hz'
  have hcpt : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r := closedBall_subset_ball hρ2
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρpos.le)
    (f := fun z => ‖G z‖) ((hG.continuousOn.mono (sphere_subset_closedBall.trans hcpt)).norm)
  set m : ℝ := ‖G z₀‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (hsph z₀ hz₀).2
  have hun : TendstoUniformlyOn h G atTop (closedBall (0 : ℂ) ρ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hlim _ hcpt
      (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hun (m / 2) (by positivity), hh] with k hk hd
  by_contra hcon
  push_neg at hcon
  have hnz : ∀ z ∈ closedBall (0 : ℂ) ρ, h k z ≠ 0 := fun z hz => hcon z (hcpt hz)
  have hinv : DifferentiableOn ℂ (fun z => (h k z)⁻¹) (closedBall (0 : ℂ) ρ) :=
    (hd.mono hcpt).inv hnz
  have hdc : DiffContOnCl ℂ (fun z => (h k z)⁻¹) (ball (0 : ℂ) ρ) := by
    refine ⟨hinv.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) hρpos.ne']
    exact hinv.continuousOn
  have hbound : ∀ z ∈ frontier (ball (0 : ℂ) ρ), ‖(h k z)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hρpos.ne'] at hz
    have h1 : m ≤ ‖G z‖ := hmin hz
    have h2 := hk z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le (G z) (h k z)
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (by linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hbound
    (subset_closure (mem_ball_self hρpos))
  have h4 := hk 0 (mem_closedBall_self hρpos.le)
  rw [h0, dist_zero_left] at h4
  rw [norm_inv] at hmax
  have h5 : 0 < ‖h k 0‖ := norm_pos_iff.2 (hnz 0 (mem_closedBall_self hρpos.le))
  have h6 := (inv_le_inv₀ h5 (by positivity : (0 : ℝ) < m / 2)).1 hmax
  linarith

/-- On a disc, a vanishing product of holomorphic functions has a vanishing factor. -/
theorem eqOn_zero_of_mul {f g : ℂ → ℂ} {r : ℝ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) r))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) r)) (h : ∀ w ∈ ball (0 : ℂ) r, f w * g w = 0)
    (hf0 : ¬ EqOn f 0 (ball (0 : ℂ) r)) : EqOn g 0 (ball (0 : ℂ) r) := by
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ ball (0 : ℂ) r, f w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf0 fun w hw => hcon w hw
  refine (hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) r).isPreconnected hw ?_
  have hfc : ContinuousAt f w := (hf.differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt
  filter_upwards [hfc.eventually_ne hfw, isOpen_ball.mem_nhds hw] with v hv hvb
  exact (mul_eq_zero.1 (h v hvb)).resolve_left hv

/-- The limit of one node coordinate vanishes. -/
theorem limit_eq_zero {h₁ h₂ : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {t : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hlim : TendstoLocallyUniformlyOn h₂ G atTop (ball (0 : ℂ) r))
    (hd₁ : ∀ᶠ k in atTop, DifferentiableOn ℂ (h₁ k) (ball (0 : ℂ) r))
    (hd₂ : ∀ᶠ k in atTop, DifferentiableOn ℂ (h₂ k) (ball (0 : ℂ) r))
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) r)) (h0 : G 0 = 0)
    (hprod : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) r, h₁ k w * h₂ k w = t k)
    (hnode : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) r, ¬ (h₁ k w = 0 ∧ h₂ k w = 0)) :
    EqOn G 0 (ball (0 : ℂ) r) := by
  by_contra hne
  have hnz : ∀ᶠ k in atTop, ¬ EqOn (h₂ k) 0 (ball (0 : ℂ) r) := by
    by_contra hcon
    rw [not_eventually] at hcon
    refine hne fun w hw => ?_
    have h1 : ∃ᶠ k in atTop, h₂ k w ∈ ({0} : Set ℂ) :=
      hcon.mono fun k hk => (not_not.1 hk) hw
    exact isClosed_singleton.mem_of_frequently_of_tendsto h1 (hlim.tendsto_at hw)
  obtain ⟨k, ⟨w, hw, hw0⟩, h1, h2, h3, h4, h5⟩ :=
    ((eventually_exists_zero hr hlim hd₂ hG h0 hne).and
      (hnz.and (hd₁.and (hd₂.and (hprod.and hnode))))).exists
  have ht : t k = 0 := by rw [← h4 w hw, hw0, mul_zero]
  have h6 : EqOn (h₁ k) 0 (ball (0 : ℂ) r) :=
    eqOn_zero_of_mul h2 h3 (fun v hv => by rw [mul_comm, h4 v hv, ht]) h1
  exact h5 w hw ⟨h6 hw, hw0⟩

/-! ### The family -/

variable {g n : ℕ} (F : CurveFamilyData g n)
variable (a c : ℕ → F.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)

/-- A fibre isomorphism preserves smooth points. -/
theorem Rm_smooth (k : ℕ) (y : F.T) (hy : F.F.proj y = a k) (hs : y ∈ Sm F) :
    Rm F a c e k y ∈ Sm F := by
  obtain ⟨z, rfl⟩ := mu_surj F (a k) hy
  have h : Rm F a c e k (mu F (a k) z) = mu F (c k) ((e k).lift z) := by
    rw [mu, mu, Rm_realise, (e k).hom_ν]
  rw [h]
  by_contra hn
  obtain ⟨w, hne, hw⟩ := (mem_branch_iff F (c k) _).2 hn
  set u := (e k).lift.symm w with hu
  have hwu : (e k).lift u = w := (e k).lift.apply_symm_apply w
  have hν : (F.obj (a k)).val.curve.ν z = (F.obj (a k)).val.curve.ν u := by
    apply (e k).toHomeomorph.injective
    show (e k).hom ((F.obj (a k)).val.curve.ν z) = (e k).hom ((F.obj (a k)).val.curve.ν u)
    rw [(e k).hom_ν, (e k).hom_ν, hwu]
    exact hw
  have hzu : z ≠ u := fun h' => hne (by rw [h']; exact hwu)
  exact (mem_branch_iff F (a k) z).1 ⟨u, hzu, hν⟩ hs

/-- **Near a smooth point sent to a node the limit map is constant.** -/
theorem eventually_node (b : F.B) (ha : Tendsto a atTop (𝓝 b)) (f : F.T → F.T)
    (hf : ∀ p, F.F.proj p = b → p ∈ Sm F → F.F.proj (f p) = b ∧
      Tendsto (fun z : ℕ × F.T => Rm F a c e z.1 z.2) (Lf F a p) (𝓝 (f p)))
    (p : F.T) (hp : F.F.proj p = b) (hs : p ∈ Sm F) (hn : f p ∉ Sm F) :
    ∀ᶠ p' in 𝓝 p, F.F.proj p' = b → f p' = f p := by
  letI := F.geom.total_hausdorff
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  haveI : LocallyCompactSpace F.T := ChartedSpace.locallyCompactSpace (TotalModel g n) F.T
  have hq : F.F.proj (f p) = b := (hf p hp hs).1
  obtain ⟨O, V, X, Y, τ, δ, hO, -, hqO, -, hX, hY, -, hX0, hY0, hprod, hinj, hnode, -⟩ :=
    exists_node_coordinates g n F (f p) hn
  -- continuity of the limit on the smooth points of the central fibre
  have hcont : ∀ p₁, F.F.proj p₁ = b → p₁ ∈ Sm F → ∀ U ∈ 𝓝 (f p₁),
      ∀ᶠ p' in 𝓝 p₁, F.F.proj p' = b → p' ∈ Sm F → f p' ∈ U := by
    intro p₁ hp₁ hs₁ U hU
    obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset hU
    obtain ⟨W, hW, hev⟩ := eventually_Lf_iff F ((hf p₁ hp₁ hs₁).2.eventually hC)
    filter_upwards [eventually_mem_nhds_iff.2 hW] with p' hp' hp'b hp's
    apply hCU
    have := neBot_Lf F b a ha hp'b
    refine hCc.mem_of_tendsto (hf p' hp'b hp's).2 ?_
    have h1 : ∀ᶠ z in Lf F a p', z.2 ∈ W := (tendsto_snd_Lf F a p').eventually hp'
    have h2 := (tendsto_fst_Lf F a p').eventually hev
    filter_upwards [h1, h2, eventually_Lf F a p'] with z hz1 hz2 hz3
    exact hz2 z.2 hz1 hz3
  -- a disc through `p`
  obtain ⟨Φ, hΦs, hΦp, -, hΦi, hΦo⟩ := exists_disc F b hp hs
  set χ := chartAt (BaseModel g n) b with hχ
  have hbs : b ∈ χ.source := mem_chart_source _ b
  have h0 : (χ b, (0 : ℂ)) ∈ Φ.target := hΦp ▸ Φ.map_source hΦs
  have hD0 : Φ.symm (χ b, 0) = p := by rw [← hΦp, Φ.left_inv hΦs]
  have hr : ∀ᶠ w in 𝓝 (0 : ℂ), (χ b, w) ∈ Φ.target ∧ Φ.symm (χ b, w) ∈ Sm F ∧
      f (Φ.symm (χ b, w)) ∈ O := by
    have hc : ContinuousAt (fun w : ℂ => (χ b, w)) 0 := continuousAt_const.prod continuousAt_id
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), (χ b, w) ∈ Φ.target :=
      hc.preimage_mem_nhds (Φ.open_target.mem_nhds h0)
    have hD : Tendsto (fun w : ℂ => Φ.symm (χ b, w)) (𝓝 0) (𝓝 p) := by
      have h2 := (Φ.continuousAt_symm h0).tendsto.comp hc.tendsto
      rwa [hD0] at h2
    have h3 := hcont p hp hs O (hO.mem_nhds hqO)
    filter_upwards [h1, hD.eventually (F.geom.open_smooth.mem_nhds (show p ∈ Sm F from hs)),
      hD.eventually h3] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3 (disc_proj F hΦo hbs hw1) hw2⟩
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.1 hr
  have hDL : ∀ x ∈ ball (0 : ℂ) r,
      Tendsto (fun z : ℕ × ℂ => (z.1, Φ.symm (χ (a z.1), z.2))) (atTop ×ˢ 𝓝 x)
        (Lf F a (Φ.symm (χ b, x))) := by
    intro x hx
    have hxt := (hr x hx).1
    have h1 : Tendsto (fun z : ℕ × ℂ => (χ (a z.1), z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (χ b, x)) :=
      (((χ.continuousAt hbs).tendsto.comp ha).comp tendsto_fst).prod_mk_nhds tendsto_snd
    refine tendsto_Lf F _ _ tendsto_fst ((Φ.continuousAt_symm hxt).tendsto.comp h1) ?_
    have h2 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 x, a z.1 ∈ χ.source :=
      (ha.eventually (χ.open_source.mem_nhds hbs)).prod_inl _
    filter_upwards [h2, h1.eventually (Φ.open_target.mem_nhds hxt)] with z hz1 hz2
    exact disc_proj F hΦo hz1 hz2
  have hSL : ∀ x ∈ ball (0 : ℂ) r,
      Tendsto (fun z : ℕ × ℂ => Rm F a c e z.1 (Φ.symm (χ (a z.1), z.2))) (atTop ×ˢ 𝓝 x)
        (𝓝 (f (Φ.symm (χ b, x)))) := by
    intro x hx
    have h1 := hf _ (disc_proj F hΦo hbs (hr x hx).1) (hr x hx).2.1
    exact h1.2.comp (hDL x hx)
  have hunif : ∀ᶠ k in atTop, ∀ w ∈ closedBall (0 : ℂ) (r / 2),
      a k ∈ χ.source ∧ (χ (a k), w) ∈ Φ.target ∧ Φ.symm (χ (a k), w) ∈ Sm F ∧
        Rm F a c e k (Φ.symm (χ (a k), w)) ∈ O := by
    have hloc : ∀ x ∈ closedBall (0 : ℂ) (r / 2), ∃ W ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ w ∈ W,
        a k ∈ χ.source ∧ (χ (a k), w) ∈ Φ.target ∧ Φ.symm (χ (a k), w) ∈ Sm F ∧
          Rm F a c e k (Φ.symm (χ (a k), w)) ∈ O := by
      intro x hx
      have hx' : x ∈ ball (0 : ℂ) r := closedBall_subset_ball (by linarith) hx
      have hxt := (hr x hx').1
      have h1 : Tendsto (fun z : ℕ × ℂ => (χ (a z.1), z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (χ b, x)) :=
        (((χ.continuousAt hbs).tendsto.comp ha).comp tendsto_fst).prod_mk_nhds tendsto_snd
      have h2 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 x, a z.1 ∈ χ.source :=
        (ha.eventually (χ.open_source.mem_nhds hbs)).prod_inl _
      have h3 := h1.eventually (Φ.open_target.mem_nhds hxt)
      have h4 := ((tendsto_snd_Lf F a _).comp (hDL x hx')).eventually
        (F.geom.open_smooth.mem_nhds (hr x hx').2.1)
      have h5 := (hSL x hx').eventually (hO.mem_nhds (hr x hx').2.2)
      have h6 := h2.and (h3.and (h4.and h5))
      obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h6
      refine ⟨{w | pb w}, hpb, ?_⟩
      filter_upwards [hpa] with k hk w hw
      exact hP hk hw
    choose! W hW hWk using hloc
    obtain ⟨t, ht, hcover⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).elim_nhds_subcover W hW
    have h1 : ∀ᶠ k in atTop, ∀ x ∈ t, ∀ w ∈ W x,
        a k ∈ χ.source ∧ (χ (a k), w) ∈ Φ.target ∧ Φ.symm (χ (a k), w) ∈ Sm F ∧
          Rm F a c e k (Φ.symm (χ (a k), w)) ∈ O :=
      (eventually_all_finset t).2 fun x hx => hWk x (ht x hx)
    filter_upwards [h1] with k hk w hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcover hw)
    exact hk x hx w hwx
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball (0 : ℂ) r := ball_subset_ball (by linarith)
  -- every holomorphic coordinate near the node converges along the disc
  have key : ∀ Q : F.T → ℂ, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q O →
      TendstoLocallyUniformlyOn (fun k w => Q (Rm F a c e k (Φ.symm (χ (a k), w))))
        (fun w => Q (f (Φ.symm (χ b, w)))) atTop (ball (0 : ℂ) (r / 2)) ∧
      (∀ᶠ k in atTop, DifferentiableOn ℂ
        (fun w => Q (Rm F a c e k (Φ.symm (χ (a k), w)))) (ball (0 : ℂ) (r / 2))) ∧
      DifferentiableOn ℂ (fun w => Q (f (Φ.symm (χ b, w)))) (ball (0 : ℂ) (r / 2)) := by
    intro Q hQ
    have hjoint : ∀ x ∈ ball (0 : ℂ) (r / 2),
        Tendsto (fun z : ℕ × ℂ => Q (Rm F a c e z.1 (Φ.symm (χ (a z.1), z.2))))
          (atTop ×ˢ 𝓝 x) (𝓝 (Q (f (Φ.symm (χ b, x))))) := by
      intro x hx
      exact ((hQ.continuousOn.continuousAt (hO.mem_nhds (hr x (hsub hx)).2.2)).tendsto).comp
        (hSL x (hsub hx))
    have hlim := tendstoLocallyUniformlyOn_of_joint
      (h := fun k w => Q (Rm F a c e k (Φ.symm (χ (a k), w))))
      (G := fun w => Q (f (Φ.symm (χ b, w)))) isOpen_ball hjoint
    have hhd : ∀ᶠ k in atTop, DifferentiableOn ℂ
        (fun w => Q (Rm F a c e k (Φ.symm (χ (a k), w)))) (ball (0 : ℂ) (r / 2)) := by
      filter_upwards [hunif] with k hk w₁ hw₁
      refine DifferentiableAt.differentiableWithinAt ?_
      obtain ⟨hak, ht, hsm, hsrc⟩ := hk w₁ (ball_subset_closedBall hw₁)
      obtain ⟨L, hL, hLS⟩ := (fam_Rm F a c e).holo k
      have hball : ∀ᶠ w in 𝓝 w₁, w ∈ closedBall (0 : ℂ) (r / 2) :=
        mem_of_superset (isOpen_ball.mem_nhds hw₁) ball_subset_closedBall
      have hD : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
          (fun w => Φ.symm (χ (a k), w)) w₁ := by
        have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun w : ℂ => (χ (a k), w)) :=
          (contDiff_const.prod contDiff_id).contMDiff
        exact (hΦi.contMDiffAt (Φ.open_target.mem_nhds ht)).comp w₁ (h1 w₁)
      have hfib : ∀ᶠ w in 𝓝 w₁, F.F.proj (Φ.symm (χ (a k), w)) = a k := by
        filter_upwards [hball] with w hw
        exact disc_proj F hΦo hak (hk w hw).2.1
      obtain ⟨ℓ, hℓ, hℓD⟩ := exists_local_lift F (a k) _ w₁ hD hfib hsm
      have hmu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
          (fun w => mu F (c k) (L (ℓ w))) w₁ :=
        (contMDiff_mu F (c k) _).comp w₁ ((hL _).comp w₁ hℓ)
      have heq : (fun w => Rm F a c e k (Φ.symm (χ (a k), w))) =ᶠ[𝓝 w₁]
          fun w => mu F (c k) (L (ℓ w)) := by
        filter_upwards [hℓD] with w hw
        rw [← hw, hLS]
      have hSD := hmu.congr_of_eventuallyEq heq
      have hv : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q
          (Rm F a c e k (Φ.symm (χ (a k), w₁))) :=
        hQ.contMDiffAt (hO.mem_nhds hsrc)
      exact (contMDiffAt_iff_contDiffAt.1 (hv.comp w₁ hSD)).differentiableAt le_top
    exact ⟨hlim, hhd, hlim.differentiableOn hhd isOpen_ball⟩
  obtain ⟨hXl, hXd, hXG⟩ := key X hX
  obtain ⟨hYl, hYd, hYG⟩ := key Y hY
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  have hfib : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) (r / 2),
      Rm F a c e k (Φ.symm (χ (a k), w)) ∈ O ∧
      F.F.proj (Rm F a c e k (Φ.symm (χ (a k), w))) = c k ∧
      Rm F a c e k (Φ.symm (χ (a k), w)) ∈ Sm F := by
    filter_upwards [hunif] with k hk w hw
    obtain ⟨hak, ht, hsm, hsrc⟩ := hk w (ball_subset_closedBall hw)
    have h1 : F.F.proj (Φ.symm (χ (a k), w)) = a k := disc_proj F hΦo hak ht
    exact ⟨hsrc, (fam_Rm F a c e).proj k _ h1, Rm_smooth F a c e k _ h1 hsm⟩
  have hXY : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) (r / 2),
      X (Rm F a c e k (Φ.symm (χ (a k), w))) * Y (Rm F a c e k (Φ.symm (χ (a k), w))) =
        τ (c k) := by
    filter_upwards [hfib] with k hk w hw
    rw [(hprod _ (hk w hw).1).2.2.2, (hk w hw).2.1]
  have hnn : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) (r / 2),
      ¬ (X (Rm F a c e k (Φ.symm (χ (a k), w))) = 0 ∧
        Y (Rm F a c e k (Φ.symm (χ (a k), w))) = 0) := by
    filter_upwards [hfib] with k hk w hw h
    exact (hnode _ (hk w hw).1).2 h (hk w hw).2.2
  have hX00 : X (f (Φ.symm (χ b, 0))) = 0 := by rw [hD0, hX0]
  have hY00 : Y (f (Φ.symm (χ b, 0))) = 0 := by rw [hD0, hY0]
  have hYz := limit_eq_zero (t := fun k => τ (c k)) hr2 hYl hXd hYd hYG hY00 hXY hnn
  have hXz := limit_eq_zero (t := fun k => τ (c k)) hr2 hXl hYd hXd hXG hX00
    (hXY.mono fun k hk w hw => by rw [mul_comm]; exact hk w hw)
    (hnn.mono fun k hk w hw h => hk w hw ⟨h.2, h.1⟩)
  have hdisc : ∀ w ∈ ball (0 : ℂ) (r / 2), f (Φ.symm (χ b, w)) = f p := by
    intro w hw
    have h1 := hr w (hsub hw)
    have hpr : F.F.proj (f (Φ.symm (χ b, w))) = b :=
      (hf _ (disc_proj F hΦo hbs h1.1) h1.2.1).1
    refine hinj _ h1.2.2 _ hqO (hpr.trans hq.symm) ?_ ?_
    · rw [hX0]; exact hXz hw
    · rw [hY0]; exact hYz hw
  have hnear : ∀ᶠ p' in 𝓝 p, p' ∈ Φ.source ∧ (Φ p').2 ∈ ball (0 : ℂ) (r / 2) := by
    have h1 : ContinuousAt (fun p' => (Φ p').2) p :=
      continuous_snd.continuousAt.comp (Φ.continuousAt hΦs)
    have h2 : (Φ p).2 = 0 := by rw [hΦp]
    exact Filter.Eventually.and (Φ.open_source.mem_nhds hΦs)
      (h1.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [h2]; exact mem_ball_self hr2)))
  filter_upwards [hnear] with p' hp' hp'b
  have h1 : (χ b, (Φ p').2) = Φ p' := by
    refine Prod.ext ?_ rfl
    rw [(hΦo p' hp'.1).2, hp'b]
  have h2 := hdisc _ hp'.2
  rwa [h1, Φ.left_inv hp'.1] at h2

/-- **The dichotomy**: a limit of fibre isomorphisms which sends one smooth point of a branch to a
node sends every smooth point of that branch to the same node. -/
theorem collapse_constant : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∀ f : F.T → F.T,
    (∀ p : F.T, F.F.proj p = b → p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      F.F.proj (f p) = b ∧
      ∀ x : ∀ k, (F.obj (a k)).val.curve.C,
        Tendsto (fun k => (F.realise (a k) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (c k) ((e k).hom (x k))).val) atTop (𝓝 (f p))) →
    ∀ z w : (F.obj b).val.curve.N, w ∈ connectedComponent z →
      (F.realise b ((F.obj b).val.curve.ν z)).val ∈
        F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      (F.realise b ((F.obj b).val.curve.ν w)).val ∈
        F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      f (F.realise b ((F.obj b).val.curve.ν z)).val ∉
        F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      f (F.realise b ((F.obj b).val.curve.ν w)).val =
        f (F.realise b ((F.obj b).val.curve.ν z)).val := by
  intro g n _ F b a c ha _ e f h z w hw hz hws hn
  letI := F.geom.total_hausdorff
  have hf : ∀ p, F.F.proj p = b → p ∈ Sm F → F.F.proj (f p) = b ∧
      Tendsto (fun z : ℕ × F.T => Rm F a c e z.1 z.2) (Lf F a p) (𝓝 (f p)) := by
    intro p hp hs
    refine ⟨(h p hp hs).1, tendsto_of_full F b a ha (Rm F a c e) hp fun y hy hyp => ?_⟩
    set x : ∀ k, (F.obj (a k)).val.curve.C := fun k => (F.realise (a k)).symm ⟨y k, hy k⟩ with hx
    have hxy : ∀ k, (F.realise (a k) (x k)).val = y k := fun k => by
      simp only [hx, Homeomorph.apply_symm_apply]
    have h1 := (h p hp hs).2 x (hyp.congr fun k => (hxy k).symm)
    refine h1.congr fun k => ?_
    rw [← hxy k, Rm_realise]
  change mu F b z ∈ Sm F at hz
  change mu F b w ∈ Sm F at hws
  change f (mu F b z) ∉ Sm F at hn
  change f (mu F b w) = f (mu F b z)
  set q : F.T := f (mu F b z) with hqdef
  set H : (F.obj b).val.curve.N → F.T := fun x => f (mu F b x) with hH
  set B := (F.obj b).val.curve.branchPoints with hB
  have hBfin : B.Finite := finite_branch F b
  have hsmB : ∀ x, x ∉ B → mu F b x ∈ Sm F := by
    intro x hx
    by_contra hc
    exact hx ((mem_branch_iff F b x).2 hc)
  have hBsm : ∀ x, mu F b x ∈ Sm F → x ∉ B := fun x hx hxB => (mem_branch_iff F b x).1 hxB hx
  have hmc : Continuous (mu F b) := (contMDiff_mu F b).continuous
  have hHc : ∀ x, x ∉ B → ContinuousAt H x := by
    intro x hx
    have hs := hsmB x hx
    have hp := proj_mu F b x
    intro U hU
    haveI : LocallyCompactSpace F.T := ChartedSpace.locallyCompactSpace (TotalModel g n) F.T
    obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset (show U ∈ 𝓝 (f (mu F b x)) from hU)
    obtain ⟨W, hW, hev⟩ := eventually_Lf_iff F ((hf _ hp hs).2.eventually hC)
    have h1 : ∀ᶠ p' in 𝓝 (mu F b x), F.F.proj p' = b → p' ∈ Sm F → f p' ∈ U := by
      filter_upwards [eventually_mem_nhds_iff.2 hW] with p' hp' hp'b hp's
      apply hCU
      have := neBot_Lf F b a ha hp'b
      refine hCc.mem_of_tendsto (hf p' hp'b hp's).2 ?_
      have h1 : ∀ᶠ z in Lf F a p', z.2 ∈ W := (tendsto_snd_Lf F a p').eventually hp'
      have h2 := (tendsto_fst_Lf F a p').eventually hev
      filter_upwards [h1, h2, eventually_Lf F a p'] with z hz1 hz2 hz3
      exact hz2 z.2 hz1 hz3
    show H ⁻¹' U ∈ 𝓝 x
    filter_upwards [hmc.continuousAt.eventually h1,
      hmc.continuousAt.eventually (F.geom.open_smooth.mem_nhds hs)] with y hy hys
    exact hy (proj_mu F b y) hys
  set u : Set (F.obj b).val.curve.N := interior {y | y ∉ B ∧ H y = q} with hu
  have hopen : ∀ y, y ∉ B → H y = q → y ∈ u := by
    intro y hy hyq
    rw [hu, mem_interior_iff_mem_nhds]
    have hnq : f (mu F b y) ∉ Sm F := by
      rw [show f (mu F b y) = q from hyq]; exact hn
    have h1 := eventually_node F a c e b ha f hf (mu F b y) (proj_mu F b y) (hsmB y hy) hnq
    filter_upwards [hmc.continuousAt.eventually h1, hBfin.isClosed.isOpen_compl.mem_nhds hy]
      with y' hy' hyB
    exact ⟨hyB, (hy' (proj_mu F b y')).trans hyq⟩
  set T : Set (F.obj b).val.curve.N := {x | ∀ᶠ y in 𝓝[≠] x, H y = q} with hT
  have hlocal : ∀ x, ∃ W : Set (F.obj b).val.curve.N, IsOpen W ∧ x ∈ W ∧
      (W ⊆ T ∨ W ⊆ Tᶜ) := by
    intro x
    set χ := chartAt ℂ x with hχ
    have hxs : x ∈ χ.source := mem_chart_source ℂ x
    have hxt : χ x ∈ χ.target := χ.map_source hxs
    have hbad : (B \ {x}).Finite := hBfin.subset diff_subset
    have hopen' : IsOpen (χ.target ∩ χ.symm ⁻¹' (B \ {x})ᶜ) :=
      χ.isOpen_inter_preimage_symm hbad.isClosed.isOpen_compl
    obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 hopen' (χ x)
      ⟨hxt, by rw [mem_preimage, χ.left_inv hxs]; exact fun h => h.2 rfl⟩
    set A : Set ℂ := {v | 0 < ‖v - χ x‖ ∧ ‖v - χ x‖ < r} with hA
    have hAr : A ⊆ ball (χ x) r := fun v hv => by
      rw [mem_ball, dist_eq_norm]; exact hv.2
    set Ds : Set (F.obj b).val.curve.N := χ.symm '' A with hDs
    have hDpre : IsPreconnected Ds :=
      (isPreconnected_annulus (χ x) 0 r le_rfl).image _
        (χ.continuousOn_symm.mono fun v hv => (hr (hAr hv)).1)
    have hDB : ∀ y ∈ Ds, y ∉ B := by
      rintro _ ⟨v, hv, rfl⟩ hvB
      refine (hr (hAr hv)).2 ⟨hvB, fun hx' => ?_⟩
      rw [mem_singleton_iff] at hx'
      have h1 := congrArg χ hx'
      rw [χ.right_inv (hr (hAr hv)).1] at h1
      have h2 := hv.1
      rw [h1, sub_self, norm_zero] at h2
      exact lt_irrefl _ h2
    set W : Set (F.obj b).val.curve.N := χ.source ∩ χ ⁻¹' ball (χ x) r with hW
    have hWo : IsOpen W := χ.isOpen_inter_preimage isOpen_ball
    have hxW : x ∈ W := ⟨hxs, mem_ball_self hr0⟩
    have hWD : ∀ y ∈ W, y ≠ x → y ∈ Ds := by
      intro y hy hyx
      refine ⟨χ y, ⟨?_, ?_⟩, χ.left_inv hy.1⟩
      · rw [norm_pos_iff, sub_ne_zero]
        exact fun h' => hyx (χ.injOn hy.1 hxs h')
      · have h1 := hy.2
        rwa [mem_preimage, mem_ball, dist_eq_norm] at h1
    -- every punctured neighbourhood of a point of `W` meets the punctured disc
    have hpunct : ∀ y ∈ W, ∀ᶠ y' in 𝓝[≠] y, y' ∈ Ds := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds hy), self_mem_nhdsWithin] with y' h1 h2
        exact hWD y' h1 h2
      · have h1 : W \ {x} ∈ 𝓝 y :=
          (hWo.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
        filter_upwards [nhdsWithin_le_nhds h1] with y' h2
        exact hWD y' h2.1 h2.2
    by_cases hmeet : (Ds ∩ u).Nonempty
    · have hall : Ds ⊆ u := by
        refine hDpre.subset_of_closure_inter_subset isOpen_interior hmeet fun y hy => ?_
        have hyB := hDB y hy.2
        refine hopen y hyB ?_
        have h1 : MapsTo H u {q} := fun v hv => (interior_subset hv).2
        have h2 := (hHc y hyB).continuousWithinAt.mem_closure hy.1 h1
        rwa [closure_singleton] at h2
      refine ⟨W, hWo, hxW, Or.inl fun y hy => ?_⟩
      exact (hpunct y hy).mono fun y' hy' => (interior_subset (hall hy')).2
    · refine ⟨W, hWo, hxW, Or.inr fun y hy hyT => ?_⟩
      have := neBot_punctured y
      obtain ⟨y', h1, h2⟩ := ((hpunct y hy).and hyT).exists
      exact hmeet ⟨y', h1, hopen y' (hDB y' h1) h2⟩
  have hTclopen : IsClopen T := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨W, hWo, hxW, hW | hW⟩ := hlocal x
      · exact absurd (hW hxW) hx
      · exact ⟨W, hW, hWo, hxW⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨W, hWo, hxW, hW | hW⟩ := hlocal x
      · exact ⟨W, hW, hWo, hxW⟩
      · exact absurd hx (hW hxW)
  have hzT : z ∈ T := by
    have h1 := hopen z (hBsm z hz) rfl
    have h2 : ∀ᶠ y in 𝓝 z, H y = q :=
      mem_of_superset (isOpen_interior.mem_nhds h1) fun y hy => (interior_subset hy).2
    exact h2.filter_mono nhdsWithin_le_nhds
  have hwT : w ∈ T := hTclopen.connectedComponent_subset hzT hw
  have := neBot_punctured w
  have h1 : Tendsto H (𝓝[≠] w) (𝓝 (H w)) := (hHc w (hBsm w hws)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto H (𝓝[≠] w) (𝓝 q) :=
    tendsto_const_nhds.congr' ((show ∀ᶠ y in 𝓝[≠] w, H y = q from hwT).mono fun _ hy => hy.symm)
  exact tendsto_nhds_unique h1 h2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy
end
