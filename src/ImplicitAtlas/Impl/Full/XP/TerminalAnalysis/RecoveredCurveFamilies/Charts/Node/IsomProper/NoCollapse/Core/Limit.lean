import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Chart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Surface

/-!
# The normalised limit of a collapsing branch

If the isomorphisms send a branch `K` of the central fibre into a node, then after an affine
renormalisation of the node coordinate they converge on `K` minus the branch points to a
univalent function.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy
  (Rm_smooth eqOn_zero_of_mul)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion
  (HolAt eq_of_eventually_eq)

variable {g n : ℕ} {F : CurveFamilyData g n}

theorem lf_sub (a : ℕ → F.B) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (p : F.T) :
    Tendsto (fun t : ℕ × F.T => (φ t.1, t.2)) (Lf F (fun k => a (φ k)) p) (Lf F a p) :=
  tendsto_Lf F _ _ (hφ.comp (tendsto_fst_Lf F _ p)) (tendsto_snd_Lf F _ p) (eventually_Lf F _ p)

theorem lf_of_nhds {a : ℕ → F.B} {p : F.T} {Q : ℕ × F.T → Prop} {W : Set F.T} (hW : W ∈ 𝓝 p)
    (h : ∀ᶠ k in atTop, ∀ y ∈ W, F.F.proj y = a k → Q (k, y)) : ∀ᶠ t in Lf F a p, Q t := by
  filter_upwards [(tendsto_fst_Lf F a p).eventually h, (tendsto_snd_Lf F a p).eventually hW,
    eventually_Lf F a p] with t h1 h2 h3
  exact h1 t.2 h2 h3

theorem eventually_compact {S : Set ℂ} (hS : IsCompact S) (P : ℕ → ℂ → Prop)
    (h : ∀ x ∈ S, ∀ᶠ z in atTop ×ˢ 𝓝 x, P z.1 z.2) : ∀ᶠ k in atTop, ∀ x ∈ S, P k x := by
  have hloc : ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ w ∈ W, P k w := by
    intro x hx
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 (h x hx)
    refine ⟨{w | pb w}, hpb, ?_⟩
    filter_upwards [hpa] with k hk w hw
    exact hP hk hw
  choose! W hW hWk using hloc
  obtain ⟨t, ht, hcover⟩ := hS.elim_nhds_subcover W hW
  have h1 : ∀ᶠ k in atTop, ∀ x ∈ t, ∀ w ∈ W x, P k w :=
    (eventually_all_finset t).2 fun x hx => hWk x (ht x hx)
  filter_upwards [h1] with k hk w hw
  obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcover hw)
  exact hk x hx w hwx

theorem tendsto_disc {b : F.B} {p : F.T} {a : ℕ → F.B} (ha : Tendsto a atTop (𝓝 b))
    (d : SDisc F b p) {x : ℂ} (hx : x ∈ ball (0:ℂ) 1) :
    Tendsto (fun z : ℕ × ℂ => (z.1, d.ψ z.2 (a z.1))) (atTop ×ˢ 𝓝 x) (Lf F a (d.ψ x b)) := by
  have h1 : Tendsto (fun z : ℕ × ℂ => (z.2, a z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (x, b)) :=
    tendsto_snd.prod_mk_nhds (ha.comp tendsto_fst)
  have h2 : ContinuousAt (fun z : ℂ × F.B => d.ψ z.1 z.2) (x, b) :=
    d.cont.continuousAt ((isOpen_ball.prod d.hW).mem_nhds ⟨hx, d.bW⟩)
  refine tendsto_Lf F _ _ tendsto_fst (h2.tendsto.comp h1) ?_
  filter_upwards [(ha.eventually (d.hW.mem_nhds d.bW)).prod_inl (𝓝 x),
    Eventually.prod_inr (isOpen_ball.mem_nhds hx) atTop] with z hz1 hz2
  exact (d.mem _ hz1 _ hz2).1

theorem smooth_of_not_branch {b : F.B} {z : (F.obj b).val.curve.N}
    (hz : z ∉ (F.obj b).val.curve.branchPoints) : mu F b z ∈ Sm F := by
  by_contra h
  exact hz ((mem_branch_iff F b z).2 h)

/-- The disc read on the normalization. -/
theorem disc_lift {b : F.B} {z : (F.obj b).val.curve.N}
    (hz : z ∉ (F.obj b).val.curve.branchPoints) (d : SDisc F b (mu F b z)) :
    ∃ s : ℂ → (F.obj b).val.curve.N, s 0 = z ∧ (∀ w ∈ ball (0:ℂ) 1,
      mu F b (s w) = d.ψ w b ∧ s w ∉ (F.obj b).val.curve.branchPoints ∧
        s w ∈ connectedComponent z) := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hex : ∀ w : ℂ, ∃ y : (F.obj b).val.curve.N, w ∈ ball (0:ℂ) 1 → mu F b y = d.ψ w b := by
    intro w
    by_cases hw : w ∈ ball (0:ℂ) 1
    · obtain ⟨y, hy⟩ := mu_surj F b (d.mem b d.bW w hw).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨z, fun h => absurd h hw⟩
  choose s hs using hex
  have hsm : ∀ w ∈ ball (0:ℂ) 1, mu F b (s w) ∈ Sm F := fun w hw => by
    rw [hs w hw]; exact (d.mem b d.bW w hw).2
  have hs0 : s 0 = z := by
    refine mu_smooth_unique F b (hsm 0 h0) ?_
    rw [hs 0 h0, d.ψ0]
  have hcont : ContinuousOn s (ball (0:ℂ) 1) := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    have hfib : ∀ᶠ v in 𝓝 w, F.F.proj (d.ψ v b) = b :=
      mem_of_superset (isOpen_ball.mem_nhds hw) fun v hv => (d.mem b d.bW v hv).1
    obtain ⟨ℓ, hℓ, hℓD⟩ := exists_local_lift F b _ w (d.holo b d.bW w hw) hfib
      (d.mem b d.bW w hw).2
    refine hℓ.continuousAt.congr ?_
    filter_upwards [hℓD, isOpen_ball.mem_nhds hw] with v hv hvb
    have h1 : mu F b (s v) = mu F b (ℓ v) := (hs v hvb).trans hv.symm
    exact (mu_smooth_unique F b (hsm v hvb) h1).symm
  refine ⟨s, hs0, fun w hw => ⟨hs w hw, fun h => (mem_branch_iff F b _).1 h (hsm w hw), ?_⟩⟩
  have h1 : IsPreconnected (s '' ball (0:ℂ) 1) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image s hcont
  exact h1.subset_connectedComponent ⟨0, h0, hs0⟩ (mem_image_of_mem s hw)

section
variable {b : F.B} {q : F.T} (a c : ℕ → F.B)
  (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)

/-- Where `X ≠ 0` the node coordinate `X` separates the images. -/
theorem inj_of_X (C : NChart F b q) {k : ℕ} {y y' : F.T} (hy : F.F.proj y = a k)
    (hy' : F.F.proj y' = a k) (hO : Rm F a c e k y ∈ C.O) (hO' : Rm F a c e k y' ∈ C.O)
    (hx : C.X (Rm F a c e k y) ≠ 0) (h : C.X (Rm F a c e k y) = C.X (Rm F a c e k y')) :
    y = y' := by
  have hp := (fam_Rm F a c e).proj k y hy
  have hp' := (fam_Rm F a c e).proj k y' hy'
  have m := (C.mem _ hO).2.2.2
  have m' := (C.mem _ hO').2.2.2
  rw [hp] at m
  rw [hp', ← h, ← m] at m'
  have hY := (mul_left_cancel₀ hx m').symm
  have h1 := C.inj _ hO _ hO' (hp.trans hp'.symm) h hY
  rw [← Rm_symm F a c e k y hy, ← Rm_symm F a c e k y' hy', h1]

/-- Data of the normalised limit of a collapsing branch. -/
structure Norm (C : NChart F b q) (z₀ : (F.obj b).val.curve.N) where
  φ : ℕ → ℕ
  hφ : StrictMono φ
  α : ℕ → ℂ
  lam : ℕ → ℂ
  G : (F.obj b).val.curve.N → ℂ
  lam_ne : ∀ᶠ k in atTop, lam k ≠ 0
  α0 : Tendsto α atTop (𝓝 0)
  lam0 : Tendsto lam atTop (𝓝 0)
  good : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
    ∀ᶠ t in Lf F (fun k => a (φ k)) (mu F b z),
      Rm F a c e (φ t.1) t.2 ∈ C.O ∧ C.X (Rm F a c e (φ t.1) t.2) ≠ 0
  conv : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
    Tendsto (fun t : ℕ × F.T => (C.X (Rm F a c e (φ t.1) t.2) - α t.1) / lam t.1)
      (Lf F (fun k => a (φ k)) (mu F b z)) (𝓝 (G z))
  hol : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints, HolAt G z
  inj : InjOn G (connectedComponent z₀ \ (F.obj b).val.curve.branchPoints)
  base : G z₀ = 0
  cover : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints, ∀ W ∈ 𝓝 (mu F b z),
    ∃ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ v ∈ ball (G z) ε, ∃ y ∈ W,
      F.F.proj y = a (φ k) ∧ (C.X (Rm F a c e (φ k) y) - α k) / lam k = v

set_option maxHeartbeats 800000 in
theorem exists_norm (ha : Tendsto a atTop (𝓝 b)) (C : NChart F b q)
    {z₀ : (F.obj b).val.curve.N} (h₀ : z₀ ∉ (F.obj b).val.curve.branchPoints)
    (hTo : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
      Tendsto (fun t : ℕ × F.T => Rm F a c e t.1 t.2) (Lf F a (mu F b z)) (𝓝 q))
    (hX : ∀ᶠ t in Lf F a (mu F b z₀), C.X (Rm F a c e t.1 t.2) ≠ 0) :
    Nonempty (Norm a c e C z₀) := by
  classical
  letI := F.geom.total_hausdorff
  obtain ⟨Cu, hCu, huniv⟩ := univalent_bound
  set B := (F.obj b).val.curve.branchPoints with hBd
  have hBfin : B.Finite := finite_branch F b
  haveI : LocallyConnectedSpace (F.obj b).val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  set U := connectedComponent z₀ \ B with hU
  have h0U : z₀ ∈ U := ⟨mem_connectedComponent, h₀⟩
  have h01 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hOq : C.O ∈ 𝓝 q := C.hO.mem_nhds C.qO
  have hXc : ContinuousAt C.X q := C.hX.continuousOn.continuousAt hOq
  have hsm : ∀ z ∈ U, mu F b z ∈ Sm F := fun z hz => smooth_of_not_branch hz.2
  have hdisc : ∀ z ∈ U, ∀ W ∈ 𝓝 (mu F b z), ∃ d : SDisc F b (mu F b z),
      (∀ s ∈ d.W, ∀ w ∈ ball (0:ℂ) 1, d.ψ w s ∈ W) ∧
      ∀ᶠ k in atTop, a k ∈ d.W ∧ ∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ C.O := by
    intro z hz W hW
    obtain ⟨W₀, hW₀, hev⟩ := eventually_Lf_iff F ((hTo z hz).eventually hOq)
    obtain ⟨d, hd⟩ := exists_sdisc (proj_mu F b z) (hsm z hz) (inter_mem hW hW₀)
    refine ⟨d, fun s hs w hw => (hd s hs w hw).1, ?_⟩
    filter_upwards [ha.eventually (d.hW.mem_nhds d.bW), hev] with k hk hk'
    exact ⟨hk, fun w hw => hk' _ (hd _ hk w hw).2 (d.mem _ hk w hw).1⟩
  have hinjd : ∀ {p : F.T} (d : SDisc F b p) (k : ℕ), a k ∈ d.W →
      (∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ C.O ∧
        C.X (Rm F a c e k (d.ψ w (a k))) ≠ 0) →
      InjOn (fun w => C.X (Rm F a c e k (d.ψ w (a k)))) (ball (0:ℂ) 1) := by
    intro p d k hk h w hw w' hw' e'
    have h1 := inj_of_X a c e C (d.mem _ hk w hw).1 (d.mem _ hk w' hw').1 (h w hw).1 (h w' hw').1
      (h w hw).2 e'
    have h2 := congrArg d.κ h1
    rwa [d.left _ hk w hw, d.left _ hk w' hw'] at h2
  -- the base disc
  obtain ⟨W₀, hW₀, hW₀ev⟩ := eventually_Lf_iff F hX
  obtain ⟨d₀, hd₀W, hd₀O⟩ := hdisc z₀ h0U W₀ hW₀
  have hd₀ : ∀ᶠ k in atTop, a k ∈ d₀.W ∧ ∀ w ∈ ball (0:ℂ) 1,
      Rm F a c e k (d₀.ψ w (a k)) ∈ C.O ∧ C.X (Rm F a c e k (d₀.ψ w (a k))) ≠ 0 := by
    filter_upwards [hd₀O, hW₀ev] with k hk hk'
    exact ⟨hk.1, fun w hw => ⟨hk.2 w hw, hk' _ (hd₀W _ hk.1 w hw) (d₀.mem _ hk.1 w hw).1⟩⟩
  obtain ⟨φk, hφk⟩ : ∃ φk : ℕ → ℂ → ℂ, ∀ k w, φk k w = C.X (Rm F a c e k (d₀.ψ w (a k))) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℂ, ∀ k, α k = φk k 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℂ, ∀ k, lam k = deriv (φk k) 0 := ⟨_, fun _ => rfl⟩
  have hφkf : ∀ k, φk k = fun w => C.X (Rm F a c e k (d₀.ψ w (a k))) := fun k => funext (hφk k)
  have hφd : ∀ᶠ k in atTop, DifferentiableOn ℂ (φk k) (ball (0:ℂ) 1) :=
    hd₀.mono fun k hk => by
      rw [hφkf]
      exact differentiableOn_along F e d₀ C.hO C.hX hk.1 fun w hw => (hk.2 w hw).1
  have hinj₀ : ∀ k, a k ∈ d₀.W → (∀ w ∈ ball (0:ℂ) 1,
      Rm F a c e k (d₀.ψ w (a k)) ∈ C.O ∧ C.X (Rm F a c e k (d₀.ψ w (a k))) ≠ 0) →
      InjOn (φk k) (ball (0:ℂ) 1) := by
    intro k hk h
    rw [hφkf]
    exact hinjd d₀ k hk h
  have hlne : ∀ᶠ k in atTop, lam k ≠ 0 := by
    filter_upwards [hd₀, hφd] with k hk hkd
    rw [hlam]
    exact deriv_ne_zero_of_injOn isOpen_ball h01 hkd (hinj₀ k hk.1 hk.2)
  obtain ⟨gk, hgk⟩ : ∃ gk : ℕ × F.T → ℂ,
      ∀ t, gk t = (C.X (Rm F a c e t.1 t.2) - α t.1) / lam t.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨s₀, hs₀0, hs₀⟩ := disc_lift h₀ d₀
  have hφ0 : ∀ x ∈ ball (0:ℂ) 1,
      Tendsto (fun z : ℕ × ℂ => φk z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    intro x hx
    have h1 := hTo (s₀ x) ⟨(hs₀ x hx).2.2, (hs₀ x hx).2.1⟩
    rw [(hs₀ x hx).1] at h1
    have h2 := h1.comp (tendsto_disc ha d₀ hx)
    rw [← C.qX]
    refine (hXc.tendsto.comp h2).congr fun z => ?_
    exact (hφk z.1 z.2).symm
  have hα0 : Tendsto α atTop (𝓝 0) := by
    have h1 := (hφ0 0 h01).comp (tendsto_id.prod_mk (tendsto_const_nhds (x := (0:ℂ)) (f := atTop)))
    exact h1.congr fun k => (hα k).symm
  have hlam0 : Tendsto lam atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := eventually_compact (isCompact_closedBall (0:ℂ) (1/2))
      (fun k x => ‖φk k x‖ < ε / 8) (fun x hx => by
        have := (hφ0 x (closedBall_subset_ball (by norm_num) hx)).eventually
          (ball_mem_nhds (0:ℂ) (show 0 < ε / 8 by positivity))
        exact this.mono fun z hz => mem_ball_zero_iff.1 hz)
    filter_upwards [h1, hφd] with k hk hkd
    rw [dist_zero_right, hlam]
    have h2 : ‖deriv (φk k) 0‖ ≤ (ε/8) / (1/4) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ?_ fun z hz => ?_
      · refine DifferentiableOn.diffContOnCl (hkd.mono ?_)
        rw [closure_ball (0:ℂ) (by norm_num : (1/4:ℝ) ≠ 0)]
        exact closedBall_subset_ball (by norm_num)
      · exact (hk z (closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz))).le
    have h3 : (ε/8) / (1/4) = ε / 2 := by ring
    rw [h3] at h2
    exact lt_of_le_of_lt h2 (by linarith)
  -- local boundedness
  set P : (F.obj b).val.curve.N → Prop := fun z => ∃ M : ℝ, ∀ᶠ t in Lf F a (mu F b z),
    Rm F a c e t.1 t.2 ∈ C.O ∧ C.X (Rm F a c e t.1 t.2) ≠ 0 ∧ ‖gk t‖ ≤ M with hPd
  have hPz₀ : P z₀ := by
    refine ⟨Cu, ?_⟩
    have h1 : ∀ᶠ k in atTop, ∀ y ∈ d₀.D, F.F.proj y = a k →
        Rm F a c e k y ∈ C.O ∧ C.X (Rm F a c e k y) ≠ 0 ∧ ‖gk (k, y)‖ ≤ Cu := by
      filter_upwards [hd₀, hφd, hlne] with k hk hkd hkl y hy hyk
      have hr := d₀.right y hy
      rw [hyk] at hr
      have hκ : d₀.κ y ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hr.2.1
      have h2 := hk.2 _ hκ
      rw [hr.2.2] at h2
      refine ⟨h2.1, h2.2, ?_⟩
      set h : ℂ → ℂ := fun w => (φk k w - α k) / lam k with hh
      have hhd : DifferentiableOn ℂ h (ball (0:ℂ) 1) := (hkd.sub_const _).div_const _
      have hhi : InjOn h (ball (0:ℂ) 1) := fun u hu v hv e' =>
        hinj₀ k hk.1 hk.2 hu hv (sub_left_inj.1 ((div_left_inj' hkl).1 e'))
      have hh0 : h 0 = 0 := by rw [hh]; dsimp only; rw [hα, sub_self, zero_div]
      have hh1 : deriv h 0 = 1 := by
        have h3 := ((hkd.differentiableAt (isOpen_ball.mem_nhds h01)).hasDerivAt.sub_const
          (α k)).div_const (lam k)
        rw [← hlam] at h3
        have h4 : HasDerivAt h (lam k / lam k) 0 := h3
        rw [h4.deriv, div_self hkl]
      have h5 := huniv h 0 1 one_pos hhd hhi (d₀.κ y)
        (ball_subset_closedBall (ball_subset_ball (by norm_num) hr.2.1))
      rw [hh0, sub_zero, hh1, norm_one, mul_one, mul_one] at h5
      have h6 : h (d₀.κ y) = gk (k, y) := by
        rw [hh, hgk]
        dsimp only
        rw [hφk, hr.2.2]
      rwa [h6] at h5
    exact lf_of_nhds (d₀.hD.mem_nhds d₀.pD) h1
  have hPopen : ∀ z, z ∉ B → P z → ∀ᶠ y in 𝓝 z, P y := by
    rintro z _ ⟨M, hM⟩
    obtain ⟨W, hW, hev⟩ := eventually_Lf_iff F hM
    have h1 : ∀ᶠ y in 𝓝 z, W ∈ 𝓝 (mu F b y) :=
      (contMDiff_mu F b).continuous.continuousAt.eventually (eventually_mem_nhds_iff.2 hW)
    filter_upwards [h1] with y hy
    exact ⟨M, lf_of_nhds hy hev⟩
  have hPclosed : ∀ z ∈ connectedComponent z₀, z ∉ B → (∃ᶠ y in 𝓝 z, P y) → P z := by
    intro z hzK hzB hfreq
    have hzU : z ∈ U := ⟨hzK, hzB⟩
    obtain ⟨d, -, hdO⟩ := hdisc z hzU univ univ_mem
    have hmu := (contMDiff_mu F b).continuous
    have hκ0 : d.κ (mu F b z) = 0 := by
      have := d.left b d.bW 0 h01
      rwa [d.ψ0] at this
    have hnear : ∀ᶠ y in 𝓝 z, y ∉ B ∧ mu F b y ∈ d.D ∧ d.κ (mu F b y) ∈ ball (0:ℂ) (1/8) := by
      have h1 : d.D ∩ d.κ ⁻¹' ball (0:ℂ) (1/8) ∈ 𝓝 (mu F b z) := by
        refine inter_mem (d.hD.mem_nhds d.pD) ((d.κholo.continuousOn.continuousAt
          (d.hD.mem_nhds d.pD)).preimage_mem_nhds ?_)
        rw [hκ0]; exact ball_mem_nhds _ (by norm_num)
      filter_upwards [hBfin.isClosed.isOpen_compl.mem_nhds hzB, hmu.continuousAt h1] with y h2 h3
      exact ⟨h2, h3.1, h3.2⟩
    obtain ⟨y, ⟨M, hM⟩, hyB, hyD, hyκ⟩ := (hfreq.and_eventually hnear).exists
    set w' := d.κ (mu F b y) with hw'
    have hw'8 : ‖w'‖ < 1/8 := mem_ball_zero_iff.1 hyκ
    have hw'1 : w' ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hyκ
    have hψw' : d.ψ w' b = mu F b y := by
      have h1 := (d.right _ hyD).2.2
      rwa [proj_mu] at h1
    rw [← hψw'] at hM
    obtain ⟨pa, hpa, pb, hpb, hP'⟩ :=
      eventually_prod_iff.1 ((tendsto_disc ha d hw'1).eventually hM)
    obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.eventually_nhds_iff_ball.1 hpb
    set ρ : ℝ := min ρ₀ (1/2) / 2 with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; exact half_pos (lt_min hρ₀ (by norm_num))
    have hρρ₀ : ρ < ρ₀ := by
      rw [hρ]; have := min_le_left ρ₀ (1/2 : ℝ); linarith
    have hρ4 : ρ ≤ 1/4 := by
      rw [hρ]; have := min_le_right ρ₀ (1/2 : ℝ); linarith
    have hsubρ : closedBall w' ρ ⊆ ball (0:ℂ) 1 := by
      intro x hx
      rw [mem_closedBall_iff_norm] at hx
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' x w'
      linarith
    refine ⟨M + Cu * (3/4) * (M / ρ), ?_⟩
    have h1 : ∀ᶠ k in atTop, ∀ y ∈ d.D, F.F.proj y = a k →
        Rm F a c e k y ∈ C.O ∧ C.X (Rm F a c e k y) ≠ 0 ∧ ‖gk (k, y)‖ ≤ M + Cu * (3/4) * (M / ρ) := by
      filter_upwards [hdO, hpa, hlne] with k hk hka hkl y hy hyk
      set X' : ℂ → ℂ := fun w => C.X (Rm F a c e k (d.ψ w (a k))) with hX'
      set Y' : ℂ → ℂ := fun w => C.Y (Rm F a c e k (d.ψ w (a k))) with hY'
      have hXd : DifferentiableOn ℂ X' (ball (0:ℂ) 1) :=
        differentiableOn_along F e d C.hO C.hX hk.1 hk.2
      have hYd : DifferentiableOn ℂ Y' (ball (0:ℂ) 1) :=
        differentiableOn_along F e d C.hO C.hY hk.1 hk.2
      have hnear' : ∀ x ∈ closedBall w' ρ, X' x ≠ 0 ∧ ‖gk (k, d.ψ x (a k))‖ ≤ M := by
        intro x hx
        have hxb : x ∈ ball w' ρ₀ := closedBall_subset_ball hρρ₀ hx
        have h2 := hP' hka (hρ₀b x hxb)
        exact ⟨h2.2.1, h2.2.2⟩
      have hXne : ∀ x ∈ ball (0:ℂ) 1, X' x ≠ 0 := by
        intro x hx hx0
        have hfib : F.F.proj (Rm F a c e k (d.ψ x (a k))) = c k :=
          (fam_Rm F a c e).proj k _ (d.mem _ hk.1 x hx).1
        have hprod : ∀ w ∈ ball (0:ℂ) 1, X' w * Y' w = C.τ (c k) := by
          intro w hw
          have h2 := (C.mem _ (hk.2 w hw)).2.2.2
          rwa [(fam_Rm F a c e).proj k _ (d.mem _ hk.1 w hw).1] at h2
        by_cases hτ : C.τ (c k) = 0
        · have hXz : ¬ EqOn X' 0 (ball (0:ℂ) 1) := fun h =>
            (hnear' w' (mem_closedBall_self hρ0.le)).1 (h hw'1)
          have hYz := eqOn_zero_of_mul hYd hXd (fun w hw => (hprod w hw).trans hτ) hXz
          have hn := (C.node _ (hk.2 x hx)).2 ⟨hx0, hYz hx⟩
          exact hn (Rm_smooth F a c e k _ (d.mem _ hk.1 x hx).1 (d.mem _ hk.1 x hx).2)
        · have h2 := hprod x hx
          rw [hx0, zero_mul] at h2
          exact hτ h2.symm
      have hall : ∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ C.O ∧
          C.X (Rm F a c e k (d.ψ w (a k))) ≠ 0 := fun w hw => ⟨hk.2 w hw, hXne w hw⟩
      have hr := d.right y hy
      rw [hyk] at hr
      have hκ1 : d.κ y ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hr.2.1
      have h2 := hall _ hκ1
      rw [hr.2.2] at h2
      refine ⟨h2.1, h2.2, ?_⟩
      set h : ℂ → ℂ := fun w => (X' w - α k) / lam k with hh
      have hhg : ∀ w, h w = gk (k, d.ψ w (a k)) := fun w => (hgk (k, d.ψ w (a k))).symm
      have hhd : DifferentiableOn ℂ h (ball (0:ℂ) 1) := (hXd.sub_const _).div_const _
      have hhi : InjOn h (ball (0:ℂ) 1) := fun u hu v hv e' =>
        hinjd d k hk.1 hall hu hv (sub_left_inj.1 ((div_left_inj' hkl).1 e'))
      have hsub34 : ball w' (3/4) ⊆ ball (0:ℂ) 1 := by
        intro x hx
        rw [mem_ball_iff_norm] at hx
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' x w'
        linarith
      have hder : ‖deriv h w'‖ ≤ M / ρ := by
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 ?_ fun x hx => ?_
        swap
        · rw [hhg]; exact (hnear' x (sphere_subset_closedBall hx)).2
        refine DifferentiableOn.diffContOnCl (hhd.mono ?_)
        rw [closure_ball w' hρ0.ne']
        exact hsubρ
      have hκ38 : d.κ y ∈ closedBall w' ((3/4)/2) := by
        rw [mem_closedBall_iff_norm]
        have h3 := mem_ball_zero_iff.1 hr.2.1
        have h4 := norm_sub_le (d.κ y) w'
        linarith
      have h5 := huniv h w' (3/4) (by norm_num) (hhd.mono hsub34) (hhi.mono hsub34) _ hκ38
      have h6 : h (d.κ y) = gk (k, y) := by rw [hhg, hr.2.2]
      have h7 : ‖h w'‖ ≤ M := by rw [hhg]; exact (hnear' w' (mem_closedBall_self hρ0.le)).2
      rw [h6] at h5
      have h8 := norm_le_norm_add_norm_sub' (gk (k, y)) (h w')
      refine h8.trans (add_le_add h7 (h5.trans ?_))
      exact mul_le_mul_of_nonneg_left hder (by positivity)
    exact lf_of_nhds (d.hD.mem_nhds d.pD) h1
  have hPall : ∀ z ∈ U, P z := fun z hz =>
    compl_finite_induction hBfin h₀ P (fun w _ hw h => hPopen w hw h) hPclosed hPz₀ z hz.1 hz.2
  -- discs with uniform bounds
  have hdata : ∀ z ∈ U, ∀ W ∈ 𝓝 (mu F b z), ∃ d : SDisc F b (mu F b z), ∃ M : ℝ, 0 ≤ M ∧
      (∀ s ∈ d.W, ∀ w ∈ ball (0:ℂ) 1, d.ψ w s ∈ W) ∧
      ∀ᶠ k in atTop, a k ∈ d.W ∧ ∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ C.O ∧
        C.X (Rm F a c e k (d.ψ w (a k))) ≠ 0 ∧ ‖gk (k, d.ψ w (a k))‖ ≤ M := by
    intro z hz W hW
    obtain ⟨M, hM⟩ := hPall z hz
    obtain ⟨W₁, hW₁, hev⟩ := eventually_Lf_iff F hM
    obtain ⟨d, hdW, hdO⟩ := hdisc z hz (W ∩ W₁) (inter_mem hW hW₁)
    refine ⟨d, max M 0, le_max_right _ _, fun s hs w hw => (hdW s hs w hw).1, ?_⟩
    filter_upwards [hdO, hev] with k hk hk'
    refine ⟨hk.1, fun w hw => ?_⟩
    have h1 := hk' _ (hdW _ hk.1 w hw).2 (d.mem _ hk.1 w hw).1
    exact ⟨h1.1, h1.2.1, h1.2.2.trans (le_max_left _ _)⟩
  have hdiff : ∀ {p : F.T} (d : SDisc F b p) (k : ℕ), a k ∈ d.W →
      (∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ C.O) →
      DifferentiableOn ℂ (fun w => gk (k, d.ψ w (a k))) (ball (0:ℂ) 1) := by
    intro p d k hk h
    have h1 := ((differentiableOn_along F e d C.hO C.hX hk h).sub_const (α k)).div_const (lam k)
    exact h1.congr fun w _ => hgk (k, d.ψ w (a k))
  have hlip : ∀ (h : ℂ → ℂ) (ρ M : ℝ), 0 < ρ → DifferentiableOn ℂ h (ball (0:ℂ) ρ) →
      (∀ x ∈ ball (0:ℂ) ρ, ‖h x‖ ≤ M) → ∀ x ∈ ball (0:ℂ) (ρ/2), ∀ x' ∈ ball (0:ℂ) (ρ/2),
      ‖h x - h x'‖ ≤ M / (ρ/4) * ‖x - x'‖ := by
    intro h ρ M hρ hh hM x hx x' hx'
    have hder : ∀ u ∈ ball (0:ℂ) (ρ/2), ‖deriv h u‖ ≤ M / (ρ/4) := by
      intro u hu
      have hsub : closedBall u (ρ/4) ⊆ ball (0:ℂ) ρ := by
        intro v hv
        rw [mem_closedBall_iff_norm] at hv
        rw [mem_ball_zero_iff] at hu ⊢
        have := norm_le_norm_add_norm_sub' v u
        linarith
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
        fun v hv => hM v (hsub (sphere_subset_closedBall hv))
      refine DifferentiableOn.diffContOnCl (hh.mono ?_)
      rw [closure_ball u (by positivity : ρ/4 ≠ 0)]
      exact hsub
    exact (convex_ball (0:ℂ) (ρ/2)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => hh.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith) hu))) hder hx' hx
  -- a dense sequence and the subsequence
  haveI : SecondCountableTopology (F.obj b).val.curve.N :=
    ChartedSpace.secondCountable_of_sigma_compact ℂ _
  haveI : Nonempty U := ⟨⟨z₀, h0U⟩⟩
  set zs : ℕ → U := TopologicalSpace.denseSeq U with hzs
  have hzsd : DenseRange zs := TopologicalSpace.denseRange_denseSeq U
  have hys : ∀ j, ∃ y : ℕ → F.T, Tendsto y atTop (𝓝 (mu F b (zs j).1)) ∧
      ∀ᶠ k in atTop, F.F.proj (y k) = a k := fun j => exists_approx F b a ha (proj_mu F b _)
  choose ys hys1 hys2 using hys
  have hbdd : ∀ j, ∃ M : ℝ, ∀ k, ‖gk (k, ys j k)‖ ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := hPall _ (zs j).2
    have ht : Tendsto (fun k => (k, ys j k)) atTop (Lf F a (mu F b (zs j).1)) :=
      tendsto_Lf F (fun k => k) (ys j) tendsto_id (hys1 j) (hys2 j)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ht.eventually hM)
    refine ⟨|M| + ∑ k ∈ Finset.range N0, ‖gk (k, ys j k)‖, fun k => ?_⟩
    have hs : 0 ≤ ∑ k ∈ Finset.range N0, ‖gk (k, ys j k)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases hk : k < N0
    · have := Finset.single_le_sum (f := fun k => ‖gk (k, ys j k)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 hk)
      linarith [abs_nonneg M]
    · have h1 := (hN0 k (not_lt.1 hk)).2.2
      linarith [le_abs_self M]
  choose Ms hMs using hbdd
  have hcpt : IsCompact (Set.pi univ fun j => closedBall (0:ℂ) (Ms j)) :=
    isCompact_univ_pi fun j => isCompact_closedBall _ _
  obtain ⟨l, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun k j => gk (k, ys j k))
    fun k j _ => mem_closedBall_zero_iff.2 (hMs j k)
  have hl : ∀ j, Tendsto (fun k => gk (φ k, ys j (φ k))) atTop (𝓝 (l j)) :=
    fun j => tendsto_pi_nhds.1 hlim j
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have haφ : Tendsto (fun k => a (φ k)) atTop (𝓝 b) := ha.comp hφt
  obtain ⟨G, hG⟩ : ∃ G : (F.obj b).val.curve.N → ℂ, ∀ z, G z =
      limUnder (Lf F (fun k => a (φ k)) (mu F b z)) (fun t => gk (φ t.1, t.2)) :=
    ⟨_, fun _ => rfl⟩
  have hconv : ∀ z ∈ U, Tendsto (fun t : ℕ × F.T => gk (φ t.1, t.2))
      (Lf F (fun k => a (φ k)) (mu F b z)) (𝓝 (G z)) := by
    intro z hz
    rw [hG]
    refine tendsto_nhds_limUnder ?_
    obtain ⟨d, M, hM0, -, hd⟩ := hdata z hz univ univ_mem
    have hne : (Lf F (fun k => a (φ k)) (mu F b z)).NeBot := neBot_Lf F b _ haφ (proj_mu F b z)
    have hκ0 : d.κ (mu F b z) = 0 := by
      have := d.left b d.bW 0 h01
      rwa [d.ψ0] at this
    have hκc : ∀ y ∈ d.D, ContinuousAt d.κ y := fun y hy =>
      d.κholo.continuousOn.continuousAt (d.hD.mem_nhds hy)
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hne.map _, fun ε hε => ?_⟩)
    set δ : ℝ := min (ε / (48 * (M + 1))) (1/8) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ8 : δ ≤ 1/8 := min_le_right _ _
    have hδM : 12 * M * δ ≤ ε / 4 := by
      have h1 : δ ≤ ε / (48 * (M + 1)) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have hop : IsOpen {y : U | mu F b y.1 ∈ d.D ∩ d.κ ⁻¹' ball (0:ℂ) δ} :=
      (d.κholo.continuousOn.isOpen_inter_preimage d.hD isOpen_ball).preimage
        ((contMDiff_mu F b).continuous.comp continuous_subtype_val)
    obtain ⟨j, hj⟩ := hzsd.exists_mem_open hop ⟨⟨z, hz⟩, d.pD, by
      show d.κ (mu F b z) ∈ ball (0:ℂ) δ
      rw [hκ0]; exact mem_ball_self hδ0⟩
    have hwj : ‖d.κ (mu F b (zs j).1)‖ < δ := mem_ball_zero_iff.1 hj.2
    have hj1 : ∀ᶠ k in atTop, ys j (φ k) ∈ d.D ∧ ‖d.κ (ys j (φ k))‖ < 2 * δ ∧
        F.F.proj (ys j (φ k)) = a (φ k) ∧ dist (gk (φ k, ys j (φ k))) (l j) < ε / 4 := by
      have h1 := (hys1 j).comp hφt
      have h2 : ∀ᶠ y in 𝓝 (mu F b (zs j).1), y ∈ d.D ∧ ‖d.κ y‖ < 2 * δ := by
        refine Filter.Eventually.and (d.hD.mem_nhds hj.1) ?_
        exact (hκc _ hj.1).norm.eventually (gt_mem_nhds (show ‖d.κ (mu F b (zs j).1)‖ < 2 * δ by
          linarith))
      filter_upwards [h1.eventually h2, hφt.eventually (hys2 j),
        (hl j).eventually (ball_mem_nhds (l j) (show 0 < ε / 4 by positivity))] with k h3 h4 h5
      exact ⟨h3.1, h3.2, h4, h5⟩
    have hz1 : ∀ᶠ t in Lf F (fun k => a (φ k)) (mu F b z), dist (gk (φ t.1, t.2)) (l j) < ε / 2 := by
      have h2 : ∀ᶠ y in 𝓝 (mu F b z), y ∈ d.D ∧ ‖d.κ y‖ < δ := by
        refine Filter.Eventually.and (d.hD.mem_nhds d.pD) ?_
        refine (hκc _ d.pD).norm.eventually (gt_mem_nhds (show ‖d.κ (mu F b z)‖ < δ from ?_))
        rw [hκ0, norm_zero]; exact hδ0
      filter_upwards [(tendsto_snd_Lf F _ _).eventually h2, eventually_Lf F _ (mu F b z),
        (tendsto_fst_Lf F _ _).eventually (hj1.and (hφt.eventually hd))] with t ht htp htj
      obtain ⟨⟨hyD, hyκ, hyp, hyl⟩, hdk⟩ := htj
      have hr := d.right _ ht.1
      rw [htp] at hr
      have hr' := d.right _ hyD
      rw [hyp] at hr'
      have hh := hlip (fun w => gk (φ t.1, d.ψ w (a (φ t.1)))) 1 M one_pos
        (hdiff d _ hdk.1 fun w hw => (hdk.2 w hw).1) (fun w hw => (hdk.2 w hw).2.2)
        (d.κ t.2) (mem_ball_zero_iff.2 (by linarith [ht.2]))
        (d.κ (ys j (φ t.1))) (mem_ball_zero_iff.2 (by linarith))
      simp only at hh
      rw [hr.2.2, hr'.2.2] at hh
      have h3 : ‖d.κ t.2 - d.κ (ys j (φ t.1))‖ ≤ 3 * δ :=
        (norm_sub_le _ _).trans (by linarith [ht.2])
      have h4 : dist (gk (φ t.1, t.2)) (gk (φ t.1, ys j (φ t.1))) ≤ ε / 4 := by
        rw [dist_eq_norm]
        refine hh.trans (le_trans ?_ hδM)
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
        ring
      have := dist_triangle (gk (φ t.1, t.2)) (gk (φ t.1, ys j (φ t.1))) (l j)
      linarith
    refine ⟨_, image_mem_map hz1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    have h1 := dist_triangle_right (gk (φ t.1, t.2)) (gk (φ t'.1, t'.2)) (l j)
    simp only [mem_setOf_eq] at ht ht'
    linarith
  have hGb : G z₀ = 0 := by
    have h1 : Tendsto (fun k => (k, d₀.ψ 0 (a (φ k)))) atTop
        (Lf F (fun k => a (φ k)) (mu F b z₀)) := by
      have h2 := (tendsto_disc haφ d₀ h01).comp
        (tendsto_id.prod_mk (tendsto_const_nhds (x := (0:ℂ)) (f := atTop)))
      rwa [d₀.ψ0] at h2
    refine tendsto_nhds_unique ((hconv z₀ h0U).comp h1) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    show (0:ℂ) = gk (φ k, d₀.ψ 0 (a (φ k)))
    rw [hgk]
    dsimp only
    rw [hα, hφk, sub_self, zero_div]
  -- the limit read on a disc
  have hrep : ∀ z ∈ U, ∀ d : SDisc F b (mu F b z), ∀ s : ℂ → (F.obj b).val.curve.N,
      (∀ w ∈ ball (0:ℂ) 1, mu F b (s w) = d.ψ w b ∧ s w ∉ B ∧ s w ∈ connectedComponent z) →
      ∀ ρ M : ℝ, 0 < ρ → ρ ≤ 1 → (∀ᶠ k in atTop, a k ∈ d.W ∧
        (∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ C.O) ∧
        ∀ w ∈ ball (0:ℂ) ρ, ‖gk (k, d.ψ w (a k))‖ ≤ M) →
      (∀ x ∈ ball (0:ℂ) (ρ/2), Tendsto (fun v : ℕ × ℂ => gk (φ v.1, d.ψ v.2 (a (φ v.1))))
        (atTop ×ˢ 𝓝 x) (𝓝 (G (s x)))) ∧
      TendstoLocallyUniformlyOn (fun k w => gk (φ k, d.ψ w (a (φ k)))) (fun w => G (s w)) atTop
        (ball (0:ℂ) (ρ/2)) ∧ DifferentiableOn ℂ (fun w => G (s w)) (ball (0:ℂ) (ρ/2)) := by
    intro z hz d s hs ρ M hρ hρ1 hb
    have hsub : ball (0:ℂ) (ρ/2) ⊆ ball (0:ℂ) 1 := ball_subset_ball (by linarith)
    have hsU : ∀ x ∈ ball (0:ℂ) 1, s x ∈ U := by
      intro x hx
      refine ⟨?_, (hs x hx).2.1⟩
      rw [connectedComponent_eq hz.1]
      exact (hs x hx).2.2
    have hpt : ∀ x ∈ ball (0:ℂ) 1,
        Tendsto (fun k => gk (φ k, d.ψ x (a (φ k)))) atTop (𝓝 (G (s x))) := by
      intro x hx
      have h1 : Tendsto (fun k => (k, d.ψ x (a (φ k)))) atTop
          (Lf F (fun k => a (φ k)) (mu F b (s x))) := by
        rw [(hs x hx).1]
        exact (tendsto_disc haφ d hx).comp (tendsto_id.prod_mk tendsto_const_nhds)
      exact (hconv _ (hsU x hx)).comp h1
    have hjoint : ∀ x ∈ ball (0:ℂ) (ρ/2), Tendsto
        (fun v : ℕ × ℂ => gk (φ v.1, d.ψ v.2 (a (φ v.1)))) (atTop ×ˢ 𝓝 x) (𝓝 (G (s x))) := by
      intro x hx
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : ∀ᶠ v : ℕ × ℂ in atTop ×ˢ 𝓝 x,
          dist (gk (φ v.1, d.ψ v.2 (a (φ v.1)))) (G (s x)) ≤
            M / (ρ/4) * ‖v.2 - x‖ + dist (gk (φ v.1, d.ψ x (a (φ v.1)))) (G (s x)) := by
        filter_upwards [(hφt.eventually hb).prod_inl (𝓝 x),
          Eventually.prod_inr (isOpen_ball.mem_nhds hx) atTop] with v hv hv2
        have h2 := hlip (fun w => gk (φ v.1, d.ψ w (a (φ v.1)))) ρ M hρ
          ((hdiff d _ hv.1 hv.2.1).mono (ball_subset_ball hρ1)) hv.2.2 v.2 hv2 x hx
        rw [← dist_eq_norm] at h2
        exact (dist_triangle _ (gk (φ v.1, d.ψ x (a (φ v.1)))) _).trans
          (add_le_add_right h2 _)
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h1 ?_
      have h3 : Tendsto (fun v : ℕ × ℂ => M / (ρ/4) * ‖v.2 - x‖) (atTop ×ˢ 𝓝 x)
          (𝓝 (M / (ρ/4) * ‖x - x‖)) := (tendsto_snd.sub_const x).norm.const_mul _
      have h4 := tendsto_iff_dist_tendsto_zero.1 (hpt x (hsub hx))
      have h5 := h3.add (h4.comp (tendsto_fst (f := atTop) (g := 𝓝 x)))
      rw [sub_self, norm_zero, mul_zero, add_zero] at h5
      exact h5
    have hlu := tendstoLocallyUniformlyOn_of_joint
      (h := fun k w => gk (φ k, d.ψ w (a (φ k)))) (G := fun w => G (s w)) isOpen_ball hjoint
    exact ⟨hjoint, hlu, hlu.differentiableOn ((hφt.eventually hb).mono fun k hk =>
      (hdiff d _ hk.1 hk.2.1).mono hsub) isOpen_ball⟩
  -- near `z` the limit is the disc function composed with the coordinate
  have hcoord : ∀ z ∈ U, ∀ d : SDisc F b (mu F b z), ∀ s : ℂ → (F.obj b).val.curve.N,
      (∀ w ∈ ball (0:ℂ) 1, mu F b (s w) = d.ψ w b ∧ s w ∉ B ∧ s w ∈ connectedComponent z) →
      d.κ (mu F b z) = 0 ∧ (Tendsto (fun y => d.κ (mu F b y)) (𝓝 z) (𝓝 0)) ∧
      ∀ᶠ y in 𝓝 z, G y = G (s (d.κ (mu F b y))) := by
    intro z hz d s hs
    have hκ0 : d.κ (mu F b z) = 0 := by
      have := d.left b d.bW 0 h01
      rwa [d.ψ0] at this
    have hmu := (contMDiff_mu F b).continuous
    have h1 : Tendsto (fun y => d.κ (mu F b y)) (𝓝 z) (𝓝 0) := by
      rw [← hκ0]
      exact (d.κholo.continuousOn.continuousAt (d.hD.mem_nhds d.pD)).tendsto.comp
        hmu.continuousAt
    refine ⟨hκ0, h1, ?_⟩
    filter_upwards [hmu.continuousAt (d.hD.mem_nhds d.pD),
      h1.eventually (ball_mem_nhds (0:ℂ) one_pos)] with y hy hy1
    have h2 := (d.right _ hy).2.2
    rw [proj_mu] at h2
    have h3 : mu F b (s (d.κ (mu F b y))) = mu F b y := (hs _ hy1).1.trans h2
    rw [mu_smooth_unique F b (smooth_of_not_branch (hs _ hy1).2.1) h3]
  have hhol : ∀ z ∈ U, HolAt G z := by
    intro z hz
    obtain ⟨d, M, -, -, hd⟩ := hdata z hz univ univ_mem
    obtain ⟨s, -, hs⟩ := disc_lift hz.2 d
    have hr := (hrep z hz d s hs 1 M one_pos le_rfl (hd.mono fun k hk =>
      ⟨hk.1, fun w hw => (hk.2 w hw).1, fun w hw => (hk.2 w hw).2.2⟩)).2.2
    obtain ⟨hκ0, -, hev⟩ := hcoord z hz d s hs
    have hH : AnalyticAt ℂ (fun w => G (s w)) 0 :=
      hr.analyticAt (ball_mem_nhds _ (by norm_num))
    set χ := chartAt ℂ z with hχ
    have hzs : z ∈ χ.source := mem_chart_source ℂ z
    have hzt : χ z ∈ χ.target := mem_chart_target ℂ z
    have hin : AnalyticAt ℂ (fun w => d.κ (mu F b (χ.symm w))) (χ z) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm (χ z) :=
        contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds hzt)
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => d.κ (mu F b y)) z := by
        refine ContMDiffAt.comp z ?_ (contMDiff_mu F b z)
        exact d.κholo.contMDiffAt (d.hD.mem_nhds d.pD)
      have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => d.κ (mu F b (χ.symm w))) (χ z) := by
        refine ContMDiffAt.comp (g := fun y => d.κ (mu F b y)) (χ z) ?_ h1
        rwa [χ.left_inv hzs]
      have h4 : ∀ᶠ w in 𝓝 (χ z), DifferentiableAt ℂ (fun w => d.κ (mu F b (χ.symm w))) w := by
        have h5 : ∀ᶠ w in 𝓝 (χ z), w ∈ χ.target ∧ mu F b (χ.symm w) ∈ d.D := by
          refine Filter.Eventually.and (χ.open_target.mem_nhds hzt) ?_
          refine (((contMDiff_mu F b).continuous.continuousAt).comp
            (χ.continuousAt_symm hzt)).preimage_mem_nhds ?_
          show d.D ∈ 𝓝 (mu F b (χ.symm (χ z)))
          rw [χ.left_inv hzs]; exact d.hD.mem_nhds d.pD
        filter_upwards [h5] with w hw
        have h6 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm w :=
          contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds hw.1)
        have h7 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => d.κ (mu F b y)) (χ.symm w) :=
          ContMDiffAt.comp _ (d.κholo.contMDiffAt (d.hD.mem_nhds hw.2)) (contMDiff_mu F b _)
        exact (contMDiffAt_iff_contDiffAt.1 (h7.comp w h6)).differentiableAt le_top
      obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.1 h4
      exact (show DifferentiableOn ℂ (fun w => d.κ (mu F b (χ.symm w))) V from
        fun w hw => (hV w hw).differentiableWithinAt).analyticAt (hVo.mem_nhds hzV)
    have hcomp : AnalyticAt ℂ (fun w => G (s (d.κ (mu F b (χ.symm w))))) (χ z) := by
      refine AnalyticAt.comp (g := fun w => G (s w)) ?_ hin
      rwa [χ.left_inv hzs, hκ0]
    refine hcomp.congr ?_
    have h1 : Tendsto χ.symm (𝓝 (χ z)) (𝓝 z) := by
      have := (χ.continuousAt_symm hzt).tendsto
      rwa [χ.left_inv hzs] at this
    filter_upwards [h1.eventually hev] with w hw
    exact hw.symm
  have hnc₀ : ¬ ∀ᶠ y in 𝓝 z₀, G y = G z₀ := by
    intro hc
    have hr := hrep z₀ h0U d₀ s₀ hs₀ (1/2) Cu (by norm_num) (by norm_num) (by
      filter_upwards [hd₀, hPz₀ |> fun _ => hφd, hlne] with k hk hkd hkl
      refine ⟨hk.1, fun w hw => (hk.2 w hw).1, fun w hw => ?_⟩
      set h : ℂ → ℂ := fun w => (φk k w - α k) / lam k with hh
      have hhd : DifferentiableOn ℂ h (ball (0:ℂ) 1) := (hkd.sub_const _).div_const _
      have hhi : InjOn h (ball (0:ℂ) 1) := fun u hu v hv e' =>
        hinj₀ k hk.1 hk.2 hu hv (sub_left_inj.1 ((div_left_inj' hkl).1 e'))
      have hh0 : h 0 = 0 := by rw [hh]; dsimp only; rw [hα, sub_self, zero_div]
      have hh1 : deriv h 0 = 1 := by
        have h3 := ((hkd.differentiableAt (isOpen_ball.mem_nhds h01)).hasDerivAt.sub_const
          (α k)).div_const (lam k)
        rw [← hlam] at h3
        have h4 : HasDerivAt h (lam k / lam k) 0 := h3
        rw [h4.deriv, div_self hkl]
      have h5 := huniv h 0 1 one_pos hhd hhi w (ball_subset_closedBall hw)
      rw [hh0, sub_zero, hh1, norm_one, mul_one, mul_one] at h5
      have h6 : h w = gk (k, d₀.ψ w (a k)) := by
        rw [hh, hgk]
        dsimp only
        rw [hφk]
      rwa [h6] at h5)
    have hder : deriv (fun w => G (s₀ w)) 0 = 1 := by
      have h14 : (0:ℂ) ∈ ball (0:ℂ) ((1/2)/2) := mem_ball_self (by norm_num)
      have h1 := (hr.2.1.deriv ((hφt.eventually hd₀).mono fun k hk =>
        (hdiff d₀ _ hk.1 fun w hw => (hk.2 w hw).1).mono (ball_subset_ball (by norm_num)))
        isOpen_ball).tendsto_at h14
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hφt.eventually hd₀, hφt.eventually hφd, hφt.eventually hlne]
        with k hk hkd hkl
      have h3 := ((hkd.differentiableAt (isOpen_ball.mem_nhds h01)).hasDerivAt.sub_const
        (α (φ k))).div_const (lam (φ k))
      rw [← hlam] at h3
      have h4 : HasDerivAt (fun w => gk (φ k, d₀.ψ w (a (φ k)))) (lam (φ k) / lam (φ k)) 0 := by
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp only [hgk, hφk]
      show (1:ℂ) = deriv (fun w => gk (φ k, d₀.ψ w (a (φ k)))) 0
      rw [h4.deriv, div_self hkl]
    obtain ⟨hκ0, -, -⟩ := hcoord z₀ h0U d₀ s₀ hs₀
    have hconst : ∀ᶠ w in 𝓝 (0:ℂ), G (s₀ w) = G z₀ := by
      have hfib : ∀ᶠ v in 𝓝 (0:ℂ), F.F.proj (d₀.ψ v b) = b :=
        mem_of_superset (ball_mem_nhds _ one_pos) fun v hv => (d₀.mem b d₀.bW v hv).1
      obtain ⟨ℓ, hℓ, hℓD⟩ := exists_local_lift F b _ 0 (d₀.holo b d₀.bW 0 h01) hfib
        (d₀.mem b d₀.bW 0 h01).2
      have hs₀c : Tendsto s₀ (𝓝 0) (𝓝 z₀) := by
        have hℓ0 : ℓ 0 = z₀ := by
          refine (mu_smooth_unique F b (smooth_of_not_branch h₀) ?_).symm
          rw [hℓD.self_of_nhds, d₀.ψ0]
        have h1 := hℓ.continuousAt.tendsto
        rw [hℓ0] at h1
        refine h1.congr' ?_
        filter_upwards [hℓD, ball_mem_nhds (0:ℂ) one_pos] with v hv hv1
        have h2 : mu F b (s₀ v) = mu F b (ℓ v) := (hs₀ v hv1).1.trans hv.symm
        exact (mu_smooth_unique F b (smooth_of_not_branch (hs₀ v hv1).2.1) h2).symm
      exact hs₀c.eventually hc
    have h0 : HasDerivAt (fun w => G (s₀ w)) 0 0 :=
      (hasDerivAt_const (0:ℂ) (G z₀)).congr_of_eventuallyEq hconst
    rw [h0.deriv] at hder
    exact zero_ne_one hder
  have hnc : ∀ z ∈ U, ¬ ∀ᶠ y in 𝓝 z, G y = G z := by
    intro z hz hc
    have h1 := eq_of_eventually_eq (isPreconnected_component_diff hBfin z₀) G hhol (G z) hz hc
    refine hnc₀ (mem_of_superset ((isOpen_connectedComponent.sdiff hBfin.isClosed).mem_nhds h0U)
      fun y hy => ?_)
    exact (h1 y hy).trans (h1 z₀ h0U).symm
  have hcover : ∀ z ∈ U, ∀ W ∈ 𝓝 (mu F b z), ∃ ε > (0:ℝ), ∀ᶠ k in atTop,
      ∀ v ∈ ball (G z) ε, ∃ y ∈ W, F.F.proj y = a (φ k) ∧ gk (φ k, y) = v := by
    intro z hz W hW
    obtain ⟨d, M, -, hdW, hd⟩ := hdata z hz W hW
    obtain ⟨s, hs0, hs⟩ := disc_lift hz.2 d
    have hr := hrep z hz d s hs 1 M one_pos le_rfl (hd.mono fun k hk =>
      ⟨hk.1, fun w hw => (hk.2 w hw).1, fun w hw => (hk.2 w hw).2.2⟩)
    obtain ⟨-, hκt, hev⟩ := hcoord z hz d s hs
    set H : ℂ → ℂ := fun w => G (s w) with hH
    have hHa : AnalyticAt ℂ H 0 := hr.2.2.analyticAt (ball_mem_nhds _ (by norm_num))
    have hH0 : H 0 = G z := by rw [hH]; dsimp only; rw [hs0]
    have hiso : ∀ᶠ w in 𝓝[≠] (0:ℂ), H w - H 0 ≠ 0 := by
      refine (hHa.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        fun h => hnc z hz ?_
      filter_upwards [hev, hκt.eventually h] with y hy hy1
      rw [hy, ← hH0]
      exact sub_eq_zero.1 hy1
    obtain ⟨ρ₁, hρ₁, hρ₁b⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hiso)
    set ρ₀ : ℝ := min ρ₁ (1/4) / 2 with hρ₀
    have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; exact half_pos (lt_min hρ₁ (by norm_num))
    have hρ₀1 : ρ₀ < ρ₁ := by rw [hρ₀]; have := min_le_left ρ₁ (1/4 : ℝ); linarith
    have hρ₀4 : ρ₀ < 1/2 := by rw [hρ₀]; have := min_le_right ρ₁ (1/4 : ℝ); linarith
    have hsubρ : closedBall (0:ℂ) ρ₀ ⊆ ball (0:ℂ) (1/2) := closedBall_subset_ball hρ₀4
    have hsub1 : closedBall (0:ℂ) ρ₀ ⊆ ball (0:ℂ) 1 := hsubρ.trans (ball_subset_ball (by norm_num))
    have hHc : ContinuousOn H (sphere (0:ℂ) ρ₀) :=
      hr.2.2.continuousOn.mono (sphere_subset_closedBall.trans hsubρ)
    obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere (0:ℂ) ρ₀).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hρ₀0.le) (hHc.sub continuousOn_const (s := sphere (0:ℂ) ρ₀)
        (g := fun _ => H 0)).norm
    set ε₀ := ‖H x₁ - H 0‖ with hε₀
    have hε₀0 : 0 < ε₀ := by
      rw [mem_sphere_zero_iff_norm] at hx₁
      refine norm_pos_iff.2 (hρ₁b x₁ (mem_ball_zero_iff.2 (hx₁ ▸ hρ₀1)) ?_)
      exact norm_pos_iff.1 (hx₁ ▸ hρ₀0)
    have hunif := eventually_compact (isCompact_closedBall (0:ℂ) ρ₀)
      (fun k x => dist (gk (φ k, d.ψ x (a (φ k)))) (H x) < ε₀ / 8) (fun x hx => by
        have h1 := hr.1 x (hsubρ hx)
        have h2 : Tendsto (fun v : ℕ × ℂ => H v.2) (atTop ×ˢ 𝓝 x) (𝓝 (H x)) :=
          (hr.2.2.continuousOn.continuousAt (isOpen_ball.mem_nhds (hsubρ hx))).tendsto.comp
            tendsto_snd
        have h3 := (h1.dist h2).eventually (gt_mem_nhds (show dist (H x) (H x) < ε₀ / 8 by
          rw [dist_self]; positivity))
        exact h3)
    refine ⟨ε₀ / 8, by positivity, ?_⟩
    filter_upwards [hunif, hφt.eventually hd] with k hk hkd v hv
    set h : ℂ → ℂ := fun w => gk (φ k, d.ψ w (a (φ k))) with hh
    have hhd : DifferentiableOn ℂ h (ball (0:ℂ) 1) := hdiff d _ hkd.1 fun w hw => (hkd.2 w hw).1
    have h00 : (0:ℂ) ∈ closedBall (0:ℂ) ρ₀ := mem_closedBall_self hρ₀0.le
    have h0k := hk 0 h00
    have hsph : ∀ x ∈ sphere (0:ℂ) ρ₀, ε₀ / 2 ≤ ‖h x - h 0‖ := by
      intro x hx
      have h1 := hk x (sphere_subset_closedBall hx)
      have h2 : ε₀ ≤ ‖H x - H 0‖ := hmin hx
      rw [← dist_eq_norm] at h2 ⊢
      have h3 := dist_triangle4 (H x) (h x) (h 0) (H 0)
      rw [dist_comm (H x) (h x)] at h3
      linarith
    have hcl : DiffContOnCl ℂ h (ball (0:ℂ) ρ₀) := by
      refine DifferentiableOn.diffContOnCl (hhd.mono ?_)
      rw [closure_ball (0:ℂ) hρ₀0.ne']
      exact hsub1
    have hne : ∃ᶠ w in 𝓝 (0:ℂ), h w ≠ h 0 := by
      have h1 : ∀ᶠ w in 𝓝[≠] (0:ℂ), h w ≠ h 0 := by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) one_pos), self_mem_nhdsWithin]
          with w hw hw0 e'
        have h2 : lam (φ k) ≠ 0 := by
          intro h3
          have := hsph x₁ hx₁
          have h4 : ∀ w, h w = 0 := fun w => by
            rw [hh]; dsimp only; rw [hgk]; dsimp only; rw [h3, div_zero]
          rw [h4, h4, sub_zero, norm_zero] at this
          linarith
        have e'' : gk (φ k, d.ψ w (a (φ k))) = gk (φ k, d.ψ 0 (a (φ k))) := e'
        simp only [hgk] at e''
        exact hw0 (hinjd d _ hkd.1 (fun w hw => ⟨(hkd.2 w hw).1, (hkd.2 w hw).2.1⟩) hw
          (mem_ball_self one_pos) (sub_left_inj.1 ((div_left_inj' h2).1 e'')))
      exact h1.frequently.filter_mono nhdsWithin_le_nhds
    have himg := hcl.ball_subset_image_closedBall hρ₀0 hsph hne
    have hv' : v ∈ ball (h 0) (ε₀ / 2 / 2) := by
      rw [mem_ball] at hv ⊢
      rw [← hH0] at hv
      have h1 := dist_triangle v (H 0) (h 0)
      rw [dist_comm (H 0) (h 0)] at h1
      linarith
    obtain ⟨x, hx, hxv⟩ := himg hv'
    exact ⟨d.ψ x (a (φ k)), hdW _ hkd.1 x (hsub1 hx), (d.mem _ hkd.1 x (hsub1 hx)).1, hxv⟩
  have hgood : ∀ z ∈ U, ∀ᶠ t in Lf F (fun k => a (φ k)) (mu F b z),
      Rm F a c e (φ t.1) t.2 ∈ C.O ∧ C.X (Rm F a c e (φ t.1) t.2) ≠ 0 := by
    intro z hz
    obtain ⟨M, hM⟩ := hPall z hz
    exact ((lf_sub a hφt _).eventually hM).mono fun t ht => ⟨ht.1, ht.2.1⟩
  have hinj : InjOn G U := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hmne : mu F b z₁ ≠ mu F b z₂ := fun h => hne (mu_smooth_unique F b (hsm z₁ hz₁) h)
    obtain ⟨W₁, W₂, h1o, h2o, h1m, h2m, hdis⟩ := t2_separation hmne
    have hg : ∀ z ∈ U, ∃ W ∈ 𝓝 (mu F b z), ∀ᶠ k in atTop, ∀ y ∈ W, F.F.proj y = a k →
        Rm F a c e k y ∈ C.O ∧ C.X (Rm F a c e k y) ≠ 0 := by
      intro z hz
      obtain ⟨M, hM⟩ := hPall z hz
      obtain ⟨W, hW, hev⟩ := eventually_Lf_iff F hM
      exact ⟨W, hW, hev.mono fun k hk y hy hyk => ⟨(hk y hy hyk).1, (hk y hy hyk).2.1⟩⟩
    obtain ⟨V₁, hV₁, hg1⟩ := hg z₁ hz₁
    obtain ⟨V₂, hV₂, hg2⟩ := hg z₂ hz₂
    obtain ⟨ε₁, hε₁, hc1⟩ := hcover z₁ hz₁ (W₁ ∩ V₁) (inter_mem (h1o.mem_nhds h1m) hV₁)
    obtain ⟨ε₂, hε₂, hc2⟩ := hcover z₂ hz₂ (W₂ ∩ V₂) (inter_mem (h2o.mem_nhds h2m) hV₂)
    obtain ⟨k, ⟨⟨⟨hk1, hk2⟩, hkg1⟩, hkg2⟩, hkl⟩ := ((((hc1.and hc2).and (hφt.eventually hg1)).and
      (hφt.eventually hg2)).and (hφt.eventually hlne)).exists
    obtain ⟨y₁, hy₁, hp₁, hv₁⟩ := hk1 (G z₁) (mem_ball_self hε₁)
    obtain ⟨y₂, hy₂, hp₂, hv₂⟩ := hk2 (G z₁) (heq ▸ mem_ball_self hε₂)
    have hgy1 := hkg1 y₁ hy₁.2 hp₁
    have hgy2 := hkg2 y₂ hy₂.2 hp₂
    have h3 := hv₁.trans hv₂.symm
    simp only [hgk] at h3
    have hX' : C.X (Rm F a c e (φ k) y₁) = C.X (Rm F a c e (φ k) y₂) :=
      sub_left_inj.1 ((div_left_inj' hkl).1 h3)
    have := inj_of_X a c e C hp₁ hp₂ hgy1.1 hgy2.1 hgy1.2 hX'
    exact Set.disjoint_left.1 hdis hy₁.1 (this ▸ hy₂.1)
  exact ⟨{
    φ := φ, hφ := hφ, α := fun k => α (φ k), lam := fun k => lam (φ k), G := G,
    lam_ne := hφt.eventually hlne, α0 := hα0.comp hφt, lam0 := hlam0.comp hφt,
    good := hgood, conv := fun z hz => (hconv z hz).congr fun t => hgk (φ t.1, t.2),
    hol := hhol, inj := hinj, base := hGb,
    cover := fun z hz W hW => by simpa only [hgk] using hcover z hz W hW }⟩

end

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core
