import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Glue.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Montel.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.NeckBound

/-!
# The Montel limit of normalised lifts at a nodal fibre

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.

Product chart coefficients converge along a subsequence by Arzelà–Ascoli, the two branch
coefficients of every node chart by the compactness theorem across the neck `x * y = t`, and the
base vectors because they are determined by the bounded coefficients.  The limit coefficients are
glued to a field on the central fibre, which is a lift of the limit base vector and is nonzero
because of the unit witnesses.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

private theorem polydisc_compact_two {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} {U : Set F.B}
    (N : NodeChart F b U) :
    IsCompact (N.a.symm '' (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2 ×ˢ
        closedBall (0 : Fin N.k → ℂ) 1)) ∧
      N.a.symm '' (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2 ×ˢ
        closedBall (0 : Fin N.k → ℂ) 1) ⊆ N.a.source := by
  have hPt : closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : Fin N.k → ℂ) 1 ⊆
      N.a.target := by
    rintro ⟨x, y, s⟩ ⟨hx, hy, hs⟩
    rw [mem_closedBall_zero_iff] at hx hy hs
    exact N.mem_target _ (lt_of_le_of_lt hx (by norm_num)) (lt_of_le_of_lt hy (by norm_num))
      (lt_of_le_of_lt hs (by norm_num))
  refine ⟨((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image_of_continuousOn
    (N.a.continuousOn_symm.mono hPt), ?_⟩
  rintro x ⟨p, hp, rfl⟩
  exact N.a.map_target (hPt hp)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- Bounded lifts with unit witnesses over points converging to `b` have a nonzero limit lift. -/
theorem limit_lifts (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (D : NodeCover F b) (a : ℕ → F.B) (haU : ∀ k, a k ∈ D.U) (hlim : Tendsto a atTop (𝓝 b))
    (M : ℝ) (v : ℕ → BaseModel g n) (ξ : ∀ k, LiftVec F (a k))
    (h : ∀ k, IsLift F (a k) (v k) (ξ k) ∧ NodeCover.Bound D (a k) (ξ k) M ∧
      NodeCover.UnitWitness D (a k) (ξ k)) :
    ∃ (w : BaseModel g n) (η : LiftVec F b), IsLift F b w η ∧ ∃ z, η z ≠ 0 := by
  classical
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  haveI : FirstCountableTopology F.T := ⟨fun x => by
    rw [← (chartAt (TotalModel g n) x).symm_map_nhds_eq (mem_chart_source _ x)]
    infer_instance⟩
  set cb := chartAt (BaseModel g n) b with hcb
  have hbs : b ∈ cb.source := mem_chart_source _ b
  have hcb1 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb cb.source :=
    contMDiffOn_chart
  have hcb2 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm cb.target :=
    contMDiffOn_chart_symm
  have hcbm := gl_md cb hcb1 hcb2
  have hmP := fun i => gl_md _ (D.holo i) (D.holo_symm i)
  have hmN := fun j => gl_md _ (D.node j).holo (D.node j).holo_symm
  have hmB := fun j => gl_md _ (D.node j).holo_β (D.node j).holo_β_symm
  have hbβ : ∀ j, b ∈ (D.node j).β.source := fun j => (D.node j).subset_source D.mem
  have hM1 : (1 : ℝ) ≤ M := by
    rcases (h 0).2.2 with ⟨i, z, hz, hn, h1⟩ | ⟨j, z, hz, hx, hy, _, h1⟩
    · exact h1 ▸ (h 0).2.1.1 i z hz (hn.trans one_le_two)
    · exact h1 ▸ (h 0).2.1.2 j z hz hx hy
  have hM : 0 ≤ M := le_trans zero_le_one hM1
  -- points of the charts over `a k`
  have hppt : ∀ k i (w : ℂ), w ∈ ball (0 : ℂ) 3 →
      (D.chart i).symm (cb (a k), w) ∈ (D.chart i).source ∧
        D.chart i ((D.chart i).symm (cb (a k), w)) = (cb (a k), w) ∧
        F.F.proj ((D.chart i).symm (cb (a k), w)) = a k := by
    intro k i w hw
    have ht := D.mem_target i (a k) (haU k) w hw
    have hs := (D.chart i).map_target ht
    have hx := (D.chart i).right_inv ht
    refine ⟨hs, hx, ?_⟩
    obtain ⟨h1, h2⟩ := D.base i _ hs
    rw [hx] at h2
    exact cb.injOn h1 (D.subset_source (haU k)) h2.symm
  have hpsymm : ∀ i (p : F.T), p ∈ (D.chart i).source →
      (D.chart i).symm (cb (F.F.proj p), (D.chart i p).2) = p := by
    intro i p hp
    have : (cb (F.F.proj p), (D.chart i p).2) = D.chart i p := Prod.ext (D.base i p hp).2.symm rfl
    rw [this]
    exact (D.chart i).left_inv hp
  have hnpt : ∀ k j (q : ℂ × ℂ × (Fin (D.node j).k → ℂ)), ‖q.1‖ < 3 → ‖q.2.1‖ < 3 →
      q.2.2 = ((D.node j).β (a k)).2 → q.1 * q.2.1 = ((D.node j).β (a k)).1 →
      (D.node j).a.symm q ∈ (D.node j).a.source ∧ (D.node j).a ((D.node j).a.symm q) = q ∧
        F.F.proj ((D.node j).a.symm q) = a k := by
    intro k j q h1 h2 h3 h4
    have h5 : ‖q.2.2‖ < 3 := by
      rw [h3]
      exact ((D.node j).base_small _ (haU k)).2.trans (by norm_num)
    have ht := (D.node j).mem_target q h1 h2 h5
    have hs := (D.node j).a.map_target ht
    have hx := (D.node j).a.right_inv ht
    refine ⟨hs, hx, ?_⟩
    obtain ⟨h6, h7⟩ := (D.node j).base _ hs
    rw [hx, h4, h3] at h7
    exact (D.node j).β.injOn h6 ((D.node j).subset_source (haU k)) h7
  -- bounds
  have hbP : ∀ k i (p : F.T), F.F.proj p = a k → p ∈ (D.chart i).source →
      ‖(D.chart i p).2‖ ≤ 2 → ‖gl_Xi (D.chart i) (a k) (ξ k) p‖ ≤ M := by
    intro k i p hp hs hn
    have hν := gl_nu_inv (a k) p hp
    have h1 := (h k).2.1.1 i (gl_inv (a k) p) (by rw [hν]; exact hs) (by rw [hν]; exact hn)
    have h2 := gl_Xi_nu (D.chart i) (h k).1 (gl_inv (a k) p)
    rw [hν] at h2
    rw [h2]
    unfold NodeCover.coeff at h1
    rw [hν] at h1
    exact h1
  have hbN : ∀ k j (p : F.T), F.F.proj p = a k → p ∈ (D.node j).a.source →
      ‖((D.node j).a p).1‖ ≤ 2 → ‖((D.node j).a p).2.1‖ ≤ 2 →
      ‖gl_Xi (D.node j).a (a k) (ξ k) p‖ ≤ M := by
    intro k j p hp hs hx hy
    have hν := gl_nu_inv (a k) p hp
    have h1 := (h k).2.1.2 j (gl_inv (a k) p) (by rw [hν]; exact hs) (by rw [hν]; exact hx)
      (by rw [hν]; exact hy)
    have h2 := gl_Xi_nu (D.node j).a (h k).1 (gl_inv (a k) p)
    rw [hν] at h2
    rw [h2]
    unfold NodeCover.ncoeff at h1
    rw [hν] at h1
    exact h1
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ∀ j : D.κ, ℕ → ℂ × (Fin (D.node j).k → ℂ), ∀ j k, Bd j k =
      (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
        𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β (a k) (v k)) :=
    ⟨fun j k => mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β
      (a k) (v k), fun _ _ => rfl⟩
  have hBle : ∀ j k, ‖Bd j k‖ ≤ 2 * M := by
    intro j k
    obtain ⟨t, ht⟩ : ∃ t, t = ((D.node j).β (a k)).1 := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = ((D.node j).β (a k)).2 := ⟨_, rfl⟩
    have htn : ‖t‖ < 1 := ht ▸ ((D.node j).base_small _ (haU k)).1
    obtain ⟨h1, h2, h3⟩ := hnpt k j (1, t, s) (by norm_num) (htn.trans (by norm_num)) hs
      (by rw [← ht]; exact one_mul t)
    have hb := hbN k j _ h3 h1 (by rw [h2]; norm_num)
      (by rw [h2]; exact htn.le.trans one_le_two)
    have hr := gl_rel (D.node j) (h k).1 h1 h3
    rw [h2] at hr
    have hr' : Bd j k = _ := (hBd j k).trans hr
    rw [hr']
    obtain ⟨X, hX⟩ : ∃ X, X = gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm (1, t, s)) :=
      ⟨_, rfl⟩
    rw [← hX] at hb ⊢
    have e1 : ‖X.1‖ ≤ M := (norm_fst_le X).trans hb
    have e2 : ‖X.2.1‖ ≤ M := (norm_fst_le X.2).trans ((norm_snd_le X).trans hb)
    have e3 : ‖X.2.2‖ ≤ M := (norm_snd_le X.2).trans ((norm_snd_le X).trans hb)
    rw [Prod.norm_def]
    refine max_le ?_ (e3.trans (by linarith))
    show ‖t * X.1 + 1 * X.2.1‖ ≤ 2 * M
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, one_mul]
    have := mul_le_mul htn.le e1 (norm_nonneg _) zero_le_one
    linarith
  have hfst : ∀ k i (p : F.T), F.F.proj p = a k → p ∈ (D.chart i).source →
      (gl_Xi (D.chart i) (a k) (ξ k) p).1 = (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (a k) (v k)) := by
    intro k i p hp hs
    have h1 : (fun y => (D.chart i y).1) =ᶠ[𝓝 p] (fun y => cb (F.F.proj y)) := by
      filter_upwards [(D.chart i).open_source.mem_nhds hs] with y hy
      exact (D.base i y hy).2
    have hΦ := (hmP i).mdifferentiableAt hs
    have he : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (F.F.proj p) :=
      hcbm.mdifferentiableAt (D.base i p hs).1
    have hpd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p :=
      (F.hol p).mdifferentiableAt le_top
    have A := ((ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ).hasMFDerivAt.comp p
      hΦ.hasMFDerivAt).mfderiv
    have B := (he.hasMFDerivAt.comp p hpd.hasMFDerivAt).mfderiv
    have C := h1.mfderiv_eq (I := 𝓘(ℂ, TotalModel g n)) (I' := 𝓘(ℂ, BaseModel g n))
    have E := congrArg (fun L => L (ξ k (gl_inv (a k) p))) (A.symm.trans (C.trans B))
    have hv : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p
        (ξ k (gl_inv (a k) p)) : BaseModel g n) = v k := by
      have h2 := (h k).1.proj (gl_inv (a k) p)
      rw [gl_nu_inv (a k) p hp] at h2
      exact h2
    refine E.trans ?_
    refine (congrArg (fun t : BaseModel g n => (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (F.F.proj p) t)) hv).trans ?_
    exact congrArg (fun x => (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb x (v k))) hp
  -- the limit base vector
  have hbase : ∃ (w : BaseModel g n) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto
      (fun k => (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (a (φ k)) (v (φ k)))) atTop
      (𝓝 (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb b w)) := by
    obtain ⟨z0⟩ : Nonempty (F.geom.norm b).surface.carrier := (F.geom.norm b).surface.nonempty
    have hp0 : F.F.proj ((F.geom.norm b).ν z0).val = b := ((F.geom.norm b).ν z0).2
    rcases D.cover ((F.geom.norm b).ν z0).val (by rw [hp0]; exact D.mem) with
      ⟨i, _, _⟩ | ⟨j, _, _, _⟩
    · have hb : ∀ k, (show BaseModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (a k) (v k)) ∈
          closedBall (0 : BaseModel g n) M := by
        intro k
        obtain ⟨h1, h2, h3⟩ := hppt k i 0 (mem_ball_self three_pos)
        rw [mem_closedBall_zero_iff, ← hfst k i _ h3 h1]
        exact (norm_fst_le _).trans (hbP k i _ h3 h1 (by rw [h2]; simp))
      obtain ⟨c, _, φ, hφ, hc⟩ := (isCompact_closedBall (0 : BaseModel g n) M).tendsto_subseq hb
      refine ⟨mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm (cb b) c, φ, hφ, ?_⟩
      have e : (show BaseModel g n from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb b
          (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm (cb b) c)) = c :=
        gl_d_dsymm cb hcbm hbs c
      rw [e]
      exact hc
    · have hb : ∀ k, Bd j k ∈ closedBall (0 : ℂ × (Fin (D.node j).k → ℂ)) (2 * M) :=
        fun k => mem_closedBall_zero_iff.2 (hBle j k)
      obtain ⟨c, _, φ, hφ, hc⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
      obtain ⟨w, hw⟩ : ∃ w : BaseModel g n, w = mfderiv 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ))
          𝓘(ℂ, BaseModel g n) (D.node j).β.symm ((D.node j).β b) c := ⟨_, rfl⟩
      refine ⟨w, φ, hφ, ?_⟩
      refine gl_tendsto (D.node j).β (D.node j).holo_β (D.node j).holo_β_symm cb cb.open_source
        hcb1 (fun k => a (φ k)) (fun k => v (φ k)) b w hbs (hbβ j)
        (hlim.comp hφ.tendsto_atTop) ?_
      have e : (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
          𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w) = c := by
        rw [hw]
        exact gl_d_dsymm (D.node j).β (hmB j) (hbβ j) c
      refine Tendsto.congr (fun k => hBd j (φ k)) ?_
      exact Eq.subst (motive := fun x => Tendsto (fun k => Bd j (φ k)) atTop (𝓝 x)) e.symm hc
  obtain ⟨w, φ0, hφ0, hu0⟩ := hbase
  -- product charts
  have hdiff : ∀ k i, DifferentiableOn ℂ (fun w' : ℂ =>
      gl_Xi (D.chart i) (a k) (ξ k) ((D.chart i).symm (cb (a k), w'))) (ball 0 3) := by
    intro k i w0 hw0
    refine DifferentiableAt.differentiableWithinAt ?_
    refine gl_Xi_diff (a k) (h k).1 (D.chart i) (D.holo i) (D.holo_symm i)
      (ContinuousLinearMap.snd ℂ (BaseModel g n) ℂ) (fun w' => (cb (a k), w')) w0
      ((differentiableAt_const _).prod differentiableAt_id) ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds hw0] with x hx
      exact ⟨D.mem_target i (a k) (haU k) x hx, (hppt k i x hx).2.2, rfl⟩
    · obtain ⟨h1, _, _⟩ := hppt k i w0 hw0
      filter_upwards [(D.chart i).open_source.mem_nhds h1] with q hq hqa
      refine Prod.ext ?_ rfl
      show (D.chart i q).1 = cb (a k)
      rw [(D.base i q hq).2, hqa]
  have hbd : ∀ k i (w' : ℂ), ‖w'‖ ≤ 2 →
      ‖gl_Xi (D.chart i) (a k) (ξ k) ((D.chart i).symm (cb (a k), w'))‖ ≤ M := by
    intro k i w' hw
    obtain ⟨h1, h2, h3⟩ := hppt k i w' (mem_ball_zero_iff.2 (lt_of_le_of_lt hw (by norm_num)))
    exact hbP k i _ h3 h1 (by rw [h2]; exact hw)
  obtain ⟨φ1, Gt, hφ1, hGd, hGc, hGu⟩ := gl_montel
    (fun k i (w' : ℂ) => gl_Xi (D.chart i) (a (φ0 k)) (ξ (φ0 k))
      ((D.chart i).symm (cb (a (φ0 k)), w')))
    (fun k i => hdiff (φ0 k) i) M hM (fun k i w' hw => hbd (φ0 k) i w' hw)
  obtain ⟨σ1, hσ1⟩ : ∃ s : ℕ → ℕ, s = φ0 ∘ φ1 := ⟨_, rfl⟩
  have hσ1m : StrictMono σ1 := hσ1 ▸ hφ0.comp hφ1
  have hu1 : Tendsto (fun k => (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (a (σ1 k)) (v (σ1 k)))) atTop
      (𝓝 (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb b w)) := by
    subst hσ1
    exact hu0.comp hφ1.tendsto_atTop
  -- node charts
  have hβ0 : ∀ j, Tendsto (fun k => (D.node j).β (a k)) atTop (𝓝 0) := by
    intro j
    have := ((D.node j).β.continuousAt (hbβ j)).tendsto.comp hlim
    rwa [(D.node j).mem_b] at this
  have hBt : ∀ j, Tendsto (fun k => Bd j (σ1 k)) atTop (𝓝 (show ℂ × (Fin (D.node j).k → ℂ) from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w)) := by
    intro j
    have := gl_tendsto cb hcb1 hcb2 (D.node j).β (D.node j).β.open_source (D.node j).holo_β
      (fun k => a (σ1 k)) (fun k => v (σ1 k)) b w (hbβ j) hbs (hlim.comp hσ1m.tendsto_atTop) hu1
    exact this.congr fun k => (hBd j (σ1 k)).symm
  obtain ⟨α, hα⟩ : ∃ α : ∀ j : D.κ, ℕ → ℂ → ℂ, ∀ j k x, α j k x =
      (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm
        (x, ((D.node j).β (a k)).1 / x, ((D.node j).β (a k)).2))).1 :=
    ⟨fun j k x => (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm
        (x, ((D.node j).β (a k)).1 / x, ((D.node j).β (a k)).2))).1, fun _ _ _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ∀ j : D.κ, ℕ → ℂ → ℂ, ∀ j k y, γ j k y =
      (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm
        (((D.node j).β (a k)).1 / y, y, ((D.node j).β (a k)).2))).2.1 :=
    ⟨fun j k y => (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm
        (((D.node j).β (a k)).1 / y, y, ((D.node j).β (a k)).2))).2.1, fun _ _ _ => rfl⟩
  have hsn : ∀ j k, ‖((D.node j).β (a k)).2‖ < 3 := fun j k =>
    ((D.node j).base_small _ (haU k)).2.trans (by norm_num)
  have hann : ∀ k j (x : ℂ), ‖((D.node j).β (a k)).1‖ / 2 < ‖x‖ → ‖x‖ < 2 →
      x ≠ 0 ∧ ‖((D.node j).β (a k)).1 / x‖ < 2 ∧
        x * (((D.node j).β (a k)).1 / x) = ((D.node j).β (a k)).1 := by
    intro k j x h1 h2
    have hx : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h1
    have hx0 : x ≠ 0 := norm_pos_iff.1 hx
    refine ⟨hx0, ?_, mul_div_cancel₀ _ hx0⟩
    rw [norm_div, div_lt_iff₀ hx]
    linarith
  have hαd : ∀ j k (x0 : ℂ), x0 ≠ 0 → ‖x0‖ < 3 → ‖((D.node j).β (a k)).1 / x0‖ < 3 →
      DifferentiableAt ℂ (α j k) x0 := by
    intro j k x0 hx0 h1 h2
    obtain ⟨t, ht⟩ : ∃ t, t = ((D.node j).β (a k)).1 := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = ((D.node j).β (a k)).2 := ⟨_, rfl⟩
    rw [← ht] at h2
    have hr : DifferentiableAt ℂ (fun x : ℂ => (x, t / x, s)) x0 :=
      differentiableAt_id.prod (((differentiableAt_const t).div differentiableAt_id hx0).prod
        (differentiableAt_const s))
    have hevx : ∀ᶠ x in 𝓝 x0, x ≠ 0 ∧ ‖x‖ < 3 ∧ ‖t / x‖ < 3 := by
      have e1 : ∀ᶠ x in 𝓝 x0, x ≠ 0 := isOpen_ne.mem_nhds hx0
      have e2 : ∀ᶠ x in 𝓝 x0, ‖x‖ < 3 := continuous_norm.continuousAt.eventually_lt_const h1
      have e3 : ∀ᶠ x in 𝓝 x0, ‖t / x‖ < 3 :=
        ((continuousAt_const.div continuousAt_id hx0).norm).eventually_lt_const h2
      filter_upwards [e1, e2, e3] with x a1 a2 a3 using ⟨a1, a2, a3⟩
    have hpt : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 3 → ‖t / x‖ < 3 →
        (D.node j).a.symm (x, t / x, s) ∈ (D.node j).a.source ∧
          (D.node j).a ((D.node j).a.symm (x, t / x, s)) = (x, t / x, s) ∧
          F.F.proj ((D.node j).a.symm (x, t / x, s)) = a k := fun x a1 a2 a3 =>
      hnpt k j (x, t / x, s) a2 a3 hs (by rw [← ht]; exact mul_div_cancel₀ _ a1)
    have main : DifferentiableAt ℂ (fun x => gl_Xi (D.node j).a (a k) (ξ k)
        ((D.node j).a.symm (x, t / x, s))) x0 := by
      refine gl_Xi_diff (a k) (h k).1 (D.node j).a (D.node j).holo (D.node j).holo_symm
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin (D.node j).k → ℂ))) (fun x => (x, t / x, s)) x0
        hr ?_ ?_
      · filter_upwards [hevx] with x hx
        refine ⟨(D.node j).mem_target _ hx.2.1 hx.2.2 (by
          show ‖s‖ < 3
          rw [hs]; exact hsn j k), (hpt x hx.1 hx.2.1 hx.2.2).2.2, rfl⟩
      · obtain ⟨e1, e2, _⟩ := hpt x0 hx0 h1 h2
        have hne : ∀ᶠ q in 𝓝 ((D.node j).a.symm (x0, t / x0, s)), ((D.node j).a q).1 ≠ 0 := by
          refine ((D.node j).a.continuousAt e1).fst.eventually_ne ?_
          rw [e2]
          exact hx0
        filter_upwards [(D.node j).a.open_source.mem_nhds e1, hne] with q hq hq0 hqa
        have h3 := ((D.node j).base q hq).2
        rw [hqa] at h3
        have h4 : t = ((D.node j).a q).1 * ((D.node j).a q).2.1 := by
          rw [ht, h3]
        have h5 : s = ((D.node j).a q).2.2 := by rw [hs, h3]
        show (D.node j).a q = (((D.node j).a q).1, t / ((D.node j).a q).1, s)
        refine Prod.ext rfl (Prod.ext ?_ h5.symm)
        show ((D.node j).a q).2.1 = t / ((D.node j).a q).1
        rw [h4, mul_div_cancel_left₀ _ hq0]
    have e : α j k = fun x => (gl_Xi (D.node j).a (a k) (ξ k)
        ((D.node j).a.symm (x, t / x, s))).1 := by
      funext x
      rw [hα, ← ht, ← hs]
    rw [e]
    exact main.fst
  have hγd : ∀ j k (y0 : ℂ), y0 ≠ 0 → ‖y0‖ < 3 → ‖((D.node j).β (a k)).1 / y0‖ < 3 →
      DifferentiableAt ℂ (γ j k) y0 := by
    intro j k y0 hy0 h1 h2
    obtain ⟨t, ht⟩ : ∃ t, t = ((D.node j).β (a k)).1 := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = ((D.node j).β (a k)).2 := ⟨_, rfl⟩
    rw [← ht] at h2
    have hr : DifferentiableAt ℂ (fun y : ℂ => (t / y, y, s)) y0 :=
      ((differentiableAt_const t).div differentiableAt_id hy0).prod
        (differentiableAt_id.prod (differentiableAt_const s))
    have hevy : ∀ᶠ y in 𝓝 y0, y ≠ 0 ∧ ‖y‖ < 3 ∧ ‖t / y‖ < 3 := by
      have e1 : ∀ᶠ y in 𝓝 y0, y ≠ 0 := isOpen_ne.mem_nhds hy0
      have e2 : ∀ᶠ y in 𝓝 y0, ‖y‖ < 3 := continuous_norm.continuousAt.eventually_lt_const h1
      have e3 : ∀ᶠ y in 𝓝 y0, ‖t / y‖ < 3 :=
        ((continuousAt_const.div continuousAt_id hy0).norm).eventually_lt_const h2
      filter_upwards [e1, e2, e3] with y a1 a2 a3 using ⟨a1, a2, a3⟩
    have hpt : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 3 → ‖t / y‖ < 3 →
        (D.node j).a.symm (t / y, y, s) ∈ (D.node j).a.source ∧
          (D.node j).a ((D.node j).a.symm (t / y, y, s)) = (t / y, y, s) ∧
          F.F.proj ((D.node j).a.symm (t / y, y, s)) = a k := fun y a1 a2 a3 =>
      hnpt k j (t / y, y, s) a3 a2 hs (by rw [← ht]; exact div_mul_cancel₀ _ a1)
    have main : DifferentiableAt ℂ (fun y => gl_Xi (D.node j).a (a k) (ξ k)
        ((D.node j).a.symm (t / y, y, s))) y0 := by
      refine gl_Xi_diff (a k) (h k).1 (D.node j).a (D.node j).holo (D.node j).holo_symm
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (D.node j).k → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin (D.node j).k → ℂ))))
        (fun y => (t / y, y, s)) y0 hr ?_ ?_
      · filter_upwards [hevy] with y hy
        refine ⟨(D.node j).mem_target _ hy.2.2 hy.2.1 (by
          show ‖s‖ < 3
          rw [hs]; exact hsn j k), (hpt y hy.1 hy.2.1 hy.2.2).2.2, rfl⟩
      · obtain ⟨e1, e2, _⟩ := hpt y0 hy0 h1 h2
        have hne : ∀ᶠ q in 𝓝 ((D.node j).a.symm (t / y0, y0, s)), ((D.node j).a q).2.1 ≠ 0 := by
          refine ((D.node j).a.continuousAt e1).snd.fst.eventually_ne ?_
          rw [e2]
          exact hy0
        filter_upwards [(D.node j).a.open_source.mem_nhds e1, hne] with q hq hq0 hqa
        have h3 := ((D.node j).base q hq).2
        rw [hqa] at h3
        have h4 : t = ((D.node j).a q).1 * ((D.node j).a q).2.1 := by
          rw [ht, h3]
        have h5 : s = ((D.node j).a q).2.2 := by rw [hs, h3]
        show (D.node j).a q = (t / ((D.node j).a q).2.1, ((D.node j).a q).2.1, s)
        refine Prod.ext ?_ (Prod.ext rfl h5.symm)
        show ((D.node j).a q).1 = t / ((D.node j).a q).2.1
        rw [h4, mul_div_cancel_right₀ _ hq0]
    have e : γ j k = fun y => (gl_Xi (D.node j).a (a k) (ξ k)
        ((D.node j).a.symm (t / y, y, s))).2.1 := by
      funext y
      rw [hγ, ← ht, ← hs]
    rw [e]
    exact main.snd.fst
  have hαγM : ∀ j k (x : ℂ), ‖((D.node j).β (a k)).1‖ / 2 < ‖x‖ → ‖x‖ < 2 →
      ‖α j k x‖ ≤ M ∧ ‖γ j k x‖ ≤ M := by
    intro j k x h1 h2
    obtain ⟨hx0, htx, hmul⟩ := hann k j x h1 h2
    constructor
    · obtain ⟨e1, e2, e3⟩ := hnpt k j (x, ((D.node j).β (a k)).1 / x, ((D.node j).β (a k)).2)
        (h2.trans (by norm_num)) (htx.trans (by norm_num)) rfl hmul
      have hb := hbN k j _ e3 e1 (by rw [e2]; exact h2.le) (by rw [e2]; exact htx.le)
      rw [hα]
      exact (norm_fst_le _).trans hb
    · obtain ⟨e1, e2, e3⟩ := hnpt k j (((D.node j).β (a k)).1 / x, x, ((D.node j).β (a k)).2)
        (htx.trans (by norm_num)) (h2.trans (by norm_num)) rfl (by rw [mul_comm]; exact hmul)
      have hb := hbN k j _ e3 e1 (by rw [e2]; exact htx.le) (by rw [e2]; exact h2.le)
      rw [hγ]
      exact ((norm_fst_le _).trans (norm_snd_le _)).trans hb
  have hrel : ∀ j k (x : ℂ), ‖((D.node j).β (a k)).1‖ / 2 < ‖x‖ → ‖x‖ < 2 →
      ((D.node j).β (a k)).1 ≠ 0 →
      α j k x * (((D.node j).β (a k)).1 / x) + x * γ j k (((D.node j).β (a k)).1 / x) =
        (Bd j k).1 := by
    intro j k x h1 h2 ht
    obtain ⟨hx0, htx, hmul⟩ := hann k j x h1 h2
    have hdd : ((D.node j).β (a k)).1 / (((D.node j).β (a k)).1 / x) = x := div_div_cancel₀ ht
    rw [hα, hγ, hdd]
    obtain ⟨e1, e2, e3⟩ := hnpt k j (x, ((D.node j).β (a k)).1 / x, ((D.node j).β (a k)).2)
      (h2.trans (by norm_num)) (htx.trans (by norm_num)) rfl hmul
    have hr := gl_rel (D.node j) (h k).1 e1 e3
    rw [e2] at hr
    have hr' : (Bd j k).1 = _ := congrArg Prod.fst ((hBd j k).trans hr)
    rw [hr']
    dsimp only
    ring
  -- the branches at a nodal fibre
  have hnode0 : ∀ j k, ((D.node j).β (a k)).1 = 0 →
      (Bd j k).1 = 0 ∧ α j k 0 = 0 ∧ γ j k 0 = 0 ∧ ContinuousAt (α j k) 0 ∧
        ContinuousAt (γ j k) 0 := by
    intro j k ht
    obtain ⟨s, hs⟩ : ∃ s, s = ((D.node j).β (a k)).2 := ⟨_, rfl⟩
    have hsmem : ‖s‖ < 3 := hs ▸ hsn j k
    have hx1 : ∀ x : ℂ, ‖x‖ < 1 →
        (D.node j).a.symm (x, 0, s) ∈ (D.node j).a.source ∧
          (D.node j).a ((D.node j).a.symm (x, 0, s)) = (x, 0, s) ∧
          F.F.proj ((D.node j).a.symm (x, 0, s)) = a k := fun x hx =>
      hnpt k j (x, 0, s) (hx.trans (by norm_num)) (by simp) hs (by rw [ht]; simp)
    have hy1 : ∀ y : ℂ, ‖y‖ < 1 →
        (D.node j).a.symm (0, y, s) ∈ (D.node j).a.source ∧
          (D.node j).a ((D.node j).a.symm (0, y, s)) = (0, y, s) ∧
          F.F.proj ((D.node j).a.symm (0, y, s)) = a k := fun y hy =>
      hnpt k j (0, y, s) (by simp) (hy.trans (by norm_num)) hs (by rw [ht]; simp)
    obtain ⟨n1, n2, n3⟩ := hx1 0 (by simp)
    have hτ : (Bd j k).1 = 0 := by
      have hr := gl_rel (D.node j) (h k).1 n1 n3
      rw [n2] at hr
      have hr' : (Bd j k).1 = _ := congrArg Prod.fst ((hBd j k).trans hr)
      rw [hr']
      dsimp only
      ring
    have ht0 := (D.node j).mem_target (0, 0, s) (by simp) (by simp) hsmem
    have hball : ∀ᶠ x : ℂ in 𝓝 0, ‖x‖ < 1 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with x hx using mem_ball_zero_iff.1 hx
    have hcx : Tendsto (fun x : ℂ => (D.node j).a.symm (x, 0, s)) (𝓝 0)
        (𝓝 ((D.node j).a.symm (0, 0, s))) := by
      have hc : Continuous fun x : ℂ => ((x, 0, s) : ℂ × ℂ × (Fin (D.node j).k → ℂ)) :=
        continuous_id.prod_mk continuous_const
      exact ((D.node j).a.continuousAt_symm ht0).tendsto.comp (hc.tendsto 0)
    have hcy : Tendsto (fun y : ℂ => (D.node j).a.symm (0, y, s)) (𝓝 0)
        (𝓝 ((D.node j).a.symm (0, 0, s))) := by
      have hc : Continuous fun y : ℂ => ((0, y, s) : ℂ × ℂ × (Fin (D.node j).k → ℂ)) :=
        continuous_const.prod_mk (continuous_id.prod_mk continuous_const)
      exact ((D.node j).a.continuousAt_symm ht0).tendsto.comp (hc.tendsto 0)
    have hXx := gl_Xi_tendsto (D.node j).a (D.node j).holo (h k).1 _ _ hcx
      (hball.mono fun x hx => (hx1 x hx).2.2) n1
    have hXy := gl_Xi_tendsto (D.node j).a (D.node j).holo (h k).1 _ _ hcy
      (hball.mono fun y hy => (hy1 y hy).2.2) n1
    have hev : ∀ᶠ x : ℂ in 𝓝[≠] 0, ‖x‖ < 1 ∧ x ≠ 0 :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hball) self_mem_nhdsWithin
    have ha0 : (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm (0, 0, s))).1 = 0 := by
      have hz : (fun y : ℂ => (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm (0, y, s))).1)
          =ᶠ[𝓝[≠] 0] fun _ => 0 := by
        filter_upwards [hev] with y hy
        obtain ⟨e1, e2, e3⟩ := hy1 y hy.1
        have hr := gl_rel (D.node j) (h k).1 e1 e3
        rw [e2] at hr
        have hr' : (Bd j k).1 = _ := congrArg Prod.fst ((hBd j k).trans hr)
        rw [hτ] at hr'
        dsimp only at hr'
        rw [zero_mul, add_zero] at hr'
        exact (mul_eq_zero.1 hr'.symm).resolve_left hy.2
      exact tendsto_nhds_unique (hXy.mono_left nhdsWithin_le_nhds).fst_nhds
        (tendsto_const_nhds.congr' hz.symm)
    have hc0 : (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm (0, 0, s))).2.1 = 0 := by
      have hz : (fun x : ℂ => (gl_Xi (D.node j).a (a k) (ξ k) ((D.node j).a.symm (x, 0, s))).2.1)
          =ᶠ[𝓝[≠] 0] fun _ => 0 := by
        filter_upwards [hev] with x hx
        obtain ⟨e1, e2, e3⟩ := hx1 x hx.1
        have hr := gl_rel (D.node j) (h k).1 e1 e3
        rw [e2] at hr
        have hr' : (Bd j k).1 = _ := congrArg Prod.fst ((hBd j k).trans hr)
        rw [hτ] at hr'
        dsimp only at hr'
        rw [zero_mul, zero_add] at hr'
        exact (mul_eq_zero.1 hr'.symm).resolve_left hx.2
      exact tendsto_nhds_unique (hXx.mono_left nhdsWithin_le_nhds).snd_nhds.fst_nhds
        (tendsto_const_nhds.congr' hz.symm)
    have eα : α j k = fun x => (gl_Xi (D.node j).a (a k) (ξ k)
        ((D.node j).a.symm (x, 0, s))).1 := by
      funext x
      rw [hα, ht, zero_div, ← hs]
    have eγ : γ j k = fun y => (gl_Xi (D.node j).a (a k) (ξ k)
        ((D.node j).a.symm (0, y, s))).2.1 := by
      funext y
      rw [hγ, ht, zero_div, ← hs]
    refine ⟨hτ, ?_, ?_, ?_, ?_⟩
    · rw [eα]; exact ha0
    · rw [eγ]; exact hc0
    · rw [eα]; exact hXx.fst_nhds
    · rw [eγ]; exact hXy.snd_nhds.fst_nhds
  have hball2 : ∀ (f : ℂ → ℂ), (∀ x : ℂ, x ≠ 0 → ‖x‖ < 2 → DifferentiableAt ℂ f x) →
      ContinuousAt f 0 → DifferentiableOn ℂ f (ball 0 2) := by
    intro f hf hc
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (c := 0) (ball_mem_nhds (0 : ℂ) two_pos)).1 ⟨fun x hx => ?_, hc⟩
    exact (hf x hx.2 (mem_ball_zero_iff.1 hx.1)).differentiableWithinAt
  -- neck compactness on every node chart
  obtain ⟨P, hPdef⟩ : ∃ P : D.κ → (ℕ → ℕ) → Prop, ∀ j φ, P j φ ↔ ∃ A B : ℂ → ℂ,
      DifferentiableOn ℂ A (ball 0 2) ∧ DifferentiableOn ℂ B (ball 0 2) ∧ A 0 = 0 ∧ B 0 = 0 ∧
      TendstoLocallyUniformlyOn (fun k => α j (σ1 (φ k))) A atTop (ball 0 2 \ {0}) ∧
      TendstoLocallyUniformlyOn (fun k => γ j (σ1 (φ k))) B atTop (ball 0 2 \ {0}) ∧
      (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
        𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).1 = 0 := ⟨_, fun _ _ => Iff.rfl⟩
  have hex : ∀ j φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P j (φ ∘ ψ) := by
    intro j φ hφ
    have hs : StrictMono fun k => σ1 (φ k) := hσ1m.comp hφ
    obtain ⟨hτ0, ψ, hψ, A, B, hA, hB, hA0, hB0, hAu, hBu⟩ :=
      neck_limit 2 1 M (2 * M) two_pos one_pos one_lt_two
        (fun k => ((D.node j).β (a (σ1 (φ k)))).1) (fun k => (Bd j (σ1 (φ k))).1) _
        ((hβ0 j).comp hs.tendsto_atTop).fst_nhds ((hBt j).comp hφ.tendsto_atTop).fst_nhds
        (fun k => α j (σ1 (φ k))) (fun k => γ j (σ1 (φ k)))
        (fun k x hx => by
          obtain ⟨hx0, htx, _⟩ := hann _ j x hx.1 hx.2
          exact (hαd j _ x hx0 (hx.2.trans (by norm_num))
            (htx.trans (by norm_num))).differentiableWithinAt)
        (fun k x hx => by
          obtain ⟨hx0, htx, _⟩ := hann _ j x hx.1 hx.2
          exact (hγd j _ x hx0 (hx.2.trans (by norm_num))
            (htx.trans (by norm_num))).differentiableWithinAt)
        (fun k x h1 h2 _ => (hαγM j _ x h1 h2).1)
        (fun k x h1 h2 _ => (hαγM j _ x h1 h2).2)
        (fun k x h1 h2 ht => hrel j _ x h1 h2 ht)
        (fun k => (norm_fst_le _).trans (hBle j _))
        (fun k ht => by
          obtain ⟨hτ, ha0, hg0, hac, hgc⟩ := hnode0 j (σ1 (φ k)) ht
          refine ⟨hball2 _ (fun x hx0 hx => ?_) hac, ha0, hball2 _ (fun x hx0 hx => ?_) hgc,
            hg0, hτ⟩
          · refine hαd j _ x hx0 (hx.trans (by norm_num)) ?_
            have ht' : ((D.node j).β (a (σ1 (φ k)))).1 = 0 := ht
            rw [ht']
            simp
          · refine hγd j _ x hx0 (hx.trans (by norm_num)) ?_
            have ht' : ((D.node j).β (a (σ1 (φ k)))).1 = 0 := ht
            rw [ht']
            simp)
    exact ⟨ψ, hψ, (hPdef j _).2 ⟨A, B, hA, hB, hA0, hB0, hAu, hBu, hτ0⟩⟩
  have hst : ∀ j φ ψ, StrictMono ψ → P j φ → P j (φ ∘ ψ) := by
    intro j φ ψ hψ hP
    obtain ⟨A, B, hA, hB, hA0, hB0, hAu, hBu, hτ0⟩ := (hPdef j φ).1 hP
    refine (hPdef j _).2 ⟨A, B, hA, hB, hA0, hB0, ?_, ?_, hτ0⟩
    · intro u hu x hx
      obtain ⟨t, ht, h1⟩ := hAu u hu x hx
      exact ⟨t, ht, hψ.tendsto_atTop.eventually h1⟩
    · intro u hu x hx
      obtain ⟨t, ht, h1⟩ := hBu u hu x hx
      exact ⟨t, ht, hψ.tendsto_atTop.eventually h1⟩
  obtain ⟨ρ, hρ, hPρ⟩ := gl_common P hex hst
  have hPρ' := fun j => (hPdef j ρ).1 (hPρ j)
  choose A Bf hAd hBfd hA0 hB0 hAu hBu hτ0 using hPρ'
  obtain ⟨σ, hσ⟩ : ∃ s : ℕ → ℕ, s = σ1 ∘ ρ := ⟨_, rfl⟩
  have hσt : Tendsto σ atTop atTop := hσ ▸ (hσ1m.comp hρ).tendsto_atTop
  have hu : Tendsto (fun k => (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (a (σ k)) (v (σ k)))) atTop
      (𝓝 (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb b w)) := by
    subst hσ
    exact hu1.comp hρ.tendsto_atTop
  have hBσ : ∀ j, Tendsto (fun k => Bd j (σ k)) atTop (𝓝 (show ℂ × (Fin (D.node j).k → ℂ) from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w)) := by
    intro j
    subst hσ
    exact (hBt j).comp hρ.tendsto_atTop
  have hGU : ∀ i, TendstoUniformlyOn (fun k (w' : ℂ) => gl_Xi (D.chart i) (a (σ k)) (ξ (σ k))
      ((D.chart i).symm (cb (a (σ k)), w'))) (Gt i) atTop (closedBall 0 (3 / 2)) := by
    intro i
    subst hσ hσ1
    intro u hu'
    exact hρ.tendsto_atTop.eventually (hGu i u hu')
  have hAU : ∀ j, TendstoLocallyUniformlyOn (fun k => α j (σ k)) (A j) atTop
      (ball 0 2 \ {0}) := by
    intro j
    subst hσ
    exact hAu j
  have hBU : ∀ j, TendstoLocallyUniformlyOn (fun k => γ j (σ k)) (Bf j) atTop
      (ball 0 2 \ {0}) := by
    intro j
    subst hσ
    exact hBu j
  -- limits in the charts
  have hQP : ∀ (τ : ℕ → ℕ), Tendsto τ atTop atTop → ∀ i (p : F.T), F.F.proj p = b →
      p ∈ (D.chart i).source → ‖(D.chart i p).2‖ < 3 / 2 → ∀ x : ℕ → F.T,
      Tendsto x atTop (𝓝 p) → (∀ᶠ k in atTop, F.F.proj (x k) = a (σ (τ k))) →
      Tendsto (fun k => gl_Xi (D.chart i) (a (σ (τ k))) (ξ (σ (τ k))) (x k)) atTop
        (𝓝 (Gt i (D.chart i p).2)) := by
    intro τ hτ i p _ hps hpn x hx hxf
    have hw : Tendsto (fun k => (D.chart i (x k)).2) atTop (𝓝 (D.chart i p).2) :=
      (((D.chart i).continuousAt hps).tendsto.comp hx).snd_nhds
    have hu' : TendstoUniformlyOn (fun k (w' : ℂ) => gl_Xi (D.chart i) (a (σ (τ k)))
        (ξ (σ (τ k))) ((D.chart i).symm (cb (a (σ (τ k))), w'))) (Gt i) atTop
        (closedBall 0 (3 / 2)) := fun u hu'' => hτ.eventually (hGU i u hu'')
    have h1 := hu'.tendsto_comp (g := fun k => (D.chart i (x k)).2)
      ((hGc i) _ (mem_closedBall_zero_iff.2 hpn.le))
      (tendsto_nhdsWithin_iff.2
        ⟨hw, hw.eventually (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hpn))⟩)
    refine h1.congr' ?_
    filter_upwards [hxf, hx.eventually ((D.chart i).open_source.mem_nhds hps)] with k h2 h3
    have e : (D.chart i).symm (cb (a (σ (τ k))), (D.chart i (x k)).2) = x k := by
      rw [← h2]
      exact hpsymm i (x k) h3
    exact congrArg (gl_Xi (D.chart i) (a (σ (τ k))) (ξ (σ (τ k)))) e
  have hQN : ∀ (τ : ℕ → ℕ), Tendsto τ atTop atTop → ∀ j (p : F.T), F.F.proj p = b →
      p ∈ (D.node j).a.source → (((D.node j).a p).1 ≠ 0 ∨ ((D.node j).a p).2.1 ≠ 0) →
      ‖((D.node j).a p).1‖ < 2 → ‖((D.node j).a p).2.1‖ < 2 → ∀ x : ℕ → F.T,
      Tendsto x atTop (𝓝 p) → (∀ᶠ k in atTop, F.F.proj (x k) = a (σ (τ k))) →
      Tendsto (fun k => gl_Xi (D.node j).a (a (σ (τ k))) (ξ (σ (τ k))) (x k)) atTop
        (𝓝 (A j ((D.node j).a p).1, Bf j ((D.node j).a p).2.1,
          (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
            𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2)) := by
    intro τ hτ j p hpb hps hXY hXn hYn x hx hxf
    have hp0 := ((D.node j).base p hps).2
    rw [hpb, (D.node j).mem_b] at hp0
    have hmul0 : ((D.node j).a p).1 * ((D.node j).a p).2.1 = 0 := (congrArg Prod.fst hp0).symm
    have hc : Tendsto (fun k => (D.node j).a (x k)) atTop (𝓝 ((D.node j).a p)) :=
      ((D.node j).a.continuousAt hps).tendsto.comp hx
    have hBk := (hBσ j).comp hτ
    have hev : ∀ᶠ k in atTop, x k ∈ (D.node j).a.source ∧ F.F.proj (x k) = a (σ (τ k)) :=
      (hx.eventually ((D.node j).a.open_source.mem_nhds hps)).and hxf
    obtain ⟨X, hX⟩ : ∃ X : ℕ → ℂ × ℂ × (Fin (D.node j).k → ℂ), ∀ k,
        X k = gl_Xi (D.node j).a (a (σ (τ k))) (ξ (σ (τ k))) (x k) := ⟨_, fun _ => rfl⟩
    have hrelk : ∀ᶠ k in atTop, Bd j (σ (τ k)) =
        (((D.node j).a (x k)).2.1 * (X k).1 + ((D.node j).a (x k)).1 * (X k).2.1, (X k).2.2) := by
      filter_upwards [hev] with k hk
      have hr := gl_rel (D.node j) (h (σ (τ k))).1 hk.1 hk.2
      rw [← hX k] at hr
      exact (hBd j (σ (τ k))).trans hr
    have hfib : ∀ᶠ k in atTop, x k = (D.node j).a.symm ((D.node j).a (x k)) ∧
        ((D.node j).a (x k)).1 * ((D.node j).a (x k)).2.1 = ((D.node j).β (a (σ (τ k)))).1 ∧
        ((D.node j).a (x k)).2.2 = ((D.node j).β (a (σ (τ k)))).2 := by
      filter_upwards [hev] with k hk
      have h1 := ((D.node j).base _ hk.1).2
      rw [hk.2] at h1
      exact ⟨((D.node j).a.left_inv hk.1).symm, (congrArg Prod.fst h1).symm,
        (congrArg Prod.snd h1).symm⟩
    have h3 : Tendsto (fun k => (X k).2.2) atTop (𝓝 (show ℂ × (Fin (D.node j).k → ℂ) from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2) :=
      hBk.snd_nhds.congr' (hrelk.mono fun k hk => by
        show (Bd j (σ (τ k))).2 = (X k).2.2
        rw [hk])
    have h12 : Tendsto (fun k => (X k).1) atTop (𝓝 (A j ((D.node j).a p).1)) ∧
        Tendsto (fun k => (X k).2.1) atTop (𝓝 (Bf j ((D.node j).a p).2.1)) := by
      rcases hXY with hX0 | hY0
      · have hY : ((D.node j).a p).2.1 = 0 := (mul_eq_zero.1 hmul0).resolve_left hX0
        have hmem : ((D.node j).a p).1 ∈ ball (0 : ℂ) 2 \ {0} :=
          ⟨mem_ball_zero_iff.2 hXn, hX0⟩
        have hu' : TendstoLocallyUniformlyOn (fun k => α j (σ (τ k))) (A j) atTop
            (ball 0 2 \ {0}) := fun u hu'' y hy => by
          obtain ⟨t, ht, h1⟩ := hAU j u hu'' y hy
          exact ⟨t, ht, hτ.eventually h1⟩
        have h1 := hu'.tendsto_comp (g := fun k => ((D.node j).a (x k)).1)
          (((hAd j).continuousOn.mono diff_subset) _ hmem) hmem
          (tendsto_nhdsWithin_iff.2 ⟨hc.fst_nhds, hc.fst_nhds.eventually
            ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hmem)⟩)
        have hne : ∀ᶠ k in atTop, ((D.node j).a (x k)).1 ≠ 0 := hc.fst_nhds.eventually_ne hX0
        have hA1 : Tendsto (fun k => (X k).1) atTop (𝓝 (A j ((D.node j).a p).1)) := by
          refine h1.congr' ?_
          filter_upwards [hfib, hne] with k hk hk0
          have e : (D.node j).a.symm (((D.node j).a (x k)).1,
              ((D.node j).β (a (σ (τ k)))).1 / ((D.node j).a (x k)).1,
              ((D.node j).β (a (σ (τ k)))).2) = x k := by
            conv_rhs => rw [hk.1]
            refine congrArg _ (Prod.ext rfl (Prod.ext ?_ hk.2.2.symm))
            show ((D.node j).β (a (σ (τ k)))).1 / ((D.node j).a (x k)).1 =
              ((D.node j).a (x k)).2.1
            rw [← hk.2.1, mul_div_cancel_left₀ _ hk0]
          rw [hα, hX k]
          exact congrArg (fun q => (gl_Xi (D.node j).a (a (σ (τ k))) (ξ (σ (τ k))) q).1) e
        refine ⟨hA1, ?_⟩
        have h4 := (hBk.fst_nhds.sub (hc.snd_nhds.fst_nhds.mul hA1)).div hc.fst_nhds hX0
        rw [hτ0 j, hY, zero_mul, sub_zero, zero_div] at h4
        rw [hY, hB0 j]
        refine h4.congr' ?_
        filter_upwards [hrelk, hne] with k hk hk0
        have hk1 : (Bd j (σ (τ k))).1 =
            ((D.node j).a (x k)).2.1 * (X k).1 + ((D.node j).a (x k)).1 * (X k).2.1 :=
          congrArg Prod.fst hk
        show ((Bd j (σ (τ k))).1 - ((D.node j).a (x k)).2.1 * (X k).1) / ((D.node j).a (x k)).1 =
          (X k).2.1
        rw [hk1, add_sub_cancel_left, mul_div_cancel_left₀ _ hk0]
      · have hX0 : ((D.node j).a p).1 = 0 := (mul_eq_zero.1 hmul0).resolve_right hY0
        have hmem : ((D.node j).a p).2.1 ∈ ball (0 : ℂ) 2 \ {0} :=
          ⟨mem_ball_zero_iff.2 hYn, hY0⟩
        have hu' : TendstoLocallyUniformlyOn (fun k => γ j (σ (τ k))) (Bf j) atTop
            (ball 0 2 \ {0}) := fun u hu'' y hy => by
          obtain ⟨t, ht, h1⟩ := hBU j u hu'' y hy
          exact ⟨t, ht, hτ.eventually h1⟩
        have h1 := hu'.tendsto_comp (g := fun k => ((D.node j).a (x k)).2.1)
          (((hBfd j).continuousOn.mono diff_subset) _ hmem) hmem
          (tendsto_nhdsWithin_iff.2 ⟨hc.snd_nhds.fst_nhds, hc.snd_nhds.fst_nhds.eventually
            ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hmem)⟩)
        have hne : ∀ᶠ k in atTop, ((D.node j).a (x k)).2.1 ≠ 0 :=
          hc.snd_nhds.fst_nhds.eventually_ne hY0
        have hB1 : Tendsto (fun k => (X k).2.1) atTop (𝓝 (Bf j ((D.node j).a p).2.1)) := by
          refine h1.congr' ?_
          filter_upwards [hfib, hne] with k hk hk0
          have e : (D.node j).a.symm
              (((D.node j).β (a (σ (τ k)))).1 / ((D.node j).a (x k)).2.1,
              ((D.node j).a (x k)).2.1, ((D.node j).β (a (σ (τ k)))).2) = x k := by
            conv_rhs => rw [hk.1]
            refine congrArg _ (Prod.ext ?_ (Prod.ext rfl hk.2.2.symm))
            show ((D.node j).β (a (σ (τ k)))).1 / ((D.node j).a (x k)).2.1 =
              ((D.node j).a (x k)).1
            rw [← hk.2.1, mul_div_cancel_right₀ _ hk0]
          rw [hγ, hX k]
          exact congrArg (fun q => (gl_Xi (D.node j).a (a (σ (τ k))) (ξ (σ (τ k))) q).2.1) e
        refine ⟨?_, hB1⟩
        have h4 := (hBk.fst_nhds.sub (hc.fst_nhds.mul hB1)).div hc.snd_nhds.fst_nhds hY0
        rw [hτ0 j, hX0, zero_mul, sub_zero, zero_div] at h4
        rw [hX0, hA0 j]
        refine h4.congr' ?_
        filter_upwards [hrelk, hne] with k hk hk0
        have hk1 : (Bd j (σ (τ k))).1 =
            ((D.node j).a (x k)).2.1 * (X k).1 + ((D.node j).a (x k)).1 * (X k).2.1 :=
          congrArg Prod.fst hk
        show ((Bd j (σ (τ k))).1 - ((D.node j).a (x k)).1 * (X k).2.1) / ((D.node j).a (x k)).2.1 =
          (X k).1
        rw [hk1, add_sub_cancel_right, mul_div_cancel_left₀ _ hk0]
    exact (h12.1.prod_mk_nhds (h12.2.prod_mk_nhds h3)).congr fun k => hX k
  -- regular and nodal points
  have hsmP : ∀ i (p : F.T), p ∈ (D.chart i).source →
      Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) :=
    fun i p hp => gl_sub_prod (D.chart i) (D.holo_symm i) (D.base i) p hp
  have hnsm : ∀ j (p : F.T), p ∈ (D.node j).a.source → ((D.node j).a p).1 = 0 →
      ((D.node j).a p).2.1 = 0 →
      ¬ Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) := by
    intro j p hp hx hy hsm
    obtain ⟨u, hu'⟩ := hsm (mfderiv 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) 𝓘(ℂ, BaseModel g n)
      (D.node j).β.symm ((D.node j).β (F.F.proj p)) ((1, 0) : ℂ × (Fin (D.node j).k → ℂ)))
    have h3 := gl_drel (D.node j) hp u
    have h4 : (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
        𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β (F.F.proj p)
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p u)) = (1, 0) := by
      rw [hu']
      exact gl_d_dsymm (D.node j).β (hmB j) ((D.node j).base p hp).1 _
    have h5 := congrArg Prod.fst (h4.symm.trans h3)
    dsimp only at h5
    rw [hx, hy, zero_mul, zero_mul, add_zero] at h5
    exact one_ne_zero h5
  -- the limit field
  have hVex : ∀ p : F.T, ∃ u : TotalModel g n, F.F.proj p = b →
      (∃ i, p ∈ (D.chart i).source ∧ ‖(D.chart i p).2‖ < 1 ∧
        u = mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm (D.chart i p)
          (Gt i (D.chart i p).2)) ∨
      (∃ j, p ∈ (D.node j).a.source ∧ ‖((D.node j).a p).1‖ < 1 ∧ ‖((D.node j).a p).2.1‖ < 1 ∧
        u = mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ)) 𝓘(ℂ, TotalModel g n) (D.node j).a.symm
          ((D.node j).a p) (A j ((D.node j).a p).1, Bf j ((D.node j).a p).2.1,
            (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
              𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2)) := by
    intro p
    by_cases hp : F.F.proj p = b
    · rcases D.cover p (by rw [hp]; exact D.mem) with ⟨i, hi, hn⟩ | ⟨j, hj, hx, hy⟩
      · exact ⟨_, fun _ => Or.inl ⟨i, hi, hn, rfl⟩⟩
      · exact ⟨_, fun _ => Or.inr ⟨j, hj, hx, hy, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' hp⟩
  choose V hV using hVex
  have hPV : ∀ (τ : ℕ → ℕ), Tendsto τ atTop atTop → ∀ p : F.T, F.F.proj p = b →
      Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) →
      ∀ x : ℕ → F.T, Tendsto x atTop (𝓝 p) → (∀ᶠ k in atTop, F.F.proj (x k) = a (σ (τ k))) →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : PartialHomeomorph F.T E),
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω e e.source →
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω e.symm e.target → p ∈ e.source →
        Tendsto (fun k => gl_Xi e (a (σ (τ k))) (ξ (σ (τ k))) (x k)) atTop
          (𝓝 (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) e p (V p))) := by
    intro τ hτ p hpb hsm x hx hxf E _ _ e he1 he2 hpe
    rcases hV p hpb with ⟨i, hi, hn, hv⟩ | ⟨j, hj, hXn, hYn, hv⟩
    · have h1 := hQP τ hτ i p hpb hi (hn.trans (by norm_num)) x hx hxf
      have h2 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) p (V p) :
          BaseModel g n × ℂ) = Gt i (D.chart i p).2 := by
        rw [hv]
        exact gl_d_dsymm _ (hmP i) hi _
      rw [← h2] at h1
      exact gl_tendsto (D.chart i) (D.holo i) (D.holo_symm i) e e.open_source he1 x
        (fun k => ξ (σ (τ k)) (gl_inv (a (σ (τ k))) (x k))) p (V p) hpe hi hx h1
    · have hXY : ((D.node j).a p).1 ≠ 0 ∨ ((D.node j).a p).2.1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hnsm j p hj hc.1 hc.2 hsm
      have h1 := hQN τ hτ j p hpb hj hXY (hXn.trans one_lt_two) (hYn.trans one_lt_two) x hx hxf
      have h2 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ))
          (D.node j).a p (V p) : ℂ × ℂ × (Fin (D.node j).k → ℂ)) =
          (A j ((D.node j).a p).1, Bf j ((D.node j).a p).2.1,
            (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
              𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2) := by
        rw [hv]
        exact gl_d_dsymm _ (hmN j) hj _
      rw [← h2] at h1
      exact gl_tendsto (D.node j).a (D.node j).holo (D.node j).holo_symm e e.open_source he1 x
        (fun k => ξ (σ (τ k)) (gl_inv (a (σ (τ k))) (x k))) p (V p) hpe hj hx h1
  have haσ : Tendsto (fun k => a (σ k)) atTop (𝓝 b) := hlim.comp hσt
  have hsk : ∀ j, Tendsto (fun k => (D.node j).β (a (σ k))) atTop (𝓝 0) := fun j =>
    (hβ0 j).comp hσt
  have happ : ∀ p : F.T, F.F.proj p = b →
      Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) →
      ∃ x : ℕ → F.T, Tendsto x atTop (𝓝 p) ∧ ∀ᶠ k in atTop, F.F.proj (x k) = a (σ k) := by
    intro p hpb hsm
    rcases D.cover p (by rw [hpb]; exact D.mem) with ⟨i, hi, hn⟩ | ⟨j, hj, hXn, hYn⟩
    · have hw3 : (D.chart i p).2 ∈ ball (0 : ℂ) 3 :=
        mem_ball_zero_iff.2 (hn.trans (by norm_num))
      refine ⟨fun k => (D.chart i).symm (cb (a (σ k)), (D.chart i p).2), ?_,
        Eventually.of_forall fun k => (hppt (σ k) i _ hw3).2.2⟩
      have e : (D.chart i).symm (cb b, (D.chart i p).2) = p := by
        have := hpsymm i p hi
        rwa [hpb] at this
      conv => arg 3; rw [← e]
      have hq : (cb b, (D.chart i p).2) ∈ (D.chart i).target := D.mem_target i b D.mem _ hw3
      exact ((D.chart i).continuousAt_symm hq).tendsto.comp
        (((cb.continuousAt hbs).tendsto.comp haσ).prod_mk_nhds tendsto_const_nhds)
    · have hXY : ((D.node j).a p).1 ≠ 0 ∨ ((D.node j).a p).2.1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hnsm j p hj hc.1 hc.2 hsm
      have hp0 := ((D.node j).base p hj).2
      rw [hpb, (D.node j).mem_b] at hp0
      have hmul0 : ((D.node j).a p).1 * ((D.node j).a p).2.1 = 0 := (congrArg Prod.fst hp0).symm
      have hs0 : ((D.node j).a p).2.2 = 0 := (congrArg Prod.snd hp0).symm
      have htgt : (D.node j).a p ∈ (D.node j).a.target := (D.node j).a.map_source hj
      have hsymm : (D.node j).a.symm ((D.node j).a p) = p := (D.node j).a.left_inv hj
      have htk : Tendsto (fun k => ((D.node j).β (a (σ k))).1) atTop (𝓝 0) := (hsk j).fst_nhds
      have hsk' : Tendsto (fun k => ((D.node j).β (a (σ k))).2) atTop (𝓝 0) := (hsk j).snd_nhds
      rcases hXY with hX0 | hY0
      · have hY : ((D.node j).a p).2.1 = 0 := (mul_eq_zero.1 hmul0).resolve_left hX0
        have hq : Tendsto (fun k => ((D.node j).β (a (σ k))).1 / ((D.node j).a p).1) atTop
            (𝓝 0) := by
          have := htk.div_const ((D.node j).a p).1
          rwa [zero_div] at this
        refine ⟨fun k => (D.node j).a.symm (((D.node j).a p).1,
          ((D.node j).β (a (σ k))).1 / ((D.node j).a p).1, ((D.node j).β (a (σ k))).2), ?_, ?_⟩
        · have hc : Tendsto (fun k => ((((D.node j).a p).1,
              ((D.node j).β (a (σ k))).1 / ((D.node j).a p).1, ((D.node j).β (a (σ k))).2) :
              ℂ × ℂ × (Fin (D.node j).k → ℂ))) atTop (𝓝 ((D.node j).a p)) := by
            have e : (D.node j).a p = (((D.node j).a p).1, 0, 0) :=
              Prod.ext rfl (Prod.ext hY hs0)
            conv => arg 3; rw [e]
            exact tendsto_const_nhds.prod_mk_nhds (hq.prod_mk_nhds hsk')
          have := ((D.node j).a.continuousAt_symm htgt).tendsto.comp hc
          rwa [hsymm] at this
        · have hev : ∀ᶠ k in atTop,
              ‖((D.node j).β (a (σ k))).1 / ((D.node j).a p).1‖ < 3 := by
            have := hq.norm
            rw [norm_zero] at this
            exact this.eventually (gt_mem_nhds three_pos)
          filter_upwards [hev] with k hk
          exact (hnpt (σ k) j (((D.node j).a p).1,
            ((D.node j).β (a (σ k))).1 / ((D.node j).a p).1, ((D.node j).β (a (σ k))).2)
            (hXn.trans (by norm_num)) hk rfl (mul_div_cancel₀ _ hX0)).2.2
      · have hX : ((D.node j).a p).1 = 0 := (mul_eq_zero.1 hmul0).resolve_right hY0
        have hq : Tendsto (fun k => ((D.node j).β (a (σ k))).1 / ((D.node j).a p).2.1) atTop
            (𝓝 0) := by
          have := htk.div_const ((D.node j).a p).2.1
          rwa [zero_div] at this
        refine ⟨fun k => (D.node j).a.symm (((D.node j).β (a (σ k))).1 / ((D.node j).a p).2.1,
          ((D.node j).a p).2.1, ((D.node j).β (a (σ k))).2), ?_, ?_⟩
        · have hc : Tendsto (fun k => ((((D.node j).β (a (σ k))).1 / ((D.node j).a p).2.1,
              ((D.node j).a p).2.1, ((D.node j).β (a (σ k))).2) :
              ℂ × ℂ × (Fin (D.node j).k → ℂ))) atTop (𝓝 ((D.node j).a p)) := by
            have e : (D.node j).a p = (0, ((D.node j).a p).2.1, 0) :=
              Prod.ext hX (Prod.ext rfl hs0)
            conv => arg 3; rw [e]
            exact hq.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds hsk')
          have := ((D.node j).a.continuousAt_symm htgt).tendsto.comp hc
          rwa [hsymm] at this
        · have hev : ∀ᶠ k in atTop,
              ‖((D.node j).β (a (σ k))).1 / ((D.node j).a p).2.1‖ < 3 := by
            have := hq.norm
            rw [norm_zero] at this
            exact this.eventually (gt_mem_nhds three_pos)
          filter_upwards [hev] with k hk
          exact (hnpt (σ k) j (((D.node j).β (a (σ k))).1 / ((D.node j).a p).2.1,
            ((D.node j).a p).2.1, ((D.node j).β (a (σ k))).2)
            hk (hYn.trans (by norm_num)) rfl (div_mul_cancel₀ _ hY0)).2.2
  have hVP : ∀ i (p : F.T), F.F.proj p = b → p ∈ (D.chart i).source →
      ‖(D.chart i p).2‖ < 3 / 2 →
      V p = mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm (D.chart i p)
        (Gt i (D.chart i p).2) := by
    intro i p hpb hs hn
    have hsm := hsmP i p hs
    obtain ⟨x, hx, hxf⟩ := happ p hpb hsm
    have h1 := hPV id tendsto_id p hpb hsm x hx hxf (D.chart i) (D.holo i) (D.holo_symm i) hs
    have h2 := hQP id tendsto_id i p hpb hs hn x hx hxf
    have h3 := tendsto_nhds_unique h1 h2
    rw [← h3]
    exact (gl_dsymm_d _ (hmP i) hs (V p)).symm
  have hVN : ∀ j (p : F.T), F.F.proj p = b → p ∈ (D.node j).a.source →
      (((D.node j).a p).1 ≠ 0 ∨ ((D.node j).a p).2.1 ≠ 0) → ‖((D.node j).a p).1‖ < 2 →
      ‖((D.node j).a p).2.1‖ < 2 →
      V p = mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ)) 𝓘(ℂ, TotalModel g n) (D.node j).a.symm
        ((D.node j).a p) (A j ((D.node j).a p).1, Bf j ((D.node j).a p).2.1,
          (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
            𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2) := by
    intro j p hpb hs hXY hXn hYn
    have hsm := gl_sub_node (D.node j) p hs hXY
    obtain ⟨x, hx, hxf⟩ := happ p hpb hsm
    have h1 := hPV id tendsto_id p hpb hsm x hx hxf (D.node j).a (D.node j).holo
      (D.node j).holo_symm hs
    have h2 := hQN id tendsto_id j p hpb hs hXY hXn hYn x hx hxf
    have h3 := tendsto_nhds_unique h1 h2
    rw [← h3]
    exact (gl_dsymm_d _ (hmN j) hs (V p)).symm
  obtain ⟨η, hη⟩ : ∃ η : LiftVec F b, ∀ z, η z = V ((F.geom.norm b).ν z).val :=
    ⟨fun z => V ((F.geom.norm b).ν z).val, fun _ => rfl⟩
  have hpb : ∀ z, F.F.proj ((F.geom.norm b).ν z).val = b := fun z => ((F.geom.norm b).ν z).2
  have hνh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun z => ((F.geom.norm b).ν z).val) :=
    F.holNorm b
  have hholo : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun z => (⟨((F.geom.norm b).ν z).val, η z⟩ :
        TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) := by
    intro z0
    have hνc : ContinuousAt (fun z => ((F.geom.norm b).ν z).val) z0 := hνh.continuous.continuousAt
    rcases hV _ (hpb z0) with ⟨i, hi, hn, _⟩ | ⟨j, hj, hXn, hYn, hv⟩
    · have hev : ∀ᶠ z in 𝓝 z0, ((F.geom.norm b).ν z).val ∈ (D.chart i).source ∧
          ‖(D.chart i ((F.geom.norm b).ν z).val).2‖ < 3 / 2 := by
        have h1 := hνh.continuous.continuousAt.eventually ((D.chart i).open_source.mem_nhds hi)
        have h2 : ContinuousAt (fun z => ‖(D.chart i ((F.geom.norm b).ν z).val).2‖) z0 :=
          (Filter.Tendsto.comp ((D.chart i).continuousAt hi).tendsto hνc).snd_nhds.norm
        exact h1.and (h2.eventually_lt_const (hn.trans (by norm_num)))
      have hC : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω
          (fun z => Gt i (D.chart i ((F.geom.norm b).ν z).val).2) z0 := by
        refine gl_comp_holo (r := 3 / 2) (hGd i)
          (X := fun z => (D.chart i ((F.geom.norm b).ν z).val).2) ?_ (hn.trans (by norm_num))
        have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω
            (fun z => D.chart i ((F.geom.norm b).ν z).val) z0 :=
          ((D.holo i).contMDiffAt ((D.chart i).open_source.mem_nhds hi)).comp z0 (hνh z0)
        have h2 : ContDiff ℂ ω (fun q : BaseModel g n × ℂ => q.2) := contDiff_snd
        exact h2.contMDiff.contMDiffAt.comp z0 h1
      refine gl_tangent_holo b (D.chart i) (D.holo i) (D.holo_symm i) η _ z0 hC hi ?_
      filter_upwards [hev] with z hz
      rw [hη]
      exact hVP i _ (hpb z) hz.1 hz.2
    · have hx : ContinuousAt (fun z => (D.node j).a ((F.geom.norm b).ν z).val) z0 :=
        Filter.Tendsto.comp ((D.node j).a.continuousAt hj).tendsto hνc
      have hev : ∀ᶠ z in 𝓝 z0, ((F.geom.norm b).ν z).val ∈ (D.node j).a.source ∧
          ‖((D.node j).a ((F.geom.norm b).ν z).val).1‖ < 3 / 2 ∧
          ‖((D.node j).a ((F.geom.norm b).ν z).val).2.1‖ < 3 / 2 := by
        have h1 := hνh.continuous.continuousAt.eventually
          ((D.node j).a.open_source.mem_nhds hj)
        have h2 := hx.fst.norm.eventually_lt_const (hXn.trans (by norm_num : (1 : ℝ) < 3 / 2))
        have h3 := hx.snd.fst.norm.eventually_lt_const
          (hYn.trans (by norm_num : (1 : ℝ) < 3 / 2))
        filter_upwards [h1, h2, h3] with z a1 a2 a3 using ⟨a1, a2, a3⟩
      have hC : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ)) ω
          (fun z => (A j ((D.node j).a ((F.geom.norm b).ν z).val).1,
            Bf j ((D.node j).a ((F.geom.norm b).ν z).val).2.1,
            (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
              𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2)) z0 := by
        have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ)) ω
            (fun z => (D.node j).a ((F.geom.norm b).ν z).val) z0 :=
          ((D.node j).holo.contMDiffAt ((D.node j).a.open_source.mem_nhds hj)).comp z0 (hνh z0)
        have p1 : ContDiff ℂ ω (fun p : ℂ × ℂ × (Fin (D.node j).k → ℂ) => p.1) := contDiff_fst
        have p2 : ContDiff ℂ ω (fun p : ℂ × ℂ × (Fin (D.node j).k → ℂ) => p.2.1) :=
          contDiff_fst.comp contDiff_snd
        have hX : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun z => ((D.node j).a ((F.geom.norm b).ν z).val).1) z0 :=
          p1.contMDiff.contMDiffAt.comp z0 h1
        have hY : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun z => ((D.node j).a ((F.geom.norm b).ν z).val).2.1) z0 :=
          p2.contMDiff.contMDiffAt.comp z0 h1
        exact (gl_comp_holo (r := 2) (hAd j) hX (hXn.trans one_lt_two)).prod_mk_space
          ((gl_comp_holo (r := 2) (hBfd j) hY (hYn.trans one_lt_two)).prod_mk_space
            contMDiffAt_const)
      have hiso : ∀ᶠ z in 𝓝 z0, z = z0 ∨
          (((D.node j).a ((F.geom.norm b).ν z).val).1 ≠ 0 ∨
            ((D.node j).a ((F.geom.norm b).ν z).val).2.1 ≠ 0) := by
        by_cases h0 : ((D.node j).a ((F.geom.norm b).ν z0).val).1 ≠ 0 ∨
            ((D.node j).a ((F.geom.norm b).ν z0).val).2.1 ≠ 0
        · rcases h0 with h0 | h0
          · filter_upwards [hx.fst.eventually_ne h0] with z hz using Or.inr (Or.inl hz)
          · filter_upwards [hx.snd.fst.eventually_ne h0] with z hz using Or.inr (Or.inr hz)
        · rw [not_or, not_not, not_not] at h0
          have h1 := gl_isolated b (D.node j).a (D.node j).holo (D.node j).holo_symm z0 hj
          rw [eventually_nhdsWithin_iff] at h1
          have h2 := hνh.continuous.continuousAt.eventually
            ((D.node j).a.open_source.mem_nhds (x := ((F.geom.norm b).ν z0).val) hj)
          have hS : ∀ z, ((F.geom.norm b).ν z).val ∈ (D.node j).a.source →
              ((D.node j).a ((F.geom.norm b).ν z).val).2.2 = 0 := by
            intro z hz
            have h3 := ((D.node j).base _ hz).2
            rw [hpb, (D.node j).mem_b] at h3
            exact (congrArg Prod.snd h3).symm
          filter_upwards [h1, h2] with z hz hzs
          by_cases hzz : z = z0
          · exact Or.inl hzz
          refine Or.inr ?_
          by_contra hc
          rw [not_or, not_not, not_not] at hc
          apply hz hzz
          exact Prod.ext (hc.1.trans h0.1.symm) (Prod.ext (hc.2.trans h0.2.symm)
            ((hS z hzs).trans (hS z0 hj).symm))
      refine gl_tangent_holo b (D.node j).a (D.node j).holo (D.node j).holo_symm η _ z0 hC hj ?_
      filter_upwards [hev, hiso] with z hz hz'
      rw [hη]
      rcases hz' with hzz | hz'
      · rw [hzz]
        exact hv
      · exact hVN j _ (hpb z) hz.1 hz' (hz.2.1.trans (by norm_num)) (hz.2.2.trans (by norm_num))
  have hproj : ∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
      F.F.proj ((F.geom.norm b).ν z).val (η z)) = w := by
    intro z
    rw [hη]
    obtain ⟨p, hp⟩ : ∃ p, p = ((F.geom.norm b).ν z).val := ⟨_, rfl⟩
    rw [← hp]
    have hpb' : F.F.proj p = b := hp ▸ hpb z
    by_cases hsm : Function.Surjective
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p)
    · obtain ⟨x, hx, hxf⟩ := happ p hpb' hsm
      have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
          (e : PartialHomeomorph F.T E),
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω e e.source →
          ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω e.symm e.target → p ∈ e.source →
          (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
            F.F.proj p (V p)) = w := by
        intro E _ _ e he1 he2 hpe
        have h1 := hPV id tendsto_id p hpb' hsm x hx hxf e he1 he2 hpe
        have hopen : IsOpen (F.F.proj ⁻¹' cb.source) :=
          cb.open_source.preimage F.F.proj_continuous
        have hps : p ∈ F.F.proj ⁻¹' cb.source := by
          show F.F.proj p ∈ cb.source
          rw [hpb']
          exact hbs
        have hfc : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω
            (fun q => cb (F.F.proj q)) (F.F.proj ⁻¹' cb.source) :=
          hcb1.comp F.hol.contMDiffOn (fun q hq => hq)
        have h2 := gl_tendsto e he1 he2 (fun q => cb (F.F.proj q)) hopen hfc x
          (fun k => ξ (σ k) (gl_inv (a (σ k)) (x k))) p (V p) hps hpe hx h1
        have hchain : ∀ q, F.F.proj q ∈ cb.source → ∀ u : TotalModel g n,
            (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) (fun q => cb (F.F.proj q)) q u :
              BaseModel g n) =
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (F.F.proj q)
              (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q u) := by
          intro q hq u
          have h3 := mfderiv_comp q (hcbm.mdifferentiableAt hq)
            ((F.hol q).mdifferentiableAt le_top)
          exact congrArg (fun L => L u) h3
        have h4 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) (fun q => cb (F.F.proj q))
            p (V p) : BaseModel g n) =
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb b w := by
          refine tendsto_nhds_unique (h2.congr' ?_) hu
          filter_upwards [hxf, hx.eventually (hopen.mem_nhds hps)] with k e1 e2
          have e3 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (x k)
              (ξ (σ k) (gl_inv (a (σ k)) (x k))) : BaseModel g n) = v (σ k) := by
            have h5 := (h (σ k)).1.proj (gl_inv (a (σ k)) (x k))
            rw [gl_nu_inv (a (σ k)) (x k) e1] at h5
            exact h5
          refine (hchain (x k) e2 _).trans ?_
          refine (congrArg (fun t : BaseModel g n => (show BaseModel g n from
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (F.F.proj (x k)) t)) e3).trans ?_
          exact congrArg (fun y => (show BaseModel g n from
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb y (v (σ k)))) e1
        have h6 := (hchain p hps (V p)).symm.trans h4
        have h7 := (congrArg (fun y => (show BaseModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb y
            (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (V p)))) hpb').symm.trans
          h6
        exact hcbm.mfderiv_injective hbs h7
      rcases D.cover p (by rw [hpb']; exact D.mem) with ⟨i, hi, _⟩ | ⟨j, hj, _, _⟩
      · exact key (D.chart i) (D.holo i) (D.holo_symm i) hi
      · exact key (D.node j).a (D.node j).holo (D.node j).holo_symm hj
    · rcases hV p hpb' with ⟨i, hi, _, _⟩ | ⟨j, hj, hXn, hYn, hv⟩
      · exact absurd (hsmP i p hi) hsm
      have h0 : ((D.node j).a p).1 = 0 ∧ ((D.node j).a p).2.1 = 0 := by
        by_contra hc
        rw [not_and_or] at hc
        exact hsm (gl_sub_node (D.node j) p hj hc)
      have h3 := gl_drel (D.node j) hj (V p)
      have h4 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ))
          (D.node j).a p (V p) : ℂ × ℂ × (Fin (D.node j).k → ℂ)) =
          (A j ((D.node j).a p).1, Bf j ((D.node j).a p).2.1,
            (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
              𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w).2) := by
        rw [hv]
        exact gl_d_dsymm _ (hmN j) hj _
      rw [h4] at h3
      have h5 : (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
          𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (V p))) =
          (show ℂ × (Fin (D.node j).k → ℂ) from mfderiv 𝓘(ℂ, BaseModel g n)
          𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β b w) := by
        refine (congrArg (fun y => (show ℂ × (Fin (D.node j).k → ℂ) from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (D.node j).k → ℂ)) (D.node j).β y
            (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (V p)))) hpb').symm.trans
          (h3.trans (Prod.ext ?_ rfl))
        show ((D.node j).a p).2.1 * A j ((D.node j).a p).1 +
            ((D.node j).a p).1 * Bf j ((D.node j).a p).2.1 = _
        rw [hτ0 j, h0.1, h0.2, zero_mul, zero_mul, add_zero]
      exact (hmB j).mfderiv_injective (hbβ j) h5
  have hmarks : ∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
      η z = (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b w) := by
    intro i0 z hz
    rw [hη, hz]
    obtain ⟨p, hp⟩ : ∃ p, p = F.F.mark i0 b := ⟨_, rfl⟩
    rw [← hp]
    have hpb' : F.F.proj p = b := hp ▸ F.F.mark_section i0 b
    have hsm := surjective_of_mem_smoothLocus F p (hp ▸ F.geom.marked_smooth i0 b)
    obtain ⟨x, hxdef⟩ : ∃ x : ℕ → F.T, ∀ k, x k = F.F.mark i0 (a (σ k)) := ⟨_, fun _ => rfl⟩
    have hx : Tendsto x atTop (𝓝 p) := by
      rw [hp]
      exact (((F.F.mark_continuous i0).tendsto b).comp haσ).congr fun k => (hxdef k).symm
    have hxf : ∀ᶠ k in atTop, F.F.proj (x k) = a (σ k) :=
      Eventually.of_forall fun k => by rw [hxdef]; exact F.F.mark_section i0 _
    have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (e : PartialHomeomorph F.T E),
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω e e.source →
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω e.symm e.target → p ∈ e.source →
        V p = (show TotalModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) b w) := by
      intro E _ _ e he1 he2 hpe
      have h1 := hPV id tendsto_id p hpb' hsm x hx hxf e he1 he2 hpe
      have hopen : IsOpen (F.F.mark i0 ⁻¹' e.source) :=
        e.open_source.preimage (F.F.mark_continuous i0)
      have hmk : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, E) ω (fun c => e (F.F.mark i0 c))
          (F.F.mark i0 ⁻¹' e.source) :=
        he1.comp (F.sections i0).contMDiffOn (fun c hc => hc)
      have hbm : b ∈ F.F.mark i0 ⁻¹' e.source := by
        show F.F.mark i0 b ∈ e.source
        rw [← hp]
        exact hpe
      have h2 := gl_tendsto cb hcb1 hcb2 (fun c => e (F.F.mark i0 c)) hopen hmk
        (fun k => a (σ k)) (fun k => v (σ k)) b w hbm hbs haσ hu
      have hchain : ∀ c, F.F.mark i0 c ∈ e.source → ∀ u : BaseModel g n,
          (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, E) (fun c => e (F.F.mark i0 c)) c u : E) =
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) e (F.F.mark i0 c)
            (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) c u) := by
        intro c hc u
        have h3 := mfderiv_comp c ((gl_md e he1 he2).mdifferentiableAt hc)
          ((F.sections i0 c).mdifferentiableAt le_top)
        exact congrArg (fun L => L u) h3
      have h3 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) e p (V p) : E) =
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, E) (fun c => e (F.F.mark i0 c)) b w := by
        refine tendsto_nhds_unique h1 (h2.congr' ?_)
        filter_upwards [hx.eventually (e.open_source.mem_nhds hpe)] with k hk
        have hsec : F.F.proj (x k) = a (σ k) := by rw [hxdef]; exact F.F.mark_section i0 _
        have hν : ((F.geom.norm (a (σ k))).ν (gl_inv (a (σ k)) (x k))).val =
            F.F.mark i0 (a (σ k)) := (gl_nu_inv _ _ hsec).trans (hxdef k)
        have hm := (h (σ k)).1.marks i0 (gl_inv (a (σ k)) (x k)) hν
        have hk' : F.F.mark i0 (a (σ k)) ∈ e.source := hxdef k ▸ hk
        refine (hchain _ hk' _).trans ?_
        refine (congrArg (fun q => (show E from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) e q
          (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) (a (σ k))
            (v (σ k))))) (hxdef k).symm).trans ?_
        exact congrArg (fun t : TotalModel g n => (show E from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) e (x k) t)) hm.symm
      have h4 := h3.trans (hchain b hbm w)
      have h5 := h4.trans (congrArg (fun q => (show E from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) e q
          (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) b w))) hp.symm)
      exact (gl_md e he1 he2).mfderiv_injective hpe h5
    rcases D.cover p (by rw [hpb']; exact D.mem) with ⟨i, hi, _⟩ | ⟨j, hj, _, _⟩
    · exact key (D.chart i) (D.holo i) (D.holo_symm i) hi
    · exact key (D.node j).a (D.node j).holo (D.node j).holo_symm hj
  -- the limit field is nonzero
  have hne : ∃ z, η z ≠ 0 := by
    obtain ⟨Pw, hPw⟩ : ∃ Pw : D.ι → ℕ → Prop, ∀ i k, Pw i k ↔ ∃ p : F.T,
        F.F.proj p = a (σ k) ∧ p ∈ (D.chart i).source ∧ ‖(D.chart i p).2‖ ≤ 1 ∧
        ‖gl_Xi (D.chart i) (a (σ k)) (ξ (σ k)) p‖ = 1 := ⟨_, fun _ _ => Iff.rfl⟩
    obtain ⟨Qw, hQw⟩ : ∃ Qw : D.κ → ℕ → Prop, ∀ j k, Qw j k ↔ ∃ p : F.T,
        F.F.proj p = a (σ k) ∧ p ∈ (D.node j).a.source ∧ ‖((D.node j).a p).1‖ ≤ 2 ∧
        ‖((D.node j).a p).2.1‖ ≤ 2 ∧
        (1 ≤ ‖((D.node j).a p).1‖ ∨ 1 ≤ ‖((D.node j).a p).2.1‖) ∧
        ‖gl_Xi (D.node j).a (a (σ k)) (ξ (σ k)) p‖ = 1 := ⟨_, fun _ _ => Iff.rfl⟩
    have hwit : ∀ k, (∃ i, Pw i k) ∨ ∃ j, Qw j k := by
      intro k
      rcases (h (σ k)).2.2 with ⟨i, z, hz, hn, h1⟩ | ⟨j, z, hz, hx, hy, hxy, h1⟩
      · refine Or.inl ⟨i, (hPw i k).2 ⟨_, ((F.geom.norm (a (σ k))).ν z).2, hz, hn, ?_⟩⟩
        rw [gl_Xi_nu (D.chart i) (h (σ k)).1 z]
        exact h1
      · refine Or.inr ⟨j, (hQw j k).2 ⟨_, ((F.geom.norm (a (σ k))).ν z).2, hz, hx, hy, hxy, ?_⟩⟩
        rw [gl_Xi_nu (D.node j).a (h (σ k)).1 z]
        exact h1
    have hfreq : (∃ i, ∃ᶠ k in atTop, Pw i k) ∨ ∃ j, ∃ᶠ k in atTop, Qw j k := by
      by_contra hc
      rw [not_or, not_exists, not_exists] at hc
      have h1 : ∀ᶠ k in atTop, ∀ i, ¬ Pw i k :=
        eventually_all.2 fun i => not_frequently.1 (hc.1 i)
      have h2 : ∀ᶠ k in atTop, ∀ j, ¬ Qw j k :=
        eventually_all.2 fun j => not_frequently.1 (hc.2 j)
      obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
      rcases hwit k with ⟨i, hi⟩ | ⟨j, hj⟩
      exacts [hk1 i hi, hk2 j hj]
    obtain ⟨K, hKdef⟩ : ∃ K : Set F.B, K = insert b (range fun k => a (σ k)) := ⟨_, rfl⟩
    have hK : IsCompact K := hKdef ▸ haσ.isCompact_insert_range
    have hKU : K ⊆ D.U := hKdef ▸ insert_subset D.mem (range_subset_iff.2 fun k => haU _)
    have hfin : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ (q : F.T) (x : ℕ → F.T),
        Tendsto x atTop (𝓝 q) → (∀ k, F.F.proj (x k) = a (σ (ψ k))) → F.F.proj q = b := by
      intro ψ hψ q x hx hxf
      exact tendsto_nhds_unique (((F.F.proj_continuous.tendsto q).comp hx).congr hxf)
        (haσ.comp hψ)
    have hfinal : ∀ q : F.T, F.F.proj q = b → V q ≠ 0 → ∃ z, η z ≠ 0 := by
      intro q hq hV0
      refine ⟨gl_inv b q, ?_⟩
      rw [hη, gl_nu_inv b q hq]
      exact hV0
    rcases hfreq with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨ψ1, hψ1, h1⟩ := extraction_of_frequently_atTop hi
      have h1' := fun k => (hPw i (ψ1 k)).1 (h1 k)
      choose p hpf hps hpn hp1 using h1'
      have hcbK : IsCompact (cb '' K) :=
        hK.image_of_continuousOn (cb.continuousOn.mono (hKU.trans D.subset_source))
      have hCt : (cb '' K) ×ˢ closedBall (0 : ℂ) 1 ⊆ (D.chart i).target := by
        rintro ⟨u, w'⟩ ⟨⟨a', ha', rfl⟩, hw⟩
        exact D.mem_target i a' (hKU ha') w' (closedBall_subset_ball (by norm_num) hw)
      have hC : IsCompact ((D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 1)) :=
        (hcbK.prod (isCompact_closedBall _ _)).image_of_continuousOn
          ((D.chart i).continuousOn_symm.mono hCt)
      have hpC : ∀ k, p k ∈ (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 1) := by
        intro k
        refine ⟨(cb (F.F.proj (p k)), (D.chart i (p k)).2),
          ⟨⟨_, ?_, rfl⟩, mem_closedBall_zero_iff.2 (hpn k)⟩, hpsymm i (p k) (hps k)⟩
        rw [hpf k, hKdef]
        exact mem_insert_of_mem _ ⟨ψ1 k, rfl⟩
      obtain ⟨q, hqC, ψ2, hψ2, hq⟩ := hC.tendsto_subseq hpC
      obtain ⟨y, hy, hyq⟩ := hqC
      have hqs : q ∈ (D.chart i).source := hyq ▸ (D.chart i).map_target (hCt hy)
      have hψ := (hψ1.comp hψ2).tendsto_atTop
      have hqb : F.F.proj q = b := hfin _ hψ q (fun k => p (ψ2 k)) hq (fun k => hpf (ψ2 k))
      have h2 := hPV (ψ1 ∘ ψ2) hψ q hqb (hsmP i q hqs) (fun k => p (ψ2 k)) hq
        (Eventually.of_forall fun k => hpf (ψ2 k)) (D.chart i) (D.holo i) (D.holo_symm i) hqs
      have h3 := tendsto_nhds_unique h2.norm
        (tendsto_const_nhds.congr fun k => (hp1 (ψ2 k)).symm)
      refine hfinal q hqb fun h0 => ?_
      rw [h0, map_zero] at h3
      exact zero_ne_one (norm_zero.symm.trans h3)
    · obtain ⟨ψ1, hψ1, h1⟩ := extraction_of_frequently_atTop hj
      have h1' := fun k => (hQw j (ψ1 k)).1 (h1 k)
      choose p hpf hps hpx hpy hpxy hp1 using h1'
      have hC := polydisc_compact_two (D.node j)
      have hpC : ∀ k, p k ∈ (D.node j).a.symm '' (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2 ×ˢ
          closedBall (0 : Fin (D.node j).k → ℂ) 1) := by
        intro k
        have h2 := ((D.node j).base _ (hps k)).2
        rw [hpf k] at h2
        have h3 : ‖((D.node j).a (p k)).2.2‖ ≤ 1 := by
          have h4 := ((D.node j).base_small _ (haU (σ (ψ1 k)))).2
          rw [h2] at h4
          exact h4.le
        exact ⟨(D.node j).a (p k), ⟨mem_closedBall_zero_iff.2 (hpx k),
          mem_closedBall_zero_iff.2 (hpy k), mem_closedBall_zero_iff.2 h3⟩,
          (D.node j).a.left_inv (hps k)⟩
      obtain ⟨q, hqC, ψ2, hψ2, hq⟩ := hC.1.tendsto_subseq hpC
      have hqs : q ∈ (D.node j).a.source := hC.2 hqC
      have hψ := (hψ1.comp hψ2).tendsto_atTop
      have hqb : F.F.proj q = b := hfin _ hψ q (fun k => p (ψ2 k)) hq (fun k => hpf (ψ2 k))
      have hclosed : IsClosed {c : ℂ × ℂ × (Fin (D.node j).k → ℂ) | 1 ≤ ‖c.1‖ ∨ 1 ≤ ‖c.2.1‖} :=
        (isClosed_le continuous_const continuous_fst.norm).union
          (isClosed_le continuous_const continuous_snd.fst.norm)
      have hq1 := hclosed.mem_of_tendsto (((D.node j).a.continuousAt hqs).tendsto.comp hq)
        (Eventually.of_forall fun k => hpxy (ψ2 k))
      have hXY : ((D.node j).a q).1 ≠ 0 ∨ ((D.node j).a q).2.1 ≠ 0 := by
        rcases hq1 with h2 | h2
        · exact Or.inl (norm_pos_iff.1 (lt_of_lt_of_le one_pos h2))
        · exact Or.inr (norm_pos_iff.1 (lt_of_lt_of_le one_pos h2))
      have h2 := hPV (ψ1 ∘ ψ2) hψ q hqb (gl_sub_node (D.node j) q hqs hXY) (fun k => p (ψ2 k)) hq
        (Eventually.of_forall fun k => hpf (ψ2 k)) (D.node j).a (D.node j).holo
        (D.node j).holo_symm hqs
      have h3 := tendsto_nhds_unique h2.norm
        (tendsto_const_nhds.congr fun k => (hp1 (ψ2 k)).symm)
      refine hfinal q hqb fun h0 => ?_
      rw [h0, map_zero] at h3
      exact zero_ne_one (norm_zero.symm.trans h3)
  refine ⟨w, η, ⟨hholo, fun z z' hzz => ?_, hproj, hmarks⟩, hne⟩
  rw [hη, hη, hzz]

/-- If the Kodaira–Spencer map fails to be injective along a sequence tending to `b`, then `b`
carries a nonzero lift. -/
theorem exists_nonzero_lift_of_tendsto :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (∀ c : F.T, F.F.proj c = b →
        c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
          (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
          c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
          ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
          ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) →
      ∀ x : ℕ → F.B, Filter.Tendsto x Filter.atTop (nhds b) → (∀ k, ¬ KSInjective F (x k)) →
      ∃ (v : BaseModel g n) (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) ∧
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') ∧
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = v) ∧
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
        ξ z = (show TotalModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) ∧
      (v ≠ 0 ∨ ∃ z, ξ z ≠ 0) := by
  intro g n hg F b hnode x hx hks
  obtain ⟨D⟩ := exists_node_cover g n hg F b hnode
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hx.eventually (D.isOpen.mem_nhds D.mem))
  have haU : ∀ k, x (k + K) ∈ D.U := fun k => hK _ (Nat.le_add_left K k)
  have hab : Tendsto (fun k => x (k + K)) atTop (𝓝 b) := hx.comp (tendsto_add_atTop_nat K)
  have hlift : ∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (x (k + K))),
      v ≠ 0 ∧ IsLift F (x (k + K)) v ξ := by
    intro k
    have h := hks (k + K)
    rw [ksInjective_iff] at h
    push_neg at h
    obtain ⟨v, ξ, hl, hv⟩ := h
    exact ⟨v, ξ, hv, hl⟩
  obtain ⟨M, v, ξ, _, h⟩ := normalize_lifts g n hg F b D (fun k => x (k + K)) haU hab hlift
  obtain ⟨w, η, hl, hz⟩ := limit_lifts g n hg F b D (fun k => x (k + K)) haU hab M v ξ h
  exact ⟨w, η, hl.holo, hl.compat, hl.proj, hl.marks, Or.inr hz⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
