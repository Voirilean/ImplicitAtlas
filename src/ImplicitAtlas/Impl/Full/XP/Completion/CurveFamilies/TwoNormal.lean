import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Basic

/-! Two-family variant of Node.IsomProper.Normal.Equicontinuity.Basic 41–407,
Normal.Limit.Basic 164–408 and Normal.Basic 14–36. The exclusion of entire curves
uses stability in the target, while the two marks are separated in the source.
Deligne–Mumford, Theorem 1.11, as used for Pardon 9.1.1.
The source family F over b and target family R over d are independent. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

theorem two_equicontinuous :
    ∀ (g n : ℕ), stableRange g n → ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B)
      (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V → b ∈ V →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) →
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
      ∀ (a : ℕ → F.B) (c : ℕ → R.B), (∀ k, a k ∈ V) → Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 d) →
      ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val,
      (∀ U : R.T → Set R.T, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
        ∃ r > (0 : ℝ), ∀ᶠ k in atTop, ∀ j, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
          ∃ z : R.T, R.F.proj z = d ∧ ∀ w ∈ ball a₀ r, ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) →
              (R.realise (c k) ((e k).hom x)).val ∈ U z) := by
  intro g n hg F R b d V m Ψ hVo hbV hΨc hΨh hΨinj hΨp a c haV hab hcb e U hUo hUm
  classical
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  haveI := R.geom.total_hausdorff
  haveI := R.geom.base_hausdorff
  rcases isEmpty_or_nonempty (Fin m) with hempty | hne
  · exact ⟨1, one_pos, Eventually.of_forall fun k j => (hempty.false j).elim⟩
  haveI : FirstCountableTopology R.T := firstCountable_of_charted (TotalModel g n) R.T
  -- 第一步：把每张圆盘提升到 `a k` 的归一化曲面上
  have hex : ∀ (k : ℕ) (j : Fin m), ∃ σ : ℂ → (F.geom.norm (a k)).surface.carrier,
      ∀ w ∈ ball (0 : ℂ) 4, ((F.geom.norm (a k)).ν (σ w)).val = Ψ j w (a k) := by
    intro k j
    have hexw : ∀ w : ℂ, ∃ s : (F.geom.norm (a k)).surface.carrier,
        w ∈ ball (0 : ℂ) 4 → ((F.geom.norm (a k)).ν s).val = Ψ j w (a k) := by
      intro w
      by_cases hw : w ∈ ball (0 : ℂ) 4
      · refine ((F.geom.norm (a k)).onto ⟨Ψ j w (a k), (hΨp j (a k) (haV k) w hw).1⟩).imp ?_
        intro s hs
        exact fun _ => congrArg Subtype.val hs
      · exact ⟨Classical.choice (F.geom.norm (a k)).surface.nonempty, fun h => absurd h hw⟩
    choose σ hσ using hexw
    exact ⟨σ, fun w hw => hσ w hw⟩
  choose σ hσ using hex
  set G : ℕ → Fin m → ℂ → R.T := fun k j w =>
    (R.realise (c k) ((R.obj (c k)).val.curve.ν ((e k).lift ((F.norm (a k)).symm (σ k j w))))).val
    with hGdef
  have hGmu : ∀ k j w, G k j w = mu R (c k) ((e k).lift ((F.norm (a k)).symm (σ k j w))) :=
    fun k j w => rfl
  have hμa : ∀ k j w, w ∈ ball (0 : ℂ) 4 →
      mu F (a k) ((F.norm (a k)).symm (σ k j w)) = Ψ j w (a k) := by
    intro k j w hw
    rw [mu_eq, (F.norm (a k)).apply_symm_apply]
    exact hσ k j w hw
  have hμ : ∀ x : R.B, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => (R.realise x ((R.obj x).val.curve.ν z)).val) := by
    intro x
    have he : (fun z => (R.realise x ((R.obj x).val.curve.ν z)).val) =
        fun z => ((R.geom.norm x).ν (R.norm x z)).val :=
      funext fun z => congrArg Subtype.val (R.descent x z)
    rw [he]
    exact (R.holNorm x).comp (R.norm x).contMDiff
  -- `G k j` 全纯
  have hGh : ∀ k j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (G k j) (ball (0 : ℂ) 4) := by
    intro k j
    have hσh := lift_holomorphic g n F (a k) (fun w => Ψ j w (a k)) (σ k j) (ball (0 : ℂ) 4)
      isOpen_ball (hΨh j (a k) (haV k)) (fun w hw => (hΨp j (a k) (haV k) w hw).2) (hσ k j)
    exact (hμ (c k)).comp_contMDiffOn ((e k).lift.contMDiff.comp_contMDiffOn
      ((F.norm (a k)).symm.contMDiff.comp_contMDiffOn hσh))
  have hGp : ∀ k j w, R.F.proj (G k j w) = c k := fun k j w => (R.realise (c k) _).property
  -- `G k j` 避开结点：`lift` 保持非分支点
  have hGsm : ∀ k j w, w ∈ ball (0 : ℂ) 4 → G k j w ∈ Sm R := by
    intro k j w hw
    have hzb : (F.norm (a k)).symm (σ k j w) ∉ (F.obj (a k)).val.curve.branchPoints :=
      (mem_branch_iff F (a k) _).not.2 (by
        rw [hμa k j w hw]; exact fun h => h (hΨp j (a k) (haV k) w hw).2)
    have hlb : (e k).lift ((F.norm (a k)).symm (σ k j w)) ∉ (R.obj (c k)).val.curve.branchPoints := by
      rintro ⟨b', hb', hν'⟩
      have hliftw : (e k).lift ((e k).lift.symm b') = b' := (e k).lift.apply_symm_apply b'
      have hwne : (F.norm (a k)).symm (σ k j w) ≠ (e k).lift.symm b' := by
        intro h
        apply hb'
        rw [h, hliftw]
      have hνw : (F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)) =
          (F.obj (a k)).val.curve.ν ((e k).lift.symm b') := by
        apply (e k).hom.injective
        rw [(e k).hom_ν ((e k).lift.symm b'), hliftw]
        exact ((e k).hom_ν _).trans hν'
      exact hzb ⟨_, hwne, hνw⟩
    rw [hGmu]
    exact not_not_mem.mp ((mem_branch_iff R (c k) _).not.1 hlb)
  -- `G k j` 单射
  have hGinj : ∀ k j, InjOn (G k j) (ball (0 : ℂ) 4) := by
    intro k j w₁ hw₁ w₂ hw₂ h
    have hmu : mu R (c k) ((e k).lift ((F.norm (a k)).symm (σ k j w₁))) =
        mu R (c k) ((e k).lift ((F.norm (a k)).symm (σ k j w₂))) :=
      ((hGmu k j w₁).symm.trans (h.trans (hGmu k j w₂)))
    have h1 := mu_smooth_unique R (c k) (hGsm k j w₁ hw₁) hmu
    have h2 : (F.norm (a k)).symm (σ k j w₁) = (F.norm (a k)).symm (σ k j w₂) :=
      (e k).lift.toEquiv.injective h1
    have h3 : σ k j w₁ = σ k j w₂ := (F.norm (a k)).symm.toEquiv.injective h2
    have h4 : ((F.geom.norm (a k)).ν (σ k j w₁)).val = Ψ j w₂ (a k) := by
      rw [h3]; exact hσ k j w₂ hw₂
    exact hΨinj j (a k) (haV k) hw₁ hw₂ ((hσ k j w₁ hw₁).symm.trans h4)
  -- `G k j` 与 `Ψ`、`e k` 的关系
  have hxex : ∀ k j w, w ∈ ball (0 : ℂ) 4 → ∃ x : (F.obj (a k)).val.curve.C,
      (F.realise (a k) x).val = Ψ j w (a k) ∧ (R.realise (c k) ((e k).hom x)).val = G k j w := by
    intro k j w hw
    refine ⟨(F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)), ?_, ?_⟩
    · show mu F (a k) ((F.norm (a k)).symm (σ k j w)) = Ψ j w (a k)
      exact hμa k j w hw
    · rw [(e k).hom_ν]
  have hGx : ∀ k j w, w ∈ ball (0 : ℂ) 4 → ∀ x : (F.obj (a k)).val.curve.C,
      (F.realise (a k) x).val = Ψ j w (a k) → (R.realise (c k) ((e k).hom x)).val = G k j w := by
    intro k j w hw x hx
    obtain ⟨x₀, hx₀, hG⟩ := hxex k j w hw
    have hxx : x = x₀ := (F.realise (a k)).injective (Subtype.ext (hx.trans hx₀.symm))
    rw [hxx, hG]
  have hGmark : ∀ k j w, w ∈ ball (0 : ℂ) 4 → ∀ i, G k j w = R.F.mark i (c k) →
      Ψ j w (a k) = F.F.mark i (a k) := by
    intro k j w hw i hGm
    have h1 : (e k).hom ((F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w))) =
        (R.obj (c k)).val.mark i := by
      apply (R.realise (c k)).injective
      rw [(e k).hom_ν]
      exact Subtype.ext (hGm.trans (R.mark (c k) i).symm)
    have h2 : (F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)) =
        (F.obj (a k)).val.mark i := by
      apply (e k).hom.injective
      rw [(e k).hom_mark i]
      exact h1
    rw [← hμa k j w hw]
    show (F.realise (a k) ((F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)))).val =
      F.F.mark i (a k)
    rw [h2, F.mark (a k) i]
  -- 第二步：`d` 的紧邻域与紧集 `K`
  set e₀ := chartAt (BaseModel g n) d with he₀
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 e₀.open_target (e₀ d)
    (e₀.map_source (mem_chart_source _ d))
  have hδ2 : closedBall (e₀ d) (δ / 2) ⊆ e₀.target :=
    (closedBall_subset_ball (by linarith)).trans hδ
  have hKBc : IsCompact (e₀.symm '' closedBall (e₀ d) (δ / 2)) :=
    IsCompact.image_of_continuousOn (isCompact_closedBall (e₀ d) (δ / 2)) (e₀.continuousOn_symm.mono hδ2)
  have hopen : IsOpen (e₀.source ∩ e₀ ⁻¹' ball (e₀ d) (δ / 2)) :=
    ContinuousOn.isOpen_inter_preimage e₀.continuousOn e₀.open_source isOpen_ball
  have hsub : e₀.source ∩ e₀ ⁻¹' ball (e₀ d) (δ / 2) ⊆ e₀.symm '' closedBall (e₀ d) (δ / 2) := by
    rintro x ⟨hx1, hx2⟩
    have hx2' : e₀ x ∈ ball (e₀ d) (δ / 2) := hx2
    have h : e₀ x ∈ closedBall (e₀ d) (δ / 2) :=
      Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hx2'))
    have h' := mem_image_of_mem (f := e₀.symm) h
    rwa [e₀.left_inv hx1] at h'
  have hKBnhds : e₀.symm '' closedBall (e₀ d) (δ / 2) ∈ 𝓝 d :=
    mem_of_superset (hopen.mem_nhds ⟨mem_chart_source _ d, mem_ball_self (by linarith)⟩) hsub
  set K : Set R.T := R.F.proj ⁻¹' (e₀.symm '' closedBall (e₀ d) (δ / 2)) with hKdef
  have hKc : IsCompact K := R.proper _ hKBc
  -- 第三步：反证，鸽巢原理固定一个 `j`
  by_contra hcon
  have key : ∃ j : Fin m, ∀ r > 0, ∀ K₀ : ℕ, ∃ k, K₀ ≤ k ∧ ∃ a₀ : ℂ, ‖a₀‖ ≤ 2 ∧
      ∀ z : R.T, R.F.proj z = d → ∃ w, w ∈ ball a₀ r ∧ ∃ x : (F.obj (a k)).val.curve.C,
        (F.realise (a k) x).val = Ψ j w (a k) ∧ (R.realise (c k) ((e k).hom x)).val ∉ U z := by
    by_contra hnone
    push_neg at hnone
    choose r hr K₀ hK₀good using hnone
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ r (Finset.univ_nonempty_iff.2 hne)
    have hall : ∀ (s : Finset (Fin m)), ∀ᶠ k in atTop, ∀ j ∈ s, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
        ∃ z : R.T, R.F.proj z = d ∧
          ∀ w ∈ ball a₀ (r j₀), ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) → (R.realise (c k) ((e k).hom x)).val ∈ U z := by
      intro s
      induction s using Finset.induction with
      | empty => exact Eventually.of_forall fun k j hj => absurd hj (Finset.not_mem_empty _)
      | @insert i s _ ih =>
        refine (ih.and (eventually_atTop.2 ⟨K₀ i, fun k hk => hK₀good i k hk⟩)).mono
          fun k ⟨h1, h2⟩ j hj a₀ ha₀ => ?_
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · obtain ⟨z, hz, hzk⟩ := h2 a₀ ha₀
          have hle : r j₀ ≤ r j := hj₀ j (Finset.mem_univ j)
          exact ⟨z, hz, fun w hw x hx => hzk w (ball_subset_ball hle hw) x hx⟩
        · exact h1 j hj' a₀ ha₀
    apply hcon
    exact ⟨r j₀, hr j₀, (hall Finset.univ).mono fun k hk j => hk j (Finset.mem_univ j)⟩
  obtain ⟨j, hj⟩ := key
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcb hKBnhds)
  have hex : ∀ n : ℕ, ∃ k, max n N ≤ k ∧ ∃ a₀ : ℂ, ‖a₀‖ ≤ 2 ∧ ∀ z : R.T, R.F.proj z = d →
      ∃ w, w ∈ ball a₀ (((n : ℕ) : ℝ) + 1)⁻¹ ∧ ∃ x : (F.obj (a k)).val.curve.C,
        (F.realise (a k) x).val = Ψ j w (a k) ∧ (R.realise (c k) ((e k).hom x)).val ∉ U z :=
    fun n => hj (((n : ℕ) : ℝ) + 1)⁻¹ (by positivity) (max n N)
  choose Kf hK0 A₀ hA hbad using hex
  have hKtop : Tendsto Kf atTop atTop :=
    tendsto_atTop_atTop.2 fun n => ⟨n, fun k hk => le_trans hk (le_trans (le_max_left k N) (hK0 k))⟩
  have hcK : Tendsto (fun n => c (Kf n)) atTop (𝓝 d) := hcb.comp hKtop
  have haK : Tendsto (fun n => a (Kf n)) atTop (𝓝 b) := hab.comp hKtop
  have hcc : ∀ n, c (Kf n) ∈ e₀.symm '' closedBall (e₀ d) (δ / 2) :=
    fun n => hN _ (le_trans (le_max_right n N) (hK0 n))
  set f : ℕ → ℂ → R.T := fun n w => G (Kf n) j w with hfdef
  have hfK : ∀ n w, ‖w‖ < 4 → f n w ∈ K := by
    intro n w hw
    have h1 : R.F.proj (G (Kf n) j w) = c (Kf n) := hGp (Kf n) j w
    show R.F.proj (G (Kf n) j w) ∈ e₀.symm '' closedBall (e₀ d) (δ / 2)
    rw [h1]
    exact hcc n
  have hA4 : ∀ n, ‖A₀ n‖ < 4 := fun n => lt_of_le_of_lt (hA n) (by norm_num)
  obtain ⟨z, -, φ, hφ, hz⟩ := hKc.tendsto_subseq (fun n => hfK n _ (hA4 n))
  have hzp : R.F.proj z = d := by
    have h1 : Tendsto (fun n => R.F.proj (f (φ n) (A₀ (φ n)))) atTop (𝓝 (R.F.proj z)) :=
      R.F.proj_continuous.tendsto _ |>.comp hz
    have h2 : Tendsto (fun n => R.F.proj (f (φ n) (A₀ (φ n)))) atTop (𝓝 d) := by
      have he : (fun n => R.F.proj (f (φ n) (A₀ (φ n)))) = fun n => c (Kf (φ n)) :=
        funext fun n => hGp (Kf (φ n)) j _
      rw [he]
      exact hcK.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hbad' : ∀ n : ℕ, ∃ w, w ∈ ball (A₀ n) (((n : ℕ) : ℝ) + 1)⁻¹ ∧
      ∀ x : (F.obj (a (Kf n))).val.curve.C, (F.realise (a (Kf n)) x).val = Ψ j w (a (Kf n)) →
        (R.realise (c (Kf n)) ((e (Kf n)).hom x)).val ∉ U z := by
    intro n
    obtain ⟨w, hw, x, hx, hxU⟩ := hbad n z hzp
    refine ⟨w, hw, fun x' hx' => ?_⟩
    have hxx : x' = x := (F.realise (a (Kf n))).injective (Subtype.ext (hx'.trans hx.symm))
    rw [hxx]
    exact hxU
  choose w hw hbadw using hbad'
  have hwb : ∀ n, w n ∈ ball (0 : ℂ) 4 := by
    intro n
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : dist (w n) (A₀ n) < (((n : ℕ) : ℝ) + 1)⁻¹ := hw n
    have h3 : (((n : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 n)
    have hda : dist (A₀ n) 0 ≤ 2 := by rw [dist_zero_right]; exact hA n
    have h4 : dist (w n) 0 < 1 + 3 :=
      lt_of_le_of_lt (dist_triangle (w n) (A₀ n) 0)
        (add_lt_add_of_lt_of_le (lt_of_lt_of_le h1 h3) (le_trans hda (by norm_num)))
    rw [dist_zero_right] at h4
    linarith
  have hball : ∀ v : ℂ, v ∈ ball (0 : ℂ) 4 → ‖v‖ < 4 := by
    intro v hv; rw [Metric.mem_ball, dist_zero_right] at hv; exact hv
  have hwb' : ∀ n, ‖w n‖ < 4 := fun n => hball _ (hwb n)
  obtain ⟨z', -, ψ, hψ, hz'⟩ := hKc.tendsto_subseq (fun n => hfK (φ n) _ (hwb' (φ n)))
  have hfU : ∀ n, G (Kf n) j (w n) ∉ U z := by
    intro n
    obtain ⟨x, hx⟩ := hxex (Kf n) j (w n) (hwb n)
    rw [← hGx (Kf n) j (w n) (hwb n) x hx.1]
    exact hbadw n x hx.1
  have hz'U : z' ∉ U z :=
    (hUo z).isClosed_compl.mem_of_tendsto hz' (Filter.Eventually.of_forall fun n => hfU (φ (ψ n)))
  have hzz' : z ≠ z' := fun h => hz'U (by rw [h]; exact hUm z')
  -- 第四步：Zalcman 重参数化
  have hφψ : Tendsto (fun l => φ (ψ l)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have htop : Tendsto (fun l => ((φ (ψ l) : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun l => ((φ (ψ l) : ℕ) : ℝ)) (g := fun l => ((φ (ψ l) : ℕ) : ℝ) + 1)
      (by intro l; show ((φ (ψ l) : ℕ) : ℝ) ≤ ((φ (ψ l) : ℕ) : ℝ) + 1;
          exact_mod_cast Nat.le_add_right (φ (ψ l)) 1)
      (tendsto_natCast_atTop_atTop.comp hφψ)
  have hinv : Tendsto (fun l => (((φ (ψ l) : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    by
    have key : ∀ ε > 0, ∀ᶠ l in atTop, (((φ (ψ l) : ℕ) : ℝ) + 1)⁻¹ < ε := by
      intro ε hε
      have h1 : ∀ᶠ l in atTop, 1 / ε + 1 ≤ ((φ (ψ l) : ℕ) : ℝ) + 1 :=
        (Filter.tendsto_atTop.1 htop) (1 / ε + 1)
      filter_upwards [h1] with l hl
      have hpos : (0 : ℝ) < ((φ (ψ l) : ℕ) : ℝ) + 1 := by positivity
      have he : ε * (1 / ε) = 1 := by field_simp
      rw [inv_eq_one_div, div_lt_iff₀ hpos]
      nlinarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (key ε hε)
    refine ⟨N, fun l hl => ?_⟩
    have hpos : (0 : ℝ) < ((φ (ψ l) : ℕ) : ℝ) + 1 := by positivity
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    exact hN l hl
  have hxy : Tendsto (fun l => w (φ (ψ l)) - A₀ (φ (ψ l))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun l => norm_nonneg _) (fun l => ?_) hinv
    have h1 : dist (w (φ (ψ l))) (A₀ (φ (ψ l))) < (((φ (ψ l) : ℕ) : ℝ) + 1)⁻¹ := hw (φ (ψ l))
    rw [dist_eq_norm] at h1
    exact h1.le
  obtain ⟨φ', w', w₀, ρ, h, hφ', hw₀, hw₀t, hρpos, hρt, hh, ⟨ζ₁, ζ₂, hne'⟩, hlim⟩ :=
    zalcman_reparametrization (TotalModel g n) R.T (fun l w => f (φ (ψ l)) w) K hKc
      (fun l => hGh (Kf (φ (ψ l))) j) (fun l w hw => hfK (φ (ψ l)) w (hball w hw))
      (fun l => A₀ (φ (ψ l))) (fun l => w (φ (ψ l))) z z' (fun l => hA _) hxy hzz' (hz.comp hψ.tendsto_atTop) hz'
  -- 第五步：纤维内圆盘极限
  set κ : ℕ → ℕ := fun l => φ (ψ (φ' l)) with hκdef
  have hκ : StrictMono κ := (hφ.comp hψ).comp hφ'
  have hκt : Tendsto κ atTop atTop := hκ.tendsto_atTop
  have hc3 : Tendsto (fun l => c (Kf (κ l))) atTop (𝓝 d) := hcK.comp hκt
  have ha3 : Tendsto (fun l => a (Kf (κ l))) atTop (𝓝 b) := haK.comp hκt
  obtain ⟨hproj, hinj, hmark⟩ :=
    fibre_disk_limit g n R d (fun l => c (Kf (κ l))) hc3 (fun l w => f (κ l) w)
      (fun l => hGh (Kf (κ l)) j) (fun l => hGinj (Kf (κ l)) j)
      (fun l w hw => ⟨hGp (Kf (κ l)) j w, hGsm (Kf (κ l)) j w hw⟩)
      w' w₀ ρ h hw₀ hw₀t hρpos hρt hh ⟨ζ₁, ζ₂, hne'⟩ hlim
  have hmark' : ∀ (ζ : ℂ) (i : Fin n), h ζ = R.F.mark i d → ∃ ζs : ℕ → ℂ, Tendsto ζs atTop (𝓝 ζ) ∧
      ∀ᶠ l in atTop, f (κ l) (w' l + (ρ l : ℂ) * ζs l) = R.F.mark i (c (Kf (κ l))) := hmark
  -- 第六步：把极限提升到 `(R.obj d).val.curve.N`
  have hexs : ∀ ζ : ℂ, ∃ s : (R.geom.norm d).surface.carrier, ((R.geom.norm d).ν s).val = h ζ :=
    fun ζ => ((R.geom.norm d).onto ⟨h ζ, (hproj ζ).1⟩).imp fun s hs => congrArg Subtype.val hs
  choose s hs using hexs
  have hsh := lift_holomorphic g n R d h s univ isOpen_univ hh.contMDiffOn
    (fun w _ => (hproj w).2) (fun w _ => hs w)
  have hμσ : ∀ ζ, mu R d ((R.norm d).symm (s ζ)) = h ζ := by
    intro ζ
    rw [mu_eq, (R.norm d).apply_symm_apply]
    exact hs ζ
  have hσ'h : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => (R.norm d).symm (s ζ)) :=
    (R.norm d).symm.contMDiff.comp (contMDiffOn_univ.mp hsh)
  have hσ'inj : Function.Injective (fun ζ => (R.norm d).symm (s ζ)) := by
    intro ζ₁ ζ₂ hq
    have hq' : (R.norm d).symm (s ζ₁) = (R.norm d).symm (s ζ₂) := hq
    apply hinj
    rw [← hμσ ζ₁, ← hμσ ζ₂, hq']
  have hm : ∀ (ζ : ℂ) (i : Fin n), (R.obj d).val.curve.ν ((R.norm d).symm (s ζ)) =
      (R.obj d).val.mark i → h ζ = R.F.mark i d := by
    intro ζ i hi
    rw [← hμσ ζ]
    show (R.realise d ((R.obj d).val.curve.ν ((R.norm d).symm (s ζ)))).val = R.F.mark i d
    rw [hi, R.mark d i]
  have hσ'nb : ∀ ζ, (R.norm d).symm (s ζ) ∉ (R.obj d).val.curve.branchPoints := fun ζ =>
    (mem_branch_iff R d _).not.2 (by rw [hμσ]; exact fun h => h (hproj ζ).2)
  refine no_injective_entire_curve g n (R.obj d) (fun ζ => (R.norm d).symm (s ζ)) hσ'h hσ'inj
    hσ'nb ?_ |>.elim
  intro ζ₁ h₁ ζ₂ h₂
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  by_cases hij : i₁ = i₂
  · rw [← hij] at hi₂
    exact hinj (by rw [hm ζ₁ i₁ hi₁, hm ζ₂ i₁ hi₂])
  · exfalso
    obtain ⟨ζs₁, hζs₁, heq₁⟩ := hmark' ζ₁ i₁ (hm ζ₁ i₁ hi₁)
    obtain ⟨ζs₂, hζs₂, heq₂⟩ := hmark' ζ₂ i₂ (hm ζ₂ i₂ hi₂)
    obtain ⟨N₁, N₂, hN₁o, hN₂o, hm₁, hm₂, hdisj⟩ := t2_separation ((F.F.distinct b).ne hij)
    have hρc : Tendsto (fun l => (ρ l : ℂ)) atTop (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ) |>.comp hρt
    have hp₁t : Tendsto (fun l => w' l + (ρ l : ℂ) * ζs₁ l) atTop (𝓝 w₀) := by
      have := hw₀t.add (hρc.mul hζs₁); simpa using this
    have hp₂t : Tendsto (fun l => w' l + (ρ l : ℂ) * ζs₂ l) atTop (𝓝 w₀) := by
      have := hw₀t.add (hρc.mul hζs₂); simpa using this
    have hw₀4 : ‖w₀‖ < 4 := by linarith [hw₀]
    have hw₀b : w₀ ∈ ball (0 : ℂ) 4 := by
      rw [Metric.mem_ball, dist_zero_right]; exact hw₀4
    have hp₁ : ∀ᶠ l in atTop, w' l + (ρ l : ℂ) * ζs₁ l ∈ ball (0 : ℂ) 4 :=
      hp₁t.eventually (isOpen_ball.mem_nhds hw₀b)
    have hp₂ : ∀ᶠ l in atTop, w' l + (ρ l : ℂ) * ζs₂ l ∈ ball (0 : ℂ) 4 :=
      hp₂t.eventually (isOpen_ball.mem_nhds hw₀b)
    have hsec : ∀ i : Fin n, Tendsto (fun l => F.F.mark i (a (Kf (κ l)))) atTop (𝓝 (F.F.mark i b)) :=
      fun i => ((F.sections i).continuous.tendsto b).comp ha3
    have hN₁ : ∀ᶠ l in atTop, F.F.mark i₁ (a (Kf (κ l))) ∈ N₁ :=
      (hsec i₁).eventually (hN₁o.mem_nhds hm₁)
    have hN₂ : ∀ᶠ l in atTop, F.F.mark i₂ (a (Kf (κ l))) ∈ N₂ :=
      (hsec i₂).eventually (hN₂o.mem_nhds hm₂)
    have hΨj : ContinuousAt (fun q : ℂ × F.B => Ψ j q.1 q.2) (w₀, b) := by
      apply (hΨc j).continuousAt
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (isOpen_ball.mem_nhds hw₀b)
        (hVo.mem_nhds hbV)
    have hL : ∀ (q : ℕ → ℂ), Tendsto q atTop (𝓝 w₀) →
        Tendsto (fun l => Ψ j (q l) (a (Kf (κ l)))) atTop (𝓝 (Ψ j w₀ b)) := by
      intro q hq
      have h1 : Tendsto (fun l => (q l, a (Kf (κ l)))) atTop (𝓝 (w₀, b)) := by
        rw [nhds_prod_eq]; exact hq.prod_mk ha3
      exact hΨj.tendsto.comp h1
    have heq₁' : (fun l => Ψ j (w' l + (ρ l : ℂ) * ζs₁ l) (a (Kf (κ l))))
        =ᶠ[atTop] fun l => F.F.mark i₁ (a (Kf (κ l))) := by
      filter_upwards [hp₁, heq₁] with l h1 h2
      exact hGmark (Kf (κ l)) j _ h1 i₁ h2
    have heq₂' : (fun l => Ψ j (w' l + (ρ l : ℂ) * ζs₂ l) (a (Kf (κ l))))
        =ᶠ[atTop] fun l => F.F.mark i₂ (a (Kf (κ l))) := by
      filter_upwards [hp₂, heq₂] with l h1 h2
      exact hGmark (Kf (κ l)) j _ h1 i₂ h2
    have e₁ : Ψ j w₀ b = F.F.mark i₁ b := tendsto_nhds_unique (hL _ hp₁t) ((hsec i₁).congr' heq₁'.symm)
    have e₂ : Ψ j w₀ b = F.F.mark i₂ b := tendsto_nhds_unique (hL _ hp₂t) ((hsec i₂).congr' heq₂'.symm)
    exact (F.F.distinct b).ne hij (e₁.symm.trans e₂)

theorem two_montel :
    ∀ (g n : ℕ), stableRange g n → ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B)
    (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V → b ∈ V →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) →
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
      ∀ (a : ℕ → F.B) (c : ℕ → R.B), (∀ k, a k ∈ V) → Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 d) →
      ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val,
      (∀ U : R.T → Set R.T, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
        ∃ r > (0 : ℝ), ∀ᶠ k in atTop, ∀ j, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
          ∃ z : R.T, R.F.proj z = d ∧ ∀ w ∈ ball a₀ r, ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) →
              (R.realise (c k) ((e k).hom x)).val ∈ U z) →
      ∃ (φ : ℕ → ℕ) (h : Fin m → ℂ → R.T), StrictMono φ ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (h j) (ball (0 : ℂ) 2)) ∧
        (∀ j, ∀ w ∈ ball (0 : ℂ) 2, R.F.proj (h j w) = d) ∧
        (∀ j (w : ℕ → ℂ) (w₀ : ℂ), w₀ ∈ ball (0 : ℂ) 2 → Tendsto w atTop (𝓝 w₀) →
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            (∀ᶠ k in atTop, (F.realise (a (φ k)) (x k)).val = Ψ j (w k) (a (φ k))) →
            Tendsto (fun k => (R.realise (c (φ k)) ((e (φ k)).hom (x k))).val)
              atTop (𝓝 (h j w₀))) := by
  intro g n _ F R b d V m Ψ _ _ _ hΨh _ hΨp a c haV _ hcb e heq
  classical
  haveI := R.geom.total_hausdorff
  haveI := R.geom.base_hausdorff
  have : Nonempty R.T :=
    ⟨((R.geom.norm d).ν (Classical.choice (R.geom.norm d).surface.nonempty)).val⟩
  -- The lift of the discs to the normalisation.
  have hmemfib : ∀ (k : ℕ) (j : Fin m) (w : ℂ), w ∈ ball (0 : ℂ) 4 →
      Ψ j w (a k) ∈ F.F.fibre (a k) := fun k j w hw => (hΨp j (a k) (haV k) w hw).1
  have hex : ∀ (k : ℕ) (j : Fin m), ∃ σ : ℂ → (F.geom.norm (a k)).surface.carrier,
      ∀ w ∈ ball (0 : ℂ) 4, ((F.geom.norm (a k)).ν (σ w)).val = Ψ j w (a k) := by
    intro k j
    have hpt : ∀ w : ℂ, ∃ s : (F.geom.norm (a k)).surface.carrier,
        w ∈ ball (0 : ℂ) 4 → ((F.geom.norm (a k)).ν s).val = Ψ j w (a k) := by
      intro w
      by_cases hw : w ∈ ball (0 : ℂ) 4
      · obtain ⟨s, hs⟩ := (F.geom.norm (a k)).onto ⟨_, hmemfib k j w hw⟩
        exact ⟨s, fun _ => congrArg Subtype.val hs⟩
      · exact ⟨Classical.choice (F.geom.norm (a k)).surface.nonempty, fun h => absurd h hw⟩
    choose σ hσ using hpt
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  -- The isomorphisms read on the discs.
  set G : ℕ → Fin m → ℂ → R.T := fun k j w =>
    (R.realise (c k) ((R.obj (c k)).val.curve.ν
      ((e k).lift ((F.norm (a k)).symm (σ k j w))))).val with hG
  have hμ : ∀ x : R.B, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => (R.realise x ((R.obj x).val.curve.ν z)).val) := by
    intro x
    have h : (fun z => (R.realise x ((R.obj x).val.curve.ν z)).val) =
        (fun s => ((R.geom.norm x).ν s).val) ∘ R.norm x :=
      funext fun z => congrArg Subtype.val (R.descent x z)
    rw [h]
    exact (R.holNorm x).comp (R.norm x).contMDiff
  have hGh : ∀ k j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (G k j) (ball (0 : ℂ) 4) := by
    intro k j
    have hσh := lift_holomorphic g n F (a k) (fun w => Ψ j w (a k)) (σ k j) (ball (0 : ℂ) 4)
      isOpen_ball (hΨh j (a k) (haV k)) (fun w hw => (hΨp j (a k) (haV k) w hw).2) (hσ k j)
    exact (hμ (c k)).comp_contMDiffOn
      ((e k).lift.contMDiff.comp_contMDiffOn ((F.norm (a k)).symm.contMDiff.comp_contMDiffOn hσh))
  have hGp : ∀ k j w, R.F.proj (G k j w) = c k := fun k j w => (R.realise (c k) _).property
  have hGx : ∀ (k : ℕ) (j : Fin m) (w : ℂ), w ∈ ball (0 : ℂ) 4 →
      ∀ x : (F.obj (a k)).val.curve.C, (F.realise (a k) x).val = Ψ j w (a k) →
      (R.realise (c k) ((e k).hom x)).val = G k j w := by
    intro k j w hw x hx
    have hx' : x = (F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)) := by
      apply (F.realise (a k)).injective
      apply Subtype.ext
      rw [hx, F.descent]
      erw [(F.norm (a k)).apply_symm_apply]
      exact (hσ k j w hw).symm
    change (R.realise (c k) ((e k).hom x)).val = (R.realise (c k) ((R.obj (c k)).val.curve.ν
      ((e k).lift ((F.norm (a k)).symm (σ k j w))))).val
    rw [← (e k).hom_ν, ← hx']
  have hxex : ∀ (k : ℕ) (j : Fin m) (w : ℂ), w ∈ ball (0 : ℂ) 4 →
      ∃ x : (F.obj (a k)).val.curve.C, (F.realise (a k) x).val = Ψ j w (a k) := by
    intro k j w hw
    exact ⟨(F.realise (a k)).symm ⟨_, hmemfib k j w hw⟩, by rw [Homeomorph.apply_symm_apply]⟩
  -- Finitely many charts cover the fibre over `d`.
  have hK : IsCompact (R.F.proj ⁻¹' {d}) := R.proper {d} isCompact_singleton
  have hρ : ∀ p : R.T, ∃ ρ > (0 : ℝ),
      closedBall (chartAt (TotalModel g n) p p) ρ ⊆ (chartAt (TotalModel g n) p).target := by
    intro p
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (chartAt (TotalModel g n) p).open_target _
      (mem_chart_target (TotalModel g n) p)
    exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose ρ hρ0 hρsub using hρ
  set W : R.T → Set R.T := fun p => (chartAt (TotalModel g n) p).source ∩
    chartAt (TotalModel g n) p ⁻¹' ball (chartAt (TotalModel g n) p p) (ρ p) with hW
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    (chartAt (TotalModel g n) p).isOpen_inter_preimage isOpen_ball
  have hWm : ∀ p, p ∈ W p := fun p => ⟨mem_chart_source _ _, mem_ball_self (hρ0 p)⟩
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover W fun p _ => (hWo p).mem_nhds (hWm p)
  set U : R.T → Set R.T := fun z => if h : ∃ p ∈ t, z ∈ W p then W h.choose else univ with hU
  have hUo : ∀ z, IsOpen (U z) := by
    intro z
    simp only [hU]
    split_ifs
    · exact hWo _
    · exact isOpen_univ
  have hUm : ∀ z, z ∈ U z := by
    intro z
    simp only [hU]
    split_ifs with h
    · exact h.choose_spec.2
    · exact mem_univ z
  obtain ⟨r₀, hr₀, hev⟩ := heq U hUo hUm
  set r := min r₀ 1 with hr
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  -- A finite net of the closed disc of radius two.
  obtain ⟨S, hS, hSf, hScov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) 2)
    (half_pos hr0)
  have : Fintype S := hSf.fintype
  have hsub4 : ∀ q : S, ball (q : ℂ) r ⊆ ball (0 : ℂ) 4 := by
    intro q w hw
    have h1 := mem_closedBall_zero_iff.1 (hS q.2)
    have h2 := mem_ball_iff_norm.1 hw
    have h3 := norm_le_norm_add_norm_sub' w (q : ℂ)
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev
  have hpick : ∀ (k : ℕ) (jq : Fin m × S), ∃ p : t,
      ∀ w ∈ ball (jq.2 : ℂ) r, G (k + K₀) jq.1 w ∈ W p := by
    intro k jq
    obtain ⟨z, hz, hzU⟩ := hK₀ (k + K₀) (Nat.le_add_left _ _) jq.1 jq.2
      (mem_closedBall_zero_iff.1 (hS jq.2.2))
    have hz' : ∃ p ∈ t, z ∈ W p := by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht (show z ∈ R.F.proj ⁻¹' {d} from hz))
      exact ⟨p, hp, hzp⟩
    refine ⟨⟨hz'.choose, hz'.choose_spec.1⟩, fun w hw => ?_⟩
    have hw4 := hsub4 jq.2 hw
    obtain ⟨x, hx⟩ := hxex (k + K₀) jq.1 w hw4
    have h1 := hzU w (ball_subset_ball (min_le_left _ _) hw) x hx
    rw [hGx (k + K₀) jq.1 w hw4 x hx] at h1
    simp only [hU, dif_pos hz'] at h1
    exact h1
  choose P hP using hpick
  obtain ⟨Q, hQ⟩ := Finite.exists_infinite_fiber P
  have hfreq : ∃ᶠ k in atTop, P k = Q := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 hQ
  obtain ⟨φ₁, hφ₁, hQφ⟩ := extraction_of_frequently_atTop hfreq
  have hWQ : ∀ (k : ℕ) (jq : Fin m × S), ∀ w ∈ ball (jq.2 : ℂ) r,
      G (φ₁ k + K₀) jq.1 w ∈ W (Q jq) := by
    intro k jq w hw
    have h := hP (φ₁ k) jq w hw
    rwa [hQφ k] at h
  -- Montel's theorem in the chosen charts.
  set χ : Fin m × S → PartialHomeomorph R.T (TotalModel g n) := fun jq =>
    chartAt (TotalModel g n) (Q jq : R.T) with hχ
  have hχG : ∀ (k : ℕ) (jq : Fin m × S),
      DifferentiableOn ℂ (fun w => χ jq (G (φ₁ k + K₀) jq.1 w)) (ball (jq.2 : ℂ) r) := by
    intro k jq
    have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (χ jq) (χ jq).source :=
      contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, TotalModel g n)) (n := ω) _)
    have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun w => χ jq (G (φ₁ k + K₀) jq.1 w)) (ball (jq.2 : ℂ) r) :=
      h1.comp ((hGh _ _).mono (hsub4 jq.2)) fun w hw => (hWQ k jq w hw).1
    exact (contMDiffOn_iff_contDiffOn.1 h2).differentiableOn le_top
  obtain ⟨φ₂, hφ₂, hA⟩ := montel_finset (ι := (Fin m × S) × Fin (3 * g + n - 3 + 1))
    Finset.univ (fun q => (q.1.2 : ℂ)) r hr0
    (fun q => ‖χ q.1 (Q q.1 : R.T)‖ + ρ (Q q.1 : R.T))
    (fun q => add_nonneg (norm_nonneg _) (hρ0 _).le)
    (fun q k w => χ q.1 (G (φ₁ k + K₀) q.1.1 w) q.2)
    (fun q _ k => (differentiableOn_pi.1 (hχG k q.1)) q.2)
    (fun q _ k w hw => by
      have h1 := mem_ball_iff_norm.1 (hWQ k q.1 w hw).2
      have h2 := norm_le_norm_add_norm_sub' (χ q.1 (G (φ₁ k + K₀) q.1.1 w)) (χ q.1 (Q q.1 : R.T))
      exact (norm_le_pi_norm _ q.2).trans (h2.trans (by
        simp only [hχ] at h1 ⊢
        linarith)))
  choose A hAd hAlim using fun q => hA q (Finset.mem_univ q)
  set φ : ℕ → ℕ := fun k => φ₁ (φ₂ k) + K₀ with hφ
  have hφm : StrictMono φ := fun x y h => Nat.add_lt_add_right (hφ₁ (hφ₂ h)) K₀
  set L : Fin m × S → ℂ → TotalModel g n := fun jq w i => A (jq, i) w with hL
  have hLd : ∀ jq : Fin m × S, DifferentiableOn ℂ (L jq) (ball (jq.2 : ℂ) r) := fun jq =>
    differentiableOn_pi.2 fun i => hAd (jq, i)
  have hLt : ∀ (jq : Fin m × S) (w : ℕ → ℂ) (w₁ : ℂ), w₁ ∈ ball (jq.2 : ℂ) r →
      Tendsto w atTop (𝓝 w₁) →
      Tendsto (fun k => χ jq (G (φ k) jq.1 (w k))) atTop (𝓝 (L jq w₁)) := by
    intro jq w w₁ hw₁ hw
    refine tendsto_pi_nhds.2 fun i => ?_
    refine (hAlim (jq, i)).tendsto_comp
      ((hAd (jq, i)).continuousOn.continuousWithinAt hw₁) hw₁ ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hw, hw.eventually (isOpen_ball.mem_nhds hw₁)⟩
  have hLmem : ∀ (jq : Fin m × S), ∀ w ∈ ball (jq.2 : ℂ) r, L jq w ∈ (χ jq).target := by
    intro jq w hw
    refine hρsub (Q jq : R.T) ?_
    refine isClosed_ball.mem_of_tendsto (hLt jq (fun _ => w) w hw tendsto_const_nhds)
      (Eventually.of_forall fun k => ?_)
    exact ball_subset_closedBall (hWQ (φ₂ k) jq w hw).2
  have hGlim : ∀ (jq : Fin m × S) (w : ℕ → ℂ) (w₁ : ℂ), w₁ ∈ ball (jq.2 : ℂ) r →
      Tendsto w atTop (𝓝 w₁) →
      Tendsto (fun k => G (φ k) jq.1 (w k)) atTop (𝓝 ((χ jq).symm (L jq w₁))) := by
    intro jq w w₁ hw₁ hw
    have h1 := ((χ jq).continuousAt_symm (hLmem jq w₁ hw₁)).tendsto.comp
      (hLt jq w w₁ hw₁ hw)
    refine h1.congr' ?_
    filter_upwards [hw.eventually (isOpen_ball.mem_nhds hw₁)] with k hk
    exact (χ jq).left_inv (hWQ (φ₂ k) jq (w k) hk).1
  set h : Fin m → ℂ → R.T := fun j w => limUnder atTop (fun k => G (φ k) j w) with hh
  have hval : ∀ (jq : Fin m × S), ∀ w ∈ ball (jq.2 : ℂ) r,
      h jq.1 w = (χ jq).symm (L jq w) := fun jq w hw =>
    (hGlim jq (fun _ => w) w hw tendsto_const_nhds).limUnder_eq
  have hnet : ∀ w ∈ ball (0 : ℂ) 2, ∃ q : S, w ∈ ball (q : ℂ) r := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 (hScov (ball_subset_closedBall hw))
    exact ⟨⟨q, hq⟩, ball_subset_ball (half_le_self hr0.le) hwq⟩
  refine ⟨φ, h, hφm, ?_, ?_, ?_⟩
  · intro j w₀ hw₀
    obtain ⟨q, hq⟩ := hnet w₀ hw₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (L (j, q)) w₀ :=
      (((hLd (j, q)).analyticAt (isOpen_ball.mem_nhds hq)).contDiffAt).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (χ (j, q)).symm
        (L (j, q) w₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, TotalModel g n)) (n := ω) _)
        (hLmem (j, q) w₀ hq)
    refine (h2.comp w₀ h1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hq] with w hw
    exact hval (j, q) w hw
  · intro j w₀ hw₀
    obtain ⟨q, hq⟩ := hnet w₀ hw₀
    have h1 : Tendsto (fun k => G (φ k) j w₀) atTop (𝓝 (h j w₀)) := by
      rw [hval (j, q) w₀ hq]
      exact hGlim (j, q) (fun _ => w₀) w₀ hq tendsto_const_nhds
    have h2 := (R.F.proj_continuous.tendsto _).comp h1
    have h3 : Tendsto (fun k => R.F.proj (G (φ k) j w₀)) atTop (𝓝 d) :=
      (hcb.comp hφm.tendsto_atTop).congr fun k => (hGp _ _ _).symm
    exact tendsto_nhds_unique h2 h3
  · intro j w w₀ hw₀ hw x hx
    obtain ⟨q, hq⟩ := hnet w₀ hw₀
    have h1 : Tendsto (fun k => G (φ k) j (w k)) atTop (𝓝 (h j w₀)) := by
      rw [hval (j, q) w₀ hq]
      exact hGlim (j, q) w w₀ hq hw
    refine h1.congr' ?_
    filter_upwards [hx, hw.eventually (isOpen_ball.mem_nhds hq)] with k hk hwk
    exact (hGx (φ k) j (w k) (hsub4 q hwk) (x k) hk).symm

theorem two_normal : ∀ (g n : ℕ), stableRange g n → ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B)
    (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V → b ∈ V →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) →
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
      ∀ (a : ℕ → F.B) (c : ℕ → R.B), (∀ k, a k ∈ V) → Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 d) →
      ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val,
      ∃ (φ : ℕ → ℕ) (h : Fin m → ℂ → R.T), StrictMono φ ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (h j) (ball (0 : ℂ) 2)) ∧
        (∀ j, ∀ w ∈ ball (0 : ℂ) 2, R.F.proj (h j w) = d) ∧
        (∀ j (w : ℕ → ℂ) (w₀ : ℂ), w₀ ∈ ball (0 : ℂ) 2 → Tendsto w atTop (𝓝 w₀) →
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            (∀ᶠ k in atTop, (F.realise (a (φ k)) (x k)).val = Ψ j (w k) (a (φ k))) →
            Tendsto (fun k => (R.realise (c (φ k)) ((e (φ k)).hom (x k))).val)
              atTop (𝓝 (h j w₀))) := by
  intro g n hs F R b d V m Ψ hV hb hcont hhol hinj hproj a c ha hat hct e
  exact two_montel g n hs F R b d V m Ψ hV hb hcont hhol hinj hproj
    a c ha hat hct e
    (two_equicontinuous g n hs F R b d V m Ψ hV hb hcont hhol hinj hproj
      a c ha hat hct e)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
