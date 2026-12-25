import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman.Basic

/-!
# 结点族纤维同构在光滑盘上的一致等度连续性（装配）

设 `F` 是结点曲线族，`Ψ j · a` 是纤维 `a` 上的单射全纯圆盘（避开结点），
`e k : Iso (F.obj (a k)) (F.obj (c k))` 是纤维间的同构。则对所有足够大的 `k`，映射
`x ↦ (e k).hom x` 在圆盘 `Ψ j (ball a₀ r) (a k)` 上一致地接近一个固定的紧集上的恒等：
存在 `r > 0` 与 `z`（`proj z = b`），使得所有像点落入 `z` 的任意邻域 `U z`。

装配链：
* 把圆盘经归一化提升到 `(F.geom.norm (a k)).surface`（`lift_holomorphic`），
  再经 `e k` 送到 `c k` 的归一化，得到全纯圆盘 `G k j`（`hGh`）；
* `G k j` 避开结点（`hGsm`）：`e k` 的 `lift` 保持非分支点，这由 `hom_ν` 与 `hom` 的单射性得到；
* `G k j` 单射（`hGinj`）：由 `mu_smooth_unique` 与 `Ψ` 的单射性；
* 反证 + 紧性：失败给出两列点，经 `zalcman_reparametrization` 与 `fibre_disk_limit`
  得到极限整曲线 `h : ℂ → F.T`（落在 `b` 的纤维、避开结点、单射、标记可逼近）；
* 把 `h` 提升到 `(F.obj b).val.curve.N` 上避开分支点的单射整曲线，且至多命中一个标记
  （两个不同标记的情形与 `Ψ` 的联合连续性、`e k` 保持标记矛盾），
  与 `no_injective_entire_curve` 矛盾。
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity

theorem uniform_equicontinuity_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
      (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V → b ∈ V →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) →
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
      ∀ (a c : ℕ → F.B), (∀ k, a k ∈ V) → Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
      ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
      (∀ U : F.T → Set F.T, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
        ∃ r > (0 : ℝ), ∀ᶠ k in atTop, ∀ j, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
          ∃ z : F.T, F.F.proj z = b ∧ ∀ w ∈ ball a₀ r, ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) →
              (F.realise (c k) ((e k).hom x)).val ∈ U z) := by
  intro g n hg F b V m Ψ hVo hbV hΨc hΨh hΨinj hΨp a c haV hab hcb e U hUo hUm
  classical
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  rcases isEmpty_or_nonempty (Fin m) with hempty | hne
  · exact ⟨1, one_pos, eventually_of_forall fun k j => (hempty.false j).elim⟩
  haveI : FirstCountableTopology F.T := firstCountable_of_charted (TotalModel g n) F.T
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
  set G : ℕ → Fin m → ℂ → F.T := fun k j w =>
    (F.realise (c k) ((F.obj (c k)).val.curve.ν ((e k).lift ((F.norm (a k)).symm (σ k j w))))).val
    with hGdef
  have hGmu : ∀ k j w, G k j w = mu F (c k) ((e k).lift ((F.norm (a k)).symm (σ k j w))) :=
    fun k j w => rfl
  have hμa : ∀ k j w, w ∈ ball (0 : ℂ) 4 →
      mu F (a k) ((F.norm (a k)).symm (σ k j w)) = Ψ j w (a k) := by
    intro k j w hw
    rw [mu_eq, (F.norm (a k)).apply_symm_apply]
    exact hσ k j w hw
  have hμ : ∀ x : F.B, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => (F.realise x ((F.obj x).val.curve.ν z)).val) := by
    intro x
    have he : (fun z => (F.realise x ((F.obj x).val.curve.ν z)).val) =
        fun z => ((F.geom.norm x).ν (F.norm x z)).val :=
      funext fun z => congrArg Subtype.val (F.descent x z)
    rw [he]
    exact (F.holNorm x).comp (F.norm x).contMDiff
  -- `G k j` 全纯
  have hGh : ∀ k j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (G k j) (ball (0 : ℂ) 4) := by
    intro k j
    have hσh := lift_holomorphic g n F (a k) (fun w => Ψ j w (a k)) (σ k j) (ball (0 : ℂ) 4)
      isOpen_ball (hΨh j (a k) (haV k)) (fun w hw => (hΨp j (a k) (haV k) w hw).2) (hσ k j)
    exact (hμ (c k)).comp_contMDiffOn ((e k).lift.contMDiff.comp_contMDiffOn
      ((F.norm (a k)).symm.contMDiff.comp_contMDiffOn hσh))
  have hGp : ∀ k j w, F.F.proj (G k j w) = c k := fun k j w => (F.realise (c k) _).property
  -- `G k j` 避开结点：`lift` 保持非分支点
  have hGsm : ∀ k j w, w ∈ ball (0 : ℂ) 4 → G k j w ∈ Sm F := by
    intro k j w hw
    have hzb : (F.norm (a k)).symm (σ k j w) ∉ (F.obj (a k)).val.curve.branchPoints :=
      (mem_branch_iff F (a k) _).not.2 (by
        rw [hμa k j w hw]; exact fun h => h (hΨp j (a k) (haV k) w hw).2)
    have hlb : (e k).lift ((F.norm (a k)).symm (σ k j w)) ∉ (F.obj (c k)).val.curve.branchPoints := by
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
    exact not_not_mem.mp ((mem_branch_iff F (c k) _).not.1 hlb)
  -- `G k j` 单射
  have hGinj : ∀ k j, InjOn (G k j) (ball (0 : ℂ) 4) := by
    intro k j w₁ hw₁ w₂ hw₂ h
    have hmu : mu F (c k) ((e k).lift ((F.norm (a k)).symm (σ k j w₁))) =
        mu F (c k) ((e k).lift ((F.norm (a k)).symm (σ k j w₂))) :=
      ((hGmu k j w₁).symm.trans (h.trans (hGmu k j w₂)))
    have h1 := mu_smooth_unique F (c k) (hGsm k j w₁ hw₁) hmu
    have h2 : (F.norm (a k)).symm (σ k j w₁) = (F.norm (a k)).symm (σ k j w₂) :=
      (e k).lift.toEquiv.injective h1
    have h3 : σ k j w₁ = σ k j w₂ := (F.norm (a k)).symm.toEquiv.injective h2
    have h4 : ((F.geom.norm (a k)).ν (σ k j w₁)).val = Ψ j w₂ (a k) := by
      rw [h3]; exact hσ k j w₂ hw₂
    exact hΨinj j (a k) (haV k) hw₁ hw₂ ((hσ k j w₁ hw₁).symm.trans h4)
  -- `G k j` 与 `Ψ`、`e k` 的关系
  have hxex : ∀ k j w, w ∈ ball (0 : ℂ) 4 → ∃ x : (F.obj (a k)).val.curve.C,
      (F.realise (a k) x).val = Ψ j w (a k) ∧ (F.realise (c k) ((e k).hom x)).val = G k j w := by
    intro k j w hw
    refine ⟨(F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)), ?_, ?_⟩
    · show mu F (a k) ((F.norm (a k)).symm (σ k j w)) = Ψ j w (a k)
      exact hμa k j w hw
    · rw [(e k).hom_ν]
  have hGx : ∀ k j w, w ∈ ball (0 : ℂ) 4 → ∀ x : (F.obj (a k)).val.curve.C,
      (F.realise (a k) x).val = Ψ j w (a k) → (F.realise (c k) ((e k).hom x)).val = G k j w := by
    intro k j w hw x hx
    obtain ⟨x₀, hx₀, hG⟩ := hxex k j w hw
    have hxx : x = x₀ := (F.realise (a k)).injective (Subtype.ext (hx.trans hx₀.symm))
    rw [hxx, hG]
  have hGmark : ∀ k j w, w ∈ ball (0 : ℂ) 4 → ∀ i, G k j w = F.F.mark i (c k) →
      Ψ j w (a k) = F.F.mark i (a k) := by
    intro k j w hw i hGm
    have h1 : (e k).hom ((F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w))) =
        (F.obj (c k)).val.mark i := by
      apply (F.realise (c k)).injective
      rw [(e k).hom_ν]
      exact Subtype.ext (hGm.trans (F.mark (c k) i).symm)
    have h2 : (F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)) =
        (F.obj (a k)).val.mark i := by
      apply (e k).hom.injective
      rw [(e k).hom_mark i]
      exact h1
    rw [← hμa k j w hw]
    show (F.realise (a k) ((F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)))).val =
      F.F.mark i (a k)
    rw [h2, F.mark (a k) i]
  -- 第二步：`b` 的紧邻域与紧集 `K`
  set e₀ := chartAt (BaseModel g n) b with he₀
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 e₀.open_target (e₀ b)
    (e₀.map_source (mem_chart_source _ b))
  have hδ2 : closedBall (e₀ b) (δ / 2) ⊆ e₀.target :=
    (closedBall_subset_ball (by linarith)).trans hδ
  have hKBc : IsCompact (e₀.symm '' closedBall (e₀ b) (δ / 2)) :=
    IsCompact.image_of_continuousOn (isCompact_closedBall (e₀ b) (δ / 2)) (e₀.continuousOn_symm.mono hδ2)
  have hopen : IsOpen (e₀.source ∩ e₀ ⁻¹' ball (e₀ b) (δ / 2)) :=
    ContinuousOn.isOpen_inter_preimage e₀.continuousOn e₀.open_source isOpen_ball
  have hsub : e₀.source ∩ e₀ ⁻¹' ball (e₀ b) (δ / 2) ⊆ e₀.symm '' closedBall (e₀ b) (δ / 2) := by
    rintro x ⟨hx1, hx2⟩
    have hx2' : e₀ x ∈ ball (e₀ b) (δ / 2) := hx2
    have h : e₀ x ∈ closedBall (e₀ b) (δ / 2) :=
      Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hx2'))
    have h' := mem_image_of_mem (f := e₀.symm) h
    rwa [e₀.left_inv hx1] at h'
  have hKBnhds : e₀.symm '' closedBall (e₀ b) (δ / 2) ∈ 𝓝 b :=
    mem_of_superset (hopen.mem_nhds ⟨mem_chart_source _ b, mem_ball_self (by linarith)⟩) hsub
  set K : Set F.T := F.F.proj ⁻¹' (e₀.symm '' closedBall (e₀ b) (δ / 2)) with hKdef
  have hKc : IsCompact K := F.proper _ hKBc
  -- 第三步：反证，鸽巢原理固定一个 `j`
  by_contra hcon
  have key : ∃ j : Fin m, ∀ r > 0, ∀ K₀ : ℕ, ∃ k, K₀ ≤ k ∧ ∃ a₀ : ℂ, ‖a₀‖ ≤ 2 ∧
      ∀ z : F.T, F.F.proj z = b → ∃ w, w ∈ ball a₀ r ∧ ∃ x : (F.obj (a k)).val.curve.C,
        (F.realise (a k) x).val = Ψ j w (a k) ∧ (F.realise (c k) ((e k).hom x)).val ∉ U z := by
    by_contra hnone
    push_neg at hnone
    choose r hr K₀ hK₀good using hnone
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ r (Finset.univ_nonempty_iff.2 hne)
    have hall : ∀ (s : Finset (Fin m)), ∀ᶠ k in atTop, ∀ j ∈ s, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
        ∃ z : F.T, F.F.proj z = b ∧
          ∀ w ∈ ball a₀ (r j₀), ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) → (F.realise (c k) ((e k).hom x)).val ∈ U z := by
      intro s
      induction s using Finset.induction with
      | empty => exact eventually_of_forall fun k j hj => absurd hj (Finset.not_mem_empty _)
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
  have hex : ∀ n : ℕ, ∃ k, max n N ≤ k ∧ ∃ a₀ : ℂ, ‖a₀‖ ≤ 2 ∧ ∀ z : F.T, F.F.proj z = b →
      ∃ w, w ∈ ball a₀ (((n : ℕ) : ℝ) + 1)⁻¹ ∧ ∃ x : (F.obj (a k)).val.curve.C,
        (F.realise (a k) x).val = Ψ j w (a k) ∧ (F.realise (c k) ((e k).hom x)).val ∉ U z :=
    fun n => hj (((n : ℕ) : ℝ) + 1)⁻¹ (by positivity) (max n N)
  choose Kf hK0 A₀ hA hbad using hex
  have hKtop : Tendsto Kf atTop atTop :=
    tendsto_atTop_atTop.2 fun n => ⟨n, fun k hk => le_trans hk (le_trans (le_max_left k N) (hK0 k))⟩
  have hcK : Tendsto (fun n => c (Kf n)) atTop (𝓝 b) := hcb.comp hKtop
  have haK : Tendsto (fun n => a (Kf n)) atTop (𝓝 b) := hab.comp hKtop
  have hcc : ∀ n, c (Kf n) ∈ e₀.symm '' closedBall (e₀ b) (δ / 2) :=
    fun n => hN _ (le_trans (le_max_right n N) (hK0 n))
  set f : ℕ → ℂ → F.T := fun n w => G (Kf n) j w with hfdef
  have hfK : ∀ n w, ‖w‖ < 4 → f n w ∈ K := by
    intro n w hw
    have h1 : F.F.proj (G (Kf n) j w) = c (Kf n) := hGp (Kf n) j w
    show F.F.proj (G (Kf n) j w) ∈ e₀.symm '' closedBall (e₀ b) (δ / 2)
    rw [h1]
    exact hcc n
  have hA4 : ∀ n, ‖A₀ n‖ < 4 := fun n => lt_of_le_of_lt (hA n) (by norm_num)
  obtain ⟨z, -, φ, hφ, hz⟩ := hKc.tendsto_subseq (fun n => hfK n _ (hA4 n))
  have hzp : F.F.proj z = b := by
    have h1 : Tendsto (fun n => F.F.proj (f (φ n) (A₀ (φ n)))) atTop (𝓝 (F.F.proj z)) :=
      F.F.proj_continuous.tendsto _ |>.comp hz
    have h2 : Tendsto (fun n => F.F.proj (f (φ n) (A₀ (φ n)))) atTop (𝓝 b) := by
      have he : (fun n => F.F.proj (f (φ n) (A₀ (φ n)))) = fun n => c (Kf (φ n)) :=
        funext fun n => hGp (Kf (φ n)) j _
      rw [he]
      exact hcK.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hbad' : ∀ n : ℕ, ∃ w, w ∈ ball (A₀ n) (((n : ℕ) : ℝ) + 1)⁻¹ ∧
      ∀ x : (F.obj (a (Kf n))).val.curve.C, (F.realise (a (Kf n)) x).val = Ψ j w (a (Kf n)) →
        (F.realise (c (Kf n)) ((e (Kf n)).hom x)).val ∉ U z := by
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
      inv_le_one (by exact_mod_cast Nat.le_add_left 1 n)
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
    zalcman_reparametrization (TotalModel g n) F.T (fun l w => f (φ (ψ l)) w) K hKc
      (fun l => hGh (Kf (φ (ψ l))) j) (fun l w hw => hfK (φ (ψ l)) w (hball w hw))
      (fun l => A₀ (φ (ψ l))) (fun l => w (φ (ψ l))) z z' (fun l => hA _) hxy hzz' (hz.comp hψ.tendsto_atTop) hz'
  -- 第五步：纤维内圆盘极限
  set κ : ℕ → ℕ := fun l => φ (ψ (φ' l)) with hκdef
  have hκ : StrictMono κ := (hφ.comp hψ).comp hφ'
  have hκt : Tendsto κ atTop atTop := hκ.tendsto_atTop
  have hc3 : Tendsto (fun l => c (Kf (κ l))) atTop (𝓝 b) := hcK.comp hκt
  have ha3 : Tendsto (fun l => a (Kf (κ l))) atTop (𝓝 b) := haK.comp hκt
  obtain ⟨hproj, hinj, hmark⟩ :=
    fibre_disk_limit g n F b (fun l => c (Kf (κ l))) hc3 (fun l w => f (κ l) w)
      (fun l => hGh (Kf (κ l)) j) (fun l => hGinj (Kf (κ l)) j)
      (fun l w hw => ⟨hGp (Kf (κ l)) j w, hGsm (Kf (κ l)) j w hw⟩)
      w' w₀ ρ h hw₀ hw₀t hρpos hρt hh ⟨ζ₁, ζ₂, hne'⟩ hlim
  have hmark' : ∀ (ζ : ℂ) (i : Fin n), h ζ = F.F.mark i b → ∃ ζs : ℕ → ℂ, Tendsto ζs atTop (𝓝 ζ) ∧
      ∀ᶠ l in atTop, f (κ l) (w' l + (ρ l : ℂ) * ζs l) = F.F.mark i (c (Kf (κ l))) := hmark
  -- 第六步：把极限提升到 `(F.obj b).val.curve.N`
  have hexs : ∀ ζ : ℂ, ∃ s : (F.geom.norm b).surface.carrier, ((F.geom.norm b).ν s).val = h ζ :=
    fun ζ => ((F.geom.norm b).onto ⟨h ζ, (hproj ζ).1⟩).imp fun s hs => congrArg Subtype.val hs
  choose s hs using hexs
  have hsh := lift_holomorphic g n F b h s univ isOpen_univ hh.contMDiffOn
    (fun w _ => (hproj w).2) (fun w _ => hs w)
  have hμσ : ∀ ζ, mu F b ((F.norm b).symm (s ζ)) = h ζ := by
    intro ζ
    rw [mu_eq, (F.norm b).apply_symm_apply]
    exact hs ζ
  have hσ'h : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => (F.norm b).symm (s ζ)) :=
    (F.norm b).symm.contMDiff.comp (contMDiffOn_univ.mp hsh)
  have hσ'inj : Function.Injective (fun ζ => (F.norm b).symm (s ζ)) := by
    intro ζ₁ ζ₂ hq
    have hq' : (F.norm b).symm (s ζ₁) = (F.norm b).symm (s ζ₂) := hq
    apply hinj
    rw [← hμσ ζ₁, ← hμσ ζ₂, hq']
  have hm : ∀ (ζ : ℂ) (i : Fin n), (F.obj b).val.curve.ν ((F.norm b).symm (s ζ)) =
      (F.obj b).val.mark i → h ζ = F.F.mark i b := by
    intro ζ i hi
    rw [← hμσ ζ]
    show (F.realise b ((F.obj b).val.curve.ν ((F.norm b).symm (s ζ)))).val = F.F.mark i b
    rw [hi, F.mark b i]
  have hσ'nb : ∀ ζ, (F.norm b).symm (s ζ) ∉ (F.obj b).val.curve.branchPoints := fun ζ =>
    (mem_branch_iff F b _).not.2 (by rw [hμσ]; exact fun h => h (hproj ζ).2)
  refine no_injective_entire_curve g n (F.obj b) (fun ζ => (F.norm b).symm (s ζ)) hσ'h hσ'inj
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

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity
