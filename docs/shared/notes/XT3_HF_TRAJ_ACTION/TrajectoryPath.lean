import ImplicitAtlas.Specs.Full.HF.StableTrajectories

set_option synthInstance.maxHeartbeats 200000

/-!
# Path-connectedness of intermediate orbits along a Floer trajectory

Uses the continuous extension `mainSphereHomeo` of `T.cylinder i (T.main i)` on `AN.RiemannSphere`
together with `TendstoLoopUniformly` at the negative and positive punctures to construct a
continuous path in `X` joining the basepoints of all intermediate asymptotic orbits along any
`FloerTrajectory σ γm γp k`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.TrajectoryPath

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

private theorem tendsto_coclosedCompact_of_norm_atTop {α : Type*} {l : Filter α}
    {g : α → ℂ} (hnorm : Tendsto (fun x => ‖g x‖) l atTop) :
    Tendsto g l (coclosedCompact ℂ) := by
  rw [coclosedCompact_eq_cocompact, Filter.cocompact]
  refine Filter.tendsto_iInf.mpr fun K => Filter.tendsto_iInf.mpr fun hK =>
    Filter.tendsto_principal.mpr ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  filter_upwards [hnorm.eventually_gt_atTop R] with x hx hxK
  have hle : ‖g x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hxK
  linarith only [hx, hle]

private theorem tendsto_div_one_sub_atTop {s : unitInterval} (hs1 : (s : ℝ) = 1) :
    Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ))) (𝓝[≠] s) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hM : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h2M : 0 < 2 * max B 1 := by positivity
  have hε : 0 < 1 / (2 * max B 1) := by positivity
  have hopen : {u : unitInterval | 1 - 1 / (2 * max B 1) < (u : ℝ) ∧ (1 / 2 : ℝ) < (u : ℝ)} ∈ 𝓝 s := by
    refine ((isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_const continuous_subtype_val)).mem_nhds ?_
    change 1 - 1 / (2 * max B 1) < (s : ℝ) ∧ (1 / 2 : ℝ) < (s : ℝ)
    rw [hs1]
    constructor <;> linarith only [hε]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with u hu ⟨huM, hu2⟩
  have hne : (u : ℝ) ≠ 1 := fun h =>
    (Set.mem_compl_singleton_iff.mp hu) (Subtype.ext (h.trans hs1.symm))
  have hpos : 0 < 1 - (u : ℝ) := sub_pos.mpr (lt_of_le_of_ne u.2.2 hne)
  rw [le_div_iff₀ hpos]
  have hle : 1 - (u : ℝ) < 1 / (2 * max B 1) := by linarith only [huM]
  have hB : B ≤ max B 1 := le_max_left B 1
  have hmul : max B 1 * (1 - (u : ℝ)) < max B 1 * (1 / (2 * max B 1)) :=
    mul_lt_mul_of_pos_left hle hM
  have hhalf : max B 1 * (1 / (2 * max B 1)) = 1 / 2 := by
    have hneM : max B 1 ≠ 0 := hM.ne'
    field_simp [hneM]
    ring
  have hBmul : B * (1 - (u : ℝ)) ≤ max B 1 * (1 - (u : ℝ)) :=
    mul_le_mul_of_nonneg_right hB hpos.le
  linarith only [hBmul, hmul, hhalf, hu2]

private theorem tendsto_zero_of_tendstoLoopUniformly {U : AN.Cylinder → X}
    {γ : AN.AngleCircle → X} {l : Filter ℝ}
    (h : AN.TendstoLoopUniformly U γ l) :
    Tendsto (fun s : ℝ => U ((0 : AN.AngleCircle), s)) l (𝓝 (γ 0)) := by
  rw [tendsto_nhds]
  intro V hV hγV
  let W : Set (X × AN.AngleCircle) := (V ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(0 : AN.AngleCircle)}ᶜ))
  have hW_open : IsOpen W :=
    (hV.prod isOpen_univ).union (isOpen_univ.prod isClosed_singleton.isOpen_compl)
  have hW_mem : ∀ t : AN.AngleCircle, (γ t, t) ∈ W := by
    intro t
    by_cases ht : t = 0
    · subst ht; exact Or.inl ⟨hγV, trivial⟩
    · exact Or.inr ⟨trivial, ht⟩
  filter_upwards [h W hW_open hW_mem] with s hs
  rcases hs 0 with ⟨hU, _⟩ | ⟨_, hne⟩
  · exact hU
  · exact absurd rfl hne

private def mainSphereHomeo {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    AN.RiemannSphere ≃ₜ AN.RiemannSphere := by
  let f : AN.RiemannSphere → AN.RiemannSphere := fun x =>
    if x = T.negEnd i then OnePoint.some 0
    else if x = T.posEnd i then OnePoint.infty
    else OnePoint.some (T.cylinder i (T.main i) x).coord
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      dsimp only [f] at hxy
      by_cases hx0 : x = T.negEnd i <;> by_cases hy0 : y = T.negEnd i
      · exact hx0.trans hy0.symm
      · rw [if_pos hx0, if_neg hy0] at hxy
        split_ifs at hxy with hy1
        · exact absurd hxy (OnePoint.coe_ne_infty _)
        · exact absurd (Option.some.inj hxy).symm (AN.Cylinder.coord_ne_zero _)
      · rw [if_neg hx0, if_pos hy0] at hxy
        split_ifs at hxy with hx1
        · exact absurd hxy (OnePoint.infty_ne_coe _)
        · exact absurd (Option.some.inj hxy) (AN.Cylinder.coord_ne_zero _)
      · rw [if_neg hx0, if_neg hy0] at hxy
        by_cases hx1 : x = T.posEnd i <;> by_cases hy1 : y = T.posEnd i
        · exact hx1.trans hy1.symm
        · rw [if_pos hx1, if_neg hy1] at hxy; exact absurd hxy (OnePoint.infty_ne_coe _)
        · rw [if_neg hx1, if_pos hy1] at hxy; exact absurd hxy (OnePoint.coe_ne_infty _)
        · rw [if_neg hx1, if_neg hy1] at hxy
          have hc := AN.Cylinder.coord_injective (Option.some.inj hxy)
          have hsub : (⟨x, hx0, hx1⟩ : {z // z ≠ T.negEnd i ∧ z ≠ T.posEnd i}) = ⟨y, hy0, hy1⟩ :=
            (T.cylinder_main_bijective i).1 hc
          exact congrArg Subtype.val hsub
    · intro w
      induction w using OnePoint.rec with
      | infty =>
        refine ⟨T.posEnd i, ?_⟩
        dsimp only [f]
        rw [if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]
      | coe z =>
        by_cases hz : z = 0
        · subst hz; exact ⟨T.negEnd i, by dsimp only [f]; rw [if_pos rfl]⟩
        · obtain ⟨⟨x, hx0, hx1⟩, hx⟩ := (T.cylinder_main_bijective i).2 (AN.Cylinder.ofC z)
          dsimp only at hx
          refine ⟨x, ?_⟩
          dsimp only [f]
          rw [if_neg hx0, if_neg hx1, hx, AN.Cylinder.coord_ofC hz]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = T.negEnd i
    · subst hx0
      have hval : f (T.negEnd i) = OnePoint.some 0 := by dsimp only [f]; rw [if_pos rfl]
      refine continuousWithinAt_compl_self.mp ?_
      rw [ContinuousWithinAt, hval]
      have hnorm : Tendsto (fun z => ‖(T.cylinder i (T.main i) z).coord‖)
          (𝓝[≠] T.negEnd i) (𝓝 0) := by
        have hre : ∀ z, ‖(T.cylinder i (T.main i) z).coord‖ =
            Real.exp (T.cylinder i (T.main i) z).2 := by
          intro z
          rcases h : T.cylinder i (T.main i) z with ⟨t, s⟩
          obtain ⟨t', rfl⟩ := Quotient.exists_rep t
          rw [AN.Cylinder.coord_mk, Complex.norm_eq_abs, Complex.abs_exp]
          simp
        simp_rw [hre]
        exact Real.tendsto_exp_atBot.comp (T.cylinder_tendsto_neg i)
      have h0 : Tendsto (fun z => (T.cylinder i (T.main i) z).coord)
          (𝓝[≠] T.negEnd i) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      have h1 : Tendsto (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord)
          (𝓝[≠] T.negEnd i) (𝓝 (OnePoint.some 0)) :=
        (OnePoint.continuous_coe.tendsto 0).comp h0
      refine h1.congr' ?_
      have hne_nhds : {T.posEnd i}ᶜ ∈ 𝓝 (T.negEnd i) :=
        isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_nhds] with z hz0 hz1
      dsimp only [f]
      rw [if_neg (Set.mem_compl_singleton_iff.mp hz0), if_neg (Set.mem_compl_singleton_iff.mp hz1)]
    · by_cases hx1 : x = T.posEnd i
      · subst hx1
        have hval : f (T.posEnd i) = OnePoint.infty := by
          dsimp only [f]; rw [if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]
        refine continuousWithinAt_compl_self.mp ?_
        rw [ContinuousWithinAt, hval]
        have hnorm : Tendsto (fun z => ‖(T.cylinder i (T.main i) z).coord‖)
            (𝓝[≠] T.posEnd i) atTop := by
          have hre : ∀ z, ‖(T.cylinder i (T.main i) z).coord‖ =
              Real.exp (T.cylinder i (T.main i) z).2 := by
            intro z
            rcases h : T.cylinder i (T.main i) z with ⟨t, s⟩
            obtain ⟨t', rfl⟩ := Quotient.exists_rep t
            rw [AN.Cylinder.coord_mk, Complex.norm_eq_abs, Complex.abs_exp]
            simp
          simp_rw [hre]
          exact Real.tendsto_exp_atTop.comp (T.cylinder_tendsto_pos i)
        have hcob : Tendsto (fun z => (T.cylinder i (T.main i) z).coord)
            (𝓝[≠] T.posEnd i) (coclosedCompact ℂ) :=
          tendsto_coclosedCompact_of_norm_atTop hnorm
        have h1 : Tendsto (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord)
            (𝓝[≠] T.posEnd i) (𝓝 OnePoint.infty) :=
          (OnePoint.tendsto_coe_infty (X := ℂ)).comp hcob
        refine h1.congr' ?_
        have hne_nhds : {T.negEnd i}ᶜ ∈ 𝓝 (T.posEnd i) :=
          isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i).symm
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_nhds] with z hz1 hz0
        dsimp only [f]
        rw [if_neg (Set.mem_compl_singleton_iff.mp hz0), if_neg (Set.mem_compl_singleton_iff.mp hz1)]
      · have hdom_eq : AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) =
            ({T.negEnd i, T.posEnd i} : Set AN.RiemannSphere)ᶜ := by
          rw [AN.cylinderDomain, if_pos rfl]
        have hdom_open : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i)) := by
          rw [hdom_eq]
          exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hx_dom : x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) := by
          rw [hdom_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hx0, hx1⟩
        have hcont_coord : ContinuousAt (fun z => (T.cylinder i (T.main i) z).coord) x :=
          ((T.cylinder_holomorphic i (T.main i) (T.main_piece i)).continuousOn.continuousAt
            (hdom_open.mem_nhds hx_dom))
        have h1 : ContinuousAt (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord) x :=
          OnePoint.continuous_coe.continuousAt.comp hcont_coord
        refine h1.congr ?_
        filter_upwards [hdom_open.mem_nhds hx_dom] with z hz
        rw [hdom_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        dsimp only [f]
        rw [if_neg hz.1, if_neg hz.2]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

private theorem joined_piece_ends {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (t : FloerTrajectory σ γm γp k) (i : Fin k) :
    Joined ((t.building.orbit i.castSucc).loop 0) ((t.building.orbit i.succ).loop 0) := by
  let F := mainSphereHomeo t.tree i
  let r : unitInterval → AN.RiemannSphere := fun s =>
    if (s : ℝ) = 1 then OnePoint.infty
    else OnePoint.some (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ)
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs1 : (s : ℝ) = 1
    · have hval : r s = OnePoint.infty := by simp only [r, if_pos hs1]
      refine continuousWithinAt_compl_self.mp ?_
      rw [ContinuousWithinAt, hval]
      have hdiv_top : Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ)))
          (𝓝[≠] s) atTop := tendsto_div_one_sub_atTop hs1
      have hnorm : Tendsto (fun u : unitInterval => ‖(((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ)‖)
          (𝓝[≠] s) atTop := by
        refine hdiv_top.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hne : (u : ℝ) ≠ 1 := fun h =>
          (Set.mem_compl_singleton_iff.mp hu) (Subtype.ext (h.trans hs1.symm))
        have hnn : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) :=
          div_nonneg u.2.1 (sub_pos.mpr (lt_of_le_of_ne u.2.2 hne)).le
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      have hcob : Tendsto (fun u : unitInterval => (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ))
          (𝓝[≠] s) (coclosedCompact ℂ) :=
        tendsto_coclosedCompact_of_norm_atTop hnorm
      refine ((OnePoint.tendsto_coe_infty (X := ℂ)).comp hcob).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne : (u : ℝ) ≠ 1 := fun h =>
        (Set.mem_compl_singleton_iff.mp hu) (Subtype.ext (h.trans hs1.symm))
      dsimp only [r, Function.comp_apply]
      rw [if_neg hne]
    · have hopen : IsOpen {u : unitInterval | (u : ℝ) ≠ 1} :=
        isOpen_compl_singleton.preimage continuous_subtype_val
      have hcont : ContinuousAt
          (fun u : unitInterval => OnePoint.some (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ)) s := by
        refine OnePoint.continuous_coe.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.comp ?_)
        exact continuous_subtype_val.continuousAt.div
          (continuous_const.sub continuous_subtype_val).continuousAt (sub_ne_zero.mpr (Ne.symm hs1))
      refine hcont.congr ?_
      filter_upwards [hopen.mem_nhds hs1] with u hu
      simp only [r, if_neg hu]
  have hF_neg : F (t.tree.negEnd i) = OnePoint.some 0 := by
    change (if t.tree.negEnd i = t.tree.negEnd i then OnePoint.some 0 else _) = OnePoint.some 0
    rw [if_pos rfl]
  have hF_pos : F (t.tree.posEnd i) = OnePoint.infty := by
    change (if t.tree.posEnd i = t.tree.negEnd i then _ else if t.tree.posEnd i = t.tree.posEnd i
      then OnePoint.infty else _) = OnePoint.infty
    rw [if_neg (t.tree.negEnd_ne_posEnd i).symm, if_pos rfl]
  have hray_in : ∀ s : unitInterval, (s : ℝ) ≠ 0 → (s : ℝ) ≠ 1 →
      F.symm (r s) ≠ t.tree.negEnd i ∧ F.symm (r s) ≠ t.tree.posEnd i ∧
      t.tree.cylinder i (t.tree.main i) (F.symm (r s)) =
        ((0 : AN.AngleCircle), Real.log ((s : ℝ) / (1 - (s : ℝ)))) := by
    intro s hs0 hs1
    have hpos : 0 < (s : ℝ) / (1 - (s : ℝ)) :=
      div_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (sub_pos.mpr (lt_of_le_of_ne s.2.2 hs1))
    have hne0 : (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hne_neg : F.symm (r s) ≠ t.tree.negEnd i := by
      intro h
      have h' := congrArg F h
      rw [Homeomorph.apply_symm_apply, hF_neg] at h'
      simp only [r, if_neg hs1] at h'
      exact hne0 (Option.some.inj h')
    have hne_pos : F.symm (r s) ≠ t.tree.posEnd i := by
      intro h
      have h' := congrArg F h
      rw [Homeomorph.apply_symm_apply, hF_pos] at h'
      simp only [r, if_neg hs1] at h'
      exact OnePoint.coe_ne_infty _ h'
    refine ⟨hne_neg, hne_pos, ?_⟩
    have hFapp : F (F.symm (r s)) = r s := F.apply_symm_apply (r s)
    change (if F.symm (r s) = t.tree.negEnd i then _ else if F.symm (r s) = t.tree.posEnd i
      then _ else OnePoint.some (t.tree.cylinder i (t.tree.main i) (F.symm (r s))).coord) = r s
      at hFapp
    rw [if_neg hne_neg, if_neg hne_pos] at hFapp
    have hFapp' : OnePoint.some (t.tree.cylinder i (t.tree.main i) (F.symm (r s))).coord =
        OnePoint.some (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ) := by
      simpa only [r, if_neg hs1] using hFapp
    apply AN.Cylinder.coord_injective
    have h0 : (0 : AN.AngleCircle) = ((0 : ℝ) : AN.AngleCircle) := rfl
    rw [Option.some.inj hFapp', h0, AN.Cylinder.coord_mk, Complex.ofReal_zero, zero_mul, add_zero,
      ← Complex.ofReal_exp, Real.exp_log hpos]
  let γ_path : unitInterval → X := fun s =>
    if (s : ℝ) = 0 then (t.building.orbit i.castSucc).loop 0
    else if (s : ℝ) = 1 then (t.building.orbit i.succ).loop 0
    else t.building.map i (t.tree.main i) (F.symm (r s))
  have hmain_eq : ∀ s : unitInterval, (s : ℝ) ≠ 0 → (s : ℝ) ≠ 1 →
      γ_path s = t.tree.mainCylinderMap t.building.map i
        ((0 : AN.AngleCircle), Real.log ((s : ℝ) / (1 - (s : ℝ)))) := by
    intro s hs0 hs1
    obtain ⟨hne_neg, hne_pos, hcyl⟩ := hray_in s hs0 hs1
    simp only [γ_path, if_neg hs0, if_neg hs1, AN.FloerCylinderTree.mainCylinderMap]
    congr 1
    have hsub : (t.tree.mainEquiv i).symm ((0 : AN.AngleCircle), Real.log ((s : ℝ) / (1 - (s : ℝ)))) =
        ⟨F.symm (r s), hne_neg, hne_pos⟩ :=
      (t.tree.mainEquiv i).injective (by
        rw [Equiv.apply_symm_apply]
        exact hcyl.symm)
    exact congrArg Subtype.val hsub.symm
  have hcont_path : Continuous γ_path := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs0 : (s : ℝ) = 0
    · have hval : γ_path s = (t.building.orbit i.castSucc).loop 0 := by
        simp only [γ_path, if_pos hs0]
      refine continuousWithinAt_compl_self.mp ?_
      rw [ContinuousWithinAt, hval]
      have hlog : Tendsto (fun u : unitInterval => Real.log ((u : ℝ) / (1 - (u : ℝ))))
          (𝓝[≠] s) atBot := by
        have hdiv : Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ)))
            (𝓝[≠] s) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : (0 : ℝ) / (1 - 0) = 0 := by norm_num
            rw [← h0, ← hs0]
            exact (continuous_subtype_val.continuousAt.div
              (continuous_const.sub continuous_subtype_val).continuousAt
              (by rw [hs0]; norm_num)).tendsto.mono_left nhdsWithin_le_nhds
          · have hlt1 : {u : unitInterval | (u : ℝ) < 1} ∈ 𝓝 s :=
              (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
                (show (s : ℝ) < 1 by rw [hs0]; norm_num)
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with u hu hu1
            have hne0 : (u : ℝ) ≠ 0 := fun h =>
              (Set.mem_compl_singleton_iff.mp hu) (Subtype.ext (h.trans hs0.symm))
            exact div_pos (lt_of_le_of_ne u.2.1 (Ne.symm hne0)) (sub_pos.mpr hu1)
        rw [Filter.tendsto_atBot]
        intro B
        have hexp : 0 < Real.exp B := Real.exp_pos B
        have hmem : Set.Ioo (0 : ℝ) (Real.exp B) ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp B), isOpen_Iio, hexp,
            fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
        filter_upwards [hdiv hmem] with u ⟨hpos, hlt⟩
        exact ((Real.log_lt_iff_lt_exp hpos).mpr hlt).le
      have hlim := (tendsto_zero_of_tendstoLoopUniformly (t.building.asymptotic_neg i)).comp hlog
      have hloop0 : (t.building.orbit i.castSucc).angleLoop 0 =
          (t.building.orbit i.castSucc).loop 0 := by
        simp [AN.FloerCappedOrbit.angleLoop]
      rw [hloop0] at hlim
      refine hlim.congr' ?_
      have hlt1 : {u : unitInterval | (u : ℝ) < 1} ∈ 𝓝 s :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
          (show (s : ℝ) < 1 by rw [hs0]; norm_num)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with u hu hu1
      have hne0 : (u : ℝ) ≠ 0 := fun h =>
        (Set.mem_compl_singleton_iff.mp hu) (Subtype.ext (h.trans hs0.symm))
      exact (hmain_eq u hne0 (ne_of_lt hu1)).symm
    · by_cases hs1 : (s : ℝ) = 1
      · have hval : γ_path s = (t.building.orbit i.succ).loop 0 := by
          simp only [γ_path, if_neg hs0, if_pos hs1]
        refine continuousWithinAt_compl_self.mp ?_
        rw [ContinuousWithinAt, hval]
        have hdiv : Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ)))
            (𝓝[≠] s) atTop := tendsto_div_one_sub_atTop hs1
        have hlog : Tendsto (fun u : unitInterval => Real.log ((u : ℝ) / (1 - (u : ℝ))))
            (𝓝[≠] s) atTop := Real.tendsto_log_atTop.comp hdiv
        have hlim := (tendsto_zero_of_tendstoLoopUniformly (t.building.asymptotic_pos i)).comp hlog
        have hloop0 : (t.building.orbit i.succ).angleLoop 0 =
            (t.building.orbit i.succ).loop 0 := by
          simp [AN.FloerCappedOrbit.angleLoop]
        rw [hloop0] at hlim
        refine hlim.congr' ?_
        have hgt0 : {u : unitInterval | (0 : ℝ) < (u : ℝ)} ∈ 𝓝 s :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds
            (show (0 : ℝ) < (s : ℝ) by rw [hs1]; norm_num)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgt0] with u hu hu0
        have hne1 : (u : ℝ) ≠ 1 := fun h =>
          (Set.mem_compl_singleton_iff.mp hu) (Subtype.ext (h.trans hs1.symm))
        exact (hmain_eq u (ne_of_gt hu0) hne1).symm
      · have hopen : IsOpen {u : unitInterval | (u : ℝ) ≠ 0 ∧ (u : ℝ) ≠ 1} :=
          (isOpen_compl_singleton.preimage continuous_subtype_val).inter
            (isOpen_compl_singleton.preimage continuous_subtype_val)
        have hdom_eq : AN.cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd i
            (t.tree.main i) = ({t.tree.negEnd i, t.tree.posEnd i} : Set AN.RiemannSphere)ᶜ := by
          rw [AN.cylinderDomain, if_pos rfl]
        have hdom_open : IsOpen (AN.cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd i
            (t.tree.main i)) := by
          rw [hdom_eq]
          exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
        obtain ⟨hne_neg, hne_pos, _⟩ := hray_in s hs0 hs1
        have hx_dom : F.symm (r s) ∈ AN.cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd i
            (t.tree.main i) := by
          rw [hdom_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hne_neg, hne_pos⟩
        have hmap_cont : ContinuousAt (t.building.map i (t.tree.main i)) (F.symm (r s)) :=
          (t.building.map_smooth i (t.tree.main i) (t.tree.main_piece i)).continuousOn.continuousAt
            (hdom_open.mem_nhds hx_dom)
        have hcomp : ContinuousAt (fun u : unitInterval =>
            t.building.map i (t.tree.main i) (F.symm (r u))) s :=
          ContinuousAt.comp (g := t.building.map i (t.tree.main i)) (f := fun u => F.symm (r u))
            hmap_cont (F.symm.continuous.comp hr_cont).continuousAt
        refine hcomp.congr ?_
        filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with u ⟨hu0, hu1⟩
        simp only [γ_path, if_neg hu0, if_neg hu1]
  refine ⟨⟨⟨γ_path, hcont_path⟩, ?_, ?_⟩⟩
  · change (if (0 : ℝ) = 0 then (t.building.orbit i.castSucc).loop 0 else _) = _
    rw [if_pos rfl]
  · change (if (1 : ℝ) = 0 then _ else if (1 : ℝ) = 1 then (t.building.orbit i.succ).loop 0 else _) = _
    rw [if_neg one_ne_zero, if_pos rfl]

private theorem cast_orbit_loop {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v w : Fin (n + 1)} (h : v = w) (γ : σ.Orbit v) :
    (cast (congrArg σ.Orbit h) γ).loop 0 = γ.loop 0 := by
  subst h; rfl

/-- Every intermediate asymptotic orbit along a Floer trajectory lies in the same path component
of `X` as the negative endpoint orbit `γm`. -/
theorem joined_orbit_of_trajectory {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (t : FloerTrajectory σ γm γp k) (j : Fin (k + 1)) :
    Joined (γm.loop 0) ((t.building.orbit j).loop 0) := by
  have hfirst : (t.building.orbit 0).loop 0 = γm.loop 0 :=
    (cast_orbit_loop t.line.first (t.building.orbit 0)).symm.trans
      (congrArg (fun γ : σ.Orbit 0 => γ.loop 0) t.building.orbit_first)
  rw [← hfirst]
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => exact Joined.refl _
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt_succ hj
    exact (ih (Nat.lt_trans hm (Nat.lt_succ_self k))).trans (joined_piece_ends t ⟨m, hm⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.TrajectoryPath
end
