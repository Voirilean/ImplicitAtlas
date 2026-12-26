import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Coord

/-!
# Standard neighbourhoods and descending cells
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

theorem mem_ball_pair {k l : ℕ} {a : Fin k → ℝ} {v : Fin l → ℝ} {r : ℝ} (ha : ‖a‖ < r)
    (hv : ‖v‖ < r) : (a, v) ∈ ball (0 : Model k l) r := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt ha hv

/-- Coordinates, radius, energy window and cell level at a critical point. -/
structure Std (F : GradientFlow J f) (p : X) (k l : ℕ) (W : Set X) where
  C : CritChart F p k l
  ρ : ℝ
  ρ_pos : 0 < ρ
  δ : ℝ
  δ_pos : 0 < δ
  c : ℝ
  box : ∀ z : Model k l, ‖z‖ ≤ ρ → z ∈ C.e.target ∧ C.e.symm z ∈ W
  cont : ContinuousOn (fun a : Fin k → ℝ => f (C.e.symm (a, 0))) (closedBall 0 ρ)
  anti : ∀ θ : Fin k → ℝ, ‖θ‖ = 1 →
    StrictAntiOn (fun t : ℝ => f (C.e.symm (t • θ, 0))) (Icc 0 ρ)
  mono : ∀ v : Fin l → ℝ, ‖v‖ ≤ ρ → ∀ t ∈ Icc (0:ℝ) 1,
    f (C.e.symm (0, t • v)) ≤ f (C.e.symm (0, v))
  lt_sphere : ∀ a : Fin k → ℝ, ‖a‖ = ρ → f (C.e.symm (a, 0)) < c
  c_lt : c < f p
  lower : ∀ q ∈ criticalLocus E f, f q < f p → f q < c
  gap_u : ∀ y ∈ unstable F p, f y < f p + δ → ∃ z : Model k l, ‖z‖ < ρ ∧ y = C.e.symm z
  gap_s : ∀ y ∈ stable F p, c ≤ f y → ∃ z : Model k l, ‖z‖ < ρ ∧ y = C.e.symm z

theorem exists_std (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) (k l : ℕ)
    (hk : morseIndex E f p = k) (hkl : k + l = Module.finrank ℝ E) (W : Set X) (hW : IsOpen W)
    (hpW : p ∈ W) (hWc : closure W ∩ criticalLocus E f ⊆ {p}) : Nonempty (Std F p k l W) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  have hB := basics F hMS
  have hf := hB.smooth
  obtain ⟨C⟩ := exists_coord hMS hp k l hk hkl
  -- the chart box inside `W`
  have h0t : (0 : Model k l) ∈ C.e.target := C.zero_mem
  have hbox : ∀ᶠ z in 𝓝 (0 : Model k l), z ∈ C.e.target ∧ C.e.symm z ∈ W := by
    have h1 := C.e.open_target.mem_nhds h0t
    have h2 : C.e.symm ⁻¹' W ∈ 𝓝 (0 : Model k l) :=
      (C.e.continuousAt_symm h0t).preimage_mem_nhds
        (by rw [C.symm_zero]; exact hW.mem_nhds hpW)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  obtain ⟨r1, hr1, hbox1⟩ := nhds_basis_closedBall.mem_iff.mp hbox
  -- radial monotonicity along the descending slice
  obtain ⟨Ug, hUg, h0g, htg, hcg, hdg, hhg⟩ :=
    C.hess_slice hf hp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin l → ℝ))
  obtain ⟨Uh, hUh, h0h, hth, hch, hdh, hhh⟩ :=
    C.hess_slice hf hp (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin l → ℝ))
  have hsign := hess_sign hMS hp
  have hd0 : ∀ z : Model k l, C.d p (C.ds 0 z) = z := by
    intro z
    have h := C.d_ds h0t z
    rwa [C.symm_zero] at h
  have hds0 : ∀ z : Model k l, z ≠ 0 → C.ds 0 z ≠ 0 := by
    intro z hz h
    apply hz
    rw [← hd0 z, h, map_zero]
  have hps : p ∈ stable F p := crit_stable hB hp
  have hpu : p ∈ unstable F p := crit_unstable hB hp
  have hneg : ∀ θ : Fin k → ℝ, θ ≠ 0 →
      fderiv ℝ (fderiv ℝ (fun a : Fin k → ℝ => f (C.e.symm (a, 0)))) 0 θ θ < 0 := by
    intro θ hθ
    have h := hhg θ θ
    simp only [ContinuousLinearMap.inl_apply] at h
    rw [h]
    refine hsign.1 _ ?_ (hds0 _ fun h => hθ (congrArg Prod.fst h))
    refine (C.ker_snd hMS hp hk hkl C.mem hps _).mp ?_
    rw [hd0]
  have hpos : ∀ v : Fin l → ℝ, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun v : Fin l → ℝ => f (C.e.symm (0, v)))) 0 v v := by
    intro v hv
    have h := hhh v v
    simp only [ContinuousLinearMap.inr_apply] at h
    rw [h]
    refine hsign.2 _ ?_ (hds0 _ fun h => hv (congrArg Prod.snd h))
    refine (C.ker_fst hMS hp hk hkl C.mem hpu _).mp ?_
    rw [hd0]
  simp only [ContinuousLinearMap.inl_apply] at hcg hdg
  simp only [ContinuousLinearMap.inr_apply] at hch hdh
  obtain ⟨r2, hr2, hsub2, hanti2⟩ :=
    ray_anti (fun a : Fin k → ℝ => f (C.e.symm (a, 0))) Ug hUg h0g hcg hdg hneg
  have hch' : ContDiffOn ℝ 2 (fun v : Fin l → ℝ => -f (C.e.symm (0, v))) Uh := hch.neg
  have hfd : fderiv ℝ (fun v : Fin l → ℝ => -f (C.e.symm (0, v))) =
      fun v => -fderiv ℝ (fun v : Fin l → ℝ => f (C.e.symm (0, v))) v := by
    funext v
    rw [fderiv_neg]
  obtain ⟨r3, hr3, hsub3, hanti3⟩ :=
    ray_anti (fun v : Fin l → ℝ => -f (C.e.symm (0, v))) Uh hUh h0h hch'
      (by rw [hfd]; simp only [hdh, neg_zero]) (by
        intro v hv
        rw [hfd, fderiv_neg]
        simp only [ContinuousLinearMap.neg_apply]
        have := hpos v hv
        linarith)
  set ρ := min r1 (min r2 r3) with hρ
  have hρ0 : 0 < ρ := lt_min hr1 (lt_min hr2 hr3)
  have hρ1 : ρ ≤ r1 := min_le_left _ _
  have hρ2 : ρ ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  have hboxρ : ∀ z : Model k l, ‖z‖ ≤ ρ → z ∈ C.e.target ∧ C.e.symm z ∈ W := fun z hz =>
    hbox1 (mem_closedBall_zero_iff.mpr (hz.trans hρ1))
  have hmap : MapsTo (fun a : Fin k → ℝ => ((a, 0) : Model k l)) (closedBall 0 ρ) C.e.target := by
    intro a ha
    refine (hboxρ _ ?_).1
    rw [Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.mp ha) (by rw [norm_zero]; exact hρ0.le)
  have hcont : ContinuousOn (fun a : Fin k → ℝ => f (C.e.symm (a, 0))) (closedBall 0 ρ) :=
    hf.continuous.comp_continuousOn (C.e.continuousOn_symm.comp
      (continuous_id.prod_mk continuous_const).continuousOn hmap)
  have hg0 : f (C.e.symm (0, 0)) = f p := by
    rw [show ((0, 0) : Model k l) = 0 from rfl, C.symm_zero]
  -- the neighbourhood `V` used for both energy gaps
  set V : Set X := C.e.symm '' ball (0 : Model k l) ρ with hV
  have hballt : ball (0 : Model k l) ρ ⊆ C.e.target := fun z hz =>
    (hboxρ z (mem_ball_zero_iff.mp hz).le).1
  have hVo : IsOpen V := C.e.isOpen_image_symm_of_subset_target isOpen_ball hballt
  have hpV : p ∈ V := ⟨0, mem_ball_self hρ0, C.symm_zero⟩
  have hVW : V ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hboxρ z (mem_ball_zero_iff.mp hz).le).2
  have hVc : closure V ∩ criticalLocus E f ⊆ {p} :=
    fun y hy => hWc ⟨closure_mono hVW hy.1, hy.2⟩
  obtain ⟨δ, hδ, hgu⟩ := gap_unstable hMS hp V hVo hpV hVc
  obtain ⟨η, hη, hgs⟩ := gap_stable hMS hp V hVo hpV hVc
  -- the level of the cell
  have hsph : ∀ a : Fin k → ℝ, ‖a‖ = ρ → f (C.e.symm (a, 0)) < f p := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at ha
      exact hρ0.ne ha
    have hn := norm_unit ha0
    have h := hanti2 _ hn (left_mem_Icc.mpr hr2.le) (show ρ ∈ Icc (0:ℝ) r2 from ⟨hρ0.le, hρ2⟩)
      hρ0
    simp only [zero_smul] at h
    have e : ρ • (‖a‖⁻¹ • a) = a := by
      rw [ha, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
    rw [e, hg0] at h
    exact h
  have hm : ∃ m < f p, ∀ a : Fin k → ℝ, ‖a‖ = ρ → f (C.e.symm (a, 0)) ≤ m := by
    rcases (sphere (0 : Fin k → ℝ) ρ).eq_empty_or_nonempty with h | h
    · refine ⟨f p - 1, by linarith, fun a ha => ?_⟩
      have : a ∈ sphere (0 : Fin k → ℝ) ρ := mem_sphere_zero_iff_norm.mpr ha
      rw [h] at this
      exact this.elim
    · obtain ⟨a, ha, hmax⟩ := (isCompact_sphere (0 : Fin k → ℝ) ρ).exists_isMaxOn h
        (hcont.mono sphere_subset_closedBall)
      exact ⟨_, hsph a (mem_sphere_zero_iff_norm.mp ha),
        fun b hb => hmax (mem_sphere_zero_iff_norm.mpr hb)⟩
  obtain ⟨m, hmf, hmb⟩ := hm
  have hlow : ∃ m' < f p, ∀ q ∈ criticalLocus E f, f q < f p → f q ≤ m' := by
    set T := f '' {q | q ∈ criticalLocus E f ∧ f q < f p} with hT
    have hTf : T.Finite := (hB.hfin.subset fun q hq => hq.1).image f
    rcases T.eq_empty_or_nonempty with h | h
    · refine ⟨f p - 1, by linarith, fun q hq hlt => ?_⟩
      have : f q ∈ T := ⟨q, ⟨hq, hlt⟩, rfl⟩
      rw [h] at this
      exact this.elim
    · obtain ⟨t, ht, hmax⟩ := Set.exists_max_image T id hTf h
      obtain ⟨q, hq, rfl⟩ := ht
      exact ⟨f q, hq.2, fun q' hq' hlt => hmax _ ⟨q', ⟨hq', hlt⟩, rfl⟩⟩
  obtain ⟨m', hm'f, hm'b⟩ := hlow
  set c := (max (max m m') (f p - η) + f p) / 2 with hc
  have hmax : max (max m m') (f p - η) < f p := max_lt (max_lt hmf hm'f) (by linarith)
  have hc1 : max (max m m') (f p - η) < c := by rw [hc]; linarith
  have hc2 : c < f p := by rw [hc]; linarith
  refine ⟨⟨C, ρ, hρ0, δ, hδ, c, hboxρ, hcont, fun θ hθ => ?_, fun v hv t ht => ?_,
    fun a ha => ?_, hc2, fun q hq hlt => ?_, fun y hy hlt => ?_, fun y hy hcy => ?_⟩⟩
  · exact (hanti2 θ hθ).mono (Icc_subset_Icc le_rfl hρ2)
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [smul_zero]
    have hn := norm_unit hv0
    have hmono := (hanti3 _ hn).antitoneOn
    have h1 : t * ‖v‖ ∈ Icc (0:ℝ) r3 :=
      ⟨mul_nonneg ht.1 (norm_nonneg v),
        (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans (hv.trans hρ3)⟩
    have h2 : ‖v‖ ∈ Icc (0:ℝ) r3 := ⟨norm_nonneg v, hv.trans hρ3⟩
    have h := hmono h1 h2 (mul_le_of_le_one_left (norm_nonneg v) ht.2)
    have e1 : (t * ‖v‖) • (‖v‖⁻¹ • v) = t • v := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), mul_one]
    have e2 : ‖v‖ • (‖v‖⁻¹ • v) = v := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
    simp only [e1, e2, neg_le_neg_iff] at h
    exact h
  · exact lt_of_le_of_lt ((hmb a ha).trans (le_max_left _ m' |>.trans (le_max_left _ _))) hc1
  · exact lt_of_le_of_lt ((hm'b q hq hlt).trans ((le_max_right m _).trans (le_max_left _ _))) hc1
  · obtain ⟨z, hz, hzy⟩ := hgu y hy hlt
    exact ⟨z, mem_ball_zero_iff.mp hz, hzy.symm⟩
  · have : f p - η < f y := lt_of_lt_of_le ((le_max_right _ _).trans_lt hc1) hcy
    obtain ⟨z, hz, hzy⟩ := hgs y hy this
    exact ⟨z, mem_ball_zero_iff.mp hz, hzy.symm⟩

namespace Std

variable {p : X} {k l : ℕ} {W : Set X} (S : Std F p k l W)

/-- The points of the slice `G = 0` with small energy. -/
def Kset : Set (Fin l → ℝ) := {v | ‖v‖ < S.ρ ∧ f (S.C.e.symm (0, v)) < f p + S.δ}

/-- The standard neighbourhood. -/
def B : Set X := S.C.e.source ∩ S.C.e ⁻¹' (ball 0 S.ρ ×ˢ S.Kset)

theorem Kset_star {v : Fin l → ℝ} (hv : v ∈ S.Kset) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • v ∈ S.Kset := by
  refine ⟨?_, lt_of_le_of_lt (S.mono v hv.1.le t ht) hv.2⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hv.1

theorem Kset_zero : (0 : Fin l → ℝ) ∈ S.Kset := by
  refine ⟨by rw [norm_zero]; exact S.ρ_pos, ?_⟩
  rw [show ((0, 0) : Model k l) = 0 from rfl, S.C.symm_zero]
  linarith [S.δ_pos]

theorem Kset_open (hf : Continuous f) : IsOpen S.Kset := by
  have h1 : ContinuousOn (fun v : Fin l → ℝ => f (S.C.e.symm (0, v))) (ball 0 S.ρ) := by
    refine hf.comp_continuousOn (S.C.e.continuousOn_symm.comp
      (continuous_const.prod_mk continuous_id).continuousOn fun v hv => (S.box _ ?_).1)
    rw [Prod.norm_def]
    exact max_le (by rw [norm_zero]; exact S.ρ_pos.le) (mem_ball_zero_iff.mp hv).le
  have h2 := h1.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := f p + S.δ))
  have e : S.Kset = ball 0 S.ρ ∩ (fun v => f (S.C.e.symm (0, v))) ⁻¹' Iio (f p + S.δ) := by
    ext v
    show ‖v‖ < S.ρ ∧ _ ↔ v ∈ ball 0 S.ρ ∧ _
    rw [mem_ball_zero_iff]
    rfl
  rw [e]
  exact h2

theorem B_open (hf : Continuous f) : IsOpen S.B :=
  S.C.e.continuousOn.isOpen_inter_preimage S.C.e.open_source (isOpen_ball.prod (S.Kset_open hf))

theorem mem_B : p ∈ S.B := by
  refine ⟨S.C.mem, ?_⟩
  rw [mem_preimage, S.C.zero]
  exact ⟨mem_ball_self S.ρ_pos, S.Kset_zero⟩

theorem B_sub : S.B ⊆ W := by
  rintro y ⟨hy, h1, h2⟩
  have h := (S.box (S.C.e y) (by
    rw [Prod.norm_def]
    exact max_le (mem_ball_zero_iff.mp h1).le h2.1.le)).2
  rwa [S.C.e.left_inv hy] at h

/-- The standard neighbourhood is invariant along its ascending slice. -/
theorem B_flow (hMS : IsMorseSmale F) {y : X} (hy : y ∈ S.B) (hu : y ∈ unstable F p) {t : ℝ}
    (ht : 0 ≤ t) : dflow F t y ∈ S.B := by
  have hB := basics F hMS
  obtain ⟨hys, h1, h2⟩ := hy
  have hG : (S.C.e y).1 = 0 := (S.C.unst y hys).mp hu
  have hfy : f y < f p + S.δ := by
    have h := h2.2
    have e : ((0, (S.C.e y).2) : Model k l) = S.C.e y := Prod.ext hG.symm rfl
    rwa [e, S.C.e.left_inv hys] at h
  have hu' : dflow F t y ∈ unstable F p :=
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh.unstable_flow F hu t
  have hft : f (dflow F t y) ≤ f y := by
    have h := (lflow hB).anti y ht
    have e : (lflow hB).ψ 0 y = y := (lflow hB).zero y
    simp only [e] at h
    exact h
  obtain ⟨z, hz, hzy⟩ := S.gap_u _ hu' (lt_of_le_of_lt hft hfy)
  have hzt : z ∈ S.C.e.target := (S.box z hz.le).1
  have hsrc : dflow F t y ∈ S.C.e.source := hzy ▸ S.C.e.map_target hzt
  have hez : S.C.e (dflow F t y) = z := by rw [hzy]; exact S.C.e.right_inv hzt
  have hz1 : z.1 = 0 := by rw [← hez]; exact (S.C.unst _ hsrc).mp hu'
  have hzn : ‖z.2‖ < S.ρ := lt_of_le_of_lt (le_max_right ‖z.1‖ ‖z.2‖) (by rwa [← Prod.norm_def])
  refine ⟨hsrc, ?_, ?_⟩
  · rw [hez, hz1]; exact mem_ball_self S.ρ_pos
  · rw [hez]
    refine ⟨hzn, ?_⟩
    have e : ((0, z.2) : Model k l) = z := Prod.ext hz1.symm rfl
    rw [e, ← hzy]
    exact lt_of_le_of_lt hft hfy

/-! ### The cell -/

variable (q : AffineBasis (Fin (k+1)) ℝ (Fin k → ℝ)) (hq : ∀ i, 0 < q.coord i 0)

/-- The radial data of the descending disc. -/
def star : Star (Fin k → ℝ) where
  g a := f (S.C.e.symm (a, 0))
  ρ := S.ρ
  c := S.c
  ρ_pos := S.ρ_pos
  cont := S.cont
  anti := S.anti
  lt_sphere := S.lt_sphere
  lt_zero := by
    show S.c < f (S.C.e.symm (0, 0))
    rw [show ((0, 0) : Model k l) = 0 from rfl, S.C.symm_zero]
    exact S.c_lt

include hq

/-- The parametrisation of the descending cell. -/
def cellPt (x : Fin k → ℝ) : X := S.C.e.symm (S.star.fwd q (clamp q x), 0)

theorem fwd_mem (x : Fin k → ℝ) :
    ((S.star.fwd q (clamp q x), 0) : Model k l) ∈ S.C.e.target := by
  refine (S.box _ ?_).1
  rw [Prod.norm_def]
  refine max_le (S.star.norm_fwd_lt q hq (gauge_clamp_le q hq x)).le ?_
  rw [norm_zero]; exact S.ρ_pos.le

theorem cellPt_cont : Continuous (S.cellPt q) := by
  refine S.C.e.continuousOn_symm.comp_continuous ?_ (fun x => S.fwd_mem q hq x)
  exact ((S.star.fwd_cont q hq).comp (clamp_cont q hq)).prod_mk continuous_const

theorem cellPt_src (x : Fin k → ℝ) : S.cellPt q x ∈ S.C.e.source :=
  S.C.e.map_target (S.fwd_mem q hq x)

theorem e_cellPt (x : Fin k → ℝ) :
    S.C.e (S.cellPt q x) = (S.star.fwd q (clamp q x), 0) :=
  S.C.e.right_inv (S.fwd_mem q hq x)

theorem cellPt_stable (x : Fin k → ℝ) : S.cellPt q x ∈ stable F p :=
  (S.C.st _ (S.cellPt_src q hq x)).mpr (by rw [S.e_cellPt q hq])

theorem cellPt_eq_iff (x : Fin k → ℝ) : S.cellPt q x = p ↔ x = 0 := by
  have hz : S.star.fwd q 0 = 0 := S.star.fwd_zero q hq
  have hc0 : clamp q (0 : Fin k → ℝ) = 0 := by rw [clamp, smul_zero]
  constructor
  · intro h
    have h1 := S.e_cellPt q hq x
    rw [h, S.C.zero] at h1
    have h2 : S.star.fwd q (clamp q x) = 0 := (congrArg Prod.fst h1).symm
    have h3 : clamp q x = 0 := by
      have := congrArg (S.star.bwd q) h2
      rw [S.star.bwd_fwd q hq] at this
      rw [this, Star.bwd, smul_zero]
    refine eq_of_clamp_eq q hq ?_ h3
    rw [gauge_zero q hq]; exact one_pos
  · rintro rfl
    unfold Std.cellPt
    rw [hc0, hz, show ((0, 0) : Model k l) = 0 from rfl, S.C.symm_zero]

theorem cellPt_level {x : Fin k → ℝ} (hx : gauge q x = 1) : f (S.cellPt q x) = S.c := by
  unfold Std.cellPt
  rw [clamp_of_le q hx.le]
  exact S.star.g_fwd_of_gauge q hq hx

/-- Every point of the descending set on the cell level is on the boundary of the cell. -/
theorem exists_cellPt {y : X} (hy : y ∈ stable F p) (hc : f y = S.c) :
    ∃ x : Fin k → ℝ, gauge q x = 1 ∧ S.cellPt q x = y := by
  obtain ⟨z, hz, hzy⟩ := S.gap_s y hy hc.ge
  have hzt : z ∈ S.C.e.target := (S.box z hz.le).1
  have hsrc : y ∈ S.C.e.source := hzy ▸ S.C.e.map_target hzt
  have hez : S.C.e y = z := by rw [hzy]; exact S.C.e.right_inv hzt
  have hz2 : z.2 = 0 := by rw [← hez]; exact (S.C.st y hsrc).mp hy
  have hzn : ‖z.1‖ < S.ρ := lt_of_le_of_lt (le_max_left ‖z.1‖ ‖z.2‖) (by rwa [← Prod.norm_def])
  have e : ((z.1, 0) : Model k l) = z := Prod.ext rfl hz2.symm
  have hg : S.star.g z.1 = S.star.c := by
    show f (S.C.e.symm (z.1, 0)) = S.c
    rw [e, ← hzy, hc]
  have h1 : gauge q (S.star.bwd q z.1) = 1 := S.star.gauge_bwd_eq q hq hzn.le hg
  refine ⟨S.star.bwd q z.1, h1, ?_⟩
  unfold Std.cellPt
  rw [clamp_of_le q h1.le, S.star.fwd_bwd q hq, e, ← hzy]

theorem cellPt_injective_on {x x' : Fin k → ℝ} (hx : gauge q x ≤ 1) (hx' : gauge q x' ≤ 1)
    (h : S.cellPt q x = S.cellPt q x') : x = x' := by
  have h1 := congrArg S.C.e h
  rw [S.e_cellPt q hq, S.e_cellPt q hq, clamp_of_le q hx, clamp_of_le q hx'] at h1
  have h2 := congrArg (S.star.bwd q) (congrArg Prod.fst h1)
  rwa [S.star.bwd_fwd q hq, S.star.bwd_fwd q hq] at h2

end Std

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
