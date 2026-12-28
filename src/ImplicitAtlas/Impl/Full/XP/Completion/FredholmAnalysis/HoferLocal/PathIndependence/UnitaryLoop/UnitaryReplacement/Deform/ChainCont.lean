import Mathlib

/-!
# Parameter-continuous `iteratedFDeriv` for smooth compositions and bilinear pairings
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology
open scoped ContDiff

theorem iteratedFDeriv_congr_of_eventuallyEq {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : F → E} {x : F} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  induction j generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    congr 1
    have hev : iteratedFDeriv ℝ j f =ᶠ[𝓝 x] iteratedFDeriv ℝ j g :=
      h.eventually_nhds.mono fun y hy => ih hy
    exact hev.fderiv_eq

theorem iteratedFDeriv_add_of_contDiffOn {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set F} (hU : IsOpen U) {f g : F → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (j : ℕ) {x : F} (hx : x ∈ U) :
    iteratedFDeriv ℝ j (fun y => f y + g y) x =
      iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x := by
  induction j generalizing x with
  | zero =>
    ext m; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    rw [← map_add]
    congr 1
    have hev : iteratedFDeriv ℝ j (fun y => f y + g y) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ j f y + iteratedFDeriv ℝ j g y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    rw [hev.fderiv_eq]
    have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := j)
        (by exact_mod_cast (le_top : (1 : ℕ∞) + j ≤ ⊤))).differentiableAt le_rfl
    have hdg : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) x :=
      ((hg.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := j)
        (by exact_mod_cast (le_top : (1 : ℕ∞) + j ≤ ⊤))).differentiableAt le_rfl
    exact fderiv_add hdf hdg

theorem continuousOn_iteratedFDeriv_fderiv_iff {Λ F E : Type*}
    [TopologicalSpace Λ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set Λ} {U : Set F} (g : Λ → F → E) (j : ℕ) :
    ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ j (fderiv ℝ (g p.1)) p.2) (S ×ˢ U) ↔
      ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ (j + 1) (g p.1) p.2) (S ×ˢ U) := by
  have heq : (fun p : Λ × F => iteratedFDeriv ℝ (j + 1) (g p.1) p.2) =
      (continuousMultilinearCurryRightEquiv' ℝ j F E).symm ∘
        (fun p : Λ × F => iteratedFDeriv ℝ j (fderiv ℝ (g p.1)) p.2) := by
    funext p
    rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have heq' : (fun p : Λ × F => iteratedFDeriv ℝ j (fderiv ℝ (g p.1)) p.2) =
      (continuousMultilinearCurryRightEquiv' ℝ j F E) ∘
        (fun p : Λ × F => iteratedFDeriv ℝ (j + 1) (g p.1) p.2) := by
    funext p
    rw [heq, Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  constructor
  · intro h
    rw [heq]
    exact (continuousMultilinearCurryRightEquiv' ℝ j F E).symm.continuous.comp_continuousOn h
  · intro h
    rw [heq']
    exact (continuousMultilinearCurryRightEquiv' ℝ j F E).continuous.comp_continuousOn h

theorem continuousOn_iteratedFDeriv_bilin {Λ F : Type}
    [TopologicalSpace Λ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set Λ} {U : Set F} (hU : IsOpen U) (j : ℕ) :
    ∀ {E₁ E₂ E₃ : Type}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
      (u : Λ → F → E₁) (v : Λ → F → E₂),
      (∀ a ∈ S, ContDiffOn ℝ ∞ (u a) U) →
      (∀ a ∈ S, ContDiffOn ℝ ∞ (v a) U) →
      (∀ m ≤ j, ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (u p.1) p.2) (S ×ˢ U)) →
      (∀ m ≤ j, ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (v p.1) p.2) (S ×ˢ U)) →
      ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ j (fun y => B (u p.1 y) (v p.1 y)) p.2)
        (S ×ˢ U) := by
  induction j with
  | zero =>
    intro E₁ E₂ E₃ _ _ _ _ _ _ B u v _ _ hu hv
    have hu0 : ContinuousOn (fun p : Λ × F => u p.1 p.2) (S ×ˢ U) := by
      have h := hu 0 le_rfl
      have heq : (fun p : Λ × F => u p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ F E₁) ∘
            (fun p : Λ × F => iteratedFDeriv ℝ 0 (u p.1) p.2) := by
        funext p; simp [continuousMultilinearCurryFin0, iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ F E₁).continuous.comp_continuousOn h
    have hv0 : ContinuousOn (fun p : Λ × F => v p.1 p.2) (S ×ˢ U) := by
      have h := hv 0 le_rfl
      have heq : (fun p : Λ × F => v p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ F E₂) ∘
            (fun p : Λ × F => iteratedFDeriv ℝ 0 (v p.1) p.2) := by
        funext p; simp [continuousMultilinearCurryFin0, iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ F E₂).continuous.comp_continuousOn h
    have hB : ContinuousOn (fun p : Λ × F => B (u p.1 p.2) (v p.1 p.2)) (S ×ˢ U) :=
      B.isBoundedBilinearMap.continuous.comp_continuousOn (hu0.prod hv0)
    have heq : (fun p : Λ × F => iteratedFDeriv ℝ 0 (fun y => B (u p.1 y) (v p.1 y)) p.2) =
        (continuousMultilinearCurryFin0 ℝ F E₃).symm ∘
          (fun p : Λ × F => B (u p.1 p.2) (v p.1 p.2)) := by
      funext p; ext m; simp [continuousMultilinearCurryFin0_symm_apply, iteratedFDeriv_zero_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ F E₃).symm.continuous.comp_continuousOn hB
  | succ j ih =>
    intro E₁ E₂ E₃ _ _ _ _ _ _ B u v hu_sm hv_sm hu hv
    refine (continuousOn_iteratedFDeriv_fderiv_iff (fun a y => B (u a y) (v a y)) j).1 ?_
    let B₁ : E₁ →L[ℝ] (F →L[ℝ] E₂) →L[ℝ] (F →L[ℝ] E₃) :=
      (ContinuousLinearMap.compL ℝ F E₂ E₃).comp B
    let B₂ : (F →L[ℝ] E₁) →L[ℝ] E₂ →L[ℝ] (F →L[ℝ] E₃) :=
      ((ContinuousLinearMap.compL ℝ F E₁ E₃).comp B.flip).flip
    have hfd_eq : ∀ a ∈ S, ∀ x ∈ U,
        fderiv ℝ (fun y => B (u a y) (v a y)) x =
          B₁ (u a x) (fderiv ℝ (v a) x) + B₂ (fderiv ℝ (u a) x) (v a x) := by
      intro a ha x hx
      have hdu : HasFDerivAt (u a) (fderiv ℝ (u a) x) x :=
        ((hu_sm a ha).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
      have hdv : HasFDerivAt (v a) (fderiv ℝ (v a) x) x :=
        ((hv_sm a ha).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
      have hBu : HasFDerivAt (fun y => B (u a y)) (B.comp (fderiv ℝ (u a) x)) x :=
        B.hasFDerivAt.comp x hdu
      have hpair := hBu.clm_apply hdv
      rw [hpair.fderiv]
      ext w
      simp only [B₁, B₂, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, add_comm]
    have hdu_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (fderiv ℝ (u a)) U := fun a ha =>
      (hu_sm a ha).fderiv_of_isOpen hU (by simp)
    have hdv_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (fderiv ℝ (v a)) U := fun a ha =>
      (hv_sm a ha).fderiv_of_isOpen hU (by simp)
    have h1_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (fun y => B₁ (u a y) (fderiv ℝ (v a) y)) U :=
      fun a ha => B₁.isBoundedBilinearMap.contDiff.comp_contDiffOn ((hu_sm a ha).prod (hdv_sm a ha))
    have h2_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (fun y => B₂ (fderiv ℝ (u a) y) (v a y)) U :=
      fun a ha => B₂.isBoundedBilinearMap.contDiff.comp_contDiffOn ((hdu_sm a ha).prod (hv_sm a ha))
    have hc1 : ContinuousOn (fun p : Λ × F =>
        iteratedFDeriv ℝ j (fun y => B₁ (u p.1 y) (fderiv ℝ (v p.1) y)) p.2) (S ×ˢ U) :=
      ih B₁ u (fun a => fderiv ℝ (v a)) hu_sm hdv_sm
        (fun m hm => hu m (by omega))
        (fun m hm => (continuousOn_iteratedFDeriv_fderiv_iff v m).2 (hv (m + 1) (by omega)))
    have hc2 : ContinuousOn (fun p : Λ × F =>
        iteratedFDeriv ℝ j (fun y => B₂ (fderiv ℝ (u p.1) y) (v p.1 y)) p.2) (S ×ˢ U) :=
      ih B₂ (fun a => fderiv ℝ (u a)) v hdu_sm hv_sm
        (fun m hm => (continuousOn_iteratedFDeriv_fderiv_iff u m).2 (hu (m + 1) (by omega)))
        (fun m hm => hv m (by omega))
    refine (hc1.add hc2).congr fun p hp => ?_
    have hev : fderiv ℝ (fun y => B (u p.1 y) (v p.1 y)) =ᶠ[𝓝 p.2]
        fun y => B₁ (u p.1 y) (fderiv ℝ (v p.1) y) + B₂ (fderiv ℝ (u p.1) y) (v p.1 y) := by
      filter_upwards [hU.mem_nhds hp.2] with y hy
      exact hfd_eq p.1 hp.1 y hy
    rw [iteratedFDeriv_congr_of_eventuallyEq hev j,
      iteratedFDeriv_add_of_contDiffOn hU (h1_sm p.1 hp.1) (h2_sm p.1 hp.1) j hp.2]

theorem continuousOn_iteratedFDeriv_comp_aux {Λ F E₁ : Type}
    [TopologicalSpace Λ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {S : Set Λ} {U : Set F} (hU : IsOpen U) {Ω : Set E₁} (hΩ : IsOpen Ω)
    (g : Λ → F → E₁)
    (hg_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (g a) U)
    (hg_mem : ∀ a ∈ S, ∀ x ∈ U, g a x ∈ Ω)
    (j : ℕ) :
    (∀ m ≤ j, ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (g p.1) p.2) (S ×ˢ U)) →
    ∀ {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      (Φ : E₁ → E₂), ContDiffOn ℝ ∞ Φ Ω →
      ∀ m ≤ j,
        ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (fun y => Φ (g p.1 y)) p.2) (S ×ˢ U) := by
  induction j with
  | zero =>
    intro hg_cont E₂ _ _ Φ hΦ m hm
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have hg0 : ContinuousOn (fun p : Λ × F => g p.1 p.2) (S ×ˢ U) := by
      have h := hg_cont 0 le_rfl
      have heq : (fun p : Λ × F => g p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ F E₁) ∘
            (fun p : Λ × F => iteratedFDeriv ℝ 0 (g p.1) p.2) := by
        funext p; simp [continuousMultilinearCurryFin0, iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ F E₁).continuous.comp_continuousOn h
    have hcomp : ContinuousOn (fun p : Λ × F => Φ (g p.1 p.2)) (S ×ˢ U) :=
      hΦ.continuousOn.comp hg0 (fun p hp => hg_mem p.1 hp.1 p.2 hp.2)
    have heq : (fun p : Λ × F => iteratedFDeriv ℝ 0 (fun y => Φ (g p.1 y)) p.2) =
        (continuousMultilinearCurryFin0 ℝ F E₂).symm ∘ (fun p : Λ × F => Φ (g p.1 p.2)) := by
      funext p; ext m; simp [continuousMultilinearCurryFin0_symm_apply, iteratedFDeriv_zero_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ F E₂).symm.continuous.comp_continuousOn hcomp
  | succ j ih =>
    intro hg_cont E₂ _ _ Φ hΦ m hm
    rcases Nat.le_succ_iff.1 hm with hmj | rfl
    · exact ih (fun m' hm' => hg_cont m' (by omega)) Φ hΦ m hmj
    · refine (continuousOn_iteratedFDeriv_fderiv_iff (fun a y => Φ (g a y)) j).1 ?_
      have hΦd : ContDiffOn ℝ ∞ (fderiv ℝ Φ) Ω := hΦ.fderiv_of_isOpen hΩ (by simp)
      have hdu_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (fun y => fderiv ℝ Φ (g a y)) U := fun a ha =>
        hΦd.comp (hg_sm a ha) (fun y hy => hg_mem a ha y hy)
      have hdv_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (fderiv ℝ (g a)) U := fun a ha =>
        (hg_sm a ha).fderiv_of_isOpen hU (by simp)
      have hu_cont : ∀ m ≤ j,
          ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (fun y => fderiv ℝ Φ (g p.1 y)) p.2)
            (S ×ˢ U) :=
        ih (fun m' hm' => hg_cont m' (by omega)) (fderiv ℝ Φ) hΦd
      have hv_cont : ∀ m ≤ j,
          ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (fderiv ℝ (g p.1)) p.2) (S ×ˢ U) :=
        fun m hm => (continuousOn_iteratedFDeriv_fderiv_iff g m).2 (hg_cont (m + 1) (by omega))
      have hbilin := continuousOn_iteratedFDeriv_bilin hU j
        (ContinuousLinearMap.compL ℝ F E₁ E₂) (fun a y => fderiv ℝ Φ (g a y))
        (fun a => fderiv ℝ (g a)) hdu_sm hdv_sm hu_cont hv_cont
      refine hbilin.congr fun p hp => ?_
      have hev : fderiv ℝ (fun y => Φ (g p.1 y)) =ᶠ[𝓝 p.2]
          fun y => (ContinuousLinearMap.compL ℝ F E₁ E₂) (fderiv ℝ Φ (g p.1 y)) (fderiv ℝ (g p.1) y) := by
        filter_upwards [hU.mem_nhds hp.2] with y hy
        have hdg : HasFDerivAt (g p.1) (fderiv ℝ (g p.1) y) y :=
          ((hg_sm p.1 hp.1).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
        have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ (g p.1 y)) (g p.1 y) :=
          (hΦ.contDiffAt (hΩ.mem_nhds (hg_mem p.1 hp.1 y hy))).differentiableAt (by simp) |>.hasFDerivAt
        exact (hdΦ.comp y hdg).fderiv
      exact iteratedFDeriv_congr_of_eventuallyEq hev j

theorem continuousOn_iteratedFDeriv_comp {Λ F E₁ E₂ : Type}
    [TopologicalSpace Λ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {S : Set Λ} {U : Set F} (hU : IsOpen U) {Ω : Set E₁} (hΩ : IsOpen Ω)
    (Φ : E₁ → E₂) (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (g : Λ → F → E₁)
    (hg_sm : ∀ a ∈ S, ContDiffOn ℝ ∞ (g a) U)
    (hg_mem : ∀ a ∈ S, ∀ x ∈ U, g a x ∈ Ω)
    (j : ℕ)
    (hg_cont : ∀ m ≤ j, ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ m (g p.1) p.2) (S ×ˢ U)) :
    ContinuousOn (fun p : Λ × F => iteratedFDeriv ℝ j (fun y => Φ (g p.1 y)) p.2) (S ×ˢ U) :=
  continuousOn_iteratedFDeriv_comp_aux hU hΩ g hg_sm hg_mem j hg_cont Φ hΦ j le_rfl

/-- Compact-uniform continuity from joint `ContinuousOn` on `Λ × U` (for `U` open, `K ⊆ U` compact). -/
theorem isOpen_compact_norm_sub_lt {Λ F B : Type*}
    [TopologicalSpace Λ] [TopologicalSpace F] [NormedAddCommGroup B]
    {U : Set F} (hU : IsOpen U) {K : Set F} (hKc : IsCompact K) (hKU : K ⊆ U)
    {H : Λ → F → B} {G : F → B}
    (hH : ContinuousOn (fun p : Λ × F => H p.1 p.2) (univ ×ˢ U))
    (hG : ContinuousOn G U) (ε : ℝ) :
    IsOpen {a : Λ | ∀ y ∈ K, ‖H a y - G y‖ < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro a₀ ha₀
  have hcont : ContinuousOn (fun p : Λ × F => ‖H p.1 p.2 - G p.2‖) (univ ×ˢ U) :=
    continuous_norm.comp_continuousOn
      (hH.sub (hG.comp continuous_snd.continuousOn fun _ hp => hp.2))
  refine hKc.eventually_forall_of_forall_eventually fun y hy => ?_
  have hca : ContinuousAt (fun p : Λ × F => ‖H p.1 p.2 - G p.2‖) (a₀, y) :=
    hcont.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hKU hy⟩)
  exact hca.eventually (Iio_mem_nhds (ha₀ y hy))

/-- Joint `ContinuousOn` on `Λ × U` from compact-uniform convergence (when `F` is locally compact)
and slicewise `ContinuousOn`. -/
theorem continuousOn_of_compact_unif {Λ F B : Type*}
    [TopologicalSpace Λ] [TopologicalSpace F] [LocallyCompactSpace F] [NormedAddCommGroup B]
    {U : Set F} (hU : IsOpen U)
    (H : Λ → F → B)
    (hslice : ∀ a : Λ, ContinuousOn (H a) U)
    (hunif : ∀ (a₀ : Λ) (K : Set F), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in 𝓝 a₀, ∀ y ∈ K, ‖H a y - H a₀ y‖ < ε) :
    ContinuousOn (fun p : Λ × F => H p.1 p.2) (univ ×ˢ U) := by
  intro ⟨a₀, y₀⟩ ⟨_, hy₀⟩
  rw [continuousWithinAt_iff_continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hy₀⟩),
    ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hKc, hy₀_int, hKU⟩ := exists_compact_subset hU hy₀
  have hK_mem : K ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.1 hy₀_int
  have h1 : ∀ᶠ a in 𝓝 a₀, ∀ y ∈ K, ‖H a y - H a₀ y‖ < ε / 2 :=
    hunif a₀ K hKc hKU (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ y in 𝓝 y₀, ‖H a₀ y - H a₀ y₀‖ < ε / 2 := by
    have hca : ContinuousAt (H a₀) y₀ := (hslice a₀).continuousAt (hU.mem_nhds hy₀)
    exact (Metric.tendsto_nhds.1 hca (ε / 2) (half_pos hε)).mono fun y hy => by
      rwa [← dist_eq_norm]
  have h3 : ∀ᶠ y in 𝓝 y₀, y ∈ K ∧ ‖H a₀ y - H a₀ y₀‖ < ε / 2 := Filter.Eventually.and hK_mem h2
  have hprod : ∀ᶠ p : Λ × F in 𝓝 (a₀, y₀),
      (∀ y ∈ K, ‖H p.1 y - H a₀ y‖ < ε / 2) ∧ (p.2 ∈ K ∧ ‖H a₀ p.2 - H a₀ y₀‖ < ε / 2) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod h1 h3
  refine hprod.mono fun ⟨a, y⟩ ⟨ha, hyK, hy2⟩ => ?_
  rw [dist_eq_norm]
  have htri : ‖H a y - H a₀ y₀‖ ≤ ‖H a y - H a₀ y‖ + ‖H a₀ y - H a₀ y₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (H a y - H a₀ y) (H a₀ y - H a₀ y₀)
  linarith [ha y hyK]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
