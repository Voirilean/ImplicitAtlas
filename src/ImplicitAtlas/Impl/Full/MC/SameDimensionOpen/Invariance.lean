import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Brouwer

/-!
# Invariance of domain

The argument of T. Tao, *Brouwer's fixed point theorem and invariance of domain* (2011).
A continuous inverse of `f` on the image of the ball is extended to `G`. Its zero at `f 0`
survives small perturbations by Brouwer, while at a boundary point of the image it can be
removed by pushing the image off a nearby point.
-/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology

namespace ImplicitAtlas.Impl.Full.MC.SameDimensionOpen

variable {n : ℕ}

theorem mem_interior_image_closedBall (f : Euc n → Euc n) (hf : ContinuousOn f (closedBall 0 1))
    (hinj : InjOn f (closedBall 0 1)) : f 0 ∈ interior (f '' closedBall 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : f '' closedBall 0 1 = univ := eq_univ_of_forall fun y =>
      ⟨0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩
    rw [this, interior_univ]
    exact mem_univ _
  haveI : Nontrivial (Euc n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  set F := f '' closedBall (0 : Euc n) 1 with hF
  have hFc : IsCompact F := (isCompact_closedBall _ _).image_of_continuousOn hf
  haveI : CompactSpace (closedBall (0 : Euc n) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f' : closedBall (0 : Euc n) 1 → F := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hf'c : Continuous f' := (continuousOn_iff_continuous_restrict.1 hf).subtype_mk _
  have hf'bij : Function.Bijective f' := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let h : closedBall (0 : Euc n) 1 ≃ₜ F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f' hf'bij) hf'c
  have hGex : ∃ G : Euc n → Euc n, Continuous G ∧ ∀ x ∈ closedBall (0 : Euc n) 1, G (f x) = x := by
    have hcomp : ∀ i : Fin n, ∃ g : C(Euc n, ℝ), g.restrict F =
        ⟨fun y => (h.symm y : Euc n) i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_subtype_val.comp h.symm.continuous)⟩ :=
      fun i => ContinuousMap.exists_restrict_eq hFc.isClosed _
    choose g hg using hcomp
    refine ⟨fun y => (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => g i y, ?_, fun x hx => ?_⟩
    · exact (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => (g i).continuous)
    · refine PiLp.ext fun i => ?_
      have e : h.symm (f' ⟨x, hx⟩) = ⟨x, hx⟩ := h.symm_apply_apply ⟨x, hx⟩
      have := DFunLike.congr_fun (hg i) (f' ⟨x, hx⟩)
      change g i (f x) = (h.symm (f' ⟨x, hx⟩) : Euc n) i at this
      rw [e] at this
      exact this
  obtain ⟨G, hG, hGf⟩ := hGex
  have stab : ∀ G' : Euc n → Euc n, ContinuousOn G' F → (∀ y ∈ F, ‖G' y - G y‖ ≤ 1) →
      ∃ y ∈ F, G' y = 0 := by
    intro G' hG' hclose
    obtain ⟨x, hx, hfix⟩ := brouwer (fun x => x - G' (f x))
      (continuousOn_id.sub (hG'.comp hf fun x hx => mem_image_of_mem f hx))
      (fun x hx => by
        have h1 := hclose (f x) (mem_image_of_mem f hx)
        rw [hGf x hx, norm_sub_rev] at h1
        exact mem_closedBall_zero_iff.2 h1)
    exact ⟨f x, mem_image_of_mem f hx, sub_eq_self.1 hfix⟩
  by_contra hcon
  have hG0 : G (f 0) = 0 := hGf 0 (mem_closedBall_self zero_le_one)
  obtain ⟨δ₀, hδ₀, hδ₀G⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := f 0)) (1/10)
    (by norm_num)
  set ε := δ₀ / 3 with hεdef
  have hε : 0 < ε := by positivity
  have hsmall : ∀ y, ‖y - f 0‖ ≤ 2 * ε → ‖G y‖ ≤ 1/10 := by
    intro y hy
    have h1 : dist y (f 0) < δ₀ := by
      rw [dist_eq_norm]
      linarith
    have h2 := hδ₀G h1
    rw [hG0, dist_zero_right] at h2
    exact h2.le
  obtain ⟨c, hcF, hcf⟩ : ∃ c, c ∉ F ∧ ‖c - f 0‖ < ε := by
    by_contra h
    push_neg at h
    refine hcon (mem_interior.2 ⟨ball (f 0) ε, fun c hc => ?_, isOpen_ball, mem_ball_self hε⟩)
    by_contra hcF
    rw [mem_ball, dist_eq_norm] at hc
    exact absurd (h c hcF) (not_le.2 hc)
  set S₁ := F ∩ {y | ε ≤ ‖y - c‖} with hS₁
  set S₂ := sphere c ε with hS₂
  have hS₁c : IsCompact S₁ := hFc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hGne : ∀ y ∈ S₁, 0 < ‖G y‖ := by
    rintro y ⟨⟨x, hx, rfl⟩, hfar⟩
    rw [norm_pos_iff, hGf x hx]
    rintro rfl
    rw [Set.mem_setOf_eq, norm_sub_rev] at hfar
    linarith
  obtain ⟨δ₁, hδ₁, hδ₁S⟩ := hS₁c.exists_forall_le' hG.norm.continuousOn hGne
  set δ := min δ₁ (1/10) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (by norm_num)
  have hδa : δ ≤ δ₁ := min_le_left _ _
  have hδb : δ ≤ 1/10 := min_le_right _ _
  obtain ⟨P, hP, happ⟩ := exists_contDiff_approx (hS₁c.union (isCompact_sphere c ε)) G
    hG.continuousOn (show 0 < δ / 2 by positivity)
  have hnull : volume (P '' S₂) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hP.differentiable le_rfl).differentiableOn (Measure.addHaar_sphere volume c ε)
  obtain ⟨c', hc', hc'P⟩ : ∃ c' ∈ ball (0 : Euc n) (δ / 2), c' ∉ P '' S₂ := by
    by_contra h
    push_neg at h
    have : volume (ball (0 : Euc n) (δ / 2)) = 0 := measure_mono_null h hnull
    exact (measure_ball_pos volume (0 : Euc n) (show 0 < δ / 2 by positivity)).ne' this
  rw [mem_ball_zero_iff] at hc'
  have hPne : ∀ y ∈ S₁ ∪ S₂, P y - c' ≠ 0 := by
    intro y hy h0
    rw [sub_eq_zero] at h0
    rcases hy with hy | hy
    · have h1 := hδ₁S y hy
      have h2 := happ y (Or.inl hy)
      have h3 : ‖G y‖ ≤ ‖c'‖ + ‖P y - G y‖ := by
        calc ‖G y‖ = ‖c' - (P y - G y)‖ := by rw [← h0]; congr 1; abel
          _ ≤ ‖c'‖ + ‖P y - G y‖ := norm_sub_le _ _
      linarith
    · exact hc'P ⟨y, hy, h0⟩
  set Φ : Euc n → Euc n := fun y => c + max (ε / ‖y - c‖) 1 • (y - c) with hΦ
  have hyc : ∀ y ∈ F, 0 < ‖y - c‖ := fun y hy =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hcF (h ▸ hy))
  have hΦc : ContinuousOn Φ F := by
    refine continuousOn_const.add (ContinuousOn.smul ?_ (continuousOn_id.sub continuousOn_const))
    have h1 : ContinuousOn (fun y : Euc n => ε / ‖y - c‖) F :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const).norm fun y hy => (hyc y hy).ne'
    exact fun y hy => (h1 y hy).max continuousWithinAt_const
  have hΦfar : ∀ y ∈ F, ε ≤ ‖y - c‖ → Φ y = y := by
    intro y hy h
    have : max (ε / ‖y - c‖) 1 = 1 := max_eq_right ((div_le_one (hyc y hy)).2 h)
    show c + max (ε / ‖y - c‖) 1 • (y - c) = y
    rw [this, one_smul, add_sub_cancel]
  have hΦnear : ∀ y ∈ F, ‖y - c‖ < ε → ‖Φ y - c‖ = ε := by
    intro y hy h
    have : max (ε / ‖y - c‖) 1 = ε / ‖y - c‖ := max_eq_left ((one_le_div (hyc y hy)).2 h.le)
    show ‖c + max (ε / ‖y - c‖) 1 • (y - c) - c‖ = ε
    rw [this, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hε.le (norm_nonneg _)), div_mul_cancel₀ _ (hyc y hy).ne']
  have hΦS : ∀ y ∈ F, Φ y ∈ S₁ ∪ S₂ := by
    intro y hy
    rcases le_or_lt ε ‖y - c‖ with h | h
    · rw [hΦfar y hy h]
      exact Or.inl ⟨hy, h⟩
    · exact Or.inr (mem_sphere_iff_norm.2 (hΦnear y hy h))
  obtain ⟨y, hy, h0⟩ := stab (fun y => P (Φ y) - c')
    ((hP.continuous.comp_continuousOn hΦc).sub continuousOn_const) (fun y hy => by
      have h1 : ‖P (Φ y) - c' - G (Φ y)‖ ≤ δ := by
        have h2 := happ (Φ y) (hΦS y hy)
        calc ‖P (Φ y) - c' - G (Φ y)‖ = ‖(P (Φ y) - G (Φ y)) - c'‖ := by congr 1; abel
          _ ≤ ‖P (Φ y) - G (Φ y)‖ + ‖c'‖ := norm_sub_le _ _
          _ ≤ δ := by linarith
      have h3 : ‖G (Φ y) - G y‖ ≤ 1/5 := by
        rcases le_or_lt ε ‖y - c‖ with h | h
        · rw [hΦfar y hy h, sub_self, norm_zero]
          norm_num
        · have e1 : ‖G y‖ ≤ 1/10 := hsmall y (by
            calc ‖y - f 0‖ = ‖(y - c) + (c - f 0)‖ := by congr 1; abel
              _ ≤ ‖y - c‖ + ‖c - f 0‖ := norm_add_le _ _
              _ ≤ 2 * ε := by linarith)
          have e2 : ‖G (Φ y)‖ ≤ 1/10 := hsmall _ (by
            calc ‖Φ y - f 0‖ = ‖(Φ y - c) + (c - f 0)‖ := by congr 1; abel
              _ ≤ ‖Φ y - c‖ + ‖c - f 0‖ := norm_add_le _ _
              _ ≤ 2 * ε := by rw [hΦnear y hy h]; linarith)
          calc ‖G (Φ y) - G y‖ ≤ ‖G (Φ y)‖ + ‖G y‖ := norm_sub_le _ _
            _ ≤ 1/5 := by linarith
      calc ‖P (Φ y) - c' - G y‖ = ‖(P (Φ y) - c' - G (Φ y)) + (G (Φ y) - G y)‖ := by
            congr 1; abel
        _ ≤ ‖P (Φ y) - c' - G (Φ y)‖ + ‖G (Φ y) - G y‖ := norm_add_le _ _
        _ ≤ 1 := by linarith)
  exact hPne (Φ y) (hΦS y hy) h0

/-- Invariance of domain in coordinates. -/
theorem isOpen_image_of_injOn {m : ℕ} {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (hg : ContinuousOn g W) (hinj : InjOn g W) :
    IsOpen (g '' W) := by
  let e : Euc m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrW⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closedBall (0 : Euc m) 1,
      e (e.symm x + r • z) ∈ W := by
    have hc : Continuous fun z : Euc m => e (e.symm x + z) :=
      e.continuous.comp (continuous_const.add continuous_id)
    have h0 : (0 : Euc m) ∈ (fun z => e (e.symm x + z)) ⁻¹' W := by simpa using hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hW.preimage hc) 0 h0
    refine ⟨ε / 2, half_pos hε, fun z hz => hsub ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (half_pos hε).le
    linarith
  set f : Euc m → Euc m := fun z => e.symm (g (e (e.symm x + r • z))) with hf
  have hfc : ContinuousOn f (closedBall 0 1) :=
    e.symm.continuous.comp_continuousOn (hg.comp
      (e.continuous.comp (continuous_const.add (continuous_const_smul r))).continuousOn hrW)
  have hfi : InjOn f (closedBall 0 1) := by
    intro a ha b hb hab
    have h1 := e.injective (hinj (hrW a ha) (hrW b hb) (e.symm.injective hab))
    exact (smul_right_injective _ hr.ne') (add_left_cancel h1)
  have h := mem_interior_image_closedBall f hfc hfi
  have h' : e '' interior (f '' closedBall 0 1) ∈ 𝓝 (g x) := by
    have ho : IsOpen (e '' interior (f '' closedBall 0 1)) :=
      e.toHomeomorph.isOpenMap _ isOpen_interior
    refine ho.mem_nhds ⟨f 0, h, ?_⟩
    simp [hf]
  refine mem_of_superset h' ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := interior_subset hy
  exact ⟨e (e.symm x + r • z), hrW z hz, by simp [hf]⟩

end ImplicitAtlas.Impl.Full.MC.SameDimensionOpen
end
