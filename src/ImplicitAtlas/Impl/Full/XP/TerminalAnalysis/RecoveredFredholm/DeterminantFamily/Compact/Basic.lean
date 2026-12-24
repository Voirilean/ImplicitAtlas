import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies

/-!
Compact perturbations of Fredholm operators between real Banach spaces (closed range, finite
dimensional kernel and cokernel), applied to the straight line `A + t (B - A)` of
(C.13.10)–(C.13.11).  No statement about the index is made here.
-/

noncomputable section

open Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace W] [CompleteSpace Y] in
/-- A compact operator maps a bounded sequence to one with a convergent subsequence. -/
theorem exists_subseq_of_compact {K : W →L[ℝ] Y} (hK : IsCompactOperator K) (x : ℕ → W) (r : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ r) :
    ∃ y : Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => K (x (φ n))) atTop (𝓝 y) := by
  have hc : IsCompact (closure (K '' closedBall (0 : W) r)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hK r
  obtain ⟨y, _, φ, hφ, h⟩ := hc.tendsto_subseq (x := fun n => K (x n))
    (fun n => subset_closure ⟨x n, by simpa using hx n, rfl⟩)
  exact ⟨y, φ, hφ, h⟩

omit [CompleteSpace W] [CompleteSpace Y] in
/-- A bounded operator of finite rank does the same. -/
theorem exists_subseq_of_finiteRank (L : W →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range L.toLinearMap)] (x : ℕ → W) (r : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ r) :
    ∃ y : Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => L (x (φ n))) atTop (𝓝 y) := by
  haveI : ProperSpace (LinearMap.range L.toLinearMap) := FiniteDimensional.proper ℝ _
  let v : ℕ → LinearMap.range L.toLinearMap := fun n => ⟨L (x n), x n, rfl⟩
  have hv : ∀ n, v n ∈ closedBall (0 : LinearMap.range L.toLinearMap) (‖L‖ * r) := by
    intro n
    rw [mem_closedBall_zero_iff]
    exact (L.le_opNorm (x n)).trans (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg L))
  obtain ⟨y, _, φ, hφ, h⟩ := tendsto_subseq_of_bounded isBounded_closedBall hv
  exact ⟨y.val, φ, hφ, (continuous_subtype_val.tendsto y).comp h⟩

/-- A two-sided inverse of a Fredholm operator up to bounded finite rank operators. -/
theorem parametrix (A : W →L[ℝ] Y) (hA : fredholmCondition A) :
    ∃ (Q : Y →L[ℝ] W) (p : W →L[ℝ] W) (κ : Y →L[ℝ] Y),
      FiniteDimensional ℝ (LinearMap.range p.toLinearMap) ∧
      FiniteDimensional ℝ (LinearMap.range κ.toLinearMap) ∧
      (∀ y, A (Q y) + κ y = y) ∧ (∀ w, Q (A w) + p w = w) := by
  obtain ⟨hclosed, hker, hcok⟩ := hA
  set N : Submodule ℝ W := LinearMap.ker A.toLinearMap with hNdef
  set R : Submodule ℝ Y := LinearMap.range A.toLinearMap with hRdef
  obtain ⟨f, hf⟩ : N.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional N
  set M : Submodule ℝ W := LinearMap.ker f.toLinearMap with hMdef
  haveI : CompleteSpace M := f.isClosed_ker.completeSpace_coe
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
  haveI : FiniteDimensional ℝ C := (Submodule.quotientEquivOfIsCompl R C hC).finiteDimensional
  haveI : CompleteSpace C := FiniteDimensional.complete ℝ C
  let g : M × C →L[ℝ] Y := (A.comp M.subtypeL).coprod C.subtypeL
  have hg : ∀ z : M × C, g z = A z.1.val + z.2.val := fun _ => rfl
  have hAf : ∀ w, A (f w).val = 0 := fun w => (f w).property
  have hcorr : ∀ w, w - (f w).val ∈ M := by
    intro w
    change f (w - (f w).val) = 0
    rw [map_sub, hf, sub_self]
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨m, c⟩ h
    rw [hg] at h
    have hcR : c.val ∈ R := by
      refine ⟨-m.val, ?_⟩
      change A (-m.val) = c.val
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_right h).symm
    have hc : c.val = 0 := by
      have := Submodule.disjoint_def.mp hC.disjoint c.val hcR c.property
      exact this
    rw [hc, add_zero] at h
    have hmN : m.val ∈ N := h
    have hfm : f m.val = 0 := m.property
    have hm : m.val = 0 := by
      have h' := hf ⟨m.val, hmN⟩
      change f m.val = ⟨m.val, hmN⟩ at h'
      rw [hfm] at h'
      exact (congrArg Subtype.val h').symm
    exact Prod.ext (Subtype.ext hm) (Subtype.ext hc)
  have hsurj : Function.Surjective g := by
    intro y
    have hy : y ∈ R ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, ⟨w, hw⟩, c, hc, huc⟩ := Submodule.mem_sup.mp hy
    refine ⟨(⟨w - (f w).val, hcorr w⟩, ⟨c, hc⟩), ?_⟩
    change A (w - (f w).val) + c = y
    rw [map_sub, hAf, sub_zero]
    change A w = u at hw
    rw [hw, huc]
  let e : (M × C) ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective g
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have he : ∀ z, e z = g z := fun _ => rfl
  let Q : Y →L[ℝ] W := M.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ M C).comp (e.symm : Y →L[ℝ] M × C))
  let κ : Y →L[ℝ] Y := C.subtypeL.comp
    ((ContinuousLinearMap.snd ℝ M C).comp (e.symm : Y →L[ℝ] M × C))
  let p : W →L[ℝ] W := N.subtypeL.comp f
  have hp : LinearMap.range p.toLinearMap ≤ N := by
    rintro _ ⟨w, rfl⟩
    exact (f w).property
  have hκ : LinearMap.range κ.toLinearMap ≤ C := by
    rintro _ ⟨y, rfl⟩
    exact ((e.symm y).2).property
  refine ⟨Q, p, κ, Submodule.finiteDimensional_of_le hp, Submodule.finiteDimensional_of_le hκ,
    ?_, ?_⟩
  · intro y
    change g (e.symm y) = y
    rw [← he, e.apply_symm_apply]
  · intro w
    have h : e (⟨w - (f w).val, hcorr w⟩, 0) = A w := by
      rw [he, hg]
      change A (w - (f w).val) + 0 = A w
      rw [map_sub, hAf, sub_zero, add_zero]
    have h' : e.symm (A w) = (⟨w - (f w).val, hcorr w⟩, 0) := by
      rw [← h, e.symm_apply_apply]
    change (e.symm (A w)).1.val + (f w).val = w
    rw [h']
    exact sub_add_cancel w (f w).val

/-- Fredholm operators are stable under compact perturbations (without the index). -/
theorem fredholm_add_compact (A K : W →L[ℝ] Y) (hA : fredholmCondition A)
    (hK : IsCompactOperator K) : fredholmCondition (A + K) := by
  obtain ⟨Q, p, κ, hp, hκ, hAQ, hQA⟩ := parametrix A hA
  -- a bounded sequence with convergent image has a convergent subsequence
  have key : ∀ (x : ℕ → W) (r : ℝ), (∀ n, ‖x n‖ ≤ r) → ∀ y0 : Y,
      Tendsto (fun n => (A + K) (x n)) atTop (𝓝 y0) →
      ∃ a : W, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => x (φ n)) atTop (𝓝 a) := by
    intro x r hx y0 hT
    obtain ⟨y, φ, hφ, hy⟩ := exists_subseq_of_compact hK x r hx
    obtain ⟨z, ψ, hψ, hz⟩ := exists_subseq_of_finiteRank p (fun n => x (φ n)) r (fun n => hx _)
    refine ⟨Q (y0 - y) + z, φ ∘ ψ, hφ.comp hψ, ?_⟩
    have h1 : Tendsto (fun n => (A + K) (x (φ (ψ n)))) atTop (𝓝 y0) :=
      hT.comp (hφ.comp hψ).tendsto_atTop
    have h2 : Tendsto (fun n => K (x (φ (ψ n)))) atTop (𝓝 y) := hy.comp hψ.tendsto_atTop
    have h3 := ((Q.continuous.tendsto _).comp (h1.sub h2)).add hz
    refine h3.congr (fun n => ?_)
    change Q ((A + K) (x (φ (ψ n))) - K (x (φ (ψ n)))) + p (x (φ (ψ n))) =
      x ((φ ∘ ψ) n)
    rw [ContinuousLinearMap.add_apply, add_sub_cancel_right, hQA]
    rfl
  set T : W →L[ℝ] Y := A + K with hTdef
  -- finite dimensional kernel
  have hker : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := by
    have hseq : IsSeqCompact (closedBall (0 : LinearMap.ker T.toLinearMap) 1) := by
      intro x hx
      have hn : ∀ n, ‖(x n).val‖ ≤ 1 := fun n => by
        have := hx n
        rwa [mem_closedBall_zero_iff] at this
      have h0 : Tendsto (fun n => T (x n).val) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr (fun n => ?_)
        exact ((x n).property : T (x n).val = 0).symm
      obtain ⟨a, φ, hφ, ha⟩ := key (fun n => (x n).val) 1 hn 0 h0
      have haker : T a = 0 :=
        tendsto_nhds_unique ((T.continuous.tendsto a).comp ha)
          (h0.comp hφ.tendsto_atTop)
      have hanorm : ‖a‖ ≤ 1 := le_of_tendsto' ha.norm (fun n => hn _)
      refine ⟨⟨a, haker⟩, ?_, φ, hφ, ?_⟩
      · rw [mem_closedBall_zero_iff]
        exact hanorm
      · exact tendsto_subtype_rng.mpr ha
    exact FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos hseq.isCompact
  -- closed range
  have hrange : IsClosed (Set.range T) := by
    haveI := hker
    obtain ⟨f, hf⟩ : (LinearMap.ker T.toLinearMap).ClosedComplemented :=
      Submodule.ClosedComplemented.of_finiteDimensional _
    set M : Submodule ℝ W := LinearMap.ker f.toLinearMap with hMdef
    haveI : CompleteSpace M := f.isClosed_ker.completeSpace_coe
    have hbound : ∃ c : ℕ, ∀ m ∈ M, ‖m‖ ≤ c * ‖T m‖ := by
      by_contra hcon
      push_neg at hcon
      choose m hmM hm using hcon
      have hpos : ∀ n : ℕ, 0 < ‖m (n + 1)‖ := fun n =>
        lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (hm (n + 1))
      let u : ℕ → W := fun n => ‖m (n + 1)‖⁻¹ • m (n + 1)
      have hu : ∀ n, ‖u n‖ = 1 := fun n => by
        simp only [u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (hpos n).ne'
      have huM : ∀ n, u n ∈ M := fun n => M.smul_mem _ (hmM _)
      have hTu : ∀ n : ℕ, ‖T (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
        intro n
        have h := hm (n + 1)
        push_cast at h
        simp only [u, map_smul, norm_smul, norm_inv, norm_norm]
        rw [inv_mul_eq_div, div_le_div_iff₀ (hpos n) (by positivity), one_mul, mul_comm]
        exact h.le
      have h0 : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
        squeeze_zero_norm hTu tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨a, φ, hφ, ha⟩ := key u 1 (fun n => (hu n).le) 0 h0
      have haker : T a = 0 :=
        tendsto_nhds_unique ((T.continuous.tendsto a).comp ha) (h0.comp hφ.tendsto_atTop)
      have haM : a ∈ M :=
        f.isClosed_ker.mem_of_tendsto ha (Eventually.of_forall fun n => huM _)
      have hanorm : ‖a‖ = 1 :=
        tendsto_nhds_unique ha.norm (by simpa only [hu] using tendsto_const_nhds)
      have ha0 : a = 0 := by
        have h' := hf ⟨a, haker⟩
        have hfa : f a = 0 := haM
        change f a = ⟨a, haker⟩ at h'
        rw [hfa] at h'
        exact (congrArg Subtype.val h').symm
      rw [ha0, norm_zero] at hanorm
      exact zero_ne_one hanorm
    obtain ⟨c, hc⟩ := hbound
    have hanti : AntilipschitzWith (c : NNReal) (T.comp M.subtypeL) :=
      (T.comp M.subtypeL).antilipschitz_of_bound (fun m => by
        have := hc m.val m.property
        simpa using this)
    have hcl : IsClosed (Set.range (T.comp M.subtypeL)) :=
      hanti.isClosed_range (T.comp M.subtypeL).uniformContinuous
    have he : Set.range (T.comp M.subtypeL) = Set.range T := by
      apply Set.Subset.antisymm
      · rintro _ ⟨m, rfl⟩
        exact ⟨m.val, rfl⟩
      · rintro _ ⟨w, rfl⟩
        have hm : w - (f w).val ∈ M := by
          change f (w - (f w).val) = 0
          rw [map_sub, hf, sub_self]
        refine ⟨⟨_, hm⟩, ?_⟩
        change T (w - (f w).val) = T w
        rw [map_sub, show T (f w).val = 0 from (f w).property, sub_zero]
    rwa [he] at hcl
  -- finite dimensional cokernel
  have hcok : FiniteDimensional ℝ (Y ⧸ LinearMap.range T.toLinearMap) := by
    haveI : IsClosed (LinearMap.range T.toLinearMap : Set Y) := by
      rw [LinearMap.range_coe]
      exact hrange
    by_contra hinf
    obtain ⟨r, z, _, hz, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hinf
    have hlift : ∀ n, ∃ y : Y, Submodule.Quotient.mk y = z n ∧ ‖y‖ < ‖z n‖ + 1 :=
      fun n => Submodule.Quotient.norm_mk_lt (z n) one_pos
    choose y hy hyn using hlift
    have hyb : ∀ n, ‖y n‖ ≤ r + 1 := fun n =>
      (hyn n).le.trans (add_le_add (hz n) le_rfl)
    have hQb : ∀ n, ‖Q (y n)‖ ≤ ‖Q‖ * (r + 1) := fun n =>
      (Q.le_opNorm (y n)).trans (mul_le_mul_of_nonneg_left (hyb n) (norm_nonneg Q))
    obtain ⟨a, φ, hφ, ha⟩ := exists_subseq_of_compact hK (fun n => Q (y n)) _ hQb
    obtain ⟨b, ψ, hψ, hb⟩ := exists_subseq_of_finiteRank κ (fun n => y (φ n)) _ (fun n => hyb _)
    have hmk : Continuous (fun v : Y => (Submodule.Quotient.mk v :
        Y ⧸ LinearMap.range T.toLinearMap)) := continuous_quot_mk
    have hlim : Tendsto (fun n => z (φ (ψ n))) atTop
        (𝓝 (Submodule.Quotient.mk (b - a))) := by
      have h1 : Tendsto (fun n => κ (y (φ (ψ n))) - K (Q (y (φ (ψ n))))) atTop
          (𝓝 (b - a)) := hb.sub (ha.comp hψ.tendsto_atTop)
      refine ((hmk.tendsto _).comp h1).congr (fun n => ?_)
      change Submodule.Quotient.mk (κ (y (φ (ψ n))) - K (Q (y (φ (ψ n))))) = z (φ (ψ n))
      rw [← hy (φ (ψ n)), Submodule.Quotient.eq]
      refine ⟨-Q (y (φ (ψ n))), ?_⟩
      change T (-Q (y (φ (ψ n)))) =
        κ (y (φ (ψ n))) - K (Q (y (φ (ψ n)))) - y (φ (ψ n))
      have h := hAQ (y (φ (ψ n)))
      rw [map_neg, hTdef, ContinuousLinearMap.add_apply]
      conv_rhs => arg 2; rw [← h]
      abel
    have hdiff := (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))).norm
    rw [sub_self, norm_zero] at hdiff
    have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hdiff (fun n =>
      hsep (fun h => (Nat.lt_succ_self n).ne ((hφ.comp hψ).injective h)))
    exact absurd h1 (by norm_num)
  exact ⟨hrange, hker, hcok⟩

theorem compactAnalysis : CompactAnalysis := by
  intro W Y _ _ _ _ _ _ A B hA hK t
  have h : IsCompactOperator (t.val • (B - A) : W →L[ℝ] Y) := hK.smul t.val
  exact fredholm_add_compact A _ hA h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact
