import Mathlib
import ImplicitAtlas.Specs.Full.EL.FredholmSquare
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.Basic

/-!
# Fredholm tools (Atkinson, compact/small stability, equivalence invariance)

This file implements the basic Fredholm operator tools used for the cylindrical elliptic
analysis:

* `fredholmCondition_of_parametrix`: Atkinson's theorem, forward direction (two-sided
  parametrix up to compact operators implies the Fredholm condition);
* `exists_parametrix`: Atkinson's theorem, converse direction on Banach spaces;
* `fredholmCondition_add_compact`: stability of the Fredholm condition under compact
  perturbations;
* `fredholmCondition_add_small`: openness of the set of Fredholm operators;
* `fredholmCondition_comp_continuousLinearEquiv`: invariance under continuous linear
  equivalences of domain and codomain.

The conventions follow `ImplicitAtlas.Full.EL.fredholmCondition` (closed range, finite
dimensional kernel and cokernel), from Pardon, Lemma B.5.2 and the standard references
(Kato, Yosida; Lockhart--McOwen [LM85] §2).
-/

noncomputable section

open Filter Topology Metric
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous linear operator whose range is finite dimensional is a compact operator. -/
theorem isCompactOperator_of_finiteDimensional_range (L : W →L[ℝ] Y)
    (hL : FiniteDimensional ℝ (LinearMap.range L.toLinearMap)) : IsCompactOperator L := by
  change IsCompactOperator (L.toLinearMap : W →ₗ[ℝ] Y)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall L.toLinearMap zero_lt_one]
  let s : Submodule ℝ Y := LinearMap.range L.toLinearMap
  haveI : ProperSpace s := FiniteDimensional.proper ℝ s
  have hK : IsCompact (s.subtype '' Metric.closedBall (0 : s) ‖L‖) :=
    (isCompact_closedBall (0 : s) ‖L‖).image continuous_subtype_val
  have hsub : L '' Metric.closedBall (0 : W) 1 ⊆ s.subtype '' Metric.closedBall (0 : s) ‖L‖ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨L x, x, rfl⟩, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (L.le_opNorm x).trans (by
      have := mul_le_mul_of_nonneg_left hx (norm_nonneg L)
      simpa using this)
  exact IsCompact.of_isClosed_subset hK isClosed_closure (closure_minimal hsub hK.isClosed)

/-- If a compact operator acts as `-id` on a closed subspace, that subspace is finite
dimensional (Riesz lemma). -/
theorem finiteDimensional_of_isCompactOperator_neg_id (K : W →L[ℝ] W)
    (hK : IsCompactOperator K) (S : Submodule ℝ W) (hSclosed : IsClosed (S : Set W))
    (hS : ∀ x ∈ S, K x = -x) : FiniteDimensional ℝ S := by
  have hKball : IsCompact (closure (K '' Metric.closedBall (0 : W) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall K.toLinearMap zero_lt_one).mp hK
  have hBcompact : IsCompact (Metric.closedBall (0 : S) 1) := by
    rw [Subtype.isCompact_iff]
    have himage : Subtype.val '' Metric.closedBall (0 : S) (1 : ℝ)
        = (S : Set W) ∩ Metric.closedBall (0 : W) 1 := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.property, ?_⟩
        simpa using hx
      · rintro ⟨hwS, hwball⟩
        exact ⟨⟨w, hwS⟩, by simpa using hwball, rfl⟩
    rw [himage]
    refine IsCompact.of_isClosed_subset hKball (hSclosed.inter Metric.isClosed_ball) ?_
    intro w hw
    obtain ⟨hwS, hwball⟩ := hw
    have hKx : K w = -w := hS w hwS
    refine subset_closure ⟨-w, ?_, ?_⟩
    · simpa [mem_closedBall_zero_iff] using hwball
    · simp [map_neg, hKx]
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hBcompact

/-- A bounded perturbation of the identity by a compact operator on a normed space is Fredholm
(no completeness assumption on the space). -/
theorem fredholmCondition_of_sub_id_compact (T : W →L[ℝ] W)
    (hT : IsCompactOperator (fun x : W => T x - x)) : fredholmCondition T := by
  let K : W →L[ℝ] W := T - ContinuousLinearMap.id ℝ W
  have hK : IsCompactOperator (fun x : W => K x) := by
    simpa [K] using hT
  have hKneg : ∀ x ∈ LinearMap.ker T.toLinearMap, K x = -x := by
    intro x hx
    have hTx : T x = 0 := by
      have := hx
      simpa [LinearMap.mem_ker] using this
    simp [K, hTx]
  have hker : FiniteDimensional ℝ ↥(LinearMap.ker T.toLinearMap) :=
    finiteDimensional_of_isCompactOperator_neg_id K hK (LinearMap.ker T.toLinearMap)
      (ContinuousLinearMap.isClosed_ker T) hKneg
  have hclosed : IsClosed (Set.range T) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u a hu ha
    choose x hx using hu
    obtain ⟨f, hf⟩ :
        (LinearMap.ker T.toLinearMap).ClosedComplemented :=
      Submodule.ClosedComplemented.of_finiteDimensional _
    let P : W →L[ℝ] W := (LinearMap.ker T.toLinearMap).subtypeL.comp f
    have hP_mem : ∀ x, P x ∈ LinearMap.ker T.toLinearMap := fun x => (f x).property
    have hP_id : ∀ x ∈ LinearMap.ker T.toLinearMap, P x = x := by
      intro x hx
      have h := hf ⟨x, hx⟩
      simpa [P] using congrArg Subtype.val h
    set M : Submodule ℝ W := LinearMap.ker f.toLinearMap with hMdef
    have hMclosed : IsClosed (M : Set W) := ContinuousLinearMap.isClosed_ker f
    have hdisj : ∀ v ∈ M, v ∈ LinearMap.ker T.toLinearMap → v = 0 := by
      intro v hvM hvK
      have hPv : P v = v := hP_id v hvK
      have hfv : f v = 0 := hvM
      have hzero : P v = 0 := by simp [P, hfv]
      rw [← hPv, hzero]
    have hbound : ∃ c : ℕ, ∀ m ∈ M, ‖m‖ ≤ (c : ℝ) * ‖T m‖ := by
      by_contra hcon
      push_neg at hcon
      choose m hmM hm using hcon
      have hpos : ∀ n : ℕ, 0 < ‖m (n + 1)‖ := fun n =>
        lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (hm (n + 1))
      let u : ℕ → W := fun n => ‖m (n + 1)‖⁻¹ • m (n + 1)
      have hu_norm : ∀ n, ‖u n‖ = 1 := fun n => by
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
      obtain ⟨z, φ, hφ, hz⟩ :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.exists_subseq_of_compact
          hK u 1 (fun n => (hu_norm n).le)
      have hutend : Tendsto (fun n => u (φ n)) atTop (𝓝 (-z)) := by
        have h1 : Tendsto (fun n => T (u (φ n))) atTop (𝓝 0) :=
          h0.comp hφ.tendsto_atTop
        have h2 : Tendsto (fun n => K (u (φ n))) atTop (𝓝 z) := hz
        have h3 : Tendsto (fun n => T (u (φ n)) - K (u (φ n))) atTop (𝓝 (0 - z)) :=
          h1.sub h2
        have hfun : (fun n => T (u (φ n)) - K (u (φ n))) = fun n => u (φ n) := by
          funext n
          simp [K]
        rw [hfun] at h3
        simpa using h3
      have hzM : -z ∈ M :=
        hMclosed.mem_of_tendsto hutend (Eventually.of_forall fun n => huM (φ n))
      have hTz : T (-z) = 0 :=
        tendsto_nhds_unique ((T.continuous.tendsto _).comp hutend) (h0.comp hφ.tendsto_atTop)
      have hzK : -z ∈ LinearMap.ker T.toLinearMap := by
        simpa [LinearMap.mem_ker] using hTz
      have hzero : -z = 0 := hdisj (-z) hzM hzK
      have hnorm : ‖-z‖ = 1 := by
        have hc : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 ‖-z‖) := hutend.norm
        have hc1 : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 1) := by
          simp [hu_norm]
        exact tendsto_nhds_unique hc hc1
      rw [hzero] at hnorm
      norm_num at hnorm
    obtain ⟨c, hc⟩ := hbound
    -- choose the projected preimages in `M`
    let m : ℕ → W := fun n => x n - P (x n)
    have hmM : ∀ n, m n ∈ M := by
      intro n
      have hfP : f (P (x n)) = f (x n) := by
        have h1 : P (P (x n)) = P (x n) := hP_id (P (x n)) (hP_mem (x n))
        have hval : (f (P (x n))).val = (f (x n)).val := by simpa [P] using h1
        exact Subtype.ext hval
      change f (x n - P (x n)) = 0
      rw [map_sub, hfP, sub_self]
    have hmT : ∀ n, T (m n) = u n := by
      intro n
      have hTP : T (P (x n)) = 0 := by
        have := hP_mem (x n)
        simpa [LinearMap.mem_ker] using this
      change T (x n - P (x n)) = u n
      rw [map_sub, hTP, sub_zero]
      exact hx n
    -- `u` is bounded since it converges
    have hu_bdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
      let B : ℝ := max (‖a‖ + 1) (∑ i ∈ Finset.range N, ‖u i‖)
      refine ⟨B, fun n => ?_⟩
      by_cases hn : n < N
      · refine le_trans ?_ (le_max_right _ _)
        exact Finset.single_le_sum (f := fun i => ‖u i‖) (fun i _ => norm_nonneg _)
          (Finset.mem_range.mpr hn)
      · push_neg at hn
        have hdist := hN n hn
        rw [dist_eq_norm] at hdist
        have h1 : ‖u n‖ ≤ ‖u n - a‖ + ‖a‖ := by
          have := norm_add_le (u n - a) a
          simpa [sub_add_cancel] using this
        have h2 : ‖u n‖ ≤ ‖a‖ + 1 := by linarith
        exact h2.trans (le_max_left _ _)
    obtain ⟨B, hB⟩ := hu_bdd
    have hm_bdd : ∀ n, ‖m n‖ ≤ (c : ℝ) * B := by
      intro n
      have h1 := hc (m n) (hmM n)
      have h2 : ‖T (m n)‖ = ‖u n‖ := by rw [hmT n]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hB n) (Nat.cast_nonneg c))
    obtain ⟨z, φ, hφ, hz⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.exists_subseq_of_compact
        hK m ((c : ℝ) * B) hm_bdd
    have hm_converge : Tendsto (fun n => m (φ n)) atTop (𝓝 (a - z)) := by
      have h1 : Tendsto (fun n => T (m (φ n))) atTop (𝓝 a) := by
        have := ha.comp hφ.tendsto_atTop
        simpa [hmT] using this
      have h2 : Tendsto (fun n => K (m (φ n))) atTop (𝓝 z) := hz
      have h3 : Tendsto (fun n => T (m (φ n)) - K (m (φ n))) atTop (𝓝 (a - z)) :=
        h1.sub h2
      have hfun : (fun n => T (m (φ n)) - K (m (φ n))) = fun n => m (φ n) := by
        funext n
        simp [K]
      rw [hfun] at h3
      exact h3
    have hTa : T (a - z) = a := by
      have hlimT : Tendsto (fun n => T (m (φ n))) atTop (𝓝 (T (a - z))) :=
        (T.continuous.tendsto _).comp hm_converge
      have hlimT' : Tendsto (fun n => T (m (φ n))) atTop (𝓝 a) := by
        have := ha.comp hφ.tendsto_atTop
        simpa [hmT] using this
      exact tendsto_nhds_unique hlimT hlimT'
    exact ⟨a - z, hTa⟩
  have hcok : FiniteDimensional ℝ (W ⧸ LinearMap.range T.toLinearMap) := by
    haveI : IsClosed (LinearMap.range T.toLinearMap : Set W) := by
      rw [LinearMap.range_coe]
      exact hclosed
    by_contra hinf
    obtain ⟨r, z, _, hz, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hinf
    have hlift : ∀ n, ∃ y : W, Submodule.Quotient.mk y = z n ∧ ‖y‖ < ‖z n‖ + 1 :=
      fun n => Submodule.Quotient.norm_mk_lt (z n) one_pos
    choose y hy hyn using hlift
    have hyb : ∀ n, ‖y n‖ ≤ r + 1 := fun n =>
      (hyn n).le.trans (add_le_add (hz n) le_rfl)
    obtain ⟨w, φ, hφ, hw⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.exists_subseq_of_compact
        hK y (r + 1) hyb
    have hKdiff : Tendsto (fun n : ℕ => K (y (φ (n + 1))) - K (y (φ n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => K (y (φ (n + 1)))) atTop (𝓝 w) :=
        hw.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ => K (y (φ (n + 1))) - K (y (φ n))) atTop (𝓝 (w - w)) :=
        h1.sub hw
      simpa using h2
    have hstep : ∀ n : ℕ,
        ‖z (φ (n + 1)) - z (φ n)‖ ≤ ‖K (y (φ (n + 1))) - K (y (φ n))‖ := by
      intro n
      have heq : z (φ (n + 1)) - z (φ n)
          = - (Submodule.Quotient.mk
                (K (y (φ (n + 1)) - y (φ n))) : W ⧸ LinearMap.range T.toLinearMap) := by
        have hzsub : z (φ (n + 1)) - z (φ n)
            = (Submodule.Quotient.mk (y (φ (n + 1)) - y (φ n)) :
                W ⧸ LinearMap.range T.toLinearMap) := by
          rw [← hy (φ (n + 1)), ← hy (φ n)]
          exact (map_sub (Submodule.mkQ (LinearMap.range T.toLinearMap))
            (y (φ (n + 1))) (y (φ n))).symm
        rw [hzsub]
        have hy_eq : y (φ (n + 1)) - y (φ n)
            = T (y (φ (n + 1)) - y (φ n)) - K (y (φ (n + 1)) - y (φ n)) := by
          simp [K]
        conv_lhs => rw [hy_eq]
        have hsplit : (Submodule.Quotient.mk
              (T (y (φ (n + 1)) - y (φ n)) - K (y (φ (n + 1)) - y (φ n))) :
                W ⧸ LinearMap.range T.toLinearMap)
            = (Submodule.Quotient.mk (T (y (φ (n + 1)) - y (φ n))) :
                W ⧸ LinearMap.range T.toLinearMap)
              - (Submodule.Quotient.mk (K (y (φ (n + 1)) - y (φ n))) :
                W ⧸ LinearMap.range T.toLinearMap) := by
          simpa using (map_sub (Submodule.mkQ (LinearMap.range T.toLinearMap))
            (T (y (φ (n + 1)) - y (φ n))) (K (y (φ (n + 1)) - y (φ n))))
        rw [hsplit]
        have hTzero : (Submodule.Quotient.mk
              (T (y (φ (n + 1)) - y (φ n))) : W ⧸ LinearMap.range T.toLinearMap) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨_, rfl⟩
        rw [hTzero]
        simp
      rw [heq, norm_neg]
      have hKlin : K (y (φ (n + 1)) - y (φ n)) = K (y (φ (n + 1))) - K (y (φ n)) := by
        rw [map_sub]
      rw [hKlin]
      exact Submodule.Quotient.norm_mk_le _ _
    have hnorm_tend : Tendsto (fun n : ℕ => ‖z (φ (n + 1)) - z (φ n)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => norm_nonneg _) hstep ?_
      simpa using hKdiff.norm
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖z (φ (n + 1)) - z (φ n)‖ := fun n =>
      hsep (fun h => by
        have := hφ.injective h
        omega)
    have hcontr : (1 : ℝ) ≤ 0 := ge_of_tendsto' hnorm_tend hge
    norm_num at hcontr
  exact ⟨hclosed, hker, hcok⟩

/-- If `M ≤ V` are subspaces, `M` is closed of finite codimension, then `V` is closed of finite
codimension. -/
private lemma closed_and_finiteDimensional_quotient_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M V : Submodule ℝ E} (hMV : M ≤ V) (hM : IsClosed (M : Set E))
    (hMfin : FiniteDimensional ℝ (E ⧸ M)) :
    IsClosed (V : Set E) ∧ FiniteDimensional ℝ (E ⧸ V) := by
  haveI : IsClosed (M : Set E) := hM
  haveI : FiniteDimensional ℝ (E ⧸ M) := hMfin
  have hmapfin : FiniteDimensional ℝ (Submodule.map M.mkQ V) :=
    Submodule.finiteDimensional_of_le (le_top : Submodule.map M.mkQ V ≤ ⊤)
  have hclosedMap : IsClosed ((Submodule.map M.mkQ V : Submodule ℝ (E ⧸ M)) : Set (E ⧸ M)) :=
    Submodule.closed_of_finiteDimensional _
  have hVeq : (Submodule.map M.mkQ V).comap M.mkQ = V := by
    ext x
    constructor
    · intro hx
      rw [Submodule.mem_comap, Submodule.mem_map] at hx
      obtain ⟨v, hv, hvx⟩ := hx
      have hsub' : v - x ∈ M := (Submodule.Quotient.eq M).mp hvx
      have hsub : x - v ∈ M := by
        rw [← neg_sub v x]
        exact M.neg_mem hsub'
      have hx' : x = v + (x - v) := by abel
      rw [hx']
      exact V.add_mem hv (hMV hsub)
    · intro hx
      rw [Submodule.mem_comap, Submodule.mem_map]
      exact ⟨x, hx, rfl⟩
  constructor
  · have hpre : IsClosed ((M.mkQ) ⁻¹'
        ((Submodule.map M.mkQ V : Submodule ℝ (E ⧸ M)) : Set (E ⧸ M))) :=
      hclosedMap.preimage continuous_quot_mk
    convert hpre using 1
    ext x
    constructor
    · intro hx
      rw [Set.mem_preimage]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [Set.mem_preimage] at hx
      have hx' : x ∈ (Submodule.map M.mkQ V).comap M.mkQ := by
        rw [Submodule.mem_comap]; exact hx
      rwa [hVeq] at hx'
  · haveI : FiniteDimensional ℝ ((E ⧸ M) ⧸ Submodule.map M.mkQ V) :=
      FiniteDimensional.of_surjective (Submodule.mkQ (Submodule.map M.mkQ V))
        (Submodule.mkQ_surjective _)
    exact (Submodule.quotientQuotientEquivQuotient M V hMV).finiteDimensional

/-- **Atkinson's theorem, forward direction**: a two-sided parametrix up to compact operators
implies the Fredholm condition. -/
theorem fredholmCondition_of_parametrix (D : W →L[ℝ] Y) (QL QR : Y →L[ℝ] W)
    (hL : IsCompactOperator (fun x : W => QL (D x) - x))
    (hR : IsCompactOperator (fun y : Y => D (QR y) - y)) :
    fredholmCondition D := by
  have hker : FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) := by
    let KL : W →L[ℝ] W := QL.comp D - ContinuousLinearMap.id ℝ W
    have hKL : IsCompactOperator (fun x : W => KL x) := by
      have hfun : (fun x : W => KL x) = fun x : W => QL (D x) - x := by
        funext x; simp [KL]
      rw [hfun]; exact hL
    refine finiteDimensional_of_isCompactOperator_neg_id KL hKL (LinearMap.ker D.toLinearMap)
      (ContinuousLinearMap.isClosed_ker D) ?_
    intro x hx
    have hDx : D x = 0 := by
      have := hx
      simpa [LinearMap.mem_ker] using this
    simp [KL, hDx]
  have hQR : fredholmCondition (D.comp QR) := by
    refine fredholmCondition_of_sub_id_compact (D.comp QR) ?_
    simpa using hR
  have hMclosed : IsClosed ((LinearMap.range (D.comp QR).toLinearMap : Submodule ℝ Y) : Set Y) := by
    rw [LinearMap.range_coe]
    exact hQR.1
  have hMfin : FiniteDimensional ℝ (Y ⧸ LinearMap.range (D.comp QR).toLinearMap) := hQR.2.2
  have hle : LinearMap.range (D.comp QR).toLinearMap ≤ LinearMap.range D.toLinearMap := by
    rintro z ⟨y, rfl⟩
    exact ⟨QR y, rfl⟩
  obtain ⟨hclosed, hcok⟩ :=
    closed_and_finiteDimensional_quotient_of_le hle hMclosed hMfin
  refine ⟨?_, hker, hcok⟩
  simpa [LinearMap.range_coe] using hclosed

/-- **Atkinson's theorem, converse direction**: on Banach spaces, a Fredholm operator possesses a
two-sided parametrix up to compact operators. -/
theorem exists_parametrix (D : W →L[ℝ] Y) [CompleteSpace W] [CompleteSpace Y]
    (hD : fredholmCondition D) :
    ∃ QL QR : Y →L[ℝ] W,
      IsCompactOperator (fun x : W => QL (D x) - x) ∧
      IsCompactOperator (fun y : Y => D (QR y) - y) := by
  obtain ⟨Q, p, κ, hp, hκ, hAQ, hQA⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.parametrix
      D hD
  have hpcompact : IsCompactOperator p :=
    isCompactOperator_of_finiteDimensional_range p hp
  have hκcompact : IsCompactOperator κ :=
    isCompactOperator_of_finiteDimensional_range κ hκ
  refine ⟨Q, Q, ?_, ?_⟩
  · have hfun : (fun x : W => Q (D x) - x) = fun x : W => (-p) x := by
      funext x
      simp only [ContinuousLinearMap.neg_apply]
      calc Q (D x) - x = Q (D x) - (Q (D x) + p x) := by rw [hQA x]
        _ = - p x := by abel
    rw [hfun]
    simpa using hpcompact.neg
  · have hfun : (fun y : Y => D (Q y) - y) = fun y : Y => (-κ) y := by
      funext y
      simp only [ContinuousLinearMap.neg_apply]
      calc D (Q y) - y = D (Q y) - (D (Q y) + κ y) := by rw [hAQ y]
        _ = - κ y := by abel
    rw [hfun]
    simpa using hκcompact.neg

/-- Stability of the Fredholm condition under compact perturbations. -/
theorem fredholmCondition_add_compact (D K : W →L[ℝ] Y) [CompleteSpace W] [CompleteSpace Y]
    (hD : fredholmCondition D) (hK : IsCompactOperator (fun x : W => K x)) :
    fredholmCondition (D + K) := by
  obtain ⟨QL, QR, hL, hR⟩ := exists_parametrix D hD
  refine fredholmCondition_of_parametrix (D + K) QL QR ?_ ?_
  · have hfun : (fun x : W => QL ((D + K) x) - x)
        = (fun x : W => QL (D x) - x) + (fun x : W => QL (K x)) := by
      funext x
      simp [ContinuousLinearMap.add_apply, map_add]
      abel
    rw [hfun]
    exact hL.add (hK.clm_comp QL)
  · have hfun : (fun y : Y => (D + K) (QR y) - y)
        = (fun y : Y => D (QR y) - y) + (fun y : Y => K (QR y)) := by
      funext y
      simp [ContinuousLinearMap.add_apply]
      abel
    rw [hfun]
    exact hR.add (hK.comp_clm QR)

/-- Invariance of the Fredholm condition under continuous linear equivalences of domain and
codomain. -/
theorem fredholmCondition_comp_continuousLinearEquiv
    {W' Y' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (S : W' ≃L[ℝ] W) (T : Y ≃L[ℝ] Y') :
    fredholmCondition ((T : Y →L[ℝ] Y').comp (D.comp (S : W' →L[ℝ] W))) := by
  let E : W' →L[ℝ] Y' := (T : Y →L[ℝ] Y').comp (D.comp (S : W' →L[ℝ] W))
  have hrange : Set.range E = (T : Y →L[ℝ] Y') '' Set.range D := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D (S x), ⟨S x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨S.symm w, ?_⟩
      change T (D (S (S.symm w))) = T (D w)
      rw [S.apply_symm_apply]
  have hclosed : IsClosed (Set.range E) := by
    have hpre : Set.range E = (fun y => T.symm y) ⁻¹' Set.range D := by
      rw [hrange]
      ext y
      constructor
      · rintro ⟨d, hd, rfl⟩
        simpa using hd -- T.symm (T d) = d
      · intro hy
        exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
    rw [hpre]
    exact hD.1.preimage T.symm.continuous
  have hker : FiniteDimensional ℝ ↥(LinearMap.ker E.toLinearMap) := by
    haveI : FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) := hD.2.1
    let f : LinearMap.ker E.toLinearMap →ₗ[ℝ] LinearMap.ker D.toLinearMap :=
      { toFun := fun x =>
          ⟨S x.1, by
            have hx : E x.1 = 0 := by simpa [LinearMap.mem_ker] using x.2
            have h1 : T (D (S x.1)) = 0 := hx
            have h2 : D (S x.1) = 0 := T.injective (by simpa using h1)
            simpa [LinearMap.mem_ker] using h2⟩
        map_add' := by
          intro x y
          apply Subtype.ext
          exact map_add S x.1 y.1
        map_smul' := by
          intro c x
          apply Subtype.ext
          exact map_smul S c x.1 }
    exact FiniteDimensional.of_injective f (fun x y hxy =>
      Subtype.ext (S.injective (congrArg Subtype.val hxy)))
  have hcok : FiniteDimensional ℝ (Y' ⧸ LinearMap.range E.toLinearMap) := by
    have hmap : Submodule.map T.toLinearMap (LinearMap.range D.toLinearMap)
        = LinearMap.range E.toLinearMap := by
      ext z
      constructor
      · intro hz
        rw [Submodule.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rw [LinearMap.mem_range] at hy ⊢
        obtain ⟨w, rfl⟩ := hy
        refine ⟨S.symm w, ?_⟩
        change T (D (S (S.symm w))) = T (D w)
        rw [S.apply_symm_apply]
      · intro hz
        rw [LinearMap.mem_range] at hz
        obtain ⟨x, rfl⟩ := hz
        rw [Submodule.mem_map]
        exact ⟨D (S x), ⟨S x, rfl⟩, rfl⟩
    haveI : FiniteDimensional ℝ (Y ⧸ LinearMap.range D.toLinearMap) := hD.2.2
    let e : (Y ⧸ LinearMap.range D.toLinearMap) ≃ₗ[ℝ]
        (Y' ⧸ LinearMap.range E.toLinearMap) :=
      Submodule.Quotient.equiv (LinearMap.range D.toLinearMap)
        (LinearMap.range E.toLinearMap) T.toLinearEquiv hmap
    exact e.finiteDimensional
  exact ⟨hclosed, hker, hcok⟩

/-- The Fredholm condition is open in the operator norm topology (small perturbations of a
Fredholm operator remain Fredholm). -/
theorem fredholmCondition_add_small (D : W →L[ℝ] Y) [CompleteSpace W] [CompleteSpace Y]
    (hD : fredholmCondition D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ E : W →L[ℝ] Y, ‖E‖ < ε → fredholmCondition (D + E) := by
  obtain ⟨QL, QR, hL, hR⟩ := exists_parametrix D hD
  refine ⟨1 / (‖QL‖ + 1), by positivity, fun E hE => ?_⟩
  let A : Y →L[ℝ] Y := E.comp QL
  have hA : ‖A‖ < 1 := by
    have h1 : ‖A‖ ≤ ‖E‖ * ‖QL‖ := ContinuousLinearMap.opNorm_comp_le E QL
    have hQLpos : 0 < ‖QL‖ + 1 := by positivity
    have h2 : ‖E‖ * ‖QL‖ ≤ (1 / (‖QL‖ + 1)) * ‖QL‖ :=
      mul_le_mul_of_nonneg_right hE.le (norm_nonneg QL)
    have h3 : (1 / (‖QL‖ + 1)) * ‖QL‖ < 1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_lt_one hQLpos).mpr (by linarith)
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt h2 h3)
  have hUunit : IsUnit ((1 : Y →L[ℝ] Y) + A) := by
    have hneg : IsUnit ((1 : Y →L[ℝ] Y) - (-A)) :=
      isUnit_one_sub_of_norm_lt_one (R := Y →L[ℝ] Y) (by simpa using hA)
    simpa [sub_eq_add_neg] using hneg
  obtain ⟨u, hu⟩ := hUunit
  let T : Y ≃L[ℝ] Y := ContinuousLinearEquiv.ofUnit u
  have hTcoe : (T : Y →L[ℝ] Y) = 1 + A := by
    change (u : Y →L[ℝ] Y) = 1 + A
    exact hu
  have hUD : fredholmCondition ((T : Y →L[ℝ] Y).comp D) := by
    have h := fredholmCondition_comp_continuousLinearEquiv D hD
      (ContinuousLinearEquiv.refl ℝ W) T
    simpa using h
  let KL : W →L[ℝ] W := QL.comp D - ContinuousLinearMap.id ℝ W
  have hKL : IsCompactOperator (fun x : W => KL x) := by
    have hfun : (fun x : W => KL x) = fun x : W => QL (D x) - x := by
      funext x; simp [KL]
    rw [hfun]; exact hL
  have hEK : IsCompactOperator (fun x : W => E (KL x)) := hKL.clm_comp E
  have hEKneg : IsCompactOperator (fun x : W => (-(E.comp KL)) x) := by
    simpa using hEK.neg
  have hsum : ((T : Y →L[ℝ] Y).comp D) + (-(E.comp KL)) = D + E := by
    ext x
    have hTx : (T : Y →L[ℝ] Y) (D x) = D x + E (QL (D x)) := by
      have h := congrArg (fun L : Y →L[ℝ] Y => L (D x)) hTcoe
      simpa [A, ContinuousLinearMap.add_apply] using h
    have hklx : KL x = QL (D x) - x := rfl
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply]
    rw [hTx, hklx]
    rw [map_sub]
    abel
  have hfinal : fredholmCondition (((T : Y →L[ℝ] Y).comp D) + (-(E.comp KL))) :=
    fredholmCondition_add_compact ((T : Y →L[ℝ] Y).comp D) (-(E.comp KL)) hUD hEKneg
  rwa [hsum] at hfinal

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools
