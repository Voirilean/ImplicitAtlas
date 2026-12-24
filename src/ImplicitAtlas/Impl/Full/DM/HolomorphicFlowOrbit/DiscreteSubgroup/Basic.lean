import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.DiscreteSubgroup.NormMinimum
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.DiscreteSubgroup.ExponentialFibers

/-!
# Discrete additive subgroups of `ℂ` and their quotients

A discrete subgroup of `ℂ` is trivial, infinite cyclic, or a lattice; the quotient
of `ℂ` is accordingly the plane, the punctured plane, or compact.
-/

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

private theorem normSq_reduced_lt {c d s t : ℝ} (hd : d ≠ 0) (h1 : 1 ≤ c ^ 2 + d ^ 2)
    (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    (s + t * c) ^ 2 + (t * d) ^ 2 < c ^ 2 + d ^ 2 := by
  set m := Real.sqrt (c ^ 2 + d ^ 2) with hm
  have hm2 : m ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm1 : 1 ≤ m := by nlinarith
  have hc : |c| < m := by
    have hdd : 0 < d ^ 2 := by positivity
    have := sq_abs c
    nlinarith [abs_nonneg c]
  have hstc : 2 * s * t * c ≤ |c| / 2 := by
    have h2 : |s| * |t| ≤ 1 / 4 := by
      nlinarith [abs_nonneg s, abs_nonneg t]
    calc 2 * s * t * c ≤ |2 * s * t * c| := le_abs_self _
      _ = 2 * (|s| * |t|) * |c| := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
      _ ≤ 2 * (1 / 4) * |c| := by
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
      _ = |c| / 2 := by ring
  have hs2 : s ^ 2 ≤ 1 / 4 := by
    have := sq_abs s
    nlinarith [abs_nonneg s]
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have htm : t ^ 2 * m ^ 2 ≤ m ^ 2 / 4 := by nlinarith [sq_nonneg m]
  have hexp : (s + t * c) ^ 2 + (t * d) ^ 2 = s ^ 2 + 2 * s * t * c + t ^ 2 * m ^ 2 := by
    rw [hm2]; ring
  rw [hexp, ← hm2]
  nlinarith

theorem discrete_subgroup_classification (Γ : AddSubgroup ℂ)
    (hΓ : ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, Complex.abs γ < r → γ = 0) :
    (∀ γ : ℂ, γ ∈ Γ → γ = 0) ∨
    (∃ w : ℂ, w ≠ 0 ∧ ∀ γ : ℂ, γ ∈ Γ ↔ ∃ n : ℤ, γ = (n : ℂ) * w) ∨
    (∃ w1 w2 : ℂ, w1.re * w2.im - w1.im * w2.re ≠ 0 ∧
      ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2) := by
  by_cases htriv : ∀ γ : ℂ, γ ∈ Γ → γ = 0
  · exact Or.inl htriv
  right
  obtain ⟨w, ⟨hwΓ, hw0⟩, hwmin⟩ := orbitGammaNormMinimum Γ hΓ {γ | γ ∈ Γ ∧ γ ≠ 0}
    (fun γ h => h.1) (by
      obtain ⟨γ, hγ⟩ := not_forall.mp htriv
      obtain ⟨h1, h2⟩ := Classical.not_imp.mp hγ
      exact ⟨γ, h1, h2⟩)
  have hmul : ∀ n : ℤ, (n : ℂ) * w ∈ Γ := fun n => by
    rw [← zsmul_eq_mul]; exact Γ.zsmul_mem hwΓ n
  have hwpos : 0 < Complex.abs w := Complex.abs.pos hw0
  have hline : ∀ γ ∈ Γ, ∀ t : ℝ, γ = (t : ℂ) * w → ∃ n : ℤ, γ = (n : ℂ) * w := by
    intro γ hγ t ht
    have hδ : γ - (⌊t⌋ : ℂ) * w = ((Int.fract t : ℝ) : ℂ) * w := by
      rw [ht, Int.fract]; push_cast; ring
    have hδΓ : γ - (⌊t⌋ : ℂ) * w ∈ Γ := Γ.sub_mem hγ (hmul _)
    by_cases h0 : γ - (⌊t⌋ : ℂ) * w = 0
    · exact ⟨⌊t⌋, sub_eq_zero.mp h0⟩
    have hle := hwmin _ ⟨hδΓ, h0⟩
    rw [hδ, map_mul, Complex.abs_ofReal, abs_of_nonneg (Int.fract_nonneg t)] at hle
    have hlt : Int.fract t * Complex.abs w < 1 * Complex.abs w :=
      mul_lt_mul_of_pos_right (Int.fract_lt_one t) hwpos
    exact absurd hle (not_le.mpr (by rwa [one_mul] at hlt))
  by_cases hreal : ∀ γ ∈ Γ, (γ / w).im = 0
  · refine Or.inl ⟨w, hw0, fun γ => ⟨fun hγ => ?_, ?_⟩⟩
    · refine hline γ hγ (γ / w).re ?_
      have h : ((γ / w).re : ℂ) = γ / w :=
        Complex.ext (by simp) (by rw [Complex.ofReal_im, hreal γ hγ])
      rw [h, div_mul_cancel₀ γ hw0]
    · rintro ⟨n, rfl⟩
      exact hmul n
  right
  obtain ⟨w2, ⟨hw2Γ, hw2im⟩, hw2min⟩ := orbitGammaNormMinimum Γ hΓ
    {γ | γ ∈ Γ ∧ (γ / w).im ≠ 0} (fun γ h => h.1) (by
      obtain ⟨γ, hγ⟩ := not_forall.mp hreal
      obtain ⟨h1, h2⟩ := Classical.not_imp.mp hγ
      exact ⟨γ, h1, h2⟩)
  set τ : ℂ := w2 / w with hτ
  have hτw : τ * w = w2 := div_mul_cancel₀ w2 hw0
  have hw20 : w2 ≠ 0 := by
    intro h
    exact hw2im (by rw [hτ, h, zero_div]; rfl)
  have hτ1 : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h1 : 1 ≤ Complex.abs τ := by
      rw [hτ, map_div₀, one_le_div hwpos]
      exact hwmin w2 ⟨hw2Γ, hw20⟩
    have h2 : 1 ≤ Complex.normSq τ := by
      rw [← Complex.sq_abs]; nlinarith
    rw [Complex.normSq_apply] at h2
    nlinarith
  have hcomb : ∀ a b : ℤ, (a : ℂ) * w + (b : ℂ) * w2 ∈ Γ := fun a b => by
    refine Γ.add_mem (hmul a) ?_
    rw [← zsmul_eq_mul]; exact Γ.zsmul_mem hw2Γ b
  refine ⟨w, w2, ?_, fun γ => ⟨fun hγ => ?_, ?_⟩⟩
  · have hN : Complex.normSq w ≠ 0 := (Complex.normSq_pos.mpr hw0).ne'
    intro h
    apply hw2im
    rw [Complex.div_im, div_sub_div_same, div_eq_zero_iff]
    left
    linear_combination h
  · set z : ℂ := γ / w with hz
    set y : ℝ := z.im / τ.im with hy
    set x : ℝ := z.re - y * τ.re with hx
    have hzx : z = (x : ℂ) + (y : ℂ) * τ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rw [hx]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_add]
        rw [hy, div_mul_cancel₀ _ hw2im]
    set a : ℤ := round x with ha
    set b : ℤ := round y with hb
    set s : ℝ := x - a with hsdef
    set t : ℝ := y - b with htdef
    have hδ : γ - ((a : ℂ) * w + (b : ℂ) * w2) = ((s : ℂ) + (t : ℂ) * τ) * w := by
      have hγz : γ = z * w := by rw [hz, div_mul_cancel₀ γ hw0]
      rw [hγz, hzx, ← hτw, hsdef, htdef]
      push_cast
      ring
    have hδΓ : γ - ((a : ℂ) * w + (b : ℂ) * w2) ∈ Γ := Γ.sub_mem hγ (hcomb a b)
    have ht0 : t = 0 := by
      by_contra ht0
      have hmem : γ - ((a : ℂ) * w + (b : ℂ) * w2) ∈ {γ | γ ∈ Γ ∧ (γ / w).im ≠ 0} := by
        refine ⟨hδΓ, ?_⟩
        rw [hδ, mul_div_assoc, div_self hw0, mul_one]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_add]
        exact mul_ne_zero ht0 hw2im
      have hle := hw2min _ hmem
      rw [hδ, ← hτw, map_mul, map_mul] at hle
      have hle' := le_of_mul_le_mul_right hle hwpos
      have hsq : Complex.normSq τ ≤ Complex.normSq ((s : ℂ) + (t : ℂ) * τ) := by
        rw [← Complex.sq_abs, ← Complex.sq_abs]
        exact pow_le_pow_left₀ (Complex.abs.nonneg _) hle' 2
      have hlt := normSq_reduced_lt (s := s) (t := t) hw2im hτ1
        (by rw [hsdef, ha]; exact abs_sub_round x)
        (by rw [htdef, hb]; exact abs_sub_round y)
      rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add] at hsq
      nlinarith
    obtain ⟨n, hn⟩ := hline _ hδΓ s (by rw [hδ, ht0]; simp)
    refine ⟨a + n, b, ?_⟩
    rw [sub_eq_iff_eq_add] at hn
    rw [hn]
    push_cast
    ring
  · rintro ⟨a, b, rfl⟩
    exact hcomb a b

theorem quotient_homeo_plane (Γ : AddSubgroup ℂ) (hΓ : ∀ γ : ℂ, γ ∈ Γ → γ = 0) :
    Nonempty ((ℂ ⧸ Γ) ≃ₜ ℂ) := by
  have hrel : ∀ a b : ℂ, QuotientAddGroup.leftRel Γ a b → a = b := fun a b h => by
    rw [QuotientAddGroup.leftRel_apply] at h
    exact neg_add_eq_zero.mp (hΓ _ h)
  refine ⟨{ toFun := Quotient.lift (s := QuotientAddGroup.leftRel Γ) id hrel,
            invFun := fun z => (z : ℂ ⧸ Γ),
            left_inv := ?_, right_inv := fun _ => rfl,
            continuous_toFun := continuous_id.quotient_lift hrel,
            continuous_invFun := QuotientAddGroup.continuous_mk }⟩
  intro q
  induction q using QuotientAddGroup.induction_on
  rfl

theorem quotient_homeo_cylinder (Γ : AddSubgroup ℂ) (w : ℂ) (hw : w ≠ 0)
    (hΓ : ∀ γ : ℂ, γ ∈ Γ ↔ ∃ n : ℤ, γ = (n : ℂ) * w) :
    Nonempty ((ℂ ⧸ Γ) ≃ₜ ℂˣ) := by
  obtain ⟨e, hec, heo, hes, hef⟩ := orbitGammaExpFibers
  set c : ℂ := (2 * (Real.pi : ℂ)) * Complex.I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hk : c / w ≠ 0 := div_ne_zero hc0 hw
  set g : ℂ → ℂˣ := fun z => e (z * (c / w)) with hg
  have hgc : Continuous g := hec.comp (continuous_id.mul continuous_const)
  have hgo : IsOpenMap g := heo.comp (Homeomorph.mulRight₀ (c / w) hk).isOpenMap
  have hgs : Function.Surjective g := hes.comp (Homeomorph.mulRight₀ (c / w) hk).surjective
  have hgf : ∀ z u, g z = g u ↔ ∃ n : ℤ, z - u = (n : ℂ) * w := by
    intro z u
    rw [hg]
    simp only
    rw [hef]
    refine exists_congr fun n => ?_
    have h1 : z * (c / w) - u * (c / w) = (z - u) * (c / w) := by ring
    have h2 : (n : ℂ) * c = ((n : ℂ) * w) * (c / w) := by
      rw [mul_assoc, mul_div_cancel₀ c hw]
    rw [h1, h2]
    exact mul_left_inj' hk
  have hrel : ∀ a b : ℂ, QuotientAddGroup.leftRel Γ a b → g a = g b := fun a b h => by
    rw [QuotientAddGroup.leftRel_apply, hΓ] at h
    obtain ⟨n, hn⟩ := h
    refine ((hgf b a).mpr ⟨n, ?_⟩).symm
    rw [← hn]; ring
  set F : ℂ ⧸ Γ → ℂˣ := Quotient.lift (s := QuotientAddGroup.leftRel Γ) g hrel with hF
  have hFc : Continuous F := hgc.quotient_lift hrel
  have hFo : IsOpenMap F := by
    intro U hU
    have h : F '' U = g '' ((fun z : ℂ => (z : ℂ ⧸ Γ)) ⁻¹' U) := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        induction q using QuotientAddGroup.induction_on with
        | H z => exact ⟨z, hq, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, rfl⟩
    rw [h]
    exact hgo _ (hU.preimage QuotientAddGroup.continuous_mk)
  have hbij : Function.Bijective F := by
    constructor
    · intro p q hpq
      induction p using QuotientAddGroup.induction_on with
      | H a =>
        induction q using QuotientAddGroup.induction_on with
        | H b =>
          obtain ⟨n, hn⟩ := (hgf a b).mp hpq
          rw [QuotientAddGroup.eq, hΓ]
          refine ⟨-n, ?_⟩
          push_cast
          linear_combination -hn
    · intro v
      obtain ⟨z, hz⟩ := hgs v
      exact ⟨(z : ℂ ⧸ Γ), hz⟩
  exact ⟨Homeomorph.homeomorphOfContinuousOpen (Equiv.ofBijective F hbij) hFc hFo⟩

theorem quotient_compact_of_lattice (Γ : AddSubgroup ℂ) (w1 w2 : ℂ)
    (hw : w1.re * w2.im - w1.im * w2.re ≠ 0)
    (hΓ : ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2) :
    CompactSpace (ℂ ⧸ Γ) := by
  set D : ℝ := w1.re * w2.im - w1.im * w2.re with hD
  set L : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * w1 + (p.2 : ℂ) * w2 with hL
  have hLc : Continuous L :=
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  set K : Set ℂ := L '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hLc
  have huniv : (Set.univ : Set (ℂ ⧸ Γ)) = (fun z : ℂ => (z : ℂ ⧸ Γ)) '' K := by
    refine (Set.eq_univ_of_forall fun q => ?_).symm
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      set x : ℝ := (z.re * w2.im - z.im * w2.re) / D with hx
      set y : ℝ := (w1.re * z.im - w1.im * z.re) / D with hy
      have hz : z = (x : ℂ) * w1 + (y : ℂ) * w2 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rw [hx, hy, div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, eq_div_iff hw, hD]
          ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          rw [hx, hy, div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, eq_div_iff hw, hD]
          ring
      refine ⟨L (Int.fract x, Int.fract y), ⟨(Int.fract x, Int.fract y),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩, ?_⟩
      change ((L (Int.fract x, Int.fract y) : ℂ) : ℂ ⧸ Γ) = (z : ℂ ⧸ Γ)
      rw [QuotientAddGroup.eq, hΓ]
      refine ⟨⌊x⌋, ⌊y⌋, ?_⟩
      rw [hL]
      simp only [Int.fract]
      conv_lhs => rw [hz]
      push_cast
      ring
  exact ⟨by rw [huniv]; exact hKc.image QuotientAddGroup.continuous_mk⟩

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
