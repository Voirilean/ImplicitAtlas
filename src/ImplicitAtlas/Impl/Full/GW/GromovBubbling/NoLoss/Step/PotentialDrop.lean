import ImplicitAtlas.Specs.Full.GW.GromovConcentration

/-!
# Arithmetic potential drop for a single bubbling step

Given a maximal marked sequence `S₀` with finite concentration set `Q` (`q₀ ∈ Q`)
and a bubbled sequence `S'` with a forgetful map `π` satisfying the fiberwise energy
distribution bounds, the potential strictly drops: `S'.potential h < S.potential h`.
-/

noncomputable section

open Filter
open scoped ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop

lemma toReal_ge_of_ofReal_le
    {h : ℝ} {x : ℝ≥0∞} (hx : x < ⊤) (hle : ENNReal.ofReal h ≤ x) :
    h ≤ x.toReal := by
  have h1 := ENNReal.toReal_mono hx.ne hle
  by_cases hh : 0 ≤ h
  · rwa [ENNReal.toReal_ofReal hh] at h1
  · linarith [ENNReal.toReal_nonneg (a := x)]

lemma sum_floor_le_floor_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Nat.floor (f i) ≤ Nat.floor (∑ i ∈ s, f i) := by
  apply Nat.le_floor
  push_cast
  exact Finset.sum_le_sum fun i hi => Nat.floor_le (hf i hi)

lemma two_le_floor_two_mul_div {h m : ℝ} (hh : 0 < h) (hm : h ≤ m) :
    2 ≤ Nat.floor (2 * m / h) := by
  apply Nat.le_floor
  push_cast
  rw [le_div_iff₀ hh]
  linarith

lemma sum_two_mul_sub_one_add_card {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 1 ≤ f i) :
    ∑ i ∈ F, (2 * f i - 1) + F.card = 2 * ∑ i ∈ F, f i := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := hf i hi
  omega

lemma fiber_sum_le {ι : Type*} (F : Finset ι) (m : ι → ℝ) {h M : ℝ}
    (hh : 0 < h) (hm : ∀ i ∈ F, h ≤ m i)
    (hsum : ∑ i ∈ F, m i ≤ M) (hM : h ≤ M) :
    ∑ i ∈ F, (2 * Nat.floor (2 * m i / h) - 1) ≤ 2 * Nat.floor (2 * M / h) - 1 := by
  have hM_fl : 2 ≤ Nat.floor (2 * M / h) := two_le_floor_two_mul_div hh hM
  by_cases hF : F.Nonempty
  · have hcard : 1 ≤ F.card := Finset.card_pos.mpr hF
    have hfl_ge : ∀ i ∈ F, 1 ≤ Nat.floor (2 * m i / h) := fun i hi =>
      le_trans (by decide) (two_le_floor_two_mul_div hh (hm i hi))
    have hbal := sum_two_mul_sub_one_add_card F (fun i => Nat.floor (2 * m i / h)) hfl_ge
    dsimp only at hbal
    have hfl_sum : ∑ i ∈ F, Nat.floor (2 * m i / h) ≤ Nat.floor (2 * M / h) := by
      calc ∑ i ∈ F, Nat.floor (2 * m i / h)
          ≤ Nat.floor (∑ i ∈ F, (2 * m i / h)) :=
            sum_floor_le_floor_sum F _ fun i hi => div_nonneg (by linarith [hm i hi]) hh.le
        _ = Nat.floor (2 * (∑ i ∈ F, m i) / h) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ Nat.floor (2 * M / h) :=
            Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp

lemma fiber_sum_lt_of_two {ι : Type*} (F : Finset ι) (m : ι → ℝ) {h M : ℝ}
    (hh : 0 < h) (hm : ∀ i ∈ F, h ≤ m i)
    (hcard : 2 ≤ F.card) (hsum : ∑ i ∈ F, m i ≤ M) (hM : h ≤ M) :
    ∑ i ∈ F, (2 * Nat.floor (2 * m i / h) - 1) + 1 ≤ 2 * Nat.floor (2 * M / h) - 1 := by
  have hM_fl : 2 ≤ Nat.floor (2 * M / h) := two_le_floor_two_mul_div hh hM
  have hfl_ge : ∀ i ∈ F, 1 ≤ Nat.floor (2 * m i / h) := fun i hi =>
    le_trans (by decide) (two_le_floor_two_mul_div hh (hm i hi))
  have hbal := sum_two_mul_sub_one_add_card F (fun i => Nat.floor (2 * m i / h)) hfl_ge
  dsimp only at hbal
  have hfl_sum : ∑ i ∈ F, Nat.floor (2 * m i / h) ≤ Nat.floor (2 * M / h) := by
    calc ∑ i ∈ F, Nat.floor (2 * m i / h)
        ≤ Nat.floor (∑ i ∈ F, (2 * m i / h)) :=
          sum_floor_le_floor_sum F _ fun i hi => div_nonneg (by linarith [hm i hi]) hh.le
      _ = Nat.floor (2 * (∑ i ∈ F, m i) / h) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ Nat.floor (2 * M / h) :=
          Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  omega

lemma fiber_sum_lt_of_drop {ι : Type*} (F : Finset ι) (m : ι → ℝ) {h M : ℝ}
    (hh : 0 < h) (hm : ∀ i ∈ F, h ≤ m i)
    (hsum : ∑ i ∈ F, m i ≤ M - h / 2) (hM : h ≤ M) :
    ∑ i ∈ F, (2 * Nat.floor (2 * m i / h) - 1) + 1 ≤ 2 * Nat.floor (2 * M / h) - 1 := by
  have hM_fl : 2 ≤ Nat.floor (2 * M / h) := two_le_floor_two_mul_div hh hM
  by_cases hF : F.Nonempty
  · have hcard : 1 ≤ F.card := Finset.card_pos.mpr hF
    have hfl_ge : ∀ i ∈ F, 1 ≤ Nat.floor (2 * m i / h) := fun i hi =>
      le_trans (by decide) (two_le_floor_two_mul_div hh (hm i hi))
    have hbal := sum_two_mul_sub_one_add_card F (fun i => Nat.floor (2 * m i / h)) hfl_ge
    dsimp only at hbal
    have hfl_sum : ∑ i ∈ F, Nat.floor (2 * m i / h) + 1 ≤ Nat.floor (2 * M / h) := by
      apply Nat.le_floor
      push_cast
      have h1 : (∑ i ∈ F, (Nat.floor (2 * m i / h) : ℝ)) ≤ ∑ i ∈ F, (2 * m i / h) :=
        Finset.sum_le_sum fun i hi => Nat.floor_le (div_nonneg (by linarith [hm i hi]) hh.le)
      have h2 : ∑ i ∈ F, (2 * m i / h) = 2 * (∑ i ∈ F, m i) / h := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      have h3 : 2 * (∑ i ∈ F, m i) / h + 1 ≤ 2 * M / h := by
        have hne : h ≠ 0 := hh.ne'
        rw [div_add_one hne]
        exact div_le_div_of_nonneg_right (by linarith) hh.le
      linarith
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp
    omega

open Classical in
theorem potential_lt_of_bubble_data
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X}
    {J : TameJ M} {h : ℝ} (hh : 0 < h) (hQ : Bubbling.Quantized D J h)
    {β : H₂ X} {g n : ℕ} {a : ℕ → StableMap J β g n}
    {S S₀ S' : Bubbling.Marked D a}
    (hlt : ∀ (S₁ : Bubbling.Marked D a) (p : DM.PointedClasses g (n + S₁.ℓ)),
      S₁.concentration p < ⊤)
    (Q : Finset (DM.PointedClasses g (n + S₀.ℓ)))
    (q₀ : DM.PointedClasses g (n + S₀.ℓ))
    (hq₀ : q₀ ∈ Q)
    (hpot_eq : S.potential h =
      ∑ q ∈ Q, ((2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1 : ℕ) : ℕ∞))
    (hQ_ge : ∀ q ∈ Q, ENNReal.ofReal h ≤ S₀.concentration q)
    (hmax : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (∀ q ∉ Q, (S₀.sub ψ hψ).concentration q = 0) ∧
      (∀ q ∈ Q,
        Nat.floor (2 * ((S₀.sub ψ hψ).concentration q).toReal / h) =
          Nat.floor (2 * (S₀.concentration q).toReal / h)))
    (π : DM.PointedClasses g (n + S'.ℓ) → DM.PointedClasses g (n + S₀.ℓ))
    (hS' : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      ∃ (ψ₀ : ℕ → ℕ) (hψ₀ : StrictMono ψ₀),
        ∀ (Q' : Finset (DM.PointedClasses g (n + S'.ℓ))),
          (∀ p ∈ Q', ENNReal.ofReal h ≤ (S'.sub ψ hψ).concentration p) →
          (∀ p ∈ Q', π p ∈ Q) ∧
          (∀ q ∈ Q, q ≠ q₀ →
            ∑ p ∈ Q'.filter (fun p => π p = q), ((S'.sub ψ hψ).concentration p).toReal ≤
              ((S₀.sub ψ₀ hψ₀).concentration q).toReal) ∧
          ((2 ≤ (Q'.filter (fun p => π p = q₀)).card ∧
            ∑ p ∈ Q'.filter (fun p => π p = q₀), ((S'.sub ψ hψ).concentration p).toReal ≤
              ((S₀.sub ψ₀ hψ₀).concentration q₀).toReal) ∨
           ∑ p ∈ Q'.filter (fun p => π p = q₀), ((S'.sub ψ hψ).concentration p).toReal ≤
              ((S₀.sub ψ₀ hψ₀).concentration q₀).toReal - h / 2)) :
    S'.potential h < S.potential h := by
  let N : ℕ := ∑ q ∈ Q, (2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1)
  have hpot_N : S.potential h = (N : ℕ∞) := by
    rw [hpot_eq, Nat.cast_sum]
  have hq₀_real : h ≤ (S₀.concentration q₀).toReal :=
    toReal_ge_of_ofReal_le (hlt S₀ q₀) (hQ_ge q₀ hq₀)
  have hN_pos : 1 ≤ N := by
    have hfl : 2 ≤ Nat.floor (2 * (S₀.concentration q₀).toReal / h) :=
      two_le_floor_two_mul_div hh hq₀_real
    have hle : 2 * Nat.floor (2 * (S₀.concentration q₀).toReal / h) - 1 ≤ N :=
      Finset.single_le_sum (f := fun q => 2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1)
        (fun _ _ => Nat.zero_le _) hq₀
    omega
  have hS'_le : S'.potential h ≤ ((N - 1 : ℕ) : ℕ∞) := by
    unfold Bubbling.Marked.potential
    apply iSup_le; intro ψ
    apply iSup_le; intro hψ
    apply iSup_le; intro Q'
    let S'' : Bubbling.Marked D a := S'.sub ψ hψ
    let Q₁' : Finset (DM.PointedClasses g (n + S'.ℓ)) :=
      Q'.filter (fun p => ENNReal.ofReal h ≤ S''.concentration p)
    have hsum_eq :
        ∑ p ∈ Q', ((2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1 : ℕ) : ℕ∞) =
        ∑ p ∈ Q₁', ((2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1 : ℕ) : ℕ∞) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Q') fun p hp hnot => ?_
      have hnot' : ¬ ENNReal.ofReal h ≤ S''.concentration p := by
        intro hle
        exact hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
      have hc0 : S''.concentration p = 0 := by
        rcases hQ β g n a S'' p with h0 | hge
        · exact h0
        · exact absurd hge hnot'
      simp [hc0]
    rw [hsum_eq, ← Nat.cast_sum]
    norm_cast
    obtain ⟨ψ₀, hψ₀, hQ₁'_spec⟩ := hS' ψ hψ
    have hQ₁'_ge : ∀ p ∈ Q₁', ENNReal.ofReal h ≤ S''.concentration p :=
      fun p hp => (Finset.mem_filter.mp hp).2
    obtain ⟨hmaps, hother, hq₀_case⟩ := hQ₁'_spec Q₁' hQ₁'_ge
    have hm_ge : ∀ p ∈ Q₁', h ≤ (S''.concentration p).toReal := fun p hp =>
      toReal_ge_of_ofReal_le (hlt S'' p) (hQ₁'_ge p hp)
    have hpart :
        ∑ p ∈ Q₁', (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) =
        ∑ q ∈ Q, ∑ p ∈ Q₁'.filter (fun p => π p = q),
          (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun p hp => hmaps p hp) _
    rw [hpart]
    have hS₀_sub_ge : ∀ q ∈ Q, h ≤ ((S₀.sub ψ₀ hψ₀).concentration q).toReal := by
      intro q hq
      have hfl_eq := (hmax ψ₀ hψ₀).2 q hq
      have hq_real : h ≤ (S₀.concentration q).toReal :=
        toReal_ge_of_ofReal_le (hlt S₀ q) (hQ_ge q hq)
      have hfl2 : 2 ≤ Nat.floor (2 * ((S₀.sub ψ₀ hψ₀).concentration q).toReal / h) := by
        rw [hfl_eq]
        exact two_le_floor_two_mul_div hh hq_real
      have h2 : (2 : ℝ) ≤ 2 * ((S₀.sub ψ₀ hψ₀).concentration q).toReal / h := by
        have hnn : 0 ≤ 2 * ((S₀.sub ψ₀ hψ₀).concentration q).toReal / h :=
          div_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hh.le
        have hcast : (2 : ℝ) ≤ (Nat.floor (2 * ((S₀.sub ψ₀ hψ₀).concentration q).toReal / h) : ℝ) := by
          exact_mod_cast hfl2
        exact le_trans hcast (Nat.floor_le hnn)
      rw [le_div_iff₀ hh] at h2
      linarith
    have hrest :
        ∑ q ∈ Q.erase q₀, ∑ p ∈ Q₁'.filter (fun p => π p = q),
          (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) ≤
        ∑ q ∈ Q.erase q₀, (2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq
      have hqne : q ≠ q₀ := Finset.ne_of_mem_erase hq
      rw [← (hmax ψ₀ hψ₀).2 q hqQ]
      exact fiber_sum_le (Q₁'.filter (fun p => π p = q))
        (fun p => (S''.concentration p).toReal) hh
        (fun p hp => hm_ge p (Finset.mem_filter.mp hp).1)
        (hother q hqQ hqne)
        (hS₀_sub_ge q hqQ)
    have hq₀_lt :
        ∑ p ∈ Q₁'.filter (fun p => π p = q₀),
          (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) + 1 ≤
        2 * Nat.floor (2 * (S₀.concentration q₀).toReal / h) - 1 := by
      rw [← (hmax ψ₀ hψ₀).2 q₀ hq₀]
      rcases hq₀_case with ⟨hcard, hsum⟩ | hdrop
      · exact fiber_sum_lt_of_two (Q₁'.filter (fun p => π p = q₀))
          (fun p => (S''.concentration p).toReal) hh
          (fun p hp => hm_ge p (Finset.mem_filter.mp hp).1)
          hcard hsum (hS₀_sub_ge q₀ hq₀)
      · exact fiber_sum_lt_of_drop (Q₁'.filter (fun p => π p = q₀))
          (fun p => (S''.concentration p).toReal) hh
          (fun p hp => hm_ge p (Finset.mem_filter.mp hp).1)
          hdrop (hS₀_sub_ge q₀ hq₀)
    have hsplit_lhs := Finset.add_sum_erase Q
      (fun q => ∑ p ∈ Q₁'.filter (fun p => π p = q),
        (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1)) hq₀
    have hsplit_rhs := Finset.add_sum_erase Q
      (fun q => 2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1) hq₀
    dsimp only at hsplit_lhs hsplit_rhs
    have htotal :
        ∑ q ∈ Q, ∑ p ∈ Q₁'.filter (fun p => π p = q),
          (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) + 1 ≤ N := by
      rw [← hsplit_lhs]
      change (∑ p ∈ Q₁'.filter (fun p => π p = q₀),
          (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) +
        ∑ q ∈ Q.erase q₀, ∑ p ∈ Q₁'.filter (fun p => π p = q),
          (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1)) + 1 ≤
        ∑ q ∈ Q, (2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1)
      rw [← hsplit_rhs]
      omega
    omega
  rw [hpot_N]
  exact lt_of_le_of_lt hS'_le (by exact_mod_cast Nat.sub_lt (by omega) zero_lt_one)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop
end
