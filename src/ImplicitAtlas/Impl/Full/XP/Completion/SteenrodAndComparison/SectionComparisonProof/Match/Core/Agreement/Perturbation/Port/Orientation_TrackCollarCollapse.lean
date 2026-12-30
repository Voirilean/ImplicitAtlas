import VirtualFundamentalClass.Specs.RelativeOrientation

open VFC
/-!
# Collapsing the open collar of the track to its ends

McDuff–Wehrheim (arXiv:1508.01560), Definition 7.2.9 and Lemma 7.2.11 (pp. 103–104): in the
product collar `[0, ε] × 𝒦`, `[1-ε, 1] × 𝒦` of a cobordism the time coordinate can be pushed to the
boundary.  Here the cobordism is the track `track s P ⊆ ℝ × B` of a collared family `P`, with
`P t = p` for `t ≤ ε` and `P t = q` for `t ≥ 1 - ε`, and `0 < δ < ε < 1/2`.

The complement of the compact kernel `K = {δ ≤ time ≤ 1 - δ}` consists of the two disjoint open
branches `{time < δ}` and `{time > 1 - δ}`.  On it the time coordinate is replaced by `0` on the
first branch and by `1` on the second (a single continuous clamp `c`), the base point is unchanged;
the straight-line homotopy of the time coordinate stays in the same branch, hence in the track
because `P` is constant there.  The map lands in `time ∈ {0, 1}`, is the identity on points of
time `0` and `1`, and is homotopic to the identity.  The construction of the boundary inclusion and
its homotopy inverse is left to the parent card.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen
namespace TrackCollarCollapse

theorem collar_collapse_aux {X : Type*} [TopologicalSpace X] (T : Set (ℝ × X)) {ε δ : ℝ}
    (hε : ε < 1 / 2) (hδ : 0 < δ) (hδε : δ < ε)
    (hT : ∀ z ∈ T, z.1 ∈ Set.Icc (0 : ℝ) 1)
    (hlow : ∀ (t t' : ℝ) (x : X), (t, x) ∈ T → t ≤ ε → 0 ≤ t' → t' ≤ ε → (t', x) ∈ T)
    (hhigh : ∀ (t t' : ℝ) (x : X), (t, x) ∈ T → 1 - ε ≤ t → 1 - ε ≤ t' → t' ≤ 1 →
      (t', x) ∈ T) :
    let U : Set ↥T := {x | x.val.1 ∈ Set.Ioo (0 : ℝ) 1}
    let K : Set ↥T := {x | x.val.1 ∈ Set.Icc δ (1 - δ)}
    ∃ f : C(↥(Kᶜ : Set ↥T), ↥(Kᶜ : Set ↥T)),
      (∀ x, (f x).val ∉ U) ∧ (∀ x, x.val ∉ U → f x = x) ∧
        ContinuousMap.Homotopic f (ContinuousMap.id _) := by
  intro U K
  have hδ2 : 0 < 1 - 2 * δ := by linarith
  let c : ℝ → ℝ := fun t => max 0 (min 1 ((t - δ) / (1 - 2 * δ)))
  have hc : Continuous c :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
  have hc0 : ∀ t, t ≤ δ → c t = 0 := by
    intro t ht
    have h : (t - δ) / (1 - 2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ2.le
    simp only [c]
    rw [min_eq_right (by linarith), max_eq_left h]
  have hc1 : ∀ t, 1 - δ ≤ t → c t = 1 := by
    intro t ht
    have h1 : 1 ≤ (t - δ) / (1 - 2 * δ) := by
      rw [le_div_iff₀ hδ2]
      linarith
    simp only [c]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hbranch : ∀ x : ↥(Kᶜ : Set ↥T), x.val.val.1 < δ ∨ 1 - δ < x.val.val.1 := by
    intro x
    have hx : x.val ∉ K := x.property
    simp only [K, Set.mem_setOf_eq, Set.mem_Icc, not_and_or, not_le] at hx
    exact hx
  have hmem : ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ x : ↥(Kᶜ : Set ↥T),
      ((1 - τ) * c x.val.val.1 + τ * x.val.val.1, x.val.val.2) ∈ T ∧
      ((1 - τ) * c x.val.val.1 + τ * x.val.val.1) ∉ Set.Icc δ (1 - δ) := by
    intro τ hτ0 hτ1 x
    obtain ⟨hθ0, hθ1⟩ := hT _ x.val.property
    have hxT : (x.val.val.1, x.val.val.2) ∈ T := x.val.property
    rcases hbranch x with h | h
    · rw [hc0 _ h.le]
      have h1 : 0 ≤ (1 - τ) * 0 + τ * x.val.val.1 := by nlinarith [mul_nonneg hτ0 hθ0]
      have h2 : (1 - τ) * 0 + τ * x.val.val.1 ≤ x.val.val.1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hτ1) hθ0]
      exact ⟨hlow _ _ _ hxT (by linarith) h1 (by linarith), fun hh => by linarith [hh.1]⟩
    · rw [hc1 _ h.le]
      have h1 : x.val.val.1 ≤ (1 - τ) * 1 + τ * x.val.val.1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 hθ1)]
      have h2 : (1 - τ) * 1 + τ * x.val.val.1 ≤ 1 := by
        nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hθ1)]
      exact ⟨hhigh _ _ _ hxT (by linarith) (by linarith) h2, fun hh => by linarith [hh.2]⟩
  let H : unitInterval × ↥(Kᶜ : Set ↥T) → ↥(Kᶜ : Set ↥T) := fun q =>
    ⟨⟨((1 - (q.1 : ℝ)) * c q.2.val.val.1 + (q.1 : ℝ) * q.2.val.val.1, q.2.val.val.2),
      (hmem q.1 q.1.2.1 q.1.2.2 q.2).1⟩, (hmem q.1 q.1.2.1 q.1.2.2 q.2).2⟩
  have hθ : Continuous fun q : unitInterval × ↥(Kᶜ : Set ↥T) => q.2.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hτ : Continuous fun q : unitInterval × ↥(Kᶜ : Set ↥T) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hH : Continuous H := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prod_mk ?_ ?_
    · exact ((continuous_const.sub hτ).mul (hc.comp hθ)).add (hτ.mul hθ)
    · exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_snd))
  let f : C(↥(Kᶜ : Set ↥T), ↥(Kᶜ : Set ↥T)) :=
    ⟨fun x => H (0, x), hH.comp (Continuous.prod_mk continuous_const continuous_id)⟩
  have hf1 : ∀ x : ↥(Kᶜ : Set ↥T), (f x).val.val.1 = c x.val.val.1 := fun x => by
    change (1 - ((0 : unitInterval) : ℝ)) * c x.val.val.1 + ((0 : unitInterval) : ℝ) *
      x.val.val.1 = _
    simp
  have hf2 : ∀ x : ↥(Kᶜ : Set ↥T), (f x).val.val.2 = x.val.val.2 := fun x => rfl
  refine ⟨f, ?_, ?_, ⟨⟨⟨H, hH⟩, fun x => rfl, fun x => ?_⟩⟩⟩
  · intro x hx
    have hx' : (f x).val.val.1 ∈ Set.Ioo (0 : ℝ) 1 := hx
    rw [hf1] at hx'
    rcases hbranch x with h | h
    · rw [hc0 _ h.le] at hx'
      exact lt_irrefl _ hx'.1
    · rw [hc1 _ h.le] at hx'
      exact lt_irrefl _ hx'.2
  · intro x hx
    have hx' : ¬ (x.val.val.1 ∈ Set.Ioo (0 : ℝ) 1) := hx
    obtain ⟨h0, h1⟩ := hT _ x.val.property
    have hθ' : x.val.val.1 = 0 ∨ x.val.val.1 = 1 := by
      by_contra hcon
      push_neg at hcon
      exact hx' ⟨lt_of_le_of_ne h0 (Ne.symm hcon.1), lt_of_le_of_ne h1 hcon.2⟩
    have hcθ : c x.val.val.1 = x.val.val.1 := by
      rcases hθ' with h | h
      · rw [h]
        exact hc0 0 hδ.le
      · rw [h]
        exact hc1 1 (by linarith)
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (hf1 x).trans hcθ
    · exact hf2 x
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (1 - ((1 : unitInterval) : ℝ)) * c x.val.val.1 + ((1 : unitInterval) : ℝ) *
        x.val.val.1 = x.val.val.1
      simp
    · rfl

end TrackCollarCollapse

open TrackCollarCollapse in
theorem track_collar_collapse :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P →
    ∀ ε : ℝ, 0 < ε → ε < 1/2 → (∀ t ≤ ε, P t = p) → (∀ t ≥ 1-ε, P t = q) →
    ∀ δ : ℝ, 0 < δ → δ < ε →
      let U : Set ↥(track s P) := {x | x.val.1 ∈ Set.Ioo (0 : ℝ) 1}
      let K : Set ↥(track s P) := {x | x.val.1 ∈ Set.Icc δ (1-δ)}
      ∃ f : C(↥(Kᶜ : Set ↥(track s P)), ↥(Kᶜ : Set ↥(track s P))),
        (∀ x, (f x).val ∉ U) ∧
        (∀ x, x.val ∉ U → f x = x) ∧
        ContinuousMap.Homotopic f (ContinuousMap.id _) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d _ W p q _ _ c₀ c₁ _ _ P _ ε hε0 hε1 hp' hq'
    δ hδ hδε
  refine collar_collapse_aux (track s P) hε1 hδ hδε (fun z hz => hz.1) ?_ ?_
  · intro t t' x hx ht ht'0 ht'
    refine ⟨⟨ht'0, by linarith⟩, ?_⟩
    have h1 := hx.2
    change (s + P t) x = 0 at h1
    change (s + P t') x = 0
    rw [hp' t' ht', ← hp' t ht]
    exact h1
  · intro t t' x hx ht ht' ht'1
    refine ⟨⟨by linarith [hx.1.1], ht'1⟩, ?_⟩
    have h1 := hx.2
    change (s + P t) x = 0 at h1
    change (s + P t') x = 0
    rw [hq' t' ht', ← hq' t ht]
    exact h1

end XT3PertGen
end
