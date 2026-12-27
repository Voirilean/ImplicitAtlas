import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# Banach models of a complete seminormed space of representatives

A subspace of functions carrying a seminorm in which geometrically convergent series converge has a
complete realization (the separation quotient), every realization of it is complete, and two such
norms with the same underlying space and closed comparison graph give a unique topological
isomorphism of realizations which preserves representatives.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

open Filter Finset ImplicitAtlas.Full.EL
open scoped Topology

/-- A seminormed subspace in which geometrically convergent series converge. -/
structure Carrier (T : Type) [AddCommGroup T] [Module ℝ T] where
  sub : Submodule ℝ T
  nrm : T → ℝ
  nrm_add : ∀ a ∈ sub, ∀ b ∈ sub, nrm (a + b) ≤ nrm a + nrm b
  nrm_smul : ∀ (r : ℝ), ∀ a ∈ sub, nrm (r • a) = |r| * nrm a
  complete : ∀ f : ℕ → T, (∀ n, f n ∈ sub) → (∀ n, nrm (f n) ≤ (1 / 4 : ℝ) ^ n) →
    ∃ g ∈ sub, Tendsto (fun N => nrm (g - ∑ i ∈ range N, f i)) atTop (𝓝 0)

namespace Carrier

variable {T : Type} [AddCommGroup T] [Module ℝ T] (S : Carrier T)

theorem nrm_zero : S.nrm 0 = 0 := by
  have h := S.nrm_smul 0 0 S.sub.zero_mem
  simpa using h

theorem nrm_neg {a : T} (ha : a ∈ S.sub) : S.nrm (-a) = S.nrm a := by
  have h := S.nrm_smul (-1) a ha
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

theorem nrm_sub_comm {a b : T} (ha : a ∈ S.sub) (hb : b ∈ S.sub) :
    S.nrm (a - b) = S.nrm (b - a) := by
  rw [← neg_sub, S.nrm_neg (S.sub.sub_mem hb ha)]

/-- The elements of the subspace, carrying the seminorm. -/
def Pre : Type := S.sub

instance : AddCommGroup S.Pre := inferInstanceAs (AddCommGroup S.sub)

instance : Module ℝ S.Pre := inferInstanceAs (Module ℝ S.sub)

def preSeminorm : AddGroupSeminorm S.Pre where
  toFun a := S.nrm (show S.sub from a).1
  map_zero' := S.nrm_zero
  add_le' a b := S.nrm_add _ (show S.sub from a).2 _ (show S.sub from b).2
  neg' a := S.nrm_neg (show S.sub from a).2

instance : SeminormedAddCommGroup S.Pre := S.preSeminorm.toSeminormedAddCommGroup

instance : NormedSpace ℝ S.Pre where
  norm_smul_le r a := by
    show S.nrm (r • (show S.sub from a).1) ≤ ‖r‖ * S.nrm (show S.sub from a).1
    rw [S.nrm_smul r _ (show S.sub from a).2, Real.norm_eq_abs]

/-- The separation quotient realizes the subspace with its seminorm. -/
theorem exists_realization :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (rel : W → T → Prop),
      IsClassRealization W rel (S.sub : Set T) S.nrm := by
  refine ⟨SeparationQuotient S.Pre, inferInstance, inferInstance,
    fun w t => ∃ h : t ∈ S.sub, SeparationQuotient.mk (show S.Pre from ⟨t, h⟩) = w, ?_⟩
  refine
    { exists_rep := fun w => ?_
      rep_mem := fun _ _ h => h.1
      norm_rep := ?_
      rel_add := ?_
      rel_smul := ?_
      surj := fun t ht => ⟨_, ht, rfl⟩
      unique := ?_ }
  · obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk w
    exact ⟨(show S.sub from a).1, (show S.sub from a).2, rfl⟩
  · rintro w t ⟨h, rfl⟩
    exact SeparationQuotient.norm_mk _
  · rintro u v s t ⟨hs, rfl⟩ ⟨ht, rfl⟩
    exact ⟨S.sub.add_mem hs ht, SeparationQuotient.mk_add (show S.Pre from ⟨s, hs⟩)
      (show S.Pre from ⟨t, ht⟩)⟩
  · rintro r w t ⟨ht, rfl⟩
    exact ⟨S.sub.smul_mem r ht, SeparationQuotient.mk_smul r (show S.Pre from ⟨t, ht⟩)⟩
  · rintro u v t ⟨_, rfl⟩ ⟨_, rfl⟩
    rfl

variable {S} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {rel : W → T → Prop}

private theorem rel_sub (r : IsClassRealization W rel (S.sub : Set T) S.nrm) {u v : W} {s t : T}
    (hu : rel u s) (hv : rel v t) : rel (u - v) (s - t) := by
  have h := r.rel_add _ _ _ _ hu (r.rel_smul (-1) v t hv)
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- Every realization of the subspace is complete. -/
theorem completeSpace (r : IsClassRealization W rel (S.sub : Set T) S.nrm) : CompleteSpace W := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 4 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  choose a ha using fun n => r.exists_rep (u n)
  have haS : ∀ n, a n ∈ S.sub := fun n => r.rep_mem _ _ (ha n)
  obtain ⟨g, hg, hlim⟩ := S.complete (fun n => a (n + 1) - a n)
    (fun n => S.sub.sub_mem (haS _) (haS _)) fun n => by
      rw [← r.norm_rep _ _ (rel_sub r (ha (n + 1)) (ha n)), ← dist_eq_norm]
      exact (hu n (n + 1) n (Nat.le_succ n) le_rfl).le
  obtain ⟨y, hy⟩ := r.surj (g + a 0) (S.sub.add_mem hg (haS 0))
  refine ⟨y, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine hlim.congr fun N => ?_
  rw [dist_comm, dist_eq_norm, r.norm_rep _ _ (rel_sub r hy (ha N)), sum_range_sub a]
  congr 1
  abel

/-- A representative preserving bounded operator between realizations of two norms on the same
space whose comparison graph is closed. -/
theorem exists_transfer {S₁ S₂ : Carrier T} (hs : S₁.sub = S₂.sub)
    (hgraph : ∀ (f : ℕ → T) (z : T), (∀ n, f n ∈ S₁.sub) → z ∈ S₁.sub →
      (∀ n, S₁.nrm (f n) ≤ (1 / 2 : ℝ) ^ n) → (∀ n, S₂.nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) →
      S₂.nrm z = 0)
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂]
    [NormedSpace ℝ W₂] {rel₁ : W₁ → T → Prop} {rel₂ : W₂ → T → Prop}
    (r₁ : IsClassRealization W₁ rel₁ (S₁.sub : Set T) S₁.nrm)
    (r₂ : IsClassRealization W₂ rel₂ (S₂.sub : Set T) S₂.nrm) :
    ∃ e : W₁ →L[ℝ] W₂, ∀ w t, rel₁ w t → rel₂ (e w) t := by
  haveI := completeSpace r₁
  haveI := completeSpace r₂
  have hmem : ∀ {t}, t ∈ S₁.sub ↔ t ∈ S₂.sub := by
    intro t
    rw [hs]
  have key : ∀ w, ∃ v, ∀ t, rel₁ w t → rel₂ v t := by
    intro w
    obtain ⟨t, ht⟩ := r₁.exists_rep w
    have htS := r₁.rep_mem _ _ ht
    obtain ⟨v, hv⟩ := r₂.surj t (hmem.1 htS)
    refine ⟨v, fun t' ht' => ?_⟩
    have ht'S := r₁.rep_mem _ _ ht'
    have hz : t - t' ∈ S₁.sub := S₁.sub.sub_mem htS ht'S
    have h1 : S₁.nrm (t - t') = 0 := by
      rw [← r₁.norm_rep _ _ (rel_sub r₁ ht ht'), sub_self, norm_zero]
    have h2 : S₂.nrm (t - t') = 0 :=
      hgraph (fun _ => t - t') (t - t') (fun _ => hz) hz (fun n => by rw [h1]; positivity)
        fun n => by rw [sub_self, S₂.nrm_zero]; positivity
    obtain ⟨v', hv'⟩ := r₂.surj t' (hmem.1 ht'S)
    have h3 : v = v' := by
      rw [← sub_eq_zero, ← norm_eq_zero, r₂.norm_rep _ _ (rel_sub r₂ hv hv'), h2]
    rwa [h3]
  choose φ hφ using key
  have huniq : ∀ (w : W₁) (v : W₂) (t : T), rel₁ w t → rel₂ v t → φ w = v :=
    fun w v t hw hv => r₂.unique _ _ t (hφ w t hw) hv
  let L : W₁ →ₗ[ℝ] W₂ :=
    { toFun := φ
      map_add' := fun u v => by
        obtain ⟨s, hu⟩ := r₁.exists_rep u
        obtain ⟨t, hv⟩ := r₁.exists_rep v
        exact huniq _ _ _ (r₁.rel_add _ _ _ _ hu hv)
          (r₂.rel_add _ _ _ _ (hφ u s hu) (hφ v t hv))
      map_smul' := fun c u => by
        obtain ⟨s, hu⟩ := r₁.exists_rep u
        exact huniq _ _ _ (r₁.rel_smul c _ _ hu) (r₂.rel_smul c _ _ (hφ u s hu)) }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
      simpa using hu.sub_const w
    set z : W₂ := y - L w with hz
    have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]
      exact hy.sub_const (L w)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => r₁.exists_rep (u (ψ n) - w)
    obtain ⟨c, hc⟩ := r₂.exists_rep z
    have hcS : c ∈ S₁.sub := hmem.2 (r₂.rep_mem _ _ hc)
    have h0 : S₂.nrm c = 0 := by
      refine hgraph a c (fun n => r₁.rep_mem _ _ (ha n)) hcS (fun n => ?_) fun n => ?_
      · rw [← r₁.norm_rep _ _ (ha n)]
        exact (hψ n).1
      · rw [← r₂.norm_rep _ _ (rel_sub r₂ (hφ _ _ (ha n)) hc)]
        exact (hψ n).2
    have h1 : z = 0 := by
      rw [← norm_eq_zero, r₂.norm_rep _ _ hc, h0]
    exact sub_eq_zero.1 h1
  exact ⟨⟨L, hcont⟩, hφ⟩

/-- The comparison isomorphism of two realizations, characterized by representatives. -/
theorem existsUnique_compare {S₁ S₂ : Carrier T} (hs : S₁.sub = S₂.sub)
    (h12 : ∀ (f : ℕ → T) (z : T), (∀ n, f n ∈ S₁.sub) → z ∈ S₁.sub →
      (∀ n, S₁.nrm (f n) ≤ (1 / 2 : ℝ) ^ n) → (∀ n, S₂.nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) →
      S₂.nrm z = 0)
    (h21 : ∀ (f : ℕ → T) (z : T), (∀ n, f n ∈ S₂.sub) → z ∈ S₂.sub →
      (∀ n, S₂.nrm (f n) ≤ (1 / 2 : ℝ) ^ n) → (∀ n, S₁.nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) →
      S₁.nrm z = 0)
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂]
    [NormedSpace ℝ W₂] {rel₁ : W₁ → T → Prop} {rel₂ : W₂ → T → Prop}
    (r₁ : IsClassRealization W₁ rel₁ (S₁.sub : Set T) S₁.nrm)
    (r₂ : IsClassRealization W₂ rel₂ (S₂.sub : Set T) S₂.nrm) :
    ∃! e : W₁ ≃L[ℝ] W₂, ∀ w t, rel₁ w t → rel₂ (e w) t := by
  obtain ⟨φ, hφ⟩ := exists_transfer hs h12 r₁ r₂
  obtain ⟨ψ, hψ⟩ := exists_transfer hs.symm h21 r₂ r₁
  have h1 : Function.LeftInverse ψ φ := fun w => by
    obtain ⟨t, ht⟩ := r₁.exists_rep w
    exact r₁.unique _ _ t (hψ _ _ (hφ _ _ ht)) ht
  have h2 : Function.RightInverse ψ φ := fun w => by
    obtain ⟨t, ht⟩ := r₂.exists_rep w
    exact r₂.unique _ _ t (hφ _ _ (hψ _ _ ht)) ht
  refine ⟨ContinuousLinearEquiv.equivOfInverse φ ψ h1 h2, hφ, fun e he => ?_⟩
  ext w
  obtain ⟨t, ht⟩ := r₁.exists_rep w
  exact r₂.unique _ _ t (he _ _ ht) (hφ _ _ ht)

end Carrier

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

end
