import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

/-!
# Forgetful-map fiberwise energy bounds and rigidification reduction

For any marked sequence `S'` obtained from a subsequence `S.sub θ hθ` by adding `r` extra
marks with a continuous forgetful map `π : PointedClasses g (n + S'.ℓ) → PointedClasses g (n + S.ℓ)`,
the sum of concentrating energies along any finite subset of a fiber `π⁻¹(q)` is bounded above
by the concentrating energy of `S.sub (θ ∘ ψ)` at `q`. Consequently `S'.potential h ≤ S.potential h`,
and we may rigidify any marked sequence without increasing its potential.
-/

noncomputable section

open Filter Set Metric
open scoped Manifold ContDiff ENNReal NNReal Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop
open private stableRange_of_isStable exists_forget_last_r combine_extraMarks
  eq_rec_symm_eq_rec tendsto_of_cast rigid_of_cast from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X} {J : TameJ M}
  {β : H₂ X} {g n : ℕ} {a : ℕ → StableMap J β g n}

private lemma le_liminf_add_ennreal (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun k => u k + v k) atTop := by
  have h1 : ∀ a < liminf u atTop, ∀ b < liminf v atTop,
      a + b ≤ liminf (fun k => u k + v k) atTop := by
    intro a ha b hb
    have hu : ∀ᶠ k in atTop, a ≤ u k :=
      (eventually_lt_of_lt_liminf ha).mono fun _ h => h.le
    have hv : ∀ᶠ k in atTop, b ≤ v k :=
      (eventually_lt_of_lt_liminf hb).mono fun _ h => h.le
    exact le_liminf_of_le (by isBoundedDefault) (by
      filter_upwards [hu, hv] with k hku hkv using add_le_add hku hkv)
  -- Approximate `liminf u` and `liminf v` from below.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  by_cases hu0 : liminf u atTop = 0
  · rw [hu0, zero_add]
    exact (liminf_le_liminf (Eventually.of_forall fun k => le_add_self)
      (by isBoundedDefault) (by isBoundedDefault)).trans le_self_add
  · by_cases hv0 : liminf v atTop = 0
    · rw [hv0, add_zero]
      exact (liminf_le_liminf (Eventually.of_forall fun k => le_self_add)
        (by isBoundedDefault) (by isBoundedDefault)).trans le_self_add
    · -- Use `ENNReal.le_of_forall_lt_one_mul_le` style via `(1 - δ)` scaling.
      have hfin_lim : liminf (fun k => u k + v k) atTop < ⊤ := hfin
      have hu_lt : liminf u atTop < ⊤ :=
        lt_of_le_of_lt (liminf_le_liminf (Eventually.of_forall fun k => le_self_add)
          (by isBoundedDefault) (by isBoundedDefault)) hfin_lim
      have hv_lt : liminf v atTop < ⊤ :=
        lt_of_le_of_lt (liminf_le_liminf (Eventually.of_forall fun k => le_add_self)
          (by isBoundedDefault) (by isBoundedDefault)) hfin_lim
      let ε2 : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
      have hε2_pos : 0 < ε2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
      have ha_lt : liminf u atTop - ε2 < liminf u atTop :=
        ENNReal.sub_lt_self hu_lt.ne hu0 hε2_pos.ne'
      have hb_lt : liminf v atTop - ε2 < liminf v atTop :=
        ENNReal.sub_lt_self hv_lt.ne hv0 hε2_pos.ne'
      have hle := h1 _ ha_lt _ hb_lt
      calc liminf u atTop + liminf v atTop
          ≤ ((liminf u atTop - ε2) + ε2) + ((liminf v atTop - ε2) + ε2) :=
            add_le_add le_tsub_add le_tsub_add
        _ = ((liminf u atTop - ε2) + (liminf v atTop - ε2)) + (ε2 + ε2) := by ring
        _ ≤ liminf (fun k => u k + v k) atTop + (ε : ℝ≥0∞) := by
            have hhalf : ε2 + ε2 = (ε : ℝ≥0∞) := ENNReal.add_halves (ε : ℝ≥0∞)
            rw [hhalf]
            exact add_le_add_right hle _

private lemma sum_liminf_le_liminf_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (f i) atTop ≤ liminf (fun k => ∑ i ∈ s, f i k) atTop := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_left ih _).trans (le_liminf_add_ennreal (f a) (fun k => ∑ i ∈ s, f i k))

/-- Fiberwise energy bound under a continuous forgetful map `π`. -/
theorem forget_fiber_concentration_le
    {S S' : Bubbling.Marked D a}
    (θ : ℕ → ℕ) (hθ : StrictMono θ)
    (hidx : ∀ k, S'.idx k = S.idx (θ k))
    (π : DM.PointedClasses g (n + S'.ℓ) → DM.PointedClasses g (n + S.ℓ))
    (hπ_cont : letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S.ℓ);
      Continuous π)
    (hπ_eq : ∀ k (z : (a (S'.idx k)).domain.curve.C),
      π (intoUniversal (S'.L k).curve z) =
        intoUniversal (S.L (θ k)).curve (cast (congrArg (fun m => (a m).domain.curve.C) (hidx k)) z))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (q : DM.PointedClasses g (n + S.ℓ))
    (F : Finset (DM.PointedClasses g (n + S'.ℓ)))
    (hF : ∀ p ∈ F, π p = q) :
    ∑ p ∈ F, (S'.sub ψ hψ).concentration p ≤ (S.sub (θ ∘ ψ) (hθ.comp hψ)).concentration q := by
  classical
  letI : MetricSpace (DM.PointedClasses g (n + S'.ℓ)) := D.curves.points g (n + S'.ℓ)
  letI : MetricSpace (DM.PointedClasses g (n + S.ℓ)) := D.curves.points g (n + S.ℓ)
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  unfold Bubbling.Marked.concentration
  refine le_iInf fun δ₀ => le_iInf fun hδ₀ => ?_
  -- Choose `δ > 0` so that balls `B(p, δ)` (`p ∈ F`) are pairwise disjoint and map into `B(q, δ₀)`.
  have hcont_p : ∀ p ∈ F, ∃ δp : ℝ, 0 < δp ∧ ∀ x, dist x p < δp → dist (π x) q < δ₀ := by
    intro p hp
    have hc := Metric.continuousAt_iff.mp (hπ_cont.continuousAt (x := p)) δ₀ hδ₀
    obtain ⟨δp, hδp, h⟩ := hc
    refine ⟨δp, hδp, fun x hx => ?_⟩
    rw [← hF p hp]
    exact h hx
  choose δp hδp_pos hδp_map using hcont_p
  let S_cont : Finset ℝ := F.attach.image fun p => δp p.1 p.2
  have hS_cont_ne : S_cont.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hFne
    exact ⟨δp p₀ hp₀, Finset.mem_image.mpr ⟨⟨p₀, hp₀⟩, Finset.mem_attach _ _, rfl⟩⟩
  let δ₁ : ℝ := S_cont.min' hS_cont_ne
  have hδ₁_pos : 0 < δ₁ := by
    obtain ⟨⟨p, hp⟩, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S_cont hS_cont_ne)
    change 0 < S_cont.min' hS_cont_ne
    rw [← heq]
    exact hδp_pos p hp
  have hδ₁_le : ∀ p (hp : p ∈ F), δ₁ ≤ δp p hp := fun p hp =>
    Finset.min'_le S_cont _ (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
  let pairs : Finset (DM.PointedClasses g (n + S'.ℓ) × DM.PointedClasses g (n + S'.ℓ)) :=
    (F ×ˢ F).filter (fun xy => xy.1 ≠ xy.2)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧
      ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ → 2 * δ ≤ dist p₁ p₂ := by
    by_cases hpairs : pairs.Nonempty
    · let S_dist : Finset ℝ := pairs.image fun xy => dist xy.1 xy.2 / 2
      have hS_dist_ne : S_dist.Nonempty := hpairs.image _
      let δ₂ : ℝ := S_dist.min' hS_dist_ne
      have hδ₂_pos : 0 < δ₂ := by
        obtain ⟨xy, hxy, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S_dist hS_dist_ne)
        change 0 < S_dist.min' hS_dist_ne
        rw [← heq]
        exact half_pos (dist_pos.mpr (Finset.mem_filter.mp hxy).2)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, min_le_left _ _, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
      have hmem : (p₁, p₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne⟩
      have hle : δ₂ ≤ dist p₁ p₂ / 2 :=
        Finset.min'_le S_dist _ (Finset.mem_image.mpr ⟨(p₁, p₂), hmem, rfl⟩)
      have hle' : min δ₁ δ₂ ≤ dist p₁ p₂ / 2 := (min_le_right _ _).trans hle
      linarith
    · refine ⟨δ₁, hδ₁_pos, le_rfl, fun p₁ hp₁ p₂ hp₂ hne => ?_⟩
      exfalso
      exact hpairs ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne⟩⟩
  obtain ⟨δ, hδ_pos, hδ_le₁, hδ_sep⟩ := hδ_ex
  have hpointwise : ∀ k : ℕ,
      ∑ p ∈ F, (S'.sub ψ hψ).ballEnergy p δ k ≤ (S.sub (θ ∘ ψ) (hθ.comp hψ)).ballEnergy q δ₀ k := by
    intro k
    have hk_eq : S'.idx (ψ k) = S.idx (θ (ψ k)) := hidx (ψ k)
    let U : DM.PointedClasses g (n + S'.ℓ) → Set (a (S'.idx (ψ k))).domain.curve.N := fun p =>
      {w | dist (intoUniversal (S'.L (ψ k)).curve ((a (S'.idx (ψ k))).domain.curve.ν w)) p < δ}
    have hdisj : (F : Set (DM.PointedClasses g (n + S'.ℓ))).PairwiseDisjoint U := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hw₁ hw₂
      have hw₁' : dist (intoUniversal (S'.L (ψ k)).curve ((a (S'.idx (ψ k))).domain.curve.ν w)) p₁ < δ := hw₁
      have hw₂' : dist (intoUniversal (S'.L (ψ k)).curve ((a (S'.idx (ψ k))).domain.curve.ν w)) p₂ < δ := hw₂
      have hsep := hδ_sep p₁ hp₁ p₂ hp₂ hne
      have htri := dist_triangle p₁
        (intoUniversal (S'.L (ψ k)).curve ((a (S'.idx (ψ k))).domain.curve.ν w)) p₂
      rw [dist_comm p₁ (intoUniversal (S'.L (ψ k)).curve ((a (S'.idx (ψ k))).domain.curve.ν w))] at htri
      linarith
    have hsum_biUnion : ∀ (T : Finset (DM.PointedClasses g (n + S'.ℓ))),
        (T : Set (DM.PointedClasses g (n + S'.ℓ))).PairwiseDisjoint U →
        ∑ p ∈ T, surfaceEnergy J (a (S'.idx (ψ k))).domain.curve.surface
          ((a (S'.idx (ψ k))).u ∘ (a (S'.idx (ψ k))).domain.curve.ν) (U p) ≤
        surfaceEnergy J (a (S'.idx (ψ k))).domain.curve.surface
          ((a (S'.idx (ψ k))).u ∘ (a (S'.idx (ψ k))).domain.curve.ν) (⋃ p ∈ T, U p) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp
      | @insert p T hp ih =>
        intro hd
        rw [Finset.sum_insert hp, Finset.set_biUnion_insert]
        have hd_sub : (T : Set (DM.PointedClasses g (n + S'.ℓ))).PairwiseDisjoint U :=
          hd.subset (by simp)
        have hdisj_p : Disjoint (U p) (⋃ p' ∈ T, U p') := by
          rw [Set.disjoint_iUnion₂_right]
          intro p' hp'
          exact hd (Finset.mem_insert_self p T) (Finset.mem_insert_of_mem hp') (fun h => hp (h ▸ hp'))
        exact (add_le_add_left (ih hd_sub) _).trans (surfaceEnergy_add_le_union _ _ hdisj_p)
    have hsum_le := hsum_biUnion F hdisj
    have htransport : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (L₁ : ExtraMarks (a m₁) S'.ℓ) (L₂ : ExtraMarks (a m₂) S.ℓ)
        (hπ_m : ∀ z : (a m₁).domain.curve.C,
          π (intoUniversal L₁.curve z) =
            intoUniversal L₂.curve (cast (congrArg (fun m => (a m).domain.curve.C) hm) z)),
        surfaceEnergy J (a m₁).domain.curve.surface ((a m₁).u ∘ (a m₁).domain.curve.ν)
          (⋃ p ∈ F, {w | dist (intoUniversal L₁.curve ((a m₁).domain.curve.ν w)) p < δ}) ≤
        surfaceEnergy J (a m₂).domain.curve.surface ((a m₂).u ∘ (a m₂).domain.curve.ν)
          {w | dist (intoUniversal L₂.curve ((a m₂).domain.curve.ν w)) q < δ₀} := by
      intro m₁ m₂ hm L₁ L₂ hπ_m
      subst hm
      refine surfaceEnergy_mono _ _ ?_
      intro w hw
      obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp hw
      change dist (intoUniversal L₂.curve ((a m₁).domain.curve.ν w)) q < δ₀
      have hπw : π (intoUniversal L₁.curve ((a m₁).domain.curve.ν w)) =
          intoUniversal L₂.curve ((a m₁).domain.curve.ν w) := by
        simpa only [cast_eq] using hπ_m ((a m₁).domain.curve.ν w)
      rw [← hπw]
      exact hδp_map p hp _ (lt_of_lt_of_le hwp (hδ_le₁.trans (hδ₁_le p hp)))
    exact hsum_le.trans (htransport (S'.idx (ψ k)) (S.idx (θ (ψ k))) hk_eq
      (S'.L (ψ k)) (S.L (θ (ψ k))) (hπ_eq (ψ k)))
  calc ∑ p ∈ F, (S'.sub ψ hψ).concentration p
      ≤ ∑ p ∈ F, liminf ((S'.sub ψ hψ).ballEnergy p δ) atTop :=
        Finset.sum_le_sum fun p _ => iInf_le_of_le δ (iInf_le_of_le hδ_pos le_rfl)
    _ ≤ liminf (fun k => ∑ p ∈ F, (S'.sub ψ hψ).ballEnergy p δ k) atTop :=
        sum_liminf_le_liminf_sum F _
    _ ≤ liminf ((S.sub (θ ∘ ψ) (hθ.comp hψ)).ballEnergy q δ₀) atTop :=
        liminf_le_liminf (Eventually.of_forall hpointwise)
          (by isBoundedDefault) (by isBoundedDefault)

/-- Adding extra marks with a continuous forgetful map never increases the potential. -/
theorem potential_le_of_forget
    (hE : EnergyFacts J) {h : ℝ} (hh : 0 < h) (hQ : Bubbling.Quantized D J h)
    {S S' : Bubbling.Marked D a}
    (θ : ℕ → ℕ) (hθ : StrictMono θ)
    (hidx : ∀ k, S'.idx k = S.idx (θ k))
    (π : DM.PointedClasses g (n + S'.ℓ) → DM.PointedClasses g (n + S.ℓ))
    (hπ_cont : letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S.ℓ);
      Continuous π)
    (hπ_eq : ∀ k (z : (a (S'.idx k)).domain.curve.C),
      π (intoUniversal (S'.L k).curve z) =
        intoUniversal (S.L (θ k)).curve (cast (congrArg (fun m => (a m).domain.curve.C) (hidx k)) z)) :
    S'.potential h ≤ S.potential h := by
  classical
  unfold Bubbling.Marked.potential
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun Q' => ?_
  let S'' := S'.sub ψ hψ
  let S₀ := S.sub (θ ∘ ψ) (hθ.comp hψ)
  let Q₁' := Q'.filter (fun p => ENNReal.ofReal h ≤ S''.concentration p)
  have hsum_eq :
      ∑ p ∈ Q', ((2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1 : ℕ) : ℕ∞) =
      ∑ p ∈ Q₁', ((2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1 : ℕ) : ℕ∞) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Q') fun p hp hnot => ?_
    have hnot' : ¬ ENNReal.ofReal h ≤ S''.concentration p := fun hle =>
      hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
    rcases hQ β g n a S'' p with h0 | hge
    · simp [h0]
    · exact absurd hge hnot'
  rw [hsum_eq]
  let Q₀ : Finset (DM.PointedClasses g (n + S.ℓ)) := Q₁'.image π
  refine le_trans ?_ (le_iSup_of_le (θ ∘ ψ) (le_iSup_of_le (hθ.comp hψ) (le_iSup_of_le Q₀ le_rfl)))
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  have hpart :
      ∑ p ∈ Q₁', (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) =
      ∑ q ∈ Q₀, ∑ p ∈ Q₁'.filter (fun p => π p = q),
        (2 * Nat.floor (2 * (S''.concentration p).toReal / h) - 1) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem π hp) _
  rw [hpart]
  refine Finset.sum_le_sum fun q hq => ?_
  let F := Q₁'.filter (fun p => π p = q)
  have hF_ge : ∀ p ∈ F, h ≤ (S''.concentration p).toReal := fun p hp =>
    toReal_ge_of_ofReal_le (concentration_lt_top hE S'' p)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hF_sum_enn : ∑ p ∈ F, S''.concentration p ≤ S₀.concentration q :=
    forget_fiber_concentration_le θ hθ hidx π hπ_cont hπ_eq ψ hψ q F
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hF_sum : ∑ p ∈ F, (S''.concentration p).toReal ≤ (S₀.concentration q).toReal := by
    have htr : (∑ p ∈ F, S''.concentration p).toReal = ∑ p ∈ F, (S''.concentration p).toReal :=
      ENNReal.toReal_sum (fun p _ => (concentration_lt_top hE S'' p).ne)
    rw [← htr]
    exact ENNReal.toReal_mono (concentration_lt_top hE S₀ q).ne hF_sum_enn
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hq
  have hp₀F : p₀ ∈ F := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
  have hq_ge : h ≤ (S₀.concentration (π p₀)).toReal := by
    have hle := Finset.single_le_sum (f := fun p => (S''.concentration p).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hp₀F
    exact (hF_ge p₀ hp₀F).trans (hle.trans hF_sum)
  exact fiber_sum_le F (fun p => (S''.concentration p).toReal) hh hF_ge hF_sum hq_ge

/-- Cast `PointedClasses` along an equality of mark counts. -/
private def castPointed {g a b : ℕ} (h : a = b) :
    DM.PointedClasses g a → DM.PointedClasses g b :=
  h ▸ id

private lemma castPointed_continuous {g a b : ℕ} (h : a = b) :
    letI := D.curves.points g a
    letI := D.curves.points g b
    Continuous (castPointed (g := g) h) := by
  subst h
  letI := D.curves.points g a
  exact continuous_id

private lemma castPointed_intoUniversal {g a b : ℕ} (h : a = b)
    (A : DM.StableMarked g a) (z : A.val.curve.C)
    (hC : (h ▸ A : DM.StableMarked g b).val.curve = A.val.curve) :
    castPointed h (intoUniversal A z) =
      intoUniversal (h ▸ A) (cast (congrArg (fun C : NodalCurve => C.C) hC.symm) z) := by
  subst h
  rfl

/-- Rigidify any marked sequence `S` without increasing its potential. -/
theorem exists_rigid_le_potential
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (hE : EnergyFacts J) {h : ℝ} (hh : 0 < h) (hQ : Bubbling.Quantized D J h)
    (S : Bubbling.Marked D a) :
    ∃ S' : Bubbling.Marked D a, S'.Rigid ∧ S'.potential h ≤ S.potential h := by
  classical
  let m : ℕ := n + S.ℓ
  have hm : stableRange g m := stableRange_of_isStable S.C.val S.C.property
  obtain ⟨⟨A, hA⟩, hFib⟩ := hDM
  have hDM_cf : (∃ A : CurveCharts, ∀ g k (h : stableRange g k),
      atlasComparison D.curves (A g k h) ∧ lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves :=
    ⟨⟨A, fun g k hk => ⟨(hA g k hk).2.1, (hA g k hk).2.2.1⟩⟩, hFib⟩
  have hForget := (ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.proved
    D.curves hDM_cf hReord).1
  have hrcc : rigidCurveComparison D.curves g m := (hA g m hm).2.2.2
  obtain ⟨ρ⟩ := hrcc.1 S.C
  let r : ℕ := ρ.ℓ
  let C' : StableMarked g (m + r) := ⟨addMarks S.C.val r ρ.y ρ.hy, ρ.stable⟩
  have hmr : stableRange g (m + r) := by unfold stableRange at hm ⊢; omega
  have hatlas_mr : atlasComparison D.curves (A g (m + r) hmr) := (hA g (m + r) hmr).2.1
  have hball_mem : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ∃ (B : StableMarked g (m + r))
        (hs : IsStable (markedRelation g m) (dropAux (n := m) (r := r) B.val)),
        DMcoarsePoint (markedRelation g m) ⟨_, hs⟩ =
          DMcoarsePoint (markedRelation g m) (S.L k).curve ∧
        (letI := D.curves.points g (m + r);
          Metric.hausdorffDist (pointedImage B) (pointedImage C') < 1 / ((j : ℝ) + 1)) := by
    intro j
    let ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let V : Set (StableClasses g m) :=
      {y | ∃ B : StableMarked g (m + r),
        ∃ hs : IsStable (markedRelation g m) (dropAux (n := m) (r := r) B.val),
          DMcoarsePoint (markedRelation g m) ⟨_, hs⟩ = y ∧
          (letI := D.curves.points g (m + r);
            Metric.hausdorffDist (pointedImage B) (pointedImage C') < ε)}
    have hV_ball : V ∈ rigidCurveBalls D.curves S.C ρ := ⟨ε, hε, rfl⟩
    letI : MetricSpace (StableClasses g m) := D.curves.curves g m
    have hV_int : DMcoarsePoint (markedRelation g m) S.C ∈ interior V :=
      (hrcc.2.1 S.C ρ V).mpr ⟨V, hV_ball, Subset.rfl⟩
    exact Filter.eventually_atTop.mp (S.conv (mem_interior_iff_mem_nhds.mp hV_int))
  choose N hN using hball_mem
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j prev => max (prev + 1) (N (j + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_left _ _)
  have hφ_ge : ∀ j, N j ≤ φ j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hstep : ∀ j, ∃ (B : StableMarked g (m + r))
      (hs : IsStable (markedRelation g m) (dropAux (n := m) (r := r) B.val)),
      DMcoarsePoint (markedRelation g m) ⟨_, hs⟩ =
        DMcoarsePoint (markedRelation g m) (S.L (φ j)).curve ∧
      (letI := D.curves.points g (m + r);
        Metric.hausdorffDist (pointedImage B) (pointedImage C') < 1 / ((j : ℝ) + 1)) :=
    fun j => hN j (φ j) (hφ_ge j)
  choose B hs hB_eq hB_dist using hstep
  have hL'_ex : ∀ j, ∃ L' : ExtraMarks (a (S.idx (φ j))) (S.ℓ + r),
      ∀ (h_eq : n + (S.ℓ + r) = (n + S.ℓ) + r),
        DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) (h_eq ▸ L'.curve) =
          DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) (B j) ∧
        ∃ (z : Fin r → (a (S.idx (φ j))).domain.curve.C)
          (hz : legalMarks (a (S.idx (φ j))).domain.curve.ν
            (Sum.elim (S.L (φ j)).curve.val.mark z ∘ finSumFinEquiv.symm))
          (hst : IsStable (markedRelation g ((n + S.ℓ) + r))
            (addMarks (S.L (φ j)).curve.val r z hz)),
          (h_eq ▸ L'.curve : StableMarked g ((n + S.ℓ) + r)) =
            ⟨addMarks (S.L (φ j)).curve.val r z hz, hst⟩ := by
    intro j
    obtain ⟨e₀, he₀_iso, he₀_mark⟩ := Quotient.exact (hB_eq j)
    obtain ⟨e, he⟩ := iso_mem_iff.mp he₀_iso
    have he_mark : ∀ i : Fin m, e.hom ((B j).val.mark (Fin.castAdd r i)) = (S.L (φ j)).curve.val.mark i := by
      intro i; rw [he]; exact he₀_mark i
    let z : Fin r → (a (S.idx (φ j))).domain.curve.C := fun k =>
      e.hom ((B j).val.mark (finSumFinEquiv (Sum.inr k)))
    have hmark_B : ∀ i : Fin (m + r),
        (Sum.elim (S.L (φ j)).curve.val.mark z ∘ (finSumFinEquiv (m := m) (n := r)).symm) i =
          e.hom ((B j).val.mark i) := by
      intro i
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := m) (n := r)).surjective i
      rcases u with p | q
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact (he_mark p).symm
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    have hz : legalMarks (a (S.idx (φ j))).domain.curve.ν
        (Sum.elim (S.L (φ j)).curve.val.mark z ∘ finSumFinEquiv.symm) := by
      refine ⟨fun i₁ i₂ h => ?_, fun i => ?_⟩
      · rw [hmark_B i₁, hmark_B i₂] at h
        exact (B j).val.legal.1 (e.hom.injective h)
      · rw [hmark_B i]
        rintro ⟨u, v, huv, hu, hv⟩
        refine (B j).val.legal.2 i ⟨e.lift.symm u, e.lift.symm v,
          fun h => huv (e.lift.symm.injective h), ?_, ?_⟩
        · apply e.hom.injective
          exact (e.hom_ν (e.lift.symm u)).trans (by rw [e.lift.apply_symm_apply]; exact hu)
        · apply e.hom.injective
          exact (e.hom_ν (e.lift.symm v)).trans (by rw [e.lift.apply_symm_apply]; exact hv)
    let e' : MarkedCurve.Iso (B j).val (addMarks (S.L (φ j)).curve.val r z hz) :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun i => (hmark_B i).symm }
    have hst : IsStable (markedRelation g (m + r)) (addMarks (S.L (φ j)).curve.val r z hz) := by
      let f : automorphismGroup (markedRelation g (m + r)) (addMarks (S.L (φ j)).curve.val r z hz) →
          automorphismGroup (markedRelation g (m + r)) (B j).val := fun σ =>
        ⟨e'.hom.trans (σ.val.trans e'.hom.symm), by
          obtain ⟨u, hu⟩ := iso_mem_iff.mp σ.property.1
          exact iso_mem_iff.mpr ⟨e'.trans (u.trans e'.symm), by
            ext x
            change e'.hom.symm (u.hom (e'.hom x)) = e'.hom.symm (σ.val (e'.hom x))
            rw [hu]; rfl⟩,
          fun i => by
            show e'.hom.symm (σ.val (e'.hom ((B j).val.mark i))) = (B j).val.mark i
            have hσm : σ.val ((addMarks (S.L (φ j)).curve.val r z hz).mark i) =
                (addMarks (S.L (φ j)).curve.val r z hz).mark i := σ.property.2 i
            rw [e'.hom_mark i, hσm, ← e'.hom_mark i, e'.hom.symm_apply_apply]⟩
      haveI : Finite (automorphismGroup (markedRelation g (m + r)) (B j).val) := (B j).property
      refine Finite.of_injective f fun σ τ h => Subtype.ext (Equiv.ext fun x => ?_)
      have h1 := congrArg (fun g : automorphismGroup (markedRelation g (m + r)) (B j).val =>
        g.val (e'.hom.symm x)) h
      change e'.hom.symm (σ.val (e'.hom (e'.hom.symm x))) =
        e'.hom.symm (τ.val (e'.hom (e'.hom.symm x))) at h1
      rw [e'.hom.apply_symm_apply] at h1
      exact e'.hom.symm.injective h1
    obtain ⟨L', hL'⟩ := combine_extraMarks (S.L (φ j)) z hz hst
    refine ⟨L', fun h_eq => ⟨?_, z, hz, hst, hL' h_eq⟩⟩
    rw [hL' h_eq]
    have hB_to : DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) (B j) =
        DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) ⟨addMarks (S.L (φ j)).curve.val r z hz, hst⟩ :=
      Quotient.sound ⟨e'.hom, iso_mem_iff.mpr ⟨e', rfl⟩, e'.hom_mark⟩
    exact hB_to.symm
  choose L' hL' using hL'_ex
  have hB_conv : letI := D.curves.curves g (m + r)
      Tendsto (fun j => DMcoarsePoint (markedRelation g (m + r)) (B j)) atTop
        (𝓝 (DMcoarsePoint (markedRelation g (m + r)) C')) := by
    letI : MetricSpace (StableClasses g (m + r)) := D.curves.curves g (m + r)
    letI : MetricSpace (PointedClasses g (m + r)) := D.curves.points g (m + r)
    haveI : CompactSpace (PointedClasses g (m + r)) := hatlas_mr.2.2.1
    have hproj_cont : Continuous (UniversalCurve.coarseProjQuot (markedRelation g (m + r))) :=
      hatlas_mr.2.2.2.2.1
    haveI : ConnectedSpace C'.val.curve.C := C'.val.curve.connected
    obtain ⟨z₀⟩ := (inferInstance : Nonempty C'.val.curve.C)
    have hpt_ex : ∀ j, ∃ w : (B j).val.curve.C,
        dist (intoUniversal (B j) w) (intoUniversal C' z₀) < 1 / ((j : ℝ) + 1) := by
      intro j
      haveI : ConnectedSpace (B j).val.curve.C := (B j).val.curve.connected
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (B j).val.curve.C)
      have hneB : (pointedImage (B j)).Nonempty := ⟨intoUniversal (B j) w₀, w₀, rfl⟩
      have hneC : (pointedImage C').Nonempty := ⟨intoUniversal C' z₀, z₀, rfl⟩
      have hgc := (graphClose_iff (hatlas_mr.2.2.2.2.2.2.2 (B j)).1
        (hatlas_mr.2.2.2.2.2.2.2 C').1 hneB hneC).mpr (hB_dist j)
      obtain ⟨y, ⟨w, rfl⟩, hdw⟩ := hgc.2 (intoUniversal C' z₀) ⟨z₀, rfl⟩
      exact ⟨w, by rwa [dist_comm]⟩
    choose w hw using hpt_ex
    have hw_tend : Tendsto (fun j => intoUniversal (B j) (w j)) atTop (𝓝 (intoUniversal C' z₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun j hj => ?_⟩
      have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      exact lt_of_lt_of_le (hw j) (hle.trans hK.le)
    exact (hproj_cont.tendsto (intoUniversal C' z₀)).comp hw_tend
  have h_assoc : n + (S.ℓ + r) = (n + S.ℓ) + r := (Nat.add_assoc n S.ℓ r).symm
  let C'_cast : StableMarked g (n + (S.ℓ + r)) := h_assoc.symm ▸ C'
  have hC'_back : (h_assoc ▸ C'_cast : StableMarked g ((n + S.ℓ) + r)) = C' :=
    eq_rec_symm_eq_rec h_assoc C'
  let S' : Bubbling.Marked D a :=
    { idx := S.idx ∘ φ
      mono := S.mono.comp hφ_mono
      ℓ := S.ℓ + r
      L := L'
      C := C'_cast
      conv := tendsto_of_cast h_assoc (fun j => (L' j).curve) C'_cast (by
        rw [hC'_back]
        exact hB_conv.congr (fun j => ((hL' j h_assoc).1).symm)) }
  refine ⟨S', rigid_of_cast h_assoc C'_cast (by rw [hC'_back]; exact ρ.rigid), ?_⟩
  obtain ⟨F, hFc, hF_eq⟩ := exists_forget_last_r D.curves hForget g m hm r
  let π : PointedClasses g (n + (S.ℓ + r)) → PointedClasses g (n + S.ℓ) :=
    F ∘ castPointed h_assoc
  have hπ_cont : letI := D.curves.points g (n + (S.ℓ + r)); letI := D.curves.points g (n + S.ℓ);
      Continuous π := by
    letI := D.curves.points g (n + (S.ℓ + r))
    letI := D.curves.points g ((n + S.ℓ) + r)
    letI := D.curves.points g (n + S.ℓ)
    exact hFc.comp (castPointed_continuous (D := D) h_assoc)
  have hπ_eq : ∀ k (z : (a (S'.idx k)).domain.curve.C),
      π (intoUniversal (S'.L k).curve z) =
        intoUniversal (S.L (φ k)).curve z := by
    intro k z
    obtain ⟨z_pts, hz_pts, hst_pts, hcast_eq⟩ := (hL' k h_assoc).2
    show F (castPointed h_assoc (intoUniversal (L' k).curve z)) =
      intoUniversal (S.L (φ k)).curve z
    have hP : (h_assoc ▸ (L' k).curve : StableMarked g (m + r)).val.curve =
        (a (S.idx (φ k))).domain.curve := by
      rw [hcast_eq]; rfl
    rw [castPointed_intoUniversal h_assoc (L' k).curve z hP]
    have hgen : ∀ (P Q : StableMarked g (m + r)) (hPQ : P = Q)
        (x : (a (S.idx (φ k))).domain.curve.C)
        (hP : P.val.curve = (a (S.idx (φ k))).domain.curve)
        (hQ : Q.val.curve = (a (S.idx (φ k))).domain.curve),
        intoUniversal P (cast (congrArg (fun C : NodalCurve => C.C) hP.symm) x) =
        intoUniversal Q (cast (congrArg (fun C : NodalCurve => C.C) hQ.symm) x) := by
      intro P Q hPQ x hP hQ
      subst hPQ
      rfl
    have hstep_u := hgen (h_assoc ▸ (L' k).curve)
      ⟨addMarks (S.L (φ k)).curve.val r z_pts hz_pts, hst_pts⟩ hcast_eq z hP rfl
    rw [hstep_u]
    simpa only [cast_eq] using hF_eq (S.L (φ k)).curve z_pts hz_pts hst_pts z
  exact potential_le_of_forget hE hh hQ φ hφ_mono (fun _ => rfl) π hπ_cont hπ_eq

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
end
