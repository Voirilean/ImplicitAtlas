import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ChartEquiv

/-!
# Small local generator cycles in `ℝ^{k+1}`

Proves `exists_small_cycle_in_ball`: for any ball `B(p, r)` in `ℝ^{k+1}`, there is `δ ∈ (0, r)`
and a single relative cycle `c` supported in `B(p, r)` whose boundary lies outside `B(p, δ)` and
which represents `gen₀ (k + 1)` at every point `q ∈ B(p, δ)` after translation to the origin.
-/

noncomputable section

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.XP.Completion.PairStalks
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle

private lemma standardSimplex_coord {m : ℕ} (p : Pt m) (j : Fin m) :
    (HA.GenericShuffle.affineSimplex (SA.standardVertices m) p) j =
      (p.1 j.succ : ℝ) - (p.1 (0 : Fin (m + 1)) : ℝ) := by
  change (EuclideanSpace.proj (𝕜 := ℝ) j)
    (∑ i : Fin (m + 1), (p.1 i : ℝ) • SA.standardVertices m i) = _
  rw [Fin.sum_univ_succ]
  simp only [SA.standardVertices, Fin.cons_zero, Fin.cons_succ, map_add, map_smul, map_neg,
    map_sum, PiLp.proj_apply, EuclideanSpace.single_apply, smul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
  ring

private lemma coface_apply_self_zero (k : ℕ) (i : Fin (k + 2)) (u : Pt k) :
    ((coface k i u).1 i : ℝ) = 0 := by
  have h : (coface k i u).val i = 0 := by
    rw [coface_val]
    simp [Fin.succAbove_ne]
  exact_mod_cast h

private lemma standardSimplex_bdry_dist (k : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (i : Fin (k + 2)) (u : Pt k),
      δ₀ ≤ ‖HA.GenericShuffle.affineSimplex (SA.standardVertices (k + 1)) (coface k i u)‖ := by
  let m := k + 1
  let σ₀ := HA.GenericShuffle.affineSimplex (SA.standardVertices m)
  refine ⟨1 / (2 * ((m : ℝ) + 1)), by positivity, fun i u => ?_⟩
  set p : Pt m := coface k i u
  by_contra hlt
  push_neg at hlt
  have hcoord_lt : ∀ j : Fin m,
      |(p.1 j.succ : ℝ) - (p.1 (0 : Fin (m + 1)) : ℝ)| < 1 / (2 * ((m : ℝ) + 1)) := by
    intro j
    have hle : |σ₀ p j| ≤ ‖σ₀ p‖ := by
      have hsq : |σ₀ p j| ^ 2 ≤ ∑ a : Fin m, ‖σ₀ p a‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (f := fun a : Fin m => ‖σ₀ p a‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [EuclideanSpace.norm_eq]
      exact Real.le_sqrt_of_sq_le hsq
    rw [standardSimplex_coord p j] at hle
    exact lt_of_le_of_lt hle hlt
  have hp0 : (p.1 (0 : Fin (m + 1)) : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by
    have hi0 : (p.1 i : ℝ) = 0 := coface_apply_self_zero k i u
    refine Fin.cases ?_ (fun j₀ => ?_) i hi0
    · intro h0; rw [h0]; positivity
    · intro hj0; have h := hcoord_lt j₀
      rw [hj0, zero_sub, abs_neg, abs_of_nonneg (NNReal.coe_nonneg _)] at h; exact h
  have hpsucc : ∀ j : Fin m, (p.1 j.succ : ℝ) < 1 / ((m : ℝ) + 1) := fun j => by
    have h := (abs_lt.mp (hcoord_lt j)).2
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hdiv : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp [hne]; ring
    linarith
  have hsum_eq : (p.1 (0 : Fin (m + 1)) : ℝ) + ∑ j : Fin m, (p.1 j.succ : ℝ) = 1 := by
    have hsum : ∑ a : Fin (m + 1), p.1 a = 1 := p.2
    have hsumR := congrArg (fun x : NNReal => (x : ℝ)) hsum
    simpa [NNReal.coe_sum, NNReal.coe_one, Fin.sum_univ_succ] using hsumR
  have hsum_lt : ∑ j : Fin m, (p.1 j.succ : ℝ) < (m : ℝ) * (1 / ((m : ℝ) + 1)) := by
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.succ_pos k⟩, Finset.mem_univ _⟩
    calc ∑ j : Fin m, (p.1 j.succ : ℝ)
        < ∑ _j : Fin m, (1 / ((m : ℝ) + 1)) := Finset.sum_lt_sum_of_nonempty hm_ne (fun j _ => hpsucc j)
      _ = (m : ℝ) * (1 / ((m : ℝ) + 1)) := by simp
  have hbound : 1 / (2 * ((m : ℝ) + 1)) + (m : ℝ) * (1 / ((m : ℝ) + 1)) < 1 := by
    rw [show 1 / (2 * ((m : ℝ) + 1)) + (m : ℝ) * (1 / ((m : ℝ) + 1)) =
      (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) by field_simp; ring, div_lt_one (by positivity)]
    linarith
  linarith

private lemma standardSimplex_bdd (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : Pt (k + 1),
      ‖HA.GenericShuffle.affineSimplex (SA.standardVertices (k + 1)) u‖ < M := by
  let m := k + 1
  refine ⟨(∑ i : Fin (m + 1), ‖SA.standardVertices m i‖) + 1, by positivity, fun u => ?_⟩
  have hle : ∀ i : Fin (m + 1), (u.1 i : ℝ) ≤ 1 := fun i => by
    have h1 : u.1 i ≤ ∑ a : Fin (m + 1), u.1 a :=
      Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)
    have hu : ∑ a : Fin (m + 1), u.1 a = 1 := u.2
    rw [hu] at h1
    exact_mod_cast h1
  have hnorm : ‖∑ i : Fin (m + 1), (u.1 i : ℝ) • SA.standardVertices m i‖ ≤
      ∑ i : Fin (m + 1), ‖SA.standardVertices m i‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)).trans (one_mul _).le
  exact lt_of_le_of_lt hnorm (lt_add_one _)

/-- For any ball `B(p, r)` in `ℝ^{k+1}`, there is `δ ∈ (0, r)` and a single relative cycle `c`
supported in `B(p, r)` whose boundary lies outside `B(p, δ)` and which represents `gen₀ (k + 1)`
at every point `q ∈ B(p, δ)` after translation to the origin. -/
theorem exists_small_cycle_in_ball (k : ℕ) (p : VFC.Rn (k + 1)) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      ∃ c : singularChain ℤ (VFC.Rn (k + 1)) (k + 1),
        c ∈ supp ℤ (Metric.ball p r) (k + 1) ∧
        bd ℤ k c ∈ supp ℤ (Metric.ball p δ)ᶜ k ∧
        ∀ q ∈ Metric.ball p δ,
          transEquiv q (cl ℤ ({q}ᶜ) (k + 1) c) = gen₀ (k + 1) := by
  let m := k + 1
  let σ₀ := HA.GenericShuffle.affineSimplex (SA.standardVertices m)
  obtain ⟨δ₀, hδ₀, hbdry⟩ := standardSimplex_bdry_dist k
  obtain ⟨M, hM, hbdd⟩ := standardSimplex_bdd k
  let ε : ℝ := r / (2 * M)
  have hε : 0 < ε := by positivity
  let δ : ℝ := min (ε * δ₀) (r / 2)
  have hδ : 0 < δ := lt_min (mul_pos hε hδ₀) (by positivity)
  have hδr : δ ≤ r := le_trans (min_le_right _ _) (by linarith)
  let aff : C(VFC.Rn m, VFC.Rn m) :=
    ⟨fun v => ε • v + p, (continuous_const.smul continuous_id).add continuous_const⟩
  let c : singularChain ℤ (VFC.Rn m) m := push ℤ m aff (single ℤ σ₀ 1)
  have hc_supp : c ∈ supp ℤ (Metric.ball p r) m := by
    rw [show c = single ℤ (aff.comp σ₀) 1 from push_single ℤ m aff σ₀ 1]
    refine single_mem_supp ℤ ?_ 1
    rintro _ ⟨u, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖ε • σ₀ u + p - p‖ < r
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
    have h1 : ε * ‖σ₀ u‖ < ε * M := mul_lt_mul_of_pos_left (hbdd u) hε
    have h2 : ε * M = r / 2 := by dsimp only [ε]; field_simp; ring
    linarith
  have hσ₀_rel : GA.Impl.ReliefStalk.Rel ℤ (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ m (single ℤ σ₀ 1) := by
    rw [rel_succ, bd_single']
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← single_eq_smul]
    refine single_mem_supp ℤ ?_ _
    rintro _ ⟨u, rfl⟩
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    exact hbdry i u
  have haff_maps : Set.MapsTo aff (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ (Metric.ball p δ)ᶜ := by
    intro v hv
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hv
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    show δ ≤ ‖ε • v + p - p‖
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
    exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hv hε.le)
  have hc_bd : bd ℤ k c ∈ supp ℤ (Metric.ball p δ)ᶜ k :=
    (rel_succ _ _ _).mp (pm_cl aff haff_maps hσ₀_rel).1
  refine ⟨δ, hδ, hδr, c, hc_supp, hc_bd, fun q hq => ?_⟩
  have hqsub : (Metric.ball p δ)ᶜ ⊆ ({q}ᶜ : Set (VFC.Rn m)) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hq)
  have hcomp_maps : Set.MapsTo ((subMap q).comp aff) (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ
      ({(0 : VFC.Rn m)}ᶜ) :=
    (subMap_mapsTo q).comp (haff_maps.mono_right hqsub)
  have hid_maps : Set.MapsTo (ContinuousMap.id (VFC.Rn m)) (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ
      ({(0 : VFC.Rn m)}ᶜ) :=
    fun v hv => Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hδ₀)) hv
  let H : C(VFC.Rn m × unitInterval, VFC.Rn m) :=
    ⟨fun wt => (((1 - (wt.2 : ℝ)) * ε + (wt.2 : ℝ)) • wt.1) + (1 - (wt.2 : ℝ)) • (p - q),
     ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_const).add
       (continuous_subtype_val.comp continuous_snd)).smul continuous_fst).add
       ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const)⟩
  have hH : ∀ v ∈ (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ, ∀ t : unitInterval,
      H (v, t) ∈ ({(0 : VFC.Rn m)}ᶜ : Set (VFC.Rn m)) := by
    intro v hv t hzero
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hv
    have hcoeff : 0 ≤ (1 - (t : ℝ)) * ε + (t : ℝ) := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      positivity
    have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hnorm : ((1 - (t : ℝ)) * ε + (t : ℝ)) * ‖v‖ = (1 - (t : ℝ)) * dist p q := by
      have heq : (((1 - (t : ℝ)) * ε + (t : ℝ)) • v) = -((1 - (t : ℝ)) • (p - q)) :=
        eq_neg_of_add_eq_zero_left hzero
      have hn := congrArg norm heq
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hcoeff,
        Real.norm_of_nonneg h1t, ← dist_eq_norm] at hn
      exact hn
    have hdist : dist p q < δ := by rwa [Metric.mem_ball, dist_comm] at hq
    have hle : (1 - (t : ℝ)) * δ ≤ (1 - (t : ℝ)) * ε * δ₀ := by
      have := mul_le_mul_of_nonneg_left (min_le_left (ε * δ₀) (r / 2)) h1t
      linarith
    by_cases ht1 : (t : ℝ) = 1
    · rw [ht1] at hnorm; norm_num at hnorm; rw [hnorm, norm_zero] at hv; linarith
    · have h1t_pos : 0 < 1 - (t : ℝ) := lt_of_le_of_ne h1t (fun h => ht1 (by linarith))
      have hgt : (1 - (t : ℝ)) * dist p q < (1 - (t : ℝ)) * δ :=
        mul_lt_mul_of_pos_left hdist h1t_pos
      have hlb : (1 - (t : ℝ)) * ε * δ₀ ≤ ((1 - (t : ℝ)) * ε + (t : ℝ)) * ‖v‖ := by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        nlinarith
      linarith
  have hhom := congrArg (fun f => f.hom (cl ℤ (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ m (single ℤ σ₀ 1)))
    (pairMap_homotopy ℤ (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ ({(0 : VFC.Rn m)}ᶜ) m H
      ((subMap q).comp aff) (ContinuousMap.id _)
      (fun v => by
        show ε • v + p - q =
          ((1 - ((0 : unitInterval) : ℝ)) * ε + ((0 : unitInterval) : ℝ)) • v +
          (1 - ((0 : unitInterval) : ℝ)) • (p - q)
        simp [add_sub_assoc])
      (fun v => by
        show v =
          ((1 - ((1 : unitInterval) : ℝ)) * ε + ((1 : unitInterval) : ℝ)) • v +
          (1 - ((1 : unitInterval) : ℝ)) • (p - q)
        simp)
      hH hcomp_maps hid_maps)
  have hlhs : (HomologicalComplex.homologyMap (pairMap ℤ _ _ ((subMap q).comp aff) hcomp_maps) m).hom
      (cl ℤ (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ m (single ℤ σ₀ 1)) =
      transEquiv q (cl ℤ ({q}ᶜ) m c) := by
    change pm _ _ ((subMap q).comp aff) hcomp_maps m _ =
      pm ({q}ᶜ) ({0}ᶜ) (subMap q) (subMap_mapsTo q) m (cl ℤ ({q}ᶜ) m c)
    rw [(pm_cl ((subMap q).comp aff) hcomp_maps hσ₀_rel).2]
    have hc_rel : GA.Impl.ReliefStalk.Rel ℤ ({q}ᶜ) m c := rel_mono hqsub ((rel_succ _ _ _).mpr hc_bd)
    rw [(pm_cl (subMap q) (subMap_mapsTo q) hc_rel).2]
    congr 1
    exact push_comp ℤ m aff (subMap q) (single ℤ σ₀ 1)
  have hrhs : (HomologicalComplex.homologyMap (pairMap ℤ _ _ (ContinuousMap.id _) hid_maps) m).hom
      (cl ℤ (Metric.ball (0 : VFC.Rn m) δ₀)ᶜ m (single ℤ σ₀ 1)) = gen₀ m := by
    change pm _ _ (ContinuousMap.id _) hid_maps m _ = gen₀ m
    rw [(pm_cl (ContinuousMap.id _) hid_maps hσ₀_rel).2, push_id]
    exact standardSimplex_cl m
  change transEquiv q (cl ℤ ({q}ᶜ) m c) = gen₀ m
  dsimp only at hhom
  rw [← hlhs, hhom, hrhs]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
