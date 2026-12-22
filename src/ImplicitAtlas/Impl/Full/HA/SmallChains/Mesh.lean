import ImplicitAtlas.Impl.Full.HA.SmallChains.Chains

/-! # Mesh of iterated barycentric subdivision and eventual smallness

Each simplex of the subdivision is a barycentric subsimplex of a flag of faces, which
contracts the oscillation of affine coordinates by `q / (q+1)`.  With the Lebesgue number
lemma, a high enough iterate of `S` makes any chain small with respect to an open cover
(Hatcher, Proposition 2.21; the mesh estimate follows the upstream rational version).
-/
open CategoryTheory TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
namespace ImplicitAtlas.Full.HA.SmallChains
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {q : ℕ}

def flagPiece (τ : C(Pt q, Pt q)) : Prop :=
  ∃ F : Fin (q+1) → Finset (Fin (q+1)),
    (∀ j, (F j).Nonempty) ∧
    (∀ j k, F j ⊆ F k ∨ F k ⊆ F j) ∧
    ∀ (u : Pt q) (i : Fin (q+1)), ((τ u).val i : ℝ) =
      ∑ j : Fin (q+1), if i ∈ F j then (u.val j : ℝ) / ((F j).card : ℝ) else 0

theorem baryF_val {n : ℕ} (F : Finset (Fin (n+1))) (hF : F.Nonempty) (i : Fin (n+1)) :
    (baryF F hF).val i = if i ∈ F then ((F.card : ℕ) : ℝ≥0)⁻¹ else 0 := rfl

theorem coface_baryF (q : ℕ) (i : Fin (q+2)) (F : Finset (Fin (q+1))) (hF : F.Nonempty) :
    coface q i (baryF F hF) = baryF (F.image i.succAbove) (hF.image _) := by
  refine Subtype.ext (funext fun j : Fin (q+2) => ?_)
  rw [coface_val, baryF_val, Finset.card_image_of_injective _ (Fin.succAbove_right_injective)]
  by_cases hj : j ∈ F.image i.succAbove
  · obtain ⟨l₀, hl₀F, hl₀⟩ := Finset.mem_image.mp hj
    rw [if_pos hj, Finset.sum_eq_single l₀]
    · rw [if_pos hl₀, baryF_val, if_pos hl₀F]
    · intro l _ hl
      have : i.succAbove l ≠ j := fun h => hl (Fin.succAbove_right_injective (h.trans hl₀.symm))
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : i.succAbove l = j
    · have : l ∉ F := fun hl => hj (Finset.mem_image.mpr ⟨l, hl, h⟩)
      rw [if_pos h, baryF_val, if_neg this]
    · rw [if_neg h]

def FlagT {n k : ℕ} (v : Fin (k+1) → Pt n) : Prop :=
  ∃ F : Fin (k+1) → Finset (Fin (n+1)), (∀ j l, F j ⊆ F l ∨ F l ⊆ F j) ∧
    ∀ j, ∃ h : (F j).Nonempty, v j = baryF (F j) h

theorem flagT_push {q k : ℕ} (i : Fin (q+2)) (v : Fin (k+1) → Pt q) (hv : FlagT v) :
    FlagT (fun j => coface q i (v j)) := by
  obtain ⟨F, hc, hv⟩ := hv
  refine ⟨fun j => (F j).image i.succAbove, ?_, ?_⟩
  · intro j l
    rcases hc j l with h | h
    · exact Or.inl (Finset.image_subset_image h)
    · exact Or.inr (Finset.image_subset_image h)
  · intro j
    obtain ⟨h, hj⟩ := hv j
    exact ⟨h.image _, by
      show coface q i (v j) = _
      rw [hj, coface_baryF]⟩

theorem flagT_cone {n k : ℕ} (v : Fin (k+1) → Pt n) (hv : FlagT v) :
    FlagT (Fin.cons (baryPt n) v : Fin (k+2) → Pt n) := by
  obtain ⟨F, hc, hv⟩ := hv
  refine ⟨(Fin.cons Finset.univ F : Fin (k+2) → Finset (Fin (n+1))), ?_, ?_⟩
  · intro j l
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) l
    · simp
    · simp
    · simp
    · simpa using hc j l
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨by simp, by simp [baryPt]⟩
    · obtain ⟨h, hj⟩ := hv j
      exact ⟨by simpa using h, by simpa using hj⟩

theorem mapDomain_mem_supported {α β : Type} (f : α → β) (S : Set α) (T : Set β)
    (hST : ∀ a ∈ S, f a ∈ T) (s : α →₀ R) (hs : s ∈ Finsupp.supported R R S) :
    Finsupp.mapDomain f s ∈ Finsupp.supported R R T := by
  classical
  rw [Finsupp.mem_supported] at hs ⊢
  intro x hx
  have := Finsupp.mapDomain_support hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp this
  exact hST a (hs ha)

theorem sdA_mem_supported (q : ℕ) :
    sdA R q ∈ Finsupp.supported R R {v : Fin (q+1) → Pt q | FlagT v} := by
  induction q with
  | zero =>
    refine Finsupp.single_mem_supported R 1 ?_
    refine ⟨fun _ => Finset.univ, fun j l => Or.inl (Finset.Subset.refl _), fun j => ?_⟩
    exact ⟨Finset.univ_nonempty, rfl⟩
  | succ q ih =>
    rw [sdA_succ]
    have hB : Bq R q ∈ Finsupp.supported R R {w : Fin (q+1) → Pt (q+1) | FlagT w} := by
      unfold Bq
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact mapDomain_mem_supported R (fun (v : Fin (q+1) → Pt q) j => coface q i (v j))
        {v | FlagT v} {w | FlagT w} (fun v hv => flagT_push i v hv) _ ih
    exact mapDomain_mem_supported R
      (fun (v : Fin (q+1) → Pt (q+1)) => (Fin.cons (baryPt (q+1)) v : Fin (q+2) → Pt (q+1)))
      {v | FlagT v} {w | FlagT w} (fun v hv => flagT_cone v hv) _ hB

theorem flagPiece_affSimp {q : ℕ} (v : Fin (q+1) → Pt q) (hv : FlagT v) :
    flagPiece (affSimp v) := by
  obtain ⟨F, hc, hv⟩ := hv
  refine ⟨F, fun j => (hv j).1, hc, fun u i => ?_⟩
  rw [affSimp_val, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h, hj⟩ := hv j
  rw [NNReal.coe_mul, hj, baryF_val]
  split_ifs <;> simp [div_eq_mul_inv]

theorem Sop_mem_flag (q : ℕ) (σ : C(Pt q, X)) :
    Sop R X q (single R σ 1) ∈ Submodule.span R
      {c : singularChain R X q | ∃ τ : C(Pt q, Pt q), flagPiece τ ∧
        c = single R (σ.comp τ) 1} := by
  rw [Sop_single, one_smul]
  have h := sdA_mem_supported R q
  rw [Finsupp.supported_eq_span_single] at h
  have h2 := Submodule.apply_mem_span_image_of_mem_span (push R q σ ∘ₗ aff R) h
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨affSimp v, flagPiece_affSimp v hv, ?_⟩
  show push R q σ (aff R (Finsupp.single v 1)) = _
  rw [aff_single, push_single]

/-! ## Oscillation estimate -/

private def faceMean {q : ℕ} (a : Fin (q+1) → ℝ) (s : Finset (Fin (q+1))) : ℝ :=
  (∑ i ∈ s, a i) / (s.card : ℝ)

private lemma faceMean_bound {q : ℕ} (a : Fin (q+1) → ℝ)
    (s : Finset (Fin (q+1))) (hs : s.Nonempty) (c M : ℝ)
    (h : ∑ i ∈ s, |a i - c| ≤ (s.card : ℝ) * M) :
    |faceMean a s - c| ≤ M := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have he : faceMean a s - c = (∑ i ∈ s, (a i - c)) / (s.card : ℝ) := by
    rw [faceMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm M]
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

private lemma nested_faceMean {q : ℕ} (a : Fin (q+1) → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (ha : ∀ i j, |a i - a j| ≤ r)
    (s t : Finset (Fin (q+1))) (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) :
    |faceMean a s - faceMean a t| ≤ ((q : ℝ) / ((q : ℝ)+1)) * r := by
  apply faceMean_bound a s hs
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_sub_comm]
  apply faceMean_bound a t ht
  have hit := hst hi
  have hcard : (t.card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast (show t.card ≤ q + 1 by simpa using Finset.card_le_univ t)
  have hc : (t.erase i).card + 1 = t.card := Finset.card_erase_add_one hit
  have hc' : ((t.erase i).card : ℝ) + 1 = (t.card : ℝ) := by exact_mod_cast hc
  calc
    ∑ j ∈ t, |a j - a i| = ∑ j ∈ t.erase i, |a j - a i| := by
      simpa using (Finset.sum_erase_add _ (fun j => |a j - a i|) hit).symm
    _ ≤ ∑ _j ∈ t.erase i, r := Finset.sum_le_sum fun j _ => ha j i
    _ = ((t.erase i).card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t.card : ℝ) * ((q : ℝ) / ((q : ℝ)+1) * r) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hr
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (q : ℝ) + 1)]
      nlinarith

theorem flagPiece_oscillation {q : ℕ} (τ : C(Pt q, Pt q)) (hτ : flagPiece τ)
    (a : Fin (q+1) → ℝ) (r : ℝ) (hr : 0 ≤ r) (ha : ∀ i j, |a i - a j| ≤ r) :
    ∃ b : Fin (q+1) → ℝ,
      (∀ u : Pt q, (∑ i, a i * ((τ u).val i : ℝ)) = ∑ i, b i * (u.val i : ℝ)) ∧
      ∀ i j, |b i - b j| ≤ ((q : ℝ) / ((q : ℝ)+1)) * r := by
  obtain ⟨F, hF, hn, he⟩ := hτ
  refine ⟨fun i => faceMean a (F i), ?_, ?_⟩
  · intro u
    simp_rw [he u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun i => i ∈ F j) = F j := by ext; simp
    rw [hfil, ← Finset.sum_mul, faceMean]
    ring
  · intro i j
    rcases hn i j with h | h
    · exact nested_faceMean a r hr ha _ _ (hF i) (hF j) h
    · rw [abs_sub_comm]
      exact nested_faceMean a r hr ha _ _ (hF j) (hF i) h

private abbrev Parameter (q : ℕ) :=
  {u : Fin (q+1) → ℝ≥0 // ∑ i, u i = 1}

private theorem compact_parameter (q : ℕ) : CompactSpace (Parameter q) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (a := (0 : Fin (q+1) → ℝ≥0)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro u hu
  change ∑ i, u i = 1 at hu
  refine ⟨fun i => zero_le _, fun i => ?_⟩
  change u i ≤ 1
  exact (Finset.single_le_sum (f := u) (fun j _ => zero_le _) (Finset.mem_univ i)).trans_eq hu

private def boundedCoordinates (φ : C(Pt q, Pt q)) (r : ℝ) : Prop :=
  ∀ i : Fin (q+1), ∃ a : Fin (q+1) → ℝ,
    (∀ u : Pt q, ((φ u).val i : ℝ) = ∑ j, a j * (u.val j : ℝ)) ∧
    ∀ j k, |a j - a k| ≤ r

private theorem bounded_id (q : ℕ) : boundedCoordinates (ContinuousMap.id (Pt q)) 1 := by
  intro i
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · intro u
    simp [ite_mul]
  · intro j k
    change |(if i = j then (1 : ℝ) else 0) - (if i = k then 1 else 0)| ≤ 1
    split_ifs <;> norm_num

private theorem bounded_ball {φ : C(Pt q, Pt q)} {r δ : ℝ}
    (hφ : boundedCoordinates φ r) (hδ : 0 < δ) (hr : r < δ) :
    ∃ x : Parameter q, ∀ u : Pt q, (φ u : Parameter q) ∈ Metric.ball x δ := by
  let e : Parameter q := ⟨fun j => if 0 = j then 1 else 0, by simp⟩
  refine ⟨φ e, fun u => ?_⟩
  change dist (α := Fin (q+1) → ℝ≥0) (φ u).val (φ e).val < δ
  rw [dist_pi_lt_iff hδ]
  intro i
  obtain ⟨a, ha, hd⟩ := hφ i
  have hsum : (∑ j : Fin (q+1), (u.val j : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]
    exact_mod_cast (show ∑ j : Fin (q+1), u.val j = 1 from u.property)
  have he : ((φ e).val i : ℝ) = a 0 := by
    rw [ha, Finset.sum_eq_single (0 : Fin (q+1))]
    · simp [e]
    · intro j _ hj
      simp [e, Ne.symm hj]
    · simp
  rw [NNReal.dist_eq, ha u, he]
  apply lt_of_le_of_lt _ hr
  calc
    _ = |∑ j : Fin (q+1), (a j - a 0) * (u.val j : ℝ)| := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ j : Fin (q+1), |(a j - a 0) * (u.val j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (q+1), r * (u.val j : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hd j 0) (NNReal.coe_nonneg _)
    _ = r := by rw [← Finset.mul_sum, hsum, mul_one]

/-! ## Small chains -/

variable {κ : Type} (U : κ → Set X)

/-- The `R`-span of the singular simplices contained in some member of the cover. -/
def Sm (m : ℕ) : Submodule R (singularChain R X m) :=
  Submodule.span R {y | ∃ σ : C(Pt m, X), (∃ k, Set.range σ ⊆ U k) ∧ y = single R σ 1}

theorem push_mem_Sm (σ : C(Pt q, X)) (k : κ) (hσ : Set.range σ ⊆ U k) (m : ℕ)
    (w : singularChain R (Pt q) m) : push R m σ w ∈ Sm R U m := by
  refine chain_induction R m (P := fun w => push R m σ w ∈ Sm R U m) ?_ ?_ ?_ w
  · simp only [map_zero]; exact zero_mem _
  · intro x y hx hy; simp only [map_add]; exact add_mem hx hy
  · intro τ a
    rw [push_single, single_eq_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.comp τ, ⟨k, ?_⟩, rfl⟩)
    rintro _ ⟨u, rfl⟩
    exact hσ (Set.mem_range_self _)

theorem Sop_mem_Sm (m : ℕ) (z : singularChain R X m) (hz : z ∈ Sm R U m) :
    Sop R X m z ∈ Sm R U m := by
  have key : Sm R U m ≤ (Sm R U m).comap (Sop R X m) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, ⟨k, hk⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Sop_single, one_smul]
    exact push_mem_Sm R U σ k hk m _
  exact key hz

theorem Top_mem_Sm (m : ℕ) (z : singularChain R X m) (hz : z ∈ Sm R U m) :
    Top R X m z ∈ Sm R U (m+1) := by
  have key : Sm R U m ≤ (Sm R U (m+1)).comap (Top R X m) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, ⟨k, hk⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Top_single, one_smul]
    exact push_mem_Sm R U σ k hk (m+1) _
  exact key hz

theorem Sop_pow_mem_Sm (m : ℕ) (z : singularChain R X m) (hz : z ∈ Sm R U m) (N : ℕ) :
    (Sop R X m ^ N) z ∈ Sm R U m := by
  induction N with
  | zero => simpa only [pow_zero, LinearMap.one_apply] using hz
  | succ N ih =>
    rw [pow_succ', LinearMap.mul_apply]
    exact Sop_mem_Sm R U m _ ih

theorem exists_pow_small_simplex (hU : ∀ k, IsOpen (U k)) (hcov : ∀ x : X, ∃ k, x ∈ U k)
    (q : ℕ) (σ : C(Pt q, X)) : ∃ N : ℕ, (Sop R X q ^ N) (single R σ 1) ∈ Sm R U q := by
  letI : CompactSpace (Parameter q) := compact_parameter q
  let c : κ → Set (Parameter q) := fun k => σ ⁻¹' U k
  have hc : ∀ k, IsOpen (c k) := fun k => (hU k).preimage σ.continuous
  have hcover : Set.univ ⊆ ⋃ k, c k := by
    intro x _
    obtain ⟨k, hk⟩ := hcov (σ x)
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  let t := (q : ℝ) / ((q : ℝ) + 1)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity : 0 < (q : ℝ) + 1)]
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds hδ))
  have step : ∀ (m : ℕ) (φ : C(Pt q, Pt q)) (r : ℝ),
      0 ≤ r → boundedCoordinates φ r → t ^ m * r < δ →
      (Sop R X q ^ m) (single R (σ.comp φ) 1) ∈ Sm R U q := by
    intro m
    induction m with
    | zero =>
      intro φ r _ hφ hr
      rw [pow_zero, one_mul] at hr
      obtain ⟨x, hx⟩ := bounded_ball hφ hδ hr
      obtain ⟨k, hk⟩ := hball x (Set.mem_univ x)
      rw [pow_zero, LinearMap.one_apply]
      refine Submodule.subset_span ⟨σ.comp φ, ⟨k, ?_⟩, rfl⟩
      rintro _ ⟨u, rfl⟩
      exact hk (hx u)
    | succ m ih =>
      intro φ r hr hφ hsmall
      rw [pow_succ, LinearMap.mul_apply, ← Submodule.mem_comap]
      refine (Submodule.span_le.mpr ?_) (Sop_mem_flag R q (σ.comp φ))
      rintro _ ⟨τ, hτ, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousMap.comp_assoc]
      refine ih (φ.comp τ) (t * r) (mul_nonneg ht hr) ?_ ?_
      · intro i
        obtain ⟨a, ha, hd⟩ := hφ i
        obtain ⟨b, hb, hbd⟩ := flagPiece_oscillation τ hτ a r hr hd
        exact ⟨b, fun u => (ha (τ u)).trans (hb u), hbd⟩
      · rwa [pow_succ, mul_assoc] at hsmall
  refine ⟨N, ?_⟩
  have h := step N (ContinuousMap.id _) 1 zero_le_one (bounded_id q)
    (by simpa using hN N le_rfl)
  rwa [ContinuousMap.comp_id] at h

theorem exists_pow_small (hU : ∀ k, IsOpen (U k)) (hcov : ∀ x : X, ∃ k, x ∈ U k)
    (q : ℕ) (z : singularChain R X q) :
    ∃ N : ℕ, ∀ m, N ≤ m → (Sop R X q ^ m) z ∈ Sm R U q := by
  refine chain_induction R q
    (P := fun z => ∃ N : ℕ, ∀ m, N ≤ m → (Sop R X q ^ m) z ∈ Sm R U q) ?_ ?_ ?_ z
  · exact ⟨0, fun m _ => by rw [map_zero]; exact zero_mem _⟩
  · rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun m hm => ?_⟩
    rw [map_add]
    exact add_mem (hN m (le_trans (le_max_left _ _) hm)) (hM m (le_trans (le_max_right _ _) hm))
  · intro σ a
    obtain ⟨N, hN⟩ := exists_pow_small_simplex R U hU hcov q σ
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [single_eq_smul, map_smul, add_comm, pow_add, LinearMap.mul_apply]
    exact Submodule.smul_mem _ _ (Sop_pow_mem_Sm R U q _ hN e)

end ImplicitAtlas.Full.HA.SmallChains
end
