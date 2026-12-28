import ImplicitAtlas.Specs.Full.GW.GromovConcentration
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic
import Batteries.Tactic.OpenPrivate

/-!
# Finiteness and attainment of the energy-concentration potential

Part 1 of `XT3_GROMOV_WITTEN_COMPACT_BUBBLE_NOLOSS_STEP`:
Given a uniform energy bound (`EnergyFacts J`), energy quantization (`Bubbling.Quantized D J h`),
and DM compatibility (`D.DMCompatible`), any marked sequence `S` with `¬ S.NoConcentration`
has finite positive potential `S.potential h`, attained by a subsequence `S₀ = S.sub φ hφ`
and a nonempty finite set `Q` of concentration points `q ∈ Q` (each with energy `≥ h`)
which is maximal under all further subsequences.
-/

noncomputable section

open Filter Set Metric
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer

open private stableRange_of_isStable from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X}
  {J : TameJ M} {β : H₂ X} {g n : ℕ} {a : ℕ → StableMap J β g n}

lemma surfaceEnergy_mono (S : AN.NormalizingSurface) (f : S.carrier → X)
    {A B : Set S.carrier} (hAB : A ⊆ B) :
    surfaceEnergy J S f A ≤ surfaceEnergy J S f B := by
  unfold surfaceEnergy
  apply iSup_le; intro t
  apply iSup_le; intro V
  apply iSup_le; intro hV
  apply iSup_le; intro hdisj
  exact le_iSup_of_le t (le_iSup_of_le V (le_iSup_of_le
    (fun z hz => ⟨(hV z hz).1, (hV z hz).2.1, (hV z hz).2.2.trans hAB⟩)
    (le_iSup_of_le hdisj le_rfl)))

private lemma iSup_prop_add_le {p : Prop} {a : p → ℝ≥0∞} {b c : ℝ≥0∞}
    (hb : b ≤ c) (ha : ∀ h : p, a h + b ≤ c) :
    (⨆ h : p, a h) + b ≤ c := by
  by_cases hp : p
  · rw [ciSup_pos hp]; exact ha hp
  · simp [hp, hb]

private lemma add_iSup_prop_le {p : Prop} {a : ℝ≥0∞} {b : p → ℝ≥0∞} {c : ℝ≥0∞}
    (ha : a ≤ c) (hb : ∀ h : p, a + b h ≤ c) :
    a + (⨆ h : p, b h) ≤ c := by
  by_cases hp : p
  · rw [ciSup_pos hp]; exact hb hp
  · simp [hp, ha]

lemma surfaceEnergy_add_le_union (S : AN.NormalizingSurface) (f : S.carrier → X)
    {U₁ U₂ : Set S.carrier} (hU : Disjoint U₁ U₂) :
    surfaceEnergy J S f U₁ + surfaceEnergy J S f U₂ ≤ surfaceEnergy J S f (U₁ ∪ U₂) := by
  classical
  have hle₂ : surfaceEnergy J S f U₂ ≤ surfaceEnergy J S f (U₁ ∪ U₂) :=
    surfaceEnergy_mono S f subset_union_right
  have hle₁ : surfaceEnergy J S f U₁ ≤ surfaceEnergy J S f (U₁ ∪ U₂) :=
    surfaceEnergy_mono S f subset_union_left
  unfold surfaceEnergy
  rw [ENNReal.iSup_add]
  apply iSup_le; intro t₁
  rw [ENNReal.iSup_add]
  apply iSup_le; intro V₁
  apply iSup_prop_add_le hle₂; intro hV₁
  apply iSup_prop_add_le hle₂; intro hd₁
  have hpiece₁ : ∑ z ∈ t₁, localEnergy J (f ∘ (chartAt ℂ z).symm) (V₁ z) ≤
      surfaceEnergy J S f (U₁ ∪ U₂) := by
    refine le_trans ?_ hle₁
    unfold surfaceEnergy
    exact le_iSup_of_le t₁ (le_iSup_of_le V₁ (le_iSup_of_le hV₁ (le_iSup_of_le hd₁ le_rfl)))
  conv_lhs => rhs; unfold surfaceEnergy
  rw [ENNReal.add_iSup]
  apply iSup_le; intro t₂
  rw [ENNReal.add_iSup]
  apply iSup_le; intro V₂
  apply add_iSup_prop_le hpiece₁; intro hV₂
  apply add_iSup_prop_le hpiece₁; intro hd₂
  let t : Finset S.carrier := t₁ ∪ t₂
  let W₁ : S.carrier → Set ℂ := fun z => if z ∈ t₁ then V₁ z else ∅
  let W₂ : S.carrier → Set ℂ := fun z => if z ∈ t₂ then V₂ z else ∅
  let V : S.carrier → Set ℂ := fun z => W₁ z ∪ W₂ z
  have hW₁_prop : ∀ z, MeasurableSet (W₁ z) ∧ W₁ z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' W₁ z ⊆ U₁ := by
    intro z
    by_cases hz : z ∈ t₁
    · simp only [W₁, if_pos hz]; exact hV₁ z hz
    · simp only [W₁, if_neg hz, MeasurableSet.empty, empty_subset, image_empty, and_self]
  have hW₂_prop : ∀ z, MeasurableSet (W₂ z) ∧ W₂ z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' W₂ z ⊆ U₂ := by
    intro z
    by_cases hz : z ∈ t₂
    · simp only [W₂, if_pos hz]; exact hV₂ z hz
    · simp only [W₂, if_neg hz, MeasurableSet.empty, empty_subset, image_empty, and_self]
  have hV_prop : ∀ z ∈ t, MeasurableSet (V z) ∧ V z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' V z ⊆ U₁ ∪ U₂ := by
    intro z _
    refine ⟨(hW₁_prop z).1.union (hW₂_prop z).1,
      union_subset (hW₁_prop z).2.1 (hW₂_prop z).2.1, ?_⟩
    rw [image_union]
    exact union_subset_union (hW₁_prop z).2.2 (hW₂_prop z).2.2
  have hdisj : (t : Set S.carrier).PairwiseDisjoint (fun z => (chartAt ℂ z).symm '' V z) := by
    intro z₁ _ z₂ _ hne
    show Disjoint ((chartAt ℂ z₁).symm '' (W₁ z₁ ∪ W₂ z₁))
      ((chartAt ℂ z₂).symm '' (W₁ z₂ ∪ W₂ z₂))
    rw [image_union, image_union]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · by_cases h1 : z₁ ∈ t₁ <;> by_cases h2 : z₂ ∈ t₁
      · simp only [W₁, if_pos h1, if_pos h2]
        exact hd₁ h1 h2 hne
      · simp [W₁, h2]
      · simp [W₁, h1]
      · simp [W₁, h1]
    · exact hU.mono (hW₁_prop z₁).2.2 (hW₂_prop z₂).2.2
    · exact hU.symm.mono (hW₂_prop z₁).2.2 (hW₁_prop z₂).2.2
    · by_cases h1 : z₁ ∈ t₂ <;> by_cases h2 : z₂ ∈ t₂
      · simp only [W₂, if_pos h1, if_pos h2]
        exact hd₂ h1 h2 hne
      · simp [W₂, h2]
      · simp [W₂, h1]
      · simp [W₂, h1]
  have hW_disj : ∀ z, Disjoint (W₁ z) (W₂ z) := by
    intro z
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    exact Set.disjoint_left.mp hU ((hW₁_prop z).2.2 ⟨w, hw₁, rfl⟩) ((hW₂_prop z).2.2 ⟨w, hw₂, rfl⟩)
  have hsum_eq :
      ∑ z ∈ t₁, localEnergy J (f ∘ (chartAt ℂ z).symm) (V₁ z) +
      ∑ z ∈ t₂, localEnergy J (f ∘ (chartAt ℂ z).symm) (V₂ z) =
      ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) := by
    have hs1 : ∑ z ∈ t₁, localEnergy J (f ∘ (chartAt ℂ z).symm) (V₁ z) =
        ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W₁ z) := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := t₁) (s₂ := t₂))]
      · exact Finset.sum_congr rfl fun z hz => by simp [W₁, hz]
      · intro z _ hz; simp [W₁, hz, localEnergy]
    have hs2 : ∑ z ∈ t₂, localEnergy J (f ∘ (chartAt ℂ z).symm) (V₂ z) =
        ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W₂ z) := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := t₁) (s₂ := t₂))]
      · exact Finset.sum_congr rfl fun z hz => by simp [W₂, hz]
      · intro z _ hz; simp [W₂, hz, localEnergy]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold localEnergy
    exact (MeasureTheory.lintegral_union (hW₂_prop z).1 (hW_disj z)).symm
  rw [hsum_eq]
  exact le_iSup_of_le t (le_iSup_of_le V (le_iSup_of_le hV_prop (le_iSup_of_le hdisj le_rfl)))

lemma sum_surfaceEnergy_le_of_pairwiseDisjoint {ι : Type*}
    (S : AN.NormalizingSurface) (f : S.carrier → X)
    (Q : Finset ι) (A : ι → Set S.carrier)
    (hdisj : (Q : Set ι).PairwiseDisjoint A) :
    ∑ q ∈ Q, surfaceEnergy J S f (A q) ≤ surfaceEnergy J S f Set.univ := by
  classical
  have hstep : ∀ (t : Finset ι), (t : Set ι).PairwiseDisjoint A →
      ∑ q ∈ t, surfaceEnergy J S f (A q) ≤ surfaceEnergy J S f (⋃ q ∈ t, A q) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert q₀ t hq₀ ih =>
      intro hpd
      rw [Finset.sum_insert hq₀]
      have hpd_t : (t : Set ι).PairwiseDisjoint A :=
        hpd.subset (by simp [Set.subset_insert])
      have hdisj_union : Disjoint (A q₀) (⋃ q ∈ t, A q) := by
        rw [Set.disjoint_iUnion₂_right]
        intro q hq
        exact hpd (by simp) (by simp [hq]) (fun h => hq₀ (h ▸ hq))
      have hunion : A q₀ ∪ ⋃ q ∈ t, A q = ⋃ q ∈ insert q₀ t, A q := by
        ext x; simp
      rw [← hunion]
      exact le_trans (add_le_add_left (ih hpd_t) _) (surfaceEnergy_add_le_union S f hdisj_union)
  exact le_trans (hstep Q hdisj) (surfaceEnergy_mono S f (Set.subset_univ _))

lemma concentration_lt_top (hE : EnergyFacts J)
    (S : Bubbling.Marked D a) (q : DM.PointedClasses g (n + S.ℓ)) :
    S.concentration q < ⊤ := by
  obtain ⟨C, hC⟩ := hE.bound β g n
  have hball : ∀ k : ℕ, S.ballEnergy q 1 k ≤ (C : ℝ≥0∞) := fun k =>
    le_trans (surfaceEnergy_mono _ _ (Set.subset_univ _)) (hC (a (S.idx k)))
  have hlim : liminf (S.ballEnergy q 1) atTop ≤ (C : ℝ≥0∞) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hball)
  exact lt_of_le_of_lt (le_trans (iInf₂_le (1 : ℝ) zero_lt_one) hlim) ENNReal.coe_lt_top

lemma concentration_mono_sub (S : Bubbling.Marked D a)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (q : DM.PointedClasses g (n + S.ℓ)) :
    S.concentration q ≤ (S.sub φ hφ).concentration q := by
  unfold Bubbling.Marked.concentration
  apply le_iInf; intro δ
  apply le_iInf; intro hδ
  refine le_trans (iInf₂_le δ hδ) ?_
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  apply iSup_le; intro N
  refine le_iSup_of_le N ?_
  apply le_iInf; intro k
  apply le_iInf; intro hk
  exact iInf₂_le (φ k) (le_trans hk (hφ.id_le k))

private lemma liminf_add_le_ennreal (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun k => u k + v k) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
      Filter.liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add]
  apply iSup_le; intro M
  rw [ENNReal.add_iSup]
  apply iSup_le; intro N
  refine le_iSup_of_le (max M N) ?_
  apply le_iInf; intro k
  apply le_iInf; intro hk
  exact add_le_add (iInf₂_le k (le_trans (le_max_left M N) hk))
    (iInf₂_le k (le_trans (le_max_right M N) hk))

lemma sum_concentration_le_of_bound {C : ℝ≥0}
    (hC : ∀ b : StableMap J β g n,
      surfaceEnergy J b.domain.curve.surface (b.u ∘ b.domain.curve.ν) Set.univ ≤ C)
    (S : Bubbling.Marked D a) (Q : Finset (DM.PointedClasses g (n + S.ℓ))) :
    ∑ q ∈ Q, S.concentration q ≤ (C : ℝ≥0∞) := by
  classical
  letI := D.curves.points g (n + S.ℓ)
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 2 * δ ≤ dist p q := by
    let pairs := (Q.product Q).filter (fun pq => pq.1 ≠ pq.2)
    by_cases hp : pairs.Nonempty
    · let dmin := pairs.inf' hp (fun pq => dist pq.1 pq.2)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro pq hpq
        exact dist_pos.mpr (Finset.mem_filter.mp hpq).2
      refine ⟨dmin / 2, half_pos hdmin_pos, fun p hpQ q hqQ hne => ?_⟩
      have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpQ, hqQ⟩, hne⟩
      have hle : dmin ≤ dist p q := Finset.inf'_le (fun pq => dist pq.1 pq.2) hmem
      linarith
    · refine ⟨1, zero_lt_one, fun p hpQ q hqQ hne => ?_⟩
      exfalso
      exact hp ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpQ, hqQ⟩, hne⟩⟩
  obtain ⟨δ, hδ, hsep⟩ := hδ_exists
  have hball_sum : ∀ k : ℕ, ∑ q ∈ Q, S.ballEnergy q δ k ≤ (C : ℝ≥0∞) := by
    intro k
    refine le_trans ?_ (hC (a (S.idx k)))
    refine sum_surfaceEnergy_le_of_pairwiseDisjoint _ _ Q _ ?_
    intro p hp q hq hne
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro w hwp hwq
    have htri := dist_triangle_left p q (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w))
    have h1 : dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) p < δ := hwp
    have h2 : dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) q < δ := hwq
    have h3 : 2 * δ ≤ dist p q := hsep p hp q hq hne
    linarith [dist_comm (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) p,
      dist_comm (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) q]
  have h1 : ∑ q ∈ Q, S.concentration q ≤ ∑ q ∈ Q, liminf (S.ballEnergy q δ) atTop :=
    Finset.sum_le_sum fun q _ => iInf₂_le δ hδ
  have h2 : ∀ (t : Finset (DM.PointedClasses g (n + S.ℓ))),
      ∑ q ∈ t, liminf (S.ballEnergy q δ) atTop ≤
      liminf (fun k => ∑ q ∈ t, S.ballEnergy q δ k) atTop := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert q₀ t hq₀ ih =>
      simp only [Finset.sum_insert hq₀]
      exact le_trans (add_le_add_left ih _) (liminf_add_le_ennreal _ _)
  have h3 : liminf (fun k => ∑ q ∈ Q, S.ballEnergy q δ k) atTop ≤ (C : ℝ≥0∞) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hball_sum)
  exact le_trans h1 (le_trans (h2 Q) h3)

lemma potential_le_nat (hE : EnergyFacts J) {h : ℝ} (hh : 0 < h)
    (S : Bubbling.Marked D a) :
    ∃ B : ℕ, S.potential h ≤ (B : ℕ∞) := by
  obtain ⟨C, hC⟩ := hE.bound β g n
  refine ⟨Nat.floor (4 * (C : ℝ) / h), ?_⟩
  unfold Bubbling.Marked.potential
  apply iSup_le; intro φ
  apply iSup_le; intro hφ
  apply iSup_le; intro Q
  rw [← Nat.cast_sum]
  norm_cast
  apply Nat.le_floor
  push_cast
  have hsum_enn : ∑ q ∈ Q, (S.sub φ hφ).concentration q ≤ (C : ℝ≥0∞) :=
    sum_concentration_le_of_bound hC (S.sub φ hφ) Q
  have hsum_real : ∑ q ∈ Q, ((S.sub φ hφ).concentration q).toReal ≤ (C : ℝ) := by
    have hlt_all : ∀ q ∈ Q, (S.sub φ hφ).concentration q ≠ ⊤ := fun q _ =>
      (concentration_lt_top hE (S.sub φ hφ) q).ne
    rw [← ENNReal.toReal_sum hlt_all]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hsum_enn
  have hterm : ∀ q ∈ Q, ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℝ) ≤
      4 * ((S.sub φ hφ).concentration q).toReal / h := by
    intro q _
    have hnn : 0 ≤ 2 * ((S.sub φ hφ).concentration q).toReal / h :=
      div_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hh.le
    have hsub : ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℝ) ≤
        ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have hfl : (Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) : ℝ) ≤
        2 * ((S.sub φ hφ).concentration q).toReal / h := Nat.floor_le hnn
    have hring : 2 * (2 * ((S.sub φ hφ).concentration q).toReal / h) =
        4 * ((S.sub φ hφ).concentration q).toReal / h := by ring
    push_cast at hsub
    linarith
  calc ∑ q ∈ Q, ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℝ)
      ≤ ∑ q ∈ Q, (4 * ((S.sub φ hφ).concentration q).toReal / h) := Finset.sum_le_sum hterm
    _ = 4 * (∑ q ∈ Q, ((S.sub φ hφ).concentration q).toReal) / h := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ 4 * (C : ℝ) / h := div_le_div_of_nonneg_right (by linarith) hh.le

lemma exists_concentration_of_not_noConcentration
    (hDM : D.DMCompatible) {h : ℝ} (_hh : 0 < h) (hQ : Bubbling.Quantized D J h)
    (S : Bubbling.Marked D a) (hconc : ¬ S.NoConcentration) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (q : DM.PointedClasses g (n + S.ℓ)),
      ENNReal.ofReal h ≤ (S.sub φ hφ).concentration q := by
  letI := D.curves.points g (n + S.ℓ)
  have hsr : DM.stableRange g (n + S.ℓ) := stableRange_of_isStable S.C.val S.C.property
  obtain ⟨⟨A, hA⟩, _⟩ := hDM
  haveI : CompactSpace (DM.PointedClasses g (n + S.ℓ)) := (hA g (n + S.ℓ) hsr).2.1.2.2.1
  unfold Bubbling.Marked.NoConcentration at hconc
  push_neg at hconc
  obtain ⟨η, hη, hfreq⟩ := hconc
  have hstep : ∀ (j : ℕ) (N : ℕ), ∃ k ≥ N, ∃ z : (a (S.idx k)).domain.curve.C,
      η < surfaceEnergy J (a (S.idx k)).domain.curve.surface
        ((a (S.idx k)).u ∘ (a (S.idx k)).domain.curve.ν)
        {w | dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w))
          (intoUniversal (S.L k).curve z) < (1 : ℝ) / (j + 1)} := by
    intro j N
    have hpos : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
    have hfr := Filter.not_eventually.mp (hfreq (1 / (j + 1 : ℝ)) hpos)
    obtain ⟨k, hkN, hnot⟩ := Filter.frequently_atTop.mp hfr N
    push_neg at hnot
    exact ⟨k, hkN, hnot⟩
  let seq : ℕ → Σ k : ℕ, (a (S.idx k)).domain.curve.C :=
    Nat.rec
      (let p := Classical.choose (hstep 0 0)
       let z := Classical.choose (Classical.choose_spec (hstep 0 0)).2
       ⟨p, z⟩)
      (fun j prev =>
       let p := Classical.choose (hstep (j + 1) (prev.1 + 1))
       let z := Classical.choose (Classical.choose_spec (hstep (j + 1) (prev.1 + 1))).2
       ⟨p, z⟩)
  let φ₁ : ℕ → ℕ := fun j => (seq j).1
  have hφ₁_strict : StrictMono φ₁ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change (seq j).1 < (Classical.choose (hstep (j + 1) ((seq j).1 + 1)))
    have := (Classical.choose_spec (hstep (j + 1) ((seq j).1 + 1))).1
    omega
  have hseq_en : ∀ j : ℕ,
      η < surfaceEnergy J (a (S.idx (φ₁ j))).domain.curve.surface
        ((a (S.idx (φ₁ j))).u ∘ (a (S.idx (φ₁ j))).domain.curve.ν)
        {w | dist (intoUniversal (S.L (φ₁ j)).curve ((a (S.idx (φ₁ j))).domain.curve.ν w))
          (intoUniversal (S.L (φ₁ j)).curve (seq j).2) < (1 : ℝ) / (j + 1)} := by
    intro j
    cases j with
    | zero => exact Classical.choose_spec (Classical.choose_spec (hstep 0 0)).2
    | succ j => exact Classical.choose_spec (Classical.choose_spec (hstep (j + 1) ((seq j).1 + 1))).2
  let pts : ℕ → DM.PointedClasses g (n + S.ℓ) :=
    fun j => intoUniversal (S.L (φ₁ j)).curve (seq j).2
  obtain ⟨q, _, φ₂, hφ₂, hconv⟩ := isCompact_univ.tendsto_subseq (x := pts) (fun _ => mem_univ _)
  refine ⟨φ₁ ∘ φ₂, hφ₁_strict.comp hφ₂, q, ?_⟩
  have hconc_ge : η ≤ (S.sub (φ₁ ∘ φ₂) (hφ₁_strict.comp hφ₂)).concentration q := by
    unfold Bubbling.Marked.concentration
    apply le_iInf; intro δ
    apply le_iInf; intro hδ
    have hev_dist : ∀ᶠ m in atTop, dist (pts (φ₂ m)) q < δ / 2 :=
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hconv) (δ / 2) (half_pos hδ))
    have hev_rad : ∀ᶠ m in atTop, (1 : ℝ) / ((φ₂ m : ℝ) + 1) < δ / 2 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have hfm : (N : ℝ) ≤ (φ₂ m : ℝ) := by exact_mod_cast le_trans hm (hφ₂.id_le m)
      have hpos : (0 : ℝ) < (φ₂ m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h2 : 2 < δ * ((φ₂ m : ℝ) + 1) := by
        have h3 : 2 / δ < (φ₂ m : ℝ) + 1 := by linarith
        rwa [div_lt_iff₀ hδ, mul_comm] at h3
      linarith
    have hev_le : ∀ᶠ m in atTop, η ≤ (S.sub (φ₁ ∘ φ₂) (hφ₁_strict.comp hφ₂)).ballEnergy q δ m := by
      filter_upwards [hev_dist, hev_rad] with m hdm hrm
      refine le_trans (le_of_lt (hseq_en (φ₂ m))) ?_
      refine surfaceEnergy_mono _ _ fun w hw => ?_
      change dist (intoUniversal (S.L (φ₁ (φ₂ m))).curve
        ((a (S.idx (φ₁ (φ₂ m)))).domain.curve.ν w)) q < δ
      have hw' : dist (intoUniversal (S.L (φ₁ (φ₂ m))).curve
          ((a (S.idx (φ₁ (φ₂ m)))).domain.curve.ν w)) (pts (φ₂ m)) < 1 / ((φ₂ m : ℝ) + 1) := hw
      calc dist _ q
          ≤ dist _ (pts (φ₂ m)) + dist (pts (φ₂ m)) q := dist_triangle _ _ _
        _ < 1 / ((φ₂ m : ℝ) + 1) + δ / 2 := add_lt_add hw' hdm
        _ < δ / 2 + δ / 2 := add_lt_add_right hrm _
        _ = δ := add_halves δ
    exact Filter.le_liminf_of_le (by isBoundedDefault) hev_le
  rcases hQ β g n a (S.sub (φ₁ ∘ φ₂) (hφ₁_strict.comp hφ₂)) q with h0 | hge
  · exfalso; rw [h0] at hconc_ge; exact not_lt.mpr hconc_ge hη
  · exact hge

theorem exists_maximizer
    (hDM : D.DMCompatible) (hE : EnergyFacts J)
    {h : ℝ} (hh : 0 < h) (hQ : Bubbling.Quantized D J h)
    (S : Bubbling.Marked D a) (hconc : ¬ S.NoConcentration) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (Q : Finset (DM.PointedClasses g (n + S.ℓ)))
      (q₀ : DM.PointedClasses g (n + S.ℓ)),
      q₀ ∈ Q ∧
      S.potential h < ⊤ ∧
      S.potential h =
        ∑ q ∈ Q,
          ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℕ∞) ∧
      (∀ q ∈ Q, ENNReal.ofReal h ≤ (S.sub φ hφ).concentration q) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
        (∀ q ∉ Q, ((S.sub φ hφ).sub ψ hψ).concentration q = 0) ∧
        (∀ q ∈ Q,
          Nat.floor (2 * (((S.sub φ hφ).sub ψ hψ).concentration q).toReal / h) =
            Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h))) := by
  classical
  obtain ⟨B, hB⟩ := potential_le_nat hE hh S
  have hpot_lt : S.potential h < ⊤ := lt_of_le_of_lt hB (WithTop.coe_lt_top B)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, S.potential h = (P : ℕ∞) :=
    ⟨(S.potential h).toNat, (ENat.coe_toNat hpot_lt.ne).symm⟩
  have hP_pos : 0 < P := by
    obtain ⟨φ₁, hφ₁, q₁, hq₁⟩ := exists_concentration_of_not_noConcentration hDM hh hQ S hconc
    have hq₁_real : h ≤ ((S.sub φ₁ hφ₁).concentration q₁).toReal := by
      have h1 := ENNReal.toReal_mono (concentration_lt_top hE (S.sub φ₁ hφ₁) q₁).ne hq₁
      rwa [ENNReal.toReal_ofReal hh.le] at h1
    have hfl : 2 ≤ Nat.floor (2 * ((S.sub φ₁ hφ₁).concentration q₁).toReal / h) := by
      apply Nat.le_floor; push_cast; rw [le_div_iff₀ hh]; linarith
    have hle : ((2 * Nat.floor (2 * ((S.sub φ₁ hφ₁).concentration q₁).toReal / h) - 1 : ℕ) : ℕ∞) ≤
        S.potential h := by
      have h1 : ∑ q ∈ ({q₁} : Finset _),
          ((2 * Nat.floor (2 * ((S.sub φ₁ hφ₁).concentration q).toReal / h) - 1 : ℕ) : ℕ∞) ≤
          S.potential h :=
        le_iSup_of_le φ₁ (le_iSup_of_le hφ₁ (le_iSup_of_le {q₁} le_rfl))
      simpa using h1
    rw [hP] at hle
    norm_cast at hle
    omega
  have hattain : ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q₀ : Finset (DM.PointedClasses g (n + S.ℓ))),
      (P : ℕ∞) = ∑ q ∈ Q₀,
        ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℕ∞) := by
    by_contra hno
    push_neg at hno
    have hle_pred : S.potential h ≤ ((P - 1 : ℕ) : ℕ∞) := by
      unfold Bubbling.Marked.potential
      apply iSup_le; intro φ
      apply iSup_le; intro hφ
      apply iSup_le; intro Q₀
      have hleP : ∑ q ∈ Q₀,
          ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℕ∞) ≤ (P : ℕ∞) := by
        rw [← hP]
        exact le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le Q₀ le_rfl))
      have hneP := (hno φ hφ Q₀).symm
      rw [← Nat.cast_sum] at hleP hneP ⊢
      norm_cast at hleP hneP ⊢
      omega
    rw [hP] at hle_pred
    norm_cast at hle_pred
    omega
  obtain ⟨φ, hφ, Q₀, hQ₀_eq⟩ := hattain
  let S₀ := S.sub φ hφ
  let Q := Q₀.filter (fun q => ENNReal.ofReal h ≤ S₀.concentration q)
  have hQ_eq : S.potential h =
      ∑ q ∈ Q, ((2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1 : ℕ) : ℕ∞) := by
    rw [hP, hQ₀_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Q₀) fun q hq hnot => ?_
    have hnot' : ¬ ENNReal.ofReal h ≤ S₀.concentration q := fun hle =>
      hnot (Finset.mem_filter.mpr ⟨hq, hle⟩)
    rcases hQ β g n a S₀ q with h0 | hge
    · simp [h0]
    · exact absurd hge hnot'
  have hQ_nonempty : Q.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hQ_eq
    simp [hP] at hQ_eq
    omega
  obtain ⟨q₀, hq₀⟩ := hQ_nonempty
  have hQ_ge : ∀ q ∈ Q, ENNReal.ofReal h ≤ S₀.concentration q :=
    fun q hq => (Finset.mem_filter.mp hq).2
  refine ⟨φ, hφ, Q, q₀, hq₀, hpot_lt, hQ_eq, hQ_ge, ?_⟩
  intro ψ hψ
  let S₁ := S₀.sub ψ hψ
  have hmono_fl : ∀ q, Nat.floor (2 * (S₀.concentration q).toReal / h) ≤
      Nat.floor (2 * (S₁.concentration q).toReal / h) := by
    intro q
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hh.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ENNReal.toReal_mono (concentration_lt_top hE S₁ q).ne (concentration_mono_sub S₀ ψ hψ q)
  have hle_P_finset : ∀ (T : Finset (DM.PointedClasses g (n + S.ℓ))),
      ∑ p ∈ T, (2 * Nat.floor (2 * (S₁.concentration p).toReal / h) - 1) ≤ P := by
    intro T
    have h1 : ∑ p ∈ T, ((2 * Nat.floor (2 * (S₁.concentration p).toReal / h) - 1 : ℕ) : ℕ∞) ≤
        S.potential h :=
      le_iSup_of_le (φ ∘ ψ) (le_iSup_of_le (hφ.comp hψ) (le_iSup_of_le T le_rfl))
    rw [hP, ← Nat.cast_sum] at h1
    exact_mod_cast h1
  have hP_eq_nat : P = ∑ p ∈ Q, (2 * Nat.floor (2 * (S₀.concentration p).toReal / h) - 1) := by
    have h1 := hQ_eq
    rw [hP, ← Nat.cast_sum] at h1
    exact_mod_cast h1
  have hsum_mono : ∑ p ∈ Q, (2 * Nat.floor (2 * (S₀.concentration p).toReal / h) - 1) ≤
      ∑ p ∈ Q, (2 * Nat.floor (2 * (S₁.concentration p).toReal / h) - 1) :=
    Finset.sum_le_sum fun p _ => Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (hmono_fl p)) 1
  constructor
  · intro q hq
    rcases hQ β g n a S₁ q with h0 | hge
    · exact h0
    · exfalso
      have hq_real : h ≤ (S₁.concentration q).toReal := by
        have h1 := ENNReal.toReal_mono (concentration_lt_top hE S₁ q).ne hge
        rwa [ENNReal.toReal_ofReal hh.le] at h1
      have hfl : 2 ≤ Nat.floor (2 * (S₁.concentration q).toReal / h) := by
        apply Nat.le_floor; push_cast; rw [le_div_iff₀ hh]; linarith
      have hle := hle_P_finset (insert q Q)
      rw [Finset.sum_insert hq] at hle
      have hle' : (2 * Nat.floor (2 * (S₁.concentration q).toReal / h) - 1) +
          ∑ p ∈ Q, (2 * Nat.floor (2 * (S₀.concentration p).toReal / h) - 1) ≤ P :=
        le_trans (Nat.add_le_add_left hsum_mono _) hle
      omega
  · intro q hq
    have hle_Q := hle_P_finset Q
    have hle_ge : Nat.floor (2 * (S₀.concentration q).toReal / h) ≤
        Nat.floor (2 * (S₁.concentration q).toReal / h) := hmono_fl q
    by_contra hne
    have hlt : Nat.floor (2 * (S₀.concentration q).toReal / h) <
        Nat.floor (2 * (S₁.concentration q).toReal / h) :=
      lt_of_le_of_ne hle_ge (Ne.symm hne)
    have hq_real : h ≤ (S₀.concentration q).toReal := by
      have h1 := ENNReal.toReal_mono (concentration_lt_top hE S₀ q).ne (hQ_ge q hq)
      rwa [ENNReal.toReal_ofReal hh.le] at h1
    have hfl2 : 2 ≤ Nat.floor (2 * (S₀.concentration q).toReal / h) := by
      apply Nat.le_floor; push_cast; rw [le_div_iff₀ hh]; linarith
    have hstrict : ∑ p ∈ Q, (2 * Nat.floor (2 * (S₀.concentration p).toReal / h) - 1) <
        ∑ p ∈ Q, (2 * Nat.floor (2 * (S₁.concentration p).toReal / h) - 1) := by
      refine Finset.sum_lt_sum (fun p _ => Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (hmono_fl p)) 1)
        ⟨q, hq, by omega⟩
    exact not_lt.mpr (hP_eq_nat ▸ hle_Q) hstrict

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
end
