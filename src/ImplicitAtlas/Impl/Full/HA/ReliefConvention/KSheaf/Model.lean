import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf.Chains

/-!
# Relative vanishing in a convex model

Let `P ⊆ ℝⁿ` be convex. A union of `m` convex open subsets of `P` has no homology in
degrees `≥ m`. A box has a complement covered by `2n` convex open sets, hence
`Van (2n)`. Finite unions of boxes follow by Mayer–Vietoris, and every compactum
follows because the boundary of a relative cycle stays away from a finite box cover.
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.XP.ReliefStalks
open ImplicitAtlas.Full.HA.PointHomology
open scoped Topology

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

variable (R : Type) [CommRing R]
variable {Y : Type} [TopologicalSpace Y]

/-! ## Absolute acyclicity -/

/-- Every supported `j`-cycle bounds inside the support, for all `j > d`. -/
def Acyc (d : ℕ) (S : Set Y) : Prop :=
  ∀ k, d ≤ k → ∀ z ∈ supp R S (k+1), bd R k z = 0 →
    ∃ w ∈ supp R S (k+2), bd R (k+1) w = z

theorem acyc_mono {d d' : ℕ} (h : d ≤ d') {S : Set Y} (hS : Acyc R d S) : Acyc R d' S :=
  fun k hk => hS k (h.trans hk)

theorem acyc_union {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) {d : ℕ}
    (h1 : Acyc R (d+1) U) (h2 : Acyc R (d+1) V) (h3 : Acyc R d (U ∩ V)) :
    Acyc R (d+1) (U ∪ V) := by
  intro k hk z hz h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  obtain ⟨u, hu, v, hv, w, hw, e⟩ := small_two R hU hV (j+1) z hz (p := 0) (q := 0)
    (zero_mem _) (zero_mem _) (by rw [h0, add_zero])
  have huv : bd R (j+1) u + bd R (j+1) v = 0 := by
    have h4 := congrArg (bd R (j+1)) e
    rw [h0, map_add, map_add, bd_bd, add_zero] at h4
    exact h4.symm
  have hbuV : bd R (j+1) u ∈ supp R V (j+1) := by
    rw [eq_neg_of_add_eq_zero_left huv]
    exact neg_mem (bd_mem_supp R hv)
  obtain ⟨x, hx, hxu⟩ := h3 j (by omega) (bd R (j+1) u)
    (OpenMV.mem_supp_inter R (bd_mem_supp R hu) hbuV) (bd_bd R j u)
  obtain ⟨p, hp, hpe⟩ := h1 (j+1) (by omega) (u - x)
    (sub_mem hu (supp_mono' R Set.inter_subset_left hx)) (by rw [map_sub, hxu, sub_self])
  obtain ⟨q, hq, hqe⟩ := h2 (j+1) (by omega) (v + x)
    (add_mem hv (supp_mono' R Set.inter_subset_right hx))
    (by rw [map_add, hxu]; exact (add_comm _ _).trans huv)
  refine ⟨p + q + w, add_mem (add_mem (supp_mono' R Set.subset_union_left hp)
    (supp_mono' R Set.subset_union_right hq)) hw, ?_⟩
  rw [map_add, map_add, hpe, hqe, e]
  abel

/-! ## The convex model -/

variable {n : ℕ}

/-- Coordinates of the model space. -/
abbrev Eu (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

theorem acyc_convex (P : Set (Eu n)) (S : Set ↥P) (hS : Convex ℝ (Subtype.val '' S)) :
    Acyc R 0 S := by
  intro k _ z hz h0
  obtain ⟨p, hp⟩ : ∃ p : Eu n, StarConvex ℝ p (Subtype.val '' S) := by
    rcases (Subtype.val '' S).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · exact ⟨0, h ▸ starConvex_empty 0⟩
    · exact ⟨p, hS.starConvex hp⟩
  have hz' : push R (k+1) (Impl.LocalExcision.incl P) z ∈ InSet R (Subtype.val '' S) (k+1) :=
    supp_to_InSet (push_mapsTo R (Impl.LocalExcision.incl P) (fun x hx => Set.mem_image_of_mem _ hx) hz)
  obtain ⟨t, ht, hbt⟩ := acyclic_succ R hp hz' (by rw [push_bd, h0, map_zero])
  have htP : t ∈ supp R P (k+2) :=
    supp_mono' R (by rintro _ ⟨x, _, rfl⟩; exact x.2) (InSet_to_supp ht)
  obtain ⟨w, hw⟩ := exists_lift R P htP
  refine ⟨w, ?_, ?_⟩
  · have h1 := supp_reflect R P (Subtype.val '' S) (k+2) w (by rw [hw]; exact InSet_to_supp ht)
    rwa [Set.preimage_image_eq _ Subtype.val_injective] at h1
  · apply push_injective (k+1) (f := Impl.LocalExcision.incl P) Subtype.val_injective
    rw [← push_bd, hw, hbt]

/-- The union of a finite list of sets. -/
def unionList (l : List (Set Y)) : Set Y := {y | ∃ S ∈ l, y ∈ S}

theorem unionList_nil : unionList ([] : List (Set Y)) = ∅ := by
  ext y
  simp [unionList]

theorem unionList_cons (S : Set Y) (l : List (Set Y)) :
    unionList (S :: l) = unionList l ∪ S := by
  ext y
  simp only [unionList, List.mem_cons, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨T, (rfl | hT), hy⟩
    exacts [Or.inr hy, Or.inl ⟨T, hT, hy⟩]
  · rintro (⟨T, hT, hy⟩ | hy)
    exacts [⟨T, Or.inr hT, hy⟩, ⟨S, Or.inl rfl, hy⟩]

theorem unionList_inter (S : Set Y) (l : List (Set Y)) :
    unionList l ∩ S = unionList (l.map (· ∩ S)) := by
  ext y
  constructor
  · rintro ⟨⟨T, hT, hy⟩, hyS⟩
    exact ⟨T ∩ S, List.mem_map.2 ⟨T, hT, rfl⟩, hy, hyS⟩
  · rintro ⟨T, hT, hy⟩
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
    exact ⟨⟨T', hT', hy.1⟩, hy.2⟩

theorem acyc_list (P : Set (Eu n)) (m : ℕ) : ∀ l : List (Set ↥P), l.length = m →
    (∀ S ∈ l, IsOpen S ∧ Convex ℝ (Subtype.val '' S)) →
      Acyc R (m - 1) (unionList l) ∧ IsOpen (unionList l) := by
  induction m with
  | zero =>
    intro l hl _
    rw [List.length_eq_zero] at hl
    subst hl
    rw [unionList_nil]
    exact ⟨acyc_mono R (Nat.zero_le _) (acyc_convex R P ∅ (by simp [convex_empty])),
      isOpen_empty⟩
  | succ m ih =>
    intro l hl h
    match l, hl, h with
    | S :: rest, hl, h =>
      have hr : rest.length = m := by simpa using hl
      have hS := h S (List.mem_cons_self _ _)
      have hrest : ∀ T ∈ rest, IsOpen T ∧ Convex ℝ (Subtype.val '' T) :=
        fun T hT => h T (List.mem_cons_of_mem _ hT)
      rw [unionList_cons]
      refine ⟨?_, (ih rest hr hrest).2.union hS.1⟩
      rcases m with _ | m
      · have h0 : rest = [] := List.length_eq_zero.1 hr
        subst h0
        rw [unionList_nil, Set.empty_union]
        exact acyc_convex R P S hS.2
      · have hcap : ∀ T ∈ rest.map (· ∩ S), IsOpen T ∧ Convex ℝ (Subtype.val '' T) := by
          intro T hT
          obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
          refine ⟨(hrest T' hT').1.inter hS.1, ?_⟩
          rw [Set.image_inter Subtype.val_injective]
          exact (hrest T' hT').2.inter hS.2
        have h1 : Acyc R m (unionList rest) := (ih rest hr hrest).1
        have h3 : Acyc R m (unionList (rest.map (· ∩ S))) :=
          (ih (rest.map (· ∩ S)) (by simpa using hr) hcap).1
        rw [← unionList_inter] at h3
        exact acyc_union R (ih rest hr hrest).2 hS.1 (acyc_mono R (Nat.le_succ _) h1)
          (acyc_mono R (Nat.zero_le _) (acyc_convex R P S hS.2)) h3

/-! ## Boxes -/

/-- The closed box in the model. -/
def box (P : Set (Eu n)) (a b : Fin n → ℝ) : Set ↥P := {y | ∀ i, a i ≤ y.1 i ∧ y.1 i ≤ b i}

theorem continuous_coord (P : Set (Eu n)) (i : Fin n) : Continuous fun y : ↥P => y.1 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

theorem isClosed_box (P : Set (Eu n)) (a b : Fin n → ℝ) : IsClosed (box P a b) := by
  have h : box P a b = ⋂ i, {y : ↥P | a i ≤ y.1 i} ∩ {y : ↥P | y.1 i ≤ b i} := by
    ext y
    simp [box]
  rw [h]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_coord P i)).inter
    (isClosed_le (continuous_coord P i) continuous_const)

/-- The open half-spaces covering the complement of a box. -/
def pieces (P : Set (Eu n)) (a b : Fin n → ℝ) : List (Set ↥P) :=
  (List.finRange n).map (fun i => {y : ↥P | y.1 i < a i}) ++
    (List.finRange n).map (fun i => {y : ↥P | b i < y.1 i})

theorem unionList_pieces (P : Set (Eu n)) (a b : Fin n → ℝ) :
    unionList (pieces P a b) = (box P a b)ᶜ := by
  ext y
  constructor
  · rintro ⟨S, hS, hy⟩ h
    rcases List.mem_append.1 hS with hS | hS
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
      exact not_lt.2 (h i).1 hy
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
      exact not_lt.2 (h i).2 hy
  · intro h
    obtain ⟨i, hi⟩ := not_forall.1 h
    by_cases h1 : a i ≤ y.1 i
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩),
        show b i < y.1 i from not_le.1 fun h2 => hi ⟨h1, h2⟩⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩),
        show y.1 i < a i from not_le.1 h1⟩

theorem pieces_good (P : Set (Eu n)) (hP : Convex ℝ P) (a b : Fin n → ℝ) :
    ∀ S ∈ pieces P a b, IsOpen S ∧ Convex ℝ (Subtype.val '' S) := by
  intro S hS
  rcases List.mem_append.1 hS with hS | hS
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
    refine ⟨isOpen_lt (continuous_coord P i) continuous_const, ?_⟩
    rw [show {y : ↥P | y.1 i < a i} = Subtype.val ⁻¹' {x : Eu n | x i < a i} from rfl,
      Subtype.image_preimage_coe]
    exact hP.inter
      ((convex_Iio (a i)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
    refine ⟨isOpen_lt continuous_const (continuous_coord P i), ?_⟩
    rw [show {y : ↥P | b i < y.1 i} = Subtype.val ⁻¹' {x : Eu n | b i < x i} from rfl,
      Subtype.image_preimage_coe]
    exact hP.inter
      ((convex_Ioi (b i)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

theorem van_box [NeZero n] (P : Set (Eu n)) (hP : Convex ℝ P) (a b : Fin n → ℝ) :
    Van R (2*n) (box P a b) := by
  intro k hk c hc
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hlen : (pieces P a b).length = 2*n := by
    simp [pieces, two_mul]
  have hac := (acyc_list R P (2*n) (pieces P a b) hlen (pieces_good P hP a b)).1
  rw [unionList_pieces] at hac
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  obtain ⟨e, he, hbe⟩ := hac j (by omega) (bd R (j+1) c) hc (bd_bd R j c)
  have huniv : Acyc R 0 (Set.univ : Set ↥P) :=
    acyc_convex R P Set.univ (by rwa [Set.image_univ, Subtype.range_coe])
  obtain ⟨t, _, ht⟩ := huniv (j+1) (Nat.zero_le _) (c - e) (supp_top R _)
    (by rw [map_sub, hbe, sub_self])
  exact ⟨t, e, he, by rw [ht]; abel⟩

/-- A finite union of boxes. -/
def boxes (P : Set (Eu n)) (l : List ((Fin n → ℝ) × (Fin n → ℝ))) : Set ↥P :=
  {y | ∃ p ∈ l, y ∈ box P p.1 p.2}

theorem isClosed_boxes (P : Set (Eu n)) (l : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    IsClosed (boxes P l) := by
  have h : boxes P l = ⋃ p ∈ {p | p ∈ l}, box P p.1 p.2 := by
    ext y
    simp [boxes]
  rw [h]
  exact (List.finite_toSet l).isClosed_biUnion fun p _ => isClosed_box P p.1 p.2

theorem van_boxes [NeZero n] (P : Set (Eu n)) (hP : Convex ℝ P) (m : ℕ) :
    ∀ l : List ((Fin n → ℝ) × (Fin n → ℝ)), l.length = m → Van R (2*n) (boxes P l) := by
  induction m with
  | zero =>
    intro l hl
    rw [List.length_eq_zero] at hl
    subst hl
    have h : boxes P ([] : List ((Fin n → ℝ) × (Fin n → ℝ))) = ∅ := by
      ext y
      simp [boxes]
    rw [h]
    exact van_empty R _
  | succ m ih =>
    intro l hl
    match l, hl with
    | p :: rest, hl =>
      have hr : rest.length = m := by simpa using hl
      have h1 : boxes P (p :: rest) = box P p.1 p.2 ∪ boxes P rest := by
        ext y
        simp [boxes]
      have h2 : box P p.1 p.2 ∩ boxes P rest =
          boxes P (rest.map fun q => (p.1 ⊔ q.1, p.2 ⊓ q.2)) := by
        ext y
        constructor
        · rintro ⟨hp, q, hq, hyq⟩
          exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩,
            fun i => ⟨sup_le (hp i).1 (hyq i).1, le_inf (hp i).2 (hyq i).2⟩⟩
        · rintro ⟨_, hmem, h⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hmem
          exact ⟨fun i => ⟨le_sup_left.trans (h i).1, (h i).2.trans inf_le_left⟩, q, hq,
            fun i => ⟨le_sup_right.trans (h i).1, (h i).2.trans inf_le_right⟩⟩
      rw [h1]
      refine van_union R (isClosed_box P _ _) (isClosed_boxes P _) (van_box R P hP _ _)
        (ih rest hr) ?_
      rw [h2]
      exact ih _ (by simpa using hr)

theorem van_model_compact [NeZero n] (P : Set (Eu n)) (hP : Convex ℝ P) (K : Set ↥P)
    (hK : IsCompact K) : Van R (2*n) K := by
  intro k hk c hc
  set S : Set ↥P := ⋃ σ ∈ (show C(Pt k, ↥P) →₀ R from bd R k c).support, Set.range σ
    with hSdef
  have hS : IsCompact S := by
    haveI : CompactSpace (Pt k) := ImplicitAtlas.Full.HA.compactSpace_simplex k
    exact (Finset.isCompact_biUnion _ fun σ _ => isCompact_range σ.continuous)
  have hSK : S ⊆ Kᶜ := Set.iUnion₂_subset ((mem_supp_iff R _ _ _).1 hc)
  have hloc : ∀ x ∈ K, ∃ ε > 0, ∀ y : ↥P, (∀ i, |y.1 i - x.1 i| ≤ ε) → y ∉ S := by
    intro x hx
    have h1 : Sᶜ ∈ 𝓝 x := hS.isClosed.isOpen_compl.mem_nhds fun h => hSK h hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨δ/(n+1), by positivity, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, EuclideanSpace.dist_eq]
    have h2 : Real.sqrt (∑ i, dist (y.1 i) (x.1 i) ^ 2) ≤ ∑ i, dist (y.1 i) (x.1 i) := by
      rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => dist_nonneg)]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => dist_nonneg
    refine h2.trans_lt ?_
    have h3 : ∑ i, dist (y.1 i) (x.1 i) ≤ ∑ _i : Fin n, δ/(n+1) :=
      Finset.sum_le_sum fun i _ => by rw [Real.dist_eq]; exact hy i
    refine h3.trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    nlinarith
  choose ε hε hbox using hloc
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover'
    (fun x hx => {y : ↥P | ∀ i, |y.1 i - x.1 i| < ε x hx}) (fun x hx => by
      have ho : IsOpen {y : ↥P | ∀ i, |y.1 i - x.1 i| < ε x hx} := by
        rw [Set.setOf_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt ((continuous_coord P i).sub continuous_const).abs continuous_const
      exact ho.mem_nhds fun i => by simp [hε x hx])
  set l := T.toList.map (fun x : ↥K =>
    ((fun i => x.1.1 i - ε x.1 x.2), (fun i => x.1.1 i + ε x.1 x.2))) with hl
  have hKl : K ⊆ boxes P l := by
    intro y hy
    obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.1 (hT hy)
    refine ⟨_, List.mem_map.2 ⟨x, Finset.mem_toList.2 hxT, rfl⟩, fun i => ?_⟩
    have h1 := abs_lt.1 (hyx i)
    dsimp only
    constructor <;> linarith [h1.1, h1.2]
  have hlS : S ⊆ (boxes P l)ᶜ := by
    rintro y hyS ⟨p, hp, hyp⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp
    refine hbox x.1 x.2 y (fun i => abs_le.2 ⟨?_, ?_⟩) hyS
    · have h1 := (hyp i).1
      dsimp only at h1
      linarith
    · have h1 := (hyp i).2
      dsimp only at h1
      linarith
  have hc' : bd R k c ∈ supp R (boxes P l)ᶜ k := by
    refine (mem_supp_iff R _ _ _).2 fun σ hσ => Set.Subset.trans ?_ hlS
    exact Set.subset_biUnion_of_mem (u := fun σ : C(Pt k, ↥P) => Set.range σ) hσ
  obtain ⟨t, a, ha, e⟩ := van_boxes R P hP l.length l rfl k hk c hc'
  exact ⟨t, a, supp_mono' R (Set.compl_subset_compl.2 hKl) ha, e⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

end
