import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchHomotopyPushParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.Basic

/-! # Explicit staircase partition and local nerve cocycle -/
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
section LocalPartition

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℕ} (f : C(VFC.Rn d, X)) (hf : Topology.IsOpenEmbedding f)

/-- Disjoint `d + 1` sectors partitioning `(-1, 1)^d = stairInterior d 1`. -/
def innerSet (d : ℕ) : Fin (d + 1) → Set (VFC.Rn d) :=
  Fin.cases {y | y ∈ stairInterior d 1 ∧ ∀ i : Fin d, y i < 0}
    (fun j => {y | y ∈ stairInterior d 1 ∧ 0 ≤ y j ∧ ∀ i : Fin d, i < j → y i < 0})

theorem innerSet_subset_interior (a : Fin (d + 1)) : innerSet d a ⊆ stairInterior d 1 := by
  cases a using Fin.cases with | zero => exact fun _ h => h.1 | succ _ => exact fun _ h => h.1

theorem innerSet_nonempty (a : Fin (d + 1)) : (innerSet d a).Nonempty := by
  cases a using Fin.cases with
  | zero =>
    refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ => -(1 / 2 : ℝ)), fun _ => ⟨by norm_num, by norm_num⟩,
      fun _ => by norm_num⟩
  | succ j =>
    refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)),
      fun i => ?_, ?_, fun i hi => ?_⟩
    · change (if i = j then (1 / 2 : ℝ) else -(1 / 2)) ∈ Set.Ioo (-1) 1; split_ifs <;> constructor <;> norm_num
    · change 0 ≤ (if j = j then (1 / 2 : ℝ) else -(1 / 2)); simp
    · change (if i = j then (1 / 2 : ℝ) else -(1 / 2)) < 0; rw [if_neg (ne_of_lt hi)]; norm_num

theorem innerSet_disjoint {a b : Fin (d + 1)} (hab : a ≠ b) : Disjoint (innerSet d a) (innerSet d b) := by
  refine Set.disjoint_left.mpr fun y ha hb => ?_
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => exact hab rfl
    | succ j => exact (not_lt_of_ge hb.2.1) (ha.2 j)
  | succ i =>
    cases b using Fin.cases with
    | zero => exact (not_lt_of_ge ha.2.1) (hb.2 i)
    | succ j =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (not_lt_of_ge ha.2.1) (hb.2.2 i hij)
      · exact hab rfl
      · exact (not_lt_of_ge hb.2.1) (ha.2.2 j hji)

theorem mem_iUnion_innerSet {y : VFC.Rn d} (hy : y ∈ stairInterior d 1) :
    ∃ a : Fin (d + 1), y ∈ innerSet d a := by
  by_cases h : ∃ j : Fin d, 0 ≤ y j
  · letI : DecidablePred (fun j : Fin d => 0 ≤ y j) := Classical.decPred _
    have hj : (Fin.find (fun j : Fin d => 0 ≤ y j)).isSome := Fin.isSome_find_iff.mpr h
    exact ⟨((Fin.find (fun j : Fin d => 0 ≤ y j)).get hj).succ, hy,
      Fin.find_spec _ (Option.get_mem hj), fun i hi => lt_of_not_ge (Fin.find_min (Option.get_mem hj) hi)⟩
  · push_neg at h; exact ⟨0, hy, h⟩

/-- Exterior disjointification of `stairCover f hf` on `(f '' stairInterior d 1)ᶜ`. -/
def outerSet (k : Fin ((d + 1) + (d + 1))) : Set X :=
  ((f '' stairInterior d 1)ᶜ ∩ ((stairCover f hf).piece k).1) \
    ⋃ l : {l : Fin ((d + 1) + (d + 1)) // l < k}, ((stairCover f hf).piece l.1).1

/-- Explicit finite partition refining `stairCover f hf`. -/
def stairPart : Pieces X where
  parts := (Finset.univ.image fun a : Fin (d + 1) => f '' innerSet d a) ∪
    (Finset.univ.image fun k : Fin ((d + 1) + (d + 1)) => outerSet f hf k)
  pairwiseDisjoint := by
    intro E hE G hG hne
    rcases Finset.mem_union.mp hE with hE1 | hE2 <;> rcases Finset.mem_union.mp hG with hG1 | hG2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hE1; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hG1
      exact Set.disjoint_image_of_injective hf.injective
        (innerSet_disjoint fun h => hne (congrArg (fun t => f '' innerSet d t) h))
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hE1; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hG2
      exact Set.disjoint_left.mpr fun _ ⟨y, hy, hyx⟩ hx2 => hx2.1.1 ⟨y, innerSet_subset_interior a hy, hyx⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE2; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hG1
      exact Set.disjoint_left.mpr fun _ hx1 ⟨y, hy, hyx⟩ => hx1.1.1 ⟨y, innerSet_subset_interior a hy, hyx⟩
    · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hE2; obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hG2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 (Set.mem_iUnion.mpr ⟨⟨k₁, hlt⟩, hx1.1.2⟩)
      · exact (hne rfl).elim
      · exact Set.disjoint_left.mpr fun _ hx1 hx2 => hx1.2 (Set.mem_iUnion.mpr ⟨⟨k₂, hgt⟩, hx2.1.2⟩)
  covers x := by
    by_cases hx : x ∈ f '' stairInterior d 1
    · obtain ⟨y, hy, rfl⟩ := hx; obtain ⟨a, ha⟩ := mem_iUnion_innerSet hy
      exact ⟨f '' innerSet d a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ⟨y, ha, rfl⟩⟩
    · letI : DecidablePred (fun k : Fin ((d + 1) + (d + 1)) => x ∈ ((stairCover f hf).piece k).1) := Classical.decPred _
      have hk : (Fin.find fun k => x ∈ ((stairCover f hf).piece k).1).isSome :=
        Fin.isSome_find_iff.mpr ((stairCover f hf).cover x)
      let k := (Fin.find fun k => x ∈ ((stairCover f hf).piece k).1).get hk
      refine ⟨outerSet f hf k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        ⟨hx, Fin.find_spec _ (Option.get_mem hk)⟩, fun hu => ?_⟩
      obtain ⟨⟨l, hl⟩, hxl⟩ := Set.mem_iUnion.mp hu; exact Fin.find_min (Option.get_mem hk) hl hxl

/-- The `a`-th inner piece as a vertex of `stairPart f hf`. -/
def innerPart (a : Fin (d + 1)) : ↥(stairPart f hf).parts :=
  ⟨f '' innerSet d a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩

omit [T2Space X] in
theorem innerPart_injective : Function.Injective (innerPart f hf) := fun a b h => by
  by_contra hab; obtain ⟨y, hy⟩ := innerSet_nonempty a
  have h1 : f y ∈ (innerPart f hf b).val := by rw [← congrArg Subtype.val h]; exact ⟨y, hy, rfl⟩
  exact Set.disjoint_left.mp (Set.disjoint_image_of_injective hf.injective (innerSet_disjoint hab)) ⟨y, hy, rfl⟩ h1

omit [T2Space X] in
theorem mem_closure_innerPart_zero (a : Fin (d + 1)) : f 0 ∈ closure (innerPart f hf a).val := by
  let sgn : Fin d → ℝ := fun i => Fin.cases (-1 : ℝ) (fun j => if i = j then (1 : ℝ) else (-1 : ℝ)) a
  let u : ℕ → VFC.Rn d := fun n => (EuclideanSpace.equiv (Fin d) ℝ).symm fun i => sgn i * (1 / ((n : ℝ) + 2))
  have hu : ∀ n, u n ∈ innerSet d a := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    cases a using Fin.cases with
    | zero =>
      refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩
      · change -1 < (-1 : ℝ) * (1 / ((n : ℝ) + 2)); linarith
      · change (-1 : ℝ) * (1 / ((n : ℝ) + 2)) < 1; linarith
      · change (-1 : ℝ) * (1 / ((n : ℝ) + 2)) < 0; linarith
    | succ j =>
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · change (if i = j then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 2)) ∈ Set.Ioo (-1) 1
        split_ifs <;> constructor <;> linarith
      · change 0 ≤ (if j = j then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 2)); rw [if_pos rfl]; linarith
      · change (if i = j then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 2)) < 0; rw [if_neg (ne_of_lt hi)]; linarith
  have ht0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
      change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2); push_cast; ring_nf
  have ht : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [show (0 : VFC.Rn d) = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ => 0) by ext; simp]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousAt.tendsto.comp ?_
    rw [tendsto_pi_nhds]; intro i
    have hi : Filter.Tendsto (fun n : ℕ => sgn i * (1 / ((n : ℝ) + 2))) Filter.atTop (nhds (sgn i * 0)) :=
      ht0.const_mul (sgn i)
    rwa [mul_zero] at hi
  exact mem_closure_of_tendsto (f.continuous.continuousAt.tendsto.comp ht)
    (Filter.Eventually.of_forall fun n => ⟨u n, hu n, rfl⟩)

theorem closure_innerPart_subset (a : Fin (d + 1)) :
    closure (innerPart f hf a).val ⊆ (stairPiece f hf (.inl a)).1 := by
  refine closure_minimal ?_ (stairPiece f hf (.inl a)).2.isClosed
  rintro _ ⟨y, hy, rfl⟩; refine ⟨y, ?_, rfl⟩
  cases a using Fin.cases with
  | zero => exact ⟨fun i => ⟨by linarith [(hy.1 i).1], by linarith [(hy.1 i).2]⟩,
      fun i => (hy.2 i).le, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ _ => exact ⟨fun i => ⟨by linarith [(hy.1 i).1], by linarith [(hy.1 i).2]⟩, hy.2.1⟩

theorem innerPart_inter_eq :
    {x : X | ∀ a : Fin (d + 1), x ∈ closure (innerPart f hf a).val} = {f 0} := by
  ext x; constructor
  · intro hx; have h1 : x ∈ {z : X | ∀ a : Fin (d + 1), z ∈ (stairPiece f hf (.inl a)).1} :=
      fun a => closure_innerPart_subset f hf a (hx a)
    rwa [stair_top_point f hf] at h1
  · rintro rfl a; exact mem_closure_innerPart_zero f hf a

omit [T2Space X] in
theorem not_mem_closure_outer (k : Fin ((d + 1) + (d + 1))) : f 0 ∉ closure (outerSet f hf k) := fun hmem =>
  (closure_minimal (fun _ h => h.1.1) (hf.isOpenMap _ (stairInterior_open d 1)).isClosed_compl hmem)
    ⟨0, fun _ => ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Refinement map `nerveCover (stairPart f hf) → stairCover f hf`. -/
def stairPartRef (i : Fin (stairPart f hf).parts.card) : Fin ((d + 1) + (d + 1)) :=
  if h : ∃ a : Fin (d + 1), innerPart f hf a = nerveEnum (stairPart f hf) i then stairIdx d h.choose
  else
    have h2 : ∃ k : Fin ((d + 1) + (d + 1)), outerSet f hf k = (nerveEnum (stairPart f hf) i).val := by
      rcases Finset.mem_union.mp (nerveEnum (stairPart f hf) i).2 with h1 | h2
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1; exact (h ⟨a, Subtype.ext ha⟩).elim
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2; exact ⟨k, hk⟩
    h2.choose

omit [T2Space X] in
theorem stairPartRef_inner (a : Fin (d + 1)) :
    stairPartRef f hf ((nerveEnum (stairPart f hf)).symm (innerPart f hf a)) = stairIdx d a := by
  unfold stairPartRef
  have hex : ∃ b : Fin (d + 1), innerPart f hf b = nerveEnum (stairPart f hf)
      ((nerveEnum (stairPart f hf)).symm (innerPart f hf a)) := ⟨a, by simp⟩
  rw [dif_pos hex]; exact congrArg (stairIdx d) (innerPart_injective f hf (by simpa using hex.choose_spec))

theorem stairPart_refines :
    (stairCover f hf).Refines (nerveCover (stairPart f hf)) (stairPartRef f hf) := by
  intro i
  change closure (nerveEnum (stairPart f hf) i).val ⊆ ((stairCover f hf).piece (stairPartRef f hf i)).1
  unfold stairPartRef; split_ifs with h
  · set a := h.choose; have ha : innerPart f hf a = nerveEnum (stairPart f hf) i := h.choose_spec
    have hp : (stairCover f hf).piece (stairIdx d a) = stairPiece f hf (.inl a) := by simp [stairCover, stairIdx]
    rw [← ha, hp]; exact closure_innerPart_subset f hf a
  · have h2 : ∃ k, outerSet f hf k = (nerveEnum (stairPart f hf) i).val := by
      rcases Finset.mem_union.mp (nerveEnum (stairPart f hf) i).2 with h1 | h2
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1; exact (h ⟨a, Subtype.ext ha⟩).elim
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2; exact ⟨k, hk⟩
    refine closure_minimal (fun _ hx => ?_) ((stairCover f hf).piece h2.choose).2.isClosed
    rw [← h2.choose_spec] at hx; exact hx.1.2

/-- The unique `d`-simplex of `stairPart f hf` meeting `{f 0}`. -/
def topNerveFace : nerveFaces (stairPart f hf) d :=
  ⟨Finset.univ.image (innerPart f hf),
    by rw [Finset.card_image_of_injective _ (innerPart_injective f hf), Finset.card_fin],
    ⟨f 0, fun E hE => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hE; exact mem_closure_innerPart_zero f hf a⟩⟩

/-- Corresponding `(d + 1)`-tuple of indices in `nerveCover (stairPart f hf)`. -/
def topCechIdx : Finset (Fin (stairPart f hf).parts.card) :=
  Finset.univ.image fun a : Fin (d + 1) => (nerveEnum (stairPart f hf)).symm (innerPart f hf a)

omit [T2Space X] in
theorem topCechIdx_card : (topCechIdx f hf).card = d + 1 := by
  unfold topCechIdx
  rw [Finset.card_image_of_injective _ (fun a b hab => innerPart_injective f hf ((nerveEnum _).symm.injective hab)),
    Finset.card_fin]

/-- Local nerve `d`-cocycle supported on `topNerveFace f hf` with `refineSign` weight. -/
def localCocycle : NerveGroup ℚ (stairPart f hf) d →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun U : nerveFaces (stairPart f hf) d =>
    if U = topNerveFace f hf then HA.CompactCech.refineSign ℚ (stairPartRef f hf) (topCechIdx f hf) else 0

theorem localCocycle_closed : localCocycle f hf ∘ₗ nerveBoundary ℚ (stairPart f hf) d = 0 := by
  classical
  apply Finsupp.lhom_ext'; intro V; apply LinearMap.ext_ring
  change localCocycle f hf (nerveBoundary ℚ (stairPart f hf) d (Finsupp.single V 1)) = 0
  unfold nerveBoundary; rw [Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_eq_zero fun E _ => ?_
  by_cases hV : nerveDelete V E = topNerveFace f hf
  · exfalso
    obtain ⟨x, hx⟩ := V.2.2
    have hV1 : ∀ y, y ∈ (topNerveFace f hf).1 ↔ y ∈ V.1 ∧ y ≠ E.1 := fun y => by
      rw [← congrArg Subtype.val hV]; simp [nerveDelete, and_comm]
    have hx0 : x = f 0 := Set.mem_singleton_iff.mp <| (innerPart_inter_eq f hf) ▸ fun a =>
      hx (innerPart f hf a) ((hV1 _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ a))).1
    subst hx0
    have hE_not : E.1 ∉ (topNerveFace f hf).1 := fun hmem => ((hV1 E.1).mp hmem).2 rfl
    rcases Finset.mem_union.mp E.1.2 with h1 | h2
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
      exact hE_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Subtype.ext ha⟩)
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
      have := hx E.1 E.2; rw [← hk] at this; exact not_mem_closure_outer f hf k this
  · simp [localCocycle, hV]

end LocalPartition

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
