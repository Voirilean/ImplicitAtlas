import ImplicitAtlas.Specs.Full.GW.NormalizationFrameParts

/-!
# Chart-adapted smooth partitions of unity on a compact normalized curve

Constructs a `C^∞` partition of unity subordinate to the finite chart atlas of a
`CompactNormalizedBundle`, together with a general zero-extension smoothness lemma
`contDiffOn_extZero_of_support_in_compact` using Hausdorff separation (`separatedAtlas`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.NodalIndex.FrameParts

lemma contDiffOn_infty_of_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : ∀ m : ℕ, ContDiffOn ℝ m f s) : ContDiffOn ℝ ∞ f s :=
  contDiffOn_infty.2 h

lemma exists_smooth_bump_compact {K U : Set PlaneCoord} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ (χ : PlaneCoord → ℝ) (K' : Set PlaneCoord),
      ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y ∈ K, 1 ≤ χ y) ∧
      IsCompact K' ∧ K' ⊆ U ∧ (∀ y, y ∉ K' → χ y = 0) := by
  have hrad : ∀ x : PlaneCoord, x ∈ K → ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x (hKU hx)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    intro y hy
    exact hball (lt_of_le_of_lt hy (half_lt_self hε))
  choose r hr_pos hr_sub using hrad
  let b : ∀ x : PlaneCoord, x ∈ K → ContDiffBump x := fun x hx =>
    ⟨r x hx / 2, r x hx, half_pos (hr_pos x hx), half_lt_self (hr_pos x hx)⟩
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : PlaneCoord) (r x x.2 / 2) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : PlaneCoord) (r x x.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨fun y => ∑ x ∈ t, (b x.1 x.2 : PlaneCoord → ℝ) y,
    ⋃ x ∈ t, Metric.closedBall (x : PlaneCoord) (r x x.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun x _ => (b x.1 x.2).contDiff
  · intro y
    exact Finset.sum_nonneg fun x _ => (b x.1 x.2).nonneg
  · intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (ht hy)
    obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.1 hx
    have h1 : (b x.1 x.2 : PlaneCoord → ℝ) y = 1 :=
      (b x.1 x.2).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)
    calc (1 : ℝ) = (b x.1 x.2 : PlaneCoord → ℝ) y := h1.symm
      _ ≤ ∑ z ∈ t, (b z.1 z.2 : PlaneCoord → ℝ) y :=
        Finset.single_le_sum (fun z _ => (b z.1 z.2).nonneg) hxt
  · exact t.isCompact_biUnion fun x _ => isCompact_closedBall (x : PlaneCoord) (r x x.2)
  · intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
    obtain ⟨_, hyx⟩ := Set.mem_iUnion.1 hx
    exact hr_sub x.1 x.2 hyx
  · intro y hy
    refine Finset.sum_eq_zero fun x hxt => ?_
    have hnot : y ∉ Metric.closedBall (x : PlaneCoord) (r x x.2) := by
      intro hmem
      exact hy (Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxt, hmem⟩⟩)
    have hnot_ball : y ∉ Metric.ball (x : PlaneCoord) (b x.1 x.2).rOut :=
      fun h => hnot (Metric.ball_subset_closedBall h)
    rw [← (b x.1 x.2).support_eq] at hnot_ball
    by_contra hne
    exact hnot_ball (Function.mem_support.2 hne)

lemma overlap_mem_iff {Surf A : Type*} (S : ChartSystem Surf A) (a b : A) (y : PlaneCoord) :
    y ∈ S.overlap a b ↔ y ∈ (S.chart a).target ∧ (S.chart a).symm y ∈ (S.chart b).source := by
  simp [ChartSystem.overlap, PartialEquiv.trans_source]

lemma change_mem_target {Surf A : Type*} (S : ChartSystem Surf A) {a b : A} {y : PlaneCoord}
    (hy : y ∈ S.overlap a b) : S.change a b y ∈ (S.chart b).target := by
  rw [overlap_mem_iff] at hy
  exact (S.chart b).map_source hy.2

lemma isOpen_target_diff_pullback_compact {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (a b : A)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'U : K' ⊆ (B.S.chart b).target) :
    IsOpen ((B.S.chart a).target \ {y | y ∈ B.S.overlap a b ∧ B.S.change a b y ∈ K'}) := by
  rw [isOpen_iff_forall_mem_open]
  intro y₀ ⟨hy₀_tgt, hy₀_not⟩
  let G : Set ((B.S.chart a).target × (B.S.chart b).target) :=
    {p | (B.S.chart a).symm p.1 = (B.S.chart b).symm p.2}
  have hG_open : IsOpen Gᶜ := (B.separatedAtlas a b).isOpen_compl
  let K'sub : Set (B.S.chart b).target := Subtype.val ⁻¹' K'
  have hK'sub_compact : IsCompact K'sub := by
    have himg : Subtype.val '' K'sub = K' := Set.image_preimage_eq_iff.2 (by simpa using hK'U)
    exact Topology.IsInducing.subtypeVal.isCompact_iff.2 (by rwa [himg])
  have hsub : ({⟨y₀, hy₀_tgt⟩} : Set (B.S.chart a).target) ×ˢ K'sub ⊆ Gᶜ := by
    rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩ hmem
    have hp1eq : p1 = ⟨y₀, hy₀_tgt⟩ := Set.mem_singleton_iff.1 hp1
    subst hp1eq
    have hsymm : (B.S.chart a).symm y₀ = (B.S.chart b).symm p2.1 := hmem
    have hsrc : (B.S.chart a).symm y₀ ∈ (B.S.chart b).source := by
      rw [hsymm]
      exact (B.S.chart b).map_target p2.2
    have hov : y₀ ∈ B.S.overlap a b := (overlap_mem_iff B.S a b y₀).2 ⟨hy₀_tgt, hsrc⟩
    have hchg : B.S.change a b y₀ = p2.1 := by
      simp [ChartSystem.change, hsymm, (B.S.chart b).right_inv p2.2]
    exact hy₀_not ⟨hov, hchg ▸ hp2⟩
  obtain ⟨U₁, U₂, hU₁_open, _, hy₀_U₁, hK'sub_U₂, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK'sub_compact hG_open hsub
  refine ⟨Subtype.val '' U₁, ?_, ?_, ⟨⟨y₀, hy₀_tgt⟩, hy₀_U₁ (Set.mem_singleton _), rfl⟩⟩
  · rintro y ⟨p1, hp1_U₁, rfl⟩
    refine ⟨p1.2, ?_⟩
    rintro ⟨hov, hchg_K'⟩
    let p2 : (B.S.chart b).target := ⟨B.S.change a b p1.1, change_mem_target B.S hov⟩
    have hp2_U₂ : p2 ∈ U₂ := hK'sub_U₂ hchg_K'
    have hpair : (p1, p2) ∈ G := by
      show (B.S.chart a).symm p1.1 = (B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm p1.1))
      exact ((B.S.chart b).left_inv ((overlap_mem_iff B.S a b p1.1).1 hov).2).symm
    exact hprod ⟨hp1_U₁, hp2_U₂⟩ hpair
  · exact (B.S.isOpen_target a).isOpenMap_subtype_val U₁ hU₁_open

open Classical in
theorem contDiffOn_extZero_of_support_in_compact
    {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (a b : A)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'U : K' ⊆ (B.S.chart b).target)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : PlaneCoord → E}
    (hg : ContDiffOn ℝ ∞ g (B.S.overlap a b))
    (hsupp : ∀ y ∈ B.S.overlap a b, B.S.change a b y ∉ K' → g y = 0) :
    ContDiffOn ℝ ∞ (fun y => if y ∈ B.S.overlap a b then g y else 0) (B.S.chart a).target := by
  classical
  intro y hy
  by_cases hov : y ∈ B.S.overlap a b
  · have hEq : (fun z => if z ∈ B.S.overlap a b then g z else 0) =ᶠ[nhds y] g := by
      filter_upwards [(B.hasOpenOverlaps a b).mem_nhds hov] with z hz
      exact if_pos hz
    exact ((hg.contDiffAt ((B.hasOpenOverlaps a b).mem_nhds hov)).congr_of_eventuallyEq
      hEq).contDiffWithinAt
  · let V := (B.S.chart a).target \ {z | z ∈ B.S.overlap a b ∧ B.S.change a b z ∈ K'}
    have hV_open : IsOpen V := isOpen_target_diff_pullback_compact B a b hK' hK'U
    have hyV : y ∈ V := ⟨hy, fun h => hov h.1⟩
    have hEq : (fun z => if z ∈ B.S.overlap a b then g z else 0) =ᶠ[nhds y] (fun _ => (0 : E)) := by
      filter_upwards [hV_open.mem_nhds hyV] with z hz
      by_cases hzv : z ∈ B.S.overlap a b
      · rw [if_pos hzv]
        exact hsupp z hzv (fun hK => hz.2 ⟨hzv, hK⟩)
      · exact if_neg hzv
    exact (contDiffAt_const.congr_of_eventuallyEq hEq).contDiffWithinAt

/-- A smooth partition of unity subordinate to the finite chart atlas of `B`. -/
structure PartitionOfUnity {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) where
  bump : A → PlaneCoord → ℝ
  supp : A → Set PlaneCoord
  isCompact_supp : ∀ a, IsCompact (supp a)
  supp_subset : ∀ a, supp a ⊆ (B.S.chart a).target
  bump_smooth : ∀ a, ContDiff ℝ ∞ (bump a)
  bump_nonneg : ∀ a y, 0 ≤ bump a y
  bump_one_on_core : ∀ a, ∀ y ∈ closure (B.S.core a), 1 ≤ bump a y
  bump_zero_outside : ∀ a y, y ∉ supp a → bump a y = 0

def PartitionOfUnity.rawWeight {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Surf A ι} (pu : PartitionOfUnity B) (b : A) (z : Surf) : ℝ :=
  by classical exact if z ∈ (B.S.chart b).source then pu.bump b (B.S.chart b z) else 0

def PartitionOfUnity.totalWeight {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Surf A ι} (pu : PartitionOfUnity B) (z : Surf) : ℝ :=
  ∑ b : A, pu.rawWeight b z

def PartitionOfUnity.weight {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Surf A ι} (pu : PartitionOfUnity B) (b : A) (z : Surf) : ℝ :=
  pu.rawWeight b z / pu.totalWeight z

lemma exists_partitionOfUnity {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) : Nonempty (PartitionOfUnity B) := by
  have hex : ∀ a : A, ∃ (χ : PlaneCoord → ℝ) (K' : Set PlaneCoord),
      ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y ∈ closure (B.S.core a), 1 ≤ χ y) ∧
      IsCompact K' ∧ K' ⊆ (B.S.chart a).target ∧ (∀ y, y ∉ K' → χ y = 0) := fun a =>
    exists_smooth_bump_compact (B.S.relCompact_core a).1 (B.S.isOpen_target a)
      (B.S.relCompact_core a).2
  choose bump supp hsm hnn hcore hcmp hsub hzero using hex
  exact ⟨⟨bump, supp, hcmp, hsub, hsm, hnn, hcore, hzero⟩⟩

namespace PartitionOfUnity

variable {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
variable {B : CompactNormalizedBundle Surf A ι} (pu : PartitionOfUnity B)

lemma rawWeight_nonneg (b : A) (z : Surf) : 0 ≤ pu.rawWeight b z := by
  classical
  unfold rawWeight
  split_ifs
  · exact pu.bump_nonneg b _
  · exact le_rfl

lemma totalWeight_pos (z : Surf) : 0 < pu.totalWeight z := by
  classical
  obtain ⟨b, hb_src, hb_core⟩ := B.S.core_cover z
  have h1 : 1 ≤ pu.rawWeight b z := by
    unfold rawWeight
    rw [if_pos hb_src]
    exact pu.bump_one_on_core b _ (subset_closure hb_core)
  have hle : pu.rawWeight b z ≤ pu.totalWeight z :=
    Finset.single_le_sum (fun c _ => pu.rawWeight_nonneg c z) (Finset.mem_univ b)
  linarith

lemma weight_nonneg (b : A) (z : Surf) : 0 ≤ pu.weight b z :=
  div_nonneg (pu.rawWeight_nonneg b z) (pu.totalWeight_pos z).le

lemma sum_weight (z : Surf) : ∑ b : A, pu.weight b z = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (pu.totalWeight_pos z).ne'

lemma weight_eq_zero_of_not_mem (b : A) {z : Surf} (hz : z ∉ (B.S.chart b).source) :
    pu.weight b z = 0 := by
  classical
  unfold weight rawWeight
  rw [if_neg hz, zero_div]

lemma weight_eq_zero_of_not_mem_supp (b : A) {z : Surf}
    (hz : z ∈ (B.S.chart b).source) (hsupp : B.S.chart b z ∉ pu.supp b) :
    pu.weight b z = 0 := by
  classical
  unfold weight rawWeight
  rw [if_pos hz, pu.bump_zero_outside b _ hsupp, zero_div]

lemma rawWeight_smooth (a b : A) :
    ContDiffOn ℝ ∞ (fun y => pu.rawWeight b ((B.S.chart a).symm y)) (B.S.chart a).target := by
  classical
  have hchg : ContDiffOn ℝ ∞ (B.S.change a b) (B.S.overlap a b) :=
    contDiffOn_infty_of_nat (fun m => B.smoothAtlas m a b)
  have hg : ContDiffOn ℝ ∞ (fun y => pu.bump b (B.S.change a b y)) (B.S.overlap a b) :=
    (pu.bump_smooth b).comp_contDiffOn hchg
  have h := contDiffOn_extZero_of_support_in_compact B a b
    (pu.isCompact_supp b) (pu.supp_subset b) hg
    (fun y _ hnot => pu.bump_zero_outside b _ hnot)
  refine h.congr fun y hy => ?_
  unfold rawWeight
  by_cases hsrc : (B.S.chart a).symm y ∈ (B.S.chart b).source
  · have hov : y ∈ B.S.overlap a b := (overlap_mem_iff B.S a b y).2 ⟨hy, hsrc⟩
    simp [hov, hsrc, ChartSystem.change]
  · have hov : y ∉ B.S.overlap a b := fun h => hsrc ((overlap_mem_iff B.S a b y).1 h).2
    simp [hov, hsrc]

lemma totalWeight_smooth (a : A) :
    ContDiffOn ℝ ∞ (fun y => pu.totalWeight ((B.S.chart a).symm y)) (B.S.chart a).target :=
  ContDiffOn.sum fun b _ => pu.rawWeight_smooth a b

lemma weight_smooth (a b : A) :
    ContDiffOn ℝ ∞ (fun y => pu.weight b ((B.S.chart a).symm y)) (B.S.chart a).target :=
  (pu.rawWeight_smooth a b).div (pu.totalWeight_smooth a)
    (fun _ _ => (pu.totalWeight_pos _).ne')

end PartitionOfUnity

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit
