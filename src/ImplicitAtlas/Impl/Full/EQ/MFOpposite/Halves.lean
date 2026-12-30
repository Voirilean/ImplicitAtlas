import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Germ

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {n m : ℕ}

/-- The negative parameter half uses the outward vector, the positive half its negative. -/
def δ (d : Bool) : ℝ := if d then 1 else -1

def half (d : Bool) : Set (Euc (n + 1)) := {x | x 0 * δ d ≤ 0}
def strictHalf (d : Bool) : Set (Euc (n + 1)) := {x | x 0 * δ d < 0}

theorem strict_sub (d : Bool) : strictHalf (n := n) d ⊆ half d :=
  by
    intro x hx
    change x 0 * δ d < 0 at hx
    exact hx.le

theorem half_cover (x : Euc (n + 1)) : x ∈ half true ∨ x ∈ half false := by
  simp only [half, mem_setOf_eq, δ, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg]
  rcases le_total (x 0) 0 with h | h
  · exact Or.inl h
  · exact Or.inr (neg_nonpos.2 h)

theorem half_zero {x : Euc (n + 1)} (h : x ∈ half true) (k : x ∈ half false) : x 0 = 0 := by
  simp [half, δ] at h k
  exact le_antisymm h k

theorem strict_open (d : Bool) : IsOpen (strictHalf (n := n) d) :=
  isOpen_lt ((continuous_apply 0).mul continuous_const) continuous_const

theorem strict_nonempty (d : Bool) {U : Set (Euc (n + 1))} (hU : U ∈ 𝓝 0) :
    (U ∩ strictHalf d).Nonempty := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨t, ht, ht'⟩ := MFWellPosed.Sign.step_mem (0 : Euc (n + 1)) (fun _ => -δ d) r hr
  refine ⟨_, hrU (ht' t ht.le le_rfl), ?_⟩
  simp only [strictHalf, mem_setOf_eq, zero_add, Pi.smul_apply, smul_eq_mul]
  cases d <;> simp [δ, ht]

def Box (n : ℕ) : Set (Euc (n + 1)) :=
  Set.univ.pi fun _ => Icc (-1 : ℝ) 1

theorem box_nhd (n : ℕ) : Box n ∈ 𝓝 0 := by
  let V := Set.univ.pi fun _ : Fin (n + 1) => Ioo (-1 : ℝ) 1
  have hv : IsOpen V := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  exact mem_of_superset (hv.mem_nhds (show 0 ∈ V from fun _ _ => by norm_num))
    (fun _ hx i hi => Ioo_subset_Icc_self (hx i hi))

theorem box_half (n : ℕ) (d : Bool) :
    ∃ A : Finset (Euc (n + 1)), convexHull ℝ (A : Set (Euc (n + 1))) = Box n ∩ half d := by
  let lo : Euc (n + 1) := fun i => if i = 0 ∧ d = false then 0 else -1
  let hi : Euc (n + 1) := fun i => if i = 0 ∧ d = true then 0 else 1
  have hfin : (Set.univ.pi fun i => ({lo i, hi i} : Set ℝ)).Finite :=
    Set.Finite.pi fun i => (Set.finite_singleton (hi i)).insert (lo i)
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, convexHull_pi]
  have hseg : ∀ i, convexHull ℝ ({lo i, hi i} : Set ℝ) = Icc (lo i) (hi i) := by
    intro i
    rw [convexHull_pair, segment_eq_Icc]
    unfold lo hi
    split_ifs <;> norm_num
  simp_rw [hseg]
  ext x
  constructor
  · intro hx
    refine ⟨fun i _ => ?_, ?_⟩
    · have h := hx i (mem_univ i)
      simp only [mem_Icc, lo, hi] at h ⊢
      split_ifs at h <;> constructor <;> linarith [h.1,h.2]
    · have h := hx 0 (mem_univ 0)
      cases d <;> simp [lo, hi, half, δ] at h ⊢ <;> tauto
  · rintro ⟨h, k⟩ i _
    have hi' := h i (mem_univ i)
    by_cases he : i = 0
    · subst i
      cases d <;> simp [half, δ, lo, hi] at k hi' ⊢ <;> tauto
    · simpa [lo, hi, he] using hi'

theorem pl_id_small {U : Set (Euc (n + 1))} (d : Bool) (hU : U ⊆ Box n ∩ half d) :
    IsPLMap (Subtype.val : U → Euc (n + 1)) Subtype.val := by
  obtain ⟨A,hA⟩ := box_half n d
  refine ⟨{A}, ?_, fun σ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩
  rw [Finset.set_biUnion_singleton, hA]
  rintro _ ⟨x,rfl⟩
  exact hU x.2

/-- Cut each affine piece by a closed half-box before adjoining the two covers. -/
theorem half_cover_pl {U : Set (Euc (n + 1))} (hU : U ⊆ Box n) (d : Bool)
    (f : Euc (n + 1) → Euc m)
    (hf : IsPLMap (Subtype.val : (U ∩ half d : Set (Euc (n + 1))) → Euc (n + 1))
      (fun x => f x.1)) :
    ∃ T : Finset (Finset (Euc (n + 1))),
      (U ∩ half d) ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc (n + 1))) ∧
      ∀ σ ∈ T, ∃ L : Euc (n + 1) →ᵃ[ℝ] Euc m,
        ∀ x ∈ U, x ∈ convexHull ℝ (σ : Set (Euc (n + 1))) → f x = L x := by
  obtain ⟨A,hA⟩ := box_half n d
  obtain ⟨T, hc, hT⟩ := hf
  choose C hC using fun σ => PL.exists_polytope_inter_preimage σ A (AffineMap.id ℝ _)
  refine ⟨T.image C, ?_, ?_⟩
  · intro x hx
    have h := hc (mem_range_self (⟨x,hx⟩ : ↥(U ∩ half d)))
    simp only [mem_iUnion] at h ⊢
    obtain ⟨σ,hσ,hx'⟩ := h
    refine ⟨C σ, Finset.mem_image_of_mem _ hσ, ?_⟩
    rw [hC, hA]
    exact ⟨hx', hU hx.1, hx.2⟩
  · intro τ hτ
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨L,hL⟩ := hT σ hσ
    refine ⟨L,fun x hx h => ?_⟩
    rw [hC,hA] at h
    exact hL ⟨x,hx,h.2.2⟩ h.1

theorem glue_pl {U : Set (Euc (n + 1))} (hU : U ⊆ Box n)
    (f : Euc (n + 1) → Euc m)
    (hf : ∀ d, IsPLMap (Subtype.val : (U ∩ half d : Set (Euc (n + 1))) → Euc (n + 1))
      (fun x => f x.1)) :
    IsPLMap (Subtype.val : U → Euc (n + 1)) (fun x => f x.1) := by
  obtain ⟨T,hT,hT'⟩ := half_cover_pl hU true f (hf true)
  obtain ⟨V,hV,hV'⟩ := half_cover_pl hU false f (hf false)
  refine ⟨T ∪ V, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    rcases half_cover x.1 with h | h
    · have h' := hT ⟨x.2,h⟩
      simp only [mem_iUnion] at h' ⊢
      obtain ⟨σ,hσ,hx⟩ := h'
      exact ⟨σ,Finset.mem_union_left _ hσ,hx⟩
    · have h' := hV ⟨x.2,h⟩
      simp only [mem_iUnion] at h' ⊢
      obtain ⟨σ,hσ,hx⟩ := h'
      exact ⟨σ,Finset.mem_union_right _ hσ,hx⟩
  · intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨L,hL⟩ := hT' σ h
      exact ⟨L, fun x => hL x.1 x.2⟩
    · obtain ⟨L,hL⟩ := hV' σ h
      exact ⟨L, fun x => hL x.1 x.2⟩

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end
