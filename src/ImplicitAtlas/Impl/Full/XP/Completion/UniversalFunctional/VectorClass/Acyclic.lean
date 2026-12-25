import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

/-! # Local homology of a real vector space vanishes away from the dimension

The punctured space is covered by the convex open half-spaces of an affine simplex.
The Mayer--Vietoris induction used for the top generator also shows that the reduced
homology of the union vanishes in every other degree (Pardon, Definition 4.1.1). -/
open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PointHomology ImplicitAtlas.Full.HA.SmallChains
open scoped NNReal
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every reduced cycle of degree `m` supported in `Y` bounds in `Y`. -/
def Acyc (Y : Set E) (m : ℕ) : Prop :=
  ∀ y ∈ InSet R Y m, IsRed R m y → ∃ t ∈ InSet R Y (m+1), bd R m t = y

theorem small_zero {A B : Set E} {y : singularChain R E 0} (hy : y ∈ InSet R (A ∪ B) 0) :
    y ∈ Small R A B 0 := by
  have h : InSet R (A ∪ B) 0 ≤ Small R A B 0 := by
    refine InSet_le R (fun σ hσ => ?_)
    haveI := subsingleton_pt0
    have hconst : ∀ Y : Set E, σ (vertexPt 0) ∈ Y → Set.range σ ⊆ Y := by
      rintro Y h x ⟨u, rfl⟩
      rwa [Subsingleton.elim u (vertexPt 0)]
    rcases hσ ⟨vertexPt 0, rfl⟩ with h | h
    · exact mem_Small_left R (single_mem R _ (hconst _ h) 1)
    · exact mem_Small_right R (single_mem R _ (hconst _ h) 1)
  exact h hy

theorem acyc_union_zero {A B : Set E} {pa pb x : E} (hA : StarConvex ℝ pa A)
    (hB : StarConvex ℝ pb B) (hxA : x ∈ A) (hxB : x ∈ B) : Acyc R (A ∪ B) 0 := by
  intro y hy hred
  change aug R y = 0 at hred
  obtain ⟨a, ha, b, hb, hab⟩ := split_small R (small_zero R hy)
  have hsum : aug R a + aug R b = 0 := by
    rw [← map_add, hab]
    exact hred
  obtain ⟨t1, ht1, e1⟩ := acyclic_zero R hA (c := a - aug R a • ptChain R x)
    (sub_mem ha (Submodule.smul_mem _ _ (ptChain_mem R hxA)))
    (by rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self])
  obtain ⟨t2, ht2, e2⟩ := acyclic_zero R hB (c := b - aug R b • ptChain R x)
    (sub_mem hb (Submodule.smul_mem _ _ (ptChain_mem R hxB)))
    (by rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self])
  refine ⟨t1 + t2, add_mem (InSet_mono R Set.subset_union_left ht1)
    (InSet_mono R Set.subset_union_right ht2), ?_⟩
  have h : aug R b = -aug R a := eq_neg_of_add_eq_zero_right hsum
  rw [map_add, e1, e2, ← hab, h, neg_smul]
  abel

theorem acyc_union_succ {A B : Set E} {pa pb : E} (hA : IsOpen A) (hB : IsOpen B)
    (hAs : StarConvex ℝ pa A) (hBs : StarConvex ℝ pb B) (m : ℕ) (h : Acyc R (A ∩ B) m) :
    Acyc R (A ∪ B) (m+1) := by
  intro y hy hred
  change bd R m y = 0 at hred
  obtain ⟨a, ha, b, hb, w, hw, hyeq⟩ := small_decomp R hA hB hy
    (by rw [hred]; exact zero_mem _)
  have hab : bd R m a = -bd R m b := by
    have h := hred
    rw [hyeq, map_add, map_add, bd_bd, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hAB : bd R m a ∈ InSet R (A ∩ B) m :=
    InSet_inter R (bd_mem R ha) (by rw [hab]; exact neg_mem (bd_mem R hb))
  obtain ⟨t, ht, hu⟩ := h _ hAB (isRed_bd R m a)
  obtain ⟨q1, hq1, e1⟩ := acyclic_succ R hAs (c := a - t)
    (sub_mem ha (InSet_mono R Set.inter_subset_left ht)) (by rw [map_sub, hu, sub_self])
  obtain ⟨q2, hq2, e2⟩ := acyclic_succ R hBs (c := b + t)
    (add_mem hb (InSet_mono R Set.inter_subset_right ht))
    (by rw [map_add, hu, hab, add_neg_cancel])
  refine ⟨q1 + q2 + w, add_mem (add_mem (InSet_mono R Set.subset_union_left hq1)
    (InSet_mono R Set.subset_union_right hq2)) hw, ?_⟩
  rw [map_add, map_add, e1, e2, hyeq]
  abel

theorem cover_acyclic : ∀ (k : ℕ) (U : Fin (k+2) → Set E) (p : Fin (k+2) → E),
    (∀ i, IsOpen (U i)) → (∀ i, Convex ℝ (U i)) → (∀ j i, i ≠ j → p j ∈ U i) →
    (⋂ i, U i = ∅) → ∀ m, m ≠ k → Acyc R (⋃ i, U i) m := by
  intro k
  induction k with
  | zero =>
    intro U p hU hC hp hint m hm
    have hp0 : p 0 ∈ U 1 := hp 0 1 (by decide)
    have hp1 : p 1 ∈ U 0 := hp 1 0 (by decide)
    have hX : (⋃ i, U i) = U 0 ∪ U 1 := by
      ext x
      simp [Fin.exists_fin_two]
    have hdis : U 0 ∩ U 1 = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      rintro x ⟨h0, h1⟩
      have : x ∈ ⋂ i, U i := Set.mem_iInter.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
      rw [hint] at this
      exact this
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [hX]
    refine acyc_union_succ R (hU 0) (hU 1) ((hC 0).starConvex hp1) ((hC 1).starConvex hp0) m' ?_
    rw [hdis]
    intro y hy _
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, InSet_empty R hy]
  | succ k ih =>
    intro U p hU hC hp hint m hm
    let l : Fin (k+3) := Fin.last (k+2)
    let A : Set E := U l
    let B : Set E := ⋃ i : Fin (k+2), U i.castSucc
    let V : Fin (k+2) → Set E := fun i => U i.castSucc ∩ A
    let p' : Fin (k+2) → E := fun i => p i.castSucc
    have hne : ∀ i : Fin (k+2), i.castSucc ≠ l := fun i => (Fin.castSucc_lt_last i).ne
    have hX : (⋃ i, U i) = A ∪ B := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        induction i using Fin.lastCases with
        | last => exact Or.inl hi
        | cast j => exact Or.inr (Set.mem_iUnion.mpr ⟨j, hi⟩)
      · rintro (hx | hx)
        · exact Set.mem_iUnion.mpr ⟨l, hx⟩
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨j.castSucc, hj⟩
    have hVX : (⋃ i, V i) = A ∩ B := by
      rw [Set.inter_comm]
      exact (Set.iUnion_inter A (fun i : Fin (k+2) => U i.castSucc)).symm
    have hVint : ⋂ i, V i = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      intro x hx
      have hx' := Set.mem_iInter.mp hx
      have : x ∈ ⋂ i, U i := by
        refine Set.mem_iInter.mpr fun i => ?_
        induction i using Fin.lastCases with
        | last => exact (hx' 0).2
        | cast j => exact (hx' j).1
      rw [hint] at this
      exact this
    have h0l : l ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [l] at this
    have hA : IsOpen A := hU l
    have hB : IsOpen B := isOpen_iUnion fun i => hU _
    have hAs : StarConvex ℝ (p 0) A := (hC l).starConvex (hp 0 l h0l)
    have hBs : StarConvex ℝ (p l) B :=
      starConvex_iUnion fun i => (hC _).starConvex (hp l i.castSucc (hne i))
    rw [hX]
    cases m with
    | zero =>
      have h10 : (1 : Fin (k+2)).castSucc ≠ (0 : Fin (k+3)) := by
        intro h
        have := congrArg Fin.val h
        simp at this
      exact acyc_union_zero R hAs hBs (x := p 0) (hp 0 l h0l)
        (Set.mem_iUnion.mpr ⟨1, hp 0 _ h10⟩)
    | succ m' =>
      refine acyc_union_succ R hA hB hAs hBs m' ?_
      have IH := ih V p' (fun i => (hU _).inter (hU _)) (fun i => (hC _).inter (hC _))
        (fun j i hij => ⟨hp _ _ (fun h => hij (Fin.castSucc_injective _ h)),
          hp _ _ (hne j).symm⟩) hVint m' (by omega)
      rwa [hVX] at IH

/-- A relative homology group vanishes if every relative cycle is a relative boundary. -/
theorem rel_subsingleton (Y : Set E) (n : ℕ)
    (hsurj : ∀ c : singularChain R E n, RelCyc R Y n c →
      ∃ t : singularChain R E (n+1), ∃ a ∈ InSet R Y n, c = bd R n t + a) :
    Subsingleton ((singularPair R Y).homology n) := by
  let K := singularPair R Y
  let P := fun m => ((singularPairProj R Y).f m).hom'
  have hPsurj : ∀ m, Function.Surjective (P m) := fun m => singularPairProj_surjective R Y m
  have hPd : ∀ (m : ℕ) (t : singularChain R E (m+1)),
      (K.d (m+1) m).hom' (P (m+1) t) = P m (bd R m t) := fun m t =>
    ConcreteCategory.congr_hom ((singularPairProj R Y).comm (m+1) m) t
  have hcyc : ∀ c : singularChain R E n,
      (K.d n ((ComplexShape.down ℕ).next n)).hom' (P n c) = 0 ↔ RelCyc R Y n c := by
    intro c
    cases n with
    | zero =>
      refine iff_of_true ?_ trivial
      have h : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
        simp [ComplexShape.down_Rel]
      rw [K.shape _ _ h]
      rfl
    | succ k =>
      have h : (ComplexShape.down ℕ).next (k+1) = k := ChainComplex.next_nat_succ k
      rw [h, hPd]
      exact proj_eq_zero_iff R Y k _
  have hto : ∀ b : K.X (n+1), (K.iCycles n).hom' ((K.toCycles (n+1) n).hom' b) =
      (K.d (n+1) n).hom' b := fun b =>
    ConcreteCategory.congr_hom (K.toCycles_i (n+1) n) b
  have hzero : ∀ b : K.X (n+1), (K.homologyπ n).hom' ((K.toCycles (n+1) n).hom' b) = 0 :=
    fun b => ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n+1) n) b
  have key : ∀ h : K.homology n, h = 0 := by
    intro h
    obtain ⟨z, rfl⟩ : ∃ z, (K.homologyπ n).hom' z = h :=
      (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance h
    obtain ⟨c, hc⟩ := hPsurj n ((K.iCycles n).hom' z)
    have hcy : RelCyc R Y n c := by
      refine (hcyc c).mp ?_
      rw [hc]
      exact ConcreteCategory.congr_hom (K.iCycles_d n ((ComplexShape.down ℕ).next n)) z
    obtain ⟨t, a, ha, he⟩ := hsurj c hcy
    have h1 : z = (K.toCycles (n+1) n).hom' (P (n+1) t) := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      change (K.iCycles n).hom' z = (K.iCycles n).hom' ((K.toCycles (n+1) n).hom' (P (n+1) t))
      rw [hto, hPd, ← hc, he, map_add, (proj_eq_zero_iff R Y n a).mpr ha, add_zero]
    rw [h1]
    exact hzero _
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- The relative homology of `(E, E ∖ 0)` vanishes outside the dimension of `E`. -/
theorem local_vanish [FiniteDimensional ℝ E]
    (n : ℕ) (hn : Module.finrank ℝ E = n) (m : ℕ) (hm : m ≠ n) :
    Subsingleton ((singularPair R ({0}ᶜ : Set E)).homology m) := by
  have huniv : ∀ m (e : singularChain R E m), e ∈ InSet R (Set.univ : Set E) m := by
    intro m e
    rw [mem_InSet]
    exact fun _ _ => Set.subset_univ _
  have hU : StarConvex ℝ (0 : E) Set.univ := convex_univ.starConvex trivial
  cases n with
  | zero =>
    haveI : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hY : ({0}ᶜ : Set E) = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      exact fun x hx => hx (Subsingleton.elim x 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine rel_subsingleton R _ _ fun c hc => ?_
    change bd R m' c ∈ InSet R ({0}ᶜ : Set E) m' at hc
    rw [hY] at hc
    obtain ⟨q, -, hq⟩ := acyclic_succ R hU (c := c) (huniv _ _) (InSet_empty R hc)
    exact ⟨q, 0, zero_mem _, by rw [add_zero, hq]⟩
  | succ k =>
    obtain ⟨bas⟩ : Nonempty (AffineBasis (Fin (k+2)) ℝ E) :=
      AffineBasis.exists_affineBasis_of_finiteDimensional (by rw [Fintype.card_fin, hn])
    let c : ℝ := ((k+2 : ℕ) : ℝ)⁻¹
    have hc1 : ∑ _i : Fin (k+2), c = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    let p0 : E := ∑ i, c • bas i
    have hcoord : ∀ i, bas.coord i p0 = c := by
      intro i
      have h := bas.coord_apply_combination_of_mem (Finset.mem_univ i) (w := fun _ => c) hc1
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hc1] at h
      exact h
    let U : Fin (k+2) → Set E := fun i => {x | bas.coord i (x + p0) < c}
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      isOpen_lt ((bas.coord i).continuous_of_finiteDimensional.comp (continuous_add_right p0))
        continuous_const
    have hUc : ∀ i, Convex ℝ (U i) := fun i =>
      ((convex_Iio c).affine_preimage (bas.coord i)).translate_preimage_left p0
    have hUp : ∀ j i, i ≠ j → bas j - p0 ∈ U i := by
      intro j i hij
      show bas.coord i (bas j - p0 + p0) < c
      rw [sub_add_cancel, bas.coord_apply_ne hij]
      exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hUint : ⋂ i, U i = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      intro x hx
      have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
        (fun i _ => show bas.coord i (x + p0) < c from Set.mem_iInter.mp hx i)
      rw [bas.sum_coord_apply_eq_one, hc1] at h
      exact lt_irrefl _ h
    have hUun : (⋃ i, U i) = ({0}ᶜ : Set E) := by
      ext x
      constructor
      · intro hx h0
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rw [Set.mem_singleton_iff] at h0
        change bas.coord i (x + p0) < c at hi
        rw [h0, zero_add, hcoord] at hi
        exact lt_irrefl _ hi
      · intro hx
        by_contra h
        have hle : ∀ i ∈ Finset.univ, c ≤ bas.coord i (x + p0) := fun i _ =>
          not_lt.mp fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
        have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
          (by rw [hc1, bas.sum_coord_apply_eq_one])
        refine hx ?_
        have h1 : x + p0 = p0 := by
          conv_lhs => rw [← bas.linear_combination_coord_eq_self (x + p0)]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← heq i hi]
        exact Set.mem_singleton_iff.mpr (add_left_eq_self.mp h1)
    have hA := cover_acyclic R k U (fun j => bas j - p0) hUo hUc hUp hUint
    rw [hUun] at hA
    have hy0 : bas 0 - p0 ∈ ({0}ᶜ : Set E) :=
      hUun ▸ Set.mem_iUnion.mpr ⟨1, hUp 0 1 (by simp)⟩
    refine rel_subsingleton R _ _ fun d hd => ?_
    cases m with
    | zero =>
      obtain ⟨q, -, hq⟩ := acyclic_zero R hU (c := d - aug R d • ptChain R (bas 0 - p0))
        (huniv _ _) (by rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self])
      refine ⟨q, aug R d • ptChain R (bas 0 - p0),
        Submodule.smul_mem _ _ (ptChain_mem R hy0), ?_⟩
      rw [hq, sub_add_cancel]
    | succ m' =>
      change bd R m' d ∈ InSet R ({0}ᶜ : Set E) m' at hd
      obtain ⟨t, ht, hu⟩ := hA m' (by omega) _ hd (isRed_bd R m' d)
      obtain ⟨q, -, hq⟩ := acyclic_succ R hU (c := d - t) (huniv _ _)
        (by rw [map_sub, hu, sub_self])
      exact ⟨q, t, ht, by rw [hq, sub_add_cancel]⟩

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
end
