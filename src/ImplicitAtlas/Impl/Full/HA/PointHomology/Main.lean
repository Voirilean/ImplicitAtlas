import ImplicitAtlas.Impl.Full.HA.PointHomology.Cone

/-! # An affine simplex generates the top local homology (Pardon, Definition 4.1.1)

The punctured space is covered by the `n+1` open half-spaces "the `i`-th barycentric
coordinate is smaller than that of the origin".  For a family of open convex sets whose
total intersection is empty, together with points `p j` lying in all members except the
`j`-th, the boundary of the affine simplex `p` generates the reduced homology of degree
`n-1` of the union; this is proved by induction on `n` using Mayer--Vietoris
(through small simplices) and the cone operator on star-shaped sets.
-/
open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
namespace ImplicitAtlas.Full.HA.PointHomology

open ImplicitAtlas.Full.HA.SmallChains

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Reduced cycles -/

/-- Cycles of the augmented chain complex. -/
def IsRed : (m : ℕ) → singularChain R E m → Prop
  | 0, c => aug R c = 0
  | k+1, c => bd R k c = 0

theorem isRed_bd (m : ℕ) (t : singularChain R E (m+1)) : IsRed R m (bd R m t) := by
  cases m with
  | zero => exact aug_bd R t
  | succ k => exact bd_bd R k t

theorem acyclic_red {p : E} {Y : Set E} (hY : StarConvex ℝ p Y) (m : ℕ)
    (c : singularChain R E m) (hc : c ∈ InSet R Y m) (h : IsRed R m c) :
    ∃ t ∈ InSet R Y (m+1), bd R m t = c := by
  cases m with
  | zero => exact acyclic_zero R hY hc h
  | succ k => exact acyclic_succ R hY hc h

/-- `z` generates the reduced homology of `Y` in degree `m`, freely over `R`. -/
def Gen (Y : Set E) (m : ℕ) (z : singularChain R E m) : Prop :=
  (z ∈ InSet R Y m ∧ IsRed R m z) ∧
  (∀ y ∈ InSet R Y m, IsRed R m y →
    ∃ r : R, ∃ t ∈ InSet R Y (m+1), y = r • z + bd R m t) ∧
  (∀ r : R, ∀ t ∈ InSet R Y (m+1), r • z = bd R m t → r = 0)

/-! ## Small simplices for two open sets -/

theorem push_eq_mapDomain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : ℕ)
    (f : C(X,Y)) (w : singularChain R X q) :
    (show C(Pt q, Y) →₀ R from push R q f w) =
      Finsupp.mapDomain (fun σ : C(Pt q, X) => f.comp σ) (show C(Pt q, X) →₀ R from w) := by
  refine chain_induction R q (P := fun w => (show C(Pt q, Y) →₀ R from push R q f w) =
    Finsupp.mapDomain (fun σ : C(Pt q, X) => f.comp σ) (show C(Pt q, X) →₀ R from w))
    ?_ ?_ ?_ w
  · simp only [map_zero]
    exact (Finsupp.mapDomain_zero).symm
  · intro x y hx hy
    rw [map_add]
    exact (congrArg₂ (fun a b : C(Pt q, Y) →₀ R => a + b) hx hy).trans
      (Finsupp.mapDomain_add (f := fun σ : C(Pt q, X) => f.comp σ)
        (v₁ := (show C(Pt q, X) →₀ R from x)) (v₂ := (show C(Pt q, X) →₀ R from y))).symm
  · intro σ a
    rw [push_single]
    exact (Finsupp.mapDomain_single (f := fun σ : C(Pt q, X) => f.comp σ)).symm

/-- The inclusion of a subspace. -/
abbrev incl (Y : Set E) : C(↥Y, E) := ⟨Subtype.val, continuous_subtype_val⟩

theorem push_incl_mem (Y : Set E) (q : ℕ) (w : singularChain R ↥Y q) :
    push R q (incl Y) w ∈ InSet R Y q := by
  refine chain_induction R q (P := fun w => push R q (incl Y) w ∈ InSet R Y q) ?_ ?_ ?_ w
  · simp only [map_zero, zero_mem]
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro σ a
    rw [push_single]
    refine single_mem R _ ?_ a
    rintro x ⟨u, rfl⟩
    exact (σ u).2

theorem InSet_le_range (Y : Set E) (q : ℕ) :
    InSet R Y q ≤ LinearMap.range (push R q (incl Y)) := by
  refine InSet_le R (fun σ hσ => ?_)
  let σ' : C(Pt q, ↥Y) := ⟨fun u => ⟨σ u, hσ ⟨u, rfl⟩⟩, σ.continuous.subtype_mk _⟩
  refine ⟨single R σ' 1, ?_⟩
  rw [push_single]
  rfl

theorem small_decomp {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) {q : ℕ}
    {c : singularChain R E (q+1)} (hc : c ∈ InSet R (A ∪ B) (q+1))
    (hbd : bd R q c ∈ Small R A B q) :
    ∃ a ∈ InSet R A (q+1), ∃ b ∈ InSet R B (q+1), ∃ w ∈ InSet R (A ∪ B) (q+2),
      c = a + b + bd R (q+1) w := by
  obtain ⟨c', hc'⟩ := InSet_le_range R (A ∪ B) (q+1) hc
  let ι : C(↥(A ∪ B), E) := incl (A ∪ B)
  let U : Bool → Set ↥(A ∪ B) := fun k => cond k (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
  have hU : ∀ k, IsOpen (U k) := by
    intro k
    cases k
    · exact hB.preimage continuous_subtype_val
    · exact hA.preimage continuous_subtype_val
  have hcov : ∀ x : ↥(A ∪ B), ∃ k, x ∈ U k := by
    intro x
    rcases x.2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have key : bd R q c' ∈ Submodule.span R
      {y : singularChain R ↥(A ∪ B) q | ∃ σ : C(stdSimplex q, ↥(A ∪ B)),
        (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} := by
    have h1 : push R q ι (bd R q c') ∈ Small R A B q := by
      rw [← push_bd, hc']
      exact hbd
    have h2 : ∀ σ ∈ (show C(Pt q, ↥(A ∪ B)) →₀ R from bd R q c').support,
        ∃ k, Set.range σ ⊆ U k := by
      intro σ hσ
      have hinj : Function.Injective (fun σ : C(Pt q, ↥(A ∪ B)) => ι.comp σ) := by
        intro f g h
        refine ContinuousMap.ext fun u => Subtype.ext ?_
        exact congrArg (fun k : C(Pt q, E) => k u) h
      have h3 : ι.comp σ ∈
          (show C(Pt q, E) →₀ R from push R q ι (bd R q c')).support := by
        rw [push_eq_mapDomain, Finsupp.mem_support_iff, Finsupp.mapDomain_apply hinj]
        exact Finsupp.mem_support_iff.mp hσ
      have h4 := (Finsupp.mem_supported (M := R) R
        (show C(Pt q, E) →₀ R from push R q ι (bd R q c'))).mp h1 h3
      rcases h4 with h4 | h4
      · exact ⟨true, fun x ⟨u, hu⟩ => hu ▸ h4 ⟨u, rfl⟩⟩
      · exact ⟨false, fun x ⟨u, hu⟩ => hu ▸ h4 ⟨u, rfl⟩⟩
    have h5 := Finsupp.sum_single (show C(Pt q, ↥(A ∪ B)) →₀ R from bd R q c')
    change bd R q c' ∈ (Submodule.span R
      {y : C(Pt q, ↥(A ∪ B)) →₀ R | ∃ σ : C(Pt q, ↥(A ∪ B)),
        (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} :
        Submodule R (C(Pt q, ↥(A ∪ B)) →₀ R))
    have h6 : (show C(Pt q, ↥(A ∪ B)) →₀ R from bd R q c').sum Finsupp.single ∈ (Submodule.span R
        {y : C(Pt q, ↥(A ∪ B)) →₀ R | ∃ σ : C(Pt q, ↥(A ∪ B)),
          (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} :
          Submodule R (C(Pt q, ↥(A ∪ B)) →₀ R)) := by
      refine Submodule.sum_mem _ fun σ hσ => ?_
      have e : ∀ a : R, Finsupp.single σ a = a • Finsupp.single σ (1 : R) := fun a => by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, h2 σ hσ, rfl⟩)
    rwa [h5] at h6
  obtain ⟨s, hs, b, hb⟩ :=
    smallSimplices_boundary R ↥(A ∪ B) Bool U hU hcov q c' key
  have hsm : push R (q+1) ι s ∈ Small R A B (q+1) := by
    have : Submodule.span R
        {y : singularChain R ↥(A ∪ B) (q+1) | ∃ σ : C(stdSimplex (q+1), ↥(A ∪ B)),
          (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} ≤
        (Small R A B (q+1)).comap (push R (q+1) ι) := by
      rw [Submodule.span_le]
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      change push R (q+1) ι (single R σ 1) ∈ Small R A B (q+1)
      rw [push_single]
      cases k
      · refine mem_Small_right R (single_mem R _ ?_ 1)
        rintro x ⟨u, rfl⟩
        exact hk ⟨u, rfl⟩
      · refine mem_Small_left R (single_mem R _ ?_ 1)
        rintro x ⟨u, rfl⟩
        exact hk ⟨u, rfl⟩
    exact this hs
  obtain ⟨a, ha, b', hb', hab⟩ := split_small R hsm
  refine ⟨a, ha, b', hb', push R (q+2) ι b, push_incl_mem R _ _ b, ?_⟩
  have hb2 : c' = s + bd R (q+1) b := hb
  rw [push_bd, hab, ← map_add, ← hb2, hc']

/-! ## Points and paths -/

theorem subsingleton_pt0 : Subsingleton (Pt 0) := by
  refine ⟨fun u v => Subtype.ext (funext fun (i : Fin 1) => ?_)⟩
  have hu : ∑ j : Fin 1, u.val j = 1 := u.property
  have hv : ∑ j : Fin 1, v.val j = 1 := v.property
  rw [Fin.sum_univ_one] at hu hv
  rw [Fin.fin_one_eq_zero i, hu, hv]

theorem preconnected_pt1 : PreconnectedSpace (Pt 1) := by
  haveI := subsingleton_pt0
  haveI : PreconnectedSpace (Pt 0) := ⟨Set.subsingleton_univ.isPreconnected⟩
  haveI : PreconnectedSpace (Set.Icc (0 : ℝ≥0) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact (joinPt_surjective 0).denseRange.preconnectedSpace (continuous_joinPt 0)

theorem InSet_empty {q : ℕ} {c : singularChain R E q} (hc : c ∈ InSet R (∅ : Set E) q) :
    c = 0 := by
  have h : InSet R (∅ : Set E) q ≤ ⊥ := by
    refine InSet_le R (fun σ hσ => ?_)
    exact absurd (hσ ⟨vertexPt 0, rfl⟩) (Set.not_mem_empty _)
  exact (Submodule.mem_bot R).mp (h hc)

/-- The `0`-chain of a point. -/
def ptChain (x : E) : singularChain R E 0 := single R (ContinuousMap.const (Pt 0) x) 1

theorem ptChain_mem {Y : Set E} {x : E} (hx : x ∈ Y) : ptChain R x ∈ InSet R Y 0 := by
  refine single_mem R _ ?_ 1
  rintro y ⟨u, rfl⟩
  exact hx

theorem aug_ptChain (x : E) : aug R (ptChain R x) = 1 := aug_single R _ _

/-! ## The induction -/

theorem gen_base (U : Fin 2 → Set E) (p : Fin 2 → E) (hU : ∀ i, IsOpen (U i))
    (hC : ∀ i, Convex ℝ (U i)) (hp : ∀ j i, i ≠ j → p j ∈ U i) (hint : ⋂ i, U i = ∅) :
    Gen R (⋃ i, U i) 0 (bd R 0 (single R (affE p) 1)) := by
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
  have hz : bd R 0 (single R (affE p) 1) = ptChain R (p 1) - ptChain R (p 0) := by
    rw [bd_single, Fin.sum_univ_two, affE_comp_coface, affE_comp_coface, affE_zero, affE_zero]
    have e0 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
    have e1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      e0, e1, ← sub_eq_add_neg]
    rfl
  have h01 : p 1 ∈ U 0 ∪ U 1 := Or.inl hp1
  have h00 : p 0 ∈ U 0 ∪ U 1 := Or.inr hp0
  rw [hX, hz]
  refine ⟨⟨sub_mem (ptChain_mem R h01) (ptChain_mem R h00), ?_⟩, ?_, ?_⟩
  · show aug R _ = 0
    rw [map_sub, aug_ptChain, aug_ptChain, sub_self]
  · intro y hy hyred
    have hsmall : y ∈ Small R (U 0) (U 1) 0 := by
      have h : InSet R (U 0 ∪ U 1) 0 ≤ Small R (U 0) (U 1) 0 := by
        refine InSet_le R (fun σ hσ => ?_)
        haveI := subsingleton_pt0
        have hconst : ∀ Y : Set E, σ (vertexPt 0) ∈ Y → Set.range σ ⊆ Y := by
          rintro Y h x ⟨u, rfl⟩
          rwa [Subsingleton.elim u (vertexPt 0)]
        rcases hσ ⟨vertexPt 0, rfl⟩ with h | h
        · exact mem_Small_left R (single_mem R _ (hconst _ h) 1)
        · exact mem_Small_right R (single_mem R _ (hconst _ h) 1)
      exact h hy
    obtain ⟨y0, hy0, y1, hy1, hy01⟩ := split_small R hsmall
    have hsum : aug R y0 + aug R y1 = 0 := by
      rw [← map_add, hy01]
      exact hyred
    obtain ⟨t0, ht0, e0⟩ := acyclic_zero R ((hC 0).starConvex hp1)
      (c := y0 - aug R y0 • ptChain R (p 1))
      (sub_mem hy0 (Submodule.smul_mem _ _ (ptChain_mem R hp1)))
      (by rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self])
    obtain ⟨t1, ht1, e1⟩ := acyclic_zero R ((hC 1).starConvex hp0)
      (c := y1 - aug R y1 • ptChain R (p 0))
      (sub_mem hy1 (Submodule.smul_mem _ _ (ptChain_mem R hp0)))
      (by rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self])
    refine ⟨aug R y0, t0 + t1, add_mem (InSet_mono R Set.subset_union_left ht0)
      (InSet_mono R Set.subset_union_right ht1), ?_⟩
    rw [map_add, e0, e1, ← hy01, eq_neg_of_add_eq_zero_right hsum, neg_smul, smul_sub]
    abel
  · intro r t ht h
    have hsmall : t ∈ Small R (U 0) (U 1) 1 := by
      have h' : InSet R (U 0 ∪ U 1) 1 ≤ Small R (U 0) (U 1) 1 := by
        refine InSet_le R (fun σ hσ => ?_)
        haveI := preconnected_pt1
        have hd : Disjoint (U 0) (U 1) := Set.disjoint_iff_inter_eq_empty.mpr hdis
        rcases (isPreconnected_range σ.continuous).subset_or_subset (hU 0) (hU 1) hd hσ with h | h
        · exact mem_Small_left R (single_mem R _ h 1)
        · exact mem_Small_right R (single_mem R _ h 1)
      exact h' ht
    obtain ⟨t0, ht0, t1, ht1, ht01⟩ := split_small R hsmall
    have e : r • ptChain R (p 1) - bd R 0 t0 = r • ptChain R (p 0) + bd R 0 t1 := by
      rw [← ht01, map_add, smul_sub] at h
      rw [sub_eq_iff_eq_add] at h ⊢
      rw [h]
      abel
    have m0 : r • ptChain R (p 1) - bd R 0 t0 ∈ InSet R (U 0) 0 :=
      sub_mem (Submodule.smul_mem _ _ (ptChain_mem R hp1)) (bd_mem R ht0)
    have m1 : r • ptChain R (p 1) - bd R 0 t0 ∈ InSet R (U 1) 0 := by
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (ptChain_mem R hp0)) (bd_mem R ht1)
    have m := InSet_inter R m0 m1
    rw [hdis] at m
    have h0 := congrArg (aug R) (InSet_empty R m)
    rwa [map_sub, map_smul, aug_ptChain, aug_bd, map_zero, sub_zero, smul_eq_mul, mul_one] at h0

theorem gen_cover : ∀ (k : ℕ) (U : Fin (k+2) → Set E) (p : Fin (k+2) → E),
    (∀ i, IsOpen (U i)) → (∀ i, Convex ℝ (U i)) → (∀ j i, i ≠ j → p j ∈ U i) →
    (⋂ i, U i = ∅) → Gen R (⋃ i, U i) k (bd R k (single R (affE p) 1)) := by
  intro k
  induction k with
  | zero => exact fun U p hU hC hp hint => gen_base R U p hU hC hp hint
  | succ k ih =>
    intro U p hU hC hp hint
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
    have IH := ih V p' (fun i => (hU _).inter (hU _)) (fun i => (hC _).inter (hC _))
      (fun j i hij => ⟨hp _ _ (fun h => hij (Fin.castSucc_injective _ h)),
        hp _ _ (hne j).symm⟩) hVint
    rw [hVX] at IH
    obtain ⟨-, IHs, IHi⟩ := IH
    have hA : IsOpen A := hU l
    have hB : IsOpen B := isOpen_iUnion fun i => hU _
    have hAs : StarConvex ℝ (p 0) A :=
      (hC l).starConvex (hp 0 l (by
        intro h
        have := congrArg Fin.val h
        simp [l] at this))
    have hBs : StarConvex ℝ (p l) B :=
      starConvex_iUnion fun i => (hC _).starConvex (hp l i.castSucc (hne i))
    let f : singularChain R E (k+1) := single R (affE p') 1
    let rB : singularChain R E (k+1) := ∑ i : Fin (k+2),
      ((-1 : R)^(i : ℕ)) • single R ((affE p).comp (coface (k+1) i.castSucc)) 1
    let ε : R := (-1)^(k+2)
    have hε : ε * ε = 1 := by
      show (-1 : R)^(k+2) * (-1)^(k+2) = 1
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hz : bd R (k+1) (single R (affE p) 1) = ε • f + rB := by
      rw [bd_single]
      refine (Fin.sum_univ_castSucc (n := k+2) _).trans ?_
      refine (add_comm _ _).trans ?_
      congr 1
      show ((-1 : R)^(k+2)) • single R ((affE p).comp (coface (k+1) (Fin.last (k+2)))) 1 = _
      rw [affE_comp_coface]
      have e : (fun j => p ((Fin.last (k+2)).succAbove j)) = p' := by
        funext j
        rw [Fin.succAbove_last]
      rw [e]
    have hfA : f ∈ InSet R A (k+1) := by
      refine single_mem R _ (affE_range_subset _ (hC l) fun j => ?_) 1
      exact hp _ _ (hne j).symm
    have hrB : rB ∈ InSet R B (k+1) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem R _ ?_ 1)
      rw [affE_comp_coface]
      refine (affE_range_subset _ (hC i.castSucc) fun j => ?_).trans
        (Set.subset_iUnion (fun i : Fin (k+2) => U i.castSucc) i)
      exact hp _ _ (Fin.succAbove_ne _ _).symm
    have hrBd : bd R k rB = -(ε • bd R k f) := by
      have h := bd_bd R k (single R (affE p) (1 : R))
      rw [hz, map_add, map_smul] at h
      exact eq_neg_of_add_eq_zero_right h
    have hAX : A ⊆ A ∪ B := Set.subset_union_left
    have hBX : B ⊆ A ∪ B := Set.subset_union_right
    rw [hX]
    refine ⟨⟨?_, bd_bd R k _⟩, ?_, ?_⟩
    · rw [hz]
      exact add_mem (Submodule.smul_mem _ _ (InSet_mono R hAX hfA)) (InSet_mono R hBX hrB)
    · intro y hy hyred
      change bd R k y = 0 at hyred
      obtain ⟨a, ha, b, hb, w, hw, hyeq⟩ := small_decomp R hA hB hy
        (by rw [hyred]; exact zero_mem _)
      have hab : bd R k a = -bd R k b := by
        have h := hyred
        rw [hyeq, map_add, map_add, bd_bd, add_zero] at h
        exact eq_neg_of_add_eq_zero_left h
      have huAB : bd R k a ∈ InSet R (A ∩ B) k :=
        InSet_inter R (bd_mem R ha) (by rw [hab]; exact neg_mem (bd_mem R hb))
      obtain ⟨r, t, ht, hu⟩ := IHs _ huAB (isRed_bd R k a)
      have htA : t ∈ InSet R A (k+1) := InSet_mono R Set.inter_subset_left ht
      have htB : t ∈ InSet R B (k+1) := InSet_mono R Set.inter_subset_right ht
      obtain ⟨q1, hq1, e1⟩ := acyclic_succ R hAs (c := a - r • f - t)
        (sub_mem (sub_mem ha (Submodule.smul_mem _ _ hfA)) htA)
        (by
          rw [map_sub, map_sub, map_smul, hu]
          change r • bd R k f + bd R k t - r • bd R k f - bd R k t = 0
          abel)
      obtain ⟨q2, hq2, e2⟩ := acyclic_succ R hBs (c := b + t - (ε * r) • rB)
        (sub_mem (add_mem hb htB) (Submodule.smul_mem _ _ hrB))
        (by
          have hb' : bd R k b = -(r • bd R k f + bd R k t) := by
            have h : r • bd R k f + bd R k t = -bd R k b := hu.symm.trans hab
            rw [h, neg_neg]
          have hc : ε * r * ε = r := by
            rw [mul_comm ε r, mul_assoc, hε, mul_one]
          rw [map_sub, map_add, map_smul, hrBd, smul_neg, smul_smul, hc, hb']
          abel)
      refine ⟨ε * r, q1 + q2 + w, add_mem (add_mem (InSet_mono R hAX hq1)
        (InSet_mono R hBX hq2)) hw, ?_⟩
      have hc : ε * r * ε = r := by
        rw [mul_comm ε r, mul_assoc, hε, mul_one]
      rw [hz, smul_add, smul_smul, hc, map_add, map_add, e1, e2, hyeq]
      abel
    · intro r c hc h
      have hsm : bd R (k+1) c ∈ Small R A B (k+1) := by
        rw [← h, hz]
        exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (mem_Small_left R hfA))
          (mem_Small_right R hrB))
      obtain ⟨a, ha, b, hb, w, hw, hceq⟩ := small_decomp R hA hB hc hsm
      have h' : (r * ε) • f + r • rB = bd R (k+1) a + bd R (k+1) b := by
        rw [hz, hceq, map_add, map_add, bd_bd, add_zero, smul_add, smul_smul] at h
        exact h
      have e : bd R (k+1) a - (r * ε) • f = r • rB - bd R (k+1) b := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (r • rB), h']
      have huA : bd R (k+1) a - (r * ε) • f ∈ InSet R A (k+1) :=
        sub_mem (bd_mem R ha) (Submodule.smul_mem _ _ hfA)
      have huB : bd R (k+1) a - (r * ε) • f ∈ InSet R B (k+1) := by
        rw [e]
        exact sub_mem (Submodule.smul_mem _ _ hrB) (bd_mem R hb)
      have h0 := IHi (r * ε) (-(bd R (k+1) a - (r * ε) • f))
        (neg_mem (InSet_inter R huA huB))
        (by
          rw [map_neg, map_sub, bd_bd, map_smul, zero_sub, neg_neg])
      have := congrArg (· * ε) h0
      simpa only [mul_assoc, hε, mul_one, zero_mul] using this

/-! ## Passage to relative singular homology -/

/-- Chains representing relative cycles of `(E, Y)`. -/
def RelCyc (Y : Set E) : (n : ℕ) → singularChain R E n → Prop
  | 0, _ => True
  | k+1, c => bd R k c ∈ InSet R Y k

theorem proj_eq_zero_iff (Y : Set E) (n : ℕ) (c : singularChain R E n) :
    ((singularPairProj R Y).f n).hom' c = 0 ↔ c ∈ InSet R Y n := by
  have hr : InSet R Y n = LinearMap.range (push R n (incl Y)) := by
    refine le_antisymm (InSet_le_range R Y n) ?_
    rintro x ⟨w, rfl⟩
    exact push_incl_mem R Y n w
  have hk := singularPairProj_ker_eq_range R Y n
  rw [← LinearMap.mem_ker, hk, hr]
  rfl

theorem rel_generator (Y : Set E) (n : ℕ) (s : singularChain R E n) (hs : RelCyc R Y n s)
    (hsurj : ∀ c : singularChain R E n, RelCyc R Y n c →
      ∃ r : R, ∃ t : singularChain R E (n+1), ∃ a ∈ InSet R Y n, c = r • s + bd R n t + a)
    (hinj : ∀ (r : R) (t : singularChain R E (n+1)), ∀ a ∈ InSet R Y n,
      r • s = bd R n t + a → r = 0) :
    ∃ z : (singularPair R Y).cycles n,
      (singularPair R Y).iCycles n z = ((singularPairProj R Y).f n).hom' s ∧
      Function.Bijective (fun r : R => r • (singularPair R Y).homologyπ n z) := by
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
  let x : K.X n := P n s
  have hx : (K.d n ((ComplexShape.down ℕ).next n)).hom' x = 0 := (hcyc s).mpr hs
  let g : ModuleCat.of R R ⟶ K.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X n) x)
  have hg : g ≫ K.d n ((ComplexShape.down ℕ).next n) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change (K.d n ((ComplexShape.down ℕ).next n)).hom' (r • x) = 0
    rw [map_smul, hx, smul_zero]
  let z : K.cycles n := (K.liftCycles g _ rfl hg).hom' 1
  have hz : (K.iCycles n).hom' z = x := by
    have h := ConcreteCategory.congr_hom (K.liftCycles_i g _ rfl hg) (1 : R)
    change (K.iCycles n).hom' z = (1 : R) • x at h
    rwa [one_smul] at h
  refine ⟨z, hz, ?_⟩
  have hHsurj : Function.Surjective (K.homologyπ n).hom' :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hinjI : Function.Injective (K.iCycles n).hom' :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hto : ∀ b : K.X (n+1), (K.iCycles n).hom' ((K.toCycles (n+1) n).hom' b) =
      (K.d (n+1) n).hom' b := fun b =>
    ConcreteCategory.congr_hom (K.toCycles_i (n+1) n) b
  have hzero : ∀ b : K.X (n+1), (K.homologyπ n).hom' ((K.toCycles (n+1) n).hom' b) = 0 :=
    fun b => ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n+1) n) b
  have hexact : ∀ z' : K.cycles n, (K.homologyπ n).hom' z' = 0 →
      ∃ b : K.X (n+1), (K.toCycles (n+1) n).hom' b = z' := by
    intro z' hz'
    let S := ShortComplex.mk (K.toCycles (n+1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ (n+1) n)
    have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
      (K.homologyIsCokernel (n+1) n (by simp))
    exact (ShortComplex.moduleCat_exact_iff S).mp hS z' hz'
  constructor
  · intro r r' h
    change r • (K.homologyπ n).hom' z = r' • (K.homologyπ n).hom' z at h
    have h0 : (K.homologyπ n).hom' ((r - r') • z) = 0 := by
      rw [map_smul, sub_smul, h, sub_self]
    obtain ⟨b, hb⟩ := hexact _ h0
    obtain ⟨t, rfl⟩ := hPsurj (n+1) b
    have h1 := congrArg (K.iCycles n).hom' hb
    rw [hto, hPd, map_smul, hz] at h1
    have h2 : P n ((r - r') • s - bd R n t) = 0 := by
      rw [map_sub, map_smul, h1]
      exact sub_self _
    have h3 := (proj_eq_zero_iff R Y n _).mp h2
    exact sub_eq_zero.mp (hinj (r - r') t _ h3 (by abel))
  · intro h
    obtain ⟨z', rfl⟩ := hHsurj h
    obtain ⟨c, hc⟩ := hPsurj n ((K.iCycles n).hom' z')
    have hcy : RelCyc R Y n c := by
      refine (hcyc c).mp ?_
      rw [hc]
      exact ConcreteCategory.congr_hom (K.iCycles_d n ((ComplexShape.down ℕ).next n)) z'
    obtain ⟨r, t, a, ha, he⟩ := hsurj c hcy
    refine ⟨r, ?_⟩
    have h1 : z' - r • z = (K.toCycles (n+1) n).hom' (P (n+1) t) := by
      apply hinjI
      rw [map_sub, map_smul, hto, hPd, hz, ← hc, he, map_add, map_add, map_smul,
        (proj_eq_zero_iff R Y n a).mpr ha, add_zero]
      change r • P n s + P n (bd R n t) - r • P n s = P n (bd R n t)
      abel
    have h2 := congrArg (K.homologyπ n).hom' h1
    rw [map_sub, map_smul, hzero, sub_eq_zero] at h2
    exact h2.symm

end ImplicitAtlas.Full.HA.PointHomology

namespace ImplicitAtlas.Full.HA

open PointHomology ImplicitAtlas.Full.HA.SmallChains

set_option maxHeartbeats 4200000 in
/-- Pardon, Definition 4.1.1: an affine simplex containing the origin in its interior
is a free generator of the top local homology. -/
theorem affineSimplex_generates :
  ∀ (R : Type) [CommRing R] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (_ : Module.finrank ℝ E = n)
    (v : Fin (n+1) → E) (_ : AffineIndependent ℝ v)
    (σ : C(stdSimplex n, E)) (_ : ∀ u : stdSimplex n, σ u = ∑ i, ((u.val i : NNReal) : ℝ) • v i)
    (w : stdSimplex n) (_ : ∀ i, w.val i ≠ 0) (_ : σ w = 0),
    ∃ z : (singularPair R ({0}ᶜ : Set E)).cycles n,
      (singularPair R ({0}ᶜ : Set E)).iCycles n z =
        ((singularPairProj R ({0}ᶜ : Set E)).f n).hom' (Finsupp.single σ (1 : R)) ∧
      Function.Bijective (fun r : R => r • (singularPair R ({0}ᶜ : Set E)).homologyπ n z) := by
  intro R _ E _ _ _ n hn v hv σ hσ w hw hσw
  have hσ' : σ = (affE v : C(Pt n, E)) := ContinuousMap.ext fun u => hσ u
  subst hσ'
  cases n with
  | zero =>
    haveI : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hY : ({0}ᶜ : Set E) = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      exact fun x hx => hx (Subsingleton.elim x 0)
    refine rel_generator R ({0}ᶜ) 0 (single R (affE v) 1) trivial ?_ ?_
    · intro c _
      refine ⟨aug R c, 0, 0, zero_mem _, ?_⟩
      rw [map_zero, add_zero, add_zero]
      refine chain_induction R 0 (P := fun c => c = aug R c • single R (affE v) 1) ?_ ?_ ?_ c
      · show (0 : singularChain R E 0) = aug R 0 • single R (affE v) 1
        rw [map_zero, zero_smul]
      · intro x y hx hy
        change x + y = aug R (x + y) • single R (affE v) 1
        rw [map_add, add_smul, ← hx, ← hy]
      · intro τ a
        have : Subsingleton (C(Pt 0, E)) :=
          ⟨fun f g => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
        rw [aug_single, Subsingleton.elim τ (affE v)]
        exact single_eq_smul R _ a
    · intro r t a ha h
      rw [hY] at ha
      rw [InSet_empty R ha, add_zero] at h
      have h0 := congrArg (aug R) h
      rwa [map_smul, aug_single, aug_bd, smul_eq_mul, mul_one] at h0
  | succ k =>
    have hspan : affineSpan ℝ (Set.range v) = ⊤ :=
      hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, hn])
    let bas : AffineBasis (Fin (k+2)) ℝ E := ⟨v, hv, hspan⟩
    let c : Fin (k+2) → ℝ := fun i => ((w.val i : NNReal) : ℝ)
    have hc1 : ∑ i, c i = 1 := by
      have h : ∑ i : Fin (k+2), w.val i = 1 := w.property
      show ∑ i : Fin (k+2), ((w.val i : NNReal) : ℝ) = 1
      rw [← NNReal.coe_sum, h, NNReal.coe_one]
    have hc0 : ∀ i, 0 < c i := fun i =>
      NNReal.coe_pos.mpr (lt_of_le_of_ne (zero_le _) (hw i).symm)
    have hcomb : ∑ i, c i • v i = 0 := hσw
    have hcoord : ∀ i, bas.coord i 0 = c i := by
      intro i
      have h := bas.coord_apply_combination_of_mem (Finset.mem_univ i) (w := c) hc1
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hc1] at h
      change bas.coord i (∑ i, c i • v i) = c i at h
      rwa [hcomb] at h
    let U : Fin (k+2) → Set E := fun i => {x | bas.coord i x < c i}
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      isOpen_lt (bas.coord i).continuous_of_finiteDimensional continuous_const
    have hUc : ∀ i, Convex ℝ (U i) := fun i => (convex_Iio (c i)).affine_preimage (bas.coord i)
    have hUp : ∀ j i, i ≠ j → v j ∈ U i := by
      intro j i hij
      show bas.coord i (v j) < c i
      have h : bas.coord i (v j) = 0 := bas.coord_apply_ne hij
      rw [h]
      exact hc0 i
    have hUint : ⋂ i, U i = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      intro x hx
      have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
        (fun i _ => show bas.coord i x < c i from Set.mem_iInter.mp hx i)
      rw [bas.sum_coord_apply_eq_one, hc1] at h
      exact lt_irrefl _ h
    have hUun : (⋃ i, U i) = ({0}ᶜ : Set E) := by
      ext x
      constructor
      · intro hx h0
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rw [Set.mem_singleton_iff] at h0
        change bas.coord i x < c i at hi
        rw [h0, hcoord] at hi
        exact lt_irrefl _ hi
      · intro hx
        by_contra h
        have hle : ∀ i ∈ Finset.univ, c i ≤ bas.coord i x := fun i _ =>
          not_lt.mp fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
        have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
          (by rw [hc1, bas.sum_coord_apply_eq_one])
        refine hx ?_
        rw [Set.mem_singleton_iff, ← bas.linear_combination_coord_eq_self x, ← hcomb]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← heq i hi]
        rfl
    have G := gen_cover R k U v hUo hUc hUp hUint
    rw [hUun] at G
    obtain ⟨⟨hzm, -⟩, Gs, Gi⟩ := G
    refine rel_generator R ({0}ᶜ) (k+1) (single R (affE v) 1) hzm ?_ ?_
    · intro d hd
      obtain ⟨r, t, ht, hu⟩ := Gs (bd R k d) hd (isRed_bd R k d)
      have huniv : ∀ m (e : singularChain R E m), e ∈ InSet R (Set.univ : Set E) m := by
        intro m e
        rw [mem_InSet]
        exact fun _ _ => Set.subset_univ _
      obtain ⟨q, -, hq⟩ := acyclic_succ R (p := (0 : E)) (convex_univ.starConvex trivial)
        (c := d - r • single R (affE v) 1 - t) (huniv _ _)
        (by
          rw [map_sub, map_sub, map_smul, hu]
          abel)
      refine ⟨r, q, t, ht, ?_⟩
      rw [hq]
      abel
    · intro r t a ha h
      refine Gi r a ha ?_
      have h' := congrArg (bd R k) h
      rwa [map_smul, map_add, bd_bd, zero_add] at h'

end ImplicitAtlas.Full.HA
end
