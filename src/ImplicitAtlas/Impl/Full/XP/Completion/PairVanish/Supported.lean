import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Homotopy
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

/-! # Supported singular chains of an arbitrary space

Mayer--Vietoris for open subsets through small simplices (Hatcher, Proposition 2.21), the
splitting over disjoint open sets, compact supports and retracts. -/
open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open scoped NNReal
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.PairVanish

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem supp_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) : supp R A n ≤ supp R B n :=
  Finsupp.supported_mono (fun _ hσ => Set.Subset.trans hσ h)

theorem mem_supp_inter' {A B : Set X} {n : ℕ} {c : singularChain R X n} (ha : c ∈ supp R A n)
    (hb : c ∈ supp R B n) : c ∈ supp R (A ∩ B) n := by
  have e : supp R (A ∩ B) n = supp R A n ⊓ supp R B n := by
    unfold supp
    rw [← Finsupp.supported_inter]
    congr 1
    ext σ
    exact Set.subset_inter_iff
  rw [e]
  exact Submodule.mem_inf.mpr ⟨ha, hb⟩

theorem supp_univ (n : ℕ) (c : singularChain R X n) : c ∈ supp R (Set.univ : Set X) n :=
  (Finsupp.mem_supported R (c : C(Pt n, X) →₀ R)).mpr fun _ _ => Set.subset_univ _

theorem push_supp (f : C(X, Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) (n : ℕ)
    {c : singularChain R X n} (hc : c ∈ supp R A n) : push R n f c ∈ supp R B n := by
  have : supp R A n ≤ (supp R B n).comap (push R n f) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    change push R n f (single R σ 1) ∈ supp R B n
    rw [push_single]
    refine single_mem_supp R ?_ 1
    rintro y ⟨u, rfl⟩
    exact h (hσ ⟨u, rfl⟩)
  exact this hc

theorem push_id' (n : ℕ) (c : singularChain R X n) : push R n (ContinuousMap.id X) c = c := by
  refine chain_induction R n (P := fun c => push R n (ContinuousMap.id X) c = c) ?_ ?_ ?_ c
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro σ a
    rw [push_single, ContinuousMap.id_comp]

theorem push_inj (f : C(X, Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (push R n f) := by
  intro a b h
  have inj : Function.Injective (fun σ : C(Pt n, X) => f.comp σ) := fun σ τ e =>
    ContinuousMap.ext fun t => hf (DFunLike.congr_fun e t)
  have h' : (show C(Pt n, Y) →₀ R from push R n f a) =
      (show C(Pt n, Y) →₀ R from push R n f b) := h
  rw [push_eq_mapDomain, push_eq_mapDomain] at h'
  exact Finsupp.mapDomain_injective inj h'

/-- Every cycle of positive degree bounds. -/
def AcyS (X : Type) [TopologicalSpace X] (j : ℕ) : Prop :=
  ∀ z : singularChain R X (j+1), bd R j z = 0 → ∃ t : singularChain R X (j+2), bd R (j+1) t = z

/-- Every cycle of degree `j+1` supported in `A` bounds in `A`. -/
def Acy (A : Set X) (j : ℕ) : Prop :=
  ∀ z ∈ supp R A (j+1), bd R j z = 0 → ∃ t ∈ supp R A (j+2), bd R (j+1) t = z

theorem acy_iff (A : Set X) (j : ℕ) : Acy R A j ↔ AcyS R ↥A j := by
  constructor
  · intro h z hz
    obtain ⟨t, ht, e⟩ := h _ (push_mem_supp R A (j+1) z) (by rw [push_bd, hz, map_zero])
    obtain ⟨t', rfl⟩ := supp_le_range R A (j+2) ht
    refine ⟨t', push_inj R (incl A) Subtype.val_injective (j+1) ?_⟩
    rw [← push_bd]
    exact e
  · intro h z hz hb
    obtain ⟨z', rfl⟩ := supp_le_range R A (j+1) hz
    obtain ⟨t, ht⟩ := h z' (push_inj R (incl A) Subtype.val_injective j
      (by rw [map_zero, ← push_bd]; exact hb))
    exact ⟨push R (j+2) (incl A) t, push_mem_supp R A (j+2) t, by rw [push_bd, ht]⟩

theorem acy_retract (j : ℕ) (h : AcyS R Y j) (f : C(X, Y)) (g : C(Y, X))
    (e : g.comp f = ContinuousMap.id X) : AcyS R X j := by
  intro z hz
  obtain ⟨t, ht⟩ := h (push R (j+1) f z) (by rw [push_bd, hz, map_zero])
  refine ⟨push R (j+2) g t, ?_⟩
  rw [push_bd, ht, ← push_comp, e, push_id']

theorem acy_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {A : Set E}
    (hA : StarConvex ℝ p A) (j : ℕ) : Acy R A j :=
  fun _ hz hb => acyclic_succ R hA hz hb

theorem small_split {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {q : ℕ}
    {c : singularChain R X (q+1)} (hc : c ∈ supp R (A ∪ B) (q+1))
    (hbd : bd R q c ∈ supp R A q ⊔ supp R B q) :
    ∃ a ∈ supp R A (q+1), ∃ b ∈ supp R B (q+1), ∃ w ∈ supp R (A ∪ B) (q+2),
      c = a + b + bd R (q+1) w := by
  obtain ⟨c', hc'⟩ := supp_le_range R (A ∪ B) (q+1) hc
  let ι : C(↥(A ∪ B), X) := incl (A ∪ B)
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
    have h1 : push R q ι (bd R q c') ∈ (Finsupp.supported R R
        ({σ : C(Pt q, X) | Set.range σ ⊆ A} ∪ {σ : C(Pt q, X) | Set.range σ ⊆ B}) :
          Submodule R (C(Pt q, X) →₀ R)) := by
      rw [Finsupp.supported_union, ← push_bd, hc']
      exact hbd
    have h2 : ∀ σ ∈ (show C(Pt q, ↥(A ∪ B)) →₀ R from bd R q c').support,
        ∃ k, Set.range σ ⊆ U k := by
      intro σ hσ
      have hinj : Function.Injective (fun σ : C(Pt q, ↥(A ∪ B)) => ι.comp σ) := by
        intro f g h
        refine ContinuousMap.ext fun u => Subtype.ext ?_
        exact congrArg (fun k : C(Pt q, X) => k u) h
      have h3 : ι.comp σ ∈
          (show C(Pt q, X) →₀ R from push R q ι (bd R q c')).support := by
        rw [push_eq_mapDomain, Finsupp.mem_support_iff, Finsupp.mapDomain_apply hinj]
        exact Finsupp.mem_support_iff.mp hσ
      have h4 := (Finsupp.mem_supported (M := R) R
        (show C(Pt q, X) →₀ R from push R q ι (bd R q c'))).mp h1 h3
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
  have hsm : push R (q+1) ι s ∈ supp R A (q+1) ⊔ supp R B (q+1) := by
    have : Submodule.span R
        {y : singularChain R ↥(A ∪ B) (q+1) | ∃ σ : C(stdSimplex (q+1), ↥(A ∪ B)),
          (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} ≤
        (supp R A (q+1) ⊔ supp R B (q+1)).comap (push R (q+1) ι) := by
      rw [Submodule.span_le]
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      change push R (q+1) ι (single R σ 1) ∈ supp R A (q+1) ⊔ supp R B (q+1)
      rw [push_single]
      cases k
      · refine Submodule.mem_sup_right (single_mem_supp R ?_ 1)
        rintro x ⟨u, rfl⟩
        exact hk ⟨u, rfl⟩
      · refine Submodule.mem_sup_left (single_mem_supp R ?_ 1)
        rintro x ⟨u, rfl⟩
        exact hk ⟨u, rfl⟩
    exact this hs
  obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hsm
  refine ⟨a, ha, b', hb', push R (q+2) ι b, push_mem_supp R _ _ b, ?_⟩
  have hb2 : c' = s + bd R (q+1) b := hb
  rw [push_bd, hab, ← map_add, ← hb2, hc']

theorem acy_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (j : ℕ) (a : Acy R A (j+1))
    (b : Acy R B (j+1)) (ab : Acy R (A ∩ B) j) : Acy R (A ∪ B) (j+1) := by
  intro z hz hb
  obtain ⟨x, hx, y, hy, w, hw, he⟩ := small_split R hA hB hz (by rw [hb]; exact zero_mem _)
  have hxy : bd R (j+1) x = -bd R (j+1) y := by
    have h := hb
    rw [he, map_add, map_add, bd_bd, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hAB : bd R (j+1) x ∈ supp R (A ∩ B) (j+1) :=
    mem_supp_inter' R (bd_mem_supp R hx) (by rw [hxy]; exact neg_mem (bd_mem_supp R hy))
  obtain ⟨t, ht, hu⟩ := ab _ hAB (bd_bd R j x)
  obtain ⟨q1, hq1, e1⟩ := a (x - t)
    (sub_mem hx (supp_mono R Set.inter_subset_left _ ht)) (by rw [map_sub, hu, sub_self])
  obtain ⟨q2, hq2, e2⟩ := b (y + t)
    (add_mem hy (supp_mono R Set.inter_subset_right _ ht))
    (by rw [map_add, hu, hxy, add_neg_cancel])
  refine ⟨q1 + q2 + w, add_mem (add_mem (supp_mono R Set.subset_union_left _ hq1)
    (supp_mono R Set.subset_union_right _ hq2)) hw, ?_⟩
  rw [map_add, map_add, e1, e2, he]
  abel

theorem acy_inter {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (j : ℕ)
    (ab : Acy R (A ∪ B) (j+1)) (a : Acy R A j) (b : Acy R B j) : Acy R (A ∩ B) j := by
  intro z hz hb
  obtain ⟨x, hx, ex⟩ := a z (supp_mono R Set.inter_subset_left _ hz) hb
  obtain ⟨y, hy, ey⟩ := b z (supp_mono R Set.inter_subset_right _ hz) hb
  obtain ⟨c, hc, ec⟩ := ab (x - y) (sub_mem (supp_mono R Set.subset_union_left _ hx)
    (supp_mono R Set.subset_union_right _ hy)) (by rw [map_sub, ex, ey, sub_self])
  obtain ⟨cx, hcx, cy, hcy, w, -, he⟩ := small_split R hA hB hc
    (by rw [ec]; exact sub_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy))
  have hsum : x - y = bd R (j+2) cx + bd R (j+2) cy := by
    rw [← ec, he, map_add, map_add, bd_bd, add_zero]
  have heq : x - bd R (j+2) cx = y + bd R (j+2) cy := by
    rw [sub_eq_iff_eq_add] at hsum
    rw [hsum]
    abel
  refine ⟨x - bd R (j+2) cx, mem_supp_inter' R (sub_mem hx (bd_mem_supp R hcx))
    (heq ▸ add_mem hy (bd_mem_supp R hcy)), ?_⟩
  rw [map_sub, ex, bd_bd, sub_zero]

theorem compact_pt : ∀ n : ℕ, CompactSpace (Pt n)
  | 0 => by
      haveI := subsingleton_pt0
      exact Finite.compactSpace
  | n+1 => by
      haveI := compact_pt n
      haveI : CompactSpace (Set.Icc (0 : ℝ≥0) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
      exact ⟨Set.image_univ_of_surjective (joinPt_surjective n) ▸
        isCompact_univ.image (continuous_joinPt n)⟩

theorem preconnected_pt : ∀ n : ℕ, PreconnectedSpace (Pt n)
  | 0 => by
      haveI := subsingleton_pt0
      exact ⟨Set.subsingleton_univ.isPreconnected⟩
  | n+1 => by
      haveI := preconnected_pt n
      haveI : PreconnectedSpace (Set.Icc (0 : ℝ≥0) 1) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      exact (joinPt_surjective n).denseRange.preconnectedSpace (continuous_joinPt n)

theorem supp_disjoint {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (n : ℕ) :
    supp R (A ∪ B) n ≤ supp R A n ⊔ supp R B n := by
  refine supp_le_of_single R _ fun σ hσ => ?_
  haveI := preconnected_pt n
  rcases (isPreconnected_range σ.continuous).subset_or_subset hA hB hd hσ with h | h
  · exact Submodule.mem_sup_left (single_mem_supp R h 1)
  · exact Submodule.mem_sup_right (single_mem_supp R h 1)

theorem acy_disjoint {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (j : ℕ)
    (a : Acy R A j) (b : Acy R B j) : Acy R (A ∪ B) j := by
  intro z hz hb
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (supp_disjoint R hA hB hd _ hz)
  have hxy : bd R j x = -bd R j y := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact hb)
  have h0 : bd R j x = 0 := by
    have h : bd R j x ∈ supp R (A ∩ B) j := mem_supp_inter' R (bd_mem_supp R hx)
      (by rw [hxy]; exact neg_mem (bd_mem_supp R hy))
    rw [hd.inter_eq] at h
    exact supp_empty_eq R j _ h
  have h1 : bd R j y = 0 := by
    rw [h0, eq_comm, neg_eq_zero] at hxy
    exact hxy
  obtain ⟨t1, ht1, e1⟩ := a x hx h0
  obtain ⟨t2, ht2, e2⟩ := b y hy h1
  exact ⟨t1 + t2, add_mem (supp_mono R Set.subset_union_left _ ht1)
    (supp_mono R Set.subset_union_right _ ht2), by rw [map_add, e1, e2]⟩

theorem acy_empty (j : ℕ) : Acy R (∅ : Set X) j := by
  intro z hz _
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero, supp_empty_eq R _ z hz]

theorem compact_support {A : Set X} {n : ℕ} {c : singularChain R X n} (hc : c ∈ supp R A n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ c ∈ supp R K n := by
  haveI := compact_pt n
  refine ⟨⋃ σ ∈ (show C(Pt n, X) →₀ R from c).support, Set.range σ, ?_, ?_, ?_⟩
  · exact (Finset.finite_toSet _).isCompact_biUnion fun σ _ => isCompact_range σ.continuous
  · exact Set.iUnion₂_subset fun σ hσ => (Finsupp.mem_supported R _).mp hc hσ
  · exact (Finsupp.mem_supported R (c : C(Pt n, X) →₀ R)).mpr fun σ hσ =>
      Set.subset_biUnion_of_mem (u := fun σ : C(Pt n, X) => Set.range σ) hσ

end ImplicitAtlas.Impl.Full.XP.Completion.PairVanish
end
