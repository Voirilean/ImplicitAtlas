import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# Excision of closed supports and the short exact sequence of a triple
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.VA.PartialPurity

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

theorem pairMap_proj_apply {Y : Type} [TopologicalSpace Y] (A : Set X) (B : Set Y) (f : C(X, Y))
    (hf : Set.MapsTo f A B) (m : ℕ) (e : ImplicitAtlas.Full.HA.singularChain R X m) :
    (pairMap R A B f hf).f m ((singularPairProj R A).f m e) =
      (singularPairProj R B).f m (push R m f e) :=
  congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f m e)
    (pairMap_proj R A B f hf)

/-- Excision: for `Z` closed and contained in the open set `U`, the inclusion of pairs
`(U, U ∖ Z) → (X, X ∖ Z)` is a homology isomorphism. -/
theorem closedExcision (U Z : Set X) (hU : IsOpen U) (hZ : IsClosed Z) (hZU : Z ⊆ U) (n : ℕ)
    (hf : Set.MapsTo (incl U) (Subtype.val ⁻¹' Zᶜ : Set U) Zᶜ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' Zᶜ : Set U) Zᶜ (incl U) hf) n) := by
  let A : Set X := Zᶜ
  let A' : Set U := Subtype.val ⁻¹' Zᶜ
  change Function.Bijective (HomologicalComplex.homologyMap (pairMap R A' A (incl U) hf) n)
  let 𝒰 : Bool → Set X := fun k => bif k then U else A
  have hopen : ∀ k, IsOpen (𝒰 k) := by
    intro k
    cases k
    · exact hZ.isOpen_compl
    · exact hU
  have hcov : ∀ x : X, ∃ k, x ∈ 𝒰 k := by
    intro x
    by_cases h : x ∈ Z
    · exact ⟨true, hZU h⟩
    · exact ⟨false, h⟩
  let Small (m : ℕ) : Submodule R (ImplicitAtlas.Full.HA.singularChain R X m) :=
    Submodule.span R {y : ImplicitAtlas.Full.HA.singularChain R X m | ∃ σ : C(stdSimplex m, X),
      (∃ k, Set.range σ ⊆ 𝒰 k) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (m : ℕ) (k : Bool) : supp R (𝒰 k) m ≤ Small m :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨k, hσ⟩, rfl⟩
  have hU' (m : ℕ) (e : ImplicitAtlas.Full.HA.singularChain R U m) :
      push R m (incl U) e ∈ Small m :=
    hsmall m true (push_mem_supp R U m e)
  have hdecomp (m : ℕ) (s : ImplicitAtlas.Full.HA.singularChain R X m) (hs : s ∈ Small m) :
      ∃ e : ImplicitAtlas.Full.HA.singularChain R U m, ∃ t ∈ supp R A m,
        s = push R m (incl U) e + t := by
    have hle : Small m ≤ LinearMap.range (push R m (incl U)) ⊔ supp R A m := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      cases k
      · exact Submodule.mem_sup_right (single_mem_supp R hk 1)
      · exact Submodule.mem_sup_left (supp_le_range R U m (single_mem_supp R hk 1))
    obtain ⟨y, ⟨e, rfl⟩, t, ht, h⟩ := Submodule.mem_sup.mp (hle hs)
    exact ⟨e, t, ht, h.symm⟩
  have hφ (m : ℕ) (e : ImplicitAtlas.Full.HA.singularChain R U m) :
      (pairMap R A' A (incl U) hf).f m ((singularPairProj R A').f m e) =
        (singularPairProj R A).f m (push R m (incl U) e) :=
    pairMap_proj_apply R A' A (incl U) hf m e
  apply homology_bijective
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective R A n y
    cases n with
    | zero =>
      have hc : c ∈ Small 0 := by
        refine chain_induction R 0 (P := fun c => c ∈ Small 0) (zero_mem _)
          (fun x y hx hy => add_mem hx hy) (fun σ r => ?_) c
        rw [single_eq_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        obtain ⟨k, hk⟩ := hcov (σ (Classical.choice (show Nonempty (Pt 0) from
          ⟨⟨fun _ => 1, by
            change (∑ _j : Fin 1, (1 : NNReal)) = 1
            simp⟩⟩)))
        refine ⟨σ, ⟨k, ?_⟩, rfl⟩
        rintro x ⟨t, rfl⟩
        rw [point_zero t]
        exact hk
      obtain ⟨e, t, ht, rfl⟩ := hdecomp 0 c hc
      refine ⟨(singularPairProj R A').f 0 e, ?_, 0, ?_⟩
      · have h0 : (singularPair R A').d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
          (singularPair R A').shape _ _ (by simp)
        rw [h0]
        rfl
      · rw [map_zero, hφ, map_add, (proj_eq_zero R A 0 t).mpr ht, add_zero, sub_self]
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m+1) = m := ChainComplex.next_nat_succ m
      rw [hnext] at hy ⊢
      rw [proj_d, proj_eq_zero] at hy
      obtain ⟨s, hs, b, hc⟩ := smallSimplices_boundary R X Bool 𝒰 hopen hcov m c
        (hsmall m false hy)
      change c = s + bd R (m+1) b at hc
      obtain ⟨e, t, ht, hs'⟩ := hdecomp (m+1) s hs
      refine ⟨(singularPairProj R A').f (m+1) e, ?_, (singularPairProj R A).f (m+2) b, ?_⟩
      · rw [proj_d, proj_eq_zero]
        apply supp_reflect
        rw [← push_bd]
        have e1 : push R (m+1) (incl U) e = c - bd R (m+1) b - t := by
          rw [hc, hs']; abel
        rw [e1, map_sub, map_sub, bd_bd, sub_zero]
        exact sub_mem hy (bd_mem_supp R ht)
      · rw [proj_d, hφ, ← map_sub]
        have e1 : c - push R (m+1) (incl U) e = bd R (m+1) b + t := by
          rw [hc, hs']; abel
        rw [e1, map_add, (proj_eq_zero R A (m+1) t).mpr ht, add_zero]
  · intro x _ hw
    obtain ⟨e, rfl⟩ := proj_surjective R A' n x
    obtain ⟨w, hw⟩ := hw
    obtain ⟨b, rfl⟩ := proj_surjective R A (n+1) w
    rw [proj_d, hφ, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hb : bd R n b ∈ Small n := by
      have e1 : bd R n b = push R n (incl U) e + (bd R n b - push R n (incl U) e) := by abel
      rw [e1]
      exact add_mem (hU' n e) (hsmall n false hw)
    obtain ⟨s, hs, b', hb'⟩ := smallSimplices_boundary R X Bool 𝒰 hopen hcov n b hb
    change b = s + bd R (n+1) b' at hb'
    obtain ⟨f, r, hr, hs'⟩ := hdecomp (n+1) s hs
    refine ⟨(singularPairProj R A').f (n+1) f, ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero]
    apply supp_reflect
    have e1 : bd R n b = push R n (incl U) (bd R n f) + bd R n r := by
      rw [hb', map_add, bd_bd, add_zero, hs', map_add, push_bd]
    have e2 : push R n (incl U) (bd R n f - e) =
        (bd R n b - push R n (incl U) e) - bd R n r := by
      rw [map_sub, e1]; abel
    rw [e2]
    exact sub_mem hw (bd_mem_supp R hr)

/-! ## The triple `A ⊆ A' ⊆ X` -/

section Triple

variable (A A' : Set X) (hAA : A ⊆ A')

theorem triple_injective (hf : Set.MapsTo (incl A') (Subtype.val ⁻¹' A : Set A') A) (n : ℕ) :
    Function.Injective ((pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf).f n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := proj_surjective R _ n x
  rw [pairMap_proj_apply, proj_eq_zero] at hx
  exact (proj_eq_zero R _ n c).2 (supp_reflect R A' A n c hx)

theorem push_id (n : ℕ) (c : ImplicitAtlas.Full.HA.singularChain R X n) :
    push R n (ContinuousMap.id X) c = c := by
  refine chain_induction R n (P := fun c => push R n (ContinuousMap.id X) c = c)
    (map_zero _) (fun x y hx hy => ?_) (fun σ a => ?_) c
  · show push R n (ContinuousMap.id X) (x + y) = x + y
    simp only [map_add, hx, hy]
  · show push R n (ContinuousMap.id X) (single R σ a) = single R σ a
    rw [push_single, ContinuousMap.id_comp]

theorem triple_surjective (hg : Set.MapsTo (ContinuousMap.id X) A A') (n : ℕ) :
    Function.Surjective ((pairMap R A A' (ContinuousMap.id X) hg).f n) := by
  intro y
  obtain ⟨c, rfl⟩ := proj_surjective R A' n y
  refine ⟨(singularPairProj R A).f n c, ?_⟩
  rw [pairMap_proj_apply, push_id]

include hAA in
theorem triple_exact (hf : Set.MapsTo (incl A') (Subtype.val ⁻¹' A : Set A') A)
    (hg : Set.MapsTo (ContinuousMap.id X) A A') (n : ℕ)
    (x : (singularPair R A).X n)
    (hx : (pairMap R A A' (ContinuousMap.id X) hg).f n x = 0) :
    ∃ x0, (pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf).f n x0 = x := by
  obtain ⟨c, rfl⟩ := proj_surjective R A n x
  rw [pairMap_proj_apply, push_id, proj_eq_zero] at hx
  obtain ⟨c', hc'⟩ := supp_le_range R A' n hx
  refine ⟨(singularPairProj R _).f n c', ?_⟩
  rw [pairMap_proj_apply, hc']

theorem triple_zero (hf : Set.MapsTo (incl A') (Subtype.val ⁻¹' A : Set A') A)
    (hg : Set.MapsTo (ContinuousMap.id X) A A') (n : ℕ)
    (x : (singularPair R (Subtype.val ⁻¹' A : Set A')).X n) :
    (pairMap R A A' (ContinuousMap.id X) hg).f n
      ((pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf).f n x) = 0 := by
  obtain ⟨c, rfl⟩ := proj_surjective R _ n x
  rw [pairMap_proj_apply, pairMap_proj_apply, push_id, proj_eq_zero]
  exact push_mem_supp R A' n c

end Triple

end ImplicitAtlas.Full.VA.PartialPurity
