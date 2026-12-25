import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.HA.SmallChains.Main
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Total
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Column.Basic

/-!
# Pardon, Appendix A.6.4 · the Mayer–Vietoris row of an open cover is acyclic

For open `U, V ⊆ Y` the total complex of the row
`C_•(U ∩ V) → C_•(U) ⊕ C_•(V) → C_•(U ∪ V)`, regraded by `regradeFunctor R m`, is acyclic over
every commutative ring ("The first row is acyclic by Mayer–Vietoris", arXiv:1309.2370v6, proof
of Lemma A.6.3(ii)).  The square is packaged as a `CSquare`, whose total complex has the signs
`+, −, +` of `SetComplex.closedMayerVietoris`.

The proof uses three facts in each degree: `C(U ∩ V) → C(U)` is injective, a pair agreeing in
`C(U ∪ V)` comes from `C(U ∩ V)`, and relative to the small chains `C(U) + C(V)` every cycle is a
boundary (small simplices, Hatcher, Proposition 2.21).
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision

namespace ImplicitAtlas.Full.HA

namespace OpenMV

variable (R : Type) [CommRing R]

/-! ## Singular chains of subspaces -/

section Chains

variable {Y : Type} [TopologicalSpace Y]

/-- The inclusion between two subspaces. -/
def openIncl {S T : Set Y} (h : S ⊆ T) : C(↥S, ↥T) := ⟨Set.inclusion h, continuous_inclusion h⟩

theorem push_openIncl_injective {S T : Set Y} (h : S ⊆ T) (n : ℕ) :
    Function.Injective (push R n (openIncl h)) := by
  have e : ∀ z : singularChain R ↥S n, push R n (openIncl h) z =
      Finsupp.lmapDomain R R (fun σ : C(Pt n, ↥S) => (openIncl h).comp σ) z := by
    intro z
    refine chain_induction R n (P := fun z => push R n (openIncl h) z =
      Finsupp.lmapDomain R R (fun σ : C(Pt n, ↥S) => (openIncl h).comp σ) z) ?_ ?_ ?_ z
    · dsimp only
      rw [map_zero]
      exact (map_zero (Finsupp.lmapDomain R R
        (fun σ : C(Pt n, ↥S) => (openIncl h).comp σ))).symm
    · intro x y hx hy
      dsimp only at hx hy ⊢
      rw [map_add, hx, hy]
      exact (map_add (Finsupp.lmapDomain R R
        (fun σ : C(Pt n, ↥S) => (openIncl h).comp σ)) x y).symm
    · intro σ a
      dsimp only
      rw [push_single]
      show Finsupp.single ((openIncl h).comp σ) a =
        Finsupp.lmapDomain R R (fun σ : C(Pt n, ↥S) => (openIncl h).comp σ) (Finsupp.single σ a)
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  intro a b hab
  rw [e, e] at hab
  refine Finsupp.mapDomain_injective (f := fun σ : C(Pt n, ↥S) => (openIncl h).comp σ) ?_ hab
  intro σ τ hστ
  have h' : (openIncl h).comp σ = (openIncl h).comp τ := hστ
  refine ContinuousMap.ext fun u => Subtype.ext ?_
  have h'' := congrArg Subtype.val (DFunLike.congr_fun h' u)
  exact h''

theorem push_openIncl_mem {S T : Set Y} (h : S ⊆ T) (n : ℕ) (a : singularChain R ↥S n) :
    push R n (openIncl h) a ∈ supp R (Subtype.val ⁻¹' S : Set ↥T) n := by
  refine chain_induction R n
    (P := fun a => push R n (openIncl h) a ∈ supp R (Subtype.val ⁻¹' S : Set ↥T) n) ?_ ?_ ?_ a
  · simp only [map_zero]; exact zero_mem _
  · intro x y hx hy
    simp only [map_add]; exact add_mem hx hy
  · intro σ a
    simp only [push_single]
    refine single_mem_supp R ?_ a
    rintro _ ⟨u, rfl⟩
    exact (σ u).2

theorem exists_push_of_mem_supp {S T : Set Y} (h : S ⊆ T) (n : ℕ) {c : singularChain R ↥T n}
    (hc : c ∈ supp R (Subtype.val ⁻¹' S : Set ↥T) n) : ∃ a, push R n (openIncl h) a = c := by
  have key : supp R (Subtype.val ⁻¹' S : Set ↥T) n ≤ LinearMap.range (push R n (openIncl h)) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    let τ : C(Pt n, ↥S) := ⟨fun u => ⟨(σ u).1, hσ ⟨u, rfl⟩⟩,
      (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩
    refine ⟨single R τ 1, ?_⟩
    rw [push_single]
    exact congrArg (fun ρ : C(Pt n, ↥T) => single R ρ (1 : R))
      (ContinuousMap.ext fun u => Subtype.ext rfl)
  exact key hc

theorem mem_supp_inter {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}
    {c : singularChain R X n} (hA : c ∈ supp R A n) (hB : c ∈ supp R B n) :
    c ∈ supp R (A ∩ B) n := by
  unfold supp at hA hB ⊢
  rw [Finsupp.mem_supported] at hA hB ⊢
  intro σ hσ
  exact Set.subset_inter (hA hσ) (hB hσ)

variable (U V : Set Y)

/-- The two member cover of `U ∪ V`. -/
def cov : Bool → Set ↥(U ∪ V) := fun b => bif b then Subtype.val ⁻¹' V else Subtype.val ⁻¹' U

theorem small_le (n : ℕ) : Sm R (cov U V) n ≤
    supp R (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) n ⊔
      supp R (Subtype.val ⁻¹' V : Set ↥(U ∪ V)) n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨σ, ⟨b, hb⟩, rfl⟩
  cases b
  · exact Submodule.mem_sup_left (single_mem_supp R hb 1)
  · exact Submodule.mem_sup_right (single_mem_supp R hb 1)

theorem le_small (n : ℕ) : supp R (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) n ⊔
    supp R (Subtype.val ⁻¹' V : Set ↥(U ∪ V)) n ≤ Sm R (cov U V) n :=
  sup_le (supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨false, hσ⟩, rfl⟩)
    (supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨true, hσ⟩, rfl⟩)

/-- Every `0`-chain of `U ∪ V` is small. -/
theorem mem_small_zero (c : singularChain R ↥(U ∪ V) 0) :
    c ∈ supp R (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) 0 ⊔
      supp R (Subtype.val ⁻¹' V : Set ↥(U ∪ V)) 0 := by
  refine chain_induction R 0
    (P := fun c => c ∈ supp R (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) 0 ⊔
      supp R (Subtype.val ⁻¹' V : Set ↥(U ∪ V)) 0)
    (zero_mem _) (fun x y hx hy => add_mem hx hy) ?_ c
  intro σ a
  by_cases h : ∀ u, (σ u).1 ∈ U
  · refine Submodule.mem_sup_left (single_mem_supp R ?_ a)
    rintro _ ⟨u, rfl⟩
    exact h u
  · push_neg at h
    obtain ⟨u0, hu0⟩ := h
    refine Submodule.mem_sup_right (single_mem_supp R ?_ a)
    rintro _ ⟨u, rfl⟩
    rw [point_zero u u0]
    exact (σ u0).2.resolve_left hu0

theorem cover_zero (z : singularChain R ↥(U ∪ V) 0) :
    ∃ (u : singularChain R ↥U 0) (v : singularChain R ↥V 0),
      z = push R 0 (openIncl (Set.subset_union_left (s := U) (t := V))) u -
        push R 0 (openIncl (Set.subset_union_right (s := U) (t := V))) v := by
  obtain ⟨s1, h1, s2, h2, h⟩ := Submodule.mem_sup.1 (mem_small_zero R U V z)
  obtain ⟨u, hu⟩ := exists_push_of_mem_supp R (Set.subset_union_left (s := U) (t := V)) 0 h1
  obtain ⟨v, hv⟩ := exists_push_of_mem_supp R (Set.subset_union_right (s := U) (t := V)) 0 h2
  refine ⟨u, -v, ?_⟩
  rw [map_neg, sub_neg_eq_add, hu, hv, h]

/-- Relative to the small chains every cycle is a boundary. -/
theorem cover_step (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (z : singularChain R ↥(U ∪ V) (k+1)) (a : singularChain R ↥U k) (b : singularChain R ↥V k)
    (hz : bd R k z = push R k (openIncl (Set.subset_union_left (s := U) (t := V))) a -
      push R k (openIncl (Set.subset_union_right (s := U) (t := V))) b) :
    ∃ (u : singularChain R ↥U (k+1)) (v : singularChain R ↥V (k+1))
      (w : singularChain R ↥(U ∪ V) (k+2)),
      z = push R (k+1) (openIncl (Set.subset_union_left (s := U) (t := V))) u -
        push R (k+1) (openIncl (Set.subset_union_right (s := U) (t := V))) v +
        bd R (k+1) w := by
  have hsmall : bd R k z ∈ supp R (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) k ⊔
      supp R (Subtype.val ⁻¹' V : Set ↥(U ∪ V)) k := by
    rw [hz]
    exact sub_mem (Submodule.mem_sup_left (push_openIncl_mem R _ k a))
      (Submodule.mem_sup_right (push_openIncl_mem R _ k b))
  obtain ⟨s, hs, w, hw⟩ := smallSimplices_boundary R ↥(U ∪ V) Bool (cov U V)
    (fun c => by
      cases c
      exacts [hU.preimage continuous_subtype_val, hV.preimage continuous_subtype_val])
    (fun x => by
      rcases x.2 with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩])
    k z (le_small R U V k hsmall)
  obtain ⟨s1, h1, s2, h2, h⟩ := Submodule.mem_sup.1 (small_le R U V (k+1) hs)
  obtain ⟨u, hu⟩ := exists_push_of_mem_supp R (Set.subset_union_left (s := U) (t := V)) (k+1) h1
  obtain ⟨v, hv⟩ := exists_push_of_mem_supp R (Set.subset_union_right (s := U) (t := V)) (k+1) h2
  refine ⟨u, -v, w, ?_⟩
  rw [map_neg, sub_neg_eq_add, hu, hv, h]
  exact hw

/-- Exactness in the middle. -/
theorem exact_step (n : ℕ) (a : singularChain R ↥U n) (b : singularChain R ↥V n)
    (h : push R n (openIncl (Set.subset_union_left (s := U) (t := V))) a =
      push R n (openIncl (Set.subset_union_right (s := U) (t := V))) b) :
    ∃ y : singularChain R ↥(U ∩ V) n,
      push R n (openIncl (Set.inter_subset_left (s := U) (t := V))) y = a ∧
        push R n (openIncl (Set.inter_subset_right (s := U) (t := V))) y = b := by
  set c := push R n (openIncl (Set.subset_union_left (s := U) (t := V))) a with hc
  have hA : c ∈ supp R (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) n := push_openIncl_mem R _ n a
  have hB : c ∈ supp R (Subtype.val ⁻¹' V : Set ↥(U ∪ V)) n := by
    rw [h]
    exact push_openIncl_mem R _ n b
  have hAB : c ∈ supp R (Subtype.val ⁻¹' (U ∩ V) : Set ↥(U ∪ V)) n := by
    rw [Set.preimage_inter]
    exact mem_supp_inter R hA hB
  have h3 : U ∩ V ⊆ U ∪ V := Set.inter_subset_left.trans Set.subset_union_left
  obtain ⟨y, hy⟩ := exists_push_of_mem_supp R h3 n hAB
  refine ⟨y, ?_, ?_⟩
  · apply push_openIncl_injective R (Set.subset_union_left (s := U) (t := V)) n
    rw [← push_comp, ← hc, ← hy]
    rfl
  · apply push_openIncl_injective R (Set.subset_union_right (s := U) (t := V)) n
    rw [← push_comp, ← h, ← hy]
    rfl

end Chains

/-! ## Regraded chains -/

section Regraded

/-- The regraded singular chains of a space. -/
def regChain (m : ℤ) (X : Type) [TopologicalSpace X] : ComplexOf R :=
  (regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))

/-- The map induced on regraded chains. -/
def regMap (m : ℤ) {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z)) :
    regChain R m X ⟶ regChain R m Z :=
  (regradeFunctor R m).map ((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Z) f)

/-- Cochain degree `m - n` carries the `n`-chains. -/
def eqv (m : ℤ) (X : Type) [TopologicalSpace X] (q : ℤ) (n : ℕ)
    (h : (ImplicitAtlas.chainIndex m).f n = q) :
    (regChain R m X).X q ≃ₗ[R] singularChain R X n :=
  (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) h).toLinearEquiv

theorem regMap_eqv (m : ℤ) {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z))
    (q : ℤ) (n : ℕ) (h : (ImplicitAtlas.chainIndex m).f n = q) (x : (regChain R m X).X q) :
    eqv R m Z q n h ((regMap R m f).f q x) = push R n f (eqv R m X q n h x) := by
  have e1 : (regMap R m f).f q = _ := HomologicalComplex.extendMap_f
    ((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Z) f)
    (ImplicitAtlas.chainIndex m) h
  have e : (regMap R m f).f q ≫
        (((singularFunctor R).obj (TopCat.of Z)).extendXIso (ImplicitAtlas.chainIndex m) h).hom
      = (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) h).hom ≫
        ((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Z) f).f n := by
    rw [e1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun g => g.hom' x) e

theorem reg_d_eqv (m : ℤ) (X : Type) [TopologicalSpace X] (q q' : ℤ) (n : ℕ)
    (h : (ImplicitAtlas.chainIndex m).f (n+1) = q) (h' : (ImplicitAtlas.chainIndex m).f n = q')
    (x : (regChain R m X).X q) :
    eqv R m X q' n h' ((regChain R m X).d q q' x) = bd R n (eqv R m X q (n+1) h x) := by
  have e1 : (regChain R m X).d q q' = _ := HomologicalComplex.extend_d_eq
    ((singularFunctor R).obj (TopCat.of X)) (ImplicitAtlas.chainIndex m) h h'
  have e : (regChain R m X).d q q' ≫
        (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) h').hom
      = (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) h).hom ≫
        ((singularFunctor R).obj (TopCat.of X)).d (n+1) n := by
    rw [e1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun g => g.hom' x) e

end Regraded

/-! ## Acyclicity of the total complex of a square -/

theorem tot_acyclic_of_exact (s : CSquare R)
    (ha : ∀ (n : ℤ) (x : s.P.X n), s.α.f n x = 0 → x = 0)
    (hb : ∀ (n : ℤ) (a : s.Q.X n) (b : s.Q'.X n), s.γ.f n a = s.δ.f n b →
      ∃ y : s.P.X n, s.α.f n y = a ∧ s.β.f n y = b)
    (hc : ∀ (k : ℤ) (z : s.S.X (k+1)) (a : s.Q.X (k+1+1)) (b : s.Q'.X (k+1+1)),
      s.S.d (k+1) (k+1+1) z = s.γ.f (k+1+1) a - s.δ.f (k+1+1) b →
      ∃ (u : s.Q.X (k+1)) (v : s.Q'.X (k+1)) (w : s.S.X k),
        z = s.γ.f (k+1) u - s.δ.f (k+1) v + s.S.d k (k+1) w) :
    Acyclic s.tot := by
  rw [s.tot_acyclic_iff]
  rintro m ⟨p, a, b, t⟩ hz
  have h2 : s.α.f (m+1+1+1) p - s.Q.d (m+1+1) (m+1+1+1) a = 0 :=
    congrArg (fun x : s.TotX (m+1+1) => x.2.1) hz
  have h3 : s.β.f (m+1+1+1) p - s.Q'.d (m+1+1) (m+1+1+1) b = 0 :=
    congrArg (fun x : s.TotX (m+1+1) => x.2.2.1) hz
  have h4 : s.γ.f (m+1+1) a - s.δ.f (m+1+1) b + s.S.d (m+1) (m+1+1) t = 0 :=
    congrArg (fun x : s.TotX (m+1+1) => x.2.2.2) hz
  have h5 : s.S.d (m+1) (m+1+1) t = s.γ.f (m+1+1) (-a) - s.δ.f (m+1+1) (-b) := by
    rw [eq_neg_of_add_eq_zero_right h4, map_neg, map_neg]
    abel
  obtain ⟨u, v, w, hw⟩ := hc m t (-a) (-b) h5
  have key : s.γ.f (m+1+1) (a + s.Q.d (m+1) (m+1+1) u) =
      s.δ.f (m+1+1) (b + s.Q'.d (m+1) (m+1+1) v) := by
    have h6 := h4
    rw [hw, map_add, map_sub, differential_map_int, differential_map_int, d_d_int, add_zero] at h6
    have e : s.γ.f (m+1+1) a + s.γ.f (m+1+1) (s.Q.d (m+1) (m+1+1) u) -
          (s.δ.f (m+1+1) b + s.δ.f (m+1+1) (s.Q'.d (m+1) (m+1+1) v)) =
        s.γ.f (m+1+1) a - s.δ.f (m+1+1) b + (s.γ.f (m+1+1) (s.Q.d (m+1) (m+1+1) u) -
          s.δ.f (m+1+1) (s.Q'.d (m+1) (m+1+1) v)) := by
      abel
    rw [map_add, map_add, ← sub_eq_zero, e]
    exact h6
  obtain ⟨y, hy1, hy2⟩ := hb (m+1+1) _ _ key
  refine ⟨(y, u, v, w), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · show s.P.d (m+1+1) (m+1+1+1) y = p
    rw [← sub_eq_zero]
    apply ha
    rw [map_sub, ← differential_map_int, hy1, map_add, d_d_int, add_zero, sub_eq_zero]
    exact (sub_eq_zero.1 h2).symm
  · show s.α.f (m+1+1) y - s.Q.d (m+1) (m+1+1) u = a
    rw [hy1, add_sub_cancel_right]
  · show s.β.f (m+1+1) y - s.Q'.d (m+1) (m+1+1) v = b
    rw [hy2, add_sub_cancel_right]
  · exact hw.symm

end OpenMV

open OpenMV RelColumnAux

/-- The first row of Pardon's diagram (A.6.4):
`C_•(U ∩ V) → C_•(U) ⊕ C_•(V) → C_•(U ∪ V)`, regraded by `m`. -/
def openMVSquare (R : Type) [CommRing R] (m : ℤ) (Y : Type) [TopologicalSpace Y] (U V : Set Y) :
    CSquare R where
  P := regChain R m ↥(U ∩ V)
  Q := regChain R m ↥U
  Q' := regChain R m ↥V
  S := regChain R m ↥(U ∪ V)
  α := regMap R m (openIncl (Set.inter_subset_left (s := U) (t := V)))
  β := regMap R m (openIncl (Set.inter_subset_right (s := U) (t := V)))
  γ := regMap R m (openIncl (Set.subset_union_left (s := U) (t := V)))
  δ := regMap R m (openIncl (Set.subset_union_right (s := U) (t := V)))
  comm n x := by
    have h : regMap R m (openIncl (Set.inter_subset_left (s := U) (t := V))) ≫
          regMap R m (openIncl (Set.subset_union_left (s := U) (t := V))) =
        regMap R m (openIncl (Set.inter_subset_right (s := U) (t := V))) ≫
          regMap R m (openIncl (Set.subset_union_right (s := U) (t := V))) := by
      unfold regMap
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      rfl
    exact congrArg (fun φ : regChain R m ↥(U ∩ V) ⟶ regChain R m ↥(U ∪ V) => φ.f n x) h

/-- **Pardon A.6.4.** The Mayer–Vietoris row of two open sets is acyclic. -/
theorem open_mv_acyclic (R : Type) [CommRing R] (m : ℤ) (Y : Type) [TopologicalSpace Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) : Acyclic (openMVSquare R m Y U V).tot := by
  have degree : ∀ q : ℤ, q ≤ m → ∃ n : ℕ, (ImplicitAtlas.chainIndex m).f n = q := fun q hq =>
    ⟨(m - q).toNat, by
      show m - (((m - q).toNat : ℕ) : ℤ) = q
      omega⟩
  have zero : ∀ (X : Type) [TopologicalSpace X] (q : ℤ), ¬ q ≤ m →
      ∀ x : (regChain R m X).X q, x = 0 := fun X _ q hq x =>
    eq_zero_of_isZero (regrade_isZero_of_lt R m q _ (by omega)) x
  refine tot_acyclic_of_exact R _ ?_ ?_ ?_
  · intro q x hx
    dsimp only [openMVSquare] at x hx ⊢
    by_cases hq : q ≤ m
    · obtain ⟨n, hn⟩ := degree q hq
      have h := congrArg (eqv R m ↥U q n hn) hx
      rw [map_zero, regMap_eqv] at h
      apply (eqv R m ↥(U ∩ V) q n hn).injective
      rw [map_zero]
      exact push_openIncl_injective R _ n (h.trans (map_zero _).symm)
    · exact zero _ q hq x
  · intro q a b hab
    dsimp only [openMVSquare] at a b hab ⊢
    by_cases hq : q ≤ m
    · obtain ⟨n, hn⟩ := degree q hq
      have h := congrArg (eqv R m ↥(U ∪ V) q n hn) hab
      rw [regMap_eqv, regMap_eqv] at h
      obtain ⟨y, h1, h2⟩ := exact_step R U V n _ _ h
      refine ⟨(eqv R m ↥(U ∩ V) q n hn).symm y, ?_, ?_⟩
      · apply (eqv R m ↥U q n hn).injective
        rw [regMap_eqv, LinearEquiv.apply_symm_apply, h1]
      · apply (eqv R m ↥V q n hn).injective
        rw [regMap_eqv, LinearEquiv.apply_symm_apply, h2]
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero]
        exact (zero _ q hq a).symm
      · rw [map_zero]
        exact (zero _ q hq b).symm
  · intro k z a b h
    dsimp only [openMVSquare] at z a b h ⊢
    by_cases hk : k + 1 ≤ m
    swap
    · refine ⟨0, 0, 0, ?_⟩
      rw [zero _ (k+1) hk z, map_zero, map_zero, map_zero, sub_zero, add_zero]
    obtain ⟨n, hn⟩ := degree (k+1) hk
    cases n with
    | zero =>
      obtain ⟨u, v, e⟩ := cover_zero R U V (eqv R m ↥(U ∪ V) (k+1) 0 hn z)
      refine ⟨(eqv R m ↥U (k+1) 0 hn).symm u, (eqv R m ↥V (k+1) 0 hn).symm v, 0, ?_⟩
      apply (eqv R m ↥(U ∪ V) (k+1) 0 hn).injective
      rw [map_zero, add_zero, map_sub, regMap_eqv, regMap_eqv, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact e
    | succ n =>
      have hn0 : m - ((n+1 : ℕ) : ℤ) = k + 1 := hn
      have hn1 : (ImplicitAtlas.chainIndex m).f n = k+1+1 := by
        show m - (n : ℤ) = k+1+1
        omega
      have hn2 : (ImplicitAtlas.chainIndex m).f (n+1+1) = k := by
        show m - ((n+1+1 : ℕ) : ℤ) = k
        omega
      have h0 : bd R n (eqv R m ↥(U ∪ V) (k+1) (n+1) hn z) =
          push R n (openIncl (Set.subset_union_left (s := U) (t := V)))
              (eqv R m ↥U (k+1+1) n hn1 a) -
            push R n (openIncl (Set.subset_union_right (s := U) (t := V)))
              (eqv R m ↥V (k+1+1) n hn1 b) := by
        rw [← reg_d_eqv R m ↥(U ∪ V) (k+1) (k+1+1) n hn hn1, h, map_sub, regMap_eqv, regMap_eqv]
      obtain ⟨u, v, w, e⟩ := cover_step R U V hU hV n _ _ _ h0
      refine ⟨(eqv R m ↥U (k+1) (n+1) hn).symm u, (eqv R m ↥V (k+1) (n+1) hn).symm v,
        (eqv R m ↥(U ∪ V) k (n+1+1) hn2).symm w, ?_⟩
      apply (eqv R m ↥(U ∪ V) (k+1) (n+1) hn).injective
      rw [map_add, map_sub, regMap_eqv, regMap_eqv,
        reg_d_eqv R m ↥(U ∪ V) k (k+1) (n+1) hn2 hn, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact e

end ImplicitAtlas.Full.HA

end
