import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic

/-! Homological tools for the stalks of the partial deformation off the diagonal: induced maps of
pairs, cycle-level criteria, decompositions into clopen pieces and suspension by a half line. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.PureGluingProof

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## Induced maps on homology of pairs -/

section Maps

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (R) in
/-- The map induced on the `n`-th homology of pairs. -/
def Hm (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) (n : ℕ) :
    (singularPair R A).homology n →ₗ[R] (singularPair R B).homology n :=
  (HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom

theorem Hm_comp (A : Set X) (B : Set Y) (C : Set Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f A B) (hg : MapsTo g B C) (n : ℕ) (x : (singularPair R A).homology n) :
    Hm R B C g hg n (Hm R A B f hf n x) = Hm R A C (g.comp f) (hg.comp hf) n x := by
  unfold Hm
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
    pairMap_comp]

theorem Hm_congr (A : Set X) (B : Set Y) (f g : C(X, Y)) (hf : MapsTo f A B)
    (hg : MapsTo g A B) (h : ∀ x, f x = g x) (n : ℕ) (x : (singularPair R A).homology n) :
    Hm R A B f hf n x = Hm R A B g hg n x := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

theorem Hm_self (A : Set X) (f : C(X, X)) (hf : MapsTo f A A) (h : ∀ x, f x = x) (n : ℕ)
    (x : (singularPair R A).homology n) : Hm R A A f hf n x = x := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext h
  unfold Hm
  rw [pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem Hm_inv (A : Set X) (B : Set Y) (f : C(X, Y)) (g : C(Y, X)) (hf : MapsTo f A B)
    (hg : MapsTo g B A) (h : ∀ x, g (f x) = x) (n : ℕ) (x : (singularPair R A).homology n) :
    Hm R B A g hg n (Hm R A B f hf n x) = x := by
  rw [Hm_comp]
  exact Hm_self A _ _ h n x

theorem Hm_bij_homeo (A : Set X) (B : Set Y) (e : X ≃ₜ Y) (hf : MapsTo (e : C(X, Y)) A B)
    (hg : MapsTo (e.symm : C(Y, X)) B A) (n : ℕ) :
    Function.Bijective (Hm R A B (e : C(X, Y)) hf n) :=
  Function.bijective_iff_has_inverse.2 ⟨Hm R B A (e.symm : C(Y, X)) hg n,
    fun x => Hm_inv A B _ _ hf hg (fun x => e.symm_apply_apply x) n x,
    fun x => Hm_inv B A _ _ hg hf (fun x => e.apply_symm_apply x) n x⟩

variable (R) in
/-- The self map `f` of the pair `(X, A)` acts on the `n`-th homology by `c`. -/
def Acts (A : Set X) (f : C(X, X)) (hf : MapsTo f A A) (n : ℕ) (c : R) : Prop :=
  ∀ x : (singularPair R A).homology n, Hm R A A f hf n x = c • x

/-- A semiconjugacy which is surjective on homology transports the action. -/
theorem acts_push (A : Set X) (B : Set Y) (f : C(X, X)) (g : C(Y, Y)) (φ : C(X, Y))
    (hf : MapsTo f A A) (hg : MapsTo g B B) (hφ : MapsTo φ A B)
    (h : ∀ x, φ (f x) = g (φ x)) (n : ℕ) (c : R)
    (hs : Function.Surjective (Hm R A B φ hφ n)) (ha : Acts R A f hf n c) :
    Acts R B g hg n c := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  rw [Hm_comp, Hm_congr A B (g.comp φ) (φ.comp f) _ (hφ.comp hf) (fun x => (h x).symm),
    ← Hm_comp A A B f φ hf hφ, ha, map_smul]

/-- A semiconjugacy which is injective on homology reflects the action. -/
theorem acts_pull (A : Set X) (B : Set Y) (f : C(X, X)) (g : C(Y, Y)) (φ : C(X, Y))
    (hf : MapsTo f A A) (hg : MapsTo g B B) (hφ : MapsTo φ A B)
    (h : ∀ x, φ (f x) = g (φ x)) (n : ℕ) (c : R)
    (hi : Function.Injective (Hm R A B φ hφ n)) (ha : Acts R B g hg n c) :
    Acts R A f hf n c := by
  intro x
  apply hi
  rw [map_smul, ← ha, Hm_comp, Hm_comp]
  exact Hm_congr A B _ _ _ _ h n x

end Maps

/-! ## Cycles -/

section Cycles

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (R) in
/-- `z` is a cycle relative to `A`. -/
def Cyc (A : Set X) (n : ℕ) (z : singularChain R X n) : Prop :=
  (singularPair R A).d n ((ComplexShape.down ℕ).next n) ((singularPairProj R A).f n z) = 0

theorem cyc_succ (A : Set X) (n : ℕ) (z : singularChain R X (n+1)) :
    Cyc R A (n+1) z ↔ bd R n z ∈ supp R A n := by
  have key : ∀ j, j = n → ((singularPair R A).d (n+1) j ((singularPairProj R A).f (n+1) z) = 0 ↔
      bd R n z ∈ supp R A n) := by
    rintro j rfl
    rw [proj_d, proj_eq_zero]
  exact key _ (ChainComplex.next_nat_succ n)

theorem cyc_zero (A : Set X) (z : singularChain R X 0) : Cyc R A 0 z := by
  unfold Cyc
  rw [(singularPair R A).shape 0 ((ComplexShape.down ℕ).next 0) (by simp)]
  rfl

theorem supp_mono' {A B : Set X} (h : A ⊆ B) (n : ℕ) : supp R A n ≤ supp R B n :=
  Finsupp.supported_mono fun _ hσ => hσ.trans h

theorem cyc_mono {A B : Set X} (h : A ⊆ B) {n : ℕ} {z : singularChain R X n}
    (hz : Cyc R A n z) : Cyc R B n z := by
  cases n with
  | zero => exact cyc_zero _ _
  | succ n =>
    rw [cyc_succ] at hz ⊢
    exact supp_mono' h n hz

theorem push_supp {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) {n : ℕ}
    {z : singularChain R X n} (hz : z ∈ supp R A n) : push R n f z ∈ supp R B n := by
  have h : supp R A n ≤ (supp R B n).comap (push R n f) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    rw [Submodule.mem_comap, push_single]
    refine single_mem_supp R ?_ 1
    rintro y ⟨t, rfl⟩
    exact hf (hσ ⟨t, rfl⟩)
  exact h hz

theorem cyc_push {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) {n : ℕ}
    {z : singularChain R X n} (hz : Cyc R A n z) : Cyc R B n (push R n f z) := by
  cases n with
  | zero => exact cyc_zero _ _
  | succ n =>
    rw [cyc_succ] at hz ⊢
    rw [push_bd]
    exact push_supp f hf hz

theorem push_incl_injective (U : Set X) (n : ℕ) :
    Function.Injective (push R n (incl U)) := by
  refine (injective_iff_map_eq_zero (push R n (incl U))).2 fun a ha => ?_
  have h := supp_reflect R U ∅ n a (by rw [ha]; exact zero_mem _)
  have key : ∀ f : C(Pt n, ↥U) →₀ R,
      f ∈ Finsupp.supported R R {σ : C(Pt n, ↥U) | Set.range σ ⊆ Subtype.val ⁻¹' (∅ : Set X)} →
        f = 0 := by
    intro f hf
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_not_mem fun σ hσ => ?_)
    have := (Finsupp.mem_supported R _).1 hf hσ
    obtain ⟨t⟩ := (ptNonempty n : Nonempty (Pt n))
    exact (this ⟨t, rfl⟩ : (σ t).val ∈ (∅ : Set X))
  exact key a h

theorem cyc_incl (U A : Set X) {n : ℕ} {z : singularChain R U n}
    (hz : Cyc R A n (push R n (incl U) z)) : Cyc R (Subtype.val ⁻¹' A : Set U) n z := by
  cases n with
  | zero => exact cyc_zero _ _
  | succ n =>
    rw [cyc_succ] at hz ⊢
    rw [push_bd] at hz
    exact supp_reflect R U A n _ hz

theorem cyc_sub_bd (A : Set X) {n : ℕ} {z : singularChain R X n} (hz : Cyc R A n z)
    (w : singularChain R X (n+1)) : Cyc R A n (z - bd R n w) := by
  cases n with
  | zero => exact cyc_zero _ _
  | succ n =>
    rw [cyc_succ] at hz ⊢
    rw [map_sub, bd_bd, sub_zero]
    exact hz

variable (R) in
/-- The homology class of a relative cycle. -/
theorem exists_class (A : Set X) (n : ℕ) (z : singularChain R X n) (hz : Cyc R A n z) :
    ∃ c : (singularPair R A).cycles n,
      (singularPair R A).iCycles n c = (singularPairProj R A).f n z :=
  lift_cycle _ n _ hz

theorem exists_rep (A : Set X) (n : ℕ) (x : (singularPair R A).homology n) :
    ∃ (z : singularChain R X n) (c : (singularPair R A).cycles n), Cyc R A n z ∧
      (singularPair R A).iCycles n c = (singularPairProj R A).f n z ∧
      (singularPair R A).homologyπ n c = x := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((singularPair R A).homologyπ n)) x
  obtain ⟨z, hz⟩ := proj_surjective R A n ((singularPair R A).iCycles n c)
  refine ⟨z, c, ?_, hz.symm, rfl⟩
  unfold Cyc
  rw [hz]
  exact congrArg (fun g : (singularPair R A).cycles n ⟶ (singularPair R A).X _ => g c)
    ((singularPair R A).iCycles_d n _)

theorem proj_bd_eq (A : Set X) (n : ℕ) (a b : singularChain R X n)
    (w : singularChain R X (n+1)) (h : a - b - bd R n w ∈ supp R A n) :
    (singularPair R A).d (n+1) n ((singularPairProj R A).f (n+1) w) =
      (singularPairProj R A).f n a - (singularPairProj R A).f n b := by
  rw [proj_d]
  rw [← proj_eq_zero R A, map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

theorem bd_of_proj (A : Set X) (n : ℕ) (c : singularChain R X n)
    (h : ∃ w : (singularPair R A).X (n+1),
      (singularPair R A).d (n+1) n w = (singularPairProj R A).f n c) :
    ∃ w : singularChain R X (n+1), c - bd R n w ∈ supp R A n := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', rfl⟩ := proj_surjective R A (n+1) w
  refine ⟨w', ?_⟩
  rw [proj_d] at hw
  rw [← proj_eq_zero R A, map_sub, hw, sub_self]

/-- Cycle-level criterion for a map of pairs to act on homology by a scalar. -/
theorem acts_iff (A : Set X) (f : C(X, X)) (hf : MapsTo f A A) (n : ℕ) (c : R) :
    Acts R A f hf n c ↔ ∀ z : singularChain R X n, Cyc R A n z →
      ∃ w : singularChain R X (n+1), push R n f z - c • z - bd R n w ∈ supp R A n := by
  have key : ∀ (z : singularChain R X n) (cz : (singularPair R A).cycles n),
      (singularPair R A).iCycles n cz = (singularPairProj R A).f n z →
      (Hm R A A f hf n ((singularPair R A).homologyπ n cz) =
          c • (singularPair R A).homologyπ n cz ↔
        ∃ w : singularChain R X (n+1), push R n f z - c • z - bd R n w ∈ supp R A n) := by
    intro z cz hcz
    have e1 : Hm R A A f hf n ((singularPair R A).homologyπ n cz) =
        (singularPair R A).homologyπ n
          (HomologicalComplex.cyclesMap (pairMap R A A f hf) n cz) :=
      congrArg (fun g : (singularPair R A).cycles n ⟶ (singularPair R A).homology n => g cz)
        (HomologicalComplex.homologyπ_naturality (pairMap R A A f hf) n)
    have e2 : (singularPair R A).iCycles n
        (HomologicalComplex.cyclesMap (pairMap R A A f hf) n cz) =
        (singularPairProj R A).f n (push R n f z) := by
      have h := congrArg (fun g : (singularPair R A).cycles n ⟶ (singularPair R A).X n => g cz)
        (HomologicalComplex.cyclesMap_i (pairMap R A A f hf) n)
      refine h.trans ?_
      change (pairMap R A A f hf).f n ((singularPair R A).iCycles n cz) = _
      rw [hcz, pairMap_proj_apply]
    have e3 : (singularPair R A).iCycles n
        (HomologicalComplex.cyclesMap (pairMap R A A f hf) n cz - c • cz) =
        (singularPairProj R A).f n (push R n f z - c • z) := by
      rw [map_sub, map_smul, e2, hcz, map_sub, map_smul]
    rw [e1, ← sub_eq_zero, ← map_smul, ← map_sub, homologyπ_eq_zero, e3]
    constructor
    · exact fun h => bd_of_proj A n _ h
    · rintro ⟨w, hw⟩
      exact ⟨_, (proj_bd_eq A n _ 0 w (by rwa [sub_zero])).trans (by rw [map_zero, sub_zero])⟩
  constructor
  · intro h z hz
    obtain ⟨cz, hcz⟩ := exists_class R A n z hz
    exact (key z cz hcz).1 (h _)
  · intro h x
    obtain ⟨z, cz, hz, hcz, rfl⟩ := exists_rep A n x
    exact (key z cz hcz).2 (h z hz)

/-- If every point lies in `A` the pair has no homology. -/
theorem hom_zero_of_univ (A : Set X) (hA : ∀ y, y ∈ A) (n : ℕ)
    (x : (singularPair R A).homology n) : x = 0 := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((singularPair R A).homologyπ n)) x
  have h : c = 0 := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((singularPair R A).iCycles n))
    ((pair_zero_of_univ A hA n _).trans (map_zero _).symm)
  rw [h, map_zero]

/-- Enlarging the subspace is bijective when the relative homology of the enlargement vanishes. -/
theorem triple_bij (A A' : Set X) (n : ℕ)
    (h : ∀ m (z : singularChain R A' m), Cyc R (Subtype.val ⁻¹' A : Set A') m z →
      ∃ w : singularChain R A' (m+1), z - bd R m w ∈ supp R (Subtype.val ⁻¹' A : Set A') m)
    (hg : MapsTo (ContinuousMap.id X) A A') :
    Function.Bijective (Hm R A A' (ContinuousMap.id X) hg n) := by
  refine homology_bijective _ n (fun y hy => ?_) (fun x hx hb => ?_)
  · obtain ⟨z, rfl⟩ := proj_surjective R A' n y
    have hz : Cyc R A' n z := hy
    have : ∃ a : singularChain R A' n, Cyc R A n (z - push R n (incl A') a) := by
      cases n with
      | zero => exact ⟨0, cyc_zero _ _⟩
      | succ n =>
        rw [cyc_succ] at hz
        obtain ⟨b, hb⟩ := supp_le_range R A' n hz
        have hbc : Cyc R (Subtype.val ⁻¹' A : Set A') n b := by
          apply cyc_incl
          rw [hb]
          cases n with
          | zero => exact cyc_zero _ _
          | succ n =>
            rw [cyc_succ, bd_bd]
            exact zero_mem _
        obtain ⟨w, hw⟩ := h n b hbc
        refine ⟨w, ?_⟩
        rw [cyc_succ, map_sub, ← hb, push_bd, ← map_sub]
        exact push_supp (incl A') (fun _ h => h) hw
    obtain ⟨a, ha⟩ := this
    refine ⟨(singularPairProj R A).f n (z - push R n (incl A') a), ha, 0, ?_⟩
    rw [map_zero, pairMap_proj_apply, push_id, map_sub, sub_sub_cancel]
    exact (proj_sub R A' n a).symm
  · obtain ⟨z, rfl⟩ := proj_surjective R A n x
    have hz : Cyc R A n z := hx
    obtain ⟨w, hw⟩ := hb
    obtain ⟨e, rfl⟩ := proj_surjective R A' (n+1) w
    rw [proj_d, pairMap_proj_apply, push_id, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hw' : z - bd R n e ∈ supp R A' n := by
      have := neg_mem hw
      rwa [neg_sub] at this
    obtain ⟨t, ht⟩ := supp_le_range R A' n hw'
    have htc : Cyc R (Subtype.val ⁻¹' A : Set A') n t := by
      apply cyc_incl
      rw [ht]
      exact cyc_sub_bd A hz e
    obtain ⟨b, hbb⟩ := h n t htc
    refine ⟨(singularPairProj R A).f (n+1) (e + push R (n+1) (incl A') b), ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero]
    have h2 := push_supp (R := R) (B := A) (incl A') (fun _ h => h) hbb
    rw [map_sub, ht, ← push_bd] at h2
    have e3 : bd R n (e + push R (n+1) (incl A') b) - z =
        -(z - bd R n e - bd R n (push R (n+1) (incl A') b)) := by
      rw [map_add]
      abel
    rw [e3]
    exact neg_mem h2

end Cycles

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
