import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

private theorem compact_normal (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    NormalSpace X := inferInstance

private theorem compact_local (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    LocallyCompactSpace X := inferInstance

private theorem compact_finite {α : Type} (s : Finset α) : Finite ↥s := inferInstance

private theorem compact_index {α : Type} (s : Finset α) (p : ℕ) :
    Finite (Fin (p+1) → ↥s) := inferInstance

section Extension
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)

def patch {I : Type} (G : I → Opens B) {k : ℕ} (t : Fin k → I) : Opens B :=
  ⟨{x | ∀ i, x ∈ G (t i)}, by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => (G (t i)).2)⟩

set_option maxHeartbeats 5200000 in
/-- Adapt the finite shrinking of Data.exists_extension to an alternating
primitive, which need not be closed. Keep both the compact subsets of X
and the neighbourhoods where the lifted coefficients alternate. -/
theorem lift_alt [MetrizableSpace B] (hθ : IsStalkComparison R s O θ) (p : ℕ)
    (V : HA.OpenCechCover ↥(VFC.zeros s)) [Finite V.ι]
    (z : HA.CechCochains O.openModule V p) (hz : z ∈ HA.cechAlt O.openModule V p) :
    ∃ (J : Type) (_ : Finite J) (j : J → V.ι) (K : J → Set ↥(VFC.zeros s))
      (G : J → Opens B)
      (β : ∀ t : Fin (p+1) → J,
        homFamilies R n r (E := E) (ContinuousMap.id B) (patch G t)),
      (∀ i, IsCompact (K i)) ∧ (∀ x, ∃ i, x ∈ K i) ∧
      (∀ i x, x ∈ K i → x ∈ V.set (j i) ∧ x.val ∈ G i) ∧
      (∀ (t : Fin (p+1) → J) (x : B) (hx : ∀ a, x ∈ G (t a)), ¬ Function.Injective t → (β t).1 ⟨x, hx⟩ = 0) ∧
      (∀ (t : Fin (p+1) → J) (x : B) (hx : ∀ a, x ∈ G (t a)) (σ : Equiv.Perm (Fin (p+1))),
        (β (t ∘ σ)).1 ⟨x, fun a => hx (σ a)⟩ =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (β t).1 ⟨x, hx⟩) ∧
      ∀ (t : Fin (p+1) → J) (x : ↥(VFC.zeros s)) (_hx : ∀ a, x ∈ K (t a)),
        ∃ (hx' : x ∈ HA.cechPatch V (j ∘ t)) (hx'' : x.val ∈ patch G t),
          (β t).1 ⟨x.val, hx''⟩ =
          θ x (HA.openGerm O.openModule _ x hx' (z (j ∘ t))) := by
  -- shrink the cover of `X`
  letI : LocallyCompactSpace ↥(VFC.zeros s) := compact_local _
  letI : NormalSpace ↥(VFC.zeros s) := compact_normal _
  obtain ⟨v, hv, hvo, hvcl⟩ := exists_iUnion_eq_closure_subset
    (u := fun i => (V.set i : Set ↥(VFC.zeros s))) (fun i => (V.set i).2)
    (fun _ => Set.toFinite _) (by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := V.covers x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hix : ∀ x : ↥(VFC.zeros s), ∃ i, x ∈ v i := fun x =>
    Set.mem_iUnion.mp (hv ▸ Set.mem_univ x)
  choose ix hix using hix
  -- local extensions of the values of `z`
  have loc : ∀ (x : ↥(VFC.zeros s)) (t : Fin (p+1) → V.ι),
      ∃ (W : Opens B) (_ : x.val ∈ W)
        (β : homFamilies R n r (E := E) (ContinuousMap.id B) W),
        x ∈ HA.cechPatch V t → ∀ (y : ↥(VFC.zeros s)) (hy : y.val ∈ W),
          ∃ hy' : y ∈ HA.cechPatch V t,
            θ y (HA.openGerm O.openModule (HA.cechPatch V t) y hy' (z t)) = β.1 ⟨y.val, hy⟩ := by
    intro x t
    by_cases hx : x ∈ HA.cechPatch V t
    · obtain ⟨W, hW, β, hβ⟩ := local_ext R s O θ hθ x _ hx (z t)
      exact ⟨W, hW, β, fun _ => hβ⟩
    · exact ⟨⊤, trivial, 0, fun h => absurd h hx⟩
  choose Wx hWx β hβ using loc
  -- compact neighbourhoods adapted to the shrunk cover
  let Ox : ↥(VFC.zeros s) → Set ↥(VFC.zeros s) := fun x =>
    (⋂ t : Fin (p+1) → V.ι, Subtype.val ⁻¹' (Wx x t : Set B)) ∩ v (ix x) ∩
      ⋂ i : V.ι, (if x ∈ closure (v i) then (V.set i : Set ↥(VFC.zeros s))
        else (closure (v i))ᶜ)
  have hOo : ∀ x, IsOpen (Ox x) := by
    intro x
    refine ((isOpen_iInter_of_finite fun t => ?_).inter (hvo _)).inter
      (isOpen_iInter_of_finite fun i => ?_)
    · exact (Wx x t).2.preimage continuous_subtype_val
    · split_ifs
      · exact (V.set i).2
      · exact isClosed_closure.isOpen_compl
  have hOx : ∀ x, x ∈ Ox x := by
    intro x
    refine ⟨⟨Set.mem_iInter.mpr fun t => hWx x t, hix x⟩, Set.mem_iInter.mpr fun i => ?_⟩
    split_ifs with h
    · exact hvcl i h
    · exact h
  have hK : ∀ x, ∃ K : Set ↥(VFC.zeros s), IsCompact K ∧ x ∈ interior K ∧ K ⊆ Ox x :=
    fun x => exists_compact_subset (hOo x) (hOx x)
  choose K hKc hxK hKO using hK
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxK x⟩)
  let i : F → V.ι := fun j => ix j.1
  let C : F → Set B := fun j => Subtype.val '' K j.1
  have hCc : ∀ j, IsCompact (C j) := fun j => (hKc j.1).image continuous_subtype_val
  have hCK : ∀ j (y : ↥(VFC.zeros s)), y.val ∈ C j → y ∈ K j.1 := by
    rintro j y ⟨y', hy', e⟩
    rwa [Subtype.ext e] at hy'
  -- common domains and the chosen extensions
  let D : ∀ {m : ℕ}, (Fin m → F) → Opens B := fun t =>
    ⟨⋂ a, ⋂ σ : Fin (p+1) → V.ι, (Wx (t a).1 σ : Set B),
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => (Wx _ _).2⟩
  have hD : ∀ {m : ℕ} (t : Fin m → F) (b : B), b ∈ D t → ∀ a σ, b ∈ Wx (t a).1 σ :=
    fun t b hb a σ => Set.mem_iInter.mp (Set.mem_iInter.mp hb a) σ
  let βt : (t : Fin (p+1) → F) → (b : B) →
      (vectorOrientation R r (E b) →ₗ[R] vectorOrientation R n (TangentFibre n B b)) :=
    fun t b => if h : b ∈ Wx (t 0).1 (i ∘ t) then (β (t 0).1 (i ∘ t)).1 ⟨b, h⟩ else 0
  have hβD : ∀ {m : ℕ} (t : Fin m → F) (t' : Fin (p+1) → F) (a : Fin m), t' 0 = t a →
      ∃ ξ : homFamilies R n r (E := E) (ContinuousMap.id B) (D t),
        ∀ (b : B) (hb : b ∈ D t), ξ.1 ⟨b, hb⟩ = βt t' b := by
    intro m t t' a h
    have hle : D t ≤ Wx (t' 0).1 (i ∘ t') := by
      intro b hb
      rw [h]
      exact hD t b hb a _
    refine ⟨((homOrientation R n r (E := E) (ContinuousMap.id B)).res _ (D t) hle).hom
      (β (t' 0).1 (i ∘ t')), fun b hb => ?_⟩
    have hb' : b ∈ Wx (t' 0).1 (i ∘ t') := hle hb
    show _ = βt t' b
    simp only [βt, dif_pos hb']
    rfl
  let Cne : ∀ {m : ℕ}, (Fin m → F) → Prop := fun t => ∃ b, ∀ a, b ∈ C (t a)
  have hCX : ∀ {m : ℕ} (t : Fin (m+1) → F) (b : B), (∀ a, b ∈ C (t a)) →
      ∃ y : ↥(VFC.zeros s), y.val = b ∧ ∀ a, y ∈ K (t a).1 := by
    intro m t b hb
    obtain ⟨y, _, e⟩ := hb 0
    exact ⟨y, e, fun a => hCK _ _ (e.symm ▸ hb a)⟩
  have hfirst : ∀ (t : Fin (p+1) → F), Cne t → (t 0).1 ∈ HA.cechPatch V (i ∘ t) := by
    rintro t ⟨b, hb⟩ a
    obtain ⟨y, _, hy⟩ := hCX t b hb
    have h1 : y ∈ closure (v (i (t a))) := subset_closure (hKO _ (hy a)).1.2
    have h2 := Set.mem_iInter.mp (hKO _ (hy 0)).2 (i (t a))
    split_ifs at h2 with h
    · exact hvcl _ h
    · exact absurd h1 h2
  have hCD : ∀ {m : ℕ} (t : Fin (m+1) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ D t := by
    intro m t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    exact Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun σ =>
      Set.mem_iInter.mp (hKO _ (hy a)).1.1 σ
  have hval : ∀ (t : Fin (p+1) → F), Cne t → ∀ (y : ↥(VFC.zeros s))
      (_ : y.val ∈ Wx (t 0).1 (i ∘ t)), ∃ hy : y ∈ HA.cechPatch V (i ∘ t),
        βt t y.val = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hy
          (z (i ∘ t))) := by
    intro t ht y hy
    obtain ⟨hy', h⟩ := hβ (t 0).1 (i ∘ t) (hfirst t ht) y hy
    refine ⟨hy', ?_⟩
    simp only [βt, dif_pos hy]
    exact h.symm
  have hpatch : ∀ {m : ℕ} (t : Fin m → F) (y : ↥(VFC.zeros s)), (∀ a, y ∈ K (t a).1) →
      y ∈ HA.cechPatch V (i ∘ t) :=
    fun t y hy a => hvcl _ (subset_closure (hKO _ (hy a)).1.2)
  -- the conditions to be propagated from the compacta to neighbourhoods
  letI cneDec : ∀ t : Fin (p+1) → F, Decidable (Cne t) := fun _ => Classical.propDecidable _
  let A : (Fin (p+1) → F) → Set B := fun t => if Cne t then
    {b | b ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
      βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b) ∧
      (¬ Function.Injective t → βt t b = 0)} else ∅
  have hAo : ∀ t, IsOpen (A t) := by
    intro t
    by_cases ht : Cne t
    swap
    · simp only [A, if_neg ht]; exact isOpen_empty
    simp only [A, if_pos ht]
    obtain ⟨ξ₀, h₀⟩ := hβD t t 0 rfl
    have h1 : ∀ σ : Equiv.Perm (Fin (p+1)), IsOpen {b : B | b ∈ D t ∧
        βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b} := by
      intro σ
      obtain ⟨ξ, h⟩ := hβD t (t ∘ σ) (σ 0) rfl
      have e : {b : B | b ∈ D t ∧
          βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b} =
          {b : B | ∃ hb : b ∈ D t,
            (ξ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀).1 ⟨b, hb⟩ = 0} := by
        ext b
        have key : ∀ hb : b ∈ D t,
            (ξ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀).1 ⟨b, hb⟩ =
              βt (t ∘ σ) b - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b := by
          intro hb
          show ξ.1 ⟨b, hb⟩ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀.1 ⟨b, hb⟩ = _
          rw [h b hb, h₀ b hb]
        constructor
        · rintro ⟨hb, he⟩
          exact ⟨hb, by rw [key hb, he, sub_self]⟩
        · rintro ⟨hb, he⟩
          rw [key hb, sub_eq_zero] at he
          exact ⟨hb, he⟩
      rw [e]
      exact isOpen_zeros R r n (D t) _
    have h2 : IsOpen {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} := by
      by_cases hi : Function.Injective t
      · have e : {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} =
            (D t : Set B) := by
          ext b
          exact ⟨fun hb => hb.1, fun hb => ⟨hb, fun h => absurd hi h⟩⟩
        rw [e]
        exact (D t).2
      · have e : {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} =
            {b : B | ∃ hb : b ∈ D t, ξ₀.1 ⟨b, hb⟩ = 0} := by
          ext b
          constructor
          · rintro ⟨hb, he⟩
            exact ⟨hb, (h₀ b hb).trans (he hi)⟩
          · rintro ⟨hb, he⟩
            exact ⟨hb, fun _ => (h₀ b hb).symm.trans he⟩
        rw [e]
        exact isOpen_zeros R r n (D t) _
    have e : {b : B | b ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
        βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b) ∧
        (¬ Function.Injective t → βt t b = 0)} =
        (⋂ σ : Equiv.Perm (Fin (p+1)), {b : B | b ∈ D t ∧
          βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b}) ∩
        {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} := by
      ext b
      constructor
      · rintro ⟨hb, hs, hi⟩
        exact ⟨Set.mem_iInter.mpr fun σ => ⟨hb, hs σ⟩, hb, hi⟩
      · rintro ⟨hs, hb, hi⟩
        exact ⟨hb, fun σ => (Set.mem_iInter.mp hs σ).2, hi⟩
    rw [e]
    exact (isOpen_iInter_of_finite h1).inter h2
  have hCA : ∀ (t : Fin (p+1) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ A t := by
    intro t b hb
    have ht : Cne t := ⟨b, hb⟩
    have hbD := hCD t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    have hyp := hpatch t y hy
    have hv0 : βt t y.val = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp
        (z (i ∘ t))) := (hval t ht y (hD t _ hbD 0 _)).choose_spec
    simp only [A, if_pos ht]
    refine ⟨hbD, fun σ => ?_, fun hni => ?_⟩
    · have htσ : Cne (t ∘ σ) := ⟨y.val, fun a => hb (σ a)⟩
      have hyσ := hpatch (t ∘ σ) y (fun a => hy (σ a))
      have hv1 : βt (t ∘ σ) y.val = θ y (HA.openGerm O.openModule
          (HA.cechPatch V (i ∘ (t ∘ σ))) y hyσ (z (i ∘ (t ∘ σ)))) :=
        (hval (t ∘ σ) htσ y (hD t _ hbD (σ 0) _)).choose_spec
      have hz2 : (O.openModule.res (HA.cechPatch V ((i ∘ t) ∘ σ)) (HA.cechPatch V (i ∘ t))
          (HA.cechPatch_le_comp V (i ∘ t) σ)).hom (z ((i ∘ t) ∘ σ)) =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • z (i ∘ t) := hz.2 σ (i ∘ t)
      have hz3 := congrArg (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp) hz2
      rw [HA.openGerm_res, map_zsmul] at hz3
      rw [hv1, hv0, ← map_zsmul]
      exact congrArg (θ y) hz3
    · have hni' : ¬ Function.Injective (i ∘ t) := fun h => hni h.of_comp
      rw [hv0, hz.1 _ hni', map_zero, map_zero]
  letI : Finite (Fin (p+1) → F) := compact_index F p
  let S : (Fin (p+1) → F) → Finset F := fun t => Finset.univ.image t
  obtain ⟨G, hGo, hCG, hG⟩ := exists_shrink C hCc S
    (fun t => Finset.univ_nonempty.image t) A hAo
    (fun t x hx => hCA t x (fun k => hx _ (Finset.mem_image_of_mem t (Finset.mem_univ k))))
  let U : F → Opens B := fun j => ⟨G j, hGo j⟩
  have hA (t : Fin (p+1) → F) (x : B) (hx : x ∈ patch U t) :
      Cne t ∧ x ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
        βt (t ∘ σ) x = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t x) ∧
        (¬ Function.Injective t → βt t x = 0) := by
    have h := hG t x (fun j hj => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
      exact hx a)
    by_cases ht : Cne t
    · exact ⟨ht, by simpa only [A, if_pos ht] using h⟩
    · simp only [A, if_neg ht] at h
      exact h.elim
  have lifts (t : Fin (p+1) → F) :
      ∃ ξ : homFamilies R n r (E := E) (ContinuousMap.id B) (patch U t),
        ∀ x (hx : x ∈ patch U t), ξ.1 ⟨x, hx⟩ = βt t x := by
    obtain ⟨ξ, hξ⟩ := hβD t t 0 rfl
    have e : patch U t ≤ D t := fun x hx => (hA t x hx).2.1
    exact ⟨((homOrientation R n r (E := E) (ContinuousMap.id B)).res _ _ e).hom ξ,
      fun x hx => hξ x (e hx)⟩
  choose ξ hξ using lifts
  have hUG (j : F) (x : ↥(VFC.zeros s)) (hx : x ∈ K j.1) : x.val ∈ U j :=
    hCG j ⟨x, hx, rfl⟩
  refine ⟨F, compact_finite F, i, fun j => K j.1, U, ξ, fun j => hKc j.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, interior_subset hxy⟩
  · exact fun j x hx => ⟨hvcl _ (subset_closure (hKO _ hx).1.2), hUG j x hx⟩
  · intro t x hx hn
    rw [hξ]
    exact (hA t x hx).2.2.2 hn
  · intro t x hx σ
    rw [hξ, hξ]
    exact (hA t x hx).2.2.1 σ
  · intro t x hx
    have h : x.val ∈ patch U t := fun a => hUG _ _ (hx a)
    obtain ⟨hne, hd, -⟩ := hA t x.val h
    refine ⟨hpatch t x hx, h, (hξ t _ _).trans ?_⟩
    exact (hval t hne x (hD t _ hd 0 _)).choose_spec

omit [T2Space B]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem hom_zero_open (U : Opens B) (W : Opens U)
    (ξ : homFamilies R n r (E := E) (openIncl U) W) :
    IsOpen {b : U | ∃ h : b ∈ W, ξ.1 ⟨b, h⟩ = 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro b₀ ⟨h₀, hz⟩
  let e := trivializationAt (VFC.Rn r) E b₀.val
  let e' := trivializationAt (VFC.Rn n) (TangentFibre n B) b₀.val
  have he : b₀.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b₀.val
  have he' : b₀.val ∈ e'.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) b₀.val
  obtain ⟨f, hf⟩ := ξ.2 e e' ⟨b₀, h₀⟩ he he'
  have hf0 : f = 0 := by
    refine LinearMap.ext fun v => ?_
    have h := hf.self_of_nhds he he'
      ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀.val he)).symm v)
    rw [hz, LinearMap.zero_apply, map_zero] at h
    have h' : (fibreTransport R r e b₀.val he).hom
        ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀.val he)).symm v) = v :=
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀.val he)).apply_symm_apply v
    exact (h.trans (congrArg f h')).symm
  have hv : Continuous (fun z : W => z.1.1) := continuous_subtype_val.comp continuous_subtype_val
  have m1 : ∀ᶠ z : W in 𝓝 ⟨b₀, h₀⟩, z.1.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage hv).mem_nhds he
  have m2 : ∀ᶠ z : W in 𝓝 ⟨b₀, h₀⟩, z.1.1 ∈ e'.baseSet :=
    (e'.open_baseSet.preimage hv).mem_nhds he'
  rw [← W.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨b₀, h₀⟩, Filter.mem_map]
  filter_upwards [hf, m1, m2] with z hz1 hz2 hz3
  refine ⟨z.2, ?_⟩
  refine LinearMap.ext fun w => ?_
  have h := hz1 hz2 hz3 w
  rw [hf0, LinearMap.zero_apply] at h
  exact (orientationEquiv R n (e'.continuousLinearEquivAt ℝ z.1.1 hz3)).injective
    (h.trans (map_zero _).symm)


end Extension

private theorem bit_le {a b : ℕ} {u v : Bool}
    (h : 2*a + (if u then 1 else 0) ≤ 2*b + (if v then 1 else 0)) : a ≤ b := by
  apply le_of_not_gt
  intro hba
  have hl := Nat.mul_le_mul_left 2 (show b+1 ≤ a from hba)
  rw [Nat.mul_succ] at hl
  have hv : (if v then 1 else 0 : ℕ) ≤ 1 := by
    split
    · exact le_refl _
    · exact Nat.zero_le _
  exact (Nat.not_succ_le_self (2*b+1)) (hl.trans
    ((Nat.le_add_right _ _).trans (h.trans (Nat.add_le_add_left hv _))))

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

section StairFaces

variable {p k : ℕ}

/-- Intersections in the core of the compact cover. Label zero is the
nonpositive orthant, and label j+1 the closed positive j-th half-space. -/
def stepSupport (p k : ℕ) : Set (VFC.Rn p) :=
  {x | (∀ i, x i ≤ 0) ∧ (∀ i : Fin p, i.val < k → 0 ≤ x i)}

theorem stepSupport_top (p : ℕ) : stepSupport p p = {0} := by
  ext x
  constructor
  · intro h
    exact show x = 0 from PiLp.ext fun i => le_antisymm (h.1 i) (h.2 i i.isLt)
  · rintro (rfl : x = 0)
    exact ⟨fun _ => le_rfl,fun _ _ => le_rfl⟩

def stepAxis (i : Fin (p+1)) : VFC.Rn p →ₗ[ℝ] ℝ :=
  Fin.cases 0 (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap) i

def stepSep (i : Fin (p+1)) : VFC.Rn p →ₗ[ℝ] ℝ :=
  (∑ j : Fin p, (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap) - ((p : ℝ)+1) • stepAxis i

theorem stepSep_apply (i : Fin (p+1)) (x : VFC.Rn p) :
    stepSep i x = (∑ j, x j) - ((p : ℝ)+1) * stepAxis i x := by
  simp [stepSep, LinearMap.sum_apply]

theorem stepSep_vertex (i j : Fin (p+1)) (h : j ≠ i) : stepSep i (standardVertices p j) = 1 := by
  rw [stepSep_apply]
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases with
    | zero => exact (h rfl).elim
    | succ i =>
      have hj (a : Fin p) : standardVertices p 0 a = -1 := by
        change EuclideanSpace.proj a (standardVertices p 0) = (-1 : ℝ)
        simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
          EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change (∑ a : Fin p, standardVertices p 0 a) - ((p : ℝ)+1) * standardVertices p 0 i = 1
      simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  | succ j =>
    have hj (a : Fin p) : standardVertices p j.succ a = if a = j then 1 else 0 := by
      simp [standardVertices, EuclideanSpace.single_apply, eq_comm]
    cases i using Fin.cases with
    | zero => simp [hj, stepAxis]
    | succ i =>
      have hne : i ≠ j := fun e => h (congrArg Fin.succ e.symm)
      change (∑ a : Fin p, standardVertices p j.succ a) -
        ((p : ℝ)+1) * standardVertices p j.succ i = 1
      simp [hj, hne]

theorem stepSep_nonpos {i : Fin (p+1)} (hi : i.val ≤ k)
    {x : VFC.Rn p} (hx : x ∈ stepSupport p k) : stepSep i x ≤ 0 := by
  rw [stepSep_apply]
  refine sub_nonpos.mpr (le_trans (Finset.sum_nonpos (fun j _ => hx.1 j))
    (mul_nonneg (by positivity) ?_))
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ j => exact hx.2 j hi

theorem missing_face (t : Fin (k+1) → Fin (p+1)) (i : Fin (p+1)) (hi : ∀ a, t a ≠ i) :
    ∀ x ∈ Set.range (affE (fun a => standardVertices p (t a))), stepSep i x = 1 := by
  rintro _ ⟨u,rfl⟩
  rw [affE_apply, map_sum]
  simp only [map_smul, stepSep_vertex i _ (hi _), smul_eq_mul, mul_one]
  rw [← NNReal.coe_sum, show ∑ a : Fin (k+1), u.val a = 1 from u.property, NNReal.coe_one]

def stepVertices (h : k ≤ p) (i : Fin (k+1)) : VFC.Rn p :=
  standardVertices p (Fin.castLE (Nat.succ_le_succ h) i)

theorem stepVertices_full (p : ℕ) : stepVertices (le_refl p) = standardVertices p := by
  funext i
  exact congrArg (standardVertices p) (Fin.ext rfl)

/-- All faces except the last one miss this support, including the first
face opposite the distinguished vertex. -/
theorem step_face_miss (h : k+1 ≤ p) (i : Fin (k+1)) :
    Set.range ((affE (stepVertices h)).comp (coface k i.castSucc)) ⊆
      (stepSupport p k)ᶜ := by
  rw [affE_comp_coface]
  let e := Fin.castLE (Nat.succ_le_succ h)
  have hi (j : Fin (k+1)) : e (i.castSucc.succAbove j) ≠ e i.castSucc :=
    fun eq => Fin.succAbove_ne i.castSucc j (Fin.ext (congrArg (fun b : Fin (p+1) => b.val) eq))
  intro x hx hs
  have hp := missing_face (fun j => e (i.castSucc.succAbove j)) (e i.castSucc) hi x hx
  exact (not_lt_of_ge (stepSep_nonpos (i := e i.castSucc)
    (show i.val ≤ k from Nat.le_of_lt_succ i.isLt) hs)) (hp.symm ▸ zero_lt_one)

/-- The only face remaining is the previous prefix simplex. -/
theorem step_face_last (h : k+1 ≤ p) :
    (affE (stepVertices h)).comp (coface k (Fin.last (k+1))) =
      affE (stepVertices (Nat.le_of_succ_le h)) := by
  rw [affE_comp_coface]
  apply congrArg affE
  funext i
  rw [Fin.succAbove_last]
  exact congrArg (standardVertices p) (Fin.ext rfl)


theorem step_extra_miss (h : k ≤ p) (j : Fin p) (hj : k ≤ j.val) :
    Set.range (affE (stepVertices h)) ⊆ {x | x ∈ stepSupport p 0 ∧ 0 ≤ x j}ᶜ := by
  let e := Fin.castLE (Nat.succ_le_succ h)
  have hne (a : Fin (k+1)) : e a ≠ j.succ := by
    intro ha
    have he : a.val = j.val+1 := congrArg Fin.val ha
    omega
  rintro x hx ⟨hx₀,hxj⟩
  have h1 := missing_face e j.succ hne x hx
  rw [stepSep_apply] at h1
  have h2 : stepAxis j.succ x = x j := rfl
  have h3 : (∑ i, x i) ≤ 0 := Finset.sum_nonpos (fun i _ => hx₀.1 i)
  rw [h2] at h1
  have h4 : 0 ≤ ((p : ℝ)+1) * x j := mul_nonneg (by positivity) hxj
  linarith

/-- The projection of the boundary to the prescribed relative group is
exactly the last face, with its usual simplicial sign. -/
theorem step_boundary (R : Type) [CommRing R] (h : k+1 ≤ p) :
    let C := HA.singularPair R (stepSupport p k)ᶜ
    let P := HA.singularPairProj R (stepSupport p k)ᶜ
    (C.d (k+1) k).hom (((P.f (k+1)).hom (single R (affE (stepVertices h)) 1))) =
      (-1 : R)^(k+1) • (P.f k).hom
        (single R (affE (stepVertices (Nat.le_of_succ_le h))) 1) := by
  intro C P
  have e (t : HA.singularChain R (VFC.Rn p) (k+1)) :
      (C.d (k+1) k).hom ((P.f (k+1)).hom t) = (P.f k).hom (bd R k t) :=
    ConcreteCategory.congr_hom (P.comm (k+1) k) t
  rw [e, bd_single, Fin.sum_univ_castSucc, map_add, map_sum, Finset.sum_eq_zero, zero_add,
    map_smul, step_face_last]
  · rfl
  · intro i _
    have hz : (P.f k).hom (single R ((affE (stepVertices h)).comp (coface k i.castSucc)) 1) = 0 :=
      (proj_eq_zero_iff R _ _ _).mpr (single_mem R _ (step_face_miss h i) 1)
    rw [map_smul, hz, smul_zero]

/-- On the top intersection this is the very simplex chosen for the
model orientation, including degree zero. -/
theorem step_standard (R : Type) [CommRing R] (p : ℕ) :
    let C := HA.singularPair R ({0}ᶜ : Set (VFC.Rn p))
    let P := HA.singularPairProj R ({0}ᶜ : Set (VFC.Rn p))
    ∃ a : C.cycles p, (C.iCycles p).hom a =
        (P.f p).hom (single R (affE (stepVertices (le_refl p))) 1) ∧
      (C.homologyπ p).hom a = HA.relCast R (vectorOrientation_eq R p (VFC.Rn p))
        (standardGenerator R p) := by
  intro C P
  rw [stepVertices_full]
  refine ⟨Classical.choose (exists_standardCycle R p),
    (Classical.choose_spec (exists_standardCycle R p)).1, ?_⟩
  unfold standardGenerator
  rfl'

end StairFaces

section StairSign

/-- The coefficient of the top simplex in a staircase with vertical
differential (-1)^k d in column k and the usual simplicial boundary. -/
def stairSign (k : ℕ) : ℤˣ := (-1)^(k*(k+1)/2)

theorem stairSign_zero : stairSign 0 = 1 := rfl

theorem stairSign_succ (k : ℕ) :
    stairSign (k+1) = (-1)^(k+1) * stairSign k := by
  have h : (k+1)*(k+1+1)/2 = k+1 + k*(k+1)/2 := by
    rw [show (k+1)*(k+1+1) = (k+1)*2 + k*(k+1) by ring]
    rw [mul_comm (k+1) 2, Nat.mul_add_div (by decide : 2 > 0)]
  unfold stairSign
  rw [h, pow_add]

/-- The cochain one degree below the comparison carries coefficient
minus the sign in its column. The last boundary face has index k+1. -/
theorem stairSign_vertical (k : ℕ) :
    (-1 : ℤˣ)^k * (-1 : ℤˣ)^(k+1) * (-stairSign k) = stairSign k := by
  rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    neg_one_mul, neg_neg]

theorem stairSign_cancel (k : ℕ) :
    ((-1 : ℤˣ)^(k+1) * (-stairSign k) : ℤˣ).val +
      ((-1 : ℤˣ)^(k+1) * (-1 : ℤˣ)^(k+1+1) * (-stairSign (k+1)) : ℤˣ).val = (0 : ℤ) := by
  rw [stairSign_vertical, mul_neg, ← stairSign_succ]
  simp

end StairSign

section StairBox
open ImplicitAtlas (KSet CompactCover)

variable {p k : ℕ}

def stairBox (p : ℕ) (a : ℝ) : Set (VFC.Rn p) := {x | ∀ i, x i ∈ Set.Icc (-a) a}

def stairInterior (p : ℕ) (a : ℝ) : Set (VFC.Rn p) := {x | ∀ i, x i ∈ Set.Ioo (-a) a}

theorem stairBox_compact (p : ℕ) (a : ℝ) : IsCompact (stairBox p a) := by
  let f : (Fin p → ℝ) → VFC.Rn p := (EuclideanSpace.equiv (Fin p) ℝ).symm
  have hf : Continuous f := by
    exact (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous
  have he : stairBox p a = f '' Set.Icc (fun _ => -a) (fun _ => a) := by
    ext x
    exact ⟨fun hx => ⟨fun i => x i, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩,
      by rintro ⟨u, hu, rfl⟩; exact fun i => ⟨hu.1 i, hu.2 i⟩⟩
  rw [he]
  exact isCompact_Icc.image hf

theorem stairInterior_open (p : ℕ) (a : ℝ) : IsOpen (stairInterior p a) := by
  rw [show stairInterior p a = ⋂ i : Fin p,
       (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-a) a by ext; simp [stairInterior]]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

theorem step_range_box (h : k ≤ p) :
    Set.range (affE (stepVertices h)) ⊆ stairBox p 1 := by
  have hv (j : Fin (p+1)) (i : Fin p) : standardVertices p j i ∈ Set.Icc (-1 : ℝ) 1 := by
    cases j using Fin.cases with
    | zero =>
      change EuclideanSpace.proj i (standardVertices p 0) ∈ Set.Icc (-1 : ℝ) 1
      simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
        EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    | succ j =>
      by_cases e : i = j
      · simp [standardVertices, e, EuclideanSpace.single_apply]
      · simp [standardVertices, e, Ne.symm e, EuclideanSpace.single_apply]
  intro x hx i
  have hc : Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  exact affE_range_subset _ hc (fun j => hv (Fin.castLE (Nat.succ_le_succ h) j) i) hx

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

/-- Labels 0 through p come first. Then the negative collars and the exterior. -/
abbrev StairLabel (p : ℕ) := Fin (p+1) ⊕ Option (Fin p)

def centralPiece (i : Fin (p+1)) : Set (VFC.Rn p) :=
  Fin.cases (stairBox p 2 ∩ stepSupport p 0)
    (fun j => stairBox p 3 ∩ {x | 0 ≤ x j}) i

theorem centralPiece_compact (i : Fin (p+1)) : IsCompact (centralPiece i) := by
  cases i using Fin.cases with
  | zero =>
    have he : stepSupport p 0 = ⋂ j : Fin p, {x : VFC.Rn p | x j ≤ 0} := by
      ext
      simp [stepSupport]
    change IsCompact (stairBox p 2 ∩ stepSupport p 0)
    rw [he]
    exact (stairBox_compact _ _).inter_right (isClosed_iInter fun j =>
      isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const)
  | succ i =>
    exact (stairBox_compact _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

include hf in
def stairPiece : StairLabel p → KSet X
  | .inl a => ⟨f '' centralPiece a, (centralPiece_compact a).image f.continuous⟩
  | .inr (.some i) => ⟨f '' (stairBox p 3 ∩ {x | x i ≤ -2}),
      ((stairBox_compact p 3).inter_right
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)).image
          f.continuous⟩
  | .inr .none => ⟨(f '' stairInterior p 3)ᶜ,
      (hf.isOpenMap _ (stairInterior_open p 3)).isClosed_compl.isCompact⟩

omit [T2Space X] in
include hf in
theorem stair_covering (x : X) : ∃ i, x ∈ (stairPiece f hf i).1 := by
  by_cases he : x ∈ f '' stairInterior p 3
  · obtain ⟨y,hy,rfl⟩ := he
    have hy' : y ∈ stairBox p 3 := fun i => ⟨(hy i).1.le, (hy i).2.le⟩
    by_cases hp : ∃ i, 0 ≤ y i
    · obtain ⟨i,hi⟩ := hp
      exact ⟨.inl i.succ, y, ⟨hy',hi⟩, rfl⟩
    push_neg at hp
    by_cases hn : ∃ i, y i ≤ -2
    · obtain ⟨i,hi⟩ := hn
      exact ⟨.inr (.some i), y, ⟨hy',hi⟩, rfl⟩
    push_neg at hn
    exact ⟨.inl 0, y, ⟨fun i => ⟨(hn i).le, le_trans (hp i).le (by norm_num)⟩,
      fun i => (hp i).le, fun i hi => (Nat.not_lt_zero _ hi).elim⟩, rfl⟩
  · exact ⟨.inr .none, he⟩

include hf in
def stairCover : CompactCover X ((p+1)+(p+1)) where
  piece i := stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p)).toFun
    (finSumFinEquiv.symm i))
  cover x := by
    obtain ⟨i,hi⟩ := stair_covering f hf x
    let e : Fin ((p+1)+(p+1)) ≃ StairLabel p :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
    refine ⟨e.symm i, ?_⟩
    change x ∈ (stairPiece f hf (e (e.symm i))).1
    rwa [e.apply_symm_apply]

omit [T2Space X] in
include hf in
theorem stair_outer_avoids (h : k ≤ p) (i : Option (Fin p)) :
    Set.range (f.comp (affE (stepVertices h))) ⊆ (stairPiece f hf (.inr i)).1ᶜ := by
  rintro x ⟨u,rfl⟩ hi
  have hu := step_range_box h (Set.mem_range_self u)
  cases i with
  | none =>
    apply hi
    refine ⟨_, ?_, rfl⟩
    intro j
    exact ⟨lt_of_lt_of_le (by norm_num) (hu j).1, lt_of_le_of_lt (hu j).2 (by norm_num)⟩
  | some i =>
    obtain ⟨y,⟨_,hy⟩,he⟩ := hi
    have e : y = affE (stepVertices h) u := hf.injective he
    subst y
    exact (not_lt_of_ge hy) (lt_of_lt_of_le (by norm_num) (hu i).1)

omit [T2Space X] in
include hf in
theorem stair_outer_zero :
    Disjoint (stairPiece f hf (.inl 0)).1 (stairPiece f hf (.inr .none)).1 := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,⟨hu,_⟩,rfl⟩ he
  apply he
  refine ⟨_, ?_, rfl⟩
  intro i
  exact ⟨lt_of_lt_of_le (by norm_num) (hu i).1, lt_of_le_of_lt (hu i).2 (by norm_num)⟩

omit [T2Space X] in
include hf in
theorem stair_top_point :
    {x : X | ∀ a : Fin (p+1), x ∈ (stairPiece f hf (.inl a)).1} = {f 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, ⟨_,hy⟩, rfl⟩ := hx 0
    have h : y ∈ stepSupport p p := by
      refine ⟨hy.1, ?_⟩
      intro i _
      obtain ⟨z,⟨_,hz⟩,he⟩ := hx i.succ
      exact hf.injective he ▸ hz
    rw [stepSupport_top] at h
    exact congrArg f (show y = 0 from h)
  · rintro (rfl : x = f 0) a
    cases a using Fin.cases with
    | zero =>
      exact ⟨0, ⟨by simp [stairBox], by simp [stepSupport]⟩, rfl⟩
    | succ i => exact ⟨0,⟨by simp [stairBox],by simp⟩,rfl⟩


def stairIdx (p : ℕ) : Fin (p+1) → Fin ((p+1)+(p+1)) :=
  fun i => finSumFinEquiv (.inl i)

def stairFaces (p k : ℕ) : Finset (Fin ((p+1)+(p+1))) :=
  (Finset.univ.filter (fun i : Fin (p+1) => i.val ≤ k)).image (stairIdx p)

theorem stairIdx_mono (p : ℕ) : StrictMono (stairIdx p) :=
  fun _ _ h => h

theorem stairFaces_card (h : k ≤ p) : (stairFaces p k).card = k+1 := by
  have he : Finset.univ.filter (fun i : Fin (p+1) => i.val ≤ k) =
      Finset.Iic (⟨k, Nat.lt_succ_of_le h⟩ : Fin (p+1)) := by
    ext
    simp [Fin.le_def]
  rw [stairFaces, Finset.card_image_of_injective _ (stairIdx_mono _).injective, he,
    Fin.card_Iic]

omit [T2Space X] in
include hf in
theorem stair_idx_piece (i : Fin (p+1)) :
    (stairCover f hf).piece (stairIdx p i) = stairPiece f hf (.inl i) := by
  change stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
    (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

include hf in
theorem stair_overlap (k : ℕ) :
    ((stairCover f hf).overlap (stairFaces p k)).1 =
      f '' (stairBox p 2 ∩ stepSupport p k) := by
  ext x
  constructor
  · intro hx
    have ha (i : Fin (p+1)) (hi : i.val ≤ k) : x ∈ (stairPiece f hf (.inl i)).1 := by
      rw [← stair_idx_piece]
      exact hx _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    obtain ⟨y,⟨hb,hy⟩,rfl⟩ := ha 0 (Nat.zero_le _)
    refine ⟨y,⟨hb,hy.1,?_⟩,rfl⟩
    intro i hi
    obtain ⟨z,⟨_,hz⟩,he⟩ := ha i.succ hi
    exact hf.injective he ▸ hz
  · rintro ⟨y,⟨hb,hy⟩,rfl⟩ a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [stair_idx_piece]
    cases i using Fin.cases with
    | zero => exact ⟨y,⟨hb,hy.1, fun _ h => (Nat.not_lt_zero _ h).elim⟩, rfl⟩
    | succ i =>
      refine ⟨y,⟨?_,hy.2 i (Finset.mem_filter.mp hi).2⟩,rfl⟩
      intro j
      exact ⟨le_trans (by norm_num) (hb j).1, le_trans (hb j).2 (by norm_num)⟩

end StairBox

section StairGeometry
open ImplicitAtlas (KSet CompactCover)
variable {p k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

theorem stairIdx_mem (i : Fin (p+1)) :
    stairIdx p i ∈ stairFaces p k ↔ i.val ≤ k := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    exact (stairIdx_mono p).injective e ▸ (Finset.mem_filter.mp ha).2
  · intro hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

def stairNext (h : k < p) := stairIdx p ⟨k+1, Nat.succ_lt_succ h⟩

theorem stairNext_gt (h : k < p) : ∀ i ∈ stairFaces p k, i < stairNext h := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  exact stairIdx_mono p (show a < (⟨k+1,Nat.succ_lt_succ h⟩ : Fin (p+1)) from
    Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)

theorem stairNext_insert (h : k < p) :
    stairFaces p (k+1) = insert (stairNext h) (stairFaces p k) := by
  ext i
  rw [Finset.mem_insert]
  constructor
  · intro hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    rcases (Finset.mem_filter.mp ha).2.lt_or_eq with e | e
    · exact .inr ((stairIdx_mem _).mpr (Nat.le_of_lt_succ e))
    · exact .inl (congrArg (stairIdx p) (Fin.ext e))
  · rintro (rfl|hi)
    · exact (stairIdx_mem _).mpr le_rfl
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (stairIdx_mem _).mpr (Nat.le.step (Finset.mem_filter.mp ha).2)

include hf in
theorem stair_miss_extra (h : k < p)
    (b : Fin ((p+1)+(p+1))) (hb : b ∉ stairFaces p k) (hba : b ≠ stairNext h) :
    Set.range (f.comp (affE (stepVertices h))) ⊆
      ((stairCover f hf).overlap (insert b (stairFaces p k))).1ᶜ := by
  rintro _ ⟨u,rfl⟩ hw
  have hpiece := hw b (Finset.mem_insert_self _ _)
  have hx : f (affE (stepVertices h) u) ∈ ((stairCover f hf).overlap (stairFaces p k)).1 :=
    fun a ha => hw a (Finset.mem_insert_of_mem ha)
  rw [stair_overlap] at hx
  obtain ⟨y,⟨_,hy⟩,he⟩ := hx
  have hy' := hf.injective he
  subst y
  obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective b
  cases v with
  | inr i =>
    change f (affE (stepVertices h) u) ∈
      (stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
        (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))).1 at hpiece
    rw [Equiv.symm_apply_apply] at hpiece
    exact stair_outer_avoids f hf h (finSuccEquiv p i) (Set.mem_range_self u) hpiece
  | inl a =>
    have hne : ¬a.val ≤ k := fun ha => hb ((stairIdx_mem _).mpr ha)
    have hn : a.val ≠ k+1 := fun ha => hba (congrArg (stairIdx p) (Fin.ext ha))
    cases a using Fin.cases with
    | zero => exact hne (Nat.zero_le _)
    | succ j =>
      have hj : k+1 ≤ j.val := by
        change ¬j.val+1 ≤ k at hne
        change j.val+1 ≠ k+1 at hn
        omega
      change f (affE (stepVertices h) u) ∈ ((stairCover f hf).piece (stairIdx p j.succ)).1 at hpiece
      rw [stair_idx_piece] at hpiece
      obtain ⟨z,⟨_,hz⟩,hez⟩ := hpiece
      have hez' := hf.injective hez
      subst z
      exact step_extra_miss h j hj (Set.mem_range_self u)
        ⟨⟨hy.1,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,hz⟩

include hf in
theorem stair_pair_map (k : ℕ) : Set.MapsTo f (stepSupport p k)ᶜ
    ((stairCover f hf).overlap (stairFaces p k)).1ᶜ := by
  intro x hx hy
  rw [stair_overlap] at hy
  obtain ⟨y,⟨_,hs⟩,he⟩ := hy
  exact hx (hf.injective he ▸ hs)

end StairGeometry

section StepPair
variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p k : ℕ}

def pairSimplex (R : Type) [CommRing R] (K : Set X) (u : C(Pt k, X)) :
    (HA.singularPair R Kᶜ).X k :=
  ((HA.singularPairProj R Kᶜ).f k).hom (single R u 1)

theorem pairSimplex_miss (K : Set X) (u : C(Pt k, X)) (hu : Set.range u ⊆ Kᶜ) :
    pairSimplex R K u = 0 := by
  let u' : C(Pt k, ↥(Kᶜ : Set X)) := ⟨fun x => ⟨u x, hu ⟨x,rfl⟩⟩,u.continuous.subtype_mk _⟩
  let i : C(↥(Kᶜ : Set X), X) := ⟨Subtype.val,continuous_subtype_val⟩
  have h : single R u 1 ∈ LinearMap.ker ((HA.singularPairProj R Kᶜ).f k).hom' := by
    rw [HA.singularPairProj_ker_eq_range]
    refine ⟨single R u' 1, ?_⟩
    change push R k i (single R u' 1) = single R u 1
    rw [push_single]
    rfl
  exact h

theorem pairSimplex_map (K : Set X) (L : Set Y) (g : C(X,Y)) (hg : Set.MapsTo g Kᶜ Lᶜ)
    (u : C(Pt k, X)) :
    ((HA.pairMap R Kᶜ Lᶜ g hg).f k).hom (pairSimplex R K u) =
      pairSimplex R L (g.comp u) := by
  have h : ((HA.pairMap R Kᶜ Lᶜ g hg).f k).hom (pairSimplex R K u) =
      ((HA.singularPairProj R Lᶜ).f k).hom (push R k g (single R u 1)) :=
    ConcreteCategory.congr_hom
      (congrArg (fun r => r.f k) (HA.pairMap_proj R Kᶜ Lᶜ g hg)) (single R u 1)
  rw [h,push_single]
  rfl

variable [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

include hf in
theorem stair_boundary (h : k < p) :
    let K := ((stairCover f hf).overlap (stairFaces p k)).1
    ((HA.singularPair R Kᶜ).d (k+1) k).hom
        (pairSimplex R K (f.comp (affE (stepVertices (k := k+1) h)))) =
      (-1 : R)^(k+1) • pairSimplex R K
        (f.comp (affE (stepVertices (Nat.le_of_lt h)))) := by
  intro K
  let g := HA.pairMap R (stepSupport p k)ᶜ Kᶜ f (stair_pair_map f hf k)
  have hb := congrArg (g.f k).hom (step_boundary R h)
  have he (a) : ((HA.singularPair R Kᶜ).d (k+1) k).hom ((g.f (k+1)).hom a) =
      (g.f k).hom (((HA.singularPair R (stepSupport p k)ᶜ).d (k+1) k).hom a) :=
    ConcreteCategory.congr_hom (g.comm (k+1) k) a
  rw [← pairSimplex_map _ _ _ (stair_pair_map f hf k),
    ← pairSimplex_map _ _ _ (stair_pair_map f hf k)]
  erw [he, hb, map_smul]
  rfl

include hf in
theorem stair_miss_proj (h : k < p)
    (b : Fin ((p+1)+(p+1))) (hb : b ∉ stairFaces p k) (hba : b ≠ stairNext h) :
    pairSimplex R ((stairCover f hf).overlap (insert b (stairFaces p k))).1
      (f.comp (affE (stepVertices (k := k+1) h))) = 0 :=
  pairSimplex_miss _ _ (stair_miss_extra f hf h b hb hba)

end StepPair
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full ImplicitAtlas.Full.HA.CompactCech
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

section Sparse

variable {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {m : ℕ} (C : CompactCover X m) (F : HA.KComplex R X)

abbrev wholeK (X : Type) [TopologicalSpace X] [CompactSpace X] : KSet X :=
  ⟨Set.univ, isCompact_univ⟩

def colRes (S : Finset (Fin m)) (i : ℤ) (z : (F.obj (wholeK X)).X i) :
    (F.obj (C.overlap S)).X i :=
  ((F.res (wholeK X) (C.overlap S) (Set.subset_univ _)).f i).hom z

def sparse (k : ℕ) (S : Finset (Fin m)) (i : ℤ) (z : (F.obj (wholeK X)).X i) :
    HA.CompactCech.CechColumn C F k i :=
  fun T => if T.val = S then colRes C F T.val i z else 0

theorem sparse_face (k : ℕ) (S : Finset (Fin m)) (i : ℤ) (z : (F.obj (wholeK X)).X i)
    (T : {T : Finset (Fin m) // T.card = k+2}) :
    HA.CompactCech.cechHorizontal C F k i (sparse C F k S i z) T =
      ∑ a : ↥T.val, if T.val.erase a.val = S then
        ((-1 : R)^(T.val.filter (fun b => b < a.val)).card) • colRes C F T.val i z
      else 0 := by
  unfold HA.CompactCech.cechHorizontal
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold sparse
  dsimp only
  split_ifs
  · unfold colRes HA.CompactCech.compactFaceRes
    rw [show ((F.res (C.overlap (T.val.erase a.val)) (C.overlap T.val)
          (C.overlap_antitone (Finset.erase_subset _ _))).f i)
        (((F.res (wholeK X) (C.overlap (T.val.erase a.val)) (Set.subset_univ _)).f i).hom z) =
        ((F.res (wholeK X) (C.overlap T.val) (Set.subset_univ _)).f i).hom z from
        HA.CompactCech.CechRefineAux.res_res F _ _ i z]
    rfl
  · rw [map_zero,smul_zero]

theorem sparse_horizontal (k : ℕ) (S : Finset (Fin m)) (hs : S.card = k+1)
    (a : Fin m) (ha : ∀ j ∈ S, j < a) (i : ℤ) (z : (F.obj (wholeK X)).X i)
    (hmiss : ∀ b ∉ S, b ≠ a → colRes C F (insert b S) i z = 0) :
    HA.CompactCech.cechHorizontal C F k i (sparse C F k S i z) =
      (-1 : R)^(k+1) • sparse C F (k+1) (insert a S) i z := by
  funext T
  rw [sparse_face]
  have hna : a ∉ S := fun h => lt_irrefl _ (ha _ h)
  by_cases h : T.val = insert a S
  · let a' : ↥T.val := ⟨a, h.symm ▸ Finset.mem_insert_self _ _⟩
    rw [Finset.sum_eq_single a']
    · have he : T.val.erase a'.val = S := by
        change T.val.erase a = S
        rw [h, Finset.erase_insert hna]
      have hf : T.val.filter (fun b => b < a'.val) = S := by
        change T.val.filter (fun b => b < a) = S
        ext b
        rw [h, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun hb => hb.1.resolve_left (ne_of_lt hb.2), fun hb => ⟨.inr hb, ha _ hb⟩⟩
      rw [if_pos he, hf, hs, Pi.smul_apply, sparse, if_pos h]
    · intro b _ hba
      apply if_neg
      intro he
      have hm : a ∈ T.val.erase b.val :=
        Finset.mem_erase.mpr ⟨fun e => hba (Subtype.ext e.symm), a'.property⟩
      exact hna (he ▸ hm)
    · intro he
      exact (he (Finset.mem_univ _)).elim
  · rw [Pi.smul_apply, sparse, if_neg h, smul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with he
    · have hb : b.val ∉ S := he ▸ Finset.not_mem_erase _ _
      have ht : insert b.val S = T.val := by
        rw [← he, Finset.insert_erase b.property]
      have hz := hmiss b.val hb (fun e => h (ht.symm.trans (by rw [e])))
      rw [ht] at hz
      rw [hz, smul_zero]
    · rfl

theorem sparse_vertical (k : ℕ) (S : Finset (Fin m)) (i j : ℤ)
    (z : (F.obj (wholeK X)).X i) :
    (fun T => (F.obj (C.overlap T.val)).d i j (sparse C F k S i z T)) =
      sparse C F k S j ((F.obj (wholeK X)).d i j z) := by
  funext T
  unfold sparse
  split_ifs
  · exact HA.CompactCech.CechRefineAux.res_comm F _ _ _ i j z
  · exact map_zero _

theorem sparse_local (k : ℕ) (S : Finset (Fin m)) (i : ℤ)
    (z y : (F.obj (wholeK X)).X i) (r : R)
    (he : colRes C F S i z = r • colRes C F S i y) :
    sparse C F k S i z = r • sparse C F k S i y := by
  funext T
  rw [Pi.smul_apply]
  unfold sparse
  split_ifs with h
  · subst S
    exact he
  · exact (smul_zero _).symm


def signedCol (p : ℕ) (q : ℤ) (B : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechGraded C F q :=
  fun k => if k < p then (-((stairSign k).val : R)) • B k else 0

def selectCol (k : ℕ) (q : ℤ) (A : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechGraded C F q :=
  fun l => if l = k then A l else 0

theorem column_smul (k : ℕ) {i j : ℤ} (e : i = j) (x : HA.CompactCech.CechColumn C F k i) (r : R) :
    cast (congrArg (HA.CompactCech.CechColumn C F k) e) (r • x) =
      r • cast (congrArg (HA.CompactCech.CechColumn C F k) e) x := by
  subst j
  rfl

theorem column_zero (k : ℕ) {i j : ℤ} (e : i = j) :
    cast (congrArg (HA.CompactCech.CechColumn C F k) e) 0 = 0 := by
  subst j
  rfl

def stepH (q : ℤ) (k : ℕ) (B : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechColumn C F (k+1) (q+1-(k+1:ℕ)) :=
  cast (congrArg (HA.CompactCech.CechColumn C F (k+1)) (show q-k = q+1-((k+1 : ℕ):ℤ) by omega))
    (HA.CompactCech.cechHorizontal C F k (q-k) (B k))

def stepV (q : ℤ) (k : ℕ) (B : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechColumn C F k (q+1-k) :=
  fun T => (F.obj (C.overlap T.val)).d (q-k) (q+1-k) (B k T)

theorem stepH_signed (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) :
    stepH C F q k (signedCol C F p q B) =
      if k < p then (-((stairSign k).val : R)) • stepH C F q k B else 0 := by
  unfold stepH signedCol
  split_ifs
  · rw [map_smul, column_smul C F _ (show q-k = q+1-((k+1:ℕ):ℤ) by omega)]
  · rw [map_zero, column_zero C F _ (show q-k = q+1-((k+1:ℕ):ℤ) by omega)]

theorem stepV_signed (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) :
    stepV C F q k (signedCol C F p q B) =
      if k < p then (-((stairSign k).val : R)) • stepV C F q k B else 0 := by
  unfold stepV signedCol
  split_ifs
  · funext T
    simp only [Pi.smul_apply, map_smul]
  · funext T
    simp only [Pi.zero_apply, map_zero]

theorem stepH_elim (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) (A : HA.CompactCech.CechGraded C F (q+1))
    (h : k < p → stepH C F q k B = (-1 : R)^(k+1) • A (k+1)) :
    stepH C F q k (signedCol C F p q B) =
      if k < p then -(((stairSign (k+1)).val : R) • A (k+1)) else 0 := by
  rw [stepH_signed]
  split_ifs with hk
  · rw [h hk, stairSign_succ, smul_smul, neg_mul, mul_comm, neg_smul]
    simp
  · rfl

theorem stepV_elim (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) (A : HA.CompactCech.CechGraded C F (q+1))
    (h : k < p → stepV C F q k B = (-1 : R)^(k+1) • A k) :
    (-1 : R)^k • stepV C F q k (signedCol C F p q B) =
      if k < p then ((stairSign k).val : R) • A k else 0 := by
  rw [stepV_signed]
  split_ifs with hk
  · rw [h hk, smul_smul, smul_smul]
    have e : (-1 : R)^k * (-((stairSign k).val : R) * (-1 : R)^(k+1)) =
        ((stairSign k).val : R) := by
      rw [mul_comm (-((stairSign k).val : R)), ← mul_assoc, pow_succ,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, neg_one_mul, neg_neg]
    rw [mul_assoc, e]
  · exact smul_zero _

/-- Collapse all columns at once. The boundary at column 0 and the
zeroth-cycle representative at column p are the only terms left. -/
theorem sparse_total (q : ℤ) (p : ℕ) (B : HA.CompactCech.CechGraded C F q) (A : HA.CompactCech.CechGraded C F (q+1))
    (hH : ∀ k < p, stepH C F q k B = (-1 : R)^(k+1) • A (k+1))
    (hV : ∀ k < p, stepV C F q k B = (-1 : R)^(k+1) • A k) :
    ((HA.CompactCech.compactTotal C F).d q (q+1)).hom (signedCol C F p q B) =
      selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A := by
  rw [HA.CompactCech.cechTotal_d]
  change HA.CompactCech.cechD C F q (signedCol C F p q B) =
    (selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A :
      HA.CompactCech.CechGraded C F (q+1))
  funext k
  rw [Pi.sub_apply, Pi.smul_apply]
  cases k with
  | zero =>
    have he : HA.CompactCech.cechD C F q (signedCol C F p q B) 0 =
        (-1 : R)^0 • stepV C F q 0 (signedCol C F p q B) := by
      rw [pow_zero,one_smul]
      exact funext (HA.CompactCech.cechD_zero C F q _)
    rw [he, stepV_elim C F q p 0 B A (hV 0)]
    cases p <;> simp [selectCol, stairSign_zero]
  | succ k =>
    have he : HA.CompactCech.cechD C F q (signedCol C F p q B) (k+1) =
        stepH C F q k (signedCol C F p q B) +
        (-1 : R)^(k+1) • stepV C F q (k+1) (signedCol C F p q B) :=
      HA.CompactCech.cechD_succ C F q _ k
    rw [he, stepH_elim C F q p k B A (hH k), stepV_elim C F q p (k+1) B A (hV _)]
    rcases lt_trichotomy (k+1) p with h | h | h
    · simp [selectCol, h, lt_trans (Nat.lt_succ_self k) h, h.ne]
    · subst p
      simp [selectCol]
    · simp [selectCol, h.ne', not_lt.mpr (Nat.le_of_lt_succ h), not_lt.mpr h.le]

end Sparse

section StairAssembly

variable {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {m : ℕ} (C : CompactCover X m) (F : HA.KComplex R X)

def relocate {i j : ℤ} (e : i = j) (z : (F.obj (wholeK X)).X i) :
    (F.obj (wholeK X)).X j := by
  subst j
  exact z

theorem relocate_sparse {i j : ℤ} (e : i = j) (z : (F.obj (wholeK X)).X i)
    (k : ℕ) (S : Finset (Fin m)) :
    cast (congrArg (HA.CompactCech.CechColumn C F k) e) (sparse C F k S i z) =
      sparse C F k S j (relocate F e z) := by
  subst j
  rfl

omit [T2Space X] in
theorem relocate_return {i j : ℤ} (e : i = j) (z : (F.obj (wholeK X)).X i) :
    relocate F e.symm (relocate F e z) = z := by
  subst j
  rfl

def nextPiece (q : ℤ) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (k : ℕ) : (F.obj (wholeK X)).X (q-k) :=
  relocate F (by omega) (z (k+1))

def stepColumns (q : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q-k)) :
    HA.CompactCech.CechGraded C F q := fun k => sparse C F k (S k) (q-k) (z k)

theorem stepColumns_h (q : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (k : ℕ) (hs : (S k).card = k+1)
    (a : Fin m) (ha : ∀ j ∈ S k, j < a) (he : S (k+1) = insert a (S k))
    (hmiss : ∀ b ∉ S k, b ≠ a → colRes C F (insert b (S k)) (q-k) (nextPiece F q z k) = 0) :
    stepH C F q k (stepColumns C F q S (nextPiece F q z)) =
      (-1 : R)^(k+1) • stepColumns C F (q+1) S z (k+1) := by
  unfold stepH stepColumns
  rw [sparse_horizontal C F k (S k) hs a ha _ _ hmiss, column_smul C F _ (show q-k = q+1-((k+1:ℕ):ℤ) by omega), relocate_sparse C F (show q-k = q+1-((k+1:ℕ):ℤ) by omega), ← he]
  unfold nextPiece
  rw [relocate_return]

theorem stepColumns_v (q : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (k : ℕ)
    (h : colRes C F (S k) (q+1-k) ((F.obj (wholeK X)).d (q-k) (q+1-k) (nextPiece F q z k)) =
      (-1 : R)^(k+1) • colRes C F (S k) (q+1-k) (z k)) :
    stepV C F q k (stepColumns C F q S (nextPiece F q z)) =
      (-1 : R)^(k+1) • stepColumns C F (q+1) S z k := by
  unfold stepV stepColumns
  rw [sparse_vertical]
  exact sparse_local C F _ _ _ _ _ _ h

theorem stepColumns_total (q : ℤ) (p : ℕ) (S : ℕ → Finset (Fin m))
    (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (hgeom : ∀ k < p, (S k).card = k+1 ∧ ∃ a : Fin m, (∀ j ∈ S k, j < a) ∧
      S (k+1) = insert a (S k) ∧
      ∀ b ∉ S k, b ≠ a → colRes C F (insert b (S k)) (q-k) (nextPiece F q z k) = 0)
    (hbd : ∀ k < p,
      colRes C F (S k) (q+1-k) ((F.obj (wholeK X)).d (q-k) (q+1-k) (nextPiece F q z k)) =
        (-1 : R)^(k+1) • colRes C F (S k) (q+1-k) (z k)) :
    let A := stepColumns C F (q+1) S z
    let B := stepColumns C F q S (nextPiece F q z)
    ((HA.CompactCech.compactTotal C F).d q (q+1)).hom (signedCol C F p q B) =
      selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A := by
  intro A B
  apply sparse_total
  · intro k hk
    obtain ⟨hs,a,ha,he,hmiss⟩ := hgeom k hk
    exact stepColumns_h C F q S z k hs a ha he hmiss
  · exact fun k hk => stepColumns_v C F q S z k (hbd k hk)

end StairAssembly

section RegradeStep

open ImplicitAtlas (KSet CompactCover chainIndex)
variable (q : ℤ) {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {k p m : ℕ}

omit [CompactSpace X] [T2Space X] in
def degLift (R : Type) [CommRing R] (K : KSet X) (k : ℕ) {i : ℤ}
    (e : (chainIndex (q+1)).f k = i) :
    (HA.singularPair R K.1ᶜ).X k ⟶ ((HA.supportKComplex R (q+1) X).obj K).X i :=
  ((HA.singularPair R K.1ᶜ).extendXIso (chainIndex (q+1)) e).inv

omit [CompactSpace X] [T2Space X] in
theorem degLift_natural (K L : KSet X) (h : L.1 ⊆ K.1) {i : ℤ}
    (e : (chainIndex (q+1)).f k = i) (u : C(Pt k,X)) :
    (((HA.supportKComplex R (q+1) X).res K L h).f i).hom
      ((degLift q R K k e).hom (pairSimplex R K.1 u)) =
        (degLift q R L k e).hom (pairSimplex R L.1 u) := by
  let g := HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X) (fun x hx hl => hx (h hl))
  have hn : degLift q R K k e ≫ (HomologicalComplex.extendMap g (chainIndex (q+1))).f i =
      g.f k ≫ degLift q R L k e := by
    unfold degLift
    rw [HomologicalComplex.extendMap_f g (chainIndex (q+1)) e, Iso.inv_hom_id_assoc]
  have hm : (g.f k).hom (pairSimplex R K.1 u) = pairSimplex R L.1 u :=
    pairSimplex_map K.1 L.1 (ContinuousMap.id X) _ u
  exact (ConcreteCategory.congr_hom hn (pairSimplex R K.1 u)).trans (congrArg _ hm)

omit [CompactSpace X] [T2Space X] in
theorem degLift_d (K : KSet X) {i j : ℤ}
    (e : (chainIndex (q+1)).f (k+1) = i) (e' : (chainIndex (q+1)).f k = j)
    (z : (HA.singularPair R K.1ᶜ).X (k+1)) :
    (((HA.supportKComplex R (q+1) X).obj K).d i j).hom ((degLift q R K (k+1) e).hom z) =
      (degLift q R K k e').hom (((HA.singularPair R K.1ᶜ).d (k+1) k).hom z) := by
  have hn : degLift q R K (k+1) e ≫
      ((HA.singularPair R K.1ᶜ).extend (chainIndex (q+1))).d i j =
        (HA.singularPair R K.1ᶜ).d (k+1) k ≫ degLift q R K k e' := by
    unfold degLift
    rw [HomologicalComplex.extend_d_eq _ _ e e', Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom hn z

omit [T2Space X] in
theorem degLift_relocate {i : ℤ} (e : (chainIndex (q+1)).f k = i)
    (z : (HA.singularPair R (wholeK X).1ᶜ).X k) :
    relocate (HA.supportKComplex R (q+1) X) e
      ((degLift q R (wholeK X) k rfl).hom z) = (degLift q R (wholeK X) k e).hom z := by
  subst i
  rfl

variable (R) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

def stairGlobal (k : ℕ) :
    ((HA.supportKComplex R (q+1) X).obj (wholeK X)).X (q+1-k) :=
  if h : k ≤ p then
    (degLift q R (wholeK X) k rfl).hom
      (pairSimplex R (wholeK X).1 (f.comp (affE (stepVertices h))))
  else 0

omit [T2Space X] in
theorem stairGlobal_next (h : k < p) (e : (chainIndex (q+1)).f (k+1) = q-k) :
    nextPiece (HA.supportKComplex R (q+1) X) q (stairGlobal q R f) k =
      (degLift q R (wholeK X) (k+1) e).hom
        (pairSimplex R (wholeK X).1 (f.comp (affE (stepVertices (k := k+1) h)))) := by
  unfold nextPiece stairGlobal
  rw [dif_pos (show k+1 ≤ p from h)]
  exact degLift_relocate q e _

include hf in
theorem stairGlobal_h (h : k < p)
    (b : Fin ((p+1)+(p+1))) (hb : b ∉ stairFaces p k) (hba : b ≠ stairNext h) :
    colRes (stairCover f hf) (HA.supportKComplex R (q+1) X)
      (insert b (stairFaces p k)) (q-k)
        (nextPiece (HA.supportKComplex R (q+1) X) q (stairGlobal q R f) k) = 0 := by
  have e : (chainIndex (q+1)).f (k+1) = q-k := by
    change q+1 - ((k+1 : ℕ) : ℤ) = q-k
    omega
  rw [stairGlobal_next q R f h e, colRes, degLift_natural, stair_miss_proj f hf h b hb hba,
    map_zero]

include hf in
theorem stairGlobal_v (h : k < p) :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    colRes C F (stairFaces p k) (q+1-k) ((F.obj (wholeK X)).d (q-k) (q+1-k)
      (nextPiece F q (stairGlobal q R f) k)) =
        (-1 : R)^(k+1) • colRes C F (stairFaces p k) (q+1-k) (stairGlobal q R f k) := by
  intro F C
  have e : (chainIndex (q+1)).f (k+1) = q-k := by
    change q+1 - ((k+1 : ℕ) : ℤ) = q-k
    omega
  unfold colRes
  erw [← HA.CompactCech.CechRefineAux.res_comm, stairGlobal_next q R f h e]
  unfold stairGlobal
  erw [dif_pos (Nat.le_of_lt h), degLift_natural, degLift_natural, degLift_d q _ e rfl,
    stair_boundary f hf h, map_smul]
  rfl

include hf in
theorem stairGlobal_total :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    let z := stairGlobal q R f
    let A := stepColumns C F (q+1) (stairFaces p) z
    let B := stepColumns C F q (stairFaces p) (nextPiece F q z)
    ((HA.CompactCech.compactTotal C F).d q (q+1)).hom (signedCol C F p q B) =
      selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A := by
  intro F C z A B
  refine stepColumns_total C F q p (stairFaces p) z ?_ ?_
  · intro k hk
    exact ⟨stairFaces_card (Nat.le_of_lt hk),stairNext hk,stairNext_gt hk,stairNext_insert hk,
      stairGlobal_h q R f hf hk⟩
  · exact fun k hk => stairGlobal_v q R f hf hk

end RegradeStep


section FirstStep
open ImplicitAtlas (KSet CompactCover chainIndex)
variable (q : ℤ) {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {k p m : ℕ}

theorem selected_augmentation (C : CompactCover X m) (F : HA.KComplex R X)
    (i : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (i-k))
    (h : ∀ T : {T : Finset (Fin m) // T.card = 1}, T.val ≠ S 0 →
      colRes C F T.val (i-(0:ℕ)) (z 0) = 0) :
    selectCol C F 0 i (stepColumns C F i S z) =
      (HA.CompactCech.cechAugmentation C F).f i
        (relocate F (show i-((0:ℕ):ℤ) = i by simp) (z 0)) := by
  funext k
  cases k with
  | zero =>
    rw [HA.CompactCech.cechAugmentation_zero]
    have helper {j : ℤ} (e : i = j) (u : (F.obj (wholeK X)).X j) :
        cast (congrArg (HA.CompactCech.CechColumn C F 0) e) (show HA.CompactCech.CechColumn C F 0 i from fun T =>
          (F.res (wholeK X) (C.overlap T.val) (Set.subset_univ _)).f i
            (relocate F e.symm u)) = (fun T : {T : Finset (Fin m) // T.card = 0+1} => colRes C F T.val j u) := by
      subst j
      rfl
    erw [helper (show i = i-((0:ℕ):ℤ) by simp) (z 0)]
    simp only [selectCol, if_true, stepColumns]
    funext T
    unfold sparse
    split_ifs with ht
    · rfl
    · exact (h T ht).symm
  | succ k =>
    rw [HA.CompactCech.cechAugmentation_succ]
    simp [selectCol]

variable (R) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

theorem vertex_first (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [T2Space X] in
include hf in
theorem omit_vertex_zero (a : Fin ((p+1)+(p+1))) (ha : a ≠ stairIdx p 0) :
    Set.range (f.comp (affE (stepVertices (Nat.zero_le p)))) ⊆
      ((stairCover f hf).piece a).1ᶜ := by
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective a
  cases s with
  | inr i =>
    change _ ⊆ (stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
        (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))).1ᶜ
    rw [Equiv.symm_apply_apply]
    exact stair_outer_avoids f hf (Nat.zero_le p) (finSuccEquiv p i)
  | inl a =>
    cases a using Fin.cases with
    | zero => exact (ha rfl).elim
    | succ j =>
      change _ ⊆ ((stairCover f hf).piece (stairIdx p j.succ)).1ᶜ
      rw [stair_idx_piece, affE_zero]
      rintro _ ⟨u,rfl⟩ ⟨y,⟨_,hy⟩,he⟩
      have hv : y = standardVertices p 0 := hf.injective he
      have hz : 0 ≤ y j := hy
      rw [hv,vertex_first] at hz
      norm_num at hz

include hf in
theorem stair_augmentation :
    let C := stairCover f hf
    let F := HA.supportKComplex R (q+1) X
    let z := stairGlobal q R f
    selectCol C F 0 (q+1) (stepColumns C F (q+1) (stairFaces p) z) =
      (HA.CompactCech.cechAugmentation C F).f (q+1)
        (relocate F (show q+1-((0:ℕ):ℤ) = q+1 by simp) (z 0)) := by
  intro C F z
  refine selected_augmentation C F _ (stairFaces p) z ?_
  intro T ht
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp T.property
  have hne : a ≠ stairIdx p 0 := by
    intro he
    apply ht
    rw [ha, he]
    exact (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(stairIdx_mem _).mpr le_rfl, by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact congrArg (stairIdx p) (Fin.ext (Nat.eq_zero_of_le_zero
          (Finset.mem_filter.mp hj).2))⟩).symm
  have hm : Set.range (f.comp (affE (stepVertices (Nat.zero_le p)))) ⊆
      (C.overlap T.val).1ᶜ :=
    fun _ hx hy => omit_vertex_zero f hf a hne hx (hy a (ha.symm ▸ Finset.mem_singleton_self a))
  unfold colRes z F stairGlobal
  erw [dif_pos (Nat.zero_le _), degLift_natural q (wholeK X) (C.overlap T.val) _ (k := 0) rfl, pairSimplex_miss _ _ hm, map_zero]

end FirstStep

section SingularStaircase
open ImplicitAtlas (KSet CompactCover chainIndex)
variable (q : ℤ) (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

def stairPoint :
    ((HA.supportKComplex R (q+1) X).obj (wholeK X)).X (q+1) :=
  relocate (HA.supportKComplex R (q+1) X)
    (show q+1-((0:ℕ):ℤ) = q+1 by simp) (stairGlobal q R f 0)

omit [T2Space X] in
theorem stairPoint_cycle :
    (((HA.supportKComplex R (q+1) X).obj (wholeK X)).d (q+1) (q+1+1)).hom
      (stairPoint q R f) = 0 := by
  have h := HA.regrade_isZero_of_lt R (q+1) (q+1+1)
    (HA.singularPair R (wholeK X).1ᶜ) (by omega)
  exact ConcreteCategory.congr_hom (h.eq_of_tgt
    (((HA.supportKComplex R (q+1) X).obj (wholeK X)).d (q+1) (q+1+1)) 0) (stairPoint q R f)

include hf in
def stairFinal :
    (HA.CompactCech.compactTotal (stairCover f hf) (HA.supportKComplex R (q+1) X)).X (q+1) :=
  let C := stairCover f hf
  let F := HA.supportKComplex R (q+1) X
  ((stairSign p).val : R) • selectCol C F p (q+1)
    (stepColumns C F (q+1) (stairFaces p) (stairGlobal q R f))

include hf in
theorem singular_staircase :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    ∃ b : (HA.CompactCech.compactTotal C F).X q,
      ((HA.CompactCech.compactTotal C F).d q (q+1)).hom b =
        ((HA.CompactCech.cechAugmentation C F).f (q+1)).hom (stairPoint q R f) - stairFinal q R f hf := by
  intro F C
  refine ⟨signedCol C F p q
    (stepColumns C F q (stairFaces p) (nextPiece F q (stairGlobal q R f))), ?_⟩
  have e := stairGlobal_total q R f hf
  dsimp only at e
  rw [stair_augmentation q R f hf] at e
  exact e

include hf in
theorem stairFinal_cycle :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom (stairFinal q R f hf) = 0 := by
  intro F C
  obtain ⟨b,hb⟩ := singular_staircase q R f hf
  have e := congrArg ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom hb
  have h : ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom
      (((HA.CompactCech.cechAugmentation C F).f (q+1)).hom (stairPoint q R f)) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
      stairPoint_cycle, map_zero]
  have h0 : ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom
      (((HA.CompactCech.compactTotal C F).d q (q+1)).hom b) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  erw [h0, map_sub, h, zero_sub] at e
  exact neg_eq_zero.mp e.symm

end SingularStaircase
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

