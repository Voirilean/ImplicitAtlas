import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Aux
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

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

section Diagonal
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : HA.KComplex R X)

theorem row_injective (K : KSet X) (i : ℤ) :
    Function.Injective (((HA.zeroArrow F).app K).f i).hom := by
  by_cases hi : i = 0
  · subst i
    let C := F.obj K
    let T := C.truncGE 0
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (C.homology 0)
    have hj : (ComplexShape.embeddingUpIntGE 0).f 0 = 0 := by
      rw [ComplexShape.embeddingUpIntGE_f, zero_add, Nat.cast_zero]
    haveI : QuasiIsoAt (C.πTruncGE 0) 0 :=
      HomologicalComplex.quasiIsoAt_πTruncGE C (ComplexShape.embeddingUpIntGE 0) hj
    have hmono : Function.Injective (HomologicalComplex.homologyMap (C.πTruncGE 0) 0).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    have hπ := (ModuleCat.epi_iff_surjective (C.homologyπ 0)).mp inferInstance
    intro x y h
    obtain ⟨a, ha⟩ := hπ (e.hom x)
    obtain ⟨b, hb⟩ := hπ (e.hom y)
    have haux (u : C.cycles 0) (v : ((HA.CompactCech.zeroKComplex F).obj K).X 0)
        (hu : C.homologyπ 0 u = e.hom v) :
        T.iCycles 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) =
          (((HA.zeroArrow F).app K).f 0).hom v := by
      have h1 : T.iCycles 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) =
          (C.πTruncGE 0).f 0 (C.iCycles 0 u) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (C.πTruncGE 0) 0) u
      have h2 : (C.πTruncGE 0).f 0 (C.iCycles 0 u) =
          (((HA.zeroArrow F).app K).f 0).hom (e.inv (C.homologyπ 0 u)) :=
        (ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles F K) u).symm
      rw [h1, h2, hu, ← ModuleCat.comp_apply, e.hom_inv_id]
      rfl
    have hab : HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 a =
        HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 b :=
      (ModuleCat.mono_iff_injective (T.iCycles 0)).mp inferInstance
        ((haux a x ha).trans (h.trans (haux b y hb).symm))
    have hnat (u : C.cycles 0) :
        (HomologicalComplex.homologyMap (C.πTruncGE 0) 0).hom (C.homologyπ 0 u) =
          T.homologyπ 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (C.πTruncGE 0) 0) u
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [← ha, ← hb]
    apply hmono
    rw [hnat,hnat,hab]
  · have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      ((F.obj K).homology 0) i hi).eq_of_src (𝟙 _) 0
    have h0 (x : ((HA.CompactCech.zeroKComplex F).obj K).X i) : x = 0 := ConcreteCategory.congr_hom h x
    exact fun x y _ => (h0 x).trans (h0 y).symm

theorem row_exists (K : KSet X) (i : ℤ) (y : (F.obj K).X i)
    (hy : (F.obj K).d i (i+1) y = 0) (hi : i ≠ 0 → y = 0) :
    ∃ x : ((HA.CompactCech.zeroKComplex F).obj K).X i,
      (((HA.zeroArrow F).app K).f i).hom x = (((HA.truncArrow F).app K).f i).hom y := by
  by_cases he : i = 0
  · subst i
    let C := F.obj K
    let u := C.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)) (0+1)
      (CochainComplex.next ℤ 0) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        have hz : (C.d 0 1).hom y = 0 := hy
        simp [hz])
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (C.homology 0)
    have h : C.iCycles 0 (u.hom 1) = y := by
      change (u ≫ C.iCycles 0).hom 1 = y
      simp [u]
    refine ⟨e.inv (C.homologyπ 0 (u.hom 1)), ?_⟩
    have h' : (((HA.zeroArrow F).app K).f 0).hom (e.inv (C.homologyπ 0 (u.hom 1))) =
        (((HA.truncArrow F).app K).f 0).hom (C.iCycles 0 (u.hom 1)) :=
      ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles F K) (u.hom 1)
    rw [h', h]
  · refine ⟨0, ?_⟩
    rw [hi he, map_zero, map_zero]


variable [CompactSpace X] [T2Space X] {m : ℕ} (C : CompactCover X m)

theorem row_total_injective (i : ℤ) :
    Function.Injective ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f i).hom := by
  intro x y h
  funext k T
  apply row_injective F (C.overlap T.val) (i-k)
  exact congrFun (congrFun h k) T

theorem vertex_cycle_of_diagonal (q : ℤ) (y : HA.CompactCech.CechGraded C F q)
    (hy : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom y = 0)
    (hs : ∀ k : ℕ, q-k ≠ 0 → y k = 0)
    (k : ℕ) (T : {T : Finset (Fin m) // T.card = k+1}) :
    (F.obj (C.overlap T.val)).d (q-k) (q-k+1) (y k T) = 0 := by
  rw [HA.CompactCech.cechTotal_d] at hy
  change HA.CompactCech.cechD C F q y = 0 at hy
  by_cases he : q-k = 0
  · rw [show q-k+1 = q+1-k by abel]
    cases k with
    | zero =>
      have e := congrFun (congrFun hy 0) T
      rw [HA.CompactCech.cechD_zero] at e
      exact e
    | succ k =>
      have e := congrFun hy (k+1)
      rw [HA.CompactCech.cechD_succ, hs k (by omega), map_zero,
        column_zero C F (k+1) (show q-k = q+1-((k+1:ℕ):ℤ) by omega), zero_add] at e
      have h := congrArg (fun w : HA.CompactCech.CechColumn C F (k+1) (q+1-(k+1:ℕ)) =>
        (-1 : R)^(k+1) • w T) e
      simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
        Pi.zero_apply, smul_zero] at h
      exact h
  · rw [hs k he, Pi.zero_apply, map_zero]

/-- A closed total cochain supported in the internal-degree-zero row
has a unique representative over the zeroth homology presheaf with
the same image in the good truncation. -/
theorem diagonal_lift (q : ℤ) (y : HA.CompactCech.CechGraded C F q)
    (hy : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom y = 0)
    (hs : ∀ k : ℕ, q-k ≠ 0 → y k = 0) :
    ∃! w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex F)).d q (q+1)).hom,
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f q).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f q).hom y := by
  have aux (k : ℕ) (T : {T : Finset (Fin m) // T.card = k+1}) :
      ∃ x : ((HA.CompactCech.zeroKComplex F).obj (C.overlap T.val)).X (q-k),
        (((HA.zeroArrow F).app (C.overlap T.val)).f (q-k)).hom x =
          (((HA.truncArrow F).app (C.overlap T.val)).f (q-k)).hom (y k T) :=
    row_exists F _ _ (y k T) (vertex_cycle_of_diagonal F C q y hy hs k T)
      (fun h => congrFun (hs k h) T)
  choose w hw using aux
  let f := HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)
  let g := HA.CompactCech.cechCoeffMap C (HA.truncArrow F)
  have he : (f.f q).hom w = (g.f q).hom y := funext fun k => funext (hw k)
  have h0 : w ∈ LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex F)).d q (q+1)).hom := by
    rw [LinearMap.mem_ker]
    apply row_total_injective F C (q+1)
    change (f.f (q+1)).hom (((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex F)).d q (q+1)).hom w) =
      (f.f (q+1)).hom 0
    rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, he,
      ← ModuleCat.comp_apply, g.comm, ModuleCat.comp_apply, hy, map_zero]
  refine ⟨⟨w,h0⟩,he,?_⟩
  intro w' h'
  exact Subtype.ext (row_total_injective F C q (h'.trans he.symm))

end Diagonal

section Carry
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {m : ℕ} (C : CompactCover X m) {F G : HA.KComplex R X} (u : HA.KArrow F G)

theorem diagonal_carry (q : ℤ) (y : HA.CompactCech.CechGraded C F q)
    (hy : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom y = 0)
    (hs : ∀ k : ℕ, q-k ≠ 0 → y k = 0) :
    ∃! w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex G)).d q (q+1)).hom,
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f q).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f q).hom (((HA.CompactCech.cechCoeffMap C u).f q).hom y) := by
  apply diagonal_lift
  · rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply, hy, map_zero]
  · intro k hk
    funext T
    change (u.app (C.overlap T.val)).f (q-k) (y k T) = 0
    rw [hs k hk, Pi.zero_apply, map_zero]

theorem carry_staircase (q : ℤ)
    (a : (F.obj (wholeK X)).X (q+1)) (y : (HA.CompactCech.compactTotal C F).X (q+1))
    (hy : ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom y = 0)
    (hs : ∀ k : ℕ, q+1-k ≠ 0 → y k = 0)
    (b : (HA.CompactCech.compactTotal C F).X q)
    (hb : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom b =
      ((HA.CompactCech.cechAugmentation C F).f (q+1)).hom a - (y : (HA.CompactCech.compactTotal C F).X (q+1)))
    (hn : HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C u =
      u.app (wholeK X) ≫ HA.CompactCech.cechAugmentation C G) :
    ∃ (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex G)).d (q+1) (q+1+1)).hom)
      (c : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).X q),
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).d q (q+1)).hom c =
        ((HA.CompactCech.cechAugmentation C G ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom
          (((u.app (wholeK X)).f (q+1)).hom a) -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom (((HA.CompactCech.cechCoeffMap C u).f (q+1)).hom y) := by
  obtain ⟨w,hw,_⟩ := diagonal_carry C u (q+1) y hy hs
  let t := HA.CompactCech.cechCoeffMap C (HA.truncArrow G)
  let r := HA.CompactCech.cechCoeffMap C u
  refine ⟨w,(t.f q).hom ((r.f q).hom b),?_,hw⟩
  have e : (r.f (q+1)).hom (((HA.CompactCech.cechAugmentation C F).f (q+1)).hom a) =
      ((HA.CompactCech.cechAugmentation C G).f (q+1)).hom (((u.app (wholeK X)).f (q+1)).hom a) :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.f (q+1)) hn) a
  have hrt := ConcreteCategory.congr_hom ((r ≫ t).comm q (q+1)) b
  have ht : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).d q (q+1)).hom
      ((t.f q).hom ((r.f q).hom b)) =
      (t.f (q+1)).hom ((r.f (q+1)).hom (((HA.CompactCech.compactTotal C F).d q (q+1)).hom b)) := hrt
  rw [ht,hb,map_sub,map_sub,e,hw]
  rfl

end Carry

section StaircaseTransfer
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable (q : ℤ) {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {G : HA.KComplex R X} (u : HA.KArrow (HA.supportKComplex R (q+1) X) G)

include hf in
theorem stairFinal_diagonal (he : q+1 = p) (k : ℕ) (hk : q+1-k ≠ 0) :
    stairFinal q R f hf k = 0 := by
  have hne : k ≠ p := fun e => hk (by rw [he,e,sub_self])
  unfold stairFinal
  change (((stairSign p).val : R) • selectCol (stairCover f hf) (HA.supportKComplex R (q+1) X) p (q+1)
    (stepColumns (stairCover f hf) (HA.supportKComplex R (q+1) X) (q+1) (stairFaces p) (stairGlobal q R f)) :
      HA.CompactCech.CechGraded (stairCover f hf) (HA.supportKComplex R (q+1) X) (q+1)) k = 0
  rw [Pi.smul_apply, selectCol, if_neg hne, smul_zero]

include hf in
theorem transfer_staircase (he : q+1 = p)
    (hn : HA.CompactCech.cechAugmentation (stairCover f hf) (HA.supportKComplex R (q+1) X) ≫
      HA.CompactCech.cechCoeffMap (stairCover f hf) u =
        u.app (wholeK X) ≫ HA.CompactCech.cechAugmentation (stairCover f hf) G) :
    let C := stairCover f hf
    let a := ((u.app (wholeK X)).f (q+1)).hom (stairPoint q R f)
    ∃ (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex G)).d (q+1) (q+1+1)).hom)
      (c : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).X q),
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).d q (q+1)).hom c =
        ((HA.CompactCech.cechAugmentation C G ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom a -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom
          (((HA.CompactCech.cechCoeffMap C u).f (q+1)).hom (stairFinal q R f hf)) := by
  obtain ⟨b,hb⟩ := singular_staircase q R f hf
  exact carry_staircase (stairCover f hf) u q (stairPoint q R f)
    (stairFinal q R f hf) (stairFinal_cycle q R f hf)
    (stairFinal_diagonal q f hf he) b hb hn

end StaircaseTransfer
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


open CategoryTheory
open ImplicitAtlas (CompactCover KSet)
open ImplicitAtlas.Full ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl hcl_boundary homologyMap_hcl hcl_surj)

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

section Staircase
set_option maxHeartbeats 850000

variable {R : Type} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (d : ℤ)

theorem map_cocycle (f : K ⟶ L) (a : LinearMap.ker (K.d d (d+1)).hom) :
    (f.f d).hom a.val ∈ LinearMap.ker (L.d d (d+1)).hom := by
  change (L.d d (d+1)).hom ((f.f d).hom a.val) = 0
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]
  exact (congrArg (f.f (d+1)).hom (show (K.d d (d+1)).hom a.val = 0 from a.property)).trans
    (map_zero _)

theorem staircase_eq (f : K ⟶ M) (g : L ⟶ M)
    (a : LinearMap.ker (K.d d (d+1)).hom) (w : LinearMap.ker (L.d d (d+1)).hom)
    (b : M.X (d-1)) (hb : (M.d (d-1) d).hom b = (f.f d).hom a.val - (g.f d).hom w.val) :
    (HomologicalComplex.homologyMap f d).hom (hcl K d a) =
      (HomologicalComplex.homologyMap g d).hom (hcl L d w) := by
  rw [homologyMap_hcl f d a (map_cocycle d f a), homologyMap_hcl g d w (map_cocycle d g w)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hcl_boundary M (d-1) d _ b hb

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] [IsEmpty ι] {v : ℤ}
    (T : GA.Atlas X ι v) (hT : GA.UnitsAt T.lab R)

theorem empty_index_comparison : HA.comparison (VA.virtualRel T R hT) := by
  have ho : GA.LocallyOrientable T := by
    apply GA.locallyOrientableOver_of_subsingleton
    intro I
    exact ⟨fun g h => funext fun i => (isEmptyElim i.val : False).elim⟩
  exact (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
    X ι v T R hT ho).2.2.2

variable {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology d ≃ₗ[R] HA.compactCechH G d)
    (hq : VA.comparisonSquare F G j d q)

/- Give a finite-cover witness for the actual comparison square by exhibiting
a coboundary in the truncated compact double complex. -/
include hq in
theorem staircase_compare (hp : HA.comparison F) {m : ℕ} (C : CompactCover X m)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom)
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d d (d+1)).hom)
    (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1))
    (hb : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
      ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val) :
    q (hcl _ d a) =
      (HA.CompactCech.refinementRelations G d).mkQ (HA.CompactCech.coverIn G d C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) d).hom (hcl _ d w))) := by
  obtain ⟨z,hz,he⟩ := hq (hcl _ d a)
  rw [← he, ← HA.CompactCech.cechHMap_in j C]
  apply congrArg (HA.CompactCech.coefficient j d)
  apply (hp d).2.2.1
  erw [hz, HA.CompactCech.cechAugmentH_cover F C d, HA.CompactCech.cechHMap_in, HA.CompactCech.cechHMap_in]
  have eq := staircase_eq d (HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F))
    (HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)) a w b hb
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at eq
  rw [eq]
  rfl

end Staircase


section PointWitness
set_option maxHeartbeats 1200000
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl)
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {G J : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero G) J)
    (i : ℤ) (u : HA.KArrow (HA.supportKComplex R (i+1) X) G)

omit [CompactSpace X] [T2Space X] in
theorem shift_boundary (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (x : C.X i) (y : C.X (i+1)) (h : (C.d i (i+1)).hom x = y) :
    ∃ b : C.X (i+1-1), (C.d (i+1-1) (i+1)).hom b = y := by
  rw [add_sub_cancel_right]
  exact ⟨x,h⟩

def pointLift : LinearMap.ker ((G.obj (wholeK X)).d (i+1) (i+1+1)).hom :=
  ⟨_,map_cocycle (i+1) (u.app (wholeK X)) ⟨stairPoint i R f,stairPoint_cycle i R f⟩⟩

include hf in
theorem compare_staircase (he : i+1 = p) (hG : HA.comparison G)
    (q : (G.obj (wholeK X)).homology (i+1) ≃ₗ[R] HA.compactCechH J (i+1))
    (hq : VA.comparisonSquare G J j (i+1) q) :
    let C := stairCover f hf
    ∃ w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero G)).d (i+1) (i+1+1)).hom,
      q (hcl _ (i+1) (pointLift f i u)) =
        (HA.CompactCech.refinementRelations J (i+1)).mkQ (HA.CompactCech.coverIn J (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow G).app (C.overlap T.val)).f (i+1-p)).hom (w.val p T) =
          (((HA.truncArrow G).app (C.overlap T.val)).f (i+1-p)).hom
            (((u.app (C.overlap T.val)).f (i+1-p)).hom (stairFinal i R f hf p T)) := by
  intro C
  obtain ⟨w,c,hc,hw⟩ := transfer_staircase i f hf u he
    (ImplicitAtlas.Full.EQ.cechAugmentation_natural u C)
  obtain ⟨c',hc'⟩ := shift_boundary i (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)) c _ hc
  refine ⟨w,staircase_compare (i+1) j q hq hG C (pointLift f i u) w c' hc',?_⟩
  intro T
  exact congrFun (congrFun hw p) T

include hf in
theorem stairFinal_component (R : Type) [CommRing R]
    (T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1}) :
    stairFinal i R f hf p T =
      if T.val = stairFaces p p then
        ((stairSign p).val : R) • colRes (stairCover f hf) (HA.supportKComplex R (i+1) X)
          T.val (i+1-p) (stairGlobal i R f p)
      else 0 := by
  let C := stairCover f hf
  let F := HA.supportKComplex R (i+1) X
  change (((stairSign p).val : R) • selectCol C F p (i+1)
    (stepColumns C F (i+1) (stairFaces p) (stairGlobal i R f)) :
      HA.CompactCech.CechGraded C F (i+1)) p T = _
  simp only [Pi.smul_apply,selectCol, if_true, stepColumns,sparse]
  split_ifs
  · rfl
  · rw [smul_zero]

omit [CompactSpace X] [T2Space X] in
theorem row_value (K : KSet X) (k : ℤ) (hk : k = 0)
    (x : ((HA.degreeZero G).obj K).X k) (y : (G.obj K).X k)
    (z : (G.obj K).cycles 0)
    (hy : ((G.obj K).XIsoOfEq hk).hom y = (G.obj K).iCycles 0 z)
    (hx : (((HA.zeroArrow G).app K).f k).hom x =
      (((HA.truncArrow G).app K).f k).hom y) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      ((G.obj K).homology 0) k hk).hom x = (G.obj K).homologyπ 0 z := by
  subst k
  change y = (G.obj K).iCycles 0 z at hy
  subst y
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((G.obj K).homology 0)
  have h : x = e.inv ((G.obj K).homologyπ 0 z) := by
    apply row_injective G K 0
    exact hx.trans (ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles G K) z).symm
  change e.hom x = _
  rw [h, ← ModuleCat.comp_apply, e.inv_hom_id]
  rfl


include hf in
theorem compare_scaled (he : i+1 = p) (hG : HA.comparison G)
    (q : (G.obj (wholeK X)).homology (i+1) ≃ₗ[R] HA.compactCechH J (i+1))
    (hq : VA.comparisonSquare G J j (i+1) q) (r : R) :
    let C := stairCover f hf
    ∃ w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero G)).d (i+1) (i+1+1)).hom,
      q (hcl _ (i+1) (r • pointLift f i u)) =
        (HA.CompactCech.refinementRelations J (i+1)).mkQ (HA.CompactCech.coverIn J (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow G).app (C.overlap T.val)).f (i+1-p)).hom (w.val p T) =
          (((HA.truncArrow G).app (C.overlap T.val)).f (i+1-p)).hom
            (((u.app (C.overlap T.val)).f (i+1-p)).hom (r • stairFinal i R f hf p T)) := by
  intro C
  obtain ⟨w,hw,heq⟩ := compare_staircase f hf j i u he hG q hq
  refine ⟨r • w,?_,?_⟩
  · simp only [map_smul,hw,C]
  intro T
  change (((HA.zeroArrow G).app (C.overlap T.val)).f (i+1-p)).hom (r • w.val p T) = _
  rw [map_smul,map_smul,map_smul,heq]

include hf in
theorem staircase_offtop
    (T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1})
    (ht : T.val ≠ stairFaces p p) (r : R)
    (x : ((HA.degreeZero G).obj ((stairCover f hf).overlap T.val)).X (i+1-p))
    (hx : (((HA.zeroArrow G).app ((stairCover f hf).overlap T.val)).f (i+1-p)).hom x =
          (((HA.truncArrow G).app ((stairCover f hf).overlap T.val)).f (i+1-p)).hom
            (((u.app ((stairCover f hf).overlap T.val)).f (i+1-p)).hom
              (r • stairFinal i R f hf p T))) :
    x = 0 := by
  apply row_injective G _ (i+1-p)
  rw [hx, stairFinal_component, if_neg ht,smul_zero,map_zero,map_zero,map_zero]

end PointWitness
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1200000
section Vertex

open ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented
  (vertexIncl_injective vertexIncl_surjective)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

/-- The bar construction of the empty subatlas has exactly one vertex.
Its inclusion is an isomorphism on chains over every compact support. -/
theorem vertex_iso [IsEmpty κ] (K : KSet X) :
    IsIso (HA.vertexIncl (relDiagram T R hT K) ∅) := by
  let D := relDiagram T R hT K
  haveI : ∀ m, IsIso ((HA.vertexIncl D ∅).f m) := by
    intro m
    haveI : Mono ((HA.vertexIncl D ∅).f m) :=
      (ModuleCat.mono_iff_injective _).mpr (vertexIncl_injective D ∅ m)
    haveI : Epi ((HA.vertexIncl D ∅).f m) :=
      (ModuleCat.epi_iff_surjective _).mpr (vertexIncl_surjective D ∅
        (fun a => le_of_eq (Subsingleton.elim _ _))
        (fun a _ _ ha => False.elim (ha (Subsingleton.elim _ _))) m)
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components (HA.vertexIncl D ∅)

theorem mem_zero [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) (x : X) :
    (0, 0, T.base x) ∈ deform T ∅ ∅ := by
  have h : T.base x ∈ T.charts.reg ∅ := by rw [hr]; trivial
  refine ⟨Finset.Subset.refl _, h, fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun a => isEmptyElim a, ?_⟩
  dsimp only
  rw [Subsingleton.elim (VA.positiveIndex (0 : κ → ℝ)) ∅]
  exact ⟨T.base x, h, (T.compatible.1 ∅ _ _).2 rfl⟩

/-- The deformation space of an everywhere regular atlas with no indices is X.
Both extra coordinates are unique. -/
def zero_deformation [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) :
    X ≃ₜ ↥(deform T ∅ ∅) where
  toFun x := ⟨(0, 0, T.base x), mem_zero T hr x⟩
  invFun p := T.base.symm p.val.2.2
  left_inv x := T.base.symm_apply_apply x
  right_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (Subsingleton.elim _ _) (T.base.apply_symm_apply _)))
  continuous_toFun := (continuous_const.prod_mk (continuous_const.prod_mk
    T.base.continuous)).subtype_mk _
  continuous_invFun := T.base.symm.continuous.comp continuous_subtype_val.snd.snd

theorem zero_deformation_supp [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (K : KSet X) (x : X) :
    zero_deformation T hr x ∈ VA.supp T ∅ ∅ K ↔ x ∈ K.1 := by
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have h : T.base y = T.base x := (T.compatible.1 ∅ _ _).1 hxy
    exact (T.base.injective h) ▸ hy
  · intro hx
    exact ⟨rfl, x, hx, (T.compatible.1 ∅ _ _).2 rfl⟩

variable (R) in
/-- The ordinary map of pairs from X to the deformation space. -/
def zero_pair [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) (K : KSet X) :
    HA.singularPair R K.1ᶜ ≅ HA.singularPair R (VA.supp T ∅ ∅ K)ᶜ where
  hom := HA.pairMap R _ _ (toContinuousMap (zero_deformation T hr))
    (fun {x} hx h => hx ((zero_deformation_supp T hr K x).mp h))
  inv := HA.pairMap R _ _ (toContinuousMap (zero_deformation T hr).symm) (by
    intro y hy h
    apply hy
    simpa only [Homeomorph.apply_symm_apply] using
      (zero_deformation_supp T hr K ((zero_deformation T hr).symm y)).mpr h)
  hom_inv_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (fun x => (zero_deformation T hr).symm_apply_apply x)
  inv_hom_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (fun y => (zero_deformation T hr).apply_symm_apply y)

open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl

omit [DecidableEq κ] in
/-- With empty index, evaluation on any basis vector is an isomorphism of
chain complexes: the acting group is trivial and the dual factor has rank one. -/
theorem fixed_eval_iso [IsEmpty κ] (L : GA.Labels.{0,0} κ)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L Finset.univ → (C ⟶ C))
    (h1 : ρ 1 = 𝟙 C) (b : R ≃ₗ[R] GA.ObsLine L Finset.univ R) :
    IsIso (fixedEval R L Finset.univ C ρ (b 1)) := by
  let φ := b.symm.toLinearMap
  have hφ : ∀ t : GA.ObsLine L Finset.univ R, φ t • b 1 = t := by
    intro t
    rw [← map_smul, smul_eq_mul, mul_one]
    exact b.apply_symm_apply t
  haveI : ∀ m, IsIso ((fixedEval R L Finset.univ C ρ (b 1)).f m) := by
    intro m
    let f := (fixedEval R L Finset.univ C ρ (b 1)).f m
    let val := fixedVal R L Finset.univ C ρ m
    have hval (x : (fixedChains R L Finset.univ C ρ).X m) :
        val x = (f.hom x) ⊗ₜ[R] φ := tensor_decomp R L Finset.univ (b 1) φ hφ _ _
    haveI : Mono f := (ModuleCat.mono_iff_injective _).mpr (by
      intro x y h
      apply fixedVal_injective R L Finset.univ C ρ m
      exact (hval x).trans ((congrArg (fun z => z ⊗ₜ[R] φ) h).trans (hval y).symm))
    haveI : Epi f := (ModuleCat.epi_iff_surjective _).mpr (by
      intro x
      have hm : (x ⊗ₜ[R] φ) ∈ LinearMap.range val := by
        unfold val
        rw [fixedVal_range]
        intro g
        rw [Subsingleton.elim g 1, diagonal_one R L _ C ρ h1]
        rfl
      obtain ⟨z, hz⟩ := hm
      refine ⟨z, ?_⟩
      change Twisted.contract R _ (b 1) (C.X m) (val z) = x
      rw [hz, Twisted.contract_tmul, show φ (b 1) = 1 from b.symm_apply_apply 1, one_smul])
    exact isIso_of_mono_of_epi f
  exact HomologicalComplex.Hom.isIso_of_components _

open ImplicitAtlas.Full.VA.Offset in
theorem offset_post (m : ℤ) {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) :
    Offset.map d m (𝟙 C) ≫ (HA.regradeFunctor R m).map f = Offset.map d m f := by
  apply HomologicalComplex.Hom.ext
  funext q
  change component d m (𝟙 C) q ≫ (HomologicalComplex.extendMap f (chainIndex m)).f q =
    component d m f q
  by_cases h : q ≤ m
  · unfold component
    rw [dif_pos h, dif_pos h, HomologicalComplex.extendMap_f f (chainIndex m) (targetEq m h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.id_f, Category.id_comp]
  · exact (HA.regrade_isZero_of_lt R m q D (by omega)).eq_of_tgt _ _

/-- Unshift the singular cycle before pushing it. -/
def unshift (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    ((HA.regradeFunctor R (d+m)).obj C).homology d →ₗ[R] C.homology m :=
  ((translateHomologyIso _ d).inv ≫
    HomologicalComplex.homologyMap (Offset.map d m (𝟙 C)) 0 ≫
    (C.extendHomologyIso (chainIndex m) (show (chainIndex (m : ℤ)).f m = 0 from
      sub_self _)).hom).hom

variable (R) in
def evaluated [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (v₀ : GA.ObsLine T.lab Finset.univ R) :
    twistedChains T R ∅ ∅ (fullSupport X) ⟶ HA.singularPair R (fullSupport X).1ᶜ :=
  evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ (fullSupport X)) v₀ ≫
    (zero_pair R T hr (fullSupport X)).inv

theorem evaluated_iso [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) :
    IsIso (evaluated R T hr (b 1)) := by
  haveI := fixed_eval_iso T.lab _ (deformChainAct T R ∅ ∅ (fullSupport X))
    (deformChainAct_one T R ∅ ∅ (fullSupport X)) b
  change IsIso (fixedEval R T.lab Finset.univ _
    (deformChainAct T R ∅ ∅ (fullSupport X)) (b 1) ≫ (zero_pair R T hr (fullSupport X)).inv)
  infer_instance

open ImplicitAtlas.Full.VA.Offset in
theorem offset_iso (d m : ℤ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    IsIso (Offset.map d m (𝟙 C)) := by
  haveI : ∀ q, IsIso ((Offset.map d m (𝟙 C)).f q) := by
    intro q
    change IsIso (component d m (𝟙 C) q)
    by_cases h : q ≤ m
    · rw [component, dif_pos h, HomologicalComplex.id_f]
      infer_instance
    · have hs := HA.regrade_isZero_of_lt R (d+m) (d+q) C (by omega)
      have ht := HA.regrade_isZero_of_lt R m q C (by omega)
      rw [hs.eq_of_src (component d m (𝟙 C) q) (hs.iso ht).hom]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

def unshiftEquiv (d : ℤ) (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    ↥(((HA.regradeFunctor R (d+m)).obj C).homology d) ≃ₗ[R] C.homology m := by
  haveI := offset_iso d m C
  let e := (translateHomologyIso ((HA.regradeFunctor R (d+m)).obj C) d).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (Offset.map d m (𝟙 C))) ≪≫
      (C.extendHomologyIso (chainIndex m) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _))
  exact e.toLinearEquiv

theorem unshift_equiv_apply (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (x : ((HA.regradeFunctor R (d+m)).obj C).homology d) :
    unshiftEquiv d m C x = unshift (d := d) m C x := rfl

/-- The empty-atlas form of the duality map used in Lemma 5.2.6.
Choose a generator of the obstruction orientation line to express H₀. -/
def ordinary [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) :
    HA.compactCechH G d ≃ₗ[R]
      (HA.singularPair R (fullSupport X).1ᶜ).homology (GA.dimE T.lab Finset.univ) := by
  haveI := vertex_iso T hT (fullSupport X)
  haveI := evaluated_iso T hr b
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let E := (HomologicalComplex.homologyFunctor _ _ (GA.dimE T.lab Finset.univ)).mapIso
    (asIso (evaluated R T hr (b 1)))
  exact q.symm.trans (V.toLinearEquiv.symm.trans
    ((unshiftEquiv d _ (twistedChains T R ∅ ∅ (fullSupport X))).trans E.toLinearEquiv))

end Vertex

section SupportVertex
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

/-- Untwist the unique vertex on every compact support, using an arbitrary basis. -/
def supportEval (K : KSet X) :
    twistedChains T R ∅ ∅ K ⟶ HA.singularPair R K.1ᶜ :=
  evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ K) (b 1) ≫
    (zero_pair R T hr K).inv

theorem supportEval_iso (K : KSet X) : IsIso (supportEval T hr b K) := by
  haveI := fixed_eval_iso T.lab _ (deformChainAct T R ∅ ∅ K)
    (deformChainAct_one T R ∅ ∅ K) b
  change IsIso (fixedEval R T.lab Finset.univ _
    (deformChainAct T R ∅ ∅ K) (b 1) ≫ (zero_pair R T hr K).inv)
  infer_instance

theorem supportEval_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    twistedRestrict T R ∅ ∅ K L h ≫ supportEval T hr b L =
      supportEval T hr b K ≫ HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X)
        (fun _ hx hy => hx (h hy)) := by
  unfold supportEval twistedRestrict
  rw [← Category.assoc,
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains,
    Category.assoc, Category.assoc]
  congr 1
  dsimp only [rawRestrict, zero_pair]
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

attribute [local instance] supportEval_iso

theorem inverseEval_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X) (fun _ hx hy => hx (h hy)) ≫
      inv (supportEval T hr b L) =
    inv (supportEval T hr b K) ≫ twistedRestrict T R ∅ ∅ K L h := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← supportEval_res,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

def supportPartial :
    HA.KArrow (HA.supportKComplex R (chainShift T) X) (partialRel T R ∅ ∅) where
  app K := (HA.regradeFunctor R (chainShift T)).map (inv (supportEval T hr b K))
  naturality K L h := by
    let F := HA.regradeFunctor R (chainShift T)
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (inverseEval_res T hr b K L h)).trans
      (F.map_comp _ _))

def partialVertex :
    HA.KArrow (partialRel T R ∅ ∅) (virtualRel T R hT) where
  app K := HA.vertexIncl (relDiagram T R hT K) ∅
  naturality K L h := HA.vertexIncl_naturality (relDiagramRes T R hT K L h) ∅

/-- The cochain comparison on the entire compact support system, before
taking either Čech totalization or degree zero. -/
def supportVertex :
    HA.KArrow (HA.supportKComplex R (chainShift T) X) (virtualRel T R hT) :=
  HA.KArrow.comp (supportPartial T hr b) (partialVertex T hT)

theorem supportVertex_iso (K : KSet X) : IsIso ((supportVertex T hT hr b).app K) := by
  haveI := vertex_iso T hT K
  change IsIso ((HA.regradeFunctor R (chainShift T)).map (inv (supportEval T hr b K)) ≫
    HA.vertexIncl (relDiagram T R hT K) ∅)
  infer_instance


def supportAt (m : ℤ) (h : chainShift T = m) :
    HA.KArrow (HA.supportKComplex R m X) (virtualRel T R hT) :=
  h ▸ supportVertex T hT hr b

theorem supportAt_lift (m : ℤ) (h : chainShift T = m) (K : KSet X)
    (N : ℕ) (i : ℤ) (e : (chainIndex m).f N = i) (z : (HA.singularPair R K.1ᶜ).X N) :
    ((supportAt T hT hr b m h).app K).f i
      (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex m) e).inv z) =
      (HA.vertexIncl (relDiagram T R hT K) ∅).f i
        (((twistedChains T R ∅ ∅ K).extendXIso (chainIndex (chainShift T))
          (show (chainIndex (chainShift T)).f N = i by rw [h,e])).inv
          ((inv (supportEval T hr b K)).f N z)) := by
  subst m
  let g := inv (supportEval T hr b K)
  have eq : ((HA.singularPair R K.1ᶜ).extendXIso (chainIndex (chainShift T)) e).inv ≫
      (HomologicalComplex.extendMap g (chainIndex (chainShift T))).f i =
      g.f N ≫ ((twistedChains T R ∅ ∅ K).extendXIso (chainIndex (chainShift T)) e).inv := by
    rw [HomologicalComplex.extendMap_f g (chainIndex (chainShift T)) e,
      Iso.inv_hom_id_assoc]
  exact congrArg ((HA.vertexIncl (relDiagram T R hT K) ∅).f i).hom
    (ConcreteCategory.congr_hom eq z)

theorem empty_shift : chainShift T = d := by
  simp [chainShift, GA.dimE, show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]

end SupportVertex

section RegradingCycle
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.CechAlpha (iCycles_liftSub liftSub hcl)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
variable {R : Type} [CommRing R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℕ) (d : ℤ)

theorem degreeCast {j k l : ℤ} (e : (chainIndex l).f m = j)
    (e' : (chainIndex l).f m = k) (h : j = k) :
    ((C.extend (chainIndex l)).XIsoOfEq h).inv ≫ (C.extendXIso (chainIndex l) e).hom =
      (C.extendXIso (chainIndex l) e').hom := by
  cases h
  exact Category.id_comp (C.extendXIso (chainIndex l) e).hom

theorem offset_strip (n : ℕ) (hn : n = m)
    (e : (chainIndex (d+m)).f n = d+0) (e' : (chainIndex (m : ℤ)).f n = 0) :
    (C.extendXIso (chainIndex (d+m)) e).hom ≫ HomologicalComplex.Hom.f (𝟙 C) n ≫
      (C.extendXIso (chainIndex (m : ℤ)) e').inv =
    (C.extendXIso (chainIndex (d+m)) (show (chainIndex (d+m)).f m = d+0 by
        subst n; exact e)).hom ≫
      (C.extendXIso (chainIndex (m : ℤ)) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _)).inv := by
  subst n
  rw [HomologicalComplex.id_f, Category.id_comp]

theorem offset_zero :
    (((HA.regradeFunctor R (d+m)).obj C).XIsoOfEq (add_zero d)).inv ≫
      (Offset.map d (m : ℤ) (𝟙 C)).f 0 ≫
      (C.extendXIso (chainIndex (m : ℤ)) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _)).hom =
      (C.extendXIso (chainIndex (d+m))
        (show (chainIndex (d+m)).f m = d from add_sub_cancel_right d (m : ℤ))).hom := by
  have h : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  change _ ≫ Offset.component d (m : ℤ) (𝟙 C) 0 ≫ _ = _
  unfold Offset.component
  rw [dif_pos h, offset_strip C m d ((m : ℤ) - 0).toNat (by simp), Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact degreeCast C m _ _ (add_zero d)

theorem cast_d (K : CochainComplex (ModuleCat.{0} R) ℤ) {i j k : ℤ} (h : i = j) :
    (K.XIsoOfEq h).inv ≫ K.d i k = K.d j k := by
  subst j
  simp

theorem regrade_class (a : ((HA.regradeFunctor R (d+m)).obj C).cycles d)
    (b : C.cycles m)
    (h : (C.extendXIso (chainIndex (d+m))
        (show (chainIndex (d+m)).f m = d from add_sub_cancel_right d (m : ℤ))).hom
      (((HA.regradeFunctor R (d+m)).obj C).iCycles d a) = C.iCycles m b) :
    unshift (d := d) m C (((HA.regradeFunctor R (d+m)).obj C).homologyπ d a) =
      C.homologyπ m b := by
  let K := (HA.regradeFunctor R (d+m)).obj C
  let E := Offset.translate d K
  let f := Offset.map d (m : ℤ) (𝟙 C)
  let x := (K.XIsoOfEq (add_zero d)).inv (K.iCycles d a)
  have h0 : E.d 0 1 x = 0 := by
    change K.d (d+0) (d+1) x = 0
    unfold x
    rw [← ModuleCat.comp_apply]

    rw [cast_d, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  let z := liftSub E 0 ⟨x,h0⟩
  have hz : E.iCycles 0 z = x := iCycles_liftSub E 0 ⟨x,h0⟩
  have ht : (translateHomologyIso K d).inv (K.homologyπ d a) = E.homologyπ 0 z := by
    have he := translateHomologyIso_cycle K d z a (by
      change _ = (K.XIsoOfEq (add_zero d)).hom (E.iCycles 0 z)
      rw [hz]
      unfold x
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl)
    rw [← he, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  let e : (chainIndex (m : ℤ)).f m = 0 := sub_self _
  let t := (HomologicalComplex.cyclesMap f 0).hom z
  have hb : (C.extendCyclesIso (chainIndex m) e).hom t = b := by
    apply (ModuleCat.mono_iff_injective (C.iCycles m)).mp inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.extendCyclesIso_hom_iCycles, ModuleCat.comp_apply]
    have he : (C.extend (chainIndex m)).iCycles 0 t = f.f 0 x :=
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 0) z).trans (congrArg (f.f 0).hom hz)
    rw [he]
    exact (ConcreteCategory.congr_hom (offset_zero C m d) (K.iCycles d a)).trans h
  have hm := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 0) z
  have hh := ConcreteCategory.congr_hom (C.homologyπ_extendHomologyIso_hom (chainIndex m) e) t
  change (C.extendHomologyIso (chainIndex m) e).hom
    (HomologicalComplex.homologyMap f 0 ((translateHomologyIso K d).inv (K.homologyπ d a))) = _
  rw [ht]
  exact (congrArg (C.extendHomologyIso (chainIndex m) e).hom.hom hm).trans
    (hh.trans (congrArg (C.homologyπ m).hom hb))

end RegradingCycle


section BasisCycle
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

variable (R) in
def from_origin [IsEmpty κ] (x : X) :
    vectorPair R T.lab Finset.univ ⟶ HA.singularPair R (fullSupport X).1ᶜ :=
  HA.pairMap R _ _ (ContinuousMap.const _ x)
    (fun {v} hv => False.elim (hv (Subsingleton.elim v 0)))

theorem vector_chain_single (x : (vectorPair R T.lab Finset.univ).X 0) :
    ∃ c : R, x = c • ((HA.singularPairProj R {(0 : GA.E T.lab Finset.univ)}ᶜ).f 0).hom
      (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : GA.E T.lab Finset.univ))
        (1 : R) : HA.singularChain R _ 0) := by
  let E := GA.E T.lab Finset.univ
  let a := ((HA.singularPairProj R {(0 : E)}ᶜ).f 0)
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective a).mp inferInstance x
  change (C(HA.stdSimplex 0, E) →₀ R) at y
  let t := ContinuousMap.const (HA.stdSimplex 0) (0 : E)
  refine ⟨y t, ?_⟩
  rw [← map_smul]
  refine hy.symm.trans (congrArg a.hom ?_)
  change y = y t • Finsupp.single t 1
  apply Finsupp.ext
  intro u
  have e : u = t := ContinuousMap.ext (fun _ => Subsingleton.elim _ _)
  rw [e,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

theorem vector_point_coeff (x : X)
    (u : C(HA.stdSimplex 0, X)) (hu : ∀ a, u a = x)
    (v : (vectorPair R T.lab Finset.univ).homology 0) :
    ∃ (c : R) (z : (HA.singularPair R (fullSupport X).1ᶜ).cycles 0),
      (HA.singularPair R (fullSupport X).1ᶜ).iCycles 0 z =
        c • ((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0) ∧
      (HA.singularPair R (fullSupport X).1ᶜ).homologyπ 0 z =
        (HomologicalComplex.homologyMap (from_origin R T x) 0).hom v := by
  let D := vectorPair R T.lab Finset.univ
  obtain ⟨w, rfl⟩ := exists_rep R D 0 v
  obtain ⟨c,hc⟩ := vector_chain_single T ((D.iCycles 0).hom w)
  let t := ContinuousMap.const (HA.stdSimplex 0) (0 : GA.E T.lab Finset.univ)
  let g := ContinuousMap.const (GA.E T.lab Finset.univ) x
  let h : Set.MapsTo g {(0 : GA.E T.lab Finset.univ)}ᶜ (fullSupport X).1ᶜ :=
    fun {a} ha => False.elim (ha (Subsingleton.elim _ _))
  refine ⟨c,(HomologicalComplex.cyclesMap (from_origin R T x) 0).hom w,?_,by rw [map_class]⟩
  rw [map_cycle, hc, map_smul]
  apply congrArg (c • ·)
  have e : g.comp t = u := ContinuousMap.ext (fun a => (hu a).symm)
  have eq := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f 0) (HA.pairMap_proj R _ _ g h))
    (Finsupp.single t 1 : HA.singularChain R _ 0)
  have eq' : (((HA.singularFunctor R).map (X := TopCat.of (GA.E T.lab Finset.univ))
      (Y := TopCat.of X) g).f 0).hom (Finsupp.single t 1 : HA.singularChain R _ 0) =
      (Finsupp.single u 1 : HA.singularChain R X 0) := by
    rw [← e]
    unfold HA.singularFunctor
    show Finsupp.lmapDomain R R _ (Finsupp.single t 1) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  exact eq.trans (congrArg (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom) eq')

end BasisCycle

section SupportPoint
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.CechAlpha (hcl iCycles_liftSub liftSub)
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

/-- Compact Čech class of the singular point generator via the comparison q. -/
def dualPoint (x : X) : HA.compactCechH G d :=
  (ordinary T hT hr q b).symm
    ((HomologicalComplex.homologyMap (from_origin R T x) (GA.dimE T.lab Finset.univ)).hom (b 1))

theorem ordinary_vertex (z : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d) :
    ordinary T hT hr q b
        (q ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅) d).hom z)) =
      (HomologicalComplex.homologyMap (supportEval T hr b (fullSupport X))
          (GA.dimE T.lab Finset.univ)).hom
        (unshift (d := d) _ (twistedChains T R ∅ ∅ (fullSupport X)) z) := by
  haveI := vertex_iso T hT (fullSupport X)
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let E := (HomologicalComplex.homologyFunctor _ _ (GA.dimE T.lab Finset.univ)).mapIso
    (asIso (supportEval T hr b (fullSupport X)))
  let U := unshiftEquiv d (GA.dimE T.lab Finset.univ) (twistedChains T R ∅ ∅ (fullSupport X))
  change E.toLinearEquiv (U (V.toLinearEquiv.symm (q.symm (q (V.toLinearEquiv z))))) = E.toLinearEquiv (U z)
  rw [q.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem ordinary_chain
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (z : (HA.singularPair R (fullSupport X).1ᶜ).cycles (GA.dimE T.lab Finset.univ))
    (ha : a.val = (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅).f d
        (((twistedChains T R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift T))
            (show (chainIndex (chainShift T)).f (GA.dimE T.lab Finset.univ) = d from
              add_sub_cancel_right d _)).inv
          ((inv (supportEval T hr b (fullSupport X))).f (GA.dimE T.lab Finset.univ)
            ((HA.singularPair R (fullSupport X).1ᶜ).iCycles (GA.dimE T.lab Finset.univ) z)))) :
    ordinary T hT hr q b (q (hcl _ d a)) =
      (HA.singularPair R (fullSupport X).1ᶜ).homologyπ (GA.dimE T.lab Finset.univ) z := by
  let D := twistedChains T R ∅ ∅ (fullSupport X)
  let K := (HA.regradeFunctor R (chainShift T)).obj D
  let N := GA.dimE T.lab Finset.univ
  let ev := supportEval T hr b (fullSupport X)
  let i := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let e : (chainIndex (chainShift T)).f N = d := add_sub_cancel_right d _
  let t := HomologicalComplex.cyclesMap (inv ev) N z
  let v := (D.extendCyclesIso (chainIndex (chainShift T)) e).inv t
  have hu : (D.extendXIso (chainIndex (chainShift T)) e).hom (K.iCycles d v) = D.iCycles N t := by
    have h := ConcreteCategory.congr_hom (D.extendCyclesIso_hom_iCycles (chainIndex (chainShift T)) e) v
    have hv : (D.extendCyclesIso (chainIndex (chainShift T)) e).hom v = t := by
      unfold v
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl
    exact h.symm.trans (congrArg (D.iCycles N).hom hv)
  have hav : K.iCycles d v = (D.extendXIso (chainIndex (chainShift T)) e).inv
      ((inv ev).f N ((HA.singularPair R (fullSupport X).1ᶜ).iCycles N z)) := by
    have ht : D.iCycles N t = (inv ev).f N ((HA.singularPair R (fullSupport X).1ᶜ).iCycles N z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (inv ev) N) z
    rw [← ht, ← hu, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  have hv : liftSub _ d a = HomologicalComplex.cyclesMap i d v := by
    apply ImplicitAtlas.Full.XP.CechAlpha.iCycles_inj
    rw [iCycles_liftSub,ha]
    exact ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i i d) v).trans
      (congrArg (i.f d).hom hav)).symm
  have hac : hcl _ d a = (HomologicalComplex.homologyMap i d).hom (K.homologyπ d v) :=
    (congrArg (((virtualRel T R hT).obj (fullSupport X)).homologyπ d).hom hv).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality i d) v).symm
  rw [hac,ordinary_vertex, regrade_class D N d v t hu]
  have ht := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (inv ev) N) z
  change (HomologicalComplex.homologyMap ev N).hom (D.homologyπ N t) = _
  have ht' : (HomologicalComplex.homologyMap (inv ev) N).hom
      ((HA.singularPair R (fullSupport X).1ᶜ).homologyπ N z) = D.homologyπ N t := ht
  rw [← ht', ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id,
    HomologicalComplex.homologyMap_id]
  rfl


theorem point_basis (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (m : ℕ) (hm : m = 0) (e : (chainIndex d).f m = d)
    (v : (vectorPair R T.lab Finset.univ).homology m) :
    let D := HA.singularPair R (fullSupport X).1ᶜ
    ∃ (c : R) (z : D.cycles m),
      c • (D.extendXIso (chainIndex d) (show (chainIndex d).f 0 = d by
        change d-((0:ℕ):ℤ) = d; simp)).inv
          (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
            (Finsupp.single u 1 : HA.singularChain R X 0)) =
        (D.extendXIso (chainIndex d) e).inv (D.iCycles m z) ∧
      D.homologyπ m z = (HomologicalComplex.homologyMap (from_origin R T x) m).hom v := by
  subst m
  intro D
  obtain ⟨c,z,hz,hv⟩ := vector_point_coeff T x u hu v
  refine ⟨c,z,?_,hv⟩
  rw [hz,map_smul]

theorem dual_of_chain (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (ha : a.val = ((supportAt T hT hr b d (empty_shift T)).app (fullSupport X)).f d
      (((HA.singularPair R (fullSupport X).1ᶜ).extendXIso (chainIndex d)
          (show (chainIndex d).f 0 = d by change d-((0:ℕ):ℤ) = d; simp)).inv
        (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0)))) :
    ∃ c : R, dualPoint T hT hr q b x = q (hcl _ d (c • a)) := by
  let m := GA.dimE T.lab Finset.univ
  have hm : m = 0 := by
    simp [m,GA.dimE,show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]
  have e : (chainIndex d).f m = d := by change d-(m:ℤ) = d; rw [hm]; simp
  obtain ⟨c,z,hz,hv⟩ := point_basis T x u hu m hm e (b 1)
  refine ⟨c,?_⟩
  apply (ordinary T hT hr q b).injective
  rw [dualPoint, LinearEquiv.apply_symm_apply]
  refine hv.symm.trans (ordinary_chain T hT hr q b (c • a) z ?_).symm
  change c • a.val = _
  rw [ha,← map_smul,hz]
  exact supportAt_lift T hT hr b d (empty_shift T) (fullSupport X) m d e _
end SupportPoint

section DualStaircase
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.XP.CechAlpha (hcl)
open ImplicitAtlas.Full.SA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {i : ℤ} (T : GA.Atlas X κ (i+1))
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology (i+1) ≃ₗ[R] HA.compactCechH G (i+1))
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    {p : ℕ} (f : C(VFC.Rn p,X)) (hf : Topology.IsOpenEmbedding f)

theorem at_first_vertex (p : ℕ) (a : Pt 0) :
    affE (stepVertices (Nat.zero_le p)) a = standardVertices p 0 := by
  have he : ∑ j : Fin 1, a.val j = (1 : NNReal) := a.property
  have h : a.val (0 : Fin 1) = 1 := by simpa using he
  rw [affE_apply]
  simp [h,stepVertices]

theorem dual_stair :
    ∃ c : R, dualPoint T hT hr q b (f (standardVertices p 0)) =
      q (hcl _ (i+1) (c • pointLift f i (supportAt T hT hr b (i+1) (empty_shift T)))) := by
  let u := f.comp (affE (stepVertices (Nat.zero_le p)))
  have hu : ∀ a, u a = f (standardVertices p 0) := fun a => congrArg f (at_first_vertex p a)
  apply dual_of_chain T hT hr q b _ u hu
  let e : (chainIndex (i+1)).f 0 = i+1 := by change i+1-((0:ℕ):ℤ) = i+1; simp
  have hs : stairPoint i R f =
      (degLift i R (wholeK X) 0 e).hom (pairSimplex R (wholeK X).1 u) := by
    unfold stairPoint stairGlobal
    rw [dif_pos (Nat.zero_le p)]
    exact degLift_relocate i e _
  change ((supportAt T hT hr b (i+1) (empty_shift T)).app (wholeK X)).f (i+1) (stairPoint i R f) = _
  rw [hs]
  rfl

include hf in
theorem dual_staircase (he : i+1 = p)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) G)
    (hq : VA.comparisonSquare (virtualRel T R hT) G j (i+1) q) :
    let C := stairCover f hf
    let H := virtualRel T R hT
    let u := supportAt T hT hr b (i+1) (empty_shift T)
    ∃ (r : R) (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero H)).d (i+1) (i+1+1)).hom),
      dualPoint T hT hr q b (f (standardVertices p 0)) =
        (HA.CompactCech.refinementRelations G (i+1)).mkQ (HA.CompactCech.coverIn G (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ S : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow H).app (C.overlap S.val)).f (i+1-p)).hom (w.val p S) =
          (((HA.truncArrow H).app (C.overlap S.val)).f (i+1-p)).hom
            (((u.app (C.overlap S.val)).f (i+1-p)).hom (r • stairFinal i R f hf p S)) ∧
        (S.val ≠ stairFaces p p → w.val p S = 0) := by
  intro C H u
  obtain ⟨r,hr'⟩ := dual_stair T hT hr q b f
  obtain ⟨w,hw,hcomp⟩ := compare_scaled f hf j i u he (empty_index_comparison T hT) q hq r
  exact ⟨r,w,hr'.trans hw,fun S => ⟨hcomp S,fun hS =>
    staircase_offtop f hf i u S hS r _ (hcomp S)⟩⟩

end DualStaircase
#print axioms at_first_vertex
#print axioms dual_stair
#print axioms dual_staircase
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

