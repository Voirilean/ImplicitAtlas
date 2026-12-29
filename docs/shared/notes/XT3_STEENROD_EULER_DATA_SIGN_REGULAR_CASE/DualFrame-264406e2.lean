import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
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



/- The horizontal shuffle follows HA/PointHomotopy/Basic, §Zero.
We need the representative itself, uniformly in the other factor and
under changes of obstruction coordinates. -/
section PointUnit
open HomologicalComplex
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.Impl.LocalCross ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def flatPath (n : ℕ) : LatticePath n 0 where
  pos k := (k,0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl,rfl⟩

private theorem flat_eq (n : ℕ) (π : LatticePath n 0) : π = flatPath n := by
  have hs (i : Fin (n+1)) : (π.pos i).1.val = i.val := by
    induction i using Fin.induction with
    | zero => rw [π.start]
    | succ i ih =>
      obtain ⟨h,_⟩|⟨_,h⟩ := π.step i
      · rw [h,ih]
        rfl
      · have e (j : Fin (n+1)) : (π.pos j).2 = 0 := Fin.ext (by have := (π.pos j).2.isLt; omega)
        rw [e,e] at h
        simp at h
  have he : π.pos = (flatPath n).pos :=
    funext fun i => Prod.ext (Fin.ext (hs i)) (Fin.ext (by change (π.pos i).2.val = 0; have := (π.pos i).2.isLt; omega))
  cases π
  unfold flatPath at *
  congr

def atom (y : Y) : (singularPair R {y}ᶜ).X 0 :=
  ((singularPairProj R {y}ᶜ).f 0).hom' (Finsupp.single (ContinuousMap.const (stdSimplex 0) y) 1)

theorem atom_cycle (y : Y) :
    ∃ z : (singularPair R {y}ᶜ).cycles 0,
      (singularPair R {y}ᶜ).iCycles 0 z = atom R y := by
  apply ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl.exists_cycle
  rw [(singularPair R {y}ᶜ).shape _ _ (by simp [ComplexShape.down_Rel])]
  rfl

def pointUnit (y : Y) : pointH R y 0 :=
  (singularPair R {y}ᶜ).homologyπ 0 (Classical.choose (atom_cycle R y))

theorem atom_map (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (h : f x = y) : pointMap R x y 0 f hf (pointUnit R x) = pointUnit R y := by
  let u := pairMap R _ _ f hf
  let z := Classical.choose (atom_cycle R x)
  let w := Classical.choose (atom_cycle R y)
  have h1 : (u.f 0).hom' (atom R x) = atom R y := by
    have hv : f.comp (ContinuousMap.const (stdSimplex 0) x) =
        ContinuousMap.const (stdSimplex 0) y := ContinuousMap.ext fun _ => h
    unfold u atom
    rw [adjoin_pairMap_f,adjoin_relativeChainMap_single,hv]
  have h2 : cyclesMap u 0 z = w := by
    apply (ModuleCat.mono_iff_injective ((singularPair R {y}ᶜ).iCycles 0)).mp inferInstance
    have h3 : (singularPair R {x}ᶜ).iCycles 0 z = atom R x := Classical.choose_spec (atom_cycle R x)
    exact (ConcreteCategory.congr_hom (cyclesMap_i u 0) z).trans
      ((congrArg (u.f 0).hom h3).trans (h1.trans (Classical.choose_spec (atom_cycle R y)).symm))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality u 0) z).trans
    (congrArg ((singularPair R {y}ᶜ).homologyπ 0).hom h2)

def insertPoint (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),continuous_id.prod_mk continuous_const⟩

theorem insertPoint_rel (A : Set X) (y : Y) :
    Set.MapsTo (insertPoint y) A (relativeShuffleSet A {y}ᶜ) :=
  fun _ h => Or.inl ⟨h,trivial⟩

theorem insertPoint_punctured (x : X) (y : Y) :
    Set.MapsTo (insertPoint y) {x}ᶜ {(x,y)}ᶜ :=
  fun _ h e => h (congrArg Prod.fst (show (_,y) = (x,y) from e))

theorem shuffle_atom (A : Set X) (n : ℕ) (y : Y) (a : (singularPair R A).X n) :
    relativeShuffle R A {y}ᶜ n 0 a (atom R y) =
      ((pairMap R _ _ _ (insertPoint_rel A y)).f n).hom' a := by
  letI : Unique (LatticePath n 0) := ⟨⟨flatPath n⟩,flat_eq n⟩
  obtain ⟨w,rfl⟩ := singularPairProj_surjective R A n a
  induction w using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | hsingle σ r =>
    change C(stdSimplex n, X) at σ
    have hi : (flatPath n).invCount = 0 := by simp [LatticePath.invCount,flatPath]
    have he : shuffleSimplex (flatPath n) σ (ContinuousMap.const (stdSimplex 0) y) =
        (insertPoint y).comp σ := by
      have h (u : stdSimplex n) (i : Fin (n+1)) :
          (∑ k : Fin (n+1), u.val k * (if k = i then 1 else 0)) = u.val i := by simp
      exact ContinuousMap.ext fun u => Prod.ext (congrArg σ (Subtype.ext (funext (h u)))) rfl
    unfold atom
    rw [relativeShuffle_apply_single,Fintype.sum_unique,adjoin_pairMap_f,
      adjoin_relativeChainMap_single]
    simp only [show (default : LatticePath n 0) = flatPath n from rfl,Nat.zero_mul,
      Nat.mul_zero,zero_add,hi,pow_zero,mul_one,he]
    rfl

theorem pointUnit_right (l : RelativeShuffleLeibniz R) (x : X) (y : Y) (n : ℕ)
    (a : pointH R x n) :
    pointCross R l x y n 0 (a ⊗ₜ[R] pointUnit R y) =
      pointMap R x (x,y) n (insertPoint y) (insertPoint_punctured x y) a := by
  obtain ⟨z,rfl⟩ := LocalProduct.class_surjective (singularPair R {x}ᶜ) n a
  let b := Classical.choose (atom_cycle R y)
  let P := pairMap R _ _ _ (insertPoint_rel {x}ᶜ y)
  let D := singularPair R (relativeShuffleSet {x}ᶜ {y}ᶜ)
  have he : LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ n 0 l z b = cyclesMap P n z := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
    have h := LocalProduct.shuffleCycle_rep R {x}ᶜ {y}ᶜ n 0 l z b
    have hb : ((singularPair R {y}ᶜ).iCycles 0).hom b = atom R y := Classical.choose_spec (atom_cycle R y)
    rw [hb,shuffle_atom] at h
    exact h.trans (ConcreteCategory.congr_hom (cyclesMap_i P n) z).symm
  refine (pointCross_rep R l x y n 0 z b).trans ?_
  rw [he]
  have hπ : (D.homologyπ (n+0)).hom (cyclesMap P n z) =
      homologyMap P n ((singularPair R {x}ᶜ).homologyπ n z) :=
    (ConcreteCategory.congr_hom (homologyπ_naturality P n) z).symm
  rw [hπ]
  exact (homologyMap_cast R (rfl : ({x}ᶜ : Set X) = {x}ᶜ)
    (pointShuffleSet x y) (insertPoint y) (insertPoint_rel _ y)
    (insertPoint_punctured x y) n ((singularPair R {x}ᶜ).homologyπ n z)).symm

end PointUnit

section ObsAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] [IsEmpty κ] (L : GA.Labels.{0,0} κ)

omit [DecidableEq κ] in
theorem empty_dimE (I : Finset κ) : GA.dimE L I = 0 := by
  simp [GA.dimE, show I = ∅ from Subsingleton.elim _ _]

def atomAt {Y : Type} [TopologicalSpace Y] (y : Y) (m : ℕ) (hm : m = 0) :
    HA.pointH R y m :=
  (eqToHom (congrArg (HA.pointH R y) hm.symm)).hom (pointUnit R y)

def obsAtom (I : Finset κ) : GA.ObsLine L I R :=
  atomAt R (0 : GA.E L I) (GA.dimE L I) (empty_dimE L I)

end ObsAtom


section ObsCrossUnit
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.NormalProduct
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem homeo_atom (e : X ≃ₜ Y) (x : X) (m : ℕ) (hm : m = 0) :
    HA.pointHomeomorph R e x m (atomAt R x m hm) = atomAt R (e x) m hm := by
  subst m
  exact atom_map R x (e x) ⟨e,e.continuous⟩ (fun _ h he => h (e.injective he)) rfl

theorem inverseCross_atom (l : HA.RelativeShuffleLeibniz R)
    (w : X × Y) (x : X) (v : Y) (hw : w = (x,v)) (r m n : ℕ) (hr : r = m+n)
    (hb : Function.Bijective (HA.pointCross R l x v m n))
    (hz : r = 0) (hm : m = 0) (hn : n = 0) :
    inverseCross R l w x v hw r m n hr hb (atomAt R w r hz) =
      atomAt R x m hm ⊗ₜ[R] atomAt R v n hn := by
  subst w
  subst r
  subst m
  subst n
  change (LinearEquiv.ofBijective _ hb).symm (pointUnit R (x,v)) =
    pointUnit R x ⊗ₜ[R] pointUnit R v
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact ((pointUnit_right R l x v 0 (pointUnit R x)).trans
    (atom_map R x (x,v) (insertPoint v) (insertPoint_punctured x v) rfl)).symm

variable [T2Space X] [CompactSpace X] {κ : Type} [DecidableEq κ]
    [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)

theorem obsCross_atom (u : GA.NormalProductLaws T R) (I : Finset κ) :
    obsCross T R u I (obsAtom R T.lab I) (obsAtom R T.lab (Finset.univ \ I)) =
      obsAtom R T.lab Finset.univ := by
  unfold obsCross
  apply (LinearEquiv.symm_apply_eq _).mpr
  unfold GA.obsDecomposition obsAtom
  rw [LinearEquiv.trans_apply]
  have h := homeo_atom R (coordinates T.lab (Finset.subset_univ I)) 0 _ (empty_dimE T.lab Finset.univ)
  let s := Finset.subset_univ I
  let F := inverseCross R u.leibniz (coordinates T.lab s 0) _ _
    (coordinates_zero T.lab s) _ _ _ (sum_dim T.lab s) (u.obs I Finset.univ s)
  exact ((congrArg F h).trans (inverseCross_atom R u.leibniz _ _ _ (coordinates_zero T.lab s)
    _ _ _ (sum_dim T.lab s) (u.obs I Finset.univ s) (empty_dimE T.lab Finset.univ)
      (empty_dimE T.lab I) (empty_dimE T.lab (Finset.univ \ I)))).symm

theorem obs_scalar (u : GA.NormalProductLaws T R)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) (r : R)
    (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    b.symm (obsCross T R u ∅ (obsAtom R T.lab ∅) (obsAtom R T.lab (Finset.univ \ ∅))) * r = 1 := by
  rw [obsCross_atom, mul_comm, ← smul_eq_mul, ← map_smul, ← hb,b.symm_apply_apply]

end ObsCrossUnit

section ProjectUnit
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def dropPoint [Subsingleton Y] : C(X × Y,X) := ⟨Prod.fst,continuous_fst⟩

theorem dropPoint_rel [Subsingleton Y] (x : X) (y : Y) :
    Set.MapsTo dropPoint {(x,y)}ᶜ {x}ᶜ :=
  fun _ h e => h (Prod.ext e (Subsingleton.elim _ _))

theorem drop_pointUnit [Subsingleton Y] (l : HA.RelativeShuffleLeibniz R)
    (x : X) (y : Y) (k m : ℕ) (hm : m = 0) (a : HA.pointH R x k) :
    HA.pointMap R (x,y) x (k+m) dropPoint (dropPoint_rel x y)
      (HA.pointCross R l x y k m (a ⊗ₜ[R] atomAt R y m hm)) =
        HA.relCast R (congrArg (HA.pointH R x) (show k = k+m by rw [hm,Nat.add_zero])) a := by
  subst m
  change HA.pointMap R (x,y) x k dropPoint (dropPoint_rel x y)
      (HA.pointCross R l x y k 0 (a ⊗ₜ[R] pointUnit R y)) = a
  rw [pointUnit_right]
  let P := HA.pairMap R _ _ (insertPoint y) (insertPoint_punctured x y)
  let Q := HA.pairMap R _ _ dropPoint (dropPoint_rel x y)
  have h : P ≫ Q = 𝟙 _ := by
    unfold P Q
    rw [HA.pairMap_comp]
    exact HA.pairMap_id R {x}ᶜ (fun _ h => h)
  have e := HomologicalComplex.homologyMap_comp P Q k
  rw [h,HomologicalComplex.homologyMap_id] at e
  exact ConcreteCategory.congr_hom e.symm a

end ProjectUnit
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
      v = c • pointUnit R (0 : GA.E T.lab Finset.univ) ∧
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
  refine ⟨c,(HomologicalComplex.cyclesMap (from_origin R T x) 0).hom w,?_,?_,by rw [map_class]⟩
  · have hw : w = c • Classical.choose (atom_cycle R (0 : GA.E T.lab Finset.univ)) := by
      apply (ModuleCat.mono_iff_injective (D.iCycles 0)).mp inferInstance
      rw [map_smul,Classical.choose_spec (atom_cycle R (0 : GA.E T.lab Finset.univ))]
      exact hc
    rw [hw,map_smul]
    rfl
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
      v = c • atomAt R (0 : GA.E T.lab Finset.univ) m hm ∧
      c • (D.extendXIso (chainIndex d) (show (chainIndex d).f 0 = d by
        change d-((0:ℕ):ℤ) = d; simp)).inv
          (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
            (Finsupp.single u 1 : HA.singularChain R X 0)) =
        (D.extendXIso (chainIndex d) e).inv (D.iCycles m z) ∧
      D.homologyπ m z = (HomologicalComplex.homologyMap (from_origin R T x) m).hom v := by
  subst m
  intro D
  obtain ⟨c,z,hc,hz,hv⟩ := vector_point_coeff T x u hu v
  refine ⟨c,z,hc,?_,hv⟩
  rw [hz,map_smul]

theorem dual_of_chain (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (ha : a.val = ((supportAt T hT hr b d (empty_shift T)).app (fullSupport X)).f d
      (((HA.singularPair R (fullSupport X).1ᶜ).extendXIso (chainIndex d)
          (show (chainIndex d).f 0 = d by change d-((0:ℕ):ℤ) = d; simp)).inv
        (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0)))) :
    ∃ c : R, b 1 = c • obsAtom R T.lab Finset.univ ∧ dualPoint T hT hr q b x = q (hcl _ d (c • a)) := by
  let m := GA.dimE T.lab Finset.univ
  have hm : m = 0 := by
    simp [m,GA.dimE,show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]
  have e : (chainIndex d).f m = d := by change d-(m:ℤ) = d; rw [hm]; simp
  obtain ⟨c,z,hc,hz,hv⟩ := point_basis T x u hu m hm e (b 1)
  refine ⟨c,hc,?_⟩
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
    ∃ c : R, b 1 = c • obsAtom R T.lab Finset.univ ∧ dualPoint T hT hr q b (f (standardVertices p 0)) =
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
      b 1 = r • obsAtom R T.lab Finset.univ ∧
      dualPoint T hT hr q b (f (standardVertices p 0)) =
        (HA.CompactCech.refinementRelations G (i+1)).mkQ (HA.CompactCech.coverIn G (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ S : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow H).app (C.overlap S.val)).f (i+1-p)).hom (w.val p S) =
          (((HA.truncArrow H).app (C.overlap S.val)).f (i+1-p)).hom
            (((u.app (C.overlap S.val)).f (i+1-p)).hom (r • stairFinal i R f hf p S)) ∧
        (S.val ≠ stairFaces p p → w.val p S = 0) := by
  intro C H u
  obtain ⟨r,hb,hr'⟩ := dual_stair T hT hr q b f
  obtain ⟨w,hw,hcomp⟩ := compare_scaled f hf j i u he (empty_index_comparison T hT) q hq r
  exact ⟨r,w,hb,hr'.trans hw,fun S => ⟨hcomp S,fun hS =>
    staircase_offtop f hf i u S hS r _ (hcomp S)⟩⟩

end DualStaircase

section SliceVertex

open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

def sliceBack : C(↥(deform T ∅ ∅), SliceSpace T ∅) :=
  ⟨fun m => (⟨m.val.2.2,m.property.2.1⟩,0),
    (continuous_subtype_val.snd.snd.subtype_mk _).prod_mk continuous_const⟩

theorem slice_back (x : ↥(deform T ∅ ∅)) :
    sliceMap T ∅ (sliceBack T x) = x := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

theorem back_slice (x : SliceSpace T ∅) :
    sliceBack T (sliceMap T ∅ x) = x :=
  Prod.ext rfl (Subsingleton.elim _ _)

variable (R) in
theorem slice_raw_iso (K : KSet X) : IsIso (sliceRawMap T R ∅ K) := by
  let g := HA.pairMap R (VA.supp T ∅ ∅ K)ᶜ (sliceSupport T ∅ K)ᶜ (sliceBack T) (by
    intro x hx he
    exact hx (by simpa only [sliceSupport, Set.mem_preimage, slice_back] using he))
  refine ⟨g, ?_, ?_⟩
  · unfold g sliceRawMap
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (back_slice T)
  · unfold g sliceRawMap
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (slice_back T)

omit [IsEmpty κ] [Fintype κ] [DecidableEq κ] in
theorem fixed_of_iso (L : GA.Labels.{0,0} κ) (I : Finset κ)
    (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L I → (C ⟶ C)) (σ : GA.Gamma L I → (D ⟶ D))
    (f : C ⟶ D) (h : ∀ g, ρ g ≫ f = f ≫ σ g) [IsIso f] :
    IsIso (fixedMap R L I C ρ D σ f h) := by
  have hi (g) : σ g ≫ inv f = inv f ≫ ρ g := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have he (u : C ⟶ C) (hu : ∀ g, ρ g ≫ u = u ≫ ρ g) (e : u = 𝟙 C) :
      fixedMap R L I C ρ C ρ u hu = 𝟙 _ := by
    subst u
    exact fixedMap_id R L I C ρ
  have he' (u : D ⟶ D) (hu : ∀ g, σ g ≫ u = u ≫ σ g) (e : u = 𝟙 D) :
      fixedMap R L I D σ D σ u hu = 𝟙 _ := by
    subst u
    exact fixedMap_id R L I D σ
  refine ⟨fixedMap R L I D σ C ρ (inv f) hi, ?_, ?_⟩
  · rw [fixedMap_comp]
    exact he _ _ (IsIso.hom_inv_id f)
  · rw [fixedMap_comp]
    exact he' _ _ (IsIso.inv_hom_id f)

variable (R) in
theorem slice_iso (K : KSet X) : IsIso (sliceChainMap T R ∅ K) := by
  haveI := slice_raw_iso R T K
  exact fixed_of_iso T.lab Finset.univ _ _ (sliceChainAct T R ∅ K)
    (deformChainAct T R ∅ ∅ K) (sliceRawMap T R ∅ K) (sliceRawMap_equivariant T R ∅ K)

theorem vertex_slice_iso (K : KSet X) (N : ℕ)
    (hN : (chainIndex (chainShift T)).f N = 0) :
    IsIso (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) N ≫
      relVertexClass T R hT ∅ K N hN) := by
  haveI := slice_iso R T K
  haveI := vertex_iso T hT K
  unfold relVertexClass
  infer_instance


abbrev sliceN := GA.regDim T ∅ + GA.dimE T.lab (Finset.univ \ ∅)

omit [IsEmpty κ] in
theorem sliceN_index (hd : 0 ≤ d) : (chainIndex (chainShift T)).f (sliceN T) = 0 := by
  change d + (GA.dimE T.lab Finset.univ : ℤ) - (sliceN T : ℤ) = 0
  have h0 : GA.dimE T.lab ∅ = 0 := by simp [GA.dimE]
  simp only [sliceN, GA.regDim, Finset.sdiff_empty, h0, Nat.cast_zero, add_zero, Nat.cast_add,
    Int.toNat_of_nonneg hd, sub_self]

def sliceToZero (K : KSet X) (hd : 0 ≤ d) :
    (sliceChains T R ∅ K).homology (sliceN T) ≅ ((virtualRel T R hT).obj K).homology 0 :=
  letI := vertex_slice_iso T hT K (sliceN T) (sliceN_index T hd)
  asIso (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) (sliceN T) ≫
    relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd))

/-- Compute the orientation coefficient at every compact support directly
from the unique slice representative of the given virtual zeroth class. -/
theorem slice_value (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (z : ((virtualRel T R hT).obj K).homology 0)
    (w : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    HomologicalComplex.homologyMap
        (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (obsCross T R u ∅ w v) ≫
          toPoint (sliceSupport T ∅ K) (y, 0) (slice_point_mem T ∅ K x hx y p))
        (sliceN T) ((sliceToZero T hT K hd).inv z) =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) w) ⊗ₜ[R] v) := by
  let f := sliceToZero T hT K hd
  have hz : relVertexClass T R hT ∅ K _ (sliceN_index T hd)
      (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) _ (f.inv z)) = z :=
    congrArg (fun g => g.hom z) f.inv_hom_id
  have h := hj.2 ∅ K x hx y p hy (sliceN_index T hd) (f.inv z) w v
  rw [hz] at h
  exact h

end SliceVertex


section ReadVertex
open ImplicitAtlas.Full.VA
variable {R : Type} [CommRing R]

theorem extend_cycle_rep (D : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ)
    (p : ℕ) (e : (chainIndex m).f p = 0) (z : D.cycles p) :
    ∃ t : (D.extend (chainIndex m)).cycles 0,
      (D.extend (chainIndex m)).iCycles 0 t = (D.extendXIso (chainIndex m) e).inv (D.iCycles p z) ∧
      (D.extend (chainIndex m)).homologyπ 0 t =
        (D.extendHomologyIso (chainIndex m) e).inv (D.homologyπ p z) := by
  let E := D.extendCyclesIso (chainIndex m) e
  let t := E.inv z
  have ht : E.hom t = z := by
    unfold t
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  refine ⟨t,?_,?_⟩
  · have h : (D.extendXIso (chainIndex m) e).hom ((D.extend (chainIndex m)).iCycles 0 t) =
        D.iCycles p z := (ConcreteCategory.congr_hom
          (D.extendCyclesIso_hom_iCycles (chainIndex m) e) t).symm.trans
            (congrArg (D.iCycles p).hom ht)
    rw [← h]
    exact (ConcreteCategory.congr_hom (D.extendXIso (chainIndex m) e).hom_inv_id ((D.extend (chainIndex m)).iCycles 0 t)).symm
  · have h : (D.extendHomologyIso (chainIndex m) e).hom
        ((D.extend (chainIndex m)).homologyπ 0 t) = D.homologyπ p z :=
      (ConcreteCategory.congr_hom (D.homologyπ_extendHomologyIso_hom (chainIndex m) e) t).trans
        (congrArg (D.homologyπ p).hom ht)
    rw [← h]
    exact (ConcreteCategory.congr_hom (D.extendHomologyIso (chainIndex m) e).hom_inv_id ((D.extend (chainIndex m)).homologyπ 0 t)).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

theorem vertex_row (K : KSet X) (p : ℕ) (k : ℤ) (hk : k = 0)
    (e : (chainIndex d).f p = k)
    (z : (HA.singularPair R K.1ᶜ).cycles p)
    (x : ((HA.degreeZero (virtualRel T R hT)).obj K).X k)
    (hx : (((HA.zeroArrow (virtualRel T R hT)).app K).f k).hom x =
      (((HA.truncArrow (virtualRel T R hT)).app K).f k).hom
        (((supportAt T hT hr b d (empty_shift T)).app K).f k
          (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex d) e).inv
            ((HA.singularPair R K.1ᶜ).iCycles p z)))) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (((virtualRel T R hT).obj K).homology 0) k hk).hom x =
      relVertexClass T R hT ∅ K p (by rw [empty_shift,e,hk])
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) p
          ((HA.singularPair R K.1ᶜ).homologyπ p z)) := by
  cases hk
  let D := twistedChains T R ∅ ∅ K
  let g := inv (supportEval T hr b K)
  let v := HA.vertexIncl (relDiagram T R hT K) ∅
  let a := HomologicalComplex.cyclesMap g p z
  let he : (chainIndex (chainShift T)).f p = 0 := by rw [empty_shift,e]
  obtain ⟨t,ht,hπ⟩ := extend_cycle_rep D (chainShift T) p he a
  let c := HomologicalComplex.cyclesMap v 0 t
  have h : ((supportAt T hT hr b d (empty_shift T)).app K).f 0
      (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex d) e).inv
        ((HA.singularPair R K.1ᶜ).iCycles p z)) = ((virtualRel T R hT).obj K).iCycles 0 c := by
    rw [supportAt_lift]
    have ha : D.iCycles p a = g.f p ((HA.singularPair R K.1ᶜ).iCycles p z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g p) z
    rw [ha] at ht
    exact ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i v 0) t).trans
      (congrArg (v.f 0).hom ht)).symm
  refine (row_value K 0 rfl x _ c h hx).trans ?_
  have hπ' : (D.extend (chainIndex (chainShift T))).homologyπ 0 t =
      (D.extendHomologyIso (chainIndex (chainShift T)) he).inv
        (HomologicalComplex.homologyMap g p ((HA.singularPair R K.1ᶜ).homologyπ p z)) :=
    hπ.trans (congrArg (D.extendHomologyIso (chainIndex (chainShift T)) he).inv.hom
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g p) z).symm)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality v 0) t).symm.trans
    (congrArg (HomologicalComplex.homologyMap v 0).hom hπ')

end ReadVertex

section UntwistSlice
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso slice_raw_iso slice_iso

def liftSingular (K : KSet X) :
    HA.singularPair R K.1ᶜ ⟶ sliceChains T R ∅ K :=
  inv (supportEval T hr b K) ≫ inv (sliceChainMap T R ∅ K)

variable (R) in
def asSlice (K : KSet X) :
    HA.singularPair R K.1ᶜ ⟶ HA.singularPair R (sliceSupport T ∅ K)ᶜ :=
  (zero_pair R T hr K).hom ≫ inv (sliceRawMap T R ∅ K)

theorem liftSingular_eval (K : KSet X) :
    liftSingular T hr b K ≫ evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1) =
      asSlice R T hr K := by
  let E := supportEval T hr b K
  let i := sliceChainMap T R ∅ K
  let g := sliceRawMap T R ∅ K
  let e := evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1)
  let f := evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ K) (b 1)
  have he : i ≫ f = e ≫ g :=
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains
      T.lab Finset.univ _ _ _ _ g (sliceRawMap_equivariant T R ∅ K) (b 1)
  have hf : E ≫ (zero_pair R T hr K).hom = f := by
    unfold E supportEval
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (inv E ≫ inv i) ≫ e = (zero_pair R T hr K).hom ≫ inv g
  rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc, ← he, IsIso.inv_hom_id_assoc,
    ← hf, IsIso.inv_hom_id_assoc]

theorem liftSingular_vertex (hd : 0 ≤ d) (K : KSet X)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T)) :
    (sliceToZero T hT K hd).inv
      (relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a)) =
      HomologicalComplex.homologyMap (liftSingular T hr b K) (sliceN T) a := by
  let z := HomologicalComplex.homologyMap (liftSingular T hr b K) (sliceN T) a
  have he : liftSingular T hr b K ≫ sliceChainMap T R ∅ K = inv (supportEval T hr b K) := by
    rw [liftSingular, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hz : HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) (sliceN T) z =
      HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a := by
    unfold z
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, he]
  rw [← hz]
  change (sliceToZero T hT K hd).inv ((sliceToZero T hT K hd).hom z) = z
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

theorem liftSingular_eval_all (K : KSet X) (ω : GA.ObsLine T.lab Finset.univ R)
    (N : ℕ) (a : (HA.singularPair R K.1ᶜ).homology N) :
    HomologicalComplex.homologyMap (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) ω) N
        (HomologicalComplex.homologyMap (liftSingular T hr b K) N a) =
      b.symm ω • HomologicalComplex.homologyMap (asSlice R T hr K) N a := by
  let z := HomologicalComplex.homologyMap (liftSingular T hr b K) N a
  have h := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_smul
    R T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1) (b.symm ω) N z
  have he : b.symm ω • b 1 = ω := by rw [← map_smul, smul_eq_mul,mul_one,b.apply_symm_apply]
  rw [he] at h
  refine h.trans (congrArg (b.symm ω • ·) ?_)
  have heq := congrArg (fun g => HomologicalComplex.homologyMap g N) (liftSingular_eval T hr b K)
  dsimp only at heq
  rw [HomologicalComplex.homologyMap_comp] at heq
  exact ConcreteCategory.congr_hom heq a

theorem singular_frame (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T))
    (w : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    let z := relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a)
    b.symm (obsCross T R u ∅ w v) • HomologicalComplex.homologyMap
        (asSlice R T hr K ≫ toPoint (sliceSupport T ∅ K) (y, 0)
          (slice_point_mem T ∅ K x hx y p)) (sliceN T) a =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) w) ⊗ₜ[R] v) := by
  intro z
  refine Eq.trans ?_ (slice_value T hT O u e j hj hd K x hx y p hy z w v)
  unfold z
  rw [liftSingular_vertex, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    ModuleCat.comp_apply,ModuleCat.comp_apply,liftSingular_eval_all,map_smul]


def zeroSlice : C(X, SliceSpace T ∅) :=
  (sliceBack T).comp (toContinuousMap (zero_deformation T hr))

theorem zeroSlice_mem (K : KSet X) (x : X) :
    zeroSlice T hr x ∈ sliceSupport T ∅ K ↔ x ∈ K.1 := by
  change sliceMap T ∅ (sliceBack T (zero_deformation T hr x)) ∈ VA.supp T ∅ ∅ K ↔ _
  rw [slice_back,zero_deformation_supp]

variable (R) in
theorem asSlice_pair (K : KSet X) :
    asSlice R T hr K = HA.pairMap R K.1ᶜ (sliceSupport T ∅ K)ᶜ (zeroSlice T hr)
      (fun x hx he => hx ((zeroSlice_mem T hr K x).mp he)) := by
  unfold asSlice
  rw [IsIso.comp_inv_eq]
  dsimp only [zero_pair,sliceRawMap]
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun x => (slice_back T (zero_deformation T hr x)).symm)

theorem zeroSlice_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    Set.MapsTo (zeroSlice T hr) K.1ᶜ {(y,(0 : GA.E T.lab (Finset.univ \ ∅)))}ᶜ := by
  intro a ha he
  have e : zeroSlice T hr a = (y,0) := he
  exact ha ((zeroSlice_mem T hr K a).mp
    (by rw [e]; exact slice_point_mem T ∅ K x hx y p))

variable (R) in
theorem asSlice_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    asSlice R T hr K ≫ toPoint (sliceSupport T ∅ K) (y,0) (slice_point_mem T ∅ K x hx y p) =
      HA.pairMap R _ _ (zeroSlice T hr) (zeroSlice_point T hr K x hx y p) := by
  rw [asSlice_pair, toPoint, HA.pairMap_comp]
  rfl

end UntwistSlice

section ProjectFrame
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

def regularBase : C(X,T.Regular ∅) := dropPoint.comp (zeroSlice T hr)

theorem regularBase_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    Set.MapsTo (regularBase T hr) K.1ᶜ {y}ᶜ :=
  (dropPoint_rel y (0 : GA.E T.lab (Finset.univ \ ∅))).comp (zeroSlice_point T hr K x hx y p)

theorem frame_proj (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T))
    (r : R) (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    let z := relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) (r • a))
    HA.relCast R (congrArg (HA.pointH R y)
      (show GA.regDim T ∅ = sliceN T by unfold sliceN; rw [empty_dimE,Nat.add_zero]))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) (obsAtom R T.lab ∅))) =
      HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr) (regularBase_point T hr K x hx y p)) (sliceN T) a := by
  intro z
  have h := singular_frame T hT hr b O u e j hj hd K x hx y p hy (r • a)
    (obsAtom R T.lab ∅) (obsAtom R T.lab (Finset.univ \ ∅))
  dsimp only at h
  rw [asSlice_point R T hr K x hx y p,map_smul,smul_smul,obs_scalar R T u b r hb,one_smul] at h
  let v := (0 : GA.E T.lab (Finset.univ \ ∅))
  let η := (eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) (obsAtom R T.lab ∅))
  refine (drop_pointUnit R u.leibniz y v _ _ (empty_dimE T.lab (Finset.univ \ ∅)) η).symm.trans ?_
  refine (congrArg (HA.pointMap R (y,v) y (sliceN T) dropPoint (dropPoint_rel y v)) h.symm).trans ?_
  let P := HA.pairMap R _ _ (zeroSlice T hr) (zeroSlice_point T hr K x hx y p)
  let Q := HA.pairMap R _ _ dropPoint (dropPoint_rel y v)
  have ePQ := HomologicalComplex.homologyMap_comp P Q (sliceN T)
  unfold P Q at ePQ
  rw [HA.pairMap_comp] at ePQ
  exact ConcreteCategory.congr_hom ePQ.symm a

end ProjectFrame

section FrameCast
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

omit [IsEmpty κ] [Fintype κ] in
theorem frame_index (m : ℕ) (hm : d = m) : GA.regDim T ∅ = m := by
  simp [GA.regDim,GA.dimE,hm]

theorem frame_proj_cast (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (m : ℕ) (hm : d = m) (a : (HA.singularPair R K.1ᶜ).homology m)
    (r : R) (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    let z := relVertexClass T R hT ∅ K m (by rw [empty_shift]; exact sub_eq_zero.mpr hm)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) m (r • a))
    HA.relCast R (congrArg (HA.pointH R y) (frame_index T m hm))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) (obsAtom R T.lab ∅))) =
      HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr) (regularBase_point T hr K x hx y p)) m a := by
  have hd : 0 ≤ d := hm.symm ▸ Int.natCast_nonneg m
  have hs : m = sliceN T := by rw [sliceN,empty_dimE,Nat.add_zero,frame_index T m hm]
  subst m
  exact frame_proj T hT hr b O u e j hj hd K x hx y p hy a r hb

end FrameCast
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

section StairOpen
open TopologicalSpace
open ImplicitAtlas.Full.SA
variable {X : Type} [TopologicalSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p,X)) (hf : Topology.IsOpenEmbedding f)

abbrev OpenLabel (p : ℕ) := Option (Option (Fin p × Bool))

def compactLabel : StairLabel p → OpenLabel p
  | .inl a => Fin.cases (some none) (fun i => some (some (i,true))) a
  | .inr (.some i) => some (some (i,false))
  | .inr .none => none

include hf in
def stairOpens : OpenLabel p → Opens X
  | none => ⟨(f '' stairBox p (5/2))ᶜ,
      ((stairBox_compact p _).image f.continuous).isClosed.isOpen_compl⟩
  | some none => ⟨f '' stairInterior p (5/2), hf.isOpenMap _ (stairInterior_open p _)⟩
  | some (some (i,true)) => ⟨f '' {x | -1 < x i}, hf.isOpenMap _
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)⟩
  | some (some (i,false)) => ⟨f '' {x | x i < -1}, hf.isOpenMap _
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)⟩

include hf in
theorem stairPiece_sub [CompactSpace X] (a : StairLabel p) :
    (stairPiece f hf a).1 ⊆ (stairOpens f hf (compactLabel a) : Set X) := by
  cases a with
  | inl a =>
    cases a using Fin.cases with
    | zero =>
      rintro _ ⟨x,⟨hx,_⟩,rfl⟩
      exact ⟨x,fun j => ⟨lt_of_lt_of_le (by norm_num) (hx j).1,
        lt_of_le_of_lt (hx j).2 (by norm_num)⟩,rfl⟩
    | succ i =>
      rintro _ ⟨x,⟨_,hx⟩,rfl⟩
      exact ⟨x,lt_of_lt_of_le (show (-1:ℝ) < 0 by norm_num) (show 0 ≤ x i from hx),rfl⟩
  | inr a =>
    cases a with
    | none =>
      rintro _ he ⟨x,hx,rfl⟩
      exact he ⟨x,fun j => ⟨lt_of_lt_of_le (by norm_num) (hx j).1,
        lt_of_le_of_lt (hx j).2 (by norm_num)⟩,rfl⟩
    | some i =>
      rintro _ ⟨x,⟨_,hx⟩,rfl⟩
      exact ⟨x,lt_of_le_of_lt (show x i ≤ -2 from hx) (show (-2:ℝ) < -1 by norm_num),rfl⟩

include hf in
theorem stairOpen_disjoint :
    Disjoint (stairOpens f hf none : Set X) (stairOpens f hf (some none) : Set X) := by
  apply Set.disjoint_left.mpr
  rintro _ he ⟨x,hx,rfl⟩
  exact he ⟨x,fun j => ⟨(hx j).1.le,(hx j).2.le⟩,rfl⟩

include hf in
theorem stairOpen_opposite (j : Fin p) :
    Disjoint (stairOpens f hf (some (some (j,false))) : Set X)
      (stairOpens f hf (some (some (j,true))) : Set X) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have e : y = x := hf.injective he
  subst y
  exact lt_asymm (show x j < -1 from hx) hy

theorem vertex_neg (p : ℕ) (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

include hf in
def stairOpenCover [CompactSpace X] : PairCover X (compactCompl ⟨{f (standardVertices p 0)},isCompact_singleton⟩) where
  cover :=
    { ι := OpenLabel p
      set := stairOpens f hf
      covers := fun x => by
        obtain ⟨a,ha⟩ := stair_covering f hf x
        exact ⟨compactLabel a,stairPiece_sub f hf a ha⟩ }
  sub := {a | a ≠ some none}
  sub_le := by
    intro a ha x hx
    change x ≠ f (standardVertices p 0)
    intro he
    subst x
    cases a with
    | none =>
      apply hx
      exact ⟨_,fun j => by rw [vertex_neg]; constructor <;> norm_num,rfl⟩
    | some a =>
      cases a with
      | none => exact ha rfl
      | some a =>
        rcases a with ⟨j,(_|_)⟩
        · obtain ⟨y,hy,h⟩ := hx
          have e := hf.injective h
          subst y
          have ht : standardVertices p 0 j < -1 := hy
          rw [vertex_neg] at ht
          exact (lt_irrefl _) ht
        · obtain ⟨y,hy,h⟩ := hx
          have e := hf.injective h
          subst y
          have ht : -1 < standardVertices p 0 j := hy
          rw [vertex_neg] at ht
          exact (lt_irrefl _) ht
  sub_covers := by
    intro x hx
    by_cases h : x ∈ f '' stairBox p (5/2)
    · obtain ⟨y,_,rfl⟩ := h
      have hj : ∃ j, y j ≠ -1 := by
        by_contra! h
        exact hx (show f y = f (standardVertices p 0) from
          congrArg f (PiLp.ext (fun j => (h j).trans (vertex_neg p j).symm)))
      obtain ⟨j,hj⟩ := hj
      rcases lt_or_gt_of_ne hj with h|h
      · exact ⟨some (some (j,false)),by simp, y,h,rfl⟩
      · exact ⟨some (some (j,true)),by simp, y,h,rfl⟩
    · exact ⟨none,by simp,h⟩


def stairLabels (p : ℕ) (a : Fin ((p+1)+(p+1))) : OpenLabel p :=
  compactLabel ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p)).toFun
    (finSumFinEquiv.symm a))

include hf in
theorem stair_refines [CompactSpace X] (a : Fin ((p+1)+(p+1))) :
    ((stairCover f hf).piece a).1 ⊆ ((stairOpenCover f hf).cover.set (stairLabels p a) : Set X) :=
  stairPiece_sub f hf _

open scoped Classical

def stairWeight (p : ℕ) (t : Fin (p+1) → OpenLabel p) : ℤ :=
  if ∀ k, t k ≠ none then (halfSpaceMatrix p (fun k => (t k).join)).det else 0

theorem stairWeight_zero (t : Fin (p+1) → OpenLabel p) (h : ∀ k, t k ≠ some none) :
    stairWeight p t = 0 := by
  unfold stairWeight
  split_ifs with ht
  · apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro k
    change (if (t k).join = none then (1 : ℤ) else 0) = 0
    apply if_neg
    cases e : t k with
    | none => exact (ht k e).elim
    | some a => exact fun h' => h k (e.trans (congrArg some h'))
  · rfl

theorem stairWeight_repeat (t : Fin (p+1) → OpenLabel p) (ht : ¬ Function.Injective t) :
    stairWeight p t = 0 := by
  unfold stairWeight
  split_ifs
  · simp only [Function.Injective, not_forall] at ht
    obtain ⟨a,b,hab,hn⟩ := ht
    refine Matrix.det_zero_of_column_eq hn fun j => ?_
    change (if (t a).join = halfSpaceTop p j then (1 : ℤ) else 0) =
      if (t b).join = halfSpaceTop p j then 1 else 0
    rw [hab]
  · rfl

theorem stairWeight_perm (t : Fin (p+1) → OpenLabel p)
    (σ : Equiv.Perm (Fin (p+1))) :
    stairWeight p (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * stairWeight p t := by
  have he : (∀ k, (t ∘ σ) k ≠ none) ↔ ∀ k, t k ≠ none :=
    ⟨fun h k => by obtain ⟨j,rfl⟩ := σ.surjective k; exact h j,fun h k => h _⟩
  unfold stairWeight
  by_cases h : ∀ k, t k ≠ none
  · have hm : halfSpaceMatrix p (fun k => ((t ∘ σ) k).join) =
        (halfSpaceMatrix p (fun k => (t k).join)).submatrix id σ := by
      ext i j
      rfl
    rw [if_pos (he.mpr h),if_pos h,hm,Matrix.det_permute']
    simp
  · rw [if_neg (mt he.mp h),if_neg h,mul_zero]

include hf in
theorem stairWeight_boundary (t : Fin (p+2) → OpenLabel p)
    (x : X) (hx : ∀ k, x ∈ stairOpens f hf (t k)) :
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val * stairWeight p (t ∘ i.succAbove) = 0 := by
  by_cases ha : ∃ k, t k = some none
  · obtain ⟨k,hk⟩ := ha
    have hne (j : Fin (p+2)) : t j ≠ none := by
      intro hj
      exact Set.disjoint_left.mp (stairOpen_disjoint f hf) (show x ∈ stairOpens f hf none by
        rw [← hj]; exact hx j) (show x ∈ stairOpens f hf (some none) by rw [← hk]; exact hx k)
    let v := fun j => (t j).join
    have hv (j : Fin (p+2)) : t j = some (v j) := by
      unfold v
      cases h : t j with
      | none => exact (hne j h).elim
      | some a => rfl
    have he (i : Fin (p+2)) : stairWeight p (t ∘ i.succAbove) =
        (halfSpaceMatrix p (v ∘ i.succAbove)).det := by
      unfold stairWeight
      rw [if_pos (show ∀ j, (t ∘ i.succAbove) j ≠ none from fun j => hne (i.succAbove j))]
      rfl
    simp only [he]
    apply halfSpace_boundary_det p v
    intro k m j hk hm
    have h₁ := hx k
    have h₂ := hx m
    rw [hv k,hk] at h₁
    rw [hv m,hm] at h₂
    exact Set.disjoint_left.mp (stairOpen_opposite f hf j) h₁ h₂
  · push_neg at ha
    exact Finset.sum_eq_zero fun i _ => by rw [stairWeight_zero (t ∘ i.succAbove) (fun j => ha (i.succAbove j)), mul_zero]

end StairOpen

section WeightedCover
open TopologicalSpace
open ImplicitAtlas.Full.SA
open scoped Classical
variable {X R : Type} [TopologicalSpace X] [CommRing R] {p : ℕ}
    (F : HA.OpenModule R X) (V : HA.OpenCechCover X) (W : Opens X) (z : F.obj W)
    (a : (Fin (p+1) → V.ι) → ℤ)

theorem sections_empty (hF : HA.OpenSheafCondition F) (U : Opens X)
    (hU : IsEmpty ↥U) : Subsingleton (F.obj U) := by
  let g := fun _ : Empty => U
  have he : (⨆ i, g i) = U := by
    simp only [g,iSup_of_empty]
    exact le_antisymm bot_le (fun x hx => (hU.false ⟨x,hx⟩).elim)
  rw [← he]
  have h := hF Empty g (fun i => i.elim) (fun i => i.elim)
  exact ⟨fun x y => h.unique (fun i => i.elim) (fun i => i.elim)⟩

def supportedWeight : HA.CechCochains F V p :=
  fun t => if h : HA.cechPatch V t ≤ W then
    a t • (F.res W _ h).hom z else 0

theorem supportedWeight_zero (t : Fin (p+1) → V.ι) (ht : a t = 0) :
    supportedWeight F V W z a t = 0 := by
  simp [supportedWeight,ht]

theorem supportedWeight_restrict
    (ha : ∀ t, a t ≠ 0 → HA.cechPatch V t ≤ W) (t : Fin (p+1) → V.ι)
    (U : Opens X) (h : U ≤ HA.cechPatch V t) (hU : U ≤ W) :
    (F.res _ _ h).hom (supportedWeight F V W z a t) = a t • (F.res W U hU).hom z := by
  by_cases ht : a t = 0
  · rw [supportedWeight_zero F V W z a t ht, map_zero, ht, zero_smul]
  rw [supportedWeight, dif_pos (ha t ht), map_zsmul]
  exact congrArg (a t • ·) (F.res_res_apply (ha t ht) h z)

theorem supportedWeight_closed (hF : HA.OpenSheafCondition F)
    (ha : ∀ t, a t ≠ 0 → HA.cechPatch V t ≤ W)
    (hb : ∀ t, ¬ Function.Injective t → a t = 0)
    (hc : ∀ (σ : Equiv.Perm (Fin (p+1))) (t : Fin (p+1) → V.ι),
      a (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * a t)
    (hd : ∀ t : Fin (p+2) → V.ι, ∀ x ∈ HA.cechPatch V t,
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val * a (t ∘ i.succAbove) = 0) :
    supportedWeight F V W z a ∈ HA.cechCocycles F V p := by
  refine ⟨⟨fun t ht => supportedWeight_zero F V W z a t (hb t ht), ?_⟩,?_⟩
  · intro σ t
    by_cases ht : a t = 0
    · rw [supportedWeight_zero F V W z a t ht,
        supportedWeight_zero F V W z a (t ∘ σ) (by rw [hc,ht,mul_zero]),map_zero,smul_zero]
    rw [supportedWeight_restrict F V W z a ha _ _ _ (ha t ht), hc, mul_smul]
    rw [supportedWeight,dif_pos (ha t ht)]
  · change HA.cechD _ _ p (supportedWeight F V W z a) = 0
    funext t
    rcases isEmpty_or_nonempty (HA.cechPatch V t) with h|⟨⟨x,hx⟩⟩
    · exact (sections_empty F hF _ h).elim _ _
    change ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      (F.res _ _ (HA.cechPatch_le_comp V t i.succAbove)).hom
        (supportedWeight F V W z a (t ∘ i.succAbove)) = 0
    by_cases hw : HA.cechPatch V t ≤ W
    · calc
        _ = ∑ i : Fin (p+2), ((-1 : ℤ)^i.val * a (t ∘ i.succAbove)) • (F.res W _ hw).hom z := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [supportedWeight_restrict F V W z a ha _ _ _ hw, mul_smul]
        _ = 0 := by rw [← Finset.sum_smul,hd t x hx,zero_smul]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hz : a (t ∘ i.succAbove) = 0 := by
        by_contra h
        exact hw ((HA.cechPatch_le_comp V t i.succAbove).trans (ha _ h))
      rw [supportedWeight_zero F V W z a _ hz,map_zero,smul_zero]

end WeightedCover

section LocalClass
open ImplicitAtlas.Full.SA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R] {p : ℕ}
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (F : HA.OpenModule R X) (z : F.obj (stairOpens f hf (some none)))

include hf in
theorem stairWeight_core (t : Fin (p+1) → OpenLabel p) (ht : stairWeight p t ≠ 0) :
    HA.cechPatch (stairOpenCover f hf).cover t ≤ stairOpens f hf (some none) := by
  have h : ∃ k, t k = some none := by
    by_contra! h
    exact ht (stairWeight_zero t h)
  obtain ⟨k,hk⟩ := h
  intro x hx
  exact hk ▸ (show x ∈ stairOpens f hf (t k) from hx k)

include hf in
theorem stair_cocycle (hF : HA.OpenSheafCondition F) :
    supportedWeight F (stairOpenCover f hf).cover _ z (stairWeight p) ∈
      relCocycles F (stairOpenCover f hf) p := by
  refine ⟨supportedWeight_closed F (stairOpenCover f hf).cover (stairOpens f hf (some none)) z (stairWeight p) hF
    (stairWeight_core f hf) (fun t ht => stairWeight_repeat t ht)
    (fun σ t => stairWeight_perm t σ) (fun t x hx => stairWeight_boundary f hf t x hx), ?_⟩
  intro t ht
  exact supportedWeight_zero F (stairOpenCover f hf).cover _ z (stairWeight p) t (stairWeight_zero t ht)

end LocalClass

section StairRead
open ImplicitAtlas.Full.SA
variable {p : ℕ}

abbrev StairTuple (p : ℕ) := {T : Finset (Fin ((p+1)+(p+1))) // T.card = p+1}

def stairTop (p : ℕ) : StairTuple p := ⟨stairFaces p p,stairFaces_card (le_refl p)⟩

theorem stairLabel_pos (j : Fin (p+1)) :
    stairLabels p (stairIdx p j) = some (halfSpaceTop p j) := by
  change compactLabel ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
    (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))) = _
  rw [Equiv.symm_apply_apply]
  cases j using Fin.cases <;> rfl

theorem halfTop_inj (p : ℕ) : Function.Injective (halfSpaceTop p) := by
  intro a b h
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all [halfSpaceTop]

theorem stairRead_top (p : ℕ) (j : Fin (p+1)) :
    (stairTop p).val.orderEmbOfFin (stairTop p).property j = stairIdx p j := by
  let S := stairTop p
  let e := S.val.orderEmbOfFin S.property
  have h (i : Fin (p+1)) : ∃ a, stairIdx p a = e i := by
    have hi : e i ∈ stairFaces p p := Finset.orderEmbOfFin_mem S.val S.property i
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
    exact ⟨a,ha⟩
  choose g hg using h
  have hm : StrictMono g := by
    intro i j h
    apply (stairIdx_mono p).lt_iff_lt.mp
    rw [hg,hg]
    exact e.strictMono h
  have hr : StrictMono (fun i : Fin (p+1) => (g i.rev).rev) :=
    fun _ _ h => Fin.rev_lt_rev.mpr (hm (Fin.rev_lt_rev.mpr h))
  have hh := hr.id_le j.rev
  change j.rev ≤ (g j.rev.rev).rev at hh
  rw [Fin.rev_rev,Fin.rev_le_rev] at hh
  exact (hg j).symm.trans (congrArg (stairIdx p) (le_antisymm hh (hm.id_le j)))

theorem stairWeight_top (p : ℕ) :
    stairWeight p (stairLabels p ∘ (stairTop p).val.orderEmbOfFin (stairTop p).property) = 1 := by
  have ht : (stairLabels p ∘ (stairTop p).val.orderEmbOfFin (stairTop p).property) =
      fun i => some (halfSpaceTop p i) := funext fun i => by
    rw [Function.comp_apply,stairRead_top,stairLabel_pos]
  have hm : halfSpaceMatrix p (halfSpaceTop p) = 1 := by
    ext i j
    change (if halfSpaceTop p j = halfSpaceTop p i then (1 : ℤ) else 0) = _
    simp [Matrix.one_apply,(halfTop_inj p).eq_iff,eq_comm]
  rw [ht,stairWeight,if_pos (by simp)]
  change (halfSpaceMatrix p (halfSpaceTop p)).det = 1
  rw [hm,Matrix.det_one]

theorem stairLabel_index (i : Fin ((p+1)+(p+1))) (a : Fin (p+1))
    (h : stairLabels p i = some (halfSpaceTop p a)) : i = stairIdx p a := by
  obtain ⟨w,rfl⟩ := (finSumFinEquiv (m := p+1) (n := p+1)).surjective i
  cases w with
  | inl j =>
    exact congrArg (stairIdx p) ((halfTop_inj p) (Option.some.inj ((stairLabel_pos j).symm.trans h)))
  | inr j =>
    have e : compactLabel (.inr (finSuccEquiv p j)) = some (halfSpaceTop p a) := by
      change compactLabel ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
        (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) = _ at h
      rw [Equiv.symm_apply_apply] at h
      exact h
    cases hs : finSuccEquiv p j <;> cases a using Fin.cases <;> simp [hs,compactLabel,halfSpaceTop] at e

theorem stairWeight_off (S : StairTuple p) (hs : S ≠ stairTop p) :
    stairWeight p (stairLabels p ∘ S.val.orderEmbOfFin S.property) = 0 := by
  let e := S.val.orderEmbOfFin S.property
  let t := stairLabels p ∘ e
  change stairWeight p t = 0
  unfold stairWeight
  split_ifs with ht
  · by_contra hd
    have h (j : Fin (p+1)) : ∃ a, stairIdx p a = e j := by
      by_contra! hn
      apply hd
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      change (if (t j).join = halfSpaceTop p i then (1 : ℤ) else 0) = 0
      apply if_neg
      intro he
      apply hn i
      have hj : t j = some (halfSpaceTop p i) := by
        cases hh : t j with
        | none => exact (ht j hh).elim
        | some a =>
          rw [hh] at he
          exact congrArg some he
      exact (stairLabel_index _ _ hj).symm
    have hsub : S.val ⊆ (stairTop p).val := by
      intro i hi
      obtain ⟨j,hj⟩ : ∃ j, e j = i := by
        have : i ∈ Set.range e := by
          rw [show Set.range e = (S.val : Set _) from Finset.range_orderEmbOfFin S.val S.property]
          exact hi
        exact this
      obtain ⟨a,ha⟩ := h j
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_lt_succ a.isLt⟩,
        ha.trans hj⟩
    exact hs (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (le_of_eq ((stairTop p).property.trans S.property.symm))))
  · rfl

end StairRead

section StairGerms
open ImplicitAtlas.Full.SA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R] {p : ℕ}
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (F : HA.OpenModule R X) (z : F.obj (stairOpens f hf (some none)))

include hf in
def stairGerm (S : StairTuple p) :
    (HA.alphaToCompact F).obj ((stairCover f hf).overlap S.val) :=
  HA.CompactCech.germFamily F (stairOpenCover f hf).cover (stairCover f hf)
    (stairLabels p) (stair_refines f hf) p
    (supportedWeight F (stairOpenCover f hf).cover _ z (stairWeight p)) S

include hf in
theorem stairGerm_off (S : StairTuple p) (hs : S ≠ stairTop p) :
    stairGerm f hf F z S = 0 := by
  unfold stairGerm HA.CompactCech.germFamily
  rw [supportedWeight_zero F (stairOpenCover f hf).cover _ z (stairWeight p) _ (stairWeight_off S hs),
    map_zero]

include hf in
theorem stairTop_overlap :
    ((stairCover f hf).overlap (stairTop p).val).1 = {f 0} := by
  change ((stairCover f hf).overlap (stairFaces p p)).1 = _
  rw [stair_overlap,stepSupport_top]
  have h : (0 : VFC.Rn p) ∈ stairBox p 2 := by simp [stairBox]
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h),Set.image_singleton]

include hf in
theorem stairTop_inside :
    ((stairCover f hf).overlap (stairTop p).val).1 ⊆ (stairOpens f hf (some none)).1 := by
  rw [stairTop_overlap,Set.singleton_subset_iff]
  exact ⟨0,fun j => by norm_num,rfl⟩

include hf in
theorem stairGerm_top :
    stairGerm f hf F z (stairTop p) =
      HA.aroundι F (stairOpens f hf (some none)) _ (stairTop_inside f hf) z := by
  let t := stairLabels p ∘ (stairTop p).val.orderEmbOfFin (stairTop p).property
  have ht : stairWeight p t = 1 := stairWeight_top p
  have hi := stairWeight_core f hf t (by rw [ht]; decide)
  unfold stairGerm HA.CompactCech.germFamily supportedWeight
  rw [dif_pos hi, ht, one_smul, ← ModuleCat.comp_apply, HA.res_aroundι]
  
end StairGerms

section TopRead
open ImplicitAtlas (KSet CompactCover chainIndex)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.PointHomology
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

abbrev topK := (stairCover f hf).overlap (stairTop p).val

include hf in
theorem topPair : Set.MapsTo f {(0 : VFC.Rn p)}ᶜ (topK f hf).1ᶜ := by
  intro x hx hy
  rw [topK,stairTop_overlap] at hy
  exact hx (hf.injective (show f x = f 0 from hy))

variable (R) in
def topStandard : (HA.singularPair R (topK f hf).1ᶜ).homology p :=
  (HomologicalComplex.homologyMap (HA.pairMap R _ _ f (topPair f hf)) p).hom
    (HA.relCast R (vectorOrientation_eq R p (VFC.Rn p)) (standardGenerator R p))

include hf in
theorem topRepresentative (i : ℤ) (r : R) :
    let K := topK f hf
    let D := HA.singularPair R K.1ᶜ
    ∃ z : D.cycles p,
      (degLift i R K p rfl).hom (D.iCycles p z) = r • stairFinal i R f hf p (stairTop p) ∧
      D.homologyπ p z = (r * ((stairSign p).val : R)) • topStandard R f hf := by
  intro K D
  let P := HA.pairMap R _ _ f (topPair f hf)
  obtain ⟨a,ha,hπ⟩ := step_standard R p
  let c := r * ((stairSign p).val : R)
  let y := HomologicalComplex.cyclesMap P p a
  have hy : D.iCycles p y = pairSimplex R K.1 (f.comp (affE (stepVertices (le_refl p)))) := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i P p) a).trans ?_
    change (P.f p).hom (((HA.singularPair R ({0}ᶜ : Set (VFC.Rn p))).iCycles p).hom a) = _
    rw [ha]
    exact pairSimplex_map {0} (topK f hf).1 f (topPair f hf) _
  refine ⟨c • y,?_,?_⟩
  · rw [map_smul,hy,map_smul,stairFinal_component,
      if_pos (show (stairTop p).val = stairFaces p p from rfl),smul_smul]
    unfold colRes stairGlobal
    rw [dif_pos (le_refl p)]
    exact congrArg (c • ·) (degLift_natural i (R := R) (wholeK X) K (Set.subset_univ _) (k := p)
      rfl (f.comp (affE (stepVertices (le_refl p))))).symm
  · rw [map_smul]
    refine congrArg (c • ·) ?_
    exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality P p) a).symm.trans
      (congrArg (HomologicalComplex.homologyMap P p).hom hπ)

variable {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {i : ℤ} (T : GA.Atlas X κ (i+1))
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

include hf in
theorem topVertex (he : i+1 = p) (r : R)
    (x : ((HA.degreeZero (virtualRel T R hT)).obj (topK f hf)).X (i+1-p))
    (hx : (((HA.zeroArrow (virtualRel T R hT)).app (topK f hf)).f (i+1-p)).hom x =
      (((HA.truncArrow (virtualRel T R hT)).app (topK f hf)).f (i+1-p)).hom
        (((supportAt T hT hr b (i+1) (empty_shift T)).app (topK f hf)).f (i+1-p)
          (r • stairFinal i R f hf p (stairTop p)))) :
    let K := topK f hf
    let a := (r * ((stairSign p).val : R)) • topStandard R f hf
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (((virtualRel T R hT).obj K).homology 0) (i+1-p) (sub_eq_zero.mpr he)).hom x =
      relVertexClass T R hT ∅ K p (by rw [empty_shift]; exact sub_eq_zero.mpr he)
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) p a) := by
  intro K a
  obtain ⟨z,hz,hπ⟩ := topRepresentative f hf i r
  rw [← hz] at hx
  unfold a
  rw [← hπ]
  exact vertex_row T hT hr b K p (i+1-p) (sub_eq_zero.mpr he) rfl z x hx

end TopRead

section TopFrame
open ImplicitAtlas (KSet CompactCover chainIndex)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl)
open ImplicitAtlas.Full.HA.PointHomology
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

include hf in
theorem mem_topK : f 0 ∈ (topK f hf).1 := by
  rw [topK,stairTop_overlap]
  rfl

def readClass {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (k : ℤ) (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d k (k+1)).hom) :
    HA.compactCechH G k :=
  (HA.CompactCech.refinementRelations G k).mkQ (HA.CompactCech.coverIn G k (stairCover f hf)
    ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap (stairCover f hf) j) k).hom (hcl _ k w)))

def readVertex {F : HA.KComplex R X} (k : ℤ) (hk : k = p)
    (w : ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).X k)) :
    (F.obj (topK f hf)).homology 0 :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      ((F.obj (topK f hf)).homology 0) (k-p) (sub_eq_zero.mpr hk)).hom (w p (stairTop p))

include hf in
theorem readTransport {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (k : ℤ) (hk : k = p) (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d k (k+1)).hom)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0) :
    ∃ u : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d (p : ℤ) (p+1)).hom,
      HEq (readClass f hf j p u) (readClass f hf j k w) ∧
      (∀ S : StairTuple p, S.val ≠ stairFaces p p → u.val p S = 0) ∧
      readVertex f hf p rfl u.val = readVertex f hf k hk w.val := by
  subst k
  exact ⟨w,HEq.rfl,hw,rfl⟩

variable {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ]
    {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R]
      HA.compactCechH (orientationComplex O T.boundary) d)

attribute [local instance] supportEval_iso

def frameValue (hd : d = p) (z : ((virtualRel T R hT).obj (topK f hf)).homology 0) : Prop :=
  let K := topK f hf
    ∀ (y : T.Regular ∅) (g : GA.Foot T.transitions ∅ ∅ y.val (T.base (f 0)))
      (hy : y.val ∉ T.charts.bd ∅),
      HA.relCast R (congrArg (HA.pointH R y) (frame_index T p hd))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ (f 0) y g (valueAt O T.boundary K (f 0) (mem_topK f hf)
            (zerothMap j K z)) (obsAtom R T.lab ∅))) =
      ((stairSign p).val : R) • HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr)
          (regularBase_point T hr K (f 0) (mem_topK f hf) y g)) p (topStandard R f hf)


theorem frameValue_eq (hd : d = p)
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (r : R) (hb : b 1 = r • obsAtom R T.lab Finset.univ)
    (z : ((virtualRel T R hT).obj (topK f hf)).homology 0)
    (hz : z = relVertexClass T R hT ∅ (topK f hf) p (by rw [empty_shift]; exact sub_eq_zero.mpr hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b (topK f hf))) p
        ((r * ((stairSign p).val : R)) • topStandard R f hf))) :
    frameValue f hf T hT hr O e j hd z := by
  rw [hz, ← smul_smul]
  intro y g hy
  let K := topK f hf
  exact (frame_proj_cast T hT hr b O u e j hj K (f 0) (mem_topK f hf) y g hy p hd
    (((stairSign p).val : R) • topStandard R f hf) r hb).trans
      (map_smul (HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr)
          (regularBase_point T hr K (f 0) (mem_topK f hf) y g)) p).hom _ _)

def readsFrame (hd : d = p) (a : HA.compactCechH (orientationComplex O T.boundary) d) : Prop :=
  let C := stairCover f hf
  let H := virtualRel T R hT
  ∃ w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero H)).d (p : ℤ) (p+1)).hom,
    HEq (readClass f hf j p w) a ∧
    (∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0) ∧
    frameValue f hf T hT hr O e j hd (readVertex f hf p rfl w.val)

set_option maxHeartbeats 1600000 in
include hf in
theorem dual_frame_succ {i : ℤ} (T : GA.Atlas X κ (i+1))
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology (i+1) ≃ₗ[R]
      HA.compactCechH (orientationComplex O T.boundary) (i+1))
    (hd : (i+1) = p)
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hq : VA.comparisonSquare (virtualRel T R hT) (orientationComplex O T.boundary) j (i+1) q) :
    readsFrame f hf T hT hr O e j hd (dualPoint T hT hr q b (f (standardVertices p 0))) := by
  have data := dual_staircase T hT hr q b f hf hd j hq
  refine Exists.elim data fun r h => Exists.elim h fun w hw => ?_
  have hw' : dualPoint T hT hr q b (f (standardVertices p 0)) = readClass f hf j (i+1) w := hw.2.1
  refine (readTransport f hf j (i+1) hd w (fun S => (hw.2.2 S).2)).elim fun w' h' => ?_
  refine ⟨w', h'.1.trans (heq_of_eq hw'.symm),h'.2.1,?_⟩
  exact frameValue_eq f hf T hT hr b O u e j hd hj r hw.1 _ (h'.2.2.trans
    (topVertex f hf T hT hr b hd r (w.val p (stairTop p)) (hw.2.2 (stairTop p)).1))


theorem via_predecessor (P : ℤ → Prop) (h : ∀ i : ℤ, P (i+1)) (k : ℤ) : P k :=
  (sub_add_cancel k 1) ▸ h (k-1)

include hf in
theorem dual_frame (hd : d = p)
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hq : VA.comparisonSquare (virtualRel T R hT) (orientationComplex O T.boundary) j d q) :
    readsFrame f hf T hT hr O e j hd (dualPoint T hT hr q b (f (standardVertices p 0))) := by
  let P := fun k : ℤ => ∀ (A : GA.Atlas X κ k) (a : GA.UnitsAt A.lab R)
      (g : A.charts.reg ∅ = Set.univ) (β : R ≃ₗ[R] GA.ObsLine A.lab Finset.univ R)
      (v : GA.NormalProductLaws A R) (η : GA.OrientationIdentification A R O)
      (j' : HA.KArrow (HA.degreeZero (virtualRel A R a)) (orientationComplex O A.boundary))
      (q' : ((virtualRel A R a).obj (fullSupport X)).homology k ≃ₗ[R]
        HA.compactCechH (orientationComplex O A.boundary) k)
      (hk : k = p),
      IsRelativeOrientationIdentification A R a O v η j' →
      VA.comparisonSquare (virtualRel A R a) (orientationComplex O A.boundary) j' k q' →
      readsFrame f hf A a g O η j' hk (dualPoint A a g q' β (f (standardVertices p 0)))
  have all : ∀ k : ℤ, P k := via_predecessor P fun i A a g β v η j' q' hk =>
    dual_frame_succ f hf A a g β O v η j' q' hk
  exact all d T hT hr b u e j q hd hj hq

end TopFrame
#print axioms at_first_vertex
#print axioms dual_stair
#print axioms dual_staircase
#print axioms frame_index
#print axioms frame_proj_cast
#print axioms topPair
#print axioms topRepresentative
#print axioms topVertex
#print axioms mem_topK
#print axioms readTransport
#print axioms frameValue_eq
#print axioms dual_frame_succ
#print axioms via_predecessor
#print axioms dual_frame
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

