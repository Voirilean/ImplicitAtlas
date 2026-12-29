import ImplicitAtlas.Specs.Full.HA.Sheafification
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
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

theorem supportedWeight_closed (hF : ∀ U : Opens X, IsEmpty ↥U → Subsingleton (F.obj U))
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
    · exact (hF _ h).elim _ _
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
  refine ⟨supportedWeight_closed F (stairOpenCover f hf).cover (stairOpens f hf (some none)) z (stairWeight p) (sections_empty F hF)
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

open ImplicitAtlas (KSet CompactCover)

section CoeffAt
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {F : HA.KComplex R X} {H J : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (moduleKComplex H))
    (i : H.Hom J)

omit [CompactSpace X] [T2Space X] in
theorem read_single (K : KSet X) (q : ℤ) (hq : q = 0)
    (a : ((HA.degreeZero F).obj K).X q) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (J.obj K) q hq).hom
      (((moduleKArrow i).app K).f q ((j.app K).f q a)) =
    (i.app (op K)) (zerothMap j K
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 ((F.obj K).homology 0) q hq).hom a)) := by
  subst q
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)).hom
      (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (i.app (op K))).f 0
        ((j.app K).f 0 a)) =
    (i.app (op K)) (zerothMap j K
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).hom a))
  have he : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (i.app (op K))).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj K)).hom ≫
      i.app (op K) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)).inv :=
    HomologicalComplex.single_map_f_self _ _ _
  rw [he, zerothMap]
  simp only [ModuleCat.comp_apply, ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply,
    ImplicitAtlas.Full.XP.CechAlpha.inv_hom_apply]
  exact ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)) _

def coeffAt {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (S : {S : Finset (Fin m) // S.card = p + 1}) : (F.obj (C.overlap S.val)).homology 0 :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((F.obj (C.overlap S.val)).homology 0) ((p : ℤ) - p) (sub_self _)).hom (w p S)

theorem coeffAt_top {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (z : ∀ S : {S : Finset (Fin m) // S.card = p + 1}, ↥(J.obj (C.overlap S.val)))
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)).f p).hom w =
        topChain J C p z)
    (S : {S : Finset (Fin m) // S.card = p + 1}) :
    (i.app (op (C.overlap S.val))) (zerothMap j _ (coeffAt C w S)) = z S := by
  have h := congrFun (congrFun hw p) S
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HA.CompactCech.cechCoeffMap_apply, topChain, dif_pos] at h
  rw [coeffAt, ← read_single, h]
  exact ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (J.obj (C.overlap S.val)) ((p : ℤ) - p) (sub_self _)) (z S)

end CoeffAt

variable {R : Type} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (d : ℤ)

theorem map_cocycle (f : K ⟶ L) (a : LinearMap.ker (K.d d (d+1)).hom) :
    (f.f d).hom a.val ∈ LinearMap.ker (L.d d (d+1)).hom := by
  change (L.d d (d+1)).hom ((f.f d).hom a.val) = 0
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]
  exact (congrArg (f.f (d+1)).hom (show (K.d d (d+1)).hom a.val = 0 from a.property)).trans
    (map_zero _)


section StairPhi
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (top_surj hcl homologyMap_hcl)
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R] {p : ℕ}
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {F : HA.KComplex R X} {H : HA.CompactModule R X} {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex H))
    (i : H.Hom (HA.alphaToCompact J))
    (z : J.obj (stairOpens f hf (some none)))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)

theorem stairPhi_germs
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (ht : (i.app (op ((stairCover f hf).overlap (stairTop p).val)))
      (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p))) =
        HA.aroundι J (stairOpens f hf (some none)) _ (stairTop_inside f hf) z) :
    let C := stairCover f hf
    ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)).f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p (stairGerm f hf J z) := by
  intro C
  let g := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)
  obtain ⟨x,hx⟩ := top_surj J C p ((g.f p).hom w.val)
  have he : x = stairGerm f hf J z := by
    funext S
    have hy := coeffAt_top j i C w.val x hx.symm S
    rw [← hy]
    by_cases hs : S = stairTop p
    · subst S
      rw [stairGerm_top]
      exact ht
    · have hne : S.val ≠ stairFaces p p := fun h => hs (Subtype.ext h)
      rw [stairGerm_off f hf J z S hs,coeffAt,hw S hne,map_zero,map_zero,map_zero]
  rw [← he]
  exact hx.symm

theorem stairPhi (hJ : HA.OpenSheafCondition J)
    (Φ : HA.openCechH J p →ₗ[R] HA.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison J p Φ)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (ht : (i.app (op ((stairCover f hf).overlap (stairTop p).val)))
      (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p))) =
        HA.aroundι J (stairOpens f hf (some none)) _ (stairTop_inside f hf) z) :
    let C := stairCover f hf
    let V := (stairOpenCover f hf).cover
    HA.CompactCech.coefficient (moduleKArrow i) (p : ℤ)
      ((HA.CompactCech.refinementRelations (HA.CompactCech.moduleKComplex H) (p : ℤ)).mkQ (HA.CompactCech.coverIn _ (p : ℤ) C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) p).hom (hcl _ p w)))) =
      Φ (HA.CompactCech.openClass J V p (supportedWeight J V _ z (stairWeight p))
        (stair_cocycle f hf J z hJ).1) := by
  intro C V
  let g := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)
  let y := supportedWeight J V _ z (stairWeight p)
  have hy : y ∈ HA.cechCocycles J V p := (stair_cocycle f hf J z hJ).1
  have he : (g.f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p
        (HA.CompactCech.germFamily J V C (stairLabels p) (stair_refines f hf) p y) :=
    stairPhi_germs f hf j i z w hw ht
  have h := map_cocycle (p : ℤ) g w
  have h₀ := h
  rw [he] at h₀
  rw [HA.CompactCech.cechHMap_in, hΦ V y hy C (stairLabels p) (stair_refines f hf) h₀]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    homologyMap_hcl g _ w h, ImplicitAtlas.Full.XP.CechAlpha.cocycleClass_eq]
  exact congrArg (fun x => (HA.CompactCech.refinementRelations _ _).mkQ
    (HA.CompactCech.coverIn _ _ C (hcl _ _ x))) (Subtype.ext he)

end StairPhi

section ValueGerm
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X)

omit [T2Space X] [CompactSpace X] in
theorem singleton_germ (K : KSet X) (x : X) (hx : x ∈ K.1) (hK : K.1 = {x})
    (V : TopologicalSpace.Opens X) (hV : K.1 ⊆ V.1)
    (a : (orientationSections O B).obj K) (b : O.openModule.obj V)
    (he : valueAt O B K x hx a = HA.openGerm O.openModule V x (hV hx) b) :
    (HA.alphaToCompactMap (vanishingIncl O B)).app (op K) a =
      HA.aroundι O.openModule V K hV b := by
  have hk : K = ⟨{x},isCompact_singleton⟩ := Subtype.ext hK
  subst K
  rw [valueAt,(orientationSections O B).res_id, Category.id_comp] at he
  exact he

variable {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {F : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) (orientationComplex O B))
    (z : O.openModule.obj (stairOpens f hf (some none)))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)

include hf in
theorem stairPhi_value (hJ : HA.OpenSheafCondition O.openModule)
    (Φ : HA.openCechH O.openModule p →ₗ[R] HA.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (hx : f 0 ∈ ((stairCover f hf).overlap (stairTop p).val).1)
    (he : valueAt O B _ (f 0) hx (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p))) =
      HA.openGerm O.openModule _ (f 0) (stairTop_inside f hf hx) z) :
    let C := stairCover f hf
    let V := (stairOpenCover f hf).cover
    HA.CompactCech.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingIncl O B))) (p : ℤ)
      ((HA.CompactCech.refinementRelations (orientationComplex O B) (p : ℤ)).mkQ (HA.CompactCech.coverIn _ (p : ℤ) C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) p).hom
          (ImplicitAtlas.Full.XP.CechAlpha.hcl _ p w)))) =
      Φ (HA.CompactCech.openClass O.openModule V p (supportedWeight O.openModule V _ z (stairWeight p))
        (stair_cocycle f hf O.openModule z hJ).1) :=
  stairPhi f hf j (HA.alphaToCompactMap (vanishingIncl O B)) z w hJ Φ hΦ hw
    (singleton_germ O B _ (f 0) hx (stairTop_overlap f hf) _ (stairTop_inside f hf) _ _ he)

end ValueGerm
open CategoryTheory TopologicalSpace Opposite ImplicitAtlas
section CupPull

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relClass)

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A : Opens X} {A' : Opens Y} (f : C(X,Y))

/-- Realize a relative pullback on any compatible pair cover, including one
without duplicated marked indices. -/
theorem pull_on_pair (hf : ∀ x ∈ A, f x ∈ A') (φ : F'.Hom (HA.directOpen f F))
    {p : ℕ} {V : PairCover Y A'} {W : PairCover X A}
    (m : PairCoverMap f V W) (c : HA.CechCochains F' V.cover p) (hc : c ∈ relCocycles F' V p) :
    relPull f hf φ p (relClass F' A' p V c hc) =
      relClass F A p W (m.pull φ p c) (m.pull_cocycles φ p c hc) := by
  classical
  let T := PairCover.comap f hf V
  let g : W.cover.ι → T.cover.ι := fun b => if h : b ∈ W.sub then
    Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ else Sum.inl (m.toFun b)
  let k : PairCoverMap (ContinuousMap.id X) T W := {
    toFun := g
    le := by
      intro b x hx
      change x ∈ T.cover.set (g b)
      by_cases h : b ∈ W.sub
      · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
        exact ⟨m.le b hx, W.sub_le b h hx⟩
      · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
        exact m.le b hx
    maps_sub := by
      intro b h
      rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      exact ⟨_, rfl⟩ }
  let k₀ := PairCover.comapMap f hf V
  have he : (fun b => k₀.toFun (k.toFun b)) = m.toFun := by
    funext b
    change k₀.toFun (g b) = _
    by_cases h : b ∈ W.sub
    · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      rfl
    · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
      rfl
  have hle : ∀ b, W.cover.set b ≤ preOpen f (V.cover.set (k₀.toFun (k.toFun b))) :=
    fun b x hx => k₀.le _ (k.le b hx)
  have hc' : k.pull (idCoeff F) p (k₀.pull φ p c) = m.pull φ p c := by
    refine Eq.trans ?_ (LinearMap.congr_fun (pairPull_index_congr f φ V.cover W.cover
      _ _ hle m.le he p) c)
    funext t
    exact F.res_res_apply _ _ _
  rw [relPull_relClass, ← Data.relClass_pull k]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn F A p W) hc'))

/-- For an exact inverse image of the marked open, keep the old ordered
index set; in particular the two faces are pulled back in the same order. -/
def exactCover (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') : PairCover X A where
  cover := V.cover.comap f
  sub := V.sub
  sub_le i hi x hx := (h x).mpr (V.sub_le i hi hx)
  sub_covers x hx := V.sub_covers (f x) ((h x).mp hx)

end CupPull
section
variable {X : Type} [TopologicalSpace X]
def markNone (V : HA.OpenCechCover X) : PairCover X ⊥ :=
  ⟨V, ∅, fun _ h => h.elim, fun _ h => h.elim⟩

end

section Ambient
open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.SA
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R] {p : ℕ}

/-- An extension needs no global retraction, only the separation relations of the labels. -/
structure AmbientOpens (Y : Type) [TopologicalSpace Y] (p : ℕ) where
  set : OpenLabel p → Opens Y
  covers : ∀ y : Y, ∃ a, y ∈ set a
  exterior : Disjoint (set none : Set Y) (set (some none) : Set Y)
  opposite : ∀ j : Fin p, Disjoint (set (some (some (j,false))) : Set Y)
      (set (some (some (j,true))) : Set Y)

variable (V : AmbientOpens Y p)

def AmbientOpens.marked : Opens Y :=
  ⨆ a : {a : OpenLabel p // a ≠ some none}, V.set a.val

theorem AmbientOpens.mem_marked (y : Y) :
    y ∈ V.marked ↔ ∃ a : OpenLabel p, a ≠ some none ∧ y ∈ V.set a := by
  simp [AmbientOpens.marked,TopologicalSpace.Opens.mem_iSup]

def AmbientOpens.pair : PairCover Y V.marked where
  cover := ⟨OpenLabel p,V.set,V.covers⟩
  sub := {a | a ≠ some none}
  sub_le a ha y hy := (V.mem_marked y).mpr ⟨a,ha,hy⟩
  sub_covers y := (V.mem_marked y).mp

theorem AmbientOpens.boundary (t : Fin (p+2) → OpenLabel p)
    (x : Y) (hx : ∀ k, x ∈ V.set (t k)) :
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val * stairWeight p (t ∘ i.succAbove) = 0 := by
  by_cases ha : ∃ k, t k = some none
  · obtain ⟨k,hk⟩ := ha
    have hne (j : Fin (p+2)) : t j ≠ none := by
      intro hj
      exact Set.disjoint_left.mp (V.exterior) (show x ∈ V.set none by
        rw [← hj]; exact hx j) (show x ∈ V.set (some none) by rw [← hk]; exact hx k)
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
    exact Set.disjoint_left.mp (V.opposite j) h₁ h₂
  · push_neg at ha
    exact Finset.sum_eq_zero fun i _ => by rw [stairWeight_zero (t ∘ i.succAbove) (fun j => ha (i.succAbove j)), mul_zero]

theorem AmbientOpens.core (t : Fin (p+1) → OpenLabel p) (ht : stairWeight p t ≠ 0) :
    HA.cechPatch V.pair.cover t ≤ V.set (some none) := by
  have h : ∃ k, t k = some none := by
    by_contra! h
    exact ht (stairWeight_zero t h)
  obtain ⟨k,hk⟩ := h
  intro y hy
  exact hk ▸ (show y ∈ V.set (t k) from hy k)

variable (G : HA.OpenModule R Y) (z : G.obj (V.set (some none)))

theorem AmbientOpens.cocycle (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U)) :
    supportedWeight G V.pair.cover _ z (stairWeight p) ∈ relCocycles G V.pair p := by
  refine ⟨supportedWeight_closed G V.pair.cover _ z (stairWeight p) hG V.core
    (fun t ht => stairWeight_repeat t ht) (fun σ t => stairWeight_perm t σ)
    (fun t x hx => V.boundary t x hx),?_⟩
  intro t ht
  exact supportedWeight_zero G V.pair.cover _ z (stairWeight p) t (stairWeight_zero t ht)


theorem ambient_forget (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U)) :
    let c := supportedWeight G V.pair.cover _ z (stairWeight p)
    relPull (ContinuousMap.id Y) (A := ⊥) (A' := V.marked) (fun _ h => h.elim)
      (idCoeff G) p (relClass G V.marked p V.pair c (V.cocycle G z hG)) =
      relClass G ⊥ p (markNone V.pair.cover) c
        ⟨(V.cocycle G z hG).1,fun _ h => (h 0).elim⟩ := by
  intro c
  let m : PairCoverMap (ContinuousMap.id Y) V.pair (markNone V.pair.cover) :=
    ⟨id,fun _ _ h => h,fun _ h => h.elim⟩
  rw [pull_on_pair _ _ _ m]
  have he : m.pull (idCoeff G) p c = c := funext fun t => G.res_self_apply _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (congrArg (relIn G ⊥ p (markNone V.pair.cover)) he))

variable [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f) (i : C(X,Y))
    (hi : ∀ a, stairOpens f hf a ≤ preOpen i (V.set a))
    (F : HA.OpenModule R X) (ψ : G.Hom (HA.directOpen i F))

include hi in
def ambientMap : PairCoverMap i (markNone V.pair.cover) (markNone (stairOpenCover f hf).cover) :=
  ⟨id,hi,fun _ h => h.elim⟩

omit [CompactSpace X] in
def anchorPull : F.obj (stairOpens f hf (some none)) :=
  (F.res _ _ (hi (some none))).hom ((ψ.app (op (V.set (some none)))).hom z)

include hi in
theorem ambient_pull :
    (ambientMap V f hf i hi).pull ψ p (supportedWeight G V.pair.cover _ z (stairWeight p)) =
      supportedWeight F (stairOpenCover f hf).cover _ (anchorPull V G z f hf i hi F ψ)
        (stairWeight p) := by
  funext t
  let D := HA.cechPatch (stairOpenCover f hf).cover t
  let D' := HA.cechPatch V.pair.cover t
  have hD : D ≤ preOpen i D' := fun _ hx j => hi _ (hx j)
  change (F.res _ _ hD).hom ((ψ.app (op D')).hom
    (supportedWeight G V.pair.cover _ z (stairWeight p) t)) = _
  by_cases ht : stairWeight p t = 0
  · simp [supportedWeight,ht]
  rw [supportedWeight,dif_pos (V.core t ht),supportedWeight,
    dif_pos (stairWeight_core f hf t ht),map_zsmul,map_zsmul,coeff_res i ψ]
  unfold anchorPull
  rw [F.res_res_apply,F.res_res_apply]

omit [T2Space X] [CompactSpace X] in
theorem ambient_eq {U : HA.OpenCechCover X}
    {a b : HA.CechCochains F U p} {ha : a ∈ HA.cechCocycles F U p}
    {hb : b ∈ HA.cechCocycles F U p} (h : a = b) :
    HA.CompactCech.openClass F U p a ha = HA.CompactCech.openClass F U p b hb := by
  subst b
  rfl

include hi in
theorem ambient_open (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U))
    (hF : HA.OpenSheafCondition F) :
    let c := supportedWeight G V.pair.cover _ z (stairWeight p)
    let a := relClass G ⊥ p (markNone V.pair.cover) c
      ⟨(V.cocycle G z hG).1,fun _ h => (h 0).elim⟩
    let b := anchorPull V G z f hf i hi F ψ
    toOpenCechH F ⊥ p (relPull i (A := ⊥) (A' := ⊥) (fun _ h => h) ψ p a) =
      HA.CompactCech.openClass F (stairOpenCover f hf).cover p
        (supportedWeight F (stairOpenCover f hf).cover _ b (stairWeight p))
        (stair_cocycle f hf F b hF).1 := by
  intro c a b
  unfold a
  rw [pull_on_pair i _ ψ (ambientMap V f hf i hi),Data.toOpenCechH_relClass]
  unfold c b
  exact ambient_eq F (ambient_pull V G z f hf i hi F ψ)

end Ambient

section ExtGeometry
open TopologicalSpace ImplicitAtlas.Full.SA
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    [CompactSpace X] {p : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (U W D : Opens B) (route : C(W,X))

omit [T2Space X] [CompactSpace X] in
def patchPull (A : Opens X) : Opens B :=
  ⟨Subtype.val '' (preOpen route A : Set W), W.2.isOpenMap_subtype_val _ (preOpen route A).2⟩

omit [T2Space X] [CompactSpace X] in
theorem mem_patchPull (A : Opens X) (x : B) :
    x ∈ patchPull W route A ↔ ∃ h : x ∈ W, route ⟨x,h⟩ ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.2,hy⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨x,h⟩,h',rfl⟩

include hf in
def patchOutside : Opens B :=
  U ⊓ (⟨(closure (D : Set B))ᶜ,isClosed_closure.isOpen_compl⟩ ⊔
    patchPull W route (stairOpens f hf none))

include hf in
def patchDomain : Opens B := D ⊔ patchOutside f hf U W D route

include hf in
def patchSet : OpenLabel p → Opens (patchDomain f hf U W D route)
  | none => preOpen (openIncl _) (patchOutside f hf U W D route)
  | some none => preOpen (openIncl _) (D ⊓ patchPull W route (stairOpens f hf (some none)))
  | some (some a) => preOpen (openIncl _) (patchPull W route (stairOpens f hf (some (some a))))

variable (hW : W ≤ U) (hD : closure (D : Set B) ⊆ W)
    (hbox : ∀ v ∈ stairBox p (5/2), i (f v) ∈ D)
    (hU : ∀ x, i x ∈ U) (hchart : ∀ v, i (f v) ∈ W)
    (hπ : ∀ x (h : i x ∈ W), route ⟨i x,h⟩ = x)

omit [CompactSpace X] in
include hf hD hW in
theorem patch_le : patchDomain f hf U W D route ≤ U :=
  sup_le (fun _ hx => hW (hD (subset_closure hx))) inf_le_left

omit [CompactSpace X] in
include hf hD hU hbox hπ in
theorem patch_zeros (x : X) : i x ∈ patchDomain f hf U W D route := by
  by_cases h : x ∈ f '' stairBox p (5/2)
  · obtain ⟨v,hv,rfl⟩ := h
    exact Or.inl (hbox v hv)
  refine Or.inr ⟨hU x,?_⟩
  by_cases hz : i x ∈ closure (D : Set B)
  · refine Or.inr ((mem_patchPull W route _ _).mpr ⟨hD hz,?_⟩)
    rw [hπ]
    exact h
  exact Or.inl hz

include hf hD hW in
def patchCover : AmbientOpens (patchDomain f hf U W D route) p where
  set := patchSet f hf U W D route
  covers := by
    intro y
    rcases y.2 with hy|hy
    · have h := hD (subset_closure hy)
      obtain ⟨a,ha⟩ := (stairOpenCover f hf).cover.covers (route ⟨y.1,h⟩)
      change OpenLabel p at a
      change route ⟨y.1,h⟩ ∈ stairOpens f hf a at ha
      refine ⟨a,?_⟩
      have ht := (mem_patchPull W route (stairOpens f hf a) y.1).mpr ⟨h,ha⟩
      rcases a with _|(_|a)
      · exact ⟨hW h,Or.inr ht⟩
      · exact ⟨hy,ht⟩
      · exact ht
    · exact ⟨none,hy⟩
  exterior := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨hd,hz'⟩ := show y.val ∈ D ⊓ patchPull W route (stairOpens f hf (some none)) from hz
    obtain ⟨h,hc⟩ := (mem_patchPull W route _ _).mp hz'
    rcases (show y.val ∈ patchOutside f hf U W D route from hy).2 with ho|ho
    · exact ho (subset_closure hd)
    · obtain ⟨_,he⟩ := (mem_patchPull W route _ _).mp ho
      exact Set.disjoint_left.mp (stairOpen_disjoint f hf) he hc
  opposite := by
    intro j
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨_,h⟩ := (mem_patchPull W route (stairOpens f hf (some (some (j,false)))) y.val).mp hy
    obtain ⟨_,h'⟩ := (mem_patchPull W route (stairOpens f hf (some (some (j,true)))) y.val).mp hz
    exact Set.disjoint_left.mp (stairOpen_opposite f hf j) h h'

include hf hD hW hU hbox hπ hchart in
theorem patch_restrict (j : C(X,patchDomain f hf U W D route)) (hj : ∀ x, (j x).val = i x)
    (a : OpenLabel p) (x : X) :
    j x ∈ (patchCover f hf U W D route hW hD).set a ↔ x ∈ stairOpens f hf a := by
  have eq (V : Opens X) : (j x).val ∈ patchPull W route V ↔ i x ∈ W ∧ x ∈ V := by
    rw [hj,mem_patchPull]
    exact ⟨fun ⟨h,hy⟩ => ⟨h,hπ x h ▸ hy⟩,fun ⟨h,hy⟩ => ⟨h,by rw [hπ]; exact hy⟩⟩
  rcases a with _|(_|a)
  · change (j x).val ∈ U ∧ ((j x).val ∉ closure (D : Set B) ∨
        (j x).val ∈ patchPull W route (stairOpens f hf none)) ↔ _
    rw [eq,hj]
    constructor
    · rintro ⟨_,h|⟨_,h⟩⟩
      · rintro ⟨v,hv,rfl⟩
        exact h (subset_closure (hbox v hv))
      exact h
    · intro h
      refine ⟨hU x,?_⟩
      by_cases hz : i x ∈ closure (D : Set B)
      · exact Or.inr ⟨hD hz,h⟩
      exact Or.inl hz
  · change (j x).val ∈ D ∧ (j x).val ∈ patchPull W route (stairOpens f hf (some none)) ↔ _
    rw [eq,hj]
    refine ⟨fun h => h.2.2, fun h => ⟨?_,?_,h⟩⟩
    · obtain ⟨v,hv,rfl⟩ := h
      exact hbox v fun k => ⟨(hv k).1.le,(hv k).2.le⟩
    · obtain ⟨v,_,rfl⟩ := h
      exact hchart v
  · change (j x).val ∈ patchPull W route (stairOpens f hf (some (some a))) ↔ _
    rw [eq]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    rcases a with ⟨k,_|_⟩ <;> obtain ⟨v,_,rfl⟩ := h <;> exact hchart v

include hf hD hW hU hbox hπ hchart in
theorem patch_marked (j : C(X,patchDomain f hf U W D route)) (hj : ∀ x, (j x).val = i x)
    (x : X) :
    j x ∈ (patchCover f hf U W D route hW hD).marked ↔ x ≠ f (standardVertices p 0) := by
  rw [AmbientOpens.mem_marked]
  have e := fun a => patch_restrict i f hf U W D route hW hD hbox hU hchart hπ j hj a x
  constructor
  · rintro ⟨a,ha,h⟩
    exact (stairOpenCover f hf).sub_le a ha ((e a).mp h)
  · intro h
    obtain ⟨a,ha,h'⟩ := (stairOpenCover f hf).sub_covers x h
    exact ⟨a,ha,(e a).mpr h'⟩

end ExtGeometry

section ShrinkGeometry
open TopologicalSpace ImplicitAtlas.Full.SA
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space B] [NormalSpace B]
    {p : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X))

theorem patch_shrink (W : Opens B) (h : ∀ v, i (f v) ∈ W) :
    ∃ D : Opens B, closure (D : Set B) ⊆ W ∧ ∀ v ∈ stairBox p (5/2), i (f v) ∈ D := by
  let K := (i.comp f) '' stairBox p (5/2)
  have hK : IsClosed K := ((stairBox_compact p _).image (i.comp f).continuous).isClosed
  have hw : K ⊆ W := by
    rintro _ ⟨v,_,rfl⟩
    exact h v
  obtain ⟨S,ho,hS,hc⟩ := normal_exists_closure_subset hK W.2 hw
  exact ⟨⟨S,ho⟩,hc,fun v hv => hS ⟨v,hv,rfl⟩⟩

end ShrinkGeometry

section AnchorRestriction
open TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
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


variable {p : ℕ} (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (V : AmbientOpens U p)
    (σ : homFamilies R n r (E := E) (openIncl U) (V.set (some none)))

theorem hom_empty (W : Opens U) (hW : IsEmpty ↥W) :
    Subsingleton ((homOrientation R n r (E := E) (openIncl U)).obj W) :=
  ⟨fun _ _ => Subtype.ext (funext fun z => (hW.false z).elim)⟩

variable (f : C(VFC.Rn p,↥(VFC.zeros s))) (hf : Topology.IsOpenEmbedding f)
    (hi : ∀ a, stairOpens f hf a ≤ preOpen (zerosInto s U hU) (V.set a))
    (ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) O.openModule))
    (hψ : IsComparisonHom R s O θ U hU ψ)

def anchorClass : RelCechH (homOrientation R n r (E := E) (openIncl U)) V.marked p :=
  relClass _ _ _ V.pair _ (V.cocycle (homOrientation R n r (E := E) (openIncl U)) σ
    (hom_empty R (n := n) (r := r) (E := E) U))

include hi hψ in
theorem anchor_restriction {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    (Φ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)
    {F : HA.KComplex R ↥(VFC.zeros s)}
    (j : HA.KArrow (HA.degreeZero F) (orientationComplex O A.toGA.boundary))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf)
      (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (hx : f 0 ∈ ((stairCover f hf).overlap (stairTop p).val).1)
    (he : θ (f 0) (valueAt O A.toGA.boundary _ (f 0) hx
      (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p)))) =
      σ.1 ⟨zerosInto s U hU (f 0),hi _ (stairTop_inside f hf hx)⟩) :
    IsRestriction R s A O U hU p ψ Φ
      (relPull (ContinuousMap.id U) (A := ⊥) (A' := V.marked) (fun _ h => h.elim)
        (idCoeff _) p (anchorClass R (E := E) U V σ))
      ((HA.CompactCech.refinementRelations (orientationComplex O A.toGA.boundary) (p : ℤ)).mkQ
        (HA.CompactCech.coverIn _ (p : ℤ) (stairCover f hf)
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap (stairCover f hf) j) p).hom
            (ImplicitAtlas.Full.XP.CechAlpha.hcl _ p w)))) := by
  let G := homOrientation R n r (E := E) (openIncl U)
  let hG := hom_empty R (n := n) (r := r) (E := E) U
  let b := anchorPull V G σ f hf (zerosInto s U hU) hi O.openModule ψ
  unfold IsRestriction anchorClass
  rw [ambient_forget V G σ hG,ambient_open V G σ f hf (zerosInto s U hU) hi O.openModule ψ hG O.sheaf]
  apply stairPhi_value O A.toGA.boundary f hf j b w O.sheaf Φ hΦ hw hx
  apply (θ (f 0)).injective
  unfold b anchorPull
  rw [HA.openGerm_res,hψ]
  exact he

end AnchorRestriction

#print axioms AmbientOpens.mem_marked
#print axioms AmbientOpens.boundary
#print axioms AmbientOpens.core
#print axioms AmbientOpens.cocycle
#print axioms ambient_forget
#print axioms ambient_pull
#print axioms ambient_eq
#print axioms ambient_open
#print axioms mem_patchPull
#print axioms patch_le
#print axioms patch_zeros
#print axioms patch_restrict
#print axioms patch_marked
#print axioms patch_shrink
#print axioms hom_empty
#print axioms anchor_restriction
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

