import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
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


private theorem basic_product_t2 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] : T2Space (X × Y) := inferInstance

private theorem metric_t2 (X : Type) [MetricSpace X] : T2Space X := by
  constructor
  intro x y h
  let d := dist x y / 2
  have hd : 0 < d := half_pos (dist_pos.mpr h)
  refine ⟨Metric.ball x d,Metric.ball y d, Metric.isOpen_ball,Metric.isOpen_ball,
    Metric.mem_ball_self hd,Metric.mem_ball_self hd, Set.disjoint_left.mpr ?_⟩
  intro z hx hy
  have h₁ : dist x z < d := by rw [dist_comm]; exact hx
  have h₂ : dist z y < d := hy
  exact (not_lt_of_ge (dist_triangle x z y)) ((add_lt_add h₁ h₂).trans_eq (add_halves _))

private theorem euclidean_t2 (p : ℕ) : T2Space (VFC.Rn p) :=
  metric_t2 (EuclideanSpace ℝ (Fin p))

private theorem blocks_t2 (p q : ℕ) : T2Space (VFC.Rn p × VFC.Rn q) :=
  @basic_product_t2 (VFC.Rn p) (VFC.Rn q) _ _ (euclidean_t2 p) (euclidean_t2 q)


attribute [local instance] euclidean_t2 blocks_t2
open ImplicitAtlas.Full.HA.PointHomology
set_option maxHeartbeats 2500000
def stepSupport (p k : ℕ) : Set (VFC.Rn p) :=
  {x | (∀ i, x i ≤ 0) ∧ (∀ i : Fin p, i.val < k → 0 ≤ x i)}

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

end StairOpen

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
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [MetrizableSpace B]
    {p : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X))

theorem patch_shrink (W : Opens B) (h : ∀ v, i (f v) ∈ W) :
    ∃ D : Opens B, closure (D : Set B) ⊆ W ∧ ∀ v ∈ stairBox p (5/2), i (f v) ∈ D := by
  letI : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
  let K := (i.comp f) '' stairBox p (5/2)
  have hK : IsCompact K := (stairBox_compact p _).image (i.comp f).continuous
  have hw : K ⊆ W := by
    rintro _ ⟨v,_,rfl⟩
    exact h v
  choose ε hε hball using fun z : K => Metric.isOpen_iff.mp W.2 z.val (hw z.property)
  let V := fun z : K => Metric.ball z.val (ε z / 2)
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V (fun _ => Metric.isOpen_ball) (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hε _))⟩)
  let D := ⋃ z ∈ t, V z
  let F := ⋃ z ∈ t, Metric.closedBall z.val (ε z / 2)
  have hD : IsOpen D := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hF : IsClosed F := by
    apply t.finite_toSet.isClosed_biUnion
    intro z _
    change IsClosed {b : B | dist b z.val ≤ ε z / 2}
    exact isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hDF : D ⊆ F := Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  refine ⟨⟨D,hD⟩,(closure_minimal hDF hF).trans ?_,fun v hv => ht ⟨v,hv,rfl⟩⟩
  exact Set.iUnion₂_subset fun z _ =>
    (Metric.closedBall_subset_ball (half_lt_self (hε z))).trans (hball z)

end ShrinkGeometry

section OrderedBlocks
open ImplicitAtlas.Full.HA

def blocks {p q k : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) :
    VFC.Rn k ≃ₜ (VFC.Rn p × VFC.Rn q) where
  toFun x := ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun i => x (e (.inl i))),
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => x (e (.inr j))))
  invFun u := (EuclideanSpace.equiv (Fin k) ℝ).symm
    (fun i => Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm i))
  left_inv x := by
    apply PiLp.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    change Sum.elim (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) (e.symm (e a)) = x (e a)
    rw [e.symm_apply_apply]
    cases a <;> rfl
  right_inv u := by
    refine Prod.ext (PiLp.ext (fun i => ?_)) (PiLp.ext (fun i => ?_))
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inl i))) = u.1 i
      rw [e.symm_apply_apply]; rfl
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inr i))) = u.2 i
      rw [e.symm_apply_apply]; rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inl i))).continuous)).prod_mk
    ((EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp
      (continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inr j))).continuous))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    cases e.symm i with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

/-- The section frame puts the p normal coordinates first. The cochain model
uses the q test coordinates first. This permutation is fixed before taking
any coefficient ring. -/
def normalBlocks (p q : ℕ) : VFC.Rn (p+q) ≃ₜ (VFC.Rn p × VFC.Rn q) :=
  blocks (((Equiv.sumComm (Fin p) (Fin q)).trans finSumFinEquiv).trans (finCongr (Nat.add_comm q p)))

theorem normalBlocks_zero (p q : ℕ) : normalBlocks p q 0 = (0,0) := rfl


end OrderedBlocks

section LinearBlocks
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

def linearBlocks {n : ℕ} (r p : ℕ) (hd : p+r=n) :
    VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p) :=
  let h := blocks (((Equiv.sumComm (Fin r) (Fin p)).trans finSumFinEquiv).trans (finCongr hd))
  { toLinearEquiv :=
      { toFun := h
        invFun := h.symm
        left_inv := h.symm_apply_apply
        right_inv := h.apply_symm_apply
        map_add' := fun _ _ => Prod.ext (PiLp.ext fun _ => rfl) (PiLp.ext fun _ => rfl)
        map_smul' := fun _ _ => Prod.ext (PiLp.ext fun _ => rfl) (PiLp.ext fun _ => rfl) }
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous }

theorem linearBlocks_first (p r : ℕ) (z : VFC.Rn (p+r)) (i : Fin r) :
    (linearBlocks r p rfl z).1 i = z (Fin.natAdd p i) := rfl

theorem linearBlocks_second (p r : ℕ) (z : VFC.Rn (p+r)) (i : Fin p) :
    (linearBlocks r p rfl z).2 i = z (Fin.castAdd r i) := rfl

theorem split_derivative {p r n : ℕ} (hd : p+r=n)
    (Q : VFC.Rn n → VFC.Rn r × VFC.Rn p)
    (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p))
    (v : VFC.Rn n)
    (h : HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) v) :
    HasStrictFDerivAt ((linearBlocks r p hd).symm ∘ Q)
      ((L.trans (linearBlocks r p hd).symm) : VFC.Rn n →L[ℝ] VFC.Rn n) v :=
  (linearBlocks r p hd).symm.toContinuousLinearMap.hasStrictFDerivAt.comp v h


end LinearBlocks

section StrictChart
open TopologicalSpace ImplicitAtlas.Full.SA
open scoped Topology

variable {n : ℕ} (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)

theorem lower_ratio :
    ∃ c : ℝ, 0 < c ∧ ∀ z : VFC.Rn n, z ≠ 0 → c * ‖z‖ < ‖L z‖ := by
  let M := L.symm.toContinuousLinearMap
  have hM : 0 < ‖M‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine ⟨(‖M‖ + 1)⁻¹,inv_pos.mpr hM,?_⟩
  intro z hz
  have hp := norm_pos_iff.mpr (show L z ≠ 0 from fun h => hz
    (L.injective (h.trans (map_zero L).symm)))
  rw [inv_mul_lt_iff₀ hM]
  calc
    ‖z‖ = ‖M (L z)‖ := congrArg norm (L.symm_apply_apply z).symm
    _ ≤ ‖M‖ * ‖L z‖ := M.le_opNorm _
    _ < (‖M‖ + 1) * ‖L z‖ := mul_lt_mul_of_pos_right (lt_add_one _) hp

theorem strict_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (a : E) (L : E →L[ℝ] E) (h : HasStrictFDerivAt F L a)
    (c : ℝ) (hc : 0 < c) :
    ∃ W : Opens E, a ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, ‖F x - F y - L (x-y)‖ ≤ c * ‖x-y‖ := by
  have hb : ∀ᶠ z : E × E in 𝓝 (a,a), ‖F z.1 - F z.2 - L (z.1-z.2)‖ ≤ c * ‖z.1-z.2‖ :=
    h.isLittleO.bound hc
  obtain ⟨W,hW,ho,ha⟩ := mem_nhds_iff.mp hb
  obtain ⟨S,T,hS,hT,haS,haT,hU⟩ := isOpen_prod_iff.mp ho _ _ ha
  exact ⟨⟨S ∩ T,hS.inter hT⟩,⟨haS,haT⟩,fun x hx y hy =>
    hW (hU (show (x,y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩))⟩

theorem strict_near (F : VFC.Rn n → VFC.Rn n) (a : VFC.Rn n)
    (h : HasStrictFDerivAt F (L : VFC.Rn n →L[ℝ] VFC.Rn n) a) :
    ∃ W : Opens (VFC.Rn n), a ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ‖F x - F y - L (x-y)‖ < ‖L (x-y)‖ := by
  obtain ⟨c,hc,hc'⟩ := lower_ratio L
  obtain ⟨W,ha,hW⟩ := strict_bound F a _ h c hc
  exact ⟨W,ha,fun x hx y hy hxy =>
    lt_of_le_of_lt (hW x hx y hy) (hc' (x-y) (sub_ne_zero.mpr hxy))⟩

end StrictChart


section TangentChange
open scoped Topology Manifold ContDiff

variable {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

def tangentChange (n : ℕ) {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B] (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source) :
    VFC.Rn n ≃L[ℝ] VFC.Rn n :=
  ((trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)).symm.trans
      ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x h)

theorem tangent_derivative (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source) :
    let c := chartAt (VFC.Rn n) x
    let d := chartAt (VFC.Rn n) b
    HasStrictFDerivAt (d ∘ c.symm) (tangentChange n x b h : VFC.Rn n →L[ℝ] VFC.Rn n)
      (c x) := by
  intro c d
  have hx : x ∈ c.source := mem_chart_source _ x
  have hc : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hd : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ d (c.symm (c x)) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds (by rw [c.left_inv hx]; exact h))
  have hD : ContDiffAt ℝ ∞ (d ∘ c.symm) (c x) := (hd.comp (c x) hc).contDiffAt
  have he : fderiv ℝ (d ∘ c.symm) (c x) =
      (tangentChange n x b h).toContinuousLinearMap := by
    let e := (trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have hr : Set.range (𝓘(ℝ,VFC.Rn n) : VFC.Rn n → VFC.Rn n) = Set.univ := Set.range_id
    have ee (v : TangentFibre n B x) : e v = (show VFC.Rn n from v) := by
      change fderivWithin ℝ (c ∘ c.symm) (Set.range (𝓘(ℝ,VFC.Rn n) : VFC.Rn n → VFC.Rn n)) (c x) (show VFC.Rn n from v) = _
      have hid : c ∘ c.symm =ᶠ[𝓝 (c x)] id := by
        filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy
        exact c.right_inv hy
      rw [hr,fderivWithin_univ,hid.fderiv_eq,fderiv_id]
      rfl
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w,rfl⟩ := e.surjective v
    change fderiv ℝ (d ∘ c.symm) (c x) (e w) =
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x h
        (e.symm (e w))
    rw [e.symm_apply_apply,ee,← fderivWithin_univ,← hr]
    rfl
  rw [← he]
  exact hD.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

end TangentChange


section ChartComparisons
open TopologicalSpace
open scoped Topology Manifold ContDiff

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {n : ℕ}

def ChartEstimate (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (f g : B → VFC.Rn n) (H : Opens B) : Prop :=
  ∀ z ∈ H, ∀ y ∈ H, z ≠ y → ‖g z - g y - L (f z - f y)‖ < ‖L (f z - f y)‖

theorem estimate_open (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (c : PartialHomeomorph B (VFC.Rn n)) (F : VFC.Rn n → VFC.Rn n)
    (g : B → VFC.Rn n) (x : B) (hx : x ∈ c.source) (U : Opens B) (hu : x ∈ U)
    (h : HasStrictFDerivAt F (L : VFC.Rn n →L[ℝ] VFC.Rn n) (c x))
    (he : ∀ y ∈ U, y ∈ c.source → F (c y) = g y) :
    ∃ H : Opens B, x ∈ H ∧ H ≤ U ∧ (∀ z ∈ H, z ∈ c.source) ∧ ChartEstimate L c g H := by
  obtain ⟨W,hW,hb⟩ := strict_near L F (c x) h
  obtain ⟨H,hH,ho,hxH⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (U.2.mem_nhds hu) (Filter.inter_mem (c.open_source.mem_nhds hx)
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hx) (W.2.mem_nhds hW))))
  refine ⟨⟨H,ho⟩,hxH,fun _ hz => (hH hz).1,fun _ hz => (hH hz).2.1,?_⟩
  intro z hz y hy hzy
  obtain ⟨hzu,hzc,hzw⟩ := hH hz
  obtain ⟨hyu,hyc,hyw⟩ := hH hy
  have h' := hb (c z) hzw (c y) hyw (fun e => hzy (c.injOn hzc hyc e))
  rw [he z hzu hzc,he y hyu hyc] at h'
  exact h'

theorem estimate_on (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (f g : B → VFC.Rn n) (H : Opens B) (h : ChartEstimate L f g H)
    (k : C(X,B)) (hk : Function.Injective k) (hk' : ∀ z, k z ∈ H)
    (m : X) (a b : C(X,VFC.Rn n))
    (ha : ∀ z, a z = f (k z) - f (k m)) (hb : ∀ z, b z = g (k z) - g (k m)) :
    ∀ z, z ≠ m → ‖b z - L (a z)‖ < ‖L (a z)‖ := by
  intro z hz
  rw [ha z,hb z]
  exact h _ (hk' z) _ (hk' m) (fun e => hz (hk e))

theorem chart_map (c : PartialHomeomorph B (VFC.Rn n)) (k : C(X,B)) (hk : Function.Injective k)
    (h : ∀ z, k z ∈ c.source) (m : X) :
    ∃ a : C(X,VFC.Rn n), Set.MapsTo a {m}ᶜ {0}ᶜ ∧ ∀ z, a z = c (k z) - c (k m) := by
  let a : C(X,VFC.Rn n) := ⟨fun z => c (k z) - c (k m),
    (c.continuousOn.comp_continuous k.continuous h).sub continuous_const⟩
  exact ⟨a,fun z hz he => hz (hk (c.injOn (h z) (h m) (sub_eq_zero.mp he))),fun _ => rfl⟩

variable [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

theorem tangent_estimate (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source)
    (U : Opens B) (hu : x ∈ U) :
    ∃ H : Opens B, x ∈ H ∧ H ≤ U ∧ (∀ z ∈ H, z ∈ (chartAt (VFC.Rn n) x).source) ∧
      ChartEstimate (tangentChange n x b h) (chartAt (VFC.Rn n) x) (chartAt (VFC.Rn n) b) H := by
  refine estimate_open _ _ _ _ _ (mem_chart_source _ x) U hu (tangent_derivative x b h) ?_
  intro y _ hy
  exact congrArg (chartAt (VFC.Rn n) b) ((chartAt (VFC.Rn n) x).left_inv hy)

end ChartComparisons


section NormalSplitting
variable {n p r : ℕ}

theorem kernel_split (A : VFC.Rn n →L[ℝ] VFC.Rn r) (hs : Function.Surjective A)
    (hd : p + r = n) :
    ∃ P : VFC.Rn n →L[ℝ] VFC.Rn p, Function.Bijective (A.prod P) := by
  let L := A.toLinearMap
  have hk := L.finrank_range_add_finrank_ker
  rw [show LinearMap.range L = ⊤ from LinearMap.range_eq_top.mpr hs,finrank_top] at hk
  have hdim : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (VFC.Rn p) := by
    simp [VFC.Rn] at hk ⊢
    omega
  let e : (LinearMap.ker L) ≃ₗ[ℝ] VFC.Rn p := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨P,hP⟩ := LinearMap.exists_extend e.toLinearMap
  have he : Function.Injective (L.prod P) := by
    intro x y h
    have hL : L (x-y) = 0 := (map_sub L x y).trans (sub_eq_zero.mpr (congrArg Prod.fst h))
    have hp : P (x-y) = 0 := (map_sub P x y).trans (sub_eq_zero.mpr (congrArg Prod.snd h))
    let z : LinearMap.ker L := ⟨x-y,hL⟩
    have hz : e z = 0 := (LinearMap.congr_fun hP z).symm.trans hp
    exact sub_eq_zero.mp (congrArg Subtype.val (e.map_eq_zero_iff.mp hz))
  have he' : Module.finrank ℝ (VFC.Rn n) =
      Module.finrank ℝ (VFC.Rn r × VFC.Rn p) := by
    rw [Module.finrank_prod]
    simp [VFC.Rn]
    omega
  exact ⟨P.toContinuousLinearMap,he,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he').mp he⟩

theorem local_split (F : VFC.Rn n → VFC.Rn r) (x : VFC.Rn n)
    (hF : ContDiffAt ℝ ∞ F x) (hx : F x = 0)
    (hs : Function.Surjective (fderiv ℝ F x)) (hd : p+r=n) :
    ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p)),
      x ∈ Q.source ∧ Q x = 0 ∧ (∀ z, (Q z).1 = F z) ∧
        HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) x := by
  let A := fderiv ℝ F x
  obtain ⟨P,hP⟩ := kernel_split A hs hd
  let L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p) :=
    (LinearEquiv.ofBijective (A.prod P).toLinearMap hP).toContinuousLinearEquiv
  let G := fun z => (F z,P z - P x)
  have h : HasStrictFDerivAt G (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) x :=
    (hF.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).prod
      (P.hasStrictFDerivAt.sub_const (P x))
  refine ⟨h.toPartialHomeomorph G,L,h.mem_toPartialHomeomorph_source,?_,fun _ => rfl,h⟩
  exact Prod.ext hx (sub_self _)

end NormalSplitting


section SectionCoordinates
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) (x : ↥(VFC.zeros s)) {p : ℕ}

def sectionInChart (v : VFC.Rn n) : VFC.Rn r :=
  let y := (chartAt (VFC.Rn n) x.val).symm v
  (trivializationAt (VFC.Rn r) E x.val (TotalSpace.mk' (VFC.Rn r) y (s y))).2

omit [T2Space B] in
theorem regular_coordinates (hs : VFC.regular s) (hd : p+r=n) :
    let c := chartAt (VFC.Rn n) x.val
    let e := trivializationAt (VFC.Rn r) E x.val
    ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p))
      (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p)),
      x.val ∈ P.source ∧ P x.val = 0 ∧
      (∀ y ∈ P.source, y ∈ c.source ∧ y ∈ e.baseSet ∧ P y = Q (c y) ∧
        (P y).1 = (e ((asBundleSection s).toMap r y)).2 ∧
        ((P y).1 = 0 ↔ y ∈ VFC.zeros s)) ∧
      HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) (c x.val) := by
  intro c e
  have hxc : x.val ∈ c.source := mem_chart_source _ _
  have hxe : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hx : sectionInChart s x (c x.val) = 0 := by
    change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c x.val)) (s (c.symm (c x.val))))).2 = 0
    rw [c.left_inv hxc]
    change e.continuousLinearEquivAt ℝ x.val hxe (s x.val) = 0
    rw [show s x.val = 0 from x.2,map_zero]
  have hs' : ContMDiff 𝓘(ℝ,VFC.Rn n) (𝓘(ℝ,VFC.Rn n).prod 𝓘(ℝ,VFC.Rn r)) ∞
      (fun y : B => TotalSpace.mk' (VFC.Rn r) y (s y)) := s.contMDiff_toFun
  have hF : ContDiffAt ℝ ∞ (sectionInChart s x) (c x.val) := by
    have hc : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ c.symm (c x.val) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))
    exact PhaseOne.contDiffAt_fibre_comp x.val
      (fun z => TotalSpace.mk' (VFC.Rn r) (c.symm z) (s (c.symm z)))
      ((hs' _).comp _ hc) (show c.symm (c x.val) ∈ e.baseSet by rw [c.left_inv hxc];exact hxe)
  obtain ⟨Q,L,hQ,hQ0,hQf,hQd⟩ :=
    local_split (sectionInChart s x) (c x.val) hF hx (hs x.val x.2) hd
  let P := (c.restrOpen e.baseSet e.open_baseSet).trans Q
  refine ⟨Q,L,P,⟨⟨hxc,hxe⟩,hQ⟩,hQ0,?_,hQd⟩
  intro y hy
  have hc : y ∈ c.source := hy.1.1
  have he : y ∈ e.baseSet := hy.1.2
  have hf : (P y).1 = (e ((asBundleSection s).toMap r y)).2 := by
    refine (hQf (c y)).trans ?_
    change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c y)) (s (c.symm (c y))))).2 = _
    rw [c.left_inv hc]
    rfl
  refine ⟨hc,he,rfl,hf,?_⟩
  rw [hf]
  exact (e.continuousLinearEquivAt ℝ y he).map_eq_zero_iff

end SectionCoordinates


section Compression
open TopologicalSpace
open scoped Topology

def shrinkReal (x : ℝ) := x / (1 + |x|)

theorem shrinkReal_mono : StrictMono shrinkReal := by
  intro x y h
  unfold shrinkReal
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h.le)]
    nlinarith
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    nlinarith
  rw [abs_of_nonpos hx,abs_of_nonneg hy]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]

theorem shrinkReal_bound (x : ℝ) : ‖shrinkReal x‖ < 1 := by
  rw [shrinkReal,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1 + |x| by positivity),
    div_lt_one (by positivity)]
  linarith

theorem shrinkReal_open : Topology.IsOpenEmbedding shrinkReal := by
  have hc : Continuous shrinkReal := continuous_id.div (continuous_const.add continuous_id.abs)
    (fun x => ne_of_gt (by positivity))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    shrinkReal_mono.injective ?_
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,b,⟨h₁,h₂⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hx)
  refine Filter.mem_of_superset (Ioo_mem_nhds (shrinkReal_mono h₁) (shrinkReal_mono h₂)) ?_
  intro y hy
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (h₁.trans h₂).le hc.continuousOn
    (show y ∈ Set.Icc (shrinkReal a) (shrinkReal b) from ⟨hy.1.le,hy.2.le⟩)
  rw [← hz] at hy
  exact ⟨z,hsub ⟨shrinkReal_mono.lt_iff_lt.mp hy.1,shrinkReal_mono.lt_iff_lt.mp hy.2⟩,hz⟩

variable (p : ℕ) (c : ℝ)

def squeeze (x : VFC.Rn p) : VFC.Rn p :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm
    (fun i => c * (shrinkReal (x i) - shrinkReal (-1)))

theorem squeeze_coord (hc : 0 < c) (i : Fin p) (x y : VFC.Rn p) :
    squeeze p c x i < squeeze p c y i ↔ x i < y i := by
  change c * (shrinkReal (x i) - shrinkReal (-1)) < c * (shrinkReal (y i) - shrinkReal (-1)) ↔ _
  have hm : StrictMono (fun z : ℝ => c * (shrinkReal z - shrinkReal (-1))) :=
    fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right (shrinkReal_mono h) _) hc
  exact hm.lt_iff_lt

theorem squeeze_open (hc : 0 < c) : Topology.IsOpenEmbedding (squeeze p c) := by
  let E := (EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph
  let g := fun _ : Fin p => fun z => c * (shrinkReal z - shrinkReal (-1))
  have hg (i : Fin p) : Topology.IsOpenEmbedding (g i) := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-shrinkReal (-1))).trans
      (Homeomorph.smulOfNeZero c hc.ne')
    exact e.isOpenEmbedding.comp shrinkReal_open
  have ho : IsOpenMap (Pi.map g) :=
    IsOpenMap.piMap (fun i => (hg i).isOpenMap) (by
      change Set.Finite _
      exact Set.toFinite _)
  have hi : Function.Injective (Pi.map g) :=
    fun _ _ h => funext fun i => (hg i).injective (congrFun h i)
  have ht : Continuous (Pi.map g) :=
    continuous_pi fun i => (hg i).continuous.comp (continuous_apply i)
  exact E.symm.isOpenEmbedding.comp
    ((Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ht hi ho).comp E.isOpenEmbedding)

theorem squeeze_small {V : Set (VFC.Rn p)} (h : V ∈ 𝓝 (0 : VFC.Rn p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, squeeze p c x ∈ V := by
  let E := (EuclideanSpace.equiv (Fin p) ℝ).symm
  have he : E ⁻¹' V ∈ 𝓝 0 := E.continuous.continuousAt (by rw [map_zero];exact h)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2,half_pos hε,fun x => hball ?_⟩
  change (fun i => ε/2 * (shrinkReal (x i) - shrinkReal (-1))) ∈ Metric.ball (0 : Fin p → ℝ) ε
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε]
  intro i
  have hlt := lt_of_le_of_lt (norm_sub_le (shrinkReal (x i)) (shrinkReal (-1)))
    (add_lt_add (shrinkReal_bound (x i)) (shrinkReal_bound (-1)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (half_pos hε)]
  rw [Real.norm_eq_abs] at hlt
  nlinarith

end Compression


section ZeroSliceChart
open TopologicalSpace
open scoped Topology
variable {B V N Z : Type} [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace N]
    [TopologicalSpace Z] [Zero N]
    (X : Set B) (P : PartialHomeomorph B (N × V))
    (hP : ∀ y ∈ P.source, (P y).1 = 0 ↔ y ∈ X)

include hP in
theorem slice_embed (g : C(Z,V)) (hg : Topology.IsOpenEmbedding g)
    (h : ∀ z, (0,g z) ∈ P.target) :
    ∃ f : C(Z,↥X), Topology.IsOpenEmbedding f ∧
      ∀ z, (f z).val ∈ P.source ∧ P (f z).val = (0,g z) := by
  have h0 (z : Z) : P.symm (0,g z) ∈ X :=
    (hP _ (P.map_target (h z))).mp (congrArg Prod.fst (P.right_inv (h z)))
  let f : C(Z,↥X) :=
    ⟨fun z => ⟨P.symm (0,g z),h0 z⟩,
      (P.symm.continuousOn.comp_continuous (continuous_const.prod_mk g.continuous) h).subtype_mk _⟩
  have hf (z : Z) : (f z).val ∈ P.source ∧ P (f z).val = (0,g z) :=
    ⟨P.map_target (h z),P.right_inv (h z)⟩
  refine ⟨f,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous ?_ ?_,hf⟩
  · intro z w he
    exact hg.injective (congrArg Prod.snd (((hf z).2.symm.trans
      (congrArg (fun u : ↥X => P u.val) he)).trans (hf w).2))
  intro W hW
  have e : f '' W = Subtype.val ⁻¹' (P.symm '' (P.target ∩ Prod.snd ⁻¹' (g '' W))) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(0,g z),⟨h z,z,hz,rfl⟩,rfl⟩
    · rintro ⟨u,⟨hu,z,hz,he⟩,hy⟩
      have h0' := (hP _ (P.map_target hu)).mpr (hy.symm ▸ y.2)
      rw [P.right_inv hu] at h0'
      have heq : (0,g z) = u := Prod.ext h0'.symm he
      exact ⟨z,hz,Subtype.ext ((congrArg P.symm heq).trans hy)⟩
  rw [e]
  exact (P.symm.isOpen_image_of_subset_source
    (P.open_target.inter ((hg.isOpenMap W hW).preimage continuous_snd))
    Set.inter_subset_left).preimage continuous_subtype_val

include hP in
theorem slice_projection (U : Opens B) :
    ∃ (W : Opens B) (_ : W ≤ U) (ρ : C(W,↥X)),
      (∀ z ∈ U, z ∈ P.source → z ∈ X → z ∈ W) ∧
      (∀ z : ↥X, ∀ h : z.val ∈ W, ρ ⟨z.val,h⟩ = z) ∧
      ∀ z : W, z.val ∈ P.source ∧ (ρ z).val ∈ P.source ∧ P (ρ z).val = (0,(P z.val).2) := by
  let W : Opens B := ⟨(U : Set B) ∩ (P.source ∩ {z | (0,(P z).2) ∈ P.target}), by
    apply U.2.inter
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h : ContinuousAt (fun x => ((0 : N),(P x).2)) z :=
      continuousAt_const.prod ((P.continuousOn.continuousAt
        (P.open_source.mem_nhds hz.1)).snd)
    exact Filter.inter_mem (P.open_source.mem_nhds hz.1) (h (P.open_target.mem_nhds hz.2))⟩
  have ht (z : W) : (0,(P z.val).2) ∈ P.target := z.2.2.2
  have hv (z : W) : P.symm (0,(P z.val).2) ∈ X :=
    (hP _ (P.map_target (ht z))).mp (congrArg Prod.fst (P.right_inv (ht z)))
  have hc : Continuous (fun z : W => P z.val) :=
    P.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2.2.1)
  let ρ : C(W,↥X) := ⟨fun z => ⟨P.symm (0,(P z.val).2),hv z⟩,
    (P.symm.continuousOn.comp_continuous (continuous_const.prod_mk hc.snd) ht).subtype_mk _⟩
  refine ⟨W,fun _ h => h.1,ρ,?_,?_,fun z => ⟨z.2.2.1,P.map_target (ht z),P.right_inv (ht z)⟩⟩
  · intro z hz hz' h
    refine ⟨hz,hz',?_⟩
    change (0,(P z).2) ∈ P.target
    rw [← (hP _ hz').mpr h]
    exact P.map_source hz'
  · intro z hz
    apply Subtype.ext
    change P.symm (0,(P z.val).2) = z.val
    rw [← (hP _ hz.2.1).mpr z.2]
    exact P.left_inv hz.2.1

end ZeroSliceChart


section SmallSlice
open TopologicalSpace
open scoped Topology
open ImplicitAtlas.Full.HA.PointHomology

variable {B : Type} [TopologicalSpace B] {p r : ℕ}
    (X : Set B) (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (hP : ∀ y ∈ P.source, (P y).1 = 0 ↔ y ∈ X)

theorem squeeze_start (c : ℝ) : squeeze p c (standardVertices p 0) = 0 := by
  apply PiLp.ext
  intro i
  change c * (shrinkReal (standardVertices p 0 i) - shrinkReal (-1)) = 0
  rw [vertex_neg,sub_self,mul_zero]

include hP in
theorem test_coordinates (x : ↥X) (hx : x.val ∈ P.source) (h0 : P x.val = 0)
    (U : Opens B) (hU : x.val ∈ U) :
    ∃ (c : ℝ) (_ : 0 < c) (f : C(VFC.Rn p,↥X)) (_ : Topology.IsOpenEmbedding f)
      (W : Opens B) (_ : W ≤ U) (ρ : C(W,↥X)),
      f (standardVertices p 0) = x ∧
      (∀ v, (f v).val ∈ W ∧ P (f v).val = (0,squeeze p c v)) ∧
      (∀ z : ↥X, ∀ h : z.val ∈ W, ρ ⟨z.val,h⟩ = z) ∧
      ∀ z : W, z.val ∈ P.source ∧ (ρ z).val ∈ P.source ∧
        P (ρ z).val = (0,(P z.val).2) := by
  obtain ⟨W,hWU,ρ,hW,hρ,hproj⟩ := slice_projection X P hP U
  let j : VFC.Rn p → VFC.Rn r × VFC.Rn p := fun z => (0,z)
  have hj : Continuous j := continuous_const.prod_mk continuous_id
  have he : j 0 = P x.val := h0.symm
  have ht : j 0 ∈ P.target := he.symm ▸ P.map_source hx
  have hmem : j ⁻¹' (P.target ∩ P.symm ⁻¹' (U : Set B)) ∈ 𝓝 0 := by
    refine hj.continuousAt (Filter.inter_mem (P.open_target.mem_nhds ht) ?_)
    exact P.symm.continuousOn.continuousAt (P.open_target.mem_nhds ht)
      (U.2.mem_nhds (by rw [he,P.left_inv hx];exact hU))
  obtain ⟨c,hc,h⟩ := squeeze_small p hmem
  obtain ⟨f,hf,hf'⟩ := slice_embed X P hP ⟨squeeze p c,(squeeze_open p c hc).continuous⟩
    (squeeze_open p c hc) (fun z => (h z).1)
  refine ⟨c,hc,f,hf,W,hWU,ρ,?_,?_,hρ,hproj⟩
  · refine Subtype.ext (P.injOn (hf' _).1 hx ?_)
    change P (f (standardVertices p 0)).val = _
    rw [(hf' _).2,h0]
    exact Prod.ext rfl (squeeze_start c)
  · intro v
    have hs : P (f v).val = j (squeeze p c v) := (hf' v).2
    have hu : P.symm (j (squeeze p c v)) ∈ U := (h v).2
    rw [← hs,P.left_inv (hf' _).1] at hu
    exact ⟨hW _ hu (hf' _).1 (f v).2,hs⟩

end SmallSlice

section SqueezeSign
abbrev FaceLabel (n : ℕ) := Option (Fin n × Bool)
theorem squeeze_sign (p : ℕ) (c : ℝ) (hc : 0 < c) (z : VFC.Rn p) (i : Fin p) :
    (0 < squeeze p c z i ↔ -1 < z i) ∧ (squeeze p c z i < 0 ↔ z i < -1) := by
  have a := squeeze_coord p c hc i (standardVertices p 0) z
  have b := squeeze_coord p c hc i z (standardVertices p 0)
  rw [squeeze_start,vertex_neg] at a b
  exact ⟨a,b⟩

end SqueezeSign

section PatchLabels
open TopologicalSpace
open ImplicitAtlas.Full.HA.PointHomology
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    {p r : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X))
    (hf : Topology.IsOpenEmbedding f) (U W D : Opens B) (route : C(W,X))
    (hD : closure (D : Set B) ⊆ W)

include hD in
theorem patch_center (z : patchDomain f hf U W D route)
    (hz : z ∈ patchSet f hf U W D route (some none)) :
    z.val ∈ W := hD (subset_closure hz.1)

theorem patch_labels (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (c : ℝ) (hc : 0 < c) (hc' : ∀ v, P (i (f v)) = (0,squeeze p c v))
    (hρ : ∀ z : W, P (i (route z)) = (0,(P z.val).2))
    (z : patchDomain f hf U W D route)
    (hz : z ∈ patchSet f hf U W D route (some none)) (a : FaceLabel p)
    (ha : (P z.val).2 ∈ (halfSpaceCover p).cover.set a) :
    z ∈ patchSet f hf U W D route (some a) := by
  rcases a with _|⟨j,t⟩
  · exact hz
  obtain ⟨hw,v,_,hv⟩ := (mem_patchPull W route (stairOpens f hf (some none)) z.val).mp hz.2
  have eq : squeeze p c v = (P z.val).2 := by
    have h := hρ ⟨z.val,hw⟩
    rw [← hv,hc'] at h
    exact congrArg Prod.snd h
  apply (mem_patchPull W route (stairOpens f hf (some (some (j,t)))) z.val).mpr
  refine ⟨hw,?_⟩
  rw [← hv]
  cases t
  · exact ⟨v,(squeeze_sign p c hc v j).2.mp (by rw [eq]; exact ha),rfl⟩
  · exact ⟨v,(squeeze_sign p c hc v j).1.mp (by rw [eq]; exact ha),rfl⟩

end PatchLabels

section SectionPatch
open Bundle TopologicalSpace
open scoped Manifold ContDiff
open ImplicitAtlas.Full.HA.PointHomology
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 900000
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]

    [MetrizableSpace B] {p : ℕ} (hn : p+r=n) (U : Opens B) (hU : ∀ z : ↥(VFC.zeros s), z.val ∈ U)
    (x : ↥(VFC.zeros s))

include hU in
theorem section_patch (hs : VFC.regular s) :
    let b := x.val
    let e := trivializationAt (VFC.Rn r) E b
    ∃ (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] VFC.Rn n) (W : Opens B)
      (f : C(VFC.Rn p,↥(VFC.zeros s))) (hf : Topology.IsOpenEmbedding f)
      (V : Opens B) (_ : V ≤ U) (hV : ∀ z : ↥(VFC.zeros s), z.val ∈ V)
      (A : AmbientOpens V p) (c : ℝ) (_ : 0 < c),
      b ∈ P.source ∧ P b = 0 ∧ f (standardVertices p 0) = x ∧
      (∀ v, (f v).val ∈ W ∧ P (f v).val = (0,squeeze p c v)) ∧
      (∀ z ∈ W, z ∈ P.source ∧ z ∈ (chartAt (VFC.Rn n) b).source ∧ z ∈ e.baseSet ∧
        (P z).1 = (e ((asBundleSection s).toMap r z)).2 ∧ ((P z).1 = 0 ↔ z ∈ VFC.zeros s)) ∧
      ChartEstimate L (chartAt (VFC.Rn n) b) ((linearBlocks r p hn).symm ∘ P) W ∧
      (∀ a, stairOpens f hf a ≤ preOpen (zerosInto s V hV) (A.set a)) ∧
      (∀ z, z ∈ A.marked ⊔ compactCompl (zerosCompact s V hV) ↔ z ≠ zerosInto s V hV x) ∧
      (∀ z : A.set (some none), z.val.val ∈ W) ∧
      (∀ (z : A.set (some none)) a, (P z.val.val).2 ∈ (halfSpaceCover p).cover.set a →
        z.val ∈ A.set (some a)) := by
  intro b e
  obtain ⟨Q,M,P,hx,h0,hP,hQ⟩ := regular_coordinates s x hs hn
  let L := M.trans (linearBlocks r p hn).symm
  let H : Opens B := U ⊓ ⟨P.source,P.open_source⟩
  obtain ⟨T,hT,hTH,_,hL⟩ := estimate_open L (chartAt (VFC.Rn n) b)
    ((linearBlocks r p hn).symm ∘ Q) ((linearBlocks r p hn).symm ∘ P) b
    (mem_chart_source _ _) H ⟨hU x,hx⟩ (split_derivative hn Q M _ hQ)
    (fun z hz _ => congrArg (linearBlocks r p hn).symm (hP z hz.2).2.2.1.symm)
  obtain ⟨c,hc,f,hf,W,hWT,ρ,hstart,hf',hρ,hπ⟩ :=
    test_coordinates (VFC.zeros s) P (fun z hz => (hP z hz).2.2.2.2) x hx h0 T hT
  let i := zerosIncl s
  have hchart : ∀ v, i (f v) ∈ W := fun v => (hf' v).1
  have hW := hWT.trans (hTH.trans (show H ≤ U from inf_le_left))
  obtain ⟨D,hD,hbox⟩ := patch_shrink i f W hchart
  let V := patchDomain f hf U W D ρ
  let hV : ∀ z : ↥(VFC.zeros s), z.val ∈ V :=
    patch_zeros i f hf U W D ρ hD hbox hU hρ
  let A := patchCover f hf U W D ρ hW hD
  let j := zerosInto s V hV
  have hj : ∀ z, (j z).val = i z := fun _ => rfl
  have hm (z) : j z ∈ A.marked ↔ z ≠ x := by
    rw [← hstart]
    exact patch_marked i f hf U W D ρ hW hD hbox hU hchart hρ j hj z
  refine ⟨P,L,W,f,hf,V,patch_le f hf U W D ρ hW hD,hV,A,c,hc,hx,h0,hstart,hf',
    ?_,fun z hz y hy => hL z (hWT hz) y (hWT hy),?_,?_,?_,?_⟩
  · intro z hz
    have hz' := (hTH (hWT hz)).2
    exact ⟨hz',(hP z hz').1,(hP z hz').2.1,(hP z hz').2.2.2⟩
  · intro a z hz
    exact (patch_restrict i f hf U W D ρ hW hD hbox hU hchart hρ j hj a z).mpr hz
  · intro z
    constructor
    · rintro (hz|hz) he
      · exact (hm x).mp (he ▸ hz) rfl
      · exact hz ⟨x,he.symm⟩
    · intro hz
      by_cases h : z ∈ (zerosCompact s V hV).1
      · obtain ⟨y,rfl⟩ := h
        exact Or.inl ((hm y).mpr (fun he => hz (congrArg j he)))
      · exact Or.inr h
  · intro z
    exact patch_center f hf U W D ρ hD z.val z.2
  intro z a ha
  exact patch_labels i f hf U W D ρ P c hc (fun v => (hf' v).2) (fun w => (hπ w).2.2)
    z.val z.2 a ha

end SectionPatch
#print axioms section_patch
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

