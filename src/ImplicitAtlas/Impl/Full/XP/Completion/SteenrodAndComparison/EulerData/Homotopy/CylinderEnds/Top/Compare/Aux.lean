import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.StandardShuffleRegression
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic
import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Swap
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Det
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients

/-!
# Auxiliary lemmas for comparing the two canonical frames near an end of the cylinder

Provides the boundary of the unit interval chain, pushforward class naturality, graded
commutativity and reordering of the point cross product, degree of the linear time coordinate,
and injectivity of crossing with the standard generator of `H_1(ℝ, ℝ ∖ 0)`.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare

variable (R : Type) [CommRing R]

/-! ### Interval boundary and pushforward classes -/
private def constPt (t : unitInterval) : C(Pt 0, unitInterval) := ContinuousMap.const _ t

private theorem face (i : Fin 2) : intervalMap.comp (coface 0 i) =
    constPt (if i = 0 then 1 else 0) := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have h := face_point i p
  show (((coface 0 i p).val (1 : Fin 2) : NNReal) : ℝ) = ((if i = 0 then 1 else 0 : unitInterval) : ℝ)
  have h' : coface 0 i p = vtx 1 (i.succAbove 0) := h
  rw [h']
  fin_cases i
  · have e : ((0 : Fin 2).succAbove 0 : Fin 2) = 1 := by decide
    show (((vtx 1 ((0 : Fin 2).succAbove 0)).val (1 : Fin 2) : NNReal) : ℝ) = _
    rw [e]
    simp [vtx]
  · have e : ((1 : Fin 2).succAbove 0 : Fin 2) = 0 := by decide
    show (((vtx 1 ((1 : Fin 2).succAbove 0)).val (1 : Fin 2) : NNReal) : ℝ) = _
    rw [e]
    simp [vtx]

theorem bd_gamma : bd R 0 (gamma R) =
    single R (constPt 1) 1 - single R (constPt 0) 1 := by
  unfold gamma
  rw [bd_single, Fin.sum_univ_two, face, face]
  simp [sub_eq_add_neg]

theorem cl_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) (c : singularChain R X k) (h : Rel R A k c) :
    Rel R B k (push R k f c) ∧
      cl R B k (push R k f c) =
        HomologicalComplex.homologyMap (pairMap R A B f hf) k (cl R A k c) := by
  have e := pairMap_pr R A B f hf k c
  have h' : Rel R B k (push R k f c) := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [← e]
    refine (congrArg (fun g => g (pr R A k c))
      ((pairMap R A B f hf).comm k ((ComplexShape.down ℕ).next k))).trans ?_
    show (pairMap R A B f hf).f _ ((singularPair R A).d k _ (pr R A k c)) = 0
    rw [h, map_zero]
  refine ⟨h', ?_⟩
  rw [cl_of h, cl_of h', chainClass_map _ _ _ _ _ (by rw [e]; exact h')]
  congr 1
  exact e.symm

theorem mem_supp_const {Z : Type} [TopologicalSpace Z] (S : Set Z) (t : Z) (ht : t ∈ S) (r : R) :
    single R (ContinuousMap.const (Pt 0) t) r ∈ supp R S 0 :=
  single_mem_supp R (by rintro _ ⟨u, rfl⟩; exact ht) r

/-! ### Casts and point maps -/

theorem rc_rc {X : Type} [TopologicalSpace X] (x : X) {m n k : ℕ} (h : m = n) (h' : n = k)
    (a : HA.pointH R x m) : rc R x h' (rc R x h a) = rc R x (h.trans h') a := by
  subst h
  subst h'
  rfl

theorem rc_self {X : Type} [TopologicalSpace X] (x : X) {m : ℕ} (h : m = m)
    (a : HA.pointH R x m) : rc R x h a = a := rfl

theorem rc_injective {X : Type} [TopologicalSpace X] (x : X) {m n : ℕ} (h : m = n) :
    Function.Injective (rc R x h) := by
  subst h
  exact fun _ _ e => e

theorem pointMap_rc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
    {m n : ℕ} (h : m = n) (f : C(X, Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (a : HA.pointH R x m) :
    HA.pointMap R x y n f hf (rc R x h a) = rc R y h (HA.pointMap R x y m f hf a) := by
  subst h
  rfl

theorem cross_rc_left (l : HA.RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) {p p' : ℕ} (h : p = p') (q : ℕ) (a : HA.pointH R x p)
    (b : HA.pointH R y q) :
    HA.pointCross R l x y p' q (rc R x h a ⊗ₜ[R] b) =
      rc R (x, y) (congrArg (· + q) h) (HA.pointCross R l x y p q (a ⊗ₜ[R] b)) := by
  subst h
  rfl

theorem cross_rc_right (l : HA.RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) (p : ℕ) {q q' : ℕ} (h : q = q') (a : HA.pointH R x p)
    (b : HA.pointH R y q) :
    HA.pointCross R l x y p q' (a ⊗ₜ[R] rc R y h b) =
      rc R (x, y) (congrArg (p + ·) h) (HA.pointCross R l x y p q (a ⊗ₜ[R] b)) := by
  subst h
  rfl

theorem pointMap_idm {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (h : Set.MapsTo (ContinuousMap.id X) {x}ᶜ {x}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R x x n (ContinuousMap.id X) h a = a := by
  unfold HA.pointMap
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem pointMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
    (n : ℕ) {f g : C(X, Y)} (e : f = g) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R x y n f hf a = HA.pointMap R x y n g hg a := by
  subst e
  rfl

theorem pointMap_base {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) {y y' : Y}
    (e : y = y') (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (hf' : Set.MapsTo f {x}ᶜ {y'}ᶜ) (a : HA.pointH R x n) :
    HEq (HA.pointMap R x y n f hf a) (HA.pointMap R x y' n f hf' a) := by
  subst e
  rfl

private theorem casts_comm {Z : Type} [TopologicalSpace Z] {S T : Set Z} (hS : S = T) {m n : ℕ}
    (h : m = n) (w : (singularPair R S).homology m) :
    HA.relCast R (congrArg (fun U => (singularPair R U).homology n) hS)
        (HA.relCast R (congrArg (fun k => (singularPair R S).homology k) h) w) =
      HA.relCast R (congrArg (fun k => (singularPair R T).homology k) h)
        (HA.relCast R (congrArg (fun U => (singularPair R U).homology m) hS) w) := by
  subst hS
  subst h
  rfl

/-! ### Graded commutativity at a point -/

theorem pointCross_swap (l : HA.RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) (p q : ℕ) (a : HA.pointH R x p) (b : HA.pointH R y q)
    (hs : Set.MapsTo (FA.CycleProduct.swapC X Y) {(x, y)}ᶜ {(y, x)}ᶜ) :
    HA.pointMap R (x, y) (y, x) (p + q) (FA.CycleProduct.swapC X Y) hs
        (HA.pointCross R l x y p q (a ⊗ₜ[R] b)) =
      (-1 : R) ^ (p * q) • rc R (y, x) (Nat.add_comm q p)
        (HA.pointCross R l y x q p (b ⊗ₜ[R] a)) := by
  obtain ⟨a0, rfl⟩ := HA.LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set X)) p a
  obtain ⟨b0, rfl⟩ := HA.LocalProduct.class_surjective (singularPair R ({y}ᶜ : Set Y)) q b
  rw [HA.pointCross_rep, HA.pointCross_rep]
  set z1 := HA.LocalProduct.shuffleCycle R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) p q l a0 b0 with hz1
  set z2 := HA.LocalProduct.shuffleCycle R ({y}ᶜ : Set Y) ({x}ᶜ : Set X) q p l b0 a0 with hz2
  set φ := pairMap R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))
    (relativeShuffleSet ({y}ᶜ : Set Y) ({x}ᶜ : Set X)) (FA.CycleProduct.swapC X Y)
    (relativeShuffleSet_swap _ _) with hφ
  have hcyc : (HomologicalComplex.cyclesMap φ (p + q)).hom z1 =
      (-1 : R) ^ (p * q) • HA.relCast R (congrArg (fun n => (singularPair R
        (relativeShuffleSet ({y}ᶜ : Set Y) ({x}ᶜ : Set X))).cycles n) (Nat.add_comm q p)) z2 := by
    apply (ModuleCat.mono_iff_injective ((singularPair R
      (relativeShuffleSet ({y}ᶜ : Set Y) ({x}ᶜ : Set X))).iCycles (p + q))).mp inferInstance
    rw [HA.Impl.PointCrossAssoc.cyclesMap_i_apply, map_smul,
      HA.Impl.PointCrossAssoc.relCast_iCycles_deg, hz1, hz2,
      HA.LocalProduct.shuffleCycle_rep, HA.LocalProduct.shuffleCycle_rep, hφ]
    · exact FA.CycleProduct.sh_swap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) p q (p + q) rfl
        (Nat.add_comm q p) _ _
    all_goals omega
  have hh : (HomologicalComplex.homologyMap φ (p + q)).hom
      (((singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))).homologyπ (p + q)).hom z1) =
      (-1 : R) ^ (p * q) • HA.relCast R (congrArg (fun n => (singularPair R
        (relativeShuffleSet ({y}ᶜ : Set Y) ({x}ᶜ : Set X))).homology n) (Nat.add_comm q p))
        (((singularPair R (relativeShuffleSet ({y}ᶜ : Set Y) ({x}ᶜ : Set X))).homologyπ (q + p)).hom
          z2) := by
    rw [HA.Impl.PointCrossAssoc.homologyMap_homologyπ, hcyc, map_smul,
      HA.Impl.PointCrossAssoc.relCast_homologyπ_cast]
    all_goals omega
  unfold HA.pointMap
  refine (HA.Impl.LocalCross.homologyMap_cast R (HA.pointShuffleSet x y) (HA.pointShuffleSet y x)
    (FA.CycleProduct.swapC X Y) (relativeShuffleSet_swap _ _) hs (p + q) _).trans ?_
  rw [hh, map_smul]
  exact congrArg _ (casts_comm R (HA.pointShuffleSet y x) (Nat.add_comm q p) _)

/-! ### The time coordinate -/

theorem gen1_eq : gen1 R =
    (show HA.pointH R (0 : VFC.Rn 1) 1 from
      ((singularPair R ({0}ᶜ : Set (VFC.Rn 1))).homologyπ 1).hom
        (Classical.choose (SA.exists_standardCycle R 1))) := by
  unfold gen1 SA.standardGenerator
  with_unfolding_all rfl

theorem gen1_generates : Function.Bijective (fun a : R => a • gen1 R) := by
  rw [gen1_eq]
  exact (Classical.choose_spec (SA.exists_standardCycle R 1)).2

theorem relCast_orientationMap (r : ℕ) (L : VFC.Rn r ≃L[ℝ] VFC.Rn r)
    (h : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn r, VFC.Rn r)) {0}ᶜ {0}ᶜ)
    (x : SA.vectorOrientation R r (VFC.Rn r)) :
    HA.relCast R (SA.vectorOrientation_eq R r (VFC.Rn r)) ((SA.orientationMap R r L).hom x) =
      HA.pointMap R (0 : VFC.Rn r) (0 : VFC.Rn r) r ⟨L, L.continuous⟩ h
        (HA.relCast R (SA.vectorOrientation_eq R r (VFC.Rn r)) x) := by
  with_unfolding_all rfl

private def affineLine : C(unitInterval, VFC.Rn 1) :=
  ⟨fun l => (2 * (l : ℝ) - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const⟩

private theorem affineLine_interval :
    affineLine.comp intervalMap =
      HA.GenericShuffle.affineSimplex (SA.standardVertices 1) := by
  refine ContinuousMap.ext fun u => ?_
  have h1 : ((u.val (0 : Fin 2) : NNReal) : ℝ) + ((u.val (1 : Fin 2) : NNReal) : ℝ) = 1 := by
    have h' : ∑ k : Fin 2, u.val k = 1 := u.2
    rw [Fin.sum_univ_two] at h'
    exact_mod_cast h'
  have v0 : SA.standardVertices 1 (0 : Fin 2) = -EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp [SA.standardVertices]
  have v1 : SA.standardVertices 1 (1 : Fin 2) = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    show SA.standardVertices 1 (Fin.succ 0) = _
    simp [SA.standardVertices]
  show (2 * ((u.val (1 : Fin 2) : NNReal) : ℝ) - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
    ∑ i : Fin 2, ((u.val i : NNReal) : ℝ) • SA.standardVertices 1 i
  rw [Fin.sum_univ_two, v0, v1]
  have e : ((u.val (0 : Fin 2) : NNReal) : ℝ) = 1 - ((u.val (1 : Fin 2) : NNReal) : ℝ) := by
    linarith
  rw [e]
  module

theorem single_ne_zero' {a : ℝ} (ha : a ≠ 0) :
    a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : VFC.Rn 1 => v 0) h
  simp at h0
  exact ha h0

private theorem rel_ends : Rel R ({(0 : unitInterval), 1} : Set unitInterval) 1 (gamma R) := by
  rw [rel_succ, bd_gamma]
  exact Submodule.sub_mem _ (mem_supp_const R ({(0 : unitInterval), 1} : Set unitInterval) 1
    (by simp) 1) (mem_supp_const R ({(0 : unitInterval), 1} : Set unitInterval) 0 (by simp) 1)

/-- The class of the interval at `μ`, moved to `0` by `λ ↦ λ - μ`, is the standard generator. -/
theorem interval_generator (μ : unitInterval) (h0 : μ ≠ 0) (h1 : μ ≠ 1)
    (h : Set.MapsTo (ts 1 μ) {μ}ᶜ {0}ᶜ) :
    HA.pointMap R μ (0 : VFC.Rn 1) 1 (ts 1 μ) h (cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)) =
      gen1 R := by
  set A : Set unitInterval := {(0 : unitInterval), 1} with hA
  set Z : Set (VFC.Rn 1) := {0}ᶜ with hZ
  have hμ0 : (0 : ℝ) < μ := lt_of_le_of_ne μ.2.1 (fun e => h0 (Subtype.ext e.symm))
  have hμ1 : (μ : ℝ) < 1 := lt_of_le_of_ne μ.2.2 (fun e => h1 (Subtype.ext e))
  have hAμ : Set.MapsTo (ContinuousMap.id unitInterval) A ({μ}ᶜ : Set unitInterval) := by
    rintro x (rfl | rfl) hx
    · exact h0 hx.symm
    · exact h1 hx.symm
  have h1A : Set.MapsTo (ts 1 μ) A Z := by
    rintro x (rfl | rfl)
    · refine single_ne_zero' ?_
      show 1 * (((0 : unitInterval) : ℝ) - μ) ≠ 0
      rw [one_mul, show ((0 : unitInterval) : ℝ) = 0 from rfl]
      exact sub_ne_zero.2 (ne_of_lt hμ0)
    · refine single_ne_zero' ?_
      show 1 * (((1 : unitInterval) : ℝ) - μ) ≠ 0
      rw [one_mul, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      exact sub_ne_zero.2 (ne_of_gt hμ1)
  have h2A : Set.MapsTo affineLine A Z := by
    rintro x (rfl | rfl)
    · refine single_ne_zero' ?_
      show 2 * ((0 : unitInterval) : ℝ) - 1 ≠ 0
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
      norm_num
    · refine single_ne_zero' ?_
      show 2 * ((1 : unitInterval) : ℝ) - 1 ≠ 0
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
      norm_num
  have hrel := rel_ends R
  have e1 := cl_push R (ContinuousMap.id unitInterval) hAμ 1 (gamma R) hrel
  rw [push_id (R := R)] at e1
  have e2 := cl_push R (ts 1 μ) h1A 1 (gamma R) hrel
  have e3 := cl_push R affineLine h2A 1 (gamma R) hrel
  have hpush : push R 1 affineLine (gamma R) =
      single R (HA.GenericShuffle.affineSimplex (SA.standardVertices 1)) 1 := by
    unfold gamma
    rw [push_single, affineLine_interval]
  have hgen : cl R Z 1 (push R 1 affineLine (gamma R)) = gen1 R := by
    rw [gen1_eq, cl_of e3.1]
    rw [chainClass_eq _ _ _ _ (Classical.choose (SA.exists_standardCycle R 1)) (by
      rw [(Classical.choose_spec (SA.exists_standardCycle R 1)).1, hpush]
      rfl)]
  have hcomp : HomologicalComplex.homologyMap (pairMap R A ({μ}ᶜ : Set unitInterval)
        (ContinuousMap.id unitInterval) hAμ) 1 ≫
      HomologicalComplex.homologyMap (pairMap R ({μ}ᶜ : Set unitInterval) Z (ts 1 μ) h) 1 =
      HomologicalComplex.homologyMap (pairMap R A Z (ts 1 μ) h1A) 1 := by
    rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
    rfl
  have hhtp : HomologicalComplex.homologyMap (pairMap R A Z (ts 1 μ) h1A) 1 =
      HomologicalComplex.homologyMap (pairMap R A Z affineLine h2A) 1 := by
    let H : C(unitInterval × unitInterval, VFC.Rn 1) :=
      ⟨fun z => ((1 - (z.2 : ℝ)) * ((z.1 : ℝ) - μ) + (z.2 : ℝ) * (2 * (z.1 : ℝ) - 1)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by
        refine Continuous.smul ?_ continuous_const
        have c1 : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have c2 : Continuous fun z : unitInterval × unitInterval => (z.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub c2).mul (c1.sub continuous_const)).add
          (c2.mul ((continuous_const.mul c1).sub continuous_const))⟩
    refine ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy R A Z 1 H _ _
      (fun x => ?_) (fun x => ?_) (fun x hx t => ?_) h1A h2A
    · show (1 * ((x : ℝ) - μ)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        ((1 - (0 : ℝ)) * ((x : ℝ) - μ) + (0 : ℝ) * (2 * (x : ℝ) - 1)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      congr 1
      ring
    · show (2 * (x : ℝ) - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        ((1 - (1 : ℝ)) * ((x : ℝ) - μ) + (1 : ℝ) * (2 * (x : ℝ) - 1)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      congr 1
      ring
    · refine single_ne_zero' ?_
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      rcases hx with rfl | rfl
      · rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
        refine ne_of_lt ?_
        rcases lt_or_eq_of_le ht0 with ht | ht
        · nlinarith
        · rw [← ht]
          linarith
      · rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
        refine ne_of_gt ?_
        rcases lt_or_eq_of_le ht0 with ht | ht
        · nlinarith
        · rw [← ht]
          linarith
  unfold HA.pointMap
  rw [e1.2, ← hgen, e3.2, ← hhtp]
  exact congrArg (fun F => F.hom (cl R A 1 (gamma R))) hcomp

/-- The degree of the time coordinate. -/
theorem time_class (c : ℝ) (hc : c ≠ 0) (μ : unitInterval) (h0 : μ ≠ 0) (h1 : μ ≠ 1)
    (h : Set.MapsTo (ts c μ) {μ}ᶜ {0}ᶜ) :
    HA.pointMap R μ (0 : VFC.Rn 1) 1 (ts c μ) h (cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)) =
      ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
        R c • gen1 R := by
  set L : VFC.Rn 1 ≃L[ℝ] VFC.Rn 1 :=
    (LinearEquiv.smulOfUnit (Units.mk0 c hc)).toContinuousLinearEquiv with hL
  have hLx : ∀ x, L x = c • x := fun x => rfl
  have hLm : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn 1, VFC.Rn 1)) {0}ᶜ {0}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured (⟨L, L.continuous⟩ : C(VFC.Rn 1, VFC.Rn 1)) L.injective
      0 0 (map_zero L)
  have h1m : Set.MapsTo (ts 1 μ) {μ}ᶜ {0}ᶜ := by
    intro x hx
    refine single_ne_zero' ?_
    rw [one_mul]
    exact sub_ne_zero.2 (fun e => hx (Subtype.ext e))
  have e : ts c μ = (⟨L, L.continuous⟩ : C(VFC.Rn 1, VFC.Rn 1)).comp (ts 1 μ) := by
    refine ContinuousMap.ext fun x => ?_
    show (c * ((x : ℝ) - μ)) • _ = L ((1 * ((x : ℝ) - μ)) • _)
    rw [hLx, smul_smul, one_mul]
  rw [pointMap_congr R μ (0 : VFC.Rn 1) 1 e h (hLm.comp h1m),
    HA.Impl.LocalCross.pointMap_comp R μ (0 : VFC.Rn 1) 0 1 (ts 1 μ) ⟨L, L.continuous⟩ h1m hLm,
    interval_generator R μ h0 h1 h1m]
  unfold gen1
  rw [← relCast_orientationMap R 1 L hLm,
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.orientationMap_det,
    map_smul]
  have hdet : LinearMap.det (L : VFC.Rn 1 →ₗ[ℝ] VFC.Rn 1) = c := by
    have e' : (L : VFC.Rn 1 →ₗ[ℝ] VFC.Rn 1) = c • LinearMap.id := LinearMap.ext fun x => rfl
    rw [e', LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
  rw [hdet]

/-! ### Injectivity of the product with the generator -/

theorem cross_gen_injective (l : HA.RelativeShuffleLeibniz R) {X : Type} [TopologicalSpace X]
    [T2Space X] (x : X) (p : ℕ) (e : PartialHomeomorph X (EuclideanSpace ℝ (Fin p)))
    (hx : x ∈ e.source) :
    Function.Injective (fun a : HA.pointH R x p =>
      HA.pointCross R l x (0 : VFC.Rn 1) p 1 (a ⊗ₜ[R] gen1 R)) := by
  have bij := HA.Impl.LocalCross.pointCrossLocalIso R l x (0 : VFC.Rn 1) p 1 e
    (PartialHomeomorph.refl (VFC.Rn 1)) hx trivial
  let g := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (gen1 R)) (gen1_generates R)
  let φ : HA.pointH R (0 : VFC.Rn 1) 1 →ₗ[R] R := g.symm.toLinearMap
  have hφ : φ (gen1 R) = 1 := by
    have h : g 1 = gen1 R := one_smul R _
    show g.symm (gen1 R) = 1
    rw [← h, g.symm_apply_apply]
  have key : ∀ a : HA.pointH R x p,
      TensorProduct.rid R _ (TensorProduct.map (LinearMap.id) φ (a ⊗ₜ[R] gen1 R)) = a := by
    intro a
    rw [TensorProduct.map_tmul, hφ, TensorProduct.rid_tmul, one_smul]
    rfl
  intro a b hab
  have h := bij.1 hab
  calc a = TensorProduct.rid R _ (TensorProduct.map (LinearMap.id) φ (a ⊗ₜ[R] gen1 R)) :=
        (key a).symm
    _ = TensorProduct.rid R _ (TensorProduct.map (LinearMap.id) φ (b ⊗ₜ[R] gen1 R)) := by rw [h]
    _ = b := key b

/-! ### Reordering the three factors -/

/-- `((u, e), t) ↦ ((u, t), e)`. -/
def rho (A B C : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] :
    C((A × B) × C, (A × C) × B) :=
  ⟨fun z => ((z.1.1, z.2), z.1.2),
    ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
      (continuous_snd.comp continuous_fst)⟩

/-- Moving the time coordinate past the obstruction coordinates costs `(-1)^d`. -/
theorem cross_reorder (l : HA.RelativeShuffleLeibniz R) {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [T2Space A] [T2Space B] [T2Space C] (x : A) (y : B)
    (z : C) (n d : ℕ) (o : HA.pointH R x n) (w : HA.pointH R y d) (g : HA.pointH R z 1)
    (hρ : Set.MapsTo (rho A B C) {((x, y), z)}ᶜ {((x, z), y)}ᶜ) :
    HA.pointMap R ((x, y), z) ((x, z), y) (n + d + 1) (rho A B C) hρ
        (HA.pointCross R l (x, y) z (n + d) 1 (HA.pointCross R l x y n d (o ⊗ₜ[R] w) ⊗ₜ[R] g)) =
      (-1 : R) ^ d • rc R ((x, z), y) (Nat.add_right_comm n 1 d)
        (HA.pointCross R l (x, z) y (n + 1) d (HA.pointCross R l x z n 1 (o ⊗ₜ[R] g) ⊗ₜ[R] w)) := by
  let α₁ : C((A × B) × C, A × (B × C)) := ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.assocMap A B C
  let α₂ : C((A × C) × B, A × (C × B)) := ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.assocMap A C B
  let β : C(A × (B × C), A × (C × B)) :=
    ContinuousMap.prodMap (ContinuousMap.id A) (FA.CycleProduct.swapC B C)
  have hα₁ : Set.MapsTo α₁ {((x, y), z)}ᶜ {(x, (y, z))}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured α₁ (fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun w => w.2.1) h
      have h3 := congrArg (fun w => w.2.2) h
      exact Prod.ext (Prod.ext h1 h2) h3) _ _ rfl
  have hα₂ : Set.MapsTo α₂ {((x, z), y)}ᶜ {(x, (z, y))}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured α₂ (fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun w => w.2.1) h
      have h3 := congrArg (fun w => w.2.2) h
      exact Prod.ext (Prod.ext h1 h2) h3) _ _ rfl
  have hsw : Set.MapsTo (FA.CycleProduct.swapC B C) {(y, z)}ᶜ {(z, y)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured (FA.CycleProduct.swapC B C) Prod.swap_injective _ _ rfl
  have hidA : Set.MapsTo (ContinuousMap.id A) {x}ᶜ {x}ᶜ := Set.mapsTo_id _
  have hβ : Set.MapsTo β {(x, (y, z))}ᶜ {(x, (z, y))}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured β (fun a b h => by
      exact Prod.ext (Prod.ext_iff.1 h).1 (Prod.swap_injective (Prod.ext_iff.1 h).2)) _ _ rfl
  have hinj : Function.Injective (HA.pointMap R ((x, z), y) (x, (z, y)) (n + d + 1) α₂ hα₂) := by
    refine (HA.Impl.LocalCross.pointMap_bijective R α₂ ?_ ((x, z), y) (x, (z, y)) rfl (n + d + 1) hα₂).1
    exact (Homeomorph.prodAssoc A C B).isOpenEmbedding
  apply hinj
  have hcomp : β.comp α₁ = α₂.comp (rho A B C) := ContinuousMap.ext fun _ => rfl
  rw [← HA.Impl.LocalCross.pointMap_comp R ((x, y), z) ((x, z), y) (x, (z, y)) (n + d + 1) (rho A B C) α₂
      hρ hα₂, ← pointMap_congr R ((x, y), z) (x, (z, y)) (n + d + 1) hcomp (hβ.comp hα₁),
    HA.Impl.LocalCross.pointMap_comp R ((x, y), z) (x, (y, z)) (x, (z, y)) (n + d + 1) α₁ β hα₁ hβ]
  have a1 := HA.Impl.PointCrossAssoc.pointCross_assoc R l x y z n d 1 o w g α₁ (fun _ => rfl) hα₁
  have a1' : HA.pointMap R ((x, y), z) (x, (y, z)) (n + d + 1) α₁ hα₁
      (HA.pointCross R l (x, y) z (n + d) 1 (HA.pointCross R l x y n d (o ⊗ₜ[R] w) ⊗ₜ[R] g)) =
      rc R (x, (y, z)) (Nat.add_assoc n d 1).symm
        (HA.pointCross R l x (y, z) n (d + 1) (o ⊗ₜ[R] HA.pointCross R l y z d 1 (w ⊗ₜ[R] g))) := a1
  rw [a1', pointMap_rc]
  have hn := HA.Impl.LocalCross.pointCross_natural R l x (y, z) x (z, y) (ContinuousMap.id A)
    (FA.CycleProduct.swapC B C) hidA hsw hβ n (d + 1) o (HA.pointCross R l y z d 1 (w ⊗ₜ[R] g))
  rw [show HA.pointMap R (x, (y, z)) (x, (z, y)) (n + (d + 1)) β hβ
      (HA.pointCross R l x (y, z) n (d + 1) (o ⊗ₜ[R] HA.pointCross R l y z d 1 (w ⊗ₜ[R] g))) = _
    from hn, pointMap_idm, pointCross_swap R l y z d 1 w g hsw, mul_one, TensorProduct.tmul_smul,
    map_smul, cross_rc_right]
  refine Eq.trans ?_ (map_smul _ _ _).symm
  rw [pointMap_rc]
  have a2 := HA.Impl.PointCrossAssoc.pointCross_assoc R l x z y n 1 d o g w α₂ (fun _ => rfl) hα₂
  have a2' : HA.pointMap R ((x, z), y) (x, (z, y)) (n + 1 + d) α₂ hα₂
      (HA.pointCross R l (x, z) y (n + 1) d (HA.pointCross R l x z n 1 (o ⊗ₜ[R] g) ⊗ₜ[R] w)) =
      rc R (x, (z, y)) (Nat.add_assoc n 1 d).symm
        (HA.pointCross R l x (z, y) n (1 + d) (o ⊗ₜ[R] HA.pointCross R l z y 1 d (g ⊗ₜ[R] w))) := a2
  rw [a2']
  exact (map_smul _ _ _).trans (congrArg _ ((rc_rc R _ _ _ _).trans (rc_rc R _ _ _ _).symm))

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare
end
