import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Transport
import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic

/-!
# Local models in the half-space

* At an interior point of `EuclideanHalfSpace n`, excision and the chart model
  identify the local homology with that of `ℝ^n`.
* At a boundary point, the straight-line contraction to an interior point is a
  homotopy of punctured maps which contracts everything into the punctured set,
  so the top local homology group vanishes.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section

namespace ImplicitAtlas.Full.XP.LocalModels

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.Impl.PointHomotopy

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- `pointMap` of the identity is the identity on point local homology. -/
theorem pointMap_id_apply (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (x : X) (n : ℕ) (hf : Set.MapsTo (ContinuousMap.id X) {x}ᶜ {x}ᶜ)
    (a : pointH R x n) :
    pointMap R x x n (ContinuousMap.id X) hf a = a := by
  unfold pointMap
  have hpair : pairMap R ({x}ᶜ : Set X) ({x}ᶜ : Set X) (ContinuousMap.id X) hf = 𝟙 _ :=
    pairMap_id R {x}ᶜ hf
  rw [hpair, HomologicalComplex.homologyMap_id]
  rfl

/-- The point map of a constant map with value different from the puncture is zero. -/
theorem pointMap_const_apply_eq_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (x c : X) (hc : c ≠ x) (n : ℕ)
    (hmaps : Set.MapsTo (ContinuousMap.const X c) {x}ᶜ {x}ᶜ) (a : pointH R x n) :
    pointMap R x x n (ContinuousMap.const X c) hmaps a = 0 := by
  have hchain : pairMap R ({x}ᶜ : Set X) ({x}ᶜ : Set X) (ContinuousMap.const X c) hmaps = 0 := by
    rw [← cancel_epi (singularPairProj R ({x}ᶜ : Set X)), pairMap_proj, comp_zero]
    refine HomologicalComplex.Hom.ext (funext fun m => ?_)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro d
    change ((singularPairProj R ({x}ᶜ : Set X)).f m).hom'
      (push R m (ContinuousMap.const X c) d) = 0
    refine chain_induction R m (P := fun d => ((singularPairProj R ({x}ᶜ : Set X)).f m).hom'
      (push R m (ContinuousMap.const X c) d) = 0) ?_ ?_ ?_ d
    · simp only [map_zero]
    · intro y z hy hz
      rw [map_add, map_add, hy, hz, add_zero]
    · intro σ a
      rw [push_single]
      have hcomp : (ContinuousMap.const X c).comp σ = ContinuousMap.const (Pt m) c := by
        ext u
        rfl
      rw [hcomp]
      have hmem : single R (ContinuousMap.const (Pt m) c) a ∈ supp R ({x}ᶜ : Set X) m :=
        single_mem_supp R (by rintro y ⟨u, rfl⟩; exact hc) a
      exact (proj_eq_zero R ({x}ᶜ : Set X) m
        (single R (ContinuousMap.const (Pt m) c) a)).mpr hmem
  unfold pointMap
  rw [hchain]
  simp

/-- The canonical identification of `Fin n → ℝ` with `EuclideanSpace ℝ (Fin n)`. -/
def eucOfFun {n : ℕ} (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm f

/-- An explicit point in the open half-space: all coordinates equal to `1`. -/
def halfspaceBase (n : ℕ) [NeZero n] : EuclideanHalfSpace n :=
  ⟨eucOfFun (fun _ : Fin n => (1 : ℝ)), by
    show (0 : ℝ) ≤ eucOfFun (fun _ : Fin n => (1 : ℝ)) 0
    change (0 : ℝ) ≤ (1 : ℝ)
    norm_num⟩

theorem halfspaceBase_coord (n : ℕ) [NeZero n] : (halfspaceBase n).1 0 = 1 := rfl

/-- Interior points of the half-space have the same local homology as in `ℝ^n`. -/
def halfspace_interior_equiv (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanHalfSpace n) (hx : 0 < x.1 0) (k : ℕ) :
    pointH R x k ≃ₗ[R] pointH R x.1 k := by
  haveI : T2Space (EuclideanHalfSpace n) :=
    show T2Space {y : EuclideanSpace ℝ (Fin n) // 0 ≤ y 0} from inferInstance
  let U : Set (EuclideanHalfSpace n) := {y | 0 < y.1 0}
  have hUo : IsOpen U := by
    have hcont : Continuous fun y : EuclideanHalfSpace n => y.1 0 :=
      (EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_subtype_val
    exact isOpen_lt continuous_const hcont
  have hxU : x ∈ U := hx
  let U' : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y 0}
  have hU'o : IsOpen U' := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  have hxU' : x.1 ∈ U' := hx
  let e : ↥U ≃ₜ ↥U' :=
  { toFun := fun y => ⟨y.1.1, y.2⟩
    invFun := fun z => ⟨⟨z.1, le_of_lt z.2⟩, z.2⟩
    left_inv := fun y => rfl
    right_inv := fun z => rfl
    continuous_toFun :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    continuous_invFun :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have he : e ⟨x, hxU⟩ = ⟨x.1, hxU'⟩ := rfl
  let i1 : pointH R (⟨x, hxU⟩ : ↥U) k ≃ₗ[R] pointH R x k :=
    LinearEquiv.ofBijective (pointInclusion R U x hxU k)
      (pointExcision R (EuclideanHalfSpace n) U hUo x hxU k)
  let i2 : pointH R (⟨x, hxU⟩ : ↥U) k ≃ₗ[R] pointH R (⟨x.1, hxU'⟩ : ↥U') k := by
    have h := pointHomeomorph R e ⟨x, hxU⟩ k
    rwa [he] at h
  let i3 : pointH R (⟨x.1, hxU'⟩ : ↥U') k ≃ₗ[R] pointH R x.1 k :=
    LinearEquiv.ofBijective (pointInclusion R U' x.1 hxU' k)
      (pointExcision R (EuclideanSpace ℝ (Fin n)) U' hU'o x.1 hxU' k)
  exact i1.symm.trans (i2.trans i3)

theorem halfspace_interior_iso (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanHalfSpace n) (hx : 0 < x.1 0) :
    Nonempty (pointH R x n ≅ ModuleCat.of R R) := by
  obtain ⟨iso1⟩ := euclidean_point_iso R x.1
  have hL := halfspace_interior_equiv R x hx n
  exact ⟨(isoOfLinearEquiv R (pointH R x n) (pointH R x.1 n) hL).trans iso1⟩

theorem halfspace_interior_vanish (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanHalfSpace n) (hx : 0 < x.1 0) (k : ℕ) (hk : k ≠ n) :
    Subsingleton ↥(pointH R x k) := by
  have h0 := euclidean_point_vanish R x.1 k hk
  have hL := halfspace_interior_equiv R x hx k
  exact ⟨fun a b => hL.injective (Subsingleton.elim (hL a) (hL b))⟩

/-- At a boundary point, the straight line homotopy from the identity to a
constant map at an interior point keeps the puncture, and the constant map is
zero on local homology. -/
theorem halfspace_boundary_vanish (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanHalfSpace n) (hx0 : x.1 0 = 0) :
    Subsingleton ↥(pointH R x n) := by
  let c := halfspaceBase n
  have hc_coord : c.1 0 = 1 := halfspaceBase_coord n
  have hc_pos : 0 < c.1 0 := by rw [hc_coord]; norm_num
  have hcne : c ≠ x := by
    intro h
    have hval : c.1 0 = x.1 0 := congrArg (fun w : EuclideanHalfSpace n => w.1 0) h
    rw [hc_coord, hx0] at hval
    exact one_ne_zero hval
  let H : C(EuclideanHalfSpace n × unitInterval, EuclideanHalfSpace n) :=
    ⟨fun zt => ⟨(1 - (zt.2 : ℝ)) • zt.1.1 +
        (zt.2 : ℝ) • c.1, by
      change 0 ≤ ((1 - (zt.2 : ℝ)) • zt.1.1 +
        (zt.2 : ℝ) • c.1) 0
      rw [show ((1 - (zt.2 : ℝ)) • zt.1.1 +
        (zt.2 : ℝ) • c.1) 0 =
          (1 - (zt.2 : ℝ)) * zt.1.1 0 + (zt.2 : ℝ) * c.1 0 from rfl]
      have ht0 : 0 ≤ (zt.2 : ℝ) := (Set.mem_Icc.mp (show (zt.2 : ℝ) ∈ Set.Icc (0:ℝ) 1 from zt.2.2)).1
      have ht1 : (zt.2 : ℝ) ≤ 1 := (Set.mem_Icc.mp (show (zt.2 : ℝ) ∈ Set.Icc (0:ℝ) 1 from zt.2.2)).2
      have hz0 : 0 ≤ zt.1.1 0 := zt.1.2
      exact add_nonneg (mul_nonneg (by linarith) hz0) (mul_nonneg ht0 c.2)⟩,
      by
        refine Continuous.subtype_mk ?_ _
        have ht : Continuous fun zt : EuclideanHalfSpace n × unitInterval => (zt.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        have hz : Continuous fun zt : EuclideanHalfSpace n × unitInterval =>
            zt.1.1 :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub ht).smul hz).add (ht.smul continuous_const)⟩
  have hf0 : ∀ z : EuclideanHalfSpace n, z = H (z, 0) := by
    intro z
    apply EuclideanHalfSpace.ext
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    funext i
    show z.1 i =
      ((1 - ((0 : unitInterval) : ℝ)) • z.1 +
        ((0 : unitInterval) : ℝ) • c.1) i
    simp
  have hg1 : ∀ z : EuclideanHalfSpace n, c = H (z, 1) := by
    intro z
    apply EuclideanHalfSpace.ext
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    funext i
    show c.1 i =
      ((1 - ((1 : unitInterval) : ℝ)) • z.1 +
        ((1 : unitInterval) : ℝ) • c.1) i
    simp
  have hH : ∀ z t, z ≠ x → H (z, t) ≠ x := by
    intro z t hz hEq
    have hcoord : ((1 - (t : ℝ)) • z.1 +
        (t : ℝ) • c.1) 0 = 0 := by
      have := congrArg (fun w : EuclideanHalfSpace n => w.1 0) hEq
      simpa [hx0] using this
    rw [show ((1 - (t : ℝ)) • z.1 +
        (t : ℝ) • c.1) 0 =
          (1 - (t : ℝ)) * z.1 0 + (t : ℝ) * c.1 0 from rfl] at hcoord
    have ht0 : 0 ≤ (t : ℝ) := (Set.mem_Icc.mp (show (t : ℝ) ∈ Set.Icc (0:ℝ) 1 from t.2)).1
    have ht1 : (t : ℝ) ≤ 1 := (Set.mem_Icc.mp (show (t : ℝ) ∈ Set.Icc (0:ℝ) 1 from t.2)).2
    have hz0 : 0 ≤ z.1 0 := z.2
    have ht_eq0 : (t : ℝ) = 0 := by
      by_contra hne
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm hne)
      have hlt : (1 : ℝ) - (t : ℝ) ≥ 0 := by linarith
      have h1 : 0 ≤ (1 - (t : ℝ)) * z.1 0 := mul_nonneg hlt hz0
      have h2 : 0 < (t : ℝ) * c.1 0 := mul_pos htpos hc_pos
      linarith
    have htZ : t = (0 : unitInterval) := Subtype.ext ht_eq0
    have hzEq : z = x := (hf0 z).trans (by rwa [htZ] at hEq)
    exact hz hzEq
  have hmaps_id : Set.MapsTo (ContinuousMap.id (EuclideanHalfSpace n)) {x}ᶜ {x}ᶜ :=
    fun z hz => hz
  have hmaps_c : Set.MapsTo (ContinuousMap.const (EuclideanHalfSpace n) c) {x}ᶜ {x}ᶜ :=
    fun z _ => hcne
  have hmain := pointMap_eq_of_homotopy R x x n H
    (ContinuousMap.id (EuclideanHalfSpace n)) (ContinuousMap.const (EuclideanHalfSpace n) c)
    hf0 hg1 hH hmaps_id hmaps_c
  have hzero : ∀ a : pointH R x n, a = 0 := by
    intro a
    calc a = pointMap R x x n (ContinuousMap.id (EuclideanHalfSpace n)) hmaps_id a :=
          (pointMap_id_apply R x n hmaps_id a).symm
      _ = pointMap R x x n (ContinuousMap.const (EuclideanHalfSpace n) c) hmaps_c a := by
          rw [hmain]
      _ = 0 := pointMap_const_apply_eq_zero R x c hcne n hmaps_c a
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end ImplicitAtlas.Full.XP.LocalModels
end
