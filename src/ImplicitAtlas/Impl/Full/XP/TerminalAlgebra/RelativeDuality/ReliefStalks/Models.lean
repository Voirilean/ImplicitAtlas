import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Boundary
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Support
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.T1Excision
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.HalfBoundary

/-!
# Chart transport of the local homology models

We transport the point local homology models of the Euclidean space and the half-space
to an arbitrary charted manifold `M` (without Hausdorffness), and then to a tame
boundary submanifold `N ⊆ ∂M`.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Full.XP.ReliefStalks

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.XP.LocalModels

variable {R : Type} [CommRing R]

/-! ## Transport to a chart -/

def chartTransport {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (e : PartialHomeomorph M (EuclideanHalfSpace n))
    {x : M} (hx : x ∈ e.source) (k : ℕ) :
    pointH R x k ≃ₗ[R] pointH R (e x) k := by
  haveI := t1Space_of_chartedSpace n M
  exact pointTransportT1 (R := R) (pointExcisionT1 R) e x hx k

/-! ## Local homology of `M` at interior points -/

lemma interior_pointH_iso {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {x : M} (hx : x ∈ interiorPoints n M) :
    Nonempty (pointH R x n ≅ ModuleCat.of R R) := by
  obtain ⟨e, he, hxsrc, hpos⟩ := hx
  let L := chartTransport (R := R) e hxsrc n
  obtain ⟨iso⟩ := LocalModels.halfspace_interior_iso R (e x) hpos
  exact ⟨(LocalModels.isoOfLinearEquiv R (pointH R x n) (pointH R (e x) n) L).trans iso⟩

lemma interior_pointH_vanish {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {x : M} (hx : x ∈ interiorPoints n M)
    (k : ℕ) (hk : k ≠ n) : Subsingleton ↥(pointH R x k) := by
  obtain ⟨e, he, hxsrc, hpos⟩ := hx
  let L := chartTransport (R := R) e hxsrc k
  have h := LocalModels.halfspace_interior_vanish R (e x) hpos k hk
  exact ⟨fun a b => L.injective (h.elim (L a) (L b))⟩

/-! ## Local homology of `M` at boundary points -/

lemma chart_coord_zero_of_not_interior {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (e : PartialHomeomorph M (EuclideanHalfSpace n))
    (he : e ∈ atlas (EuclideanHalfSpace n) M) {x : M} (hx : x ∈ e.source)
    (hxnot : x ∉ interiorPoints n M) : (e x).1 0 = 0 := by
  have hge : 0 ≤ (e x).1 0 := (e x).2
  have hne : ¬ 0 < (e x).1 0 := fun h => hxnot ⟨e, he, hx, h⟩
  exact le_antisymm (not_lt.mp hne) hge

lemma boundary_pointH_vanish {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {x : M} (hx : x ∉ interiorPoints n M) :
    ∀ k : ℕ, Subsingleton ↥(pointH R x k) := by
  intro k
  let e := chartAt (EuclideanHalfSpace n) x
  have he : e ∈ atlas (EuclideanHalfSpace n) M := chart_mem_atlas (EuclideanHalfSpace n) x
  have hxsrc : x ∈ e.source := mem_chart_source (EuclideanHalfSpace n) x
  have h0 := chart_coord_zero_of_not_interior e he hxsrc hx
  let L := chartTransport (R := R) e hxsrc k
  have h := halfspace_boundary_vanish_all (R := R) n (e x) h0 k
  exact ⟨fun a b => L.injective (h.allEq (L a) (L b))⟩

/-! ## The boundary model `{y₀ = 0}` -/

def bdrySet (n : ℕ) [NeZero n] : Set (EuclideanHalfSpace n) := {y | y.1 0 = 0}

lemma boundaryPoints_halfspace_eq' (n : ℕ) [NeZero n] :
    boundaryPoints n (EuclideanHalfSpace n) = bdrySet n := by
  ext y
  simp only [boundaryPoints, interiorPoints, Set.mem_compl_iff, Set.mem_setOf_eq, bdrySet]
  constructor
  · intro hy
    by_contra hne
    have hpos : 0 < y.1 0 := lt_of_le_of_ne y.2 (Ne.symm hne)
    apply hy
    refine ⟨PartialHomeomorph.refl (EuclideanHalfSpace n), ?_, ?_, ?_⟩
    · exact chartedSpaceSelf_atlas.mpr rfl
    · simp
    · simpa using hpos
  · intro hy hmem
    obtain ⟨e, he, -, hpos⟩ := hmem
    rw [chartedSpaceSelf_atlas.mp he] at hpos
    simp at hpos
    rw [hy] at hpos
    exact lt_irrefl _ hpos

lemma bdry_model_iso (n : ℕ) [NeZero n] (z : ↥(bdrySet n)) :
    Nonempty (pointH R z (n - 1) ≅ ModuleCat.of R R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have e : ↥(bdrySet (m+1)) ≃ₜ ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1))) :=
    Homeomorph.setCongr (boundaryPoints_halfspace_eq' (m+1)).symm
  let z' : ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1))) := e z
  obtain ⟨iso⟩ := LocalModels.boundary_point_iso R m z'
  have hL : pointH R z m ≃ₗ[R] pointH R z' m := pointHomeomorph R e z m
  have hdeg : m + 1 - 1 = m := by omega
  rw [hdeg]
  exact ⟨(LocalModels.isoOfLinearEquiv R (pointH R z m) (pointH R z' m) hL).trans iso⟩

lemma bdry_model_vanish (n : ℕ) [NeZero n] (z : ↥(bdrySet n)) (k : ℕ) (hk : k ≠ n - 1) :
    Subsingleton ↥(pointH R z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have e : ↥(bdrySet (m+1)) ≃ₜ ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1))) :=
    Homeomorph.setCongr (boundaryPoints_halfspace_eq' (m+1)).symm
  let z' : ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1))) := e z
  have hL : pointH R z k ≃ₗ[R] pointH R z' k := pointHomeomorph R e z k
  have hkm : k ≠ m := by
    intro h; apply hk; rw [h]; omega
  have h := LocalModels.boundary_point_vanish R m z' k hkm
  exact ⟨fun a b => hL.injective (h.allEq (hL a) (hL b))⟩

/-! ## The half-boundary model -/

def halfBdrySet (n : ℕ) [NeZero n] : Set (EuclideanHalfSpace n) :=
  {y | y.1 0 = 0 ∧ ∃ h : 1 < n, 0 ≤ y.1 ⟨1, h⟩}

/-- The half-boundary of `H^{m+1}` (with `m ≥ 1`) is the half-space `H^m`. -/
def halfBdryHomeomorph (m : ℕ) [NeZero m] :
    ↥(halfBdrySet (m+1)) ≃ₜ EuclideanHalfSpace m where
  toFun y :=
    ⟨LocalModels.eucOfFun (fun i : Fin m => y.1.1 i.succ), by
      have hy : y.1.1 0 = 0 ∧ ∃ h : 1 < m+1, 0 ≤ y.1.1 ⟨1, h⟩ := y.2
      obtain ⟨-, h, hle⟩ := hy
      show 0 ≤ (LocalModels.eucOfFun (fun i : Fin m => y.1.1 i.succ)) 0
      change 0 ≤ (fun i : Fin m => y.1.1 i.succ) 0
      have hfin : ((0 : Fin m).succ : Fin (m+1)) = ⟨1, h⟩ := Fin.ext rfl
      rw [hfin]
      exact hle⟩
  invFun z :=
    ⟨⟨LocalModels.eucOfFun (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i)), by
        show 0 ≤ (LocalModels.eucOfFun (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i))) (0 : Fin (m+1))
        change 0 ≤ (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i) : Fin (m+1) → ℝ) 0
        rw [Fin.cons_zero]⟩, by
      constructor
      · show (LocalModels.eucOfFun (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i))) (0 : Fin (m+1)) = 0
        change (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i) : Fin (m+1) → ℝ) 0 = 0
        rw [Fin.cons_zero]
      · have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        refine ⟨by omega, ?_⟩
        show 0 ≤ (LocalModels.eucOfFun (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i))) (⟨1, by omega⟩ : Fin (m+1))
        change 0 ≤ (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i) : Fin (m+1) → ℝ) (⟨1, by omega⟩ : Fin (m+1))
        rw [show (⟨1, by omega⟩ : Fin (m+1)) = (0 : Fin m).succ from Fin.ext rfl, Fin.cons_succ]
        exact z.2⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin (m+1) → ℝ)).injective
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (Fin.cons (0 : ℝ) (fun i : Fin m =>
        (LocalModels.eucOfFun (fun k : Fin m => y.1.1 k.succ)) i) : Fin (m+1) → ℝ) 0 = y.1.1 0
      rw [Fin.cons_zero]
      have hy : y.1.1 0 = 0 ∧ ∃ h : 1 < m+1, 0 ≤ y.1.1 ⟨1, h⟩ := y.2
      exact hy.1.symm
    · change (Fin.cons (0 : ℝ) (fun i : Fin m =>
        (LocalModels.eucOfFun (fun k : Fin m => y.1.1 k.succ)) i) : Fin (m+1) → ℝ) i.succ = y.1.1 i.succ
      rw [Fin.cons_succ]
      change (fun k : Fin m => y.1.1 k.succ) i = y.1.1 i.succ
      rfl
  right_inv z := by
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin m → ℝ)).injective
    funext i
    change (fun k : Fin m => (LocalModels.eucOfFun (Fin.cons (0 : ℝ) (fun j : Fin m => z.1 j))) k.succ) i = z.1 i
    change (LocalModels.eucOfFun (Fin.cons (0 : ℝ) (fun j : Fin m => z.1 j))) i.succ = z.1 i
    change (Fin.cons (0 : ℝ) (fun j : Fin m => z.1 j) : Fin (m+1) → ℝ) i.succ = z.1 i
    rw [Fin.cons_succ]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_pi
    intro i
    show Continuous fun y : ↥(halfBdrySet (m+1)) => y.1.1 i.succ
    exact (EuclideanSpace.proj i.succ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · show Continuous fun z : EuclideanHalfSpace m =>
        (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i) : Fin (m+1) → ℝ) 0
      simp only [Fin.cons_zero]
      exact continuous_const
    · show Continuous fun z : EuclideanHalfSpace m =>
        (Fin.cons (0 : ℝ) (fun i : Fin m => z.1 i) : Fin (m+1) → ℝ) i.succ
      simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-! ## Half-boundary model computations -/

lemma halfBdry_model_iso (m : ℕ) [NeZero m] (z : ↥(halfBdrySet (m+1)))
    (hz : 0 < (halfBdryHomeomorph m z).1 0) :
    Nonempty (pointH R z m ≅ ModuleCat.of R R) := by
  let e := halfBdryHomeomorph m
  have hL : pointH R z m ≃ₗ[R] pointH R (e z) m := pointHomeomorph R e z m
  obtain ⟨iso⟩ := LocalModels.halfspace_interior_iso R (e z) hz
  exact ⟨(LocalModels.isoOfLinearEquiv R (pointH R z m) (pointH R (e z) m) hL).trans iso⟩

lemma halfBdry_model_interior_vanish (m : ℕ) [NeZero m] (z : ↥(halfBdrySet (m+1)))
    (hz : 0 < (halfBdryHomeomorph m z).1 0) (k : ℕ) (hk : k ≠ m) :
    Subsingleton ↥(pointH R z k) := by
  let e := halfBdryHomeomorph m
  have hL : pointH R z k ≃ₗ[R] pointH R (e z) k := pointHomeomorph R e z k
  have h := LocalModels.halfspace_interior_vanish R (e z) hz k hk
  exact ⟨fun a b => hL.injective (h.allEq (hL a) (hL b))⟩

lemma halfBdry_model_boundary_vanish (m : ℕ) [NeZero m] (z : ↥(halfBdrySet (m+1)))
    (hz : (halfBdryHomeomorph m z).1 0 = 0) :
    ∀ k : ℕ, Subsingleton ↥(pointH R z k) := by
  intro k
  let e := halfBdryHomeomorph m
  have hL : pointH R z k ≃ₗ[R] pointH R (e z) k := pointHomeomorph R e z k
  have h := halfspace_boundary_vanish_all (R := R) m (e z) hz k
  exact ⟨fun a b => hL.injective (h.allEq (hL a) (hL b))⟩

/-! ## Transport of local homology of `N` along a tame chart -/

section TameTransport

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] {N : Set M}

def tame_local_transport (e : PartialHomeomorph M (EuclideanHalfSpace n)) (V : Set M)
    (hVopen : IsOpen V) (hVsub : V ⊆ e.source) {x : M} (hxV : x ∈ V)
    (S : Set (EuclideanHalfSpace n)) (hNV : ∀ z ∈ V, z ∈ N ↔ e z ∈ S)
    (hxN : x ∈ N) (k : ℕ) :
    pointH R (⟨x, hxN⟩ : ↥N) k ≃ₗ[R] pointH R (⟨e x, (hNV x hxV).mp hxN⟩ : ↥S) k := by
  haveI : T1Space M := t1Space_of_chartedSpace n M
  haveI : T1Space ↥N := Subtype.t1Space
  haveI : T1Space ↥S := Subtype.t1Space
  let U₁ : Set ↥N := {y | y.1 ∈ V}
  let U₂ : Set ↥S := {y | ∃ z ∈ V, e z = y.1}
  have hU₁open : IsOpen U₁ := hVopen.preimage continuous_subtype_val
  have hU₂open : IsOpen U₂ := by
    have himg : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVopen hVsub
    exact himg.preimage continuous_subtype_val
  let x₁ : ↥N := ⟨x, hxN⟩
  have hxU₁ : x₁ ∈ U₁ := hxV
  let zS : ↥S := ⟨e x, (hNV x hxV).mp hxN⟩
  have hzU₂ : zS ∈ U₂ := ⟨x, hxV, rfl⟩
  have hmem : ∀ w : ↥U₂, w.1.1 ∈ e.target := by
    intro w
    obtain ⟨z, hzV, hze⟩ := w.2
    rw [← hze]
    exact e.map_source (hVsub hzV)
  have hVmem : ∀ w : ↥U₂, e.symm w.1.1 ∈ V := by
    intro w
    obtain ⟨z, hzV, hze⟩ := w.2
    rw [← hze, e.left_inv (hVsub hzV)]
    exact hzV
  let hU : ↥U₁ ≃ₜ ↥U₂ :=
  { toFun := fun y =>
      ⟨⟨e y.1.1, (hNV y.1.1 y.2).mp y.1.2⟩, ⟨y.1.1, y.2, rfl⟩⟩
    invFun := fun w =>
      ⟨⟨e.symm w.1.1, (hNV (e.symm w.1.1) (hVmem w)).mpr (by
          rw [e.right_inv (hmem w)]
          exact w.1.2)⟩, hVmem w⟩
    left_inv := fun y => by
      apply Subtype.ext; apply Subtype.ext
      exact e.left_inv (hVsub y.2)
    right_inv := fun w => by
      apply Subtype.ext; apply Subtype.ext
      exact e.right_inv (hmem w)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun y => hVsub y.2)
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact e.symm.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun w => hmem w) }
  let i1 : pointH R x₁ k ≃ₗ[R] pointH R (⟨x₁, hxU₁⟩ : ↥U₁) k :=
    (LinearEquiv.ofBijective (pointInclusion R U₁ x₁ hxU₁ k)
      (pointExcisionT1 (R := R) ↥N U₁ hU₁open x₁ hxU₁ k)).symm
  let i2 : pointH R (⟨x₁, hxU₁⟩ : ↥U₁) k ≃ₗ[R] pointH R (hU ⟨x₁, hxU₁⟩) k :=
    pointHomeomorph R hU ⟨x₁, hxU₁⟩ k
  have hw : hU ⟨x₁, hxU₁⟩ = ⟨zS, hzU₂⟩ := Subtype.ext (Subtype.ext rfl)
  let i3 : pointH R (hU ⟨x₁, hxU₁⟩) k ≃ₗ[R] pointH R zS k := by
    rw [hw]
    exact LinearEquiv.ofBijective (pointInclusion R U₂ zS hzU₂ k)
      (pointExcisionT1 (R := R) ↥S U₂ hU₂open zS hzU₂ k)
  exact i1.trans (i2.trans i3)

end TameTransport

/-! ## Consistency of the atlas: interior points in every chart -/

lemma interiorPoints_iff_chart {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (e : PartialHomeomorph M (EuclideanHalfSpace n))
    (he : e ∈ atlas (EuclideanHalfSpace n) M) {x : M} (hx : x ∈ e.source) :
    x ∈ interiorPoints n M ↔ 0 < (e x).1 0 := by
  constructor
  · intro hxint
    by_contra hnot
    have hge : 0 ≤ (e x).1 0 := (e x).2
    have hzero : (e x).1 0 = 0 := le_antisymm (not_lt.mp hnot) hge
    obtain ⟨iso⟩ := interior_pointH_iso (R := ℤ) hxint
    have hvanish : Subsingleton ↥(pointH ℤ (e x) n) :=
      halfspace_boundary_vanish_all (R := ℤ) n (e x) hzero n
    let L := chartTransport (R := ℤ) e hx n
    have hxs : Subsingleton ↥(pointH ℤ x n) :=
      ⟨fun a b => L.injective (hvanish.allEq (L a) (L b))⟩
    have hZ : Subsingleton ↥(ModuleCat.of ℤ ℤ) :=
      ⟨fun a b => by
        have h := hxs.allEq ((ConcreteCategory.hom iso.inv) a) ((ConcreteCategory.hom iso.inv) b)
        have hEq := congrArg (ConcreteCategory.hom iso.hom) h
        have h1 : (ConcreteCategory.hom iso.hom) ((ConcreteCategory.hom iso.inv) a) = a :=
          Iso.inv_hom_id_apply iso a
        have h2 : (ConcreteCategory.hom iso.hom) ((ConcreteCategory.hom iso.inv) b) = b :=
          Iso.inv_hom_id_apply iso b
        exact h1.symm.trans (hEq.trans h2)⟩
    have h01 : (0 : ℤ) = 1 := hZ.allEq 0 1
    norm_num at h01
  · intro hpos
    exact ⟨e, he, hx, hpos⟩

lemma halfBdryHomeomorph_coord (m : ℕ) [NeZero m] (z : ↥(halfBdrySet (m+1))) :
    (halfBdryHomeomorph m z).1 0 = z.1.1 ((0 : Fin m).succ) := by
  rfl

lemma fin_succ_zero_eq_one (m : ℕ) [NeZero m] :
    ((0 : Fin m).succ : Fin (m+1)) = ⟨1, by have := NeZero.ne m; omega⟩ := Fin.ext rfl

/-! ## Classification of local models of `N` at its points -/

lemma exists_open_halfspace_neg (m : ℕ) [NeZero m] (h1lt : 1 < m+1)
    {U : Set (EuclideanHalfSpace (m+1))} (hU : IsOpen U)
    {q : EuclideanHalfSpace (m+1)} (hq : q ∈ U)
    (hq0 : q.1 0 = 0) (hq1 : q.1 ⟨1, h1lt⟩ = 0) :
    ∃ y ∈ U, y.1 0 = 0 ∧ y.1 ⟨1, h1lt⟩ < 0 := by
  have hUind := hU
  rw [show IsOpen U ↔ _ from isOpen_induced_iff
    (f := (Subtype.val : EuclideanHalfSpace (m+1) → EuclideanSpace ℝ (Fin (m+1))))] at hUind
  obtain ⟨O, hOopen, hOeq⟩ := hUind
  have hqO : q.1 ∈ O := by
    have : q ∈ (Subtype.val : EuclideanHalfSpace (m+1) → EuclideanSpace ℝ (Fin (m+1))) ⁻¹' O := by
      rw [hOeq]; exact hq
    exact this
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hOopen q.1 hqO
  let v : EuclideanSpace ℝ (Fin (m+1)) :=
    eucOfFun (Pi.single (⟨1, h1lt⟩ : Fin (m+1)) (1 : ℝ))
  have hne0 : (0 : Fin (m+1)) ≠ ⟨1, h1lt⟩ := by
    intro hh
    have hv := congrArg Fin.val hh
    simp at hv
  have hv0 : v 0 = 0 := by
    simp only [v, eucOfFun]
    exact Pi.single_eq_of_ne (f := fun _ : Fin (m+1) => ℝ) hne0 (1 : ℝ)
  have hv1 : v ⟨1, h1lt⟩ = 1 := by simp [v, eucOfFun]
  have hvnorm : ‖v‖ = 1 := by simp [v, eucOfFun]
  let yE : EuclideanSpace ℝ (Fin (m+1)) := q.1 - (ε / 2) • v
  have hyE0 : yE 0 = 0 := by
    change (q.1 - (ε / 2) • v) 0 = 0
    simp [hv0, hq0]
  have hyE1 : yE ⟨1, h1lt⟩ < 0 := by
    change (q.1 - (ε / 2) • v) ⟨1, h1lt⟩ < 0
    simp [hv1, hq1]
    linarith
  have hyH : 0 ≤ yE 0 := by rw [hyE0]
  let y : EuclideanHalfSpace (m+1) := ⟨yE, hyH⟩
  have hyball : yE ∈ Metric.ball q.1 ε := by
    rw [Metric.mem_ball]
    change dist yE q.1 < ε
    have hdist : dist yE q.1 = ε / 2 := by
      rw [dist_eq_norm]
      have hsub : yE - q.1 = (-(ε / 2)) • v := by
        change (q.1 - (ε / 2) • v) - q.1 = (-(ε / 2)) • v
        rw [sub_sub_cancel_left, neg_smul]
      rw [hsub, norm_smul]
      have habs : ‖-(ε / 2)‖ = ε / 2 := by
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      rw [habs, hvnorm, mul_one]
    rw [hdist]; linarith
  have hyU : y ∈ U := by
    have : y ∈ (Subtype.val : EuclideanHalfSpace (m+1) → EuclideanSpace ℝ (Fin (m+1))) ⁻¹' O :=
      hball hyball
    rwa [hOeq] at this
  exact ⟨y, hyU, hyE0, hyE1⟩

lemma halfBdry_relativeInterior_iff {m : ℕ} [NeZero m] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m+1)) M] {N : Set M}
    (e : PartialHomeomorph M (EuclideanHalfSpace (m+1)))
    (he : e ∈ atlas (EuclideanHalfSpace (m+1)) M)
    (V : Set M) (hVopen : IsOpen V) (hVsub : V ⊆ e.source) {x : M} (hxV : x ∈ V)
    (hNV : ∀ z ∈ V, z ∈ N ↔ e z ∈ halfBdrySet (m+1)) (hxN : x ∈ N)
    (h1lt : 1 < m+1) (hz0 : (e x).1 0 = 0) (hz1ge : 0 ≤ (e x).1 ⟨1, h1lt⟩) :
    x ∈ relativeInterior (m+1) M N ↔ 0 < (e x).1 ⟨1, h1lt⟩ := by
  constructor
  · intro hri
    obtain ⟨-, W, hWopen, hxW, hWN⟩ := hri
    by_contra hnot
    have hzero : (e x).1 ⟨1, h1lt⟩ = 0 := le_antisymm (not_lt.mp hnot) hz1ge
    set U : Set (EuclideanHalfSpace (m+1)) := e '' (V ∩ W) with hUdef
    have hUWopen : IsOpen (V ∩ W) := hVopen.inter hWopen
    have hUWsub : V ∩ W ⊆ e.source := fun y hy => hVsub hy.1
    have hUopen : IsOpen U := e.isOpen_image_of_subset_source hUWopen hUWsub
    have hzU : e x ∈ U := ⟨x, ⟨hxV, hxW⟩, rfl⟩
    obtain ⟨y, hyU, hy0, hy1⟩ := exists_open_halfspace_neg m h1lt hUopen hzU hz0 hzero
    obtain ⟨w, hwVW, hwe⟩ := hyU
    have hwV : w ∈ V := hwVW.1
    have hwW : w ∈ W := hwVW.2
    have hwN : w ∉ N := by
      intro hwN'
      have hmemS : e w ∈ halfBdrySet (m+1) := (hNV w hwV).mp hwN'
      obtain ⟨-, h', hle'⟩ := hmemS
      have hfin : (⟨1, h'⟩ : Fin (m+1)) = ⟨1, h1lt⟩ := Fin.ext rfl
      rw [hfin, hwe] at hle'
      exact absurd hle' (not_le.mpr hy1)
    have hwB : w ∈ boundaryPoints (m+1) M := by
      have hnotint : w ∉ interiorPoints (m+1) M := by
        intro hwint
        have hpos := (interiorPoints_iff_chart e he (hVsub hwV)).mp hwint
        rw [hwe] at hpos
        exact absurd hpos (not_lt.mpr (le_of_eq hy0))
      exact hnotint
    exact hwN (hWN ⟨hwW, hwB⟩)
  · intro hpos
    refine ⟨?_, V ∩ e ⁻¹' {y : EuclideanHalfSpace (m+1) | 0 < y.1 ⟨1, h1lt⟩},
      ?_, ?_, ?_⟩
    · exact hxN
    · have hcont : Continuous fun y : EuclideanHalfSpace (m+1) => y.1 ⟨1, h1lt⟩ :=
        (EuclideanSpace.proj (⟨1, h1lt⟩ : Fin (m+1))).continuous.comp continuous_subtype_val
      have hzero_cont : Continuous fun _ : EuclideanHalfSpace (m+1) => (0 : ℝ) := continuous_const
      exact (e.continuousOn.mono hVsub).isOpen_inter_preimage hVopen
        (isOpen_lt hzero_cont hcont)
    · exact ⟨hxV, by simpa using hpos⟩
    · intro z hz
      have hzV : z ∈ V := hz.1.1
      have hzpos : 0 < (e z).1 ⟨1, h1lt⟩ := by simpa using hz.1.2
      have hzb : z ∈ boundaryPoints (m+1) M := hz.2
      have hz0eq : (e z).1 0 = 0 := chart_coord_zero_of_not_interior e he (hVsub hzV) hzb
      have hzSe : e z ∈ halfBdrySet (m+1) := ⟨hz0eq, ⟨h1lt, le_of_lt hzpos⟩⟩
      exact (hNV z hzV).mpr hzSe

lemma N_local_models_bdry {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {N : Set M}
    (e : PartialHomeomorph M (EuclideanHalfSpace n))
    (he : e ∈ atlas (EuclideanHalfSpace n) M)
    (V : Set M) (hVopen : IsOpen V) (hVsub : V ⊆ e.source) {x : M} (hxV : x ∈ V)
    (hNV : ∀ z ∈ V, z ∈ N ↔ e z ∈ bdrySet n) (hxN : x ∈ N) :
    (x ∈ relativeInterior n M N →
      Nonempty (pointH R (⟨x, hxN⟩ : ↥N) (n - 1) ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n - 1 → Subsingleton ↥(pointH R (⟨x, hxN⟩ : ↥N) k)) ∧
    (x ∉ relativeInterior n M N → ∀ k : ℕ, Subsingleton ↥(pointH R (⟨x, hxN⟩ : ↥N) k)) := by
  have hri : x ∈ relativeInterior n M N := by
    refine ⟨hxN, V, hVopen, hxV, ?_⟩
    intro z hz
    have hznot : z ∉ interiorPoints n M := hz.2
    have h0 : (e z).1 0 = 0 := chart_coord_zero_of_not_interior e he (hVsub hz.1) hznot
    have hmem : e z ∈ bdrySet n := h0
    exact (hNV z hz.1).mpr (by simpa [bdrySet] using hmem)
  refine ⟨fun _ => ⟨?_, ?_⟩, fun hnot => absurd hri hnot⟩
  · let z : ↥(bdrySet n) := ⟨e x, (hNV x hxV).mp hxN⟩
    let L := tame_local_transport (R := R) e V hVopen hVsub hxV (bdrySet n) hNV hxN (n - 1)
    obtain ⟨iso⟩ := bdry_model_iso (R := R) n z
    exact ⟨(LocalModels.isoOfLinearEquiv R (pointH R (⟨x, hxN⟩ : ↥N) (n - 1)) (pointH R z (n - 1)) L).trans iso⟩
  · intro k hk
    let z : ↥(bdrySet n) := ⟨e x, (hNV x hxV).mp hxN⟩
    let L := tame_local_transport (R := R) e V hVopen hVsub hxV (bdrySet n) hNV hxN k
    have h := bdry_model_vanish (R := R) n z k hk
    exact ⟨fun a b => L.injective (h.allEq (L a) (L b))⟩

lemma N_local_models_half {m : ℕ} [NeZero m] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m+1)) M] {N : Set M}
    (e : PartialHomeomorph M (EuclideanHalfSpace (m+1)))
    (he : e ∈ atlas (EuclideanHalfSpace (m+1)) M)
    (V : Set M) (hVopen : IsOpen V) (hVsub : V ⊆ e.source) {x : M} (hxV : x ∈ V)
    (hNV : ∀ z ∈ V, z ∈ N ↔ e z ∈ halfBdrySet (m+1)) (hxN : x ∈ N)
    (h1lt : 1 < m+1) (hz0 : (e x).1 0 = 0) (hz1ge : 0 ≤ (e x).1 ⟨1, h1lt⟩) :
    (x ∈ relativeInterior (m+1) M N →
      Nonempty (pointH R (⟨x, hxN⟩ : ↥N) ((m+1) - 1) ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ (m+1) - 1 → Subsingleton ↥(pointH R (⟨x, hxN⟩ : ↥N) k)) ∧
    (x ∉ relativeInterior (m+1) M N →
      ∀ k : ℕ, Subsingleton ↥(pointH R (⟨x, hxN⟩ : ↥N) k)) := by
  let z : ↥(halfBdrySet (m+1)) := ⟨e x, (hNV x hxV).mp hxN⟩
  have hcoord' : (halfBdryHomeomorph m z).1 0 = z.1.1 ⟨1, h1lt⟩ := by
    rw [halfBdryHomeomorph_coord m z]
    congr 1
  have hcoord2 : z.1.1 ⟨1, h1lt⟩ = (e x).1 ⟨1, h1lt⟩ := rfl
  have hRI_iff : x ∈ relativeInterior (m+1) M N ↔ 0 < (halfBdryHomeomorph m z).1 0 := by
    rw [hcoord', hcoord2]
    exact halfBdry_relativeInterior_iff e he V hVopen hVsub hxV hNV hxN h1lt hz0 hz1ge
  refine ⟨fun hri => ⟨?_, ?_⟩, fun hnot => ?_⟩
  · have hpos : 0 < (halfBdryHomeomorph m z).1 0 := hRI_iff.mp hri
    let L := tame_local_transport (R := R) e V hVopen hVsub hxV (halfBdrySet (m+1)) hNV hxN m
    obtain ⟨iso⟩ := halfBdry_model_iso (R := R) m z hpos
    exact ⟨(LocalModels.isoOfLinearEquiv R (pointH R (⟨x, hxN⟩ : ↥N) m) (pointH R z m) L).trans iso⟩
  · intro k hk
    have hpos : 0 < (halfBdryHomeomorph m z).1 0 := hRI_iff.mp hri
    let L := tame_local_transport (R := R) e V hVopen hVsub hxV (halfBdrySet (m+1)) hNV hxN k
    have h := halfBdry_model_interior_vanish (R := R) m z hpos k hk
    exact ⟨fun a b => L.injective (h.allEq (L a) (L b))⟩
  · intro k
    have hnotpos : ¬ 0 < (halfBdryHomeomorph m z).1 0 := fun hp => hnot (hRI_iff.mpr hp)
    have hzero : (halfBdryHomeomorph m z).1 0 = 0 := by
      rw [hcoord'] at hnotpos ⊢
      exact le_antisymm (not_lt.mp hnotpos) hz1ge
    let L := tame_local_transport (R := R) e V hVopen hVsub hxV (halfBdrySet (m+1)) hNV hxN k
    have h := halfBdry_model_boundary_vanish (R := R) m z hzero k
    exact ⟨fun a b => L.injective (h.allEq (L a) (L b))⟩

lemma N_local_models {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {N : Set M}
    (hN : IsTameBoundarySubmanifold n M N) {x : M} (hxN : x ∈ N) :
    (x ∈ relativeInterior n M N →
      Nonempty (pointH R (⟨x, hxN⟩ : ↥N) (n - 1) ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n - 1 → Subsingleton ↥(pointH R (⟨x, hxN⟩ : ↥N) k)) ∧
    (x ∉ relativeInterior n M N → ∀ k : ℕ, Subsingleton ↥(pointH R (⟨x, hxN⟩ : ↥N) k)) := by
  obtain ⟨e, he, hxsrc, V, hVopen, hxV, hVsub, S, hS, hNV⟩ := hN.2.2 x
  have hS' : S = ∅ ∨ S = bdrySet n ∨ S = halfBdrySet n := by
    simpa [tameModels, bdrySet, halfBdrySet] using hS
  rcases hS' with hS0 | hS1 | hS2
  · exfalso
    rw [hS0] at hNV
    exact (hNV x hxV).mp hxN
  · rw [hS1] at hNV
    exact N_local_models_bdry e he V hVopen hVsub hxV hNV hxN
  · rw [hS2] at hNV
    have hzS : e x ∈ halfBdrySet n := (hNV x hxV).mp hxN
    obtain ⟨hz0, hz1ge⟩ := hzS
    obtain ⟨h1lt, hz1ge⟩ := hz1ge
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hm : 0 < m := by omega
    haveI : NeZero m := ⟨by omega⟩
    exact N_local_models_half e he V hVopen hVsub hxV hNV hxN h1lt hz0 hz1ge

end ImplicitAtlas.Full.XP.ReliefStalks
