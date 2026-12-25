import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Relative

/-!
# Point local homology of zero-dimensional Euclidean space

`EuclideanSpace ℝ (Fin 0)` is a single point, so its local homology is `R` in
degree `0` and vanishes in all positive degrees.  This supplies the boundary
model of the `1`-dimensional half-space.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section

namespace ImplicitAtlas.Full.XP.LocalModels

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- `EuclideanSpace ℝ (Fin 0)` is a singleton. -/
theorem subsingleton_euclidean_zero :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
  constructor
  intro a b
  apply (WithLp.equiv 2 (Fin 0 → ℝ)).injective
  funext i
  exact i.elim0

/-- The complement of the origin in `EuclideanSpace ℝ (Fin 0)` is empty. -/
theorem compl_zero_euclidean_zero :
    ({(0 : EuclideanSpace ℝ (Fin 0))}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
  haveI := subsingleton_euclidean_zero
  rw [Set.eq_empty_iff_forall_not_mem]
  intro y hy
  exact hy (Subsingleton.elim y 0)

/-- In dimension `0`, local homology at the origin is `R`. -/
theorem zero_dim_iso (R : Type) [CommRing R] :
    Nonempty (pointH R (0 : EuclideanSpace ℝ (Fin 0)) 0 ≅ ModuleCat.of R R) := by
  haveI := subsingleton_euclidean_zero
  let E := EuclideanSpace ℝ (Fin 0)
  let x : E := 0
  have hY : ({x}ᶜ : Set E) = ∅ := by
    rw [Set.eq_empty_iff_forall_not_mem]
    intro y hy
    exact hy (Subsingleton.elim y x)
  let s : singularChain R E 0 := single R (ContinuousMap.const (Pt 0) x) 1
  have hs : RelCyc R ({x}ᶜ : Set E) 0 s := trivial
  have hsurj : ∀ c : singularChain R E 0, RelCyc R ({x}ᶜ : Set E) 0 c →
      ∃ r : R, ∃ t : singularChain R E 1,
        ∃ a ∈ InSet R ({x}ᶜ : Set E) 0, c = r • s + bd R 0 t + a := by
    intro c _
    have hmemall : c ∈ InSet R (Set.univ : Set E) 0 :=
      (mem_InSet R c).mpr fun _ _ => Set.subset_univ _
    have hsall : s ∈ InSet R (Set.univ : Set E) 0 :=
      single_mem R _ (fun _ _ => Set.mem_univ _) 1
    have hcyc : c - aug R c • s ∈ InSet R (Set.univ : Set E) 0 :=
      sub_mem hmemall (Submodule.smul_mem _ _ hsall)
    have haug : aug R (c - aug R c • s) = 0 := by
      rw [map_sub, map_smul, aug_single, smul_eq_mul, mul_one, sub_self]
    obtain ⟨t, -, htbd⟩ :=
      acyclic_zero R (convex_univ.starConvex (Set.mem_univ x)) hcyc haug
    exact ⟨aug R c, t, 0, zero_mem _, by rw [htbd]; abel⟩
  have hinj : ∀ (r : R) (t : singularChain R E 1),
      ∀ a ∈ InSet R ({x}ᶜ : Set E) 0, r • s = bd R 0 t + a → r = 0 := by
    intro r t a ha h
    have ha0 : a = 0 := by
      rw [hY] at ha
      exact InSet_empty R ha
    rw [ha0, add_zero] at h
    have := congrArg (aug R) h
    rw [map_smul, aug_single, aug_bd, smul_eq_mul, mul_one] at this
    exact this
  obtain ⟨z, -, hbij⟩ := rel_generator R ({x}ᶜ : Set E) 0 s hs hsurj hinj
  exact iso_of_bijective_smul R
    ((singularPair R ({x}ᶜ : Set E)).homologyπ 0 z) hbij

/-- In dimension `0`, local homology vanishes in all positive degrees. -/
theorem zero_dim_vanish (R : Type) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    Subsingleton ↥(pointH R (0 : EuclideanSpace ℝ (Fin 0)) k) := by
  haveI := subsingleton_euclidean_zero
  let E := EuclideanSpace ℝ (Fin 0)
  have hY : ({(0 : E)}ᶜ : Set E) = ∅ := compl_zero_euclidean_zero
  cases k with
  | zero => omega
  | succ k' =>
    refine subsingleton_homology_succ R ({(0 : E)}ᶜ : Set E) k' ?_
    intro c hbd
    rw [hY] at hbd
    have hzero : bd R k' c = 0 := InSet_empty R hbd
    have hc : c ∈ InSet R (Set.univ : Set E) (k'+1) :=
      (mem_InSet R c).mpr fun _ _ => Set.subset_univ _
    obtain ⟨t, -, htbd⟩ :=
      acyclic_succ R (convex_univ.starConvex (Set.mem_univ (0 : E))) hc hzero
    exact ⟨t, 0, zero_mem _, by rw [htbd]; abel⟩

end ImplicitAtlas.Full.XP.LocalModels
end
