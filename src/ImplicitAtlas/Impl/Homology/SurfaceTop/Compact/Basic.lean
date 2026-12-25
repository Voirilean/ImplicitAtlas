import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import VirtualFundamentalClass.Impl.Homology.AbsoluteCycleComparison
import ImplicitAtlas.Impl.Homology.SurfaceTop.Orientation.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.RelativeGeometry.Basic

/-!
# The second homology of a compact connected surface

Hatcher, Theorem 3.26.  The complex orientation glues to a global cycle `z`.  Its class is
nonzero because `z` is a basis of the local homology at every point, and it spans because two
cycles which agree at one point of a connected surface agree at all points.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set CategoryTheory AlgebraicTopology

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

open VFC

namespace Compact

variable {X : Type} [TopologicalSpace X]

theorem off_univ_eq_zero (k : ℕ) (u : (CQ ↥((Set.univ : Set X)ᶜ)).X k) :
    onChains k (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥((Set.univ : Set X)ᶜ), X)) u = 0 := by
  have h : u = 0 := by
    change @Eq (C(DeltaQ k, ↥((Set.univ : Set X)ᶜ)) →₀ ℚ) u 0
    apply Finsupp.ext
    intro σ
    let τ : C(DeltaQ k, ↥((Set.univ : Set X)ᶜ)) := σ
    let v : DeltaQ k := ⟨fun i : Fin (k+1) => if i = 0 then 1 else 0, by
      change (∑ i : Fin (k+1), if i = 0 then (1 : NNReal) else 0) = 1
      simp⟩
    exact False.elim ((τ v).property (Set.mem_univ _))
  rw [h]
  unfold onChains
  exact map_zero _

/-- A chain with zero boundary is a relative cycle over every set. -/
theorem cycleOver_of_boundary_zero (A : Set X) (z : (CQ X).X 2) (hz : (CQ X).d 2 1 z = 0) :
    cycleOver A z := by
  intro k hk
  obtain rfl : k = 1 := by omega
  refine ⟨0, hz.trans ?_⟩
  unfold onChains
  exact (map_zero _).symm

theorem boundary_zero_of_cycleOver_univ (z : (CQ X).X 2) (hz : cycleOver Set.univ z) :
    (CQ X).d 2 1 z = 0 := by
  obtain ⟨u, hu⟩ := hz 1 rfl
  exact hu.trans (off_univ_eq_zero 1 u)

/-- Agreement over the whole space implies agreement at every point. -/
theorem sameOver_point_of_univ (z w : (CQ X).X 2) (h : sameOver Set.univ z w) (x : X) :
    sameOver {x} z w := by
  obtain ⟨b, u, hu⟩ := h
  rw [off_univ_eq_zero] at hu
  refine ⟨b, 0, ?_⟩
  have h0 : onChains 2 (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥({x}ᶜ : Set X), X)) 0 = 0 := by
    unfold onChains
    exact map_zero _
  rw [h0]
  exact hu

theorem represents_zero : represents (d := 2) (0 : (CQ X).X 2) 0 :=
  ⟨0, map_zero _, map_zero _⟩

theorem represents_smul (z : (CQ X).X 2) (c : HQ 2 X) (h : represents z c) (a : ℚ) :
    represents (a • z) (a • c) := by
  obtain ⟨b, hb, hc⟩ := h
  exact ⟨a • b, by rw [map_smul, hb], by rw [map_smul, hc]⟩

theorem represents_surjective (c : HQ 2 X) : ∃ z : (CQ X).X 2, represents z c := by
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((CQ X).homologyπ 2)).mp inferInstance c
  exact ⟨(CQ X).iCycles 2 a, a, rfl, ha⟩

end Compact

open Compact

/-- **The second rational homology of a compact connected Riemann surface is a line.** -/
theorem connected_compact_surface_H2 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
      IsCompact (Set.univ : Set M) →
        FiniteDimensional ℚ (VFC.HQ 2 M) ∧ Module.finrank ℚ (VFC.HQ 2 M) = 1 := by
  intro M _ _ _ _ _ _ hcpt
  obtain ⟨B⟩ := surface_oriented_germs M hcpt
  have hgeom := surface_relative_geometry M
  obtain ⟨z, hz, hzB, -⟩ := (hgeom.1 univ hcpt).2 B.value B.isSection
  have hacc := absolute_cycle_comparison (X := M) 2
  obtain ⟨c, hc⟩ := hacc.1 z hz
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have hzx : B.value x z := hzB x (mem_univ x)
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : sameOver Set.univ z 0 :=
      (hacc.2 z 0 c 0 hc represents_zero).2.2.mpr h0
    have h2 : sameOver {x} z 0 := sameOver_point_of_univ z 0 h1 x
    have h3 : cycleOver {x} (0 : (CQ M).X 2) :=
      cycleOver_of_boundary_zero _ _ (map_zero _)
    obtain ⟨a, -, huniq⟩ := B.basis x z hzx 0 h3
    have e1 := huniq 1 (by
      change sameOver {x} ((1 : ℚ) • z) 0
      rw [one_smul]
      exact h2)
    have e0 := huniq 0 (by
      change sameOver {x} ((0 : ℚ) • z) 0
      rw [zero_smul]
      exact (sameOver_equiv_rel (X := M) (q := 2) {x}).refl 0)
    exact one_ne_zero (e1.trans e0.symm)
  have hsurj : ∀ b : HQ 2 M, ∃ a : ℚ, a • c = b := by
    intro b
    obtain ⟨w, hw⟩ := represents_surjective b
    have hwc : cycleOver Set.univ w := (hacc.2 w w b b hw hw).1
    have hwd := boundary_zero_of_cycleOver_univ w hwc
    obtain ⟨a, ha, -⟩ := B.basis x z hzx w (cycleOver_of_boundary_zero _ _ hwd)
    have haz : cycleOver Set.univ (a • z) := by
      refine cycleOver_of_boundary_zero _ _ ?_
      rw [map_smul, boundary_zero_of_cycleOver_univ z hz, smul_zero]
    have hall : ∀ y : M, sameOver {y} (a • z) w :=
      hgeom.2 inferInstance (a • z) w haz hwc x ha
    have hF : germSection (Set.univ : Set M)
        (fun (y : M) (v : (CQ M).X 2) => sameOver {y} w v) := by
      refine ⟨fun y _ p q hp => ?_, fun y _ => ?_⟩
      · have e := sameOver_equiv_rel (X := M) (q := 2) {y}
        exact ⟨fun hq => e.trans (e.symm hp) hq, fun hpq => e.trans hp hpq⟩
      · exact ⟨univ, w, isOpen_univ, mem_univ _, hwc,
          fun y' _ _ => (sameOver_equiv_rel (X := M) (q := 2) {y'}).refl w⟩
    obtain ⟨z₀, -, -, huniq⟩ := (hgeom.1 univ hcpt).2 _ hF
    have e := sameOver_equiv_rel (X := M) (q := 2) (Set.univ : Set M)
    have h1 : sameOver Set.univ z₀ w :=
      huniq w hwc (fun y _ => (sameOver_equiv_rel (X := M) (q := 2) {y}).refl w)
    have h2 : sameOver Set.univ z₀ (a • z) :=
      huniq (a • z) haz (fun y _ => (sameOver_equiv_rel (X := M) (q := 2) {y}).symm (hall y))
    have h3 : sameOver Set.univ w (a • z) := e.trans (e.symm h1) h2
    exact ⟨a, ((hacc.2 w (a • z) b (a • c) hw (represents_smul z c hc a)).2.2.mp h3).symm⟩
  have hbij : Function.Bijective (LinearMap.toSpanSingleton ℚ (HQ 2 M) c) := by
    refine ⟨?_, hsurj⟩
    intro a a' h
    have h' : (a - a') • c = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hc0)
  let e := LinearEquiv.ofBijective _ hbij
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_self]

end ImplicitAtlas.Impl.Homology.SurfaceTop
