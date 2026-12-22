import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedRelabel

/-! AN01ELB: symmetric group relabeling action on marked nodal families (Pardon Def. 10.3.1 (ii),
(iv), 10.3.2 (v)). Acceptance target for the public interface of `MarkedRelabel.lean`. -/

open scoped Manifold ContDiff

noncomputable section

open ImplicitAtlas.Full.AN

section

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) : ContMDiff IM IM ∞ (A.base σ) :=
  A.base_smooth σ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) : ContMDiff IC IC ∞ (A.total σ) :=
  A.total_smooth σ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C) :
    F.proj (A.total σ c) = A.base σ (F.proj c) := A.proj σ c

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (s : Mbar) :
    A.total σ (F.end0 s) = F.end0 (A.base σ s) := A.end0 σ s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (s : Mbar) :
    A.total σ (F.end1 s) = F.end1 (A.base σ s) := A.end1 σ s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (i : Fin r) (s : Mbar) :
    A.total σ (F.extra i s) = F.extra (σ i) (A.base σ s) := A.extra σ i s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C) :
    c ∈ F.family.smoothLocus IM IC ↔ A.total σ c ∈ F.family.smoothLocus IM IC :=
  A.smoothLocus σ c

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C)
    (v : F.family.vertical IM IC c) :
    mfderiv IC IC (A.total σ) c v.val ∈ F.family.vertical IM IC (A.total σ c) :=
  A.vertical σ c v

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C)
    (h : c ∈ F.family.smoothLocus IM IC) (v : F.family.vertical IM IC c) :
    mfderiv IC IC (A.total σ) c (G.j c h v).val =
      (G.j (A.total σ c) ((A.smoothLocus σ c).mp h)
        ⟨mfderiv IC IC (A.total σ) c v.val, A.vertical σ c v⟩).val :=
  A.complex σ c h v

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ τ : Equiv.Perm (Fin r)) :
    A.base (σ * τ) = A.base σ ∘ A.base τ := A.mul_base σ τ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ τ : Equiv.Perm (Fin r)) :
    A.total (σ * τ) = A.total σ ∘ A.total τ := A.mul_total σ τ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) : A.base 1 = id := A.one_base

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) : A.total 1 = id := A.one_total

end
