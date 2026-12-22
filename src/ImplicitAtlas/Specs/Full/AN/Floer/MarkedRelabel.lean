import Mathlib
import ImplicitAtlas.Specs.Full.AN.NodalFamily
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedStableCurve

/-!
# Relabeling a family with two ordered ends

Pardon, Def. 10.3.1(ii),(iv) and Def. 10.3.2(v), p. 104. We isolate the
action needed to express equivariance of the relative perturbation.
The two end labels stay ordered while the intersection labels move.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.AN

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

/-- A smooth left action on the marked projection, holomorphic in the vertical
directions of the smooth locus. Universality is separate from this data. -/
structure MarkedRelabelAction (F : MarkedNodalFamily r Mbar C)
    (G : NodalGeometry F.family IM IC) where
  base : Equiv.Perm (Fin r) → Mbar → Mbar
  total : Equiv.Perm (Fin r) → C → C
  base_smooth : ∀ σ, ContMDiff IM IM ∞ (base σ)
  total_smooth : ∀ σ, ContMDiff IC IC ∞ (total σ)
  proj : ∀ σ c, F.proj (total σ c) = base σ (F.proj c)
  end0 : ∀ σ s, total σ (F.end0 s) = F.end0 (base σ s)
  end1 : ∀ σ s, total σ (F.end1 s) = F.end1 (base σ s)
  /-- In the new fibre, the point formerly marked with i has label σ i. -/
  extra : ∀ σ i s, total σ (F.extra i s) = F.extra (σ i) (base σ s)
  smoothLocus : ∀ σ c,
    c ∈ F.family.smoothLocus IM IC ↔ total σ c ∈ F.family.smoothLocus IM IC
  vertical : ∀ σ c (v : F.family.vertical IM IC c),
    mfderiv IC IC (total σ) c v.val ∈ F.family.vertical IM IC (total σ c)
  /-- The complex structure is only defined away from nodes. -/
  complex : ∀ σ c (h : c ∈ F.family.smoothLocus IM IC) (v : F.family.vertical IM IC c),
    mfderiv IC IC (total σ) c (G.j c h v).val =
      (G.j (total σ c) ((smoothLocus σ c).mp h)
        ⟨mfderiv IC IC (total σ) c v.val, vertical σ c v⟩).val
  mul_base : ∀ σ τ, base (σ * τ) = base σ ∘ base τ
  mul_total : ∀ σ τ, total (σ * τ) = total σ ∘ total τ
  one_base : base 1 = id
  one_total : total 1 = id

end ImplicitAtlas.Full.AN
