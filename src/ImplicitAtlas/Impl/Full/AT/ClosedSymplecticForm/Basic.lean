import ImplicitAtlas.Specs.Full.AT.ClosedSymplecticForm

/-!
# Unfolding lemmas for the chartwise symplectic data of AT01

Pure `rfl`-level accessors for `LocalTwoForm`, `formClosedAt` and `symplecticInCharts`
(Pardon §9.1, §10.1), plus the skew-symmetry that `GW.symplecticFiber` forces on a bilinear
form. The conversion and compatibility statements of the Specs file are left as `Prop`s for
proof cards.
-/

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

section Closed

variable (sympForm : LocalTwoForm E M) (p : M) (y : E)

theorem formClosedAt_iff :
    formClosedAt E sympForm p y ↔ ∀ u v w : E,
      fderiv ℝ (fun z => sympForm p z v w) y u + fderiv ℝ (fun z => sympForm p z w u) y v +
        fderiv ℝ (fun z => sympForm p z u v) y w = 0 :=
  Iff.rfl

theorem formClosedAt.mk (h : ∀ u v w : E,
    fderiv ℝ (fun z => sympForm p z v w) y u + fderiv ℝ (fun z => sympForm p z w u) y v +
      fderiv ℝ (fun z => sympForm p z u v) y w = 0) :
    formClosedAt E sympForm p y :=
  h

theorem formClosedAt.cyclic (h : formClosedAt E sympForm p y) (u v w : E) :
    fderiv ℝ (fun z => sympForm p z v w) y u + fderiv ℝ (fun z => sympForm p z w u) y v +
      fderiv ℝ (fun z => sympForm p z u v) y w = 0 :=
  h u v w

end Closed

section InCharts

variable (sympForm : LocalTwoForm E M)

theorem symplecticInCharts_iff :
    symplecticInCharts E sympForm ↔
    (∀ p : M, ∀ y ∈ (chartAt E p).target,
      ImplicitAtlas.Full.GW.symplecticFiber (sympForm p y) ∧
      (∀ u v : E, ContDiffAt ℝ ∞ (fun z => sympForm p z u v) y) ∧ formClosedAt E sympForm p y) ∧
    ∀ p q x : M, x ∈ (chartAt E p).source → x ∈ (chartAt E q).source →
      ∀ u v : E,
        let D := fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)
        sympForm p (chartAt E p x) u v = sympForm q (chartAt E q x) (D u) (D v) :=
  Iff.rfl

theorem symplecticInCharts.mk' (fiber : ∀ p : M, ∀ y ∈ (chartAt E p).target,
      ImplicitAtlas.Full.GW.symplecticFiber (sympForm p y) ∧
      (∀ u v : E, ContDiffAt ℝ ∞ (fun z => sympForm p z u v) y) ∧ formClosedAt E sympForm p y)
    (glue : ∀ p q x : M, x ∈ (chartAt E p).source → x ∈ (chartAt E q).source →
      ∀ u v : E,
        let D := fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)
        sympForm p (chartAt E p x) u v = sympForm q (chartAt E q x) (D u) (D v)) :
    symplecticInCharts E sympForm :=
  ⟨fiber, glue⟩

theorem symplecticInCharts.fiber (h : symplecticInCharts E sympForm) (p : M)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    ImplicitAtlas.Full.GW.symplecticFiber (sympForm p y) :=
  (h.1 p y hy).1

theorem symplecticInCharts.smooth (h : symplecticInCharts E sympForm) (p : M)
    {y : E} (hy : y ∈ (chartAt E p).target) (u v : E) :
    ContDiffAt ℝ ∞ (fun z => sympForm p z u v) y :=
  (h.1 p y hy).2.1 u v

theorem symplecticInCharts.closed (h : symplecticInCharts E sympForm) (p : M)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    formClosedAt E sympForm p y :=
  (h.1 p y hy).2.2

/-- Gluing law on overlaps, with the transition differential `D` bound by `let` exactly as in
`symplecticInCharts`. -/
theorem symplecticInCharts.glue (h : symplecticInCharts E sympForm) (p q x : M)
    (hxp : x ∈ (chartAt E p).source) (hxq : x ∈ (chartAt E q).source) (u v : E) :
    let D := fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)
    sympForm p (chartAt E p x) u v = sympForm q (chartAt E q x) (D u) (D v) :=
  h.2 p q x hxp hxq u v

/-- The gluing law with the transition differential spelled out. -/
theorem symplecticInCharts.glue' (h : symplecticInCharts E sympForm) (p q x : M)
    (hxp : x ∈ (chartAt E p).source) (hxq : x ∈ (chartAt E q).source) (u v : E) :
    sympForm p (chartAt E p x) u v =
      sympForm q (chartAt E q x)
        ((fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)) u)
        ((fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)) v) :=
  h.2 p q x hxp hxq u v

end InCharts

section Fiber

variable {V : Type} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- A bilinear form with `GW.symplecticFiber` is alternating, hence skew-symmetric. -/
theorem symplecticFiber_skew (h : ImplicitAtlas.Full.GW.symplecticFiber B) (u v : V) :
    B u v = -B v u := by
  have h2 := h.1 (u + v)
  simp only [map_add, LinearMap.add_apply, h.1] at h2
  linarith

theorem symplecticFiber_nondegenerate (h : ImplicitAtlas.Full.GW.symplecticFiber B) (v : V)
    (hv : ∀ w : V, B v w = 0) : v = 0 :=
  h.2 v hv

end Fiber

end ImplicitAtlas.Full.AT
end
