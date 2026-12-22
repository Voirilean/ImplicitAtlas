import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Vertical

noncomputable section
open scoped Manifold ContDiff ENNReal
namespace ImplicitAtlas.Full.GW
open DM Filter Topology
set_option maxHeartbeats 1200000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

namespace Vertical

/-- Compact cores on the normalization and target coordinates. -/
structure Cover (a : ThickenedMap J β α) where
  count : ℕ
  dim : ℕ
  frame : V ≃L[ℝ] (Fin dim → ℝ)
  coord : Fin count → PartialHomeomorph a.domain.curve.N EL.PlaneCoord
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ (coord i) (coord i).source
  inv : ∀ i, ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ (coord i).symm (coord i).target
  core : Fin count → Set EL.PlaneCoord
  isOpen : ∀ i, IsOpen (core i)
  compact : ∀ i, EL.IsChartRelCompact (core i) (coord i).target
  covers : ∀ z, ∃ i, z ∈ (coord i).source ∧ coord i z ∈ core i
  center : Fin count → X
  fits : ∀ i y, y ∈ closure (core i) →
    a.u (a.domain.curve.ν ((coord i).symm y)) ∈ (chartAt V (center i)).source

variable {a : ThickenedMap J β α}

/-- For the source we evaluate on C itself, imposing matching before completing. -/
abbrev Directions (a : ThickenedMap J β α) :=
  ∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)

def Cover.components (H : Cover a)
    (s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (i : Fin H.count) (j : Fin H.dim) (y : EL.PlaneCoord) : ℝ :=
  let z := (H.coord i).symm y
  H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
    (a.u (a.domain.curve.ν z)) (s z)) j

def Cover.source (H : Cover a) (v : Directions a) :=
  H.components (fun z => v (a.domain.curve.ν z))

/-- Evaluate an anti-linear form on the two coordinate vectors of each disc. -/
def Cover.target (H : Cover a) (η : NormalizedSections J a.domain a.u)
    (l : Fin 2) (i : Fin H.count) (j : Fin H.dim) (y : EL.PlaneCoord) : ℝ :=
  H.components (fun z => η z (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y
    (EL.planeDir l))) i j y

def Cover.sobolev (H : Cover a) (k : ℕ) (p : ℝ)
    (f : Fin H.count → Fin H.dim → EL.PlaneCoord → ℝ) : Prop :=
  ∀ i j, EL.IsChartSobolev (H.core i) k (ENNReal.ofReal p) (f i j) ∧
    ContinuousOn (f i j) (H.core i)

def Cover.norm (H : Cover a) (k : ℕ) (p : ℝ)
    (f : Fin H.count → Fin H.dim → EL.PlaneCoord → ℝ) : ℝ :=
  ∑ i, ∑ j, EL.chartSobolevNorm (H.core i) k (ENNReal.ofReal p) (f i j)

def Form (a : ThickenedMap J β α) (η : NormalizedSections J a.domain a.u) : Prop :=
  ∀ z, (∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
    η z = ⇑L) ∧ ∀ v, η z (a.domain.curve.surface.j z v) =
      -J.ac.endo (a.u (a.domain.curve.ν z)) (η z v)

/-- W^{k,p} and W^{k-1,p} as actual sections with the EL weak-jet norms.
Both have continuous representatives at the order used here. -/
structure Model (a : ThickenedMap J β α) (k : ℕ) (p : ℝ) where
  order : EL.evaluationOrder k 1 p
  H : Cover a
  U : Type
  [un : NormedAddCommGroup U]
  [us : NormedSpace ℝ U]
  [uc : CompleteSpace U]
  E : Type
  [en : NormedAddCommGroup E]
  [es : NormedSpace ℝ E]
  [ef : FiniteDimensional ℝ E]
  coeff : E ≃ₗ[ℝ] Coeff α
  Y : Type
  [yn : NormedAddCommGroup Y]
  [ys : NormedSpace ℝ Y]
  [yc : CompleteSpace Y]
  ξ : U →ₗ[ℝ] Directions a
  η : Y →ₗ[ℝ] NormalizedSections J a.domain a.u
  source : ∀ s, s ∈ Set.range ξ ↔ H.sobolev k p (H.source s)
  target : ∀ s, s ∈ Set.range η ↔ Form a s ∧ ∀ l, H.sobolev (k-1) p (H.target s l)
  snorm : ∀ v, ‖v‖ = H.norm k p (H.source (ξ v))
  tnorm : ∀ w, ‖w‖ = ∑ l, H.norm (k-1) p (H.target (η w) l)

attribute [instance] Model.un Model.us Model.uc Model.en Model.es Model.ef Model.yn Model.ys Model.yc

variable {k : ℕ} {p : ℝ} (M : Model a k p)

/-- Local additions are only used along the zero section. -/
structure Coordinates (M : Model a k p) where
  exp : ∀ x : X, TangentSpace 𝓘(ℝ, V) x → X
  based : ∀ x, exp x 0 = x
  smooth : letI := J.ac.manifold
           ∀ x, ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
    (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) ⟨x,0⟩
  linearization : ∀ x v, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => exp x w) 0 v = (v : V)
  transport : ∀ x (v : TangentSpace 𝓘(ℝ, V) x),
    TangentSpace 𝓘(ℝ, V) (exp x v) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x
  complexLinear : ∀ x v w, transport x v (J.ac.endo (exp x v) w) =
    J.ac.endo x (transport x v w)
  identity : ∀ x w, transport x 0 w = (w : V)
  smoothTransport : letI := J.ac.manifold
                    ∀ x : X, ∀ w : V, ContMDiffAt
                      (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
                      (fun r : TangentBundle 𝓘(ℝ, V) X × V =>
                        (⟨r.1.1, transport r.1.1 r.1.2
                          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
                          ((chartAt V x) (exp r.1.1 r.1.2)) r.2)⟩ :
                            TangentBundle 𝓘(ℝ, V) X)) (⟨x,0⟩,w)
  radius : Set M.U
  isOpen : IsOpen radius
  zero_mem : 0 ∈ radius
  continuousRep : ∀ t ∈ radius, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1
    (fun z : a.domain.curve.N => exp (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z)))

variable {M} (c : Coordinates M)
def vary (t : M.U) (z : a.domain.curve.C) : X :=
  c.exp (a.u z) (M.ξ t z)

theorem vary_zero : vary c 0 = a.u := by
  funext z
  simp [vary,c.based]

abbrev Lifts (a : ThickenedMap J β α) := ∀ i, a.domain.curve.C → (α i).C

def ExtendsOn (U : Set M.U) (φ : M.U → Lifts a) : Prop :=
  φ 0 = a.φ ∧ ∀ i,
    ContinuousOn (fun z : a.domain.curve.C × M.U => φ z.2 i z.1) (Set.univ ×ˢ U) ∧
    ∀ t ∈ U, movingIdentification (α i) a.domain (vary c t) (φ t i)

def Extends (φ : M.U → Lifts a) : Prop := ExtendsOn c c.radius φ

def UniqueLift : Prop :=
  ∃ φ, Extends c φ ∧ ∀ U ∈ 𝓝 (0 : M.U), ∀ ψ, ExtendsOn c U ψ → φ =ᶠ[𝓝 0] ψ

/-- Full residual before differentiating. The lifting varies with the map, not
with the coefficient. Parallel transport returns to the central fibre. -/
def raw (φ : M.U → Lifts a) (q : M.U × M.E) : NormalizedSections J a.domain a.u :=
  let u := vary c q.1
  let R := residual (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u)
    (fun i => (α i).pulled a.domain u (φ q.1 i)) (M.coeff q.2)
  fun z v => c.transport (a.u (a.domain.curve.ν z)) (M.ξ q.1 (a.domain.curve.ν z)) (R z v)

structure Chart (M : Model a k p) extends Coordinates M where
  φ : M.U → Lifts a
  extendsMap : Extends toCoordinates φ
  F : M.U × M.E → M.Y
  equation : ∀ q, q.1 ∈ radius → M.η (F q) = raw toCoordinates φ q
  differentiable : ContDiffOn ℝ 1 F (radius ×ˢ Set.univ)

def Chart.center (_ : Chart M) : M.U × M.E := (0,M.coeff.symm a.param)

def Chart.regular (b : Chart M) : Prop := verticalRegular b.F b.center (thickAut a)

theorem Chart.zero (b : Chart M) : b.F b.center = 0 := by
  have h : M.η (b.F b.center) = 0 := by
    rw [b.equation _ b.zero_mem]
    have hR : residual
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary b.toCoordinates 0))
        (fun i => (α i).pulled a.domain (vary b.toCoordinates 0) (b.φ 0 i))
        (M.coeff b.center.2) = 0 := by
      have aux : ∀ u : a.domain.curve.C → X, u = a.u → residual
          (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u)
          (fun i => (α i).pulled a.domain u (b.φ 0 i)) (M.coeff b.center.2) = 0 := by
        rintro _ rfl
        simp only [b.extendsMap.1, Chart.center, LinearEquiv.apply_symm_apply]
        exact a.equation
      exact aux _ (vary_zero b.toCoordinates)
    funext z v
    unfold raw
    dsimp only [Chart.center] at hR ⊢
    rw [hR]
    exact map_zero _
  rw [← map_zero M.η] at h
  exact (show Function.Injective M.η from by
    intro y y' he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [M.tnorm, map_sub, he, sub_self]
    simpa only [map_zero, norm_zero] using (M.tnorm 0).symm) h

theorem Chart.criterion (b : Chart M) :
    b.regular ↔ Function.Surjective (fderiv ℝ b.F b.center) ∧
      ∀ e ∈ thickAut a, e = Equiv.refl _ := by
  simp only [Chart.regular, verticalRegular, b.zero, true_and]

def Regular (a : ThickenedMap J β α) : Prop :=
  ∃ k p, ∃ (M : Model a k p) (b : Chart M), b.regular

def locus (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) :
    Set (ThickenedMapSpace J β α) := {x | ∃ a : StableThickened J β α, a.classOf = x ∧ Regular a.val}

/-- (9.2.3) and Sobolev invariance are obligations, also across isomorphic representatives. -/
def ChartObligations (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) : Prop :=
  (∀ a : StableThickened J β α, ∀ p : ℝ, 1 < p → ∀ l : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ (M : Model a.val k p) (b : Chart M), UniqueLift b.toCoordinates ∧
      ContDiffOn ℝ l b.F (b.radius ×ˢ Set.univ) ∧
      ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, TotalModel g (n+(α i).r)) l
        (fun q : a.val.domain.curve.N × M.U => b.φ q.2 i (a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ b.radius)) ∧
  ∀ a b : StableThickened J β α, a.classOf = b.classOf →
    ∀ k p k' p', ∀ (M : Model a.val k p) (N : Model b.val k' p') (f : Chart M) (h : Chart N),
      Function.Surjective (fderiv ℝ f.F f.center) ↔
        Function.Surjective (fderiv ℝ h.F h.center)

end Vertical
end ImplicitAtlas.Full.GW
end
