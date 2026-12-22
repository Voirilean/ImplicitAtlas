import ImplicitAtlas.Impl.Full.MC.MorseSmale.Basic

/-! Pardon §10.5, pp.106–108. Ascending time on M agrees with the graph
equation (10.2.1) and the convention ω(X_H,–) = dH in AN. The auxiliary
simplex has its own prescribed velocity (10.1.2), unchanged here. -/
noncomputable section
open scoped Manifold ContDiff
open Filter Topology
namespace ImplicitAtlas.Full.MC

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Used on smooth functions; no differentiability is inferred from vanishing. -/
def criticalLocus (f : X → ℝ) : Set X :=
  {p | fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) = 0}

/-- The second differential in the preferred chart represents the intrinsic
Hessian at a critical point. Both derivatives use the same fixed chart. -/
def hessian (f : X → ℝ) (p : X) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun v : E => f ((chartAt E p).symm v))) (chartAt E p p)

def IsMorse (f : X → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧
  ∀ p ∈ criticalLocus E f, Function.Injective (hessian E f p)

def negativeDimensions (f : X → ℝ) (p : X) : Set ℕ :=
  {k | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧
    ∀ v ∈ W, v ≠ 0 → hessian E f p v v < 0}

/-- Used for finite dimensional M, where the dimensions are bounded by dim M. -/
def morseIndex (f : X → ℝ) (p : X) : ℕ := sSup (negativeDimensions E f p)

variable {E} (M : GW.ClosedSymplectic E X)

abbrev CompatibleJ := {J : GW.TameJ M // M.symp.IsCompatibleWith J.ac}

variable {M} (J : CompatibleJ M) (f : X → ℝ)

def metric (x : X) (u v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  M.symp.omega x u (J.val.ac.endo x v)

theorem metric_pos (x : X) (v : TangentSpace 𝓘(ℝ, E) x) (h : v ≠ 0) :
    0 < metric J x v v := J.property.1 x v h

theorem metric_symm (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    metric J x v w = metric J x w v := by
  unfold metric
  rw [← J.property.2 x v (J.val.ac.endo x w), J.val.ac.sq, map_neg, M.symp.skew x _ w,
    neg_neg]

def gradient (x : X) : TangentSpace 𝓘(ℝ, E) x :=
  J.val.ac.endo x (AN.hamiltonianField M.symp f x)

theorem gradient_spec (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    metric J x (gradient J f x) v = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v : ℝ) :=
  (J.property.2 x _ v).trans (AN.hamiltonianField_spec M.symp f x v)

/-- The invariant graph equation J du/ds + X_H = 0 in (10.2.1). -/
theorem gradient_graph (x : X) :
    J.val.ac.endo x (gradient J f x) + AN.hamiltonianField M.symp f x = 0 := by
  rw [gradient, J.val.ac.sq, neg_add_cancel]

theorem invariantGraph_iff (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    J.val.ac.endo x v + AN.hamiltonianField M.symp f x = 0 ↔ v = gradient J f x := by
  constructor
  · intro h
    have he := congrArg (J.val.ac.endo x) h
    rw [map_add, J.val.ac.sq, map_zero] at he
    exact neg_add_eq_zero.mp he
  · rintro rfl
    exact gradient_graph J f x

def gradientLine (u : ℝ → X) : Prop :=
  ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ) = gradient J f (u s)

def descentLine (u : ℝ → X) : Prop :=
  ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ) = -gradient J f (u s)

/-- Complete flow on the closed manifold; existence is stated separately. -/
structure GradientFlow where
  act : ℝ → X → X
  initial : ∀ x, act 0 x = x
  compose : ∀ s t x, act (s + t) x = act s (act t x)
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun z : ℝ × X => act z.1 z.2)
  solves : ∀ x, gradientLine J f (fun s => act s x)

variable {J f} (F : GradientFlow J f)

def stable (p : X) : Set X := {x | Tendsto (fun t => F.act t x) atTop (𝓝 p)}
def unstable (p : X) : Set X := {x | Tendsto (fun t => F.act t x) atBot (𝓝 p)}

/-- Linearized flow, measured in the actual varying compatible metric.
For points on the corresponding leaf the stable manifold theorem identifies
this set with the tangent image; see LeafChartStatement. -/
def decaying (l : Filter ℝ) (x : X) : Set (TangentSpace 𝓘(ℝ, E) x) :=
  {v | Tendsto (fun t =>
    let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v
    metric J (F.act t x) w w) l (𝓝 0)}

def leafTangent (l : Filter ℝ) (x : X) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  Submodule.span ℝ (decaying F l x)

/-- Every intersection, including constant trajectories. -/
def IsMorseSmale : Prop :=
  IsMorse E f ∧ ∀ p ∈ criticalLocus E f, ∀ q ∈ criticalLocus E f,
    ∀ x ∈ unstable F p ∩ stable F q,
      transverseTangents (leafTangent F atBot x) (leafTangent F atTop x)

/-- Smooth injective immersion from Euclidean space onto the entire leaf.
The equality with the raw decay set rules out any enlargement by span. -/
def LeafChartStatement (W : Set X) (l : Filter ℝ) (k : ℕ) : Prop :=
  ∃ ι : (Fin k → ℝ) → X, ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ ι ∧
    Function.Injective ι ∧ Set.range ι = W ∧
    ∀ a, let d := (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι a).toLinearMap
         Function.Injective d ∧ LinearMap.range d = leafTangent F l (ι a) ∧
           Set.range d = decaying F l (ι a)

/-- Generalized eigenvalue equation Hess(v,–) = λ g(v,–), in the
preferred chart identifying the tangent fibre with E. -/
def hessianDirections (J : CompatibleJ M) (f : X → ℝ) (p : X) (sign : Set ℝ) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  Submodule.span ℝ {v | ∃ a ∈ sign, ∀ w : TangentSpace 𝓘(ℝ, E) p,
    hessian E f p v w = a * metric J p v w}

def TangentStatement : Prop :=
  ∀ p ∈ criticalLocus E f,
    let k := morseIndex E f p
    k ∈ negativeDimensions E f p ∧
    LeafChartStatement F (stable F p) atTop k ∧
    LeafChartStatement F (unstable F p) atBot (Module.finrank ℝ E - k) ∧
    leafTangent F atTop p = hessianDirections J f p (Set.Iio 0) ∧
    leafTangent F atBot p = hessianDirections J f p (Set.Ioi 0)

variable (M)

/-- The choice needed before applying Lemma 10.5.4. -/
def GoodPairStatement : Prop :=
  ∃ (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F

def FlowStatement : Prop :=
  ∀ (J : CompatibleJ M) (f : X → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    Nonempty (GradientFlow J f) ∧
    (∀ (F : GradientFlow J f) (u : ℝ → X), gradientLine J f u →
      ∀ t, F.act t (u 0) = u t) ∧
    (∀ u : ℝ → X, descentLine J f u ↔ gradientLine J f (fun t => u (-t))) ∧
    ∀ (F : GradientFlow J f) (p : X), p ∈ criticalLocus E f ↔ ∀ t, F.act t p = p

/-- Obligations for MC05, not fields of the geometric inputs. -/
def MorseSmaleStatement : Prop :=
  GoodPairStatement M ∧ FlowStatement M ∧
  ∀ f : X → ℝ, IsMorse E f →
    (criticalLocus E f).Finite ∧
    ∀ (J : CompatibleJ M) (F : GradientFlow J f), TangentStatement F

end ImplicitAtlas.Full.MC
end
