/-
Node resolution, break stratification and pregluing (Pardon, "An extended Floer complex on
the free loop space", B.2–B.3 pp. 139–142, C.1.3 pp. 166–168, C.3 pp. 171–172).

The combinatorial layer of §B — the strata `C_α`, the attaching maps `j_y`, `A_y`, the Morse
trajectories `ℓ_{α,w}` and the `≤ 𝔰` constraints `(H_i)_{≤𝔰}` — is already on the main line
(`FloerMorse.breakParams`, `FloerMorse.trajectory`, `FloerMorse.sliceWithin`,
`FloerMorse.HasLocalTrajectories`, `GluedCurve`, `FloerCylinderTree`).  This file adds:

* (B.2.1–B.2.6) the gluing parameters of the necks: `d` bubble nodes carry a complex
  parameter `e^{-6S + iθ}` and `b` main break points carry a non-negative real parameter
  `e^{-6S}`; forced break points carry the parameter `0`, and the parameter `0` keeps the
  original node (`neckParameters`).  The coincidence involution on a bubble neck is
  `s ↦ 6S - s`, `θ ↦ θ₀ - θ` (`bubbleSeam`); on a main neck it is `s ↦ s - 6S`
  (`mainSeam`).  `T` is instantiated by the angle circle `AngleCircle` for bubble necks;
  the coinciding coordinates are `[0, 6S]` and `[N, 6S - N]` on a main neck
  (`bubbleNeck`, `PregluedMainMapSmooth`).

* (C.1.3, C.3) the pregluing data: a fixed linear connection `J` (an infinitesimal
  bilinear form on `V`), a smooth cutoff `χ` (`PregluingCutoff`), the exponential
  flattening `flattenEnd χ S s v = χ (S - s) • v` at both ends, parallel transport, the
  preglued map (`pregluedBubbleMap`, `pregluedMainMap`) and the preglued kernel vector
  (`pregluedBubbleField`, `pregluedMainField`).  On the middle band of a main neck the
  pregluing takes the asymptotic trajectory and the zero vector; on the middle band of a
  bubble neck it takes the node value and the node vector.  All smoothness, degeneration
  and compatibility statements are stated as propositions (`Prop`-valued definitions) to be
  proved later; nothing is assumed in the definitions.
-/
import ImplicitAtlas.Specs.Full.AN.LocalEquations

/-! ### Gluing parameters of the necks (B.2.1–B.2.6) -/

namespace ImplicitAtlas.Full.AN

section NeckParameters

/-- The gluing parameters of `d` bubble necks (complex, `e^{-6S + iθ}`) and `b` main break
points (real, `e^{-6S}`, recorded through the non-negative reals).  Break points in `f` are
forced, so their parameter is `0`.  The parameter `0` keeps the original node (B.2.3). -/
def neckParameters (d b : ℕ) (f : Set (Fin b)) : Set ((Fin d → ℂ) × (Fin b → ℝ)) :=
  {p | (∀ i, 0 ≤ p.2 i) ∧ ∀ i ∈ f, p.2 i = 0}

theorem neckParameters_mono {d b : ℕ} {f g : Set (Fin b)} (h : f ⊆ g) :
    neckParameters d b g ⊆ neckParameters d b f := fun _p hp => ⟨hp.1, fun i hi => hp.2 i (h hi)⟩

theorem zero_mem_neckParameters (d b : ℕ) (f : Set (Fin b)) :
    (0, 0) ∈ neckParameters d b f := by
  simp [neckParameters]

/-- Parameters of a Morse trajectory (`GluingParams`) with no forced break point give
gluing parameters of the necks. -/
def GluingParams.toNeckParameters {d b : ℕ} (α : GluingParams d (b + 1)) :
    (Fin d → ℂ) × (Fin b → ℝ) := (α.bubble, α.main)

theorem GluingParams.mem_neckParameters {d b : ℕ} (α : GluingParams d (b + 1)) :
    α.toNeckParameters ∈ neckParameters d b ∅ := ⟨α.main_nonneg, fun i hi => absurd hi (by simp)⟩

/-- Conversely, gluing parameters with no forced break point are parameters of a Morse
trajectory. -/
def GluingParams.ofNeckParameters {d b : ℕ} (p : (Fin d → ℂ) × (Fin b → ℝ))
    (_h : p ∈ neckParameters d b ∅) : GluingParams d (b + 1) := ⟨p.1, p.2, _h.1⟩

@[simp] theorem GluingParams.ofNeckParameters_toNeckParameters {d b : ℕ}
    (α : GluingParams d (b + 1)) :
    GluingParams.ofNeckParameters α.toNeckParameters α.mem_neckParameters = α := by
  cases α; rfl

end NeckParameters

variable {T : Type} [AddCommGroup T]

/-! ### The flattening profile and the seam involutions (B.3.1–B.3.2, C.3.2) -/

section Seam

/-- Exponential flattening of an end: at `s = S` (the centre of the neck) the end is
flattened to the node value, at `s = S - 1` the original value is retained (B.3.2). -/
def flattenEnd {V : Type} [AddCommGroup V] [Module ℝ V] (χ : ℝ → ℝ) (S s : ℝ) (v : V) : V :=
  χ (S - s) • v

/-- The coincidence relation on a bubble neck `[0, 6S] × T` with node `θ₀`:
`s` and `6S - s` are identified, `θ` with `θ₀ - θ` (B.2.4, B.3.1). -/
def bubbleSeam (S : ℝ) (θ : T) (s : ℝ) (t : T) : ℝ × T := (6 * S - s, θ - t)

omit [AddCommGroup T] in
/-- The coincidence relation on a main neck `[N, 6S - N]`: `s` is identified with `s - 6S`
and the `T`-coordinate is unchanged (C.3.1). -/
def mainSeam (S s : ℝ) (t : T) : ℝ × T := (s - 6 * S, t)

/-- The coincidence involution of a bubble neck, as a map. -/
def bubbleSeamPoint (S : ℝ) (θ : T) (q : ℝ × T) : ℝ × T := bubbleSeam S θ q.1 q.2

omit [AddCommGroup T] in
/-- The coincidence involution of a main neck, as a map. -/
def mainSeamPoint (S : ℝ) (q : ℝ × T) : ℝ × T := mainSeam S q.1 q.2

theorem bubbleSeam_fst (S : ℝ) (θ : T) (s : ℝ) (t : T) : (bubbleSeam S θ s t).1 = 6 * S - s := rfl

theorem bubbleSeam_snd (S : ℝ) (θ : T) (s : ℝ) (t : T) : (bubbleSeam S θ s t).2 = θ - t := rfl

omit [AddCommGroup T] in
theorem mainSeam_fst (S s : ℝ) (t : T) : (mainSeam S s t).1 = s - 6 * S := rfl

omit [AddCommGroup T] in
theorem mainSeam_snd (S s : ℝ) (t : T) : (mainSeam S s t).2 = t := rfl

omit [AddCommGroup T] in
theorem mainSeamPoint_fst (S : ℝ) (q : ℝ × T) : (mainSeamPoint S q).1 = q.1 - 6 * S := rfl

omit [AddCommGroup T] in
theorem mainSeamPoint_snd (S : ℝ) (q : ℝ × T) : (mainSeamPoint S q).2 = q.2 := rfl

/-- The bubble seam is an involution (B.2.4). -/
theorem bubbleSeam_involutive (S : ℝ) (θ : T) (s : ℝ) (t : T) :
    bubbleSeam S θ (bubbleSeam S θ s t).1 (bubbleSeam S θ s t).2 = (s, t) := by
  simp [bubbleSeam]

theorem bubbleSeamPoint_involutive (S : ℝ) (θ : T) :
    Function.Involutive (bubbleSeamPoint S θ) := fun q => bubbleSeam_involutive S θ q.1 q.2

omit [AddCommGroup T] in
theorem mainSeamPoint_leftInverse (S : ℝ) (q : ℝ × T) :
    mainSeamPoint S (q.1 + 6 * S, q.2) = q := by
  simp [mainSeamPoint, mainSeam]

theorem bubbleSeam_mem_Icc {S s : ℝ} (h : s ∈ Set.Icc 0 (6 * S)) (θ : T) (t : T) :
    (bubbleSeam S θ s t).1 ∈ Set.Icc 0 (6 * S) := by
  rw [bubbleSeam_fst]; constructor <;> linarith [h.1, h.2]

/-- `GluingParams.bubbleGlue` is the bubble seam with `S = glueLength a / 6` and node the
argument of `a`, with the components swapped. -/
theorem GluingParams.bubbleGlue_eq_bubbleSeam (a : ℂ) (p : Cylinder) :
    GluingParams.bubbleGlue a p =
      ((bubbleSeam (FloerMorse.glueLength ‖a‖ / 6) (Complex.arg a : AngleCircle) p.2 p.1).2,
       (bubbleSeam (FloerMorse.glueLength ‖a‖ / 6) (Complex.arg a : AngleCircle) p.2 p.1).1) := by
  simp only [GluingParams.bubbleGlue, bubbleSeam, Prod.mk.injEq]; constructor <;> ring

/-- `GluingParams.mainGlue` is the main seam with `S = glueLength a / 6`, with the
components swapped. -/
theorem GluingParams.mainGlue_eq_mainSeam (a : ℝ) (p : Cylinder) :
    GluingParams.mainGlue a p = (p.1, (mainSeam (FloerMorse.glueLength a / 6) p.2 p.1).1) := by
  simp only [GluingParams.mainGlue, mainSeam, Prod.mk.injEq]; constructor <;> ring

/-- The gluing parameter `a = e^{-6S + iθ}` has neck length `6S`. -/
theorem FloerMorse.glueLength_exp (S θ : ℝ) :
    FloerMorse.glueLength ‖Complex.exp ((↑(-(6 * S)) : ℂ) + θ * Complex.I)‖ = 6 * S := by
  simp only [FloerMorse.glueLength, Complex.norm_eq_abs, Complex.abs_exp, Real.log_exp, Complex.add_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one,
    sub_self, add_zero, neg_neg]

end Seam

/-! ### Pregluing (C.1.2–C.1.7, C.3.1–C.3.5) -/

section Pregluing

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth cutoff `χ : ℝ → ℝ` with `χ = 0` on `(-∞, 0]` and `χ = 1` on `[1, ∞)`
(C.3.2). -/
structure PregluingCutoff : Type where
  /-- The cutoff function. -/
  χ : ℝ → ℝ
  /-- Smoothness of the cutoff. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  /-- Values in `[0, 1]`, lower bound. -/
  nonneg : ∀ x, 0 ≤ χ x
  /-- Values in `[0, 1]`, upper bound. -/
  le_one : ∀ x, χ x ≤ 1
  /-- The cutoff vanishes on the centre side of the neck. -/
  zero_of_nonpos : ∀ x, x ≤ 0 → χ x = 0
  /-- The cutoff is `1` on the side of the original end. -/
  one_of_one_le : ∀ x, 1 ≤ x → χ x = 1

/-- The fixed data of a pregluing chart (C.1.3, C.3.3): an exponential map over the neck
coordinate `T` and a parallel-transport family indexed by `T`; the compatibility of the
transport with the fixed linear connection `J` is `IsJLinear`. -/
structure PregluingChart (T V X : Type) [AddCommGroup T] [TopologicalSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] where
  /-- The exponential map, `t ↦ (v ↦ exp_t v)`. -/
  exp : T → V → X
  /-- The node value at the centre of the neck. -/
  centre : T → X
  /-- The exponential of `0` is the node value. -/
  exp_zero : ∀ t, exp t 0 = centre t
  /-- Joint continuity of the exponential map. -/
  exp_continuous : Continuous (fun q : T × V => exp q.1 q.2)
  /-- Parallel transport from `x` to `y` along the neck, linear in `V`. -/
  PT : T → V → V → V →ₗ[ℝ] V
  /-- Transport from a point to itself is the identity. -/
  PT_self : ∀ t x, PT t x x = LinearMap.id
  /-- Joint continuity of the transport. -/
  PT_continuous : Continuous (fun q : T × V × V × V => PT q.1 q.2.1 q.2.2.1 q.2.2.2)

/-- Compatibility of the parallel transport with the fixed linear connection `J`: the
transport commutes with `J` (C.1.3). -/
def PregluingChart.IsJLinear [TopologicalSpace T] [TopologicalSpace X] (J : T → V → (V →ₗ[ℝ] V))
    (C : PregluingChart T V X) : Prop :=
  ∀ t x y, (C.PT t x y).comp (J t x) = (J t y).comp (C.PT t x y)

/-- Flattened end map: the original map `u` on `s ≤ S - 1`, the flattened map on
`S - 1 ≤ s ≤ S`, the node value on `S ≤ s` (B.3.2, C.3.2). -/
noncomputable def flattenedEndMap (χ : ℝ → ℝ) (S : ℝ) (u : ℝ × T → V) (q : ℝ × T) : V :=
  if q.1 ≤ S - 1 then u q else if q.1 ≤ S then flattenEnd χ S q.1 (u q) else 0

/-- Flattened end map at the negative end: the cutoff variable is `S + s`. -/
noncomputable def flattenedNegEndMap (χ : ℝ → ℝ) (S : ℝ) (u : ℝ × T → V) (q : ℝ × T) : V :=
  if -q.1 ≤ S - 1 then u q else if -q.1 ≤ S then flattenEnd χ S (-q.1) (u q) else 0

/-- The preglued map on a bubble neck `[0, 6S] × T` (B.3.3): the original map `u` for
`s ≤ S - 1`, its flattening for `S - 1 ≤ s ≤ S`, the node value for `S ≤ s ≤ 5S`, the
flattened second end at the seam point for `5S ≤ s ≤ 5S + 1`, and the second end `u'` at
the seam point for `5S + 1 ≤ s`. -/
noncomputable def pregluedBubbleMap (χ : ℝ → ℝ) (S : ℝ) (θ : T) (u u' : ℝ × T → V) (q : ℝ × T) : V :=
  if q.1 ≤ S - 1 then u q
  else if q.1 ≤ S then flattenEnd χ S q.1 (u q)
  else if q.1 ≤ 5 * S then 0
  else if q.1 ≤ 5 * S + 1 then flattenEnd χ S (bubbleSeamPoint S θ q).1 (u' (bubbleSeamPoint S θ q))
  else u' (bubbleSeamPoint S θ q)

omit [AddCommGroup T] in
/-- The preglued map on a main neck `[N, 6S - N]` (C.3.5): the original map `u` for
`s ≤ S - 1`, its flattening for `S - 1 ≤ s ≤ S`, the asymptotic trajectory (recorded as
the constant `0`) for `S ≤ s ≤ 5S`, the flattened second end at the seam point for
`5S ≤ s ≤ 5S + 1`, and the second end `u'` at the seam point for `5S + 1 ≤ s`. -/
noncomputable def pregluedMainMap (χ : ℝ → ℝ) (S : ℝ) (u u' : ℝ × T → V) (q : ℝ × T) : V :=
  if q.1 ≤ S - 1 then u q
  else if q.1 ≤ S then flattenEnd χ S q.1 (u q)
  else if q.1 ≤ 5 * S then 0
  else if q.1 ≤ 5 * S + 1 then flattenEnd χ S (-(mainSeamPoint S q).1) (u' (mainSeamPoint S q))
  else u' (mainSeamPoint S q)

/-- The preglued kernel vector on a bubble neck (B.3.5): the original vector `ξ`,
transported by `PT`, blended with the node vector `ξn` by the cutoff, and the second end
vector `ξ'` transported. -/
noncomputable def pregluedBubbleField (χ : ℝ → ℝ) (S : ℝ) (θ : T) (PT : T → V → V → V →ₗ[ℝ] V)
    (u u' ξ ξ' : ℝ × T → V) (ξn : V) (U : ℝ × T → V) (q : ℝ × T) : V :=
  if q.1 ≤ S - 1 then ξ q
  else if q.1 ≤ S then PT q.2 (u q) (U q) (ξ q)
  else if q.1 ≤ S + 1 then
    (1 - χ (q.1 - S)) • PT q.2 (u q) (U q) (ξ q) + χ (q.1 - S) • ξn
  else if q.1 ≤ 5 * S - 1 then ξn
  else if q.1 ≤ 5 * S then
    (1 - χ ((bubbleSeamPoint S θ q).1 - S)) • PT q.2 (u' (bubbleSeamPoint S θ q)) (U q) (ξ' (bubbleSeamPoint S θ q)) +
      χ ((bubbleSeamPoint S θ q).1 - S) • ξn
  else if q.1 ≤ 5 * S + 1 then PT q.2 (u' (bubbleSeamPoint S θ q)) (U q) (ξ' (bubbleSeamPoint S θ q))
  else ξ' (bubbleSeamPoint S θ q)

omit [AddCommGroup T] in
/-- The preglued kernel vector on a main neck (C.3.5), with the node vector `ξn` replaced
by the asymptotic orbit vector (recorded as `ξn`). -/
noncomputable def pregluedMainField (χ : ℝ → ℝ) (S : ℝ) (PT : T → V → V → V →ₗ[ℝ] V)
    (u u' ξ ξ' : ℝ × T → V) (ξn : V) (U : ℝ × T → V) (q : ℝ × T) : V :=
  if q.1 ≤ S - 1 then ξ q
  else if q.1 ≤ S then PT q.2 (u q) (U q) (ξ q)
  else if q.1 ≤ S + 1 then
    (1 - χ (q.1 - S)) • PT q.2 (u q) (U q) (ξ q) + χ (q.1 - S) • ξn
  else if q.1 ≤ 5 * S - 1 then ξn
  else if q.1 ≤ 5 * S then
    (1 - χ (-(mainSeamPoint S q).1 - S)) • PT q.2 (u' (mainSeamPoint S q)) (U q) (ξ' (mainSeamPoint S q)) +
      χ (-(mainSeamPoint S q).1 - S) • ξn
  else if q.1 ≤ 5 * S + 1 then PT q.2 (u' (mainSeamPoint S q)) (U q) (ξ' (mainSeamPoint S q))
  else ξ' (mainSeamPoint S q)

theorem pregluedBubbleMap_eq_left {χ : ℝ → ℝ} {S : ℝ} {θ : T} {u u' : ℝ × T → V} {q : ℝ × T}
    (h : q.1 ≤ S - 1) : pregluedBubbleMap χ S θ u u' q = u q := by
  simp only [pregluedBubbleMap]; rw [if_pos h]

theorem pregluedBubbleMap_eq_center {χ : ℝ → ℝ} {S : ℝ} {θ : T} {u u' : ℝ × T → V} {q : ℝ × T}
    (h₁ : S < q.1) (h₂ : q.1 ≤ 5 * S) : pregluedBubbleMap χ S θ u u' q = 0 := by
  simp only [pregluedBubbleMap]
  rw [if_neg (by linarith), if_neg (by linarith), if_pos h₂]

theorem pregluedBubbleMap_eq_right {χ : ℝ → ℝ} {S : ℝ} {θ : T} {u u' : ℝ × T → V} {q : ℝ × T}
    (hS : 0 ≤ S) (h : 5 * S + 1 < q.1) : pregluedBubbleMap χ S θ u u' q = u' (bubbleSeamPoint S θ q) := by
  simp only [pregluedBubbleMap]
  repeat' rw [if_neg (by linarith)]

omit [AddCommGroup T] in
theorem pregluedMainMap_eq_left {χ : ℝ → ℝ} {S : ℝ} {u u' : ℝ × T → V} {q : ℝ × T}
    (h : q.1 ≤ S - 1) : pregluedMainMap χ S u u' q = u q := by
  simp only [pregluedMainMap]; rw [if_pos h]

omit [AddCommGroup T] in
theorem pregluedMainMap_eq_center {χ : ℝ → ℝ} {S : ℝ} {u u' : ℝ × T → V} {q : ℝ × T}
    (h₁ : S < q.1) (h₂ : q.1 ≤ 5 * S) : pregluedMainMap χ S u u' q = 0 := by
  simp only [pregluedMainMap]
  rw [if_neg (by linarith), if_neg (by linarith), if_pos h₂]

omit [AddCommGroup T] in
theorem pregluedMainMap_eq_right {χ : ℝ → ℝ} {S : ℝ} {u u' : ℝ × T → V} {q : ℝ × T}
    (hS : 0 ≤ S) (h : 5 * S + 1 < q.1) : pregluedMainMap χ S u u' q = u' (mainSeamPoint S q) := by
  simp only [pregluedMainMap]
  repeat' rw [if_neg (by linarith)]

theorem pregluedBubbleField_eq_left {χ : ℝ → ℝ} {S : ℝ} {θ : T}
    {PT : T → V → V → V →ₗ[ℝ] V} {u u' ξ ξ' : ℝ × T → V} {ξn : V} {U : ℝ × T → V} {q : ℝ × T}
    (h : q.1 ≤ S - 1) : pregluedBubbleField χ S θ PT u u' ξ ξ' ξn U q = ξ q := by
  simp only [pregluedBubbleField]; rw [if_pos h]

theorem pregluedBubbleField_eq_right {χ : ℝ → ℝ} {S : ℝ} {θ : T}
    {PT : T → V → V → V →ₗ[ℝ] V} {u u' ξ ξ' : ℝ × T → V} {ξn : V} {U : ℝ × T → V} {q : ℝ × T}
    (hS : 0 ≤ S) (h : 5 * S + 1 < q.1) :
    pregluedBubbleField χ S θ PT u u' ξ ξ' ξn U q = ξ' (bubbleSeamPoint S θ q) := by
  simp only [pregluedBubbleField]
  repeat' rw [if_neg (by linarith)]

omit [AddCommGroup T] in
theorem pregluedMainField_eq_left {χ : ℝ → ℝ} {S : ℝ}
    {PT : T → V → V → V →ₗ[ℝ] V} {u u' ξ ξ' : ℝ × T → V} {ξn : V} {U : ℝ × T → V} {q : ℝ × T}
    (h : q.1 ≤ S - 1) : pregluedMainField χ S PT u u' ξ ξ' ξn U q = ξ q := by
  simp only [pregluedMainField]; rw [if_pos h]

omit [AddCommGroup T] in
theorem pregluedMainField_eq_right {χ : ℝ → ℝ} {S : ℝ}
    {PT : T → V → V → V →ₗ[ℝ] V} {u u' ξ ξ' : ℝ × T → V} {ξn : V} {U : ℝ × T → V} {q : ℝ × T}
    (hS : 0 ≤ S) (h : 5 * S + 1 < q.1) :
    pregluedMainField χ S PT u u' ξ ξ' ξn U q = ξ' (mainSeamPoint S q) := by
  simp only [pregluedMainField]
  repeat' rw [if_neg (by linarith)]

/-- On `s ≤ 5S` the preglued map on a bubble neck is determined by the first end alone. -/
theorem pregluedBubbleMap_eq_flattened_left {χ : ℝ → ℝ} {S : ℝ} {θ : T} {u u' : ℝ × T → V}
    {q : ℝ × T} (h : q.1 ≤ 5 * S) :
    pregluedBubbleMap χ S θ u u' q = if q.1 ≤ S - 1 then u q
      else if q.1 ≤ S then flattenEnd χ S q.1 (u q) else 0 := by
  by_cases h₁ : q.1 ≤ S - 1
  · rw [pregluedBubbleMap_eq_left h₁]; simp only [if_pos h₁]
  · by_cases h₂ : q.1 ≤ S
    · simp only [pregluedBubbleMap, if_neg h₁, if_pos h₂]
    · rw [pregluedBubbleMap_eq_center (by linarith) h]; simp only [if_neg h₁, if_neg h₂]

omit [AddCommGroup T] in
/-- On `s ≤ 5S` the preglued map on a main neck is determined by the first end alone. -/
theorem pregluedMainMap_eq_flattened_left {χ : ℝ → ℝ} {S : ℝ} {u u' : ℝ × T → V}
    {q : ℝ × T} (h : q.1 ≤ 5 * S) :
    pregluedMainMap χ S u u' q = if q.1 ≤ S - 1 then u q
      else if q.1 ≤ S then flattenEnd χ S q.1 (u q) else 0 := by
  by_cases h₁ : q.1 ≤ S - 1
  · rw [pregluedMainMap_eq_left h₁]; simp only [if_pos h₁]
  · by_cases h₂ : q.1 ≤ S
    · simp only [pregluedMainMap, if_neg h₁, if_pos h₂]
    · rw [pregluedMainMap_eq_center (by linarith) h]; simp only [if_neg h₁, if_neg h₂]

/-- Degeneration of the pregluing at the original node (C.1.6): for `S` large compared to
`R`, the preglued map on `[0, R] × T` is the original map `u`. -/
theorem pregluedBubbleMap_eqOn_left {χ : ℝ → ℝ} {θ : T} {u u' : ℝ × T → V} {R S : ℝ}
    (hR : R + 1 ≤ S) : Set.EqOn (pregluedBubbleMap χ S θ u u') u (Set.Icc 0 R ×ˢ Set.univ) := by
  intro q hq
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  rw [pregluedBubbleMap_eq_left (by linarith)]

theorem pregluedBubbleMap_eventually_eq_left {χ : ℝ → ℝ} {θ : T} {u u' : ℝ × T → V} {R : ℝ} :
    ∀ᶠ S in Filter.atTop, Set.EqOn (pregluedBubbleMap χ S θ u u') u (Set.Icc 0 R ×ˢ Set.univ) :=
  Filter.eventually_atTop.2 ⟨R + 1, fun _S hS => pregluedBubbleMap_eqOn_left hS⟩

omit [AddCommGroup T] in
/-- Degeneration of the pregluing at the original node (C.3.5): for `S` large compared to
`R`, the preglued map on `[N, 6S - N]` restricted to `[0, R]` is the original map. -/
theorem pregluedMainMap_eqOn_left {χ : ℝ → ℝ} {u u' : ℝ × T → V} {R S : ℝ}
    (hR : R + 1 ≤ S) : Set.EqOn (pregluedMainMap χ S u u') u (Set.Icc 0 R ×ˢ Set.univ) := by
  intro q hq
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  rw [pregluedMainMap_eq_left (by linarith)]

omit [AddCommGroup T] in
theorem pregluedMainMap_eventually_eq_left {χ : ℝ → ℝ} {u u' : ℝ × T → V} {R : ℝ} :
    ∀ᶠ S in Filter.atTop, Set.EqOn (pregluedMainMap χ S u u') u (Set.Icc 0 R ×ˢ Set.univ) :=
  Filter.eventually_atTop.2 ⟨R + 1, fun _S hS => pregluedMainMap_eqOn_left hS⟩

/-- The bubble neck `[0, 6S]` with its `T`-coordinate (B.2.4). -/
def bubbleNeck (S : ℝ) (T : Type) : Set (ℝ × T) := Set.Icc 0 (6 * S) ×ˢ Set.univ

/-- Smoothness of the preglued map on a bubble neck in the angle covering `T = ℝ` (C.1.7):
to be proved. -/
def PregluedBubbleMapSmooth (χ : PregluingCutoff) (S : ℝ) (u u' : ℝ × ℝ → V) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (pregluedBubbleMap χ.χ S 0 u u') (bubbleNeck S ℝ)

/-- Smoothness of the preglued map on a main neck in the covering `[N, 6S - N]` (C.3.5):
to be proved. -/
def PregluedMainMapSmooth (χ : PregluingCutoff) (N S : ℝ) (u u' : ℝ × ℝ → V) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (pregluedMainMap χ.χ S u u') (Set.Icc N (6 * S - N) ×ˢ Set.univ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (pregluedMainMap χ.χ S u u') (Set.Icc (-6 * S + N) (-N) ×ˢ Set.univ)

/-- Smoothness of the preglued kernel vector on a bubble neck (C.1.7): to be proved. -/
def PregluedBubbleFieldSmooth (χ : PregluingCutoff) (S : ℝ) (PT : ℝ → V → V → V →ₗ[ℝ] V)
    (u u' ξ ξ' : ℝ × ℝ → V) (ξn : V) (U : ℝ × ℝ → V) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (pregluedBubbleField χ.χ S 0 PT u u' ξ ξ' ξn U) (bubbleNeck S ℝ)

/-- Smoothness of the preglued kernel vector on a main neck (C.3.5): to be proved. -/
def PregluedMainFieldSmooth (χ : PregluingCutoff) (N S : ℝ) (PT : ℝ → V → V → V →ₗ[ℝ] V)
    (u u' ξ ξ' : ℝ × ℝ → V) (ξn : V) (U : ℝ × ℝ → V) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (pregluedMainField χ.χ S PT u u' ξ ξ' ξn U) (Set.Icc N (6 * S - N) ×ˢ Set.univ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (pregluedMainField χ.χ S PT u u' ξ ξ' ξn U) (Set.Icc (-6 * S + N) (-N) ×ˢ Set.univ)

/-- Continuity of the preglued map through the exponential map of a chart (C.1.7): to be
proved. -/
def PregluedBubbleMapContinuous [TopologicalSpace T] [TopologicalSpace X] (C : PregluingChart T V X) (χ : PregluingCutoff) (S : ℝ) (θ : T)
    (u u' : ℝ × T → V) : Prop :=
  ContinuousOn u (bubbleNeck S T) → ContinuousOn u' (bubbleNeck S T) →
    ContinuousOn (fun q : ℝ × T => C.exp q.2 (pregluedBubbleMap χ.χ S θ u u' q)) (bubbleNeck S T)

omit [AddCommGroup T] in
/-- Continuity of the preglued map through the exponential map of a chart on a main neck
(C.3.5): to be proved. -/
def PregluedMainMapContinuous [TopologicalSpace T] [TopologicalSpace X] (C : PregluingChart T V X) (χ : PregluingCutoff) (N S : ℝ)
    (u u' : ℝ × T → V) : Prop :=
  ContinuousOn u (Set.Icc N (6 * S - N) ×ˢ Set.univ) →
    ContinuousOn u' (Set.Icc N (6 * S - N) ×ˢ Set.univ) →
      ContinuousOn (fun q : ℝ × T => C.exp q.2 (pregluedMainMap χ.χ S u u' q))
        (Set.Icc N (6 * S - N) ×ˢ Set.univ)

/-- Continuity of the preglued kernel vector (C.1.7): to be proved. -/
def PregluedBubbleFieldContinuous [TopologicalSpace T] [TopologicalSpace X] (C : PregluingChart T V X) (χ : PregluingCutoff) (S : ℝ) (θ : T)
    (PT : T → V → V → V →ₗ[ℝ] V) (u u' ξ ξ' : ℝ × T → V) (ξn : V) (U : ℝ × T → V) : Prop :=
  ContinuousOn u (bubbleNeck S T) → ContinuousOn u' (bubbleNeck S T) →
    ContinuousOn ξ (bubbleNeck S T) → ContinuousOn ξ' (bubbleNeck S T) →
      ContinuousOn (fun q : ℝ × T => C.exp q.2 (pregluedBubbleField χ.χ S θ PT u u' ξ ξ' ξn U q))
        (bubbleNeck S T)

omit [AddCommGroup T] in
/-- Continuity of the preglued kernel vector on a main neck (C.3.5): to be proved. -/
def PregluedMainFieldContinuous [TopologicalSpace T] [TopologicalSpace X] (C : PregluingChart T V X) (χ : PregluingCutoff) (N S : ℝ)
    (PT : T → V → V → V →ₗ[ℝ] V) (u u' ξ ξ' : ℝ × T → V) (ξn : V) (U : ℝ × T → V) : Prop :=
  ContinuousOn u (Set.Icc N (6 * S - N) ×ˢ Set.univ) →
    ContinuousOn u' (Set.Icc N (6 * S - N) ×ˢ Set.univ) →
      ContinuousOn ξ (Set.Icc N (6 * S - N) ×ˢ Set.univ) →
        ContinuousOn ξ' (Set.Icc N (6 * S - N) ×ˢ Set.univ) →
          ContinuousOn (fun q : ℝ × T => C.exp q.2 (pregluedMainField χ.χ S PT u u' ξ ξ' ξn U q))
            (Set.Icc N (6 * S - N) ×ˢ Set.univ)

/-- Compatibility of the pregluing with the seam involution (B.3.4): on `s ≥ S` the preglued
map is the flattened second end composed with the seam point map: to be proved. -/
def PregluedBubbleMapCompatible (χ : PregluingCutoff) (S : ℝ) (θ : T) (u u' : ℝ × T → V) : Prop :=
  Set.EqOn (pregluedBubbleMap χ.χ S θ u u') (flattenedEndMap χ.χ S u' ∘ bubbleSeamPoint S θ)
    {q : ℝ × T | S ≤ q.1}

omit [AddCommGroup T] in
/-- Compatibility of the pregluing on a main neck with the seam involution (C.3.4): to be
proved. -/
def PregluedMainMapCompatible (χ : PregluingCutoff) (S : ℝ) (u u' : ℝ × T → V) : Prop :=
  Set.EqOn (pregluedMainMap χ.χ S u u') (flattenedNegEndMap χ.χ S u' ∘ mainSeamPoint S)
    {q : ℝ × T | S ≤ q.1}

/-- The preglued kernel vector is linear in `(ξ, ξ', ξn)`: to be proved. -/
def PregluedBubbleFieldLinear (χ : PregluingCutoff) (S : ℝ) (θ : T) (PT : T → V → V → V →ₗ[ℝ] V)
    (u u' : ℝ × T → V) (U : ℝ × T → V) : Prop :=
  ∀ (ξ ξ' : ℝ × T → V) (ξn : V) (c : ℝ),
    pregluedBubbleField χ.χ S θ PT u u' (c • ξ) (c • ξ') (c • ξn) U =
      c • pregluedBubbleField χ.χ S θ PT u u' ξ ξ' ξn U

omit [AddCommGroup T] in
/-- The preglued kernel vector on a main neck is linear in `(ξ, ξ', ξn)`: to be proved. -/
def PregluedMainFieldLinear (χ : PregluingCutoff) (S : ℝ) (PT : T → V → V → V →ₗ[ℝ] V)
    (u u' : ℝ × T → V) (U : ℝ × T → V) : Prop :=
  ∀ (ξ ξ' : ℝ × T → V) (ξn : V) (c : ℝ),
    pregluedMainField χ.χ S PT u u' (c • ξ) (c • ξ') (c • ξn) U =
      c • pregluedMainField χ.χ S PT u u' ξ ξ' ξn U

end Pregluing

end ImplicitAtlas.Full.AN
