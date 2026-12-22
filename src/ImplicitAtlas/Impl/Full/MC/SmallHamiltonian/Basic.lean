/-
Small autonomous Hamiltonians and the Morse identification of the fixed cylinder — MC05.

Implementation module accompanying `ImplicitAtlas.Specs.Full.MC.SmallHamiltonian`
(W. Pardon, arXiv:1309.2370v6, §10.5 "Small autonomous Hamiltonians", pp. 105–108).
It collects the elementary identities for the two transparent definitions
`rotationConstant` and `onlyCriticalPeriods` that let the statements of §10.5 be read
literally: an S¹-invariant cylinder map does not depend on the circle coordinate
(p. 105), and the "sufficiently small ε > 0" of Lemma 10.5.4 is a positive radius
below which the time-one fixed points are exactly the critical points and are rest
points.  The mathematical content of §10.5 is stated in the Specs file.
-/
import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian

namespace ImplicitAtlas.Full.MC

section RotationConstant

variable {M : Type}

/-- An S¹-invariant cylinder map (p. 105: "S¹-invariant stable Floer trajectories")
is exactly a map independent of the first coordinate, i.e. `u t = u 0` as maps `ℝ → M`. -/
theorem rotationConstant_iff_forall (u : ℝ → ℝ → M) :
    rotationConstant u ↔ ∀ t : ℝ, u t = u 0 :=
  ⟨fun h t => funext (h t), fun h t s => congrFun (h t) s⟩

/-- Pointwise reformulation (the defining unfolding of `rotationConstant`). -/
theorem rotationConstant_iff_pointwise (u : ℝ → ℝ → M) :
    rotationConstant u ↔ ∀ t s : ℝ, u t s = u 0 s := Iff.rfl

/-- Every cylinder map independent of the circle coordinate is S¹-invariant. -/
theorem rotationConstant_const (v : ℝ → M) : rotationConstant (fun _t : ℝ => v) := fun _ _ => rfl

/-- S¹-invariance is preserved by reparametrising the circle coordinate (the S¹-action of
p. 105 acts on the first coordinate only). -/
theorem rotationConstant_precomp (u : ℝ → ℝ → M) (h : rotationConstant u) (φ : ℝ → ℝ) :
    rotationConstant (fun t s => u (φ t) s) := fun t s => (h (φ t) s).trans (h (φ 0) s).symm

/-- Reflection of the cylinder coordinate, used when a Morse line is reversed. -/
theorem rotationConstant_flip (u : ℝ → ℝ → M) (h : rotationConstant u) :
    rotationConstant (fun t s => u t (-s)) := fun t s => h t (-s)

/-- Two S¹-invariant cylinder maps whose restriction to `{0} × ℝ} agree are equal. -/
theorem rotationConstant_congr {u v : ℝ → ℝ → M} (hu : rotationConstant u) (hv : rotationConstant v)
    (huv : u 0 = v 0) : u = v := by
  have h1 : ∀ t, u t = u 0 := (rotationConstant_iff_forall u).mp hu
  have h2 : ∀ t, v t = v 0 := (rotationConstant_iff_forall v).mp hv
  funext t s
  rw [h1 t, h2 t, huv]

end RotationConstant

section OnlyCriticalPeriods

variable {M : Type}

/-- The admissible radii of a small-period statement can be shrunk. -/
theorem onlyCriticalPeriods.shrink {crit : Set M} {flow : ℝ → ℝ → M → M}
    (h : onlyCriticalPeriods crit flow) {δ : ℝ} (hle : δ ≤ h.choose) :
    ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ p : M, (flow ε 1 p = p ↔ p ∈ crit) ∧ (p ∈ crit → ∀ t : ℝ, flow ε t p = p) :=
  fun ε hε hεδ => h.choose_spec.2 ε hε (lt_of_lt_of_le hεδ hle)

/-- For a sufficiently small period the fixed-point set of the time-one map is exactly the
critical set (p. 105: "the time 1 Hamiltonian flow map of H has non-degenerate fixed
points, all of which are critical points of H"). -/
theorem onlyCriticalPeriods.fixedSet {crit : Set M} {flow : ℝ → ℝ → M → M}
    (h : onlyCriticalPeriods crit flow) {ε : ℝ} (hε : 0 < ε) (hεδ : ε < h.choose) :
    {p : M | flow ε 1 p = p} = crit :=
  Set.ext fun p => (h.choose_spec.2 ε hε hεδ p).1

/-- Critical points are rest points of the flow: they are fixed at every time. -/
theorem onlyCriticalPeriods.restPoints {crit : Set M} {flow : ℝ → ℝ → M → M}
    (h : onlyCriticalPeriods crit flow) {ε : ℝ} (hε : 0 < ε) (hεδ : ε < h.choose)
    {p : M} (hp : p ∈ crit) (t : ℝ) : flow ε t p = p :=
  (h.choose_spec.2 ε hε hεδ p).2 hp t

/-- Two admissible radii have a common smaller admissible radius (Lemma 10.5.4 uses one
ε that is simultaneously small for the Morse identification and for the
Salamon–Zehnder regularity). -/
theorem exists_common_radius {crit : Set M} {flow : ℝ → ℝ → M → M}
    (h : onlyCriticalPeriods crit flow) {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ h.choose ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ := by
  have hc : 0 < h.choose := h.choose_spec.1
  refine ⟨min (min h.choose δ₁) δ₂, by positivity, ?_, ?_, ?_⟩
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact min_le_right _ _

end OnlyCriticalPeriods

end ImplicitAtlas.Full.MC
