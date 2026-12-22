import Mathlib
import ImplicitAtlas.Specs.Full.AN.LocalSectionMap
import ImplicitAtlas.Specs.Full.EL.FredholmSquare

/-! # The linearization at a solution: Fredholm property, kernel/cokernel comparison, index, joint
regularity and kernel pregluing (Pardon Lemma B.5.2, (B.5.7)–(B.5.10); C.5.9–C.5.11)

Pardon, arXiv:1309.2370v6, pp. 144–146 (GW theory) and pp. 175–176 (Floer theory).

* `D_{α,y} = dF(0)` is the linearized operator (B.5.2), (C.5.3) of the local section map.
* **(B.5.7)** the commutative square between the weighted linearization `D'` and the unweighted
  linearization `D`; **Lemma B.5.2**: both are Fredholm, the induced maps `ker D → ker D'`,
  `coker D → coker D'` are bijective and the indices agree.  By EL04 `comparison_criterion` this
  reduces to the *elliptic regularity* lifting property, stated here as `EllipticLifting`; it is a
  conclusion to be proved for the concrete linearizations (AN4-C), never a hypothesis of a definition.
* **(B.5.10), (C.5.9)**: `K = ker D_{0,0}`; the point is regular iff `D_{0,0}` is onto and `K → E/E'`
  is onto, i.e. iff `v ↦ (D v, pr v)` is jointly surjective (the `jointRegular` of the parent card).
* **Definition C.5.2, (C.5.10)–(C.5.11)**: the pregluing of kernel vectors on the bubble and main necks.
-/

open MeasureTheory ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Full.AN

noncomputable section

section Square

variable {W Y V Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Lemma B.5.2 (B.5.7)–(B.5.9)**: for the commutative square `D' ∘ i = j ∘ D` (`h`), the unweighted
linearization `D` and the weighted linearization `D'` are Fredholm, the induced maps on kernels and
cokernels (EL04 `squareKernelMap`, `squareCokernelMap`) are bijective, and the indices agree. -/
def LinearizationFredholm (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) : Prop :=
  fredholmCondition D ∧ fredholmCondition D' ∧
    Function.Bijective (squareKernelMap D D' i j h) ∧
    Function.Bijective (squareCokernelMap D D' i j h) ∧ operatorIndex D = operatorIndex D'

/-- **(B.5.10), (C.5.9)**: the kernel `K = ker D_{0,0}` maps onto the obstruction space `E/E'` under
the projection `pr` of the perturbation coefficients (the second condition of regularity). -/
def KernelProjectionSurjective (D : W →L[ℝ] Y) (pr : W →L[ℝ] Z) : Prop :=
  Function.Surjective (fun v : ↥(LinearMap.ker D.toLinearMap) => pr (v : W))

/-- **(B.5.10), (C.5.9)**: `(0, 0, u₀, {xᵢ⁰}, e₀) ∈ M̄(X)^reg` iff the linearization `D_{0,0}` is onto
and its kernel `K` maps onto `E/E'` under the projection of the perturbation coefficients. -/
def LinearizationRegular (D : W →L[ℝ] Y) (pr : W →L[ℝ] Z) : Prop :=
  Function.Surjective D ∧ KernelProjectionSurjective D pr

/-- The two conditions of (B.5.10), (C.5.9) are the joint surjectivity of `v ↦ (D v, pr v)`:
a solution of `D v = y, pr v = z` is `v = v₁ + κ` with `D v₁ = y` and `κ ∈ K` mapping to `z − pr v₁`. -/
theorem surjective_pair_iff (D : W →L[ℝ] Y) (pr : W →L[ℝ] Z) :
    Function.Surjective (fun v : W => (D v, pr v)) ↔
      (Function.Surjective D ∧ KernelProjectionSurjective D pr) := by
  constructor
  · intro h
    refine ⟨fun y => ?_, fun z => ?_⟩
    · obtain ⟨v, hv⟩ := h (y, 0)
      exact ⟨v, congrArg Prod.fst hv⟩
    · obtain ⟨v, hv⟩ := h (0, z)
      refine ⟨⟨v, ?_⟩, congrArg Prod.snd hv⟩
      have hv1 : D v = 0 := congrArg Prod.fst hv
      simpa [LinearMap.mem_ker] using hv1
  · rintro ⟨hD, hpr⟩ ⟨y, z⟩
    obtain ⟨v, hv⟩ := hD y
    obtain ⟨k, hk⟩ := hpr (z - pr v)
    have hk' : pr (k : W) = z - pr v := hk
    have hkD : D (k : W) = 0 := by simpa [LinearMap.mem_ker] using k.2
    refine ⟨v + (k : W), ?_⟩
    show (D (v + (k : W)), pr (v + (k : W))) = (y, z)
    rw [map_add D, hkD, add_zero, hv, map_add pr, hk', add_sub_cancel]

/-- The **elliptic regularity** input of the proof of Lemma B.5.2 (p. 146): if `D' ξ = η` with
`ξ ∈ W^{k,2,δ}` and `η ∈ W^{k−1,2}` then `ξ ∈ W^{k,2}` — in the square (B.5.7), `D' ξ ∈ range j →
ξ ∈ range i`.  This is the hypothesis `lift` of EL04 `comparison_criterion`; for the concrete
linearizations it is a conclusion to be proved (AN4-C `EllipticRegularityOfLinearization`). -/
def EllipticLifting (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z) : Prop :=
  ∀ x : V, D' x ∈ Set.range j → x ∈ Set.range i

/-- Comparison from elliptic regularity (the argument of p. 146): injective vertical maps, dense `j`,
Fredholm unweighted and weighted operators and the lifting property give Lemma B.5.2. -/
theorem linearizationFredholm_of_lift (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hdense : DenseRange j) (hD : fredholmCondition D) (hD' : fredholmCondition D')
    (lift : EllipticLifting D D' i j) : LinearizationFredholm D D' i j h := by
  obtain ⟨hk, hc, hidx⟩ := comparison_criterion D D' i j h hi hj hdense hD hD' lift
  exact ⟨hD, hD', hk, hc, hidx⟩

end Square

section Pregluing

variable {T V X : Type} [AddCommGroup T] [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X]

/-- The data of **Definition C.5.2, (C.5.10)–(C.5.11)**: the pregluing of a kernel vector `κ ∈ K =
ker D_{0,0,0}` on the bubble necks `S¹ × [0, 6S]` and the main necks `S¹ × [N, 6S − N]`.  The vector
`κ_α` is `κ` off the necks, the parallel transport of `κ` to `u_α` on the neck, blended by the cutoff
(C.3.2) with the node vector `κ(n₀⁰)` on a bubble neck and with the asymptotic value `0` of `κ` on a
main neck — the construction of B.3.5 / C.3.5 (`pregluedBubbleField`, `pregluedMainField` of AN02)
with the data of the Floer theory (`T = S¹`). -/
structure PregluedKernelData (T V X : Type) [AddCommGroup T] [TopologicalSpace T] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace X] where
  /-- The pregluing chart (exponential map over the neck coordinate and parallel transport). -/
  C : PregluingChart T V X
  /-- The cutoff `χ` of C.3.2. -/
  χ : PregluingCutoff
  /-- The neck length `S` (bubble neck `[0, 6S]`). -/
  S : ℝ
  /-- The truncation `N` of the main neck `[N, 6S − N]`. -/
  N : ℝ
  /-- The seam parameter `θ` of the bubble neck. -/
  θ : T
  /-- The parallel transport family. -/
  PT : T → V → V → V →ₗ[ℝ] V
  /-- The maps `u_0` and `u_α` on the two sides of the neck. -/
  u : ℝ × T → V
  u' : ℝ × T → V
  /-- The kernel vector `κ` on the main part, its translate `κ'` on the second end, and the node
  vector `κ(n₀⁰)` (the value of `κ` at the bubble node, (C.5.10)); on a main neck the corresponding
  constant is `0`, the asymptotic value of `κ` in the main ends (C.5.11), (C.6.4). -/
  ξ : ℝ × T → V
  ξ' : ℝ × T → V
  ξn : V
  /-- The base map for the transport. -/
  U : ℝ × T → V

/-- The preglued kernel vector `κ_α` on the bubble neck, (C.5.10). -/
def PregluedKernelData.bubbleVector (D : PregluedKernelData T V X) (q : ℝ × T) : V :=
  pregluedBubbleField D.χ.χ D.S D.θ D.PT D.u D.u' D.ξ D.ξ' D.ξn D.U q

/-- The preglued kernel vector `κ_α` on the main neck, (C.5.11): the constant in the middle of the
neck is `0`, the asymptotic value of `κ` in a main end. -/
def PregluedKernelData.mainVector (D : PregluedKernelData T V X) (q : ℝ × T) : V :=
  pregluedMainField D.χ.χ D.S D.PT D.u D.u' D.ξ D.ξ' 0 D.U q

/-- The conclusions of **(C.5.10)–(C.5.11)** on the preglued kernel vector: it is linear in
`(κ, κ', κ(n₀⁰))`, continuous through the exponential map on the closed necks, coincides with `κ`
for `s ≤ S − 1` and with `κ(t', s')` at the seam point for `5S + 1 ≤ s` (away from the necks). -/
def PregluedKernelVector (D : PregluedKernelData T V X) : Prop :=
  PregluedBubbleFieldLinear D.χ D.S D.θ D.PT D.u D.u' D.U ∧
    PregluedMainFieldLinear D.χ D.S D.PT D.u D.u' D.U ∧
    PregluedBubbleFieldContinuous D.C D.χ D.S D.θ D.PT D.u D.u' D.ξ D.ξ' D.ξn D.U ∧
    PregluedMainFieldContinuous D.C D.χ D.N D.S D.PT D.u D.u' D.ξ D.ξ' 0 D.U ∧
    Set.EqOn D.bubbleVector D.ξ {q : ℝ × T | q.1 ≤ D.S - 1} ∧
    Set.EqOn D.mainVector D.ξ {q : ℝ × T | q.1 ≤ D.S - 1} ∧
    Set.EqOn D.bubbleVector (fun q => D.ξ' (bubbleSeamPoint D.S D.θ q))
      {q : ℝ × T | 5 * D.S + 1 < q.1} ∧
    Set.EqOn D.mainVector (fun q => D.ξ' (mainSeamPoint D.S q)) {q : ℝ × T | 5 * D.S + 1 < q.1}

end Pregluing

end
end ImplicitAtlas.Full.AN
