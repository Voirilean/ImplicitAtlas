import Mathlib
import ImplicitAtlas.Specs.Full.EL.SobolevBundle

/-!
# Fredholm operators, index, and commutative squares (Pardon, Lemma B.5.2, (B.5.7)–(B.5.9))

Pardon, arXiv:1309.2370v6, Lemma B.5.2 (pp. 145–146) and the remark on p. 174 for the Floer
analogue.  The commutative square (B.5.7) has the unweighted operator `D` on the bottom, the
weighted operator `D'` on the top, and vertical inclusions `i : W → V`, `j : Y → Z`.

* `fredholmCondition`, `operatorIndex`: closed range, finite dimensional kernel and cokernel, and
  `dim ker - dim coker`, for bounded linear operators between real normed spaces.
* `fredholmCondition_iff_isFredholmOperator`: agreement with EL02's `IsFredholmOperator`.
* `squareKernelMap`, `squareCokernelMap`: the maps induced on kernels and cokernels by a
  commutative square, with their representative formulas.
* `operatorIndex_eq_of_squareMaps_bijective`: bijectivity of both induced maps gives equality of
  the integer indices (no isomorphism is assumed).
* `squareMaps_bijective_of_lift`, `comparison_criterion`: the comparison criterion of p. 146.  The
  last ingredient (`lift`: `D' x ∈ range j → x ∈ range i`) is a *hypothesis*; for concrete operators
  it is the elliptic-regularity step of Lemma B.5.2 and is to be proved by the parent card.  No
  commutative square gives an isomorphism by itself.
* `CompactPerturbationStable`, `FiniteDimensionalExtensionStable`,
  `ClosedFiniteCodimRestrictionStable`: the exact statements, over real Banach spaces, of the
  standard stability facts used in the proof of B.5.2 (compact terms from Lemma B.5.1, forgetting
  the finite dimensional summand `E`, passing between `C` and its normalization `C̃`).  They are
  stated as propositions to be proved, never assumed.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

section Definitions

variable {W Y V Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A bounded linear operator has closed range, finite dimensional kernel and finite dimensional
cokernel. -/
def fredholmCondition (D : W →L[ℝ] Y) : Prop :=
  IsClosed (Set.range D) ∧ FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) ∧
    FiniteDimensional ℝ (Y ⧸ LinearMap.range D.toLinearMap)

/-- The integer index `dim ker D - dim coker D`. -/
def operatorIndex (D : W →L[ℝ] Y) : ℤ :=
  (Module.finrank ℝ ↥(LinearMap.ker D.toLinearMap) : ℤ) -
    (Module.finrank ℝ (Y ⧸ LinearMap.range D.toLinearMap) : ℤ)

/-- `fredholmCondition` is EL02's `IsFredholmOperator`. -/
theorem fredholmCondition_iff_isFredholmOperator (D : W →L[ℝ] Y) :
    fredholmCondition D ↔ IsFredholmOperator D := by
  have e : (LinearMap.range (D : W →ₗ[ℝ] Y) : Set Y) = Set.range D := LinearMap.range_coe _
  unfold fredholmCondition IsFredholmOperator
  rw [e]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

/-- The kernel of the bottom row maps to the kernel of the top row by the left vertical map. -/
def squareKernelMap (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) :
    LinearMap.ker D.toLinearMap →ₗ[ℝ] LinearMap.ker D'.toLinearMap :=
  i.toLinearMap.restrict (fun x hx => by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    rw [h, hx, map_zero])

theorem squareKernelMap_val (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) (x : ↥(LinearMap.ker D.toLinearMap)) :
    (squareKernelMap D D' i j h x).val = i x.val := rfl

/-- The cokernel of the bottom row maps to the cokernel of the top row by the right vertical
map. -/
def squareCokernelMap (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) :
    (Y ⧸ LinearMap.range D.toLinearMap) →ₗ[ℝ] (Z ⧸ LinearMap.range D'.toLinearMap) :=
  Submodule.mapQ (LinearMap.range D.toLinearMap) (LinearMap.range D'.toLinearMap) j.toLinearMap
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨i x, h x⟩)

theorem squareCokernelMap_mk (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) (y : Y) :
    squareCokernelMap D D' i j h ((LinearMap.range D.toLinearMap).mkQ y) =
      (LinearMap.range D'.toLinearMap).mkQ (j y) := rfl

/-- If both maps induced by a commutative square are bijective, the integer indices agree.
No isomorphism is assumed: the equality uses the two induced bijections only. -/
theorem operatorIndex_eq_of_squareMaps_bijective (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z)
    (i : W →L[ℝ] V) (j : Y →L[ℝ] Z) (h : ∀ x, D' (i x) = j (D x))
    (hk : Function.Bijective (squareKernelMap D D' i j h))
    (hc : Function.Bijective (squareCokernelMap D D' i j h)) :
    operatorIndex D = operatorIndex D' := by
  unfold operatorIndex
  rw [(LinearEquiv.ofBijective _ hk).finrank_eq, (LinearEquiv.ofBijective _ hc).finrank_eq]

end Definitions

section Comparison

variable {W Y V Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A dense subspace and a closed subspace of finite codimension span the whole space. -/
theorem sup_eq_top_of_dense_of_closed_finiteCodim (N : Submodule ℝ Z) (hN : IsClosed (N : Set Z))
    [FiniteDimensional ℝ (Z ⧸ N)] (S : Submodule ℝ Z) (hS : Dense (S : Set Z)) : S ⊔ N = ⊤ := by
  haveI : IsClosed (N : Set Z) := hN
  have hcont : Continuous N.mkQ := continuous_quot_mk
  have hrange : DenseRange N.mkQ := (Submodule.mkQ_surjective N).denseRange
  have hdense : Dense (N.mkQ '' (S : Set Z)) := hrange.dense_image hcont hS
  have hclosed : IsClosed (N.mkQ '' (S : Set Z)) := by
    have := Submodule.closed_of_finiteDimensional (S.map N.mkQ)
    simpa using this
  have huniv : N.mkQ '' (S : Set Z) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact hdense.closure_eq
  rw [eq_top_iff]
  intro z _
  have hz : N.mkQ z ∈ N.mkQ '' (S : Set Z) := by rw [huniv]; trivial
  obtain ⟨s, hs, hsz⟩ := hz
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hsz
  have hn : z - s ∈ N := by
    have := N.neg_mem hsz
    simpa using this
  exact Submodule.mem_sup.mpr ⟨s, hs, z - s, hn, by abel⟩

variable (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
  (h : ∀ x, D' (i x) = j (D x))

/-- The kernel map is injective as soon as the left vertical map is. -/
theorem squareKernelMap_injective (hi : Function.Injective i) :
    Function.Injective (squareKernelMap D D' i j h) := by
  intro x y hxy
  apply Subtype.ext
  exact hi (congrArg Subtype.val hxy)

/-- The kernel map is surjective when the right vertical map is injective and a solution of
`D' x = j y` always lies in the image of `i` (the lifting property of p. 146). -/
theorem squareKernelMap_surjective (hj : Function.Injective j)
    (lift : ∀ x : V, D' x ∈ Set.range j → x ∈ Set.range i) :
    Function.Surjective (squareKernelMap D D' i j h) := by
  rintro ⟨x, hx⟩
  have hx0 : D' x = 0 := hx
  obtain ⟨w, rfl⟩ := lift x ⟨0, by rw [map_zero, hx0]⟩
  have hw : D w = 0 := by
    apply hj
    rw [← h, map_zero]
    exact hx0
  exact ⟨⟨w, hw⟩, rfl⟩

/-- The cokernel map is surjective when the top row has closed range of finite codimension and the
right vertical map has dense range. -/
theorem squareCokernelMap_surjective (hD' : fredholmCondition D') (hdense : DenseRange j) :
    Function.Surjective (squareCokernelMap D D' i j h) := by
  obtain ⟨hclosed, -, hfin⟩ := hD'
  have hs : Dense ((LinearMap.range j.toLinearMap : Submodule ℝ Z) : Set Z) := by
    have e : ((LinearMap.range j.toLinearMap : Submodule ℝ Z) : Set Z) = Set.range j :=
      LinearMap.range_coe _
    rw [e]
    exact hdense
  have htop := sup_eq_top_of_dense_of_closed_finiteCodim (LinearMap.range D'.toLinearMap)
    (by simpa using hclosed) (LinearMap.range j.toLinearMap) hs
  intro q
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  have hz : z ∈ LinearMap.range j.toLinearMap ⊔ LinearMap.range D'.toLinearMap := by
    rw [htop]; trivial
  obtain ⟨a, ⟨y, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
  refine ⟨(LinearMap.range D.toLinearMap).mkQ y, ?_⟩
  rw [squareCokernelMap_mk]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  simpa using Submodule.neg_mem _ hb

/-- The cokernel map is injective when the right vertical map is injective and solutions of
`D' x = j y` lie in the image of `i`. -/
theorem squareCokernelMap_injective (hj : Function.Injective j)
    (lift : ∀ x : V, D' x ∈ Set.range j → x ∈ Set.range i) :
    Function.Injective (squareCokernelMap D D' i j h) := by
  intro a b hab
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective _ b
  rw [squareCokernelMap_mk, squareCokernelMap_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq] at hab
  obtain ⟨x, hx⟩ := hab
  have hDx : D' x = j (y - y') := by simpa using hx
  obtain ⟨w, rfl⟩ := lift x ⟨y - y', hDx.symm⟩
  have : y - y' = D w := by
    apply hj
    rw [← hDx, h]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact ⟨w, by simpa using this.symm⟩

/-- **Comparison criterion of p. 146 (minimal hypotheses).**  If both vertical maps are injective,
the right one has dense range, the top row has closed range of finite codimension, and every
solution of `D' x = j y` lies in the image of `i`, then both induced maps are bijective. -/
theorem squareMaps_bijective_of_lift (hi : Function.Injective i) (hj : Function.Injective j)
    (hdense : DenseRange j) (hD' : fredholmCondition D')
    (lift : ∀ x : V, D' x ∈ Set.range j → x ∈ Set.range i) :
    Function.Bijective (squareKernelMap D D' i j h) ∧
      Function.Bijective (squareCokernelMap D D' i j h) :=
  ⟨⟨squareKernelMap_injective D D' i j h hi, squareKernelMap_surjective D D' i j h hj lift⟩,
    ⟨squareCokernelMap_injective D D' i j h hj lift,
      squareCokernelMap_surjective D D' i j h hD' hdense⟩⟩

/-- **Lemma B.5.2, comparison criterion, in the form stated on p. 146**: vertical maps injective,
right map dense, both rows Fredholm and the lifting property (`D' x` in the image of `j` forces
`x` in the image of `i`) give bijective induced maps on kernels and cokernels, hence equal
indices.  The lifting property is a hypothesis: it is proved by the parent card for the concrete
operators, and is not a consequence of commutativity. -/
theorem comparison_criterion (hi : Function.Injective i) (hj : Function.Injective j)
    (hdense : DenseRange j) (_hD : fredholmCondition D) (hD' : fredholmCondition D')
    (lift : ∀ x : V, D' x ∈ Set.range j → x ∈ Set.range i) :
    Function.Bijective (squareKernelMap D D' i j h) ∧
      Function.Bijective (squareCokernelMap D D' i j h) ∧ operatorIndex D = operatorIndex D' := by
  obtain ⟨hk, hc⟩ := squareMaps_bijective_of_lift D D' i j h hi hj hdense hD' lift
  exact ⟨hk, hc, operatorIndex_eq_of_squareMaps_bijective D D' i j h hk hc⟩

end Comparison

section Statements

/-- **Stability under compact perturbations** (real Banach spaces): if `D` is Fredholm and `K` is a
compact operator, then `D + K` is Fredholm of the same index.  A statement to be proved; the
Fredholm property of `D` is a hypothesis. -/
def CompactPerturbationStable : Prop :=
  ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D K : W →L[ℝ] Y),
    fredholmCondition D → IsCompactOperator K →
      fredholmCondition (D + K) ∧ operatorIndex (D + K) = operatorIndex D

/-- **Finite dimensional extension of the domain** (forgetting the summand `E`): if `D` is Fredholm
and `A` maps a finite dimensional space `F` into the target, then `D ⊕ A : W × F → Y` is Fredholm
of index `index D + dim F`.  A statement to be proved. -/
def FiniteDimensionalExtensionStable : Prop :=
  ∀ (W Y F : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : W →L[ℝ] Y) (A : F →L[ℝ] Y), fredholmCondition D →
      fredholmCondition (D.coprod A) ∧
        operatorIndex (D.coprod A) = operatorIndex D + (Module.finrank ℝ F : ℤ)

/-- **Restriction to a closed subspace of finite codimension** (`C` inside its normalization `C̃`):
the restriction of a Fredholm operator to such a subspace is Fredholm, and the index drops by the
codimension.  A statement to be proved. -/
def ClosedFiniteCodimRestrictionStable : Prop :=
  ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (D : W →L[ℝ] Y) (W₀ : Submodule ℝ W), IsClosed (W₀ : Set W) →
      FiniteDimensional ℝ (W ⧸ W₀) → fredholmCondition D →
        fredholmCondition (D.comp W₀.subtypeL) ∧
          operatorIndex (D.comp W₀.subtypeL) = operatorIndex D - (Module.finrank ℝ (W ⧸ W₀) : ℤ)

end Statements

end ImplicitAtlas.Full.EL
end
