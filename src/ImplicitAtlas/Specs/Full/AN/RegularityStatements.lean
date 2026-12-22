import ImplicitAtlas.Specs.Full.AN.LinearizationRegularity

/-!
# Regularity in local models (Pardon B.1, Lemma B.5.2, C.1.6, C.4–C.5)

The predicates below are goals for the indicated geometric data. Merely choosing
linear maps, or a family of Banach sections, does not establish any of them.
The AN4-A ambient maps use all one-forms. For the geometric square one must
restrict the source and corestrict the target as in (B.5.7) and (C.5.2).
-/

noncomputable section
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Full.AN

section Local

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalSectionMap ι)
    (k : ℕ) (δb δm : ℝ) (R : WeightedBanachRealization F.X k δb δm)

/-- B.5.3, p. 145: compactness of the sum left after removing the connection.
This split is for the GW row. In Floer theory the limiting orbit term must
stay in the asymptotic operator; see also EL.LinearizedPerturbation. -/
def CompactLowerOrderTerms (L : LinearizationTerms F k δb δm R) : Prop :=
  IsCompactOperator (L.torsion + L.hamiltonian + L.intersection + L.covariant + L.perturbation)

/-- The Fredholm goal for the connection part of (B.5.8), expressed in the
AN4-A interface. The weight restriction is on the intended application. -/
def WeightedPrincipalPartFredholm (L : LinearizationTerms F k δb δm R) : Prop :=
  fredholmCondition L.connection

variable (Fw : R.Xs × F.P → R.Xt)
    {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (i : W →L[ℝ] R.Xs × F.P) (j : Y →L[ℝ] R.Xt)

/-- The lifting step of (B.5.9): ordinary right hand side implies ordinary
regularity of a weighted solution. This is a goal, not part of the square data. -/
def EllipticRegularityOfLinearization : Prop :=
  EllipticLifting D (linearizedOperator F k δb δm R Fw) i j

/-- Lemma B.5.2 as a comparison goal in the ambient AN4-A interface.
The bottom-to-top maps on both kernels and cokernels must be bijective. -/
def LocalLinearizationLemma (h : ∀ x, linearizedOperator F k δb δm R Fw (i x) = j (D x)) : Prop :=
  LinearizationFredholm D (linearizedOperator F k δb δm R Fw) i j h

variable (S : Submodule ℝ R.Xs) (G : ↥S × F.P → R.Xz)

/-- The tangency subspace and the actual (0,1)-valued germ. The constraints
are on all source classes with a tangent representative at the marks. -/
def RepresentsConstrainedSection {I : Type} (q : I → MarkedPoint F.X.S)
    (T : I → Submodule ℝ (ι → ℝ)) : Prop :=
  IsClosed (S : Set R.Xs) ∧
  (∀ x : R.Xs, x ∈ S ↔ ∃ ξ, R.relS x ξ ∧ satisfiesTangentConditions ξ q T) ∧
  ∀ᶠ a : ↥S × F.P in nhds 0, ∃ η, R.relZ (G a) η ∧ R.relT (Fw (a.1.val, a.2)) η

/-- B.5.8 on the actual (0,1)-row. Supply the principal operator A from the
geometric formula, including the limiting Hamiltonian part on main ends.
Compactness is required only of the remaining difference. -/
def ConstrainedPrincipalPart (A : ↥S × F.P →L[ℝ] R.Xz) : Prop :=
  DifferentiableAt ℝ G 0 ∧ fredholmCondition A ∧
    IsCompactOperator (fderiv ℝ G 0 - A) ∧ fredholmCondition (fderiv ℝ G 0)

/-- The geometric square for the restricted row. In C.4, the ordinary row
still carries the main-end weight. Only the bubble weights change. -/
def ConstrainedLinearizationComparison (u : W →L[ℝ] ↥S × F.P) (v : Y →L[ℝ] R.Xz) : Prop :=
  DifferentiableAt ℝ G 0 ∧
  ∃ h : ∀ x, fderiv ℝ G 0 (u x) = v (D x),
    EllipticLifting D (fderiv ℝ G 0) u v ∧ LinearizationFredholm D (fderiv ℝ G 0) u v h

/-- At a based solution, (B.5.10) and (C.5.9) in the weighted model:
the derivative is onto and the projection to E/E' is onto on its kernel. -/
def WeightedModelRegular {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (pr : F.P →L[ℝ] Q) : Prop :=
  G 0 = 0 ∧ DifferentiableAt ℝ G 0 ∧
    LinearizationRegular (fderiv ℝ G 0) (pr.comp (ContinuousLinearMap.snd ℝ ↥S F.P))

end Local

/-- Once the bubble spectrum has been identified with the integers
(EL.BubbleSpectrumClaim), the entire open interval of weights avoids it. -/
theorem bubbleWeight_not_integer {δ : ℝ} (h : δ ∈ Set.Ioo (0 : ℝ) 1) :
    δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
  rintro ⟨n, rfl⟩
  change (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 at h
  have h₀ : 0 < n := by exact_mod_cast h.1
  have h₁ : n < 1 := by exact_mod_cast h.2
  omega

section Regular

variable {W Y V Z Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem onto_iff_zero_classes (D : W →L[ℝ] Y) :
    Function.Surjective D ↔ ∀ q : Y ⧸ LinearMap.range D.toLinearMap, q = 0 := by
  constructor
  · intro hs q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hs y
  · intro h y
    exact (Submodule.Quotient.mk_eq_zero _).mp (h ((LinearMap.range D.toLinearMap).mkQ y))

/-- Transport (B.5.10)/(C.5.9) across the comparison square, with the same
obstruction quotient. Bijectivity on cokernels detects surjectivity and the
kernel map preserves the coefficient projection. -/
theorem regular_iff_of_linearizationFredholm (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z)
    (i : W →L[ℝ] V) (j : Y →L[ℝ] Z) (h : ∀ x, D' (i x) = j (D x))
    (pr : W →L[ℝ] Q) (pr' : V →L[ℝ] Q) (compat : ∀ x, pr' (i x) = pr x)
    (cmp : LinearizationFredholm D D' i j h) :
    LinearizationRegular D pr ↔ LinearizationRegular D' pr' := by
  obtain ⟨-, -, hk, hc, -⟩ := cmp
  unfold LinearizationRegular
  rw [onto_iff_zero_classes D, onto_iff_zero_classes D']
  apply and_congr
  · constructor
    · intro hq q
      obtain ⟨p, rfl⟩ := hc.2 q
      rw [hq p, map_zero]
    · intro hq p
      apply hc.1
      rw [map_zero]
      exact hq _
  · constructor
    · intro hp y
      obtain ⟨x, hx⟩ := hp y
      exact ⟨squareKernelMap D D' i j h x, (compat x.val).trans hx⟩
    · intro hp y
      obtain ⟨z, hz⟩ := hp y
      obtain ⟨x, rfl⟩ := hk.2 z
      exact ⟨x, (compat x.val).symm.trans hz⟩

end Regular

/-- B.1.8 or C.1.6, with the obstruction projection included in the target
and the section based at the given solution. -/
def RegularInModel {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (σ : LocalBanachSection W Z) : Prop :=
  σ.IsRegularAt

/-- The fixed-fibre, fixed-exponent order comparison for all sufficiently large orders. -/
def RegularityIndependentOfOrder {W : ℕ → Type*} {Z : Type*}
    [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)] [∀ k, CompleteSpace (W k)]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (σ : ∀ k, LocalBanachSection (W k) Z) (k₀ : ℕ) : Prop :=
  ∀ k l : ℕ, k₀ ≤ k → k₀ ≤ l → (RegularInModel (σ k) ↔ RegularInModel (σ l))

/-- B.1, pp. 137–138. Each admissible pair indexes the same geometric solution,
with potentially different domain and fibre. The real exponent is finite. -/
def LinearizationModelIndependent
    {W Z : ℕ → ℝ → Type*}
    [∀ k p, NormedAddCommGroup (W k p)] [∀ k p, NormedSpace ℝ (W k p)] [∀ k p, CompleteSpace (W k p)]
    [∀ k p, NormedAddCommGroup (Z k p)] [∀ k p, NormedSpace ℝ (Z k p)] [∀ k p, CompleteSpace (Z k p)]
    (σ : ∀ k p, evaluationOrder k 1 p → LocalBanachSection (W k p) (Z k p)) : Prop :=
  ∀ k p l q, ∀ hk : evaluationOrder k 1 p, ∀ hl : evaluationOrder l 1 q,
    RegularInModel (σ k p hk) ↔ RegularInModel (σ l q hl)

/-- The p=2 models of C.1.6 and C.4. Bubble weights are in (0,1);
main weights must also be below every orbit gap. Take the empty index type
when there are no main ends. -/
def WeightedRegularityIndependent {I : Type*} (gap : I → ℝ)
    {W Z : ℕ → ℝ → ℝ → Type*}
    [∀ k b m, NormedAddCommGroup (W k b m)] [∀ k b m, NormedSpace ℝ (W k b m)]
    [∀ k b m, CompleteSpace (W k b m)] [∀ k b m, NormedAddCommGroup (Z k b m)]
    [∀ k b m, NormedSpace ℝ (Z k b m)] [∀ k b m, CompleteSpace (Z k b m)]
    (σ : ∀ k b m, IsStandingOrder k → AdmissibleEndWeights gap b m →
      LocalBanachSection (W k b m) (Z k b m)) : Prop :=
  ∀ k b m l c n, ∀ hk : IsStandingOrder k, ∀ hb : AdmissibleEndWeights gap b m,
    ∀ hl : IsStandingOrder l, ∀ hc : AdmissibleEndWeights gap c n,
      RegularInModel (σ k b m hk hb) ↔ RegularInModel (σ l c n hl hc)

end ImplicitAtlas.Full.AN
end
