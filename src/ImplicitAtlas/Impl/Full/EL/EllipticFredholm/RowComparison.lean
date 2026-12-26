import ImplicitAtlas.Specs.Full.EL.EllipticFredholm

/-!
# Reduction of the assembled comparison to its geometric inputs
(Pardon, Lemma B.5.2, pp. 145–146; C.4 p. 174)

The statement `EllipticFredholmComparison` of `Specs/Full/EL/EllipticFredholm.lean` is a statement
to be proved.  Here we prove the formal part of its proof, which uses nothing but
`comparison_criterion` (EL04V): given the *geometric inputs* below, the conclusion
`RowComparisonConclusion` follows.  The inputs are exactly the facts which remain to be proved for
the concrete operators and are not hypotheses of any theorem of the specification:

* compatibility of the evaluations of the two rows with the vertical map `incS`
  (uniqueness of continuous representatives, `IsPointValue`);
* compatibility `hFT` of the finite dimensional terms with `incT` and that they lie in the image of
  `incT` (core forms belong to the ordinary target);
* the lifting `NodalLifting` (node removability, (B.5.9));
* the Fredholm property of both full rows (elliptic regularity on the compact normalization,
  [LM85] on the cylindrical ends, compact perturbation, finite dimensional extension and finite
  codimensional restriction).

Nothing is derived from commutativity alone: the lifting hypothesis is used to conclude surjectivity
on the kernels and injectivity on the cokernels.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)

section Rows

variable {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value of a full row. -/
theorem fullRow_apply (D : X →L[ℝ] Y) (S : Submodule ℝ X) (Φ : X × L.E →L[ℝ] Y)
    (z : ↥S × L.E) : fullRow L D S Φ z = D z.1.1 + Φ (z.1.1, z.2) := rfl

/-- The first component of the vertical map on the full rows. -/
theorem fullInclusion_fst (i : X →L[ℝ] V) (S : Submodule ℝ X) (S' : Submodule ℝ V)
    (h : ∀ x ∈ S, i x ∈ S') (z : ↥S × L.E) :
    ((fullInclusion L i S S' h z).1 : V) = i z.1.1 := rfl

/-- The vertical map is the identity on the summand `E`. -/
theorem fullInclusion_snd (i : X →L[ℝ] V) (S : Submodule ℝ X) (S' : Submodule ℝ V)
    (h : ∀ x ∈ S, i x ∈ S') (z : ↥S × L.E) : (fullInclusion L i S S' h z).2 = z.2 := rfl

/-- The vertical map of the full rows is injective as soon as `i` is. -/
theorem fullInclusion_injective (i : X →L[ℝ] V) (S : Submodule ℝ X) (S' : Submodule ℝ V)
    (h : ∀ x ∈ S, i x ∈ S') (hi : Function.Injective i) :
    Function.Injective (fullInclusion L i S S' h) := by
  intro z w hzw
  have h1 : i z.1.1 = i w.1.1 := congrArg (fun p => ((p.1 : ↥S') : V)) hzw
  have h2 : z.2 = w.2 := by
    have := congrArg Prod.snd hzw
    exact this
  exact Prod.ext (Subtype.ext (hi h1)) h2

/-- On the subspace of vanishing finite dimensional summand the full row is the restriction of
`D`. -/
theorem fullRow_zero_snd (D : X →L[ℝ] Y) (S : Submodule ℝ X) (Φ : X × L.E →L[ℝ] Y)
    (x : ↥S) (hΦ : Φ (x.1, 0) = 0) : fullRow L D S Φ (x, 0) = D x.1 := by
  rw [fullRow_apply, hΦ, add_zero]

end Rows

section Evaluations

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : Type} {rep : X → T → Prop} {trace : T → SectionFamily L.data.A ι × (L.data.E → ι → ℝ)}
  {I : Type} {n : I → RowNode L.data}

/-- Membership in the constrained subspace: matching in the common fibre at the nodes and the
tangent conditions at the marked points. -/
theorem RowEvaluations.mem_subspace_iff (E : RowEvaluations L X rep trace n) (x : X) :
    x ∈ E.subspace ↔
      (∀ i, Matrix.mulVec (n i).glue (E.plus i x) = E.minus i x) ∧
        ∀ j, E.marks.ev j x ∈ L.tangent j := Iff.rfl

end Evaluations

section Reduction

variable {k : ℕ} {δb δm : ℝ}

/-- **Lemma B.5.2 (formal part).**  Let `R` be a comparison realization, `EO`, `EW` evaluations of
the two rows at the same nodes, and `FO`, `FW` the finite dimensional terms.  If the evaluations and
the finite dimensional terms are compatible with the vertical maps, the finite dimensional terms of the
weighted row lie in the image of `incT`, the lifting `NodalLifting` holds, and both full rows are
Fredholm, then the full rows are compared as in `RowComparisonConclusion`: the constrained subspaces
correspond, the square commutes, the induced maps on kernels and cokernels are bijective and the
indices agree. -/
theorem comparison_of_geometric_inputs (R : ComparisonRealization L.data k δb δm) {I : Type}
    {n : I → RowNode L.data}
    (EO : RowEvaluations L R.XsOrd (ordRep L k δb δm R) (ordinaryTrace L.data) n)
    (EW : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n)
    (FO : FiniteTermMap L R.relTOrd (incTgtRep L.data) EO.marks.evCross)
    (FW : FiniteTermMap L R.relTW (fun η => η) EW.marks.evCross)
    (hP : ∀ i x, EW.plus i (R.incS x) = EO.plus i x)
    (hM : ∀ i x, EW.minus i (R.incS x) = EO.minus i x)
    (hQ : ∀ j x, EW.marks.ev j (R.incS x) = EO.marks.ev j x)
    (hFT : ∀ x b, FW.toFun (R.incS x, b) = R.incT (FO.toFun (x, b)))
    (hFR : ∀ y b, FW.toFun (y, b) ∈ Set.range R.incT)
    (hlift : NodalLifting L k δb δm R)
    (hfredO : fredholmCondition (fullRow L R.opOrd EO.subspace FO.toFun))
    (hfredW : fredholmCondition (fullRow L R.opW EW.subspace FW.toFun)) :
    RowComparisonConclusion R EO EW FO FW := by
  have hiff : ∀ x, R.incS x ∈ EW.subspace ↔ x ∈ EO.subspace := by
    intro x
    rw [RowEvaluations.mem_subspace_iff, RowEvaluations.mem_subspace_iff]
    simp only [hP, hM, hQ]
  have hsub : ∀ x ∈ EO.subspace, R.incS x ∈ EW.subspace := fun x hx => (hiff x).2 hx
  have h : ∀ z, fullRow L R.opW EW.subspace FW.toFun
      (fullInclusion L R.incS EO.subspace EW.subspace hsub z) =
        R.incT (fullRow L R.opOrd EO.subspace FO.toFun z) := by
    intro z
    show R.opW (R.incS z.1.1) + FW.toFun (R.incS z.1.1, z.2) =
      R.incT (R.opOrd z.1.1 + FO.toFun (z.1.1, z.2))
    rw [R.commute, hFT, map_add]
  have hlift' : ∀ z : ↥EW.subspace × L.E,
      fullRow L R.opW EW.subspace FW.toFun z ∈ Set.range R.incT →
        z ∈ Set.range (fullInclusion L R.incS EO.subspace EW.subspace hsub) := by
    intro z hz
    obtain ⟨t, ht⟩ := hz
    obtain ⟨t', ht'⟩ := hFR z.1.1 z.2
    have ht2 : R.opW z.1.1 + FW.toFun (z.1.1, z.2) = R.incT t := ht.symm
    have hop : R.opW z.1.1 ∈ Set.range R.incT := by
      refine ⟨t - t', ?_⟩
      rw [map_sub, ← ht2, ht']
      abel
    obtain ⟨x, hx⟩ := hlift z.1.1 hop
    have hmem : x ∈ EO.subspace := by
      refine (hiff x).1 ?_
      rw [hx]
      exact z.1.2
    exact ⟨(⟨x, hmem⟩, z.2), Prod.ext (Subtype.ext hx) rfl⟩
  obtain ⟨hk, hc, hidx⟩ := comparison_criterion (fullRow L R.opOrd EO.subspace FO.toFun)
    (fullRow L R.opW EW.subspace FW.toFun)
    (fullInclusion L R.incS EO.subspace EW.subspace hsub) R.incT h
    (fullInclusion_injective L R.incS EO.subspace EW.subspace hsub R.incS_injective)
    R.incT_injective R.incT_dense hfredO hfredW hlift'
  exact ⟨hfredO, hfredW, hsub, h, hk, hc, hidx⟩

end Reduction

section Weights

variable (D : CylindricalEllipticData ι) (δb δm : ℝ) (e : D.E)

/-- On a main end the ordinary model keeps the main weight: the weighted and the ordinary rows are
compared with the same exponent `δ_m` (below the spectral gap), and only the bubble ends are
replaced.  (Pardon C.4, p. 174: the placement of weights in the bubble ends/necks.) -/
theorem ordinaryEndModel_main (m : MainOrbitData ι) (h : (D.endData e).spectral = .main m) :
    ordinaryEndModel D δb δm e = some (D.endWeight δb δm e) := by
  unfold ordinaryEndModel CylindricalEllipticData.endWeight
  simp [h, comparisonWeights, EndSpectralData.weight]

/-- On a bubble end the ordinary model is the disc `W^{k,2}(D²)`: no cylinder, no exponent. -/
theorem ordinaryEndModel_bubble (J : Matrix ι ι ℝ) (A : OrbitOperator (EuclideanSpace ℝ ι))
    (h : (D.endData e).spectral = .bubble J A) : ordinaryEndModel D δb δm e = none := by
  unfold ordinaryEndModel
  simp [h, comparisonWeights]

end Weights

section Projections

/-- The assembled analysis contains the assembled comparison. -/
theorem EllipticFredholmAnalysis.comparison (h : EllipticFredholmAnalysis) :
    EllipticFredholmComparison := h.2.2.2.2.2.2.2.2

/-- The assembled analysis contains the local estimates and node removability. -/
theorem EllipticFredholmAnalysis.local (h : EllipticFredholmAnalysis) :
    LocalEllipticAnalysis := h.1

/-- The assembled analysis contains the Fredholm property of the cylindrical rows. -/
theorem EllipticFredholmAnalysis.cylindrical (h : EllipticFredholmAnalysis) :
    CylindricalEllipticAnalysis := h.2.2.1

end Projections

end ImplicitAtlas.Full.EL
end
