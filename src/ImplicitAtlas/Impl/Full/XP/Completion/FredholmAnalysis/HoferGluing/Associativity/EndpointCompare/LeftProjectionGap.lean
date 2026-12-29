import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftSplit

/-!
# Left endpoint projection gap (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L_PROJ`)

Pure Hilbert-space algebra for the endpoint estimate of Pardon
arXiv:1309.2370v6, §C.13.5, (C.13.22)–(C.13.24), and Floer–Hofer [FH93, Thm. 10].

The iterated two-fold kernel element `F.leftIteratedEquiv x` and any orthogonal
projection `Ψ₀ x` of `F.G 0 x` onto the stabilized kernel lie in the same linear
subspace `stabilizedKernel (F.path 0).val (F.M 0).toLinearMap`, while
`F.G 0 x - Ψ₀ x` is orthogonal to that kernel for the sum inner product
`stdAuxInnerProduct D.n ⊕ F.inner 0`.  Pythagoras in this positive semidefinite
quadratic form gives the bound on `gluedL2Norm`.
-/

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftProjectionGap

private lemma sqform_nonneg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (inner : W →L[ℝ] W →L[ℝ] ℝ)
    (hnonneg : ∀ x, 0 ≤ inner x x) (x : Aux n × W) :
    0 ≤ (∑ i : Fin n, (x.1 i) ^ 2) + inner x.2 x.2 :=
  add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (x.1 i)) (hnonneg x.2)

private lemma gluedL2Norm_le_of_orth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (inner : W →L[ℝ] W →L[ℝ] ℝ)
    (hsymm : ∀ x z, inner x z = inner z x)
    (hnonneg : ∀ x, 0 ≤ inner x x)
    {a b : Aux n × W}
    (horth : (∑ i : Fin n, a.1 i * b.1 i) + inner a.2 b.2 = 0) :
    gluedL2Norm inner b ≤ gluedL2Norm inner (a - b) := by
  unfold gluedL2Norm
  apply Real.sqrt_le_sqrt
  have hinner : inner (a.2 - b.2) (a.2 - b.2) =
      inner a.2 a.2 + inner b.2 b.2 - 2 * inner a.2 b.2 := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    rw [hsymm b.2 a.2]
    ring
  have hsum : (∑ i : Fin n, ((a.1 - b.1) i) ^ 2) =
      (∑ i : Fin n, (a.1 i) ^ 2) + (∑ i : Fin n, (b.1 i) ^ 2)
        - 2 * (∑ i : Fin n, a.1 i * b.1 i) := by
    have h : ∀ i : Fin n, ((a.1 - b.1) i) ^ 2 =
        (a.1 i) ^ 2 + (b.1 i) ^ 2 - 2 * (a.1 i * b.1 i) := by
      intro i; simp [Pi.sub_apply]; ring
    rw [Finset.sum_congr rfl (fun i _ => h i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ i : Fin n, (b.1 i) ^ 2) + inner b.2 b.2 ≤
    (∑ i : Fin n, ((a.1 - b.1) i) ^ 2) + inner (a.2 - b.2) (a.2 - b.2)
  rw [hinner, hsum]
  have hqa : 0 ≤ (∑ i : Fin n, (a.1 i) ^ 2) + inner a.2 a.2 := sqform_nonneg inner hnonneg a
  linarith

theorem proved : EndpointLeftProjectionGapStep := by
  intro T p q r s k δ D
  refine ⟨(D.R₀ : ℝ) + 4, le_rfl, ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F hL1 hL2 hR2 hR1 Ψ₀ hP0 x
  set U : Aux D.n × F.W := Ψ₀ x with hU
  set V : Aux D.n × F.W :=
    ((F.leftIteratedEquiv x : stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :
      Aux D.n × F.W) with hV
  set G : Aux D.n × F.W := F.G 0 x with hG
  have hmem : V - U ∈ LinearMap.ker (stabilizedValue (F.path 0).val (F.M 0).toLinearMap) := by
    rw [hV, hU]
    exact Submodule.sub_mem _ (F.leftIteratedEquiv x).2 (hP0.mem x)
  have horth0 := hP0.ortho x ⟨V - U, hmem⟩
  have horth : (∑ i : Fin D.n, (G.1 - U.1) i * ((V - U).1 i)) +
      F.inner 0 (G.2 - U.2) ((V - U).2) = 0 := by
    rw [← hG, ← hU] at horth0
    simpa [stdAuxInnerProduct] using horth0
  have hmain := gluedL2Norm_le_of_orth (F.inner 0) (F.inner_symm 0) (F.inner_nonneg 0)
    (a := G - U) (b := V - U) horth
  have hdiff : (G - U) - (V - U) = G - V := by abel
  rw [hdiff] at hmain
  exact hmain

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftProjectionGap
