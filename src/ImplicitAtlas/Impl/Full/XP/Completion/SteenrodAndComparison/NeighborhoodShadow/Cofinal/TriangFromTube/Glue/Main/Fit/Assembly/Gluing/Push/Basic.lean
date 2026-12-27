import ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

/-!
# Pushout step for gluing one chart simplex

Given a complex `F` whose realization is embedded in `B` by `g`, a chart `e`, an affinely
independent `(n + 1)`-tuple of chart vertices `r`, and the affine subcomplex `F₁` of `F`
captured by the standard simplex `lin r '' stdSimplex`, the combinatorial `PLPushout`
hypothesis produces a finite vertex set `W` together with two complexes `Ga`, `Gb` and
vertex coordinates `a`, `b` whose realizations give the required `PushoutData`.

The only ingredients checked here are:
* `simplexComplex U = univ.powerset` is a complex (`IsComplex`);
* `real (simplexComplex U) = stdSimplex ℝ U`;
* `AffineIndependent ℝ r` makes `lin r` injective on `stdSimplex ℝ U`;
* `e ∘ g = lin p` on `real F₁` together with injectivity of `g` on `real F` makes `lin p`
  injective on `real F₁`.

References: J. H. C. Whitehead, *On C¹-complexes* (1940); Munkres, *Elementary Differential
Topology*, §9–§10; Rourke–Sanderson, *Introduction to PL Topology*, Ch. 2.
-/

open scoped Classical Manifold ContDiff Topology BigOperators

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Push

open ImplicitAtlas.Specs.Full.XP.TrfFitting
open ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

/-- The full simplicial complex on `U` (all subsets of `U`) is closed under taking subsets. -/
private lemma isComplex_simplexComplex (U : Type) [Fintype U] :
    IsComplex (simplexComplex U) := by
  intro A hA B hB
  simp only [simplexComplex, Finset.mem_powerset] at hA ⊢
  exact hB.trans hA

/-- The geometric realization of the full simplicial complex on `U` is the standard
simplex `stdSimplex ℝ U`. -/
private lemma real_simplexComplex (U : Type) [Fintype U] :
    real (simplexComplex U) = stdSimplex ℝ U := by
  ext w
  constructor
  · intro hw
    rw [real, Set.mem_iUnion₂] at hw
    obtain ⟨A, -, hwA⟩ := hw
    rw [stdSimplex]
    exact ⟨hwA.1, hwA.2.1⟩
  · intro hw
    rw [stdSimplex] at hw
    rw [real, Set.mem_iUnion₂]
    refine ⟨Finset.univ, ?_, ?_⟩
    · simp only [simplexComplex, Finset.mem_powerset]
      exact Finset.subset_univ _
    · exact ⟨hw.1, hw.2, fun v _ => Finset.mem_univ v⟩

/-- For affinely independent vertices `r`, the barycentric map `lin r` is injective on the
closed standard simplex. -/
private lemma injOn_lin_of_affineIndependent {U E : Type} [Fintype U]
    [AddCommGroup E] [Module ℝ E] {r : U → E} (hr : AffineIndependent ℝ r) :
    Set.InjOn (lin r) (stdSimplex ℝ U) := by
  intro w₁ hw₁ w₂ hw₂ h
  have hsum : ∑ i, (w₁ i - w₂ i) = 0 := by
    rw [Finset.sum_sub_distrib, hw₁.2, hw₂.2, sub_self]
  have hvec : ∑ i, (w₁ i - w₂ i) • r i = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => sub_smul (w₁ i) (w₂ i) (r i)),
      Finset.sum_sub_distrib]
    unfold lin at h
    rw [h, sub_self]
  have hzero := (affineIndependent_iff.1 hr) Finset.univ (fun i => w₁ i - w₂ i) hsum hvec
  funext i
  exact sub_eq_zero.1 (hzero i (Finset.mem_univ i))

/-- Step 1 of the gluing assembly: `PLPushout` yields the combinatorial pushout datum for
the complex `F` glued along `F₁` to the standard simplex complex on `Fin (n + 1)`. -/
theorem pushout_step : PushoutStep := by
  intro hPL B _ _ _ _ n _ _ V _ F g hi
  -- the standard simplex complex on `Fin (n + 1)` is a complex with realization
  -- `stdSimplex ℝ (Fin (n + 1))`
  have hH : IsComplex (simplexComplex (Fin (n + 1))) := isComplex_simplexComplex _
  have hreal : real (simplexComplex (Fin (n + 1))) = stdSimplex ℝ (Fin (n + 1)) :=
    real_simplexComplex _
  -- `lin r` is injective on the standard simplex because `r` is affinely independent
  have hinj_r : Set.InjOn (lin hi.r) (real (simplexComplex (Fin (n + 1)))) := by
    rw [hreal]
    exact injOn_lin_of_affineIndependent hi.r_ind
  -- `lin p` is injective on `real F₁`: `e ∘ g = lin p` there, `e` is injective on its
  -- source and `g` is injective on `real F ⊇ real F₁`
  have hinj_p : Set.InjOn (lin hi.p) (real hi.F₁) := by
    intro x hx y hy hxy
    have hxsrc : g x ∈ hi.e.source := (hi.F₁_affine x hx).1
    have hysrc : g y ∈ hi.e.source := (hi.F₁_affine y hy).1
    have hex : hi.e (g x) = hi.e (g y) := by
      rw [(hi.F₁_affine x hx).2, (hi.F₁_affine y hy).2]
      exact hxy
    have hgx : g x = g y := hi.e.injOn hxsrc hysrc hex
    have hsub : real hi.F₁ ⊆ real F := by
      intro z hz
      rw [real, Set.mem_iUnion₂] at hz ⊢
      obtain ⟨A, hA, hzA⟩ := hz
      exact ⟨A, hi.F₁_sub hA, hzA⟩
    exact hi.good.injOn (hsub hx) (hsub hy) hgx
  -- apply the pushout hypothesis to `F`, `F₁` and the standard simplex complex
  obtain ⟨W, hWfin, Ga, Gb, a, b, hca, hcb, hbij_a, hbij_b, hface_a, hface_b, hglue⟩ :=
    hPL n V (Fin (n + 1)) F hi.F₁ hi.p (simplexComplex (Fin (n + 1))) hi.r
      hi.good.complex hi.F₁_complex hi.F₁_sub hH hinj_p hinj_r
  exact ⟨W, hWfin, ⟨{
    Ga := Ga
    Gb := Gb
    a := a
    b := b
    complex_a := hca
    complex_b := hcb
    bij_a := hbij_a
    bij_b := hbij_b
    face_a := hface_a
    face_b := hface_b
    glue := hglue }⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Push

end
