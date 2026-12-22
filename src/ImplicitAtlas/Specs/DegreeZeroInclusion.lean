import ImplicitAtlas.Specs.DegreeZeroPresheaf
import ImplicitAtlas.Specs.PresheafTruncation

/-!
# The natural embedding of degree-zero cohomology into the canonical truncation

Pardon, arXiv:1309.2370, Proposition A.5.4, equation (A.5.3), third arrow (p. 125): the map of
coefficient K-presheaves `[H⁰F⁰ → ⋯ → H^n F^n] → [τ_{≥0}F⁰ → ⋯ → τ_{≥n}F^n]`; here for a single
complex `F` of K-presheaves, `H⁰F → τ_{≥0}F` (D31 `degreeZeroPresheaf`, D34 `truncPresheaf`
and `truncProjection`).

For a complex `K` the canonical truncation `τ_{≥0}K` has degree zero term the quotient `K⁰/B⁰`
(`opcycles`), and the projection `K → τ_{≥0}K` (D34) is the identity in positive degrees and the
quotient map in degree zero.  A zero-cycle `z ∈ Z⁰K ⊆ K⁰` maps under the projection to a class
of `K⁰/B⁰` depending only on the cohomology class `[z] ∈ H⁰K`.  Hence the map
`H⁰K → (τ_{≥0}K)⁰` is characterised by the formula
`homologyπ ≫ homologyToTruncGE0 = iCycles ≫ (πTruncGE).f 0`
(first take the cycle to its class and then embed = first include into `K` and then project),
and it is built from the universal property of `H⁰K` as the cokernel of the boundaries into the
cycles (`ShortComplex.descHomology`).  It is a cochain map from the one-term complex `H⁰K` because
`(τ_{≥0}K)` is a complex and the map vanishes on the next differential; this is shown by composing
with the epimorphism `homologyπ` and using that the projection is a cochain map.

## What is defined

* `homologyToTruncGE0 K : H⁰K ⟶ (K.truncGE 0).X 0`, `degreeZeroInclusionApp K`: the cochain map
  `H⁰K[0] ⟶ τ_{≥0}K` (via `HomologicalComplex.mkHomFromSingle`);
* `degreeZeroInclusion F : KMap (degreeZeroPresheaf F) (truncPresheaf F)`, natural in the compact
  set.

## What is proved

* `degreeZeroInclusion_cycles`: the cycle formula above;
* `homologyToTruncGE0_ext`: the degree zero component is uniquely determined by it;
* naturality in `K` (`homologyToTruncGE0_natural`) and the structure `KMap`.

## What is not asserted

No purity or K-sheaf hypothesis is used (Lemma A.5.3, Lemma A.4.12 and Proposition A.4.18 are not
used); injectivity of the degree zero component and the fact that the induced map on stalks or on
Čech cohomology is an isomorphism are not asserted.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

/-! ### The map for a single complex -/

section Single

variable (K : CochainComplex (ModuleCat.{0} ℚ) ℤ)

/-- The zero-cycles of `K` map to the degree zero term of the truncation by the projection. -/
def zeroCyclesToTrunc : K.cycles 0 ⟶ (K.truncGE 0).X 0 :=
  K.iCycles 0 ≫ (K.πTruncGE 0).f 0

/-- Coboundaries project to zero in the truncation: the degree `-1` term of the truncation
vanishes. -/
theorem toCycles_zeroCyclesToTrunc : (K.sc 0).toCycles ≫ zeroCyclesToTrunc K = 0 := by
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := ComplexShape.prev_eq' _ (by simp)
  have hz : Limits.IsZero ((K.truncGE 0).X ((ComplexShape.up ℤ).prev 0)) := by
    refine HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntGE 0) _ ?_
    intro i
    rw [ComplexShape.embeddingUpIntGE_f, hprev]
    omega
  unfold zeroCyclesToTrunc
  rw [← Category.assoc]
  have h1 : (K.sc 0).toCycles ≫ K.iCycles 0 = K.d ((ComplexShape.up ℤ).prev 0) 0 :=
    HomologicalComplex.toCycles_i K _ _
  rw [h1, ← HomologicalComplex.Hom.comm]
  rw [hz.eq_of_tgt ((K.πTruncGE 0).f _) 0, Limits.zero_comp]

/-- The map `H⁰K ⟶ (τ_{≥0}K)⁰`, from the universal property of `H⁰K` as a quotient of the
zero-cycles: a cycle goes to the class of its image under the projection to the truncation. -/
def homologyToTruncGE0 : K.homology 0 ⟶ (K.truncGE 0).X 0 :=
  (K.sc 0).descHomology (zeroCyclesToTrunc K) (toCycles_zeroCyclesToTrunc K)

/-- The defining formula: first take the cycle to its class and then embed, or first include
the cycle into `K` and then project. -/
theorem homologyπ_homologyToTruncGE0 :
    K.homologyπ 0 ≫ homologyToTruncGE0 K = K.iCycles 0 ≫ (K.πTruncGE 0).f 0 :=
  (K.sc 0).π_descHomology (zeroCyclesToTrunc K) (toCycles_zeroCyclesToTrunc K)

/-- The degree zero component is determined by the defining formula. -/
theorem homologyToTruncGE0_ext {g g' : K.homology 0 ⟶ (K.truncGE 0).X 0}
    (h : K.homologyπ 0 ≫ g = K.homologyπ 0 ≫ g') : g = g' :=
  (cancel_epi (K.homologyπ 0)).mp h

/-- The map vanishes on the next differential of the truncation. -/
theorem homologyToTruncGE0_d (k : ℤ) :
    homologyToTruncGE0 K ≫ (K.truncGE 0).d 0 k = 0 := by
  refine (cancel_epi (K.homologyπ 0)).mp ?_
  rw [← Category.assoc, homologyπ_homologyToTruncGE0, Category.assoc,
    HomologicalComplex.Hom.comm, ← Category.assoc, HomologicalComplex.iCycles_d,
    Limits.zero_comp, Limits.comp_zero]

/-- The cochain map from the one-term complex `H⁰K[0]` to the truncation `τ_{≥0}K`. -/
def degreeZeroInclusionApp :
    (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj (K.homology 0) ⟶ K.truncGE 0 :=
  HomologicalComplex.mkHomFromSingle (homologyToTruncGE0 K)
    (fun k _ => homologyToTruncGE0_d K k)

theorem degreeZeroInclusionApp_f :
    (degreeZeroInclusionApp K).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.homology 0)).hom ≫
        homologyToTruncGE0 K :=
  HomologicalComplex.mkHomFromSingle_f _ _

end Single

/-! ### Naturality and the morphism of K-presheaves -/

section Natural

variable {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} (φ : K ⟶ L)

/-- The map `H⁰K → (τ_{≥0}K)⁰` is natural in the complex. -/
theorem homologyToTruncGE0_natural :
    HomologicalComplex.homologyMap φ 0 ≫ homologyToTruncGE0 L =
      homologyToTruncGE0 K ≫ (CochainComplex.truncGEMap φ 0).f 0 := by
  refine (cancel_epi (K.homologyπ 0)).mp ?_
  have hn : (K.πTruncGE 0).f 0 ≫ (CochainComplex.truncGEMap φ 0).f 0 =
      φ.f 0 ≫ (L.πTruncGE 0).f 0 := by
    rw [← HomologicalComplex.comp_f, CochainComplex.πTruncGE_naturality,
      HomologicalComplex.comp_f]
  have e1 : K.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0 ≫ homologyToTruncGE0 L =
      K.iCycles 0 ≫ φ.f 0 ≫ (L.πTruncGE 0).f 0 := by
    rw [HomologicalComplex.homologyπ_naturality_assoc, homologyπ_homologyToTruncGE0,
      HomologicalComplex.cyclesMap_i_assoc]
  have e2 : K.homologyπ 0 ≫ homologyToTruncGE0 K ≫ (CochainComplex.truncGEMap φ 0).f 0 =
      K.iCycles 0 ≫ φ.f 0 ≫ (L.πTruncGE 0).f 0 := by
    rw [reassoc_of% (homologyπ_homologyToTruncGE0 K), hn]
  rw [e1, e2]

end Natural

variable {X : Type} [TopologicalSpace X] (F : KPresheaf X)

/-- The natural embedding of the degree-zero cohomology presheaf into the canonical truncation
(Pardon, (A.5.3), third arrow, for a single complex of K-presheaves). -/
def degreeZeroInclusion : KMap (degreeZeroPresheaf F) (truncPresheaf F) where
  app K := degreeZeroInclusionApp (F.obj K)
  naturality K L h := by
    have key := homologyToTruncGE0_natural (F.res K L h)
    refine HomologicalComplex.from_single_hom_ext ?_
    show ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap (F.res K L h) 0) ≫
          degreeZeroInclusionApp (F.obj L)).f 0 =
      (degreeZeroInclusionApp (F.obj K) ≫ CochainComplex.truncGEMap (F.res K L h) 0).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.single_map_f_self, degreeZeroInclusionApp_f, degreeZeroInclusionApp_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [key]

/-- On zero-cycles the embedding is the projection: first take the class of a cycle and then
embed, or first include the cycle into the complex and then project to the truncation. -/
theorem degreeZeroInclusion_cycles (K : KSet X) :
    (F.obj K).homologyπ 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫
      ((degreeZeroInclusion F).app K).f 0 =
    (F.obj K).iCycles 0 ≫ ((truncProjection F).app K).f 0 := by
  show (F.obj K).homologyπ 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫
      (degreeZeroInclusionApp (F.obj K)).f 0 =
    (F.obj K).iCycles 0 ≫ ((F.obj K).πTruncGE 0).f 0
  rw [degreeZeroInclusionApp_f, Iso.inv_hom_id_assoc]
  exact homologyπ_homologyToTruncGE0 _

end ImplicitAtlas
end
