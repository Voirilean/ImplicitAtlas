import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

noncomputable section
open CategoryTheory HomologicalComplex
open scoped DirectSum Classical
namespace ImplicitAtlas.Full.HA.CompactCech.NormalizedQuasiIso

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F G : KComplex R X} (u : KArrow F G)
    (hstage : ∀ (n : ℕ) (C : CompactCover X n), isQuasiIso (cechCoeffMap C u))

/-- The actual linear inverse of the homology map on each finite compact cover. -/
def stageEquiv {n : ℕ} (C : CompactCover X n) (q : ℤ) :
    (compactTotal C F).homology q ≃ₗ[R] (compactTotal C G).homology q :=
  LinearEquiv.ofBijective (HomologicalComplex.homologyMap (cechCoeffMap C u) q).hom
    (hstage n C q)

theorem stageEquiv_apply {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (compactTotal C F).homology q) :
    stageEquiv u hstage C q x = HomologicalComplex.homologyMap (cechCoeffMap C u) q x := rfl

/-- The inverse maps commute with refinement without choosing any particular
directed-cover representative: the coefficient maps are compatible. -/
theorem inverse_refine {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (q : ℤ)
    (x : (compactTotal C G).homology q) :
    (stageEquiv u hstage D q).symm (HomologicalComplex.homologyMap (cechRefine C D f h G) q x) =
      HomologicalComplex.homologyMap (cechRefine C D f h F) q
        ((stageEquiv u hstage C q).symm x) := by
  apply (stageEquiv u hstage D q).injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := CechCoeffAux.homologyMap_coeff_refine u C D f h q
    ((stageEquiv u hstage C q).symm x)
  rw [← stageEquiv_apply u hstage C q, LinearEquiv.apply_symm_apply,
    ← stageEquiv_apply u hstage D q] at hh
  exact hh

def inverseSum (q : ℤ) : sumCovers G q →ₗ[R] compactCechH F q :=
  DirectSum.toModule R (CoverIndex X) (compactCechH F q) fun U =>
    ((refinementRelations F q).mkQ.comp (coverIn F q U.2)).comp
      ((stageEquiv u hstage U.2 q).symm.toLinearMap)

theorem inverseSum_coverIn {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (compactTotal C G).homology q) :
    inverseSum u hstage q (coverIn G q C x) =
      (refinementRelations F q).mkQ (coverIn F q C ((stageEquiv u hstage C q).symm x)) := by
  simp only [inverseSum,coverIn,DirectSum.toModule_lof]
  rfl

theorem inverseSum_relations (q : ℤ) :
    refinementRelations G q ≤ LinearMap.ker (inverseSum u hstage q) := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n,m,C,D,f,h,x,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,inverseSum_coverIn,inverseSum_coverIn,
    sub_eq_zero,coverIn_refine C D f h F q ((stageEquiv u hstage C q).symm x),
    inverse_refine u hstage C D f h q x]

def inverseCoefficient (q : ℤ) : compactCechH G q →ₗ[R] compactCechH F q :=
  Submodule.liftQ (refinementRelations G q) (inverseSum u hstage q)
    (inverseSum_relations u hstage q)

theorem inverseHMap_in {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (compactTotal C G).homology q) :
    inverseCoefficient u hstage q ((refinementRelations G q).mkQ (coverIn G q C x)) =
      (refinementRelations F q).mkQ (coverIn F q C ((stageEquiv u hstage C q).symm x)) := by
  unfold inverseCoefficient
  rw [Submodule.mkQ_apply,Submodule.liftQ_apply]
  exact inverseSum_coverIn u hstage C q x

theorem coefficient_leftInverse (q : ℤ) :
    Function.LeftInverse (inverseCoefficient u hstage q) (coefficient u q) := by
  intro z
  obtain ⟨v,rfl⟩ := (refinementRelations F q).mkQ_surjective z
  induction v using DirectSum.induction_on with
  | H_zero => simp
  | H_basic i x =>
      obtain ⟨n,C⟩ := i
      change inverseCoefficient u hstage q (coefficient u q
        ((refinementRelations F q).mkQ (coverIn F q C x))) = _
      rw [cechHMap_in,inverseHMap_in,← stageEquiv_apply u hstage C q,
        LinearEquiv.symm_apply_apply]
      rfl
  | H_plus x y hx hy =>
      rw [map_add,map_add,map_add,hx,hy]

theorem coefficient_rightInverse (q : ℤ) :
    Function.RightInverse (inverseCoefficient u hstage q) (coefficient u q) := by
  intro z
  obtain ⟨v,rfl⟩ := (refinementRelations G q).mkQ_surjective z
  induction v using DirectSum.induction_on with
  | H_zero => simp
  | H_basic i x =>
      obtain ⟨n,C⟩ := i
      change coefficient u q (inverseCoefficient u hstage q
        ((refinementRelations G q).mkQ (coverIn G q C x))) = _
      rw [inverseHMap_in,cechHMap_in,← stageEquiv_apply u hstage C q,
        LinearEquiv.apply_symm_apply]
      rfl
  | H_plus x y hx hy =>
      rw [map_add,map_add,map_add,hx,hy]

include hstage in
theorem coefficient_bijective (q : ℤ) : Function.Bijective (coefficient u q) :=
  ⟨(coefficient_leftInverse u hstage q).injective,
    (coefficient_rightInverse u hstage q).surjective⟩

end ImplicitAtlas.Full.HA.CompactCech.NormalizedQuasiIso
