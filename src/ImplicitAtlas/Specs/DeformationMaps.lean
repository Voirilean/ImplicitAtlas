import ImplicitAtlas.Specs.DeformationSpace

/-!
# Structure maps of the deformation spaces

Pardon, arXiv:1309.2370, Definition 4.2.1, the compatible maps (4.2.1) (p. 35), in the
boundaryless model with trivial covering groups, for one fixed finite atlas (`A = A'`, so the
factor `E_{A' \ A}` is trivial).

For `I ⊆ I' ⊆ J' ⊆ J` the structure map
`X_{I,J} → X_{I',J'}`, `(e, t, x) ↦ (e, t, ψ_{J'J}(x))`
keeps the obstruction vector `e` and the deformation parameter `t` and projects the chart point
along the footprint map `ψ_{J'J}` (card D17 `deformation`, card D10 for the footprint maps).

## What is defined

* `deformationProj A h g k p`: the image point `ψ_{J'J}(x) ∈ X_{J'}`.
* `deformationMap A h g k : C(deformation A I J, deformation A I' J')`.

## What is proved

* well-definedness: the added coordinates of `x` vanish (`t_a = 0` for `a ∉ I`, hence for
  `a ∉ J'`), so `x` lies in the domain of `ψ_{J'J}` (`deformation_extraZero_of_subset`);
* the image lies in the target deformation space: the positive indices `{t > 0}` are contained
  in `I ⊆ I' ⊆ J'`; composition of footprint maps puts the `{t > 0}`-projection of the new point
  at the old projection, which is regular, and the regular-lift axiom (vi) of the atlas makes the
  new point regular in `X_{J'}` (`deformationMap_mem`).  Regularity along an arbitrary projection
  is *not* assumed;
* the structure map is continuous (the footprint map is a homeomorphism);
* it keeps `e` and `t`, and the footprint relation `Foot J' J x (ψ x)` holds
  (`deformationMap_vec`, `deformationMap_time`, `deformationMap_foot`);
* uniqueness of the graph of the footprint maps gives the identity law (`deformationMap_id`),
  the composition law (`deformationMap_comp`) and the equality of preimages of the supports
  (`deformationMap_support`, where the support over `K` is `e = 0` and `x ∈ ψ_{∅J}⁻¹(K)`).

## What is not asserted

Only a fixed finite atlas is used: no change of atlas `A ⊆ A'`, no boundary, no covering groups,
no chains; those are separate tasks.
-/

noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  {I J I' J' I'' J'' : Finset ι}

omit [DecidableEq ι] [Fintype ι] in
/-- The graph of a footprint map is the graph of a function. -/
theorem foot_unique {T : ChartData ι} {P : Footprints T} {I J : Finset ι} {y : T.space J}
    {x x' : T.space I} (h1 : Foot T P I J y x) (h2 : Foot T P I J y x') : x = x' := by
  obtain ⟨h, z, rfl⟩ := h1
  obtain ⟨h', z', rfl⟩ := h2
  rfl

/-- The added coordinates vanish: a point of the deformation space `X_{I,J}` lies in the
domain of `ψ_{J'J}` when `I ⊆ I' ⊆ J'`. -/
theorem deformation_extraZero_of_subset (h : I ⊆ I') (g : I' ⊆ J') (p : ↥(deformation A I J)) :
    p.val.2.2 ∈ extraZero A.charts J' J := by
  intro a ha
  have ht : p.val.2.1 a.val = 0 := p.property.2.2.2.1 a.val fun hI => ha (g (h hI))
  rw [p.property.2.2.2.2.1 a, ht, zero_smul]

/-- The chart point of the image under the structure map, `ψ_{J'J}(x)`. -/
def deformationProj (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    ↥(A.charts.space J') :=
  (A.transitions.psi J' J k ⟨p.val.2.2, deformation_extraZero_of_subset A h g p⟩).val

/-- The projected point is related to the original one by the footprint relation. -/
theorem deformation_foot_proj (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    Foot A.charts A.transitions J' J p.val.2.2 (deformationProj A h g k p) :=
  ⟨k, deformation_extraZero_of_subset A h g p, rfl⟩

theorem continuous_deformationProj (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) :
    Continuous (deformationProj A h g k : ↥(deformation A I J) → ↥(A.charts.space J')) :=
  continuous_subtype_val.comp ((A.transitions.psi J' J k).continuous.comp
    (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      fun p => deformation_extraZero_of_subset A h g p))

/-- The image point lies in the target deformation space. -/
theorem deformationMap_mem (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    (p.val.1, p.val.2.1, deformationProj A h g k p) ∈ deformation A I' J' := by
  have hf := deformation_foot_proj A h g k p
  obtain ⟨y', hy', hf'⟩ := p.property.2.2.2.2.2
  have hP : positiveIndex p.val.2.1 ⊆ J' := (deformation_positive_subset p).trans (h.trans g)
  have hf'' : Foot A.charts A.transitions (positiveIndex p.val.2.1) J'
      (deformationProj A h g k p) y' := by
    obtain ⟨w, hw, hw'⟩ := (A.valid.1.2.1 _ J' J hP k p.val.2.2 y').1 hf'
    rw [foot_unique hw hf] at hw'
    exact hw'
  refine ⟨g, (A.valid.2.2.1 _ J' _ y' hf'' hy').1, p.property.2.2.1,
    fun a ha => p.property.2.2.2.1 a fun hI => ha (h hI), ?_, y', hy', hf''⟩
  intro a
  exact ((A.valid.1.2.2.1 J' J k p.val.2.2 _ hf) a).trans
    (p.property.2.2.2.2.1 ⟨a.val, k a.property⟩)

/-- The structure map (4.2.1) of Definition 4.2.1 for a fixed atlas:
`(e, t, x) ↦ (e, t, ψ_{J'J}(x))`, for `I ⊆ I' ⊆ J' ⊆ J`. -/
def deformationMap (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) :
    C(↥(deformation A I J), ↥(deformation A I' J')) where
  toFun p := ⟨(p.val.1, p.val.2.1, deformationProj A h g k p), deformationMap_mem A h g k p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp continuous_subtype_val)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (continuous_deformationProj A h g k))) _

/-- The structure map keeps the obstruction vector. -/
theorem deformationMap_vec (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    (deformationMap A h g k p).val.1 = p.val.1 := rfl

/-- The structure map keeps the deformation parameter. -/
theorem deformationMap_time (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    (deformationMap A h g k p).val.2.1 = p.val.2.1 := rfl

/-- The chart point of the image is the footprint image of the original chart point. -/
theorem deformationMap_foot (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    Foot A.charts A.transitions J' J p.val.2.2 (deformationMap A h g k p).val.2.2 :=
  deformation_foot_proj A h g k p

/-- The structure maps pull the support over `K` back to the support over `K`. -/
theorem deformationMap_support (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K : KSet X)
    (p : ↥(deformation A I J)) :
    deformationMap A h g k p ∈ deformationSupport A I' J' K ↔
      p ∈ deformationSupport A I J K := by
  have hf := deformation_foot_proj A h g k p
  constructor
  · rintro ⟨h1, x, hx, hfx⟩
    exact ⟨h1, x, hx, (A.valid.1.2.1 ∅ J' J (Finset.empty_subset _) k p.val.2.2 (A.base x)).2
      ⟨_, hf, hfx⟩⟩
  · rintro ⟨h1, x, hx, hfx⟩
    refine ⟨h1, x, hx, ?_⟩
    obtain ⟨w, hw, hw'⟩ :=
      (A.valid.1.2.1 ∅ J' J (Finset.empty_subset _) k p.val.2.2 (A.base x)).1 hfx
    rw [foot_unique hw hf] at hw'
    exact hw'

/-- The structure map for `I' = I` and `J' = J` is the identity. -/
theorem deformationMap_id (g : I ⊆ J) :
    deformationMap A (show I ⊆ I from Finset.Subset.refl _) g (show J ⊆ J from Finset.Subset.refl _) =
      ContinuousMap.id _ := by
  refine ContinuousMap.ext fun p => ?_
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  exact (A.valid.1.1 J _ p.val.2.2).1
    (deformation_foot_proj A (Finset.Subset.refl _) g (Finset.Subset.refl _) p)

/-- The structure maps compose. -/
theorem deformationMap_comp (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J)
    (h' : I' ⊆ I'') (g' : I'' ⊆ J'') (k' : J'' ⊆ J') :
    (deformationMap A h' g' k').comp (deformationMap A h g k) =
      deformationMap A (h.trans h') g' (k'.trans k) := by
  refine ContinuousMap.ext fun p => ?_
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  have h1 := deformation_foot_proj A h g k p
  have h2 := deformation_foot_proj A h' g' k' (deformationMap A h g k p)
  have h3 := deformation_foot_proj A (h.trans h') g' (k'.trans k) p
  exact foot_unique ((A.valid.1.2.1 J'' J' J k' k p.val.2.2 _).2 ⟨_, h1, h2⟩) h3

end ImplicitAtlas
end
