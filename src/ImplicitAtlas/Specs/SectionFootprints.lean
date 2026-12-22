import ImplicitAtlas.Specs.SectionCharts

/-!
# Footprint maps of the thickenings of a section

Pardon, arXiv:1309.2370, Definition 5.3.1 (p. 44), the sentence "the footprint maps
`ψ_{IJ} : (s_{J∖I}|_{X_J})⁻¹(0) → U_{IJ}` are the obvious forgetful maps", together with the
footprint data (v)–(vi) and the homeomorphism axiom of Definition 3.1.1 (pp. 31–32), in the
boundaryless model with trivial covering groups.

This file supplies the field `psi` of `Footprints (sectionCharts s D)` (card D01 / D04), that is,
the footprint maps of the thickenings of the section `s` by the datum `D` (cards D02, D03).

## What is defined

For `I ⊆ J` (finite index sets), a point of the thickening `thickSpace s D J` is `(x, e)` with
`e : Obs k J`.

* `obsRestrict h e`: forget the coordinates of `e` indexed by `J \ I`.
* `obsExtend I J e`: extend an `I`-parameter by `0` on `J \ I`.
* `sectionPsi s D I J h : extraZero (sectionCharts s D) I J ≃ₜ thickOpen s D I J`, the
  subspace of `thickSpace s D J` where all added coordinates vanish, to the footprint of `I`
  in `J`: `(x, e) ↦ (x, e|_I)`.  Its inverse is the extension by zero `(x, e) ↦ (x, e⁰)`.
* `sectionFootprints s D : Footprints (sectionCharts s D)`.

## What is proved

* the finite sum `∑ a ∈ J, L a x (e a)` is unchanged by deleting terms with `e a = 0`
  (`sum_subtype_of_zero`, `thickEq_obsRestrict`, `thickEq_obsExtend`); this is why both
  maps land in the thickenings;
* well-definedness: restriction maps the zero locus of the added coordinates into
  `thickSpace s D I` and into the footprint (all `x ∈ V a`, `a ∈ J` already holds on `X_J`);
  extension by zero maps the footprint into `thickSpace s D J`;
* the two maps are mutually inverse, and continuous (`continuous_obsRestrict`,
  `continuous_obsExtend`), so `sectionPsi` is a homeomorphism (trivial covering groups: the
  homeomorphism axiom of Definition 3.1.1 reduces to this);
* the graph description `sectionFoot_iff`.

## What is not asserted

Compatibility (composition, `ψ_{II} = id`, coordinate preservation, the footprint axioms), openness
and the submersion property of the regular loci belong to later cards; none of them is needed for
the definition.  The `Footprints` structure takes the full homeomorphism as data, hence the
bijectivity onto the footprint is proved here.
-/

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ}
  (s : VFC.Sec n r E) (D : Thickening n r E k)
variable [DecidableEq ι]

/-! ### Restriction and extension by zero of obstruction parameters -/

/-- Forget the obstruction coordinates indexed by `J \ I` (`I ⊆ J`). -/
def obsRestrict {I J : Finset ι} (h : I ⊆ J) (e : Obs k J) : Obs k I :=
  fun a => e ⟨a.val, h a.property⟩

/-- Extend an `I`-parameter by zero on the added indices `J \ I`. -/
def obsExtend (I J : Finset ι) (e : Obs k I) : Obs k J :=
  fun a => if h : a.val ∈ I then e ⟨a.val, h⟩ else 0

theorem obsRestrict_obsExtend {I J : Finset ι} (h : I ⊆ J) (e : Obs k I) :
    obsRestrict h (obsExtend I J e) = e := by
  funext a
  simp [obsRestrict, obsExtend, a.property]

theorem obsExtend_obsRestrict {I J : Finset ι} (h : I ⊆ J) (e : Obs k J)
    (he : ∀ a : ↥J, a.val ∉ I → e a = 0) : obsExtend I J (obsRestrict h e) = e := by
  funext a
  by_cases ha : a.val ∈ I
  · simp [obsExtend, obsRestrict, ha]
  · simp [obsExtend, ha, he a ha]

theorem obsExtend_apply_of_not_mem {I J : Finset ι} (e : Obs k I) (a : ↥J) (ha : a.val ∉ I) :
    obsExtend I J e a = 0 := dif_neg ha

omit [DecidableEq ι] in
theorem continuous_obsRestrict {I J : Finset ι} (h : I ⊆ J) :
    Continuous (obsRestrict (k := k) h) :=
  continuous_pi fun a => continuous_apply (⟨a.val, h a.property⟩ : ↥J)

theorem continuous_obsExtend (I J : Finset ι) : Continuous (obsExtend (k := k) I J) := by
  refine continuous_pi fun a => ?_
  by_cases ha : a.val ∈ I
  · have : (fun e : Obs k I => obsExtend I J e a) = fun e => e ⟨a.val, ha⟩ :=
      funext fun e => dif_pos ha
    rw [this]
    exact continuous_apply (⟨a.val, ha⟩ : ↥I)
  · have : (fun e : Obs k I => obsExtend I J e a) = fun _ => 0 :=
      funext fun e => dif_neg ha
    rw [this]
    exact continuous_const

/-! ### Finite sums are unchanged by adding vanishing terms -/

omit [DecidableEq ι] in
/-- A finite sum over `J` of a function vanishing off `I ⊆ J` is the sum over `I`. -/
theorem sum_subtype_of_zero {M : Type*} [AddCommMonoid M] {I J : Finset ι} (h : I ⊆ J)
    (F : ↥J → M) (hF : ∀ a : ↥J, a.val ∉ I → F a = 0) :
    ∑ a : ↥J, F a = ∑ a : ↥I, F ⟨a.val, h a.property⟩ := by
  let emb : ↥I ↪ ↥J :=
    ⟨fun a => ⟨a.val, h a.property⟩, fun a b hab => Subtype.ext (Subtype.mk.inj hab)⟩
  refine Eq.symm ((Finset.sum_map (Finset.univ : Finset ↥I) emb F).symm.trans ?_)
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hF x fun hxI => hx ?_
  exact Finset.mem_map.mpr ⟨⟨x.val, hxI⟩, Finset.mem_univ _, rfl⟩

omit [T2Space B] in
/-- The thickened equation is unchanged by extending the obstruction parameter by zero. -/
theorem thickEq_obsExtend (I J : Finset ι) (h : I ⊆ J) (x : B) (e : Obs k I) :
    thickEq s D J x (obsExtend I J e) = thickEq s D I x e := by
  have hF : ∀ a : ↥J, a.val ∉ I → D.L a.val x (obsExtend I J e a) = 0 := fun a ha => by
    rw [obsExtend_apply_of_not_mem e a ha, map_zero]
  have hsum : ∑ a : ↥J, D.L a.val x (obsExtend I J e a) = ∑ a : ↥I, D.L a.val x (e a) := by
    refine (sum_subtype_of_zero h (fun a : ↥J => D.L a.val x (obsExtend I J e a)) hF).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : obsExtend I J e ⟨a.val, h a.property⟩ = e a :=
      congrFun (obsRestrict_obsExtend h e) a
    show D.L a.val x (obsExtend I J e ⟨a.val, h a.property⟩) = D.L a.val x (e a)
    rw [h2]
  simp only [thickEq, hsum]

omit [T2Space B] in
/-- The thickened equation is unchanged by forgetting obstruction coordinates that vanish. -/
theorem thickEq_obsRestrict (I J : Finset ι) (h : I ⊆ J) (x : B) (e : Obs k J)
    (he : ∀ a : ↥J, a.val ∉ I → e a = 0) :
    thickEq s D I x (obsRestrict h e) = thickEq s D J x e := by
  have h1 := thickEq_obsExtend s D I J h x (obsRestrict h e)
  rw [obsExtend_obsRestrict h e he] at h1
  exact h1.symm

/-! ### Well-definedness of the two maps -/

omit [T2Space B] in
/-- Forgetting the vanishing added coordinates of a point of `X_J` gives a point of `X_I`. -/
theorem restrict_mem_thickSpace (I J : Finset ι) (h : I ⊆ J) (y : ↥(thickSpace s D J))
    (hy : ∀ a : ↥J, a.val ∉ I → y.val.2 a = 0) :
    (y.val.1, obsRestrict h y.val.2) ∈ thickSpace s D I := by
  refine ⟨fun a ha => y.property.1 a (h ha), ?_⟩
  show thickEq s D I y.val.1 (obsRestrict h y.val.2) = 0
  rw [thickEq_obsRestrict s D I J h y.val.1 y.val.2 hy]
  exact y.property.2

omit [T2Space B] in
/-- Extension by zero of a point of the footprint of `I` in `J` is a point of `X_J`. -/
theorem extend_mem_thickSpace (I J : Finset ι) (h : I ⊆ J) (x : ↥(thickSpace s D I))
    (hx : x ∈ thickOpen s D I J) :
    (x.val.1, obsExtend I J x.val.2) ∈ thickSpace s D J := by
  refine ⟨fun a ha => hx a ha, ?_⟩
  show thickEq s D J x.val.1 (obsExtend I J x.val.2) = 0
  rw [thickEq_obsExtend s D I J h x.val.1 x.val.2]
  exact x.property.2

/-! ### The homeomorphism -/

/-- The footprint map of `I ⊆ J` on explicit subtypes: `(x, e) ↦ (x, e|_I)`. -/
def sectionPsiAux (I J : Finset ι) (h : I ⊆ J) :
    {y : ↥(thickSpace s D J) // y ∈ extraZero (sectionCharts s D) I J} ≃ₜ
      {x : ↥(thickSpace s D I) // x ∈ thickOpen s D I J} where
  toFun p :=
    ⟨⟨(p.val.val.1, obsRestrict h p.val.val.2),
      restrict_mem_thickSpace s D I J h p.val fun a ha => p.property a ha⟩,
      fun a ha => p.val.property.1 a ha⟩
  invFun q :=
    ⟨⟨(q.val.val.1, obsExtend I J q.val.val.2), extend_mem_thickSpace s D I J h q.val q.property⟩,
      fun a ha => obsExtend_apply_of_not_mem q.val.val.2 a ha⟩
  left_inv p :=
    Subtype.ext (Subtype.ext (Prod.ext rfl
      (obsExtend_obsRestrict h p.val.val.2 fun a ha => p.property a ha)))
  right_inv q :=
    Subtype.ext (Subtype.ext (Prod.ext rfl (obsRestrict_obsExtend h q.val.val.2)))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_obsRestrict h).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_obsExtend I J).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _) _

/-- The footprint map of `I ⊆ J`: from the locus in `X_J` where the added coordinates vanish
onto the footprint of `I` in `J`, forgetting the added coordinates; the inverse extends by
zero. -/
def sectionPsi (I J : Finset ι) (h : I ⊆ J) :
    ↥(extraZero (sectionCharts s D) I J) ≃ₜ ↥((sectionCharts s D).footprint I J) :=
  sectionPsiAux s D I J h

/-- The footprint maps of the thickenings of a section (Pardon, Def. 5.3.1, p. 44). -/
def sectionFootprints : Footprints (sectionCharts s D) where
  psi I J h := sectionPsi s D I J h

/-! ### Pointwise formulas -/

/-- The base point is unchanged by the footprint map. -/
theorem sectionPsi_fst (I J : Finset ι) (h : I ⊆ J) (p : ↥(extraZero (sectionCharts s D) I J)) :
    (sectionPsi s D I J h p).val.val.1 = p.val.val.1 := rfl

/-- The footprint map forgets the added obstruction coordinates. -/
theorem sectionPsi_snd (I J : Finset ι) (h : I ⊆ J) (p : ↥(extraZero (sectionCharts s D) I J)) :
    (sectionPsi s D I J h p).val.val.2 = obsRestrict h p.val.val.2 := rfl

/-- The inverse of the footprint map keeps the base point. -/
theorem sectionPsi_symm_fst (I J : Finset ι) (h : I ⊆ J)
    (q : ↥((sectionCharts s D).footprint I J)) :
    ((sectionPsi s D I J h).symm q).val.val.1 = q.val.val.1 := rfl

/-- The inverse of the footprint map extends the obstruction parameter by zero. -/
theorem sectionPsi_symm_snd (I J : Finset ι) (h : I ⊆ J)
    (q : ↥((sectionCharts s D).footprint I J)) :
    ((sectionPsi s D I J h).symm q).val.val.2 = obsExtend I J q.val.val.2 := rfl

/-- The graph of the footprint map: `y ∈ X_J` is related to `x ∈ X_I` exactly when all added
coordinates of `y` vanish, the base points agree and the coordinates indexed by `I` agree. -/
theorem sectionFoot_iff (I J : Finset ι) (h : I ⊆ J)
    (y : ↥(thickSpace s D J)) (x : ↥(thickSpace s D I)) :
    Foot (sectionCharts s D) (sectionFootprints s D) I J y x ↔
    y ∈ extraZero (sectionCharts s D) I J ∧ x.val.1 = y.val.1 ∧
    ∀ a : ↥I, x.val.2 a = y.val.2 ⟨a.val, h a.property⟩ := by
  constructor
  · rintro ⟨h', z, rfl⟩
    exact ⟨z, rfl, fun a => rfl⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨h, z, Subtype.ext (Prod.ext h1.symm (funext fun a => (h2 a).symm))⟩

end ImplicitAtlas
end
