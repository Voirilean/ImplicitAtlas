import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Values
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Base
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology

/-! Local comparison after the two sign changes in (7.2.5) and (7.5.1). -/
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

theorem sign_twice {M : Type} [AddCommGroup M] (n : ℤ) (hn : n * n = 1) (z : M) :
    n • n • z = z := by rw [smul_smul, hn, one_smul]

variable (c : GeomContext) {T X : FlowTriple c.P}

theorem atValue_scale (t : FlowTriple c.P) (s : c.F.X.Strata t) (x : Pt c t s)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    {v : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val)}
    {y : (relV c.data t (le_refl s)).X 0} (n : ℤ) (hn : n * n = 1)
    (hy : atValue c t s x u v y) : atValue c t s x u (n • v) (n • y) := by
  obtain ⟨z,hz,hv⟩ := hy
  refine ⟨n • z, by rw [map_zsmul, map_zsmul, hz], ?_⟩
  intro I a p ha hN b zx hb hzx w l hl r ζ hζ
  have h := hv I a p ha hN (n • b) (n • zx)
    (by simp only [map_zsmul, hb])
    (by rw [map_zsmul, ← hzx, map_zsmul, sign_twice n hn]) w (n • l)
    ((refValue_scale_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ n hn).mp hl)
    r (n • ζ) (by rw [map_zsmul, hζ, map_zsmul])
  have et : (n • l) ⊗ₜ[c.R] r = n • (l ⊗ₜ[c.R] r) :=
    map_zsmul ((TensorProduct.mk c.R _ _).flip r) n l
  rw [map_zsmul, et, map_zsmul] at h
  simpa only [sign_twice n hn] using congrArg (n • ·) h

/-- Every open point of an image stratum lifts to an open point of the source. -/
theorem point_lift (d : FaceDatum T X) (s : c.F.X.Strata X)
    (x' : Pt c T (faceStratum c.F.X d s))
    (hx' : (c.subB.atlas T (faceStratum c.F.X d s)).baseStrata.level x'.val =
      ⟨faceStratum c.F.X d s, le_refl _⟩) :
    ∃ x : Pt c X s, (c.subB.atlas X s).baseStrata.level x.val = ⟨s, le_refl _⟩ ∧
      x'.val.val = c.F.X.toFModuleData.faceMap d x.val.val := by
  obtain ⟨y,hy⟩ := (c.data.ident.face_isRestriction d s).2.2.2.2.2.2.2.2.2.1 x'.val
  have hl : (c.F.toFlowCategoryDiagram.stratification T).level x'.val.val =
      faceStratum c.F.X d s := by
    have hlev : ∀ z, ((c.subB.atlas T (faceStratum c.F.X d s)).baseStrata.level z).val =
        (c.F.toFlowCategoryDiagram.stratification T).level z.val := fun z => by
      rw [c.subB.baseStrata_eq]
      rfl
    exact (hlev x'.val).symm.trans (congrArg Subtype.val hx')
  have hd : (c.F.toFlowCategoryDiagram.stratification T).level
      (c.F.X.toFModuleData.faceMap d y.val) =
      faceStratum c.F.X d ((c.F.toFlowCategoryDiagram.stratification X).level y.val) := by
    obtain ⟨k,h0,hn,rfl⟩ := d
    exact c.F.toFlowCategoryDiagram.level_face T k h0 hn _
  have hh := faceInj c d (hd.symm.trans ((congrArg _ hy.symm).trans hl))
  have he : (c.subB.atlas X s).baseStrata.level y = ⟨s, le_refl s⟩ := by
    rw [c.subB.baseStrata_eq]
    exact Subtype.ext hh
  exact ⟨⟨y, he.le⟩,he,hy⟩

theorem sign_sq (t : FlowTriple c.P) (p : ℕ) : cornerSign c t p * cornerSign c t p = 1 := by
  unfold cornerSign
  rw [mul_mul_mul_comm, neg_mul_neg, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact congrArg Units.val (Int.units_mul_self t.vdim.negOnePow)

theorem parity_sq (t : FlowTriple c.P) (k : ℕ) :
    SystemLift.eps t k * SystemLift.eps t k = 1 := by
  change (if (_ : ℤ) % 2 = 0 then (1 : ℤ) else -1) *
    (if (_ : ℤ) % 2 = 0 then (1 : ℤ) else -1) = 1
  split <;> norm_num

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

section Algebra
variable {R : Type} [CommRing R]
abbrev Q (D : ComplexOf R) := D.X 0 ⧸ LinearMap.range (D.d (-1) 0).hom
abbrev π (D : ComplexOf R) : D.X 0 →ₗ[R] Q D := (LinearMap.range (D.d (-1) 0).hom).mkQ

theorem π_zero_iff (D : ComplexOf R) (z : D.X 0) :
    π D z = 0 ↔ ∃ y, z = (D.d (-1) 0).hom y := by
  rw [π, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

variable {B C D : ComplexOf R} {k n : ℤ}
def localMap (φ : C ⟶ shiftCx k D) (e : n - k = 0) : C.X n →ₗ[R] Q D :=
  (π D).comp ((castX D e).comp (φ.f n).hom)

theorem localMap_d (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    (i : ℤ) (hi : i - k = -1) (y : C.X i) :
    localMap φ e ((C.d i n).hom y) = 0 := by
  have he : (φ.f n).hom ((C.d i n).hom y) =
      (D.d (i-k) (n-k)).hom ((φ.f i).hom y) :=
    (ConcreteCategory.congr_hom (φ.comm i n) y).symm
  unfold localMap
  rw [LinearMap.comp_apply, LinearMap.comp_apply, π_zero_iff]
  erw [he]
  exact ⟨castX D hi ((φ.f i).hom y), (HA.castX_d D hi e _).symm⟩

theorem localMap_vanish (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    (g : B ⟶ C) (h : g ≫ φ = 0) (y : B.X n) : localMap φ e ((g.f n).hom y) = 0 := by
  have hh : (φ.f n).hom ((g.f n).hom y) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) y
  simp only [localMap, LinearMap.comp_apply]
  erw [hh]
  rw [map_zero, map_zero]

theorem localMap_comp (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    (g : B ⟶ C) (y : B.X n) : localMap φ e ((g.f n).hom y) = localMap (g ≫ φ) e y := rfl

theorem localMap_cast (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    {m : ℤ} (hm : m = n) (y : C.X m) :
    localMap φ e (castX C hm y) = localMap φ (hm.symm ▸ e : m - k = 0) y := by
  subst m
  rfl

end Algebra

variable (c : GeomContext) (t : FlowTriple c.P) {a b : c.F.X.Strata t}

abbrev stalk (x : Pt c t a) :=
  (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).obj (pointK x)

abbrev restriction (x : Pt c t a) : relV c.data t (le_refl a) ⟶ stalk c t x :=
  (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
    (fullSupport _) (pointK x) (Set.subset_univ _)

def readout (x : Pt c t a) : (relV c.data t (le_refl a)).X 0 →ₗ[c.R] Q (stalk c t x) :=
  (π _).comp ((restriction c t x).f 0).hom

theorem atValue_unique (x : Pt c t a)
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a,le_refl _⟩)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl a)) c.R)
    {v : c.R ⊗[ℤ] ↥((c.ω.O t a).fiber x.val)}
    {y y' : (relV c.data t (le_refl a)).X 0}
    (hy : atValue c t a x u v y) (hy' : atValue c t a x u v y') :
    readout c t x y = readout c t x y' := by
  obtain ⟨z,hz,hv⟩ := hy
  obtain ⟨z',hz',hv'⟩ := hy'
  have he := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.proved.1 c t a u x hx v z z'
    (by rintro w (rfl | hw); exact hv; obtain rfl := Set.mem_singleton_iff.mp hw; exact hv')
  rw [← sub_eq_zero, ← map_sub, PureGluingProof.homologyπ_eq_zero_iff] at he
  apply sub_eq_zero.mp
  change π (stalk c t x) _ - π (stalk c t x) _ = 0
  rw [← map_sub, π_zero_iff]
  obtain ⟨w,hw⟩ := he
  refine ⟨w, ?_⟩
  exact (congrArg₂ (· - ·) hz.symm hz'.symm).trans ((map_sub _ _ _).symm.trans hw.symm)

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

