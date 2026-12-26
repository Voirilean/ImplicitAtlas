import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Vertex
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic

/-! At an interior point of an atlas there is a cycle of the diagonal slice whose evaluated class
generates the local homology of the slice (Pardon, Lemma 4.3.2). -/

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

theorem gen_of_smul_gen {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (r : R)
    {a b : M} (hab : a = r • b) (ha : Gen (R := R) a) : Gen (R := R) b := by
  intro m
  obtain ⟨t, ht⟩ := ha m
  exact ⟨t * r, by rw [mul_smul, ← hab, ht]⟩

theorem gen_tmul {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {a : M} {b : N} (ha : Gen (R := R) a) (hb : Gen (R := R) b) :
    Gen (R := R) (a ⊗ₜ[R] b) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_smul _ _⟩
  | tmul x y =>
    obtain ⟨s, hs⟩ := ha x
    obtain ⟨t, ht⟩ := hb y
    exact ⟨s * t, by rw [← hs, ← ht, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, mul_comm]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by rw [add_smul, hs, ht]⟩

theorem gen_self {R : Type} [CommRing R] : Gen (R := R) (1 : R) :=
  fun b => ⟨b, by rw [smul_eq_mul, mul_one]⟩

/-- A generator of the homomorphisms out of a free rank one module takes the generator to a
generator. -/
theorem gen_apply_of_gen {R L M : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (f : R ≃ₗ[R] L) (φ : L →ₗ[R] M) (hφ : Gen (R := R) φ) :
    Gen (R := R) (φ (f 1)) := by
  intro m
  obtain ⟨t, ht⟩ := hφ ((LinearMap.toSpanSingleton R M m).comp f.symm.toLinearMap)
  refine ⟨t, ?_⟩
  have := LinearMap.congr_fun ht (f 1)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.toSpanSingleton_apply, one_smul] at this
  exact this

/-- A chain representing the image of a cycle is a relative cycle with the image class. -/
theorem cl_eq_homologyMap {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] (B : Set Y)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (φ : C ⟶ HA.singularPair R B) (N : ℕ)
    (z : C.cycles N) (ζ : singularChain R Y N)
    (hζ : pr R B N ζ = (φ.f N).hom ((C.iCycles N).hom z)) :
    Rel R B N ζ ∧ cl R B N ζ =
      (HomologicalComplex.homologyMap φ N).hom ((C.homologyπ N).hom z) := by
  have hz : (C.d N ((ComplexShape.down ℕ).next N)).hom ((C.iCycles N).hom z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d N ((ComplexShape.down ℕ).next N)) z
  have hφ : (HA.singularPair R B).d N ((ComplexShape.down ℕ).next N)
      ((φ.f N).hom ((C.iCycles N).hom z)) = 0 := by
    have c := ConcreteCategory.congr_hom (φ.comm N ((ComplexShape.down ℕ).next N))
      ((C.iCycles N).hom z)
    refine c.trans ?_
    change (φ.f ((ComplexShape.down ℕ).next N)).hom
      ((C.d N ((ComplexShape.down ℕ).next N)).hom ((C.iCycles N).hom z)) = 0
    rw [hz, map_zero]
  have hrel : Rel R B N ζ := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [hζ]
    exact hφ
  refine ⟨hrel, ?_⟩
  have key : ∀ (b b' : (HA.singularPair R B).X N) (_ : b = b')
      (hb : (HA.singularPair R B).d N ((ComplexShape.down ℕ).next N) b = 0)
      (hb' : (HA.singularPair R B).d N ((ComplexShape.down ℕ).next N) b' = 0),
      chainClass (HA.singularPair R B) N b hb = chainClass (HA.singularPair R B) N b' hb' := by
    rintro b _ rfl hb hb'
    rfl
  rw [cl_of hrel, key _ _ hζ _ hφ, ← chainClass_map C N φ _ hz hφ,
    chainClass_eq C N _ hz z rfl]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)

include h in
/-- The start of the construction: at an interior point some slice cycle has a generating
evaluated class. -/
theorem start_gen (hlo : GA.LocallyOrientable B) (I : Finset ι) (y : X) (hyb : y ∉ B.boundary)
    (y0 : B.Regular I) (p : GA.Foot B.transitions ∅ I y0.val (B.base y))
    (ω : GA.ObsLine B.lab Finset.univ R) (hω : Gen (R := R) ω) :
    ∃ z : (sliceChains B R I ⟨{y}, isCompact_singleton⟩).cycles
        (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)),
      ∀ ζ : singularChain R (SliceSpace B I) (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)),
        pr R (sliceSupport B I ⟨{y}, isCompact_singleton⟩)ᶜ
            (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) ζ =
          ((evalChains B.lab Finset.univ _ (sliceChainAct B R I ⟨{y}, isCompact_singleton⟩) ω).f
              (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom
            (((sliceChains B R I ⟨{y}, isCompact_singleton⟩).iCycles
              (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom z) →
        Rel R ({(y0, (0 : GA.E B.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace B I))
            (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) ζ ∧
          Gen (R := R) (cl R ({(y0, (0 : GA.E B.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace B I))
            (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) ζ) := by
  obtain ⟨O, e, he, ⟨u⟩⟩ := orient_data B h hlo
  obtain ⟨⟨j, ⟨hZ, hloc⟩, -⟩, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification B R h O hlo u e he
  have hyI : y ∈ B.regularImage I := ⟨y0.val, y0.property, p⟩
  have hy0 : y0.val ∉ B.charts.bd I := fun h' =>
    hyb ((B.compatible.2.2.2.2.2.2 ∅ I _ _ p).1 h')
  have hN : (chainIndex (chainShift B)).f
      (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) = 0 := by
    have h1 := (B.regular_dimension I y0.val y0.property).1
    have h4 : GA.dimE B.lab Finset.univ =
        GA.dimE B.lab I + GA.dimE B.lab (Finset.univ \ I) := by
      unfold GA.dimE
      rw [add_comm]
      exact (Finset.sum_sdiff (Finset.subset_univ I)).symm
    have h2 : (GA.regDim B I : ℤ) = d + (GA.dimE B.lab I : ℤ) := Int.toNat_of_nonneg h1
    show d + (GA.dimE B.lab Finset.univ : ℤ) -
      ((GA.regDim B I + GA.dimE B.lab (Finset.univ \ I) : ℕ) : ℤ) = 0
    push_cast
    omega
  obtain ⟨fw⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R B.lab I
  obtain ⟨fv⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R B.lab (Finset.univ \ I)
  have genw : Gen (R := R) (fw 1) := gen_map fw.toLinearMap fw.surjective gen_self
  have genv : Gen (R := R) (fv 1) := gen_map fv.toLinearMap fv.surjective gen_self
  have genω' : Gen (R := R) (obsCross B R u I (fw 1) (fv 1)) := by
    unfold obsCross
    exact gen_map (GA.obsDecomposition B R u I Finset.univ (Finset.subset_univ I)).symm.toLinearMap
      (GA.obsDecomposition B R u I Finset.univ (Finset.subset_univ I)).symm.surjective
      (gen_tmul genw genv)
  obtain ⟨r, hr⟩ := hω (obsCross B R u I (fw 1) (fv 1))
  obtain ⟨fo⟩ := fiber_rank (R := R) O y
  have geno : Gen (R := R) (fo 1) := gen_map fo.toLinearMap fo.surjective gen_self
  -- the value of a slice class is surjective onto the orientation fibre
  have s1 : Function.Surjective (HomologicalComplex.homologyMap
      (sliceChainMap B R I ⟨{y}, isCompact_singleton⟩)
      (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom := by
    have q := (ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι d B R h hlo I
      ⟨{y}, isCompact_singleton⟩).1
    have : IsIso (HomologicalComplex.homologyMap
        (sliceChainMap B R I ⟨{y}, isCompact_singleton⟩)
        (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (q.quasiIsoAt _)
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).2
  have s2 : Function.Surjective (relVertexClass B R h I ⟨{y}, isCompact_singleton⟩ _ hN).hom := by
    have b := vertex_rel_bij B h hlo I y hyI hyb
    intro a
    obtain ⟨a', ha'⟩ := b.2 a
    refine ⟨(((twistedChains B R I I ⟨{y}, isCompact_singleton⟩).extendHomologyIso
      (chainIndex (chainShift B)) hN).hom).hom a', ?_⟩
    unfold relVertexClass
    rw [ModuleCat.comp_apply]
    have e1 : (((twistedChains B R I I ⟨{y}, isCompact_singleton⟩).extendHomologyIso
          (chainIndex (chainShift B)) hN).inv).hom
        ((((twistedChains B R I I ⟨{y}, isCompact_singleton⟩).extendHomologyIso
          (chainIndex (chainShift B)) hN).hom).hom a') = a' :=
      ConcreteCategory.congr_hom (((twistedChains B R I I
        ⟨{y}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (chainShift B)) hN).hom_inv_id) a'
    erw [e1]
    exact ha'
  have s3 : Function.Surjective (zerothMap j ⟨{y}, isCompact_singleton⟩).hom := (hZ _).2
  have s4 : Function.Surjective
      (valueAt O B.boundary ⟨{y}, isCompact_singleton⟩ y rfl).hom := by
    have r1 : (orientationSections O B.boundary).res ⟨{y}, isCompact_singleton⟩
        ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ :=
      (orientationSections O B.boundary).res_id _
    unfold valueAt
    rw [r1, Category.id_comp]
    exact (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.vanishing_stalk_bijective
      R O B.boundary (boundary_closed B) y hyb).2
  obtain ⟨a3, ha3⟩ := s4 (fo 1)
  obtain ⟨a2, ha2⟩ := s3 a3
  obtain ⟨a1, ha1⟩ := s2 a2
  obtain ⟨c0, hc0⟩ := s1 a1
  have hval : (valueAt O B.boundary ⟨{y}, isCompact_singleton⟩ y rfl).hom
      ((zerothMap j ⟨{y}, isCompact_singleton⟩).hom
        ((relVertexClass B R h I ⟨{y}, isCompact_singleton⟩ _ hN).hom
          ((HomologicalComplex.homologyMap (sliceChainMap B R I ⟨{y}, isCompact_singleton⟩)
            (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c0))) = fo 1 := by
    rw [hc0, ha1, ha2, ha3]
  have clause := hloc I ⟨{y}, isCompact_singleton⟩ y rfl y0 p hy0 hN c0 (fw 1) (fv 1)
  have gencl : Gen (R := R) (HomologicalComplex.homologyMap
      (evalChains B.lab Finset.univ _ (sliceChainAct B R I ⟨{y}, isCompact_singleton⟩)
          (obsCross B R u I (fw 1) (fv 1)) ≫
        toPoint (sliceSupport B I ⟨{y}, isCompact_singleton⟩) (y0, 0)
          (slice_point_mem B I ⟨{y}, isCompact_singleton⟩ y rfl y0 p))
      (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) c0) := by
    rw [clause]
    refine gen_map _ (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.pointCross_reg_bijective
      R u.leibniz B I (Finset.univ \ I) y0 hy0).2 (gen_tmul ?_ genv)
    have g1 : Gen (R := R) (e I y y0 p (fo 1)) :=
      gen_map (e I y y0 p).toLinearMap (e I y y0 p).surjective geno
    have g2 : Gen (R := R) ((e I y y0 p (fo 1)) (fw 1)) := gen_apply_of_gen fw _ g1
    have g3 : Gen (R := R) ((eqToHom (GA.chartLine_of_not_bd B I y0 hy0 R)).hom
        ((e I y y0 p (fo 1)) (fw 1))) :=
      gen_map _ ((ConcreteCategory.isIso_iff_bijective
        (eqToHom (GA.chartLine_of_not_bd B I y0 hy0 R))).1 inferInstance).2 g2
    have ee : valueAt O B.boundary ⟨{y}, isCompact_singleton⟩ y rfl
        (zerothMap j ⟨{y}, isCompact_singleton⟩
          (relVertexClass B R h I ⟨{y}, isCompact_singleton⟩ _ hN
            (HomologicalComplex.homologyMap (sliceChainMap B R I ⟨{y}, isCompact_singleton⟩)
              (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) c0))) = fo 1 := hval
    rw [ee]
    exact g3
  obtain ⟨z, hz⟩ := HA.LocalProduct.class_surjective
    (sliceChains B R I ⟨{y}, isCompact_singleton⟩)
    (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) c0
  refine ⟨z, fun ζ hζ => ?_⟩
  have hp : pr R ({(y0, (0 : GA.E B.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace B I))
        (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) ζ =
      ((evalChains B.lab Finset.univ _ (sliceChainAct B R I ⟨{y}, isCompact_singleton⟩) ω ≫
          toPoint (sliceSupport B I ⟨{y}, isCompact_singleton⟩) (y0, 0)
            (slice_point_mem B I ⟨{y}, isCompact_singleton⟩ y rfl y0 p)).f
          (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom
        (((sliceChains B R I ⟨{y}, isCompact_singleton⟩).iCycles
          (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom z) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    refine Eq.trans ?_ (congrArg _ hζ)
    unfold toPoint
    have c := congrArg (fun g => g.f (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) ζ)
      (HA.pairMap_proj R (sliceSupport B I ⟨{y}, isCompact_singleton⟩)ᶜ
        ({(y0, (0 : GA.E B.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace B I))
        (ContinuousMap.id (SliceSpace B I)) (fun q hq h' => hq (by
          have e' : q = (y0, 0) := h'
          exact e' ▸ slice_point_mem B I ⟨{y}, isCompact_singleton⟩ y rfl y0 p)))
    change _ = _ at c
    refine Eq.trans ?_ c.symm
    change _ = pr R _ _ (push R _ (ContinuousMap.id (SliceSpace B I)) ζ)
    rw [push_id]
  have key := cl_eq_homologyMap _ _ _ _ z ζ hp
  refine ⟨key.1, ?_⟩
  rw [key.2]
  have ev : (HomologicalComplex.homologyMap
        (evalChains B.lab Finset.univ _ (sliceChainAct B R I ⟨{y}, isCompact_singleton⟩)
            (obsCross B R u I (fw 1) (fv 1)) ≫
          toPoint (sliceSupport B I ⟨{y}, isCompact_singleton⟩) (y0, 0)
            (slice_point_mem B I ⟨{y}, isCompact_singleton⟩ y rfl y0 p))
        (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c0 =
      r • (HomologicalComplex.homologyMap
        (evalChains B.lab Finset.univ _ (sliceChainAct B R I ⟨{y}, isCompact_singleton⟩) ω ≫
          toPoint (sliceSupport B I ⟨{y}, isCompact_singleton⟩) (y0, 0)
            (slice_point_mem B I ⟨{y}, isCompact_singleton⟩ y rfl y0 p))
        (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c0 := by
    rw [← hr, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      ModuleCat.comp_apply, ModuleCat.comp_apply,
      ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_smul, map_smul]
  have res := gen_of_smul_gen r ev gencl
  rw [← hz] at res
  exact res

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
