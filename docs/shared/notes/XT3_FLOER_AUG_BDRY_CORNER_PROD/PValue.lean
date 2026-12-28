import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Unique
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Interchange
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Rep

/-!
# Reading the value of a relative class from one slice representative
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

section Slice

open ImplicitAtlas.Full.VA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)

theorem sliceChainMap_injective (I : Finset ι) (K : KSet X) (n : ℕ) :
    Function.Injective ((sliceChainMap A R I K).f n).hom := by
  intro a b hab
  apply fixedVal_injective R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
    (sliceChainAct A R I K) n
  apply pushSlice_injective A I K n
  rw [← fixedVal_sliceChainMap, ← fixedVal_sliceChainMap]
  exact congrArg _ hab

end Slice

section Cross

variable (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)

set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 8000000 in
theorem pointCross_zero_bijective {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [T2Space V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [T2Space W] (p q : ℕ) (hp : Module.finrank ℝ V = p) (hq : Module.finrank ℝ W = q) :
    Function.Bijective (HA.pointCross R l (0 : V) (0 : W) p q) := by
  subst hp hq
  exact HA.Impl.LocalCross.pointCrossLocalIso R l (0 : V) (0 : W) _ _
    (toEuclidean (E := V)).toHomeomorph.toPartialHomeomorph
    (toEuclidean (E := W)).toHomeomorph.toPartialHomeomorph
    (Set.mem_univ _) (Set.mem_univ _)

/-- A homeomorphism carries the cross product of two generators to a generator. -/
theorem cross_surj {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [T2Space V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [T2Space W] [TopologicalSpace U] [T2Space U] [Zero U] (f : C(V × W, U)) (g : C(U, V × W))
    (hgf : ∀ v, g (f v) = v) (hfg : ∀ u, f (g u) = u) (hf0 : f ((0 : V), (0 : W)) = 0)
    (p q n : ℕ) (hp : Module.finrank ℝ V = p) (hq : Module.finrank ℝ W = q) (hn : p + q = n)
    (a : HA.pointH R (0 : V) p) (b : HA.pointH R (0 : W) q)
    (ha : Function.Surjective (fun r : R => r • a))
    (hb : Function.Surjective (fun r : R => r • b))
    (hm : Set.MapsTo f {((0 : V), (0 : W))}ᶜ {0}ᶜ) :
    Function.Surjective (fun r : R => r • HA.pointMap R ((0 : V), (0 : W)) (0 : U) n f hm
      (crossN R l (0 : V) (0 : W) p q n hn a b)) := by
  subst hn
  have hf : Topology.IsOpenEmbedding f :=
    (Homeomorph.mk ⟨f, g, hgf, hfg⟩ f.continuous g.continuous).isOpenEmbedding
  intro z
  obtain ⟨z1, rfl⟩ := (HA.Impl.LocalCross.pointMap_bijective R f hf ((0 : V), (0 : W)) (0 : U)
    hf0 (p + q) hm).2 z
  obtain ⟨t, rfl⟩ := (pointCross_zero_bijective (V := V) (W := W) R l p q hp hq).2 z1
  have key : ∃ r : R, t = r • (a ⊗ₜ[R] b) := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (zero_smul R _).symm⟩
    | tmul x y =>
      obtain ⟨r, rfl⟩ := ha x
      obtain ⟨s, rfl⟩ := hb y
      exact ⟨r * s, by rw [TensorProduct.smul_tmul_smul]⟩
    | add x y hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      exact ⟨r + s, (add_smul _ _ _).symm⟩
  obtain ⟨r, hr⟩ := key
  refine ⟨r, ?_⟩
  change r • _ = _
  rw [hr, map_smul, map_smul]
  rfl

end Cross

section Value

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)
  (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

include hja in
/-- If the value of the class of `zP` is `θ0`, then `zP` satisfies every value predicate which
`θ0` satisfies. -/
theorem rel_value_of_pointValue (x : X)
    (zP : ((virtualRel A R h).obj (pointK x)).cycles 0) (θ0 : O.fiber x)
    (hθ : pointValue A R h φ O ja x zP = θ0)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (hint : ∀ (I : Finset ι) (y : A.Regular I)
      (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
      (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R), int I y p hy w c →
      (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (e I x y p θ0 w) = c) :
    IsRelValueAt A R h u x zP int := by
  intro I y p hy hN b zx h1 h2 w l hl v ζ hζ
  have hval : pointValue A R h φ O ja x zx = θ0 := by
    rw [← hθ]
    unfold pointValue
    rw [h2]
  have e2 := value_eq_of_rep A R h φ O u e ja hja x I y p hy hN b zx h1 w v ζ hζ
  rw [hval, hint I y p hy w l hl] at e2
  exact e2

include hja in
/-- One slice representative and a generator determine the value. -/
theorem pointValue_of_rep (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (n : ℕ) (hn : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = n)
    (hN : (chainIndex (chainShift A)).f n = 0)
    (b : (sliceChains A R I (pointK x)).X n)
    (zx : ((virtualRel A R h).obj (pointK x)).cycles 0)
    (hzx : (((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
          (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f n).hom b)))
    (w0 : GA.ObsLine A.lab I R) (hw : Function.Surjective (fun r : R => r • w0))
    (v0 : GA.ObsLine A.lab (Finset.univ \ I) R)
    (hv : Function.Surjective (fun r : R => r • v0))
    (ζ : (slicePair A R I y).cycles n)
    (hζ : ((slicePair A R I y).iCycles n).hom ζ =
          ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
              (obsCross A R u I w0 v0) ≫
            toPoint (sliceSupport A I (pointK x)) (y, 0)
              (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f n).hom b)
    (cR : GA.interiorLine A I y R)
    (hc : ((slicePair A R I y).homologyπ n).hom ζ =
      crossN R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I)) (GA.regDim A I)
        (GA.dimE A.lab (Finset.univ \ I)) n hn cR v0)
    (θ0 : O.fiber x)
    (hθ : (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (e I x y p θ0 w0) = cR) :
    pointValue A R h φ O ja x zx = θ0 := by
  subst hn
  have e2 := value_eq_of_rep A R h φ O u e ja hja x I y p hy hN b zx hzx w0 v0 ζ hζ
  have h1 := (DiagPoint.cross_bij A R I u y hy).1 (e2.symm.trans hc)
  have cancel : ∀ (M : Type) [AddCommGroup M] [Module R M] (a b : M),
      a ⊗ₜ[R] v0 = b ⊗ₜ[R] v0 → a = b := by
    intro M _ _ a b hab
    obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
    obtain ⟨r, hr⟩ := hv (fc.symm 1)
    have h2 := congrArg (fun t => (TensorProduct.rid R M)
      (TensorProduct.map LinearMap.id fc.toLinearMap t)) hab
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul] at h2
    have h3 : r * fc v0 = 1 := by
      have := congrArg fc hr
      simpa only [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] using this
    have h4 := congrArg (fun m => r • m) h2
    simpa only [smul_smul, h3, one_smul] using h4
  have h2 := cancel _ _ _ h1
  have h0 : e I x y p (pointValue A R h φ O ja x zx) w0 = e I x y p θ0 w0 := by
    have hinj : Function.Injective (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom :=
      (ConcreteCategory.bijective_of_isIso
        (eqToHom (GA.chartLine_of_not_bd A I y hy R))).1
    exact hinj (h2.trans hθ.symm)
  have hw' : e I x y p (pointValue A R h φ O ja x zx) = e I x y p θ0 := by
    refine DFunLike.ext _ _ fun v => ?_
    obtain ⟨r, rfl⟩ := hw v
    change e I x y p (pointValue A R h φ O ja x zx) (r • w0) = e I x y p θ0 (r • w0)
    rw [map_smul, map_smul, h0]
  exact (e I x y p).injective hw'

end Value

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
