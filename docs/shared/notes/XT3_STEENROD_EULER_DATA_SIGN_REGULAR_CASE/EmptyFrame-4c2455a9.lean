import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

/- The horizontal shuffle follows HA/PointHomotopy/Basic, §Zero.
We need the representative itself, uniformly in the other factor and
under changes of obstruction coordinates. -/
section PointUnit
open HomologicalComplex
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.Impl.LocalCross ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def flatPath (n : ℕ) : LatticePath n 0 where
  pos k := (k,0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl,rfl⟩

private theorem flat_eq (n : ℕ) (π : LatticePath n 0) : π = flatPath n := by
  have hs (i : Fin (n+1)) : (π.pos i).1.val = i.val := by
    induction i using Fin.induction with
    | zero => rw [π.start]
    | succ i ih =>
      obtain ⟨h,_⟩|⟨_,h⟩ := π.step i
      · rw [h,ih]
        rfl
      · have e (j : Fin (n+1)) : (π.pos j).2 = 0 := Fin.ext (by have := (π.pos j).2.isLt; omega)
        rw [e,e] at h
        simp at h
  have he : π.pos = (flatPath n).pos :=
    funext fun i => Prod.ext (Fin.ext (hs i)) (Fin.ext (by change (π.pos i).2.val = 0; have := (π.pos i).2.isLt; omega))
  cases π
  unfold flatPath at *
  congr

def atom (y : Y) : (singularPair R {y}ᶜ).X 0 :=
  ((singularPairProj R {y}ᶜ).f 0).hom' (Finsupp.single (ContinuousMap.const (stdSimplex 0) y) 1)

theorem atom_cycle (y : Y) :
    ∃ z : (singularPair R {y}ᶜ).cycles 0,
      (singularPair R {y}ᶜ).iCycles 0 z = atom R y := by
  apply ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl.exists_cycle
  rw [(singularPair R {y}ᶜ).shape _ _ (by simp [ComplexShape.down_Rel])]
  rfl

def pointUnit (y : Y) : pointH R y 0 :=
  (singularPair R {y}ᶜ).homologyπ 0 (Classical.choose (atom_cycle R y))

theorem atom_map (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (h : f x = y) : pointMap R x y 0 f hf (pointUnit R x) = pointUnit R y := by
  let u := pairMap R _ _ f hf
  let z := Classical.choose (atom_cycle R x)
  let w := Classical.choose (atom_cycle R y)
  have h1 : (u.f 0).hom' (atom R x) = atom R y := by
    have hv : f.comp (ContinuousMap.const (stdSimplex 0) x) =
        ContinuousMap.const (stdSimplex 0) y := ContinuousMap.ext fun _ => h
    unfold u atom
    rw [adjoin_pairMap_f,adjoin_relativeChainMap_single,hv]
  have h2 : cyclesMap u 0 z = w := by
    apply (ModuleCat.mono_iff_injective ((singularPair R {y}ᶜ).iCycles 0)).mp inferInstance
    have h3 : (singularPair R {x}ᶜ).iCycles 0 z = atom R x := Classical.choose_spec (atom_cycle R x)
    exact (ConcreteCategory.congr_hom (cyclesMap_i u 0) z).trans
      ((congrArg (u.f 0).hom h3).trans (h1.trans (Classical.choose_spec (atom_cycle R y)).symm))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality u 0) z).trans
    (congrArg ((singularPair R {y}ᶜ).homologyπ 0).hom h2)

def insertPoint (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),continuous_id.prod_mk continuous_const⟩

theorem insertPoint_rel (A : Set X) (y : Y) :
    Set.MapsTo (insertPoint y) A (relativeShuffleSet A {y}ᶜ) :=
  fun _ h => Or.inl ⟨h,trivial⟩

theorem insertPoint_punctured (x : X) (y : Y) :
    Set.MapsTo (insertPoint y) {x}ᶜ {(x,y)}ᶜ :=
  fun _ h e => h (congrArg Prod.fst (show (_,y) = (x,y) from e))

theorem shuffle_atom (A : Set X) (n : ℕ) (y : Y) (a : (singularPair R A).X n) :
    relativeShuffle R A {y}ᶜ n 0 a (atom R y) =
      ((pairMap R _ _ _ (insertPoint_rel A y)).f n).hom' a := by
  letI : Unique (LatticePath n 0) := ⟨⟨flatPath n⟩,flat_eq n⟩
  obtain ⟨w,rfl⟩ := singularPairProj_surjective R A n a
  induction w using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | hsingle σ r =>
    change C(stdSimplex n, X) at σ
    have hi : (flatPath n).invCount = 0 := by simp [LatticePath.invCount,flatPath]
    have he : shuffleSimplex (flatPath n) σ (ContinuousMap.const (stdSimplex 0) y) =
        (insertPoint y).comp σ := by
      have h (u : stdSimplex n) (i : Fin (n+1)) :
          (∑ k : Fin (n+1), u.val k * (if k = i then 1 else 0)) = u.val i := by simp
      exact ContinuousMap.ext fun u => Prod.ext (congrArg σ (Subtype.ext (funext (h u)))) rfl
    unfold atom
    rw [relativeShuffle_apply_single,Fintype.sum_unique,adjoin_pairMap_f,
      adjoin_relativeChainMap_single]
    simp only [show (default : LatticePath n 0) = flatPath n from rfl,Nat.zero_mul,
      Nat.mul_zero,zero_add,hi,pow_zero,mul_one,he]
    rfl

theorem pointUnit_right (l : RelativeShuffleLeibniz R) (x : X) (y : Y) (n : ℕ)
    (a : pointH R x n) :
    pointCross R l x y n 0 (a ⊗ₜ[R] pointUnit R y) =
      pointMap R x (x,y) n (insertPoint y) (insertPoint_punctured x y) a := by
  obtain ⟨z,rfl⟩ := LocalProduct.class_surjective (singularPair R {x}ᶜ) n a
  let b := Classical.choose (atom_cycle R y)
  let P := pairMap R _ _ _ (insertPoint_rel {x}ᶜ y)
  let D := singularPair R (relativeShuffleSet {x}ᶜ {y}ᶜ)
  have he : LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ n 0 l z b = cyclesMap P n z := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
    have h := LocalProduct.shuffleCycle_rep R {x}ᶜ {y}ᶜ n 0 l z b
    have hb : ((singularPair R {y}ᶜ).iCycles 0).hom b = atom R y := Classical.choose_spec (atom_cycle R y)
    rw [hb,shuffle_atom] at h
    exact h.trans (ConcreteCategory.congr_hom (cyclesMap_i P n) z).symm
  refine (pointCross_rep R l x y n 0 z b).trans ?_
  rw [he]
  have hπ : (D.homologyπ (n+0)).hom (cyclesMap P n z) =
      homologyMap P n ((singularPair R {x}ᶜ).homologyπ n z) :=
    (ConcreteCategory.congr_hom (homologyπ_naturality P n) z).symm
  rw [hπ]
  exact (homologyMap_cast R (rfl : ({x}ᶜ : Set X) = {x}ᶜ)
    (pointShuffleSet x y) (insertPoint y) (insertPoint_rel _ y)
    (insertPoint_punctured x y) n ((singularPair R {x}ᶜ).homologyπ n z)).symm

end PointUnit

section ObsAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] [IsEmpty κ] (L : GA.Labels.{0,0} κ)

omit [DecidableEq κ] in
theorem empty_dimE (I : Finset κ) : GA.dimE L I = 0 := by
  simp [GA.dimE, show I = ∅ from Subsingleton.elim _ _]

def atomAt {Y : Type} [TopologicalSpace Y] (y : Y) (m : ℕ) (hm : m = 0) :
    HA.pointH R y m :=
  (eqToHom (congrArg (HA.pointH R y) hm.symm)).hom (pointUnit R y)

def obsAtom (I : Finset κ) : GA.ObsLine L I R :=
  atomAt R (0 : GA.E L I) (GA.dimE L I) (empty_dimE L I)

end ObsAtom


section ObsCrossUnit
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.NormalProduct
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem homeo_atom (e : X ≃ₜ Y) (x : X) (m : ℕ) (hm : m = 0) :
    HA.pointHomeomorph R e x m (atomAt R x m hm) = atomAt R (e x) m hm := by
  subst m
  exact atom_map R x (e x) ⟨e,e.continuous⟩ (fun _ h he => h (e.injective he)) rfl

theorem inverseCross_atom (l : HA.RelativeShuffleLeibniz R)
    (w : X × Y) (x : X) (v : Y) (hw : w = (x,v)) (r m n : ℕ) (hr : r = m+n)
    (hb : Function.Bijective (HA.pointCross R l x v m n))
    (hz : r = 0) (hm : m = 0) (hn : n = 0) :
    inverseCross R l w x v hw r m n hr hb (atomAt R w r hz) =
      atomAt R x m hm ⊗ₜ[R] atomAt R v n hn := by
  subst w
  subst r
  subst m
  subst n
  change (LinearEquiv.ofBijective _ hb).symm (pointUnit R (x,v)) =
    pointUnit R x ⊗ₜ[R] pointUnit R v
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact ((pointUnit_right R l x v 0 (pointUnit R x)).trans
    (atom_map R x (x,v) (insertPoint v) (insertPoint_punctured x v) rfl)).symm

variable [T2Space X] [CompactSpace X] {κ : Type} [DecidableEq κ]
    [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)

theorem obsCross_atom (u : GA.NormalProductLaws T R) (I : Finset κ) :
    obsCross T R u I (obsAtom R T.lab I) (obsAtom R T.lab (Finset.univ \ I)) =
      obsAtom R T.lab Finset.univ := by
  unfold obsCross
  apply (LinearEquiv.symm_apply_eq _).mpr
  unfold GA.obsDecomposition obsAtom
  rw [LinearEquiv.trans_apply]
  have h := homeo_atom R (coordinates T.lab (Finset.subset_univ I)) 0 _ (empty_dimE T.lab Finset.univ)
  let s := Finset.subset_univ I
  let F := inverseCross R u.leibniz (coordinates T.lab s 0) _ _
    (coordinates_zero T.lab s) _ _ _ (sum_dim T.lab s) (u.obs I Finset.univ s)
  exact ((congrArg F h).trans (inverseCross_atom R u.leibniz _ _ _ (coordinates_zero T.lab s)
    _ _ _ (sum_dim T.lab s) (u.obs I Finset.univ s) (empty_dimE T.lab Finset.univ)
      (empty_dimE T.lab I) (empty_dimE T.lab (Finset.univ \ I)))).symm

theorem obs_scalar (u : GA.NormalProductLaws T R)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) (r : R)
    (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    b.symm (obsCross T R u ∅ (obsAtom R T.lab ∅) (obsAtom R T.lab (Finset.univ \ ∅))) * r = 1 := by
  rw [obsCross_atom, mul_comm, ← smul_eq_mul, ← map_smul, ← hb,b.symm_apply_apply]

end ObsCrossUnit

section ProjectUnit
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def dropPoint [Subsingleton Y] : C(X × Y,X) := ⟨Prod.fst,continuous_fst⟩

theorem dropPoint_rel [Subsingleton Y] (x : X) (y : Y) :
    Set.MapsTo dropPoint {(x,y)}ᶜ {x}ᶜ :=
  fun _ h e => h (Prod.ext e (Subsingleton.elim _ _))

theorem drop_pointUnit [Subsingleton Y] (l : HA.RelativeShuffleLeibniz R)
    (x : X) (y : Y) (k m : ℕ) (hm : m = 0) (a : HA.pointH R x k) :
    HA.pointMap R (x,y) x (k+m) dropPoint (dropPoint_rel x y)
      (HA.pointCross R l x y k m (a ⊗ₜ[R] atomAt R y m hm)) =
        HA.relCast R (congrArg (HA.pointH R x) (show k = k+m by rw [hm,Nat.add_zero])) a := by
  subst m
  change HA.pointMap R (x,y) x k dropPoint (dropPoint_rel x y)
      (HA.pointCross R l x y k 0 (a ⊗ₜ[R] pointUnit R y)) = a
  rw [pointUnit_right]
  let P := HA.pairMap R _ _ (insertPoint y) (insertPoint_punctured x y)
  let Q := HA.pairMap R _ _ dropPoint (dropPoint_rel x y)
  have h : P ≫ Q = 𝟙 _ := by
    unfold P Q
    rw [HA.pairMap_comp]
    exact HA.pairMap_id R {x}ᶜ (fun _ h => h)
  have e := HomologicalComplex.homologyMap_comp P Q k
  rw [h,HomologicalComplex.homologyMap_id] at e
  exact ConcreteCategory.congr_hom e.symm a

end ProjectUnit

section RestrictAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι]

def emptyAtom (L : GA.Labels.{0,0} ι) : GA.ObsLine L ∅ R :=
  atomAt R (0 : GA.E L ∅) _ (by simp [GA.dimE])

theorem atomAt_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (h : f x = y)
    (m n : ℕ) (he : m = n) (hm : m = 0) :
    HA.relCast R (congrArg (HA.pointH R y) he)
      (HA.pointMap R x y m f hf (atomAt R x m hm)) = atomAt R y n (he.symm.trans hm) := by
  subst n
  subst m
  exact atom_map R x y f hf h

theorem emptyAtom_restrict (L : GA.Labels.{0,0} ι) (S : Set ι) :
    obsReindex L S ∅ R (emptyAtom R (L.restrict S)) = emptyAtom R L :=
  atomAt_map R _ _ (reindexMap L S ∅) (reindexMap_mapsTo L S ∅) rfl
    _ _ (dimE_restrict L S ∅) (by simp [GA.dimE])

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℤ} (A : GA.Atlas X ι d) (S : Set ι) (hv : GA.RestrictionValid A S)

theorem transport_twice {V W U : ModuleCat.{0} R} (h : V = W) (k : W = U) (m : V = U) (x : V) :
    (eqToHom k).hom ((eqToHom h).hom x) = (eqToHom m).hom x := by
  subst W
  subst U
  rfl

theorem emptyFrame_restrict (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O)
    (x : X) (y : (A.restrict S hv).Regular ∅)
    (p : GA.Foot (A.restrict S hv).transitions ∅ ∅ y.val ((A.restrict S hv).base x))
    (hy : y.val ∉ (A.restrict S hv).charts.bd ∅) (t : O.fiber x) :
    (eqToHom (GA.chartLine_of_not_bd (A.restrict S hv) ∅ y hy R)).hom
      (restrictFrames A S hv R O e ∅ x y p t (emptyAtom R (A.restrict S hv).lab)) =
      (eqToHom (GA.chartLine_of_not_bd A ∅ y hy R)).hom
        (e ∅ x y (restrict_foot A S hv p) t (emptyAtom R A.lab)) := by
  have h := emptyAtom_restrict R A.lab S
  change (eqToHom (GA.chartLine_of_not_bd (A.restrict S hv) ∅ y hy R)).hom
      ((eqToHom (chartLine_restrict A S hv R ∅ y).symm).hom
        (e ∅ x y (restrict_foot A S hv p) t (obsReindex A.lab S ∅ R (emptyAtom R (A.lab.restrict S))))) = _
  rw [h]
  exact transport_twice R _ _ _ _

end RestrictAtom
#print axioms atomAt_map
#print axioms emptyAtom_restrict
#print axioms transport_twice
#print axioms emptyFrame_restrict
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

