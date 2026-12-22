import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct
namespace ImplicitAtlas.Full.HA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
/-! The point product of Pardon, Remarks 4.2.2 and Definition A.6.2.
Only the Leibniz formula is needed for descent. -/

namespace LocalProduct

variable {R : Type} [CommRing R]
variable (K : ChainComplex (ModuleCat.{0} R) ℕ)

/-- Membership in the image of a differential. Off the adjacent degree the image is zero. -/
def Boundary (n : ℕ) (z : K.X n) : Prop := ∃ i, ∃ w : K.X i, (K.d i n).hom w = z

theorem boundary_cast {n m : ℕ} (e : n = m) (z : K.X n)
    (hz : Boundary K m (relCast R (congrArg K.X e) z)) : Boundary K n z := by
  subst m
  exact hz

theorem cycle_d (n m : ℕ) (z : K.cycles n) :
    (K.d n m).hom' ((K.iCycles n).hom z) = 0 :=
  CategoryTheory.congr_fun (K.iCycles_d n m) z

theorem class_surjective (n : ℕ) : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- Exactness of chains-to-cycles followed by projection to homology. -/
theorem class_zero_rep (n : ℕ) (z : K.cycles n) (hz : (K.homologyπ n).hom z = 0) :
    ∃ w : K.X (n+1), (K.d (n+1) n).hom' w = (K.iCycles n).hom z := by
    let S := ShortComplex.mk (K.toCycles (n+1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ (n+1) n)
    have hS : S.Exact := S.exact_of_g_is_cokernel
      (K.homologyIsCokernel (n+1) n ((ComplexShape.down ℕ).prev_eq'
        (ComplexShape.down_mk _ _ rfl)))
    obtain ⟨w, hw⟩ := (S.moduleCat_exact_iff.mp hS) z hz
    change (K.toCycles (n+1) n).hom w = z at hw
    refine ⟨w,?_⟩
    rw [← hw]
    exact (CategoryTheory.congr_fun (K.toCycles_i (n+1) n) w).symm

theorem class_zero (n : ℕ) (z : K.cycles n)
    (hz : Boundary K n ((K.iCycles n).hom z)) : (K.homologyπ n).hom z = 0 := by
    obtain ⟨i,w,hw⟩ := hz
    have he : (K.toCycles i n).hom w = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      exact (CategoryTheory.congr_fun (K.toCycles_i i n) w).trans hw
    rw [← he]
    exact CategoryTheory.congr_fun (K.toCycles_comp_homologyπ i n) w

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {n : ℕ} (L : M →ₗ[R] N →ₗ[R] K.X n)
    (hL : ∀ a b, (K.d n ((ComplexShape.down ℕ).next n)).hom (L a b) = 0)

/-- A bilinear map landing in cycles by the universal property of the kernel. -/
def lift₂ : M →ₗ[R] N →ₗ[R] K.cycles n :=
  let f : M → N →ₗ[R] K.cycles n := fun a =>
    (K.liftCycles (ModuleCat.ofHom (L a)) _ rfl
      (ModuleCat.hom_ext (LinearMap.ext (hL a)))).hom
  have hf : ∀ a b, (K.iCycles n).hom (f a b) = L a b := fun a b =>
    CategoryTheory.congr_fun (K.liftCycles_i (ModuleCat.ofHom (L a)) _ rfl
      (ModuleCat.hom_ext (LinearMap.ext (hL a)))) b
  { toFun := f
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro t
      apply (show Function.Injective (K.iCycles n).hom from
        (ModuleCat.mono_iff_injective _).mp inferInstance)
      simp only [LinearMap.add_apply, map_add, hf]
    map_smul' := by
      intro r a
      apply LinearMap.ext
      intro t
      apply (show Function.Injective (K.iCycles n).hom from
        (ModuleCat.mono_iff_injective _).mp inferInstance)
      simp only [RingHom.id_apply, LinearMap.smul_apply, map_smul, hf] }

theorem lift₂_apply (a : M) (b : N) :
    (K.iCycles n).hom (lift₂ K L hL a b) = L a b :=
  CategoryTheory.congr_fun (K.liftCycles_i (ModuleCat.ofHom (L a)) _ rfl
    (ModuleCat.hom_ext (LinearMap.ext (hL a)))) b

section Relative
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (p q : ℕ)
local notation "C₁" => singularPair R A
local notation "C₂" => singularPair R B
local notation "D" => singularPair R (relativeShuffleSet A B)

def onCycles : ((C₁).cycles p) →ₗ[R] ((C₂).cycles q) →ₗ[R] ((D).X (p+q)) :=
  precomp1 ((C₁).iCycles p).hom
    (precomp2 ((C₂).iCycles q).hom (relativeShuffle R A B p q))

theorem closed (h : RelativeShuffleLeibniz R) (a : (C₁).cycles p) (b : (C₂).cycles q) :
    ((D).d (p+q) ((ComplexShape.down ℕ).next (p+q))).hom (onCycles R A B p q a b) = 0 := by
  change ((D).d (p+q) ((ComplexShape.down ℕ).next (p+q))).hom'
    (relativeShuffle R A B p q (((C₁).iCycles p).hom a) (((C₂).iCycles q).hom b)) = 0
  have hν (n : ℕ) : (ComplexShape.down ℕ).next (n+1) = n :=
    (ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk _ _ rfl)
  have hν' (i j : ℕ) : (ComplexShape.down ℕ).next (i+(j+1)) = i+j := hν (i+j)
  rcases p with _|p <;> rcases q with _|q
  · rw [(D).shape _ _ (by rw [ComplexShape.down_Rel]; omega)]
    rfl
  · rw [hν' 0 q, (h A B).2.1, cycle_d]
    exact map_zero _
  · rw [hν p, (h A B).2.2, cycle_d]
    simp only [map_zero, LinearMap.zero_apply]
  · rw [hν' (p+1) q, (h A B).1, cycle_d, cycle_d]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- If the first class vanishes, the shuffle is a boundary, after degree transport. -/
theorem boundary_left (h : RelativeShuffleLeibniz R) (a : (C₁).cycles p) (b : (C₂).cycles q)
    (ha : ((C₁).homologyπ p).hom a = 0) : Boundary D (p+q) (onCycles R A B p q a b) := by
  obtain ⟨w,hw⟩ := class_zero_rep C₁ p a ha
  change Boundary D (p+q) (relativeShuffle R A B p q (((C₁).iCycles p).hom a) (((C₂).iCycles q).hom b))
  rw [← hw]
  cases q with
  | zero =>
    refine boundary_cast D (Nat.add_zero p) _ ⟨p+1+0,
      relativeShuffle R A B (p+1) 0 w (((C₂).iCycles 0).hom b), ?_⟩
    exact (h A B).2.2 p w _
  | succ q =>
    refine boundary_cast D ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm)
      _ ⟨p+1+(q+1), relativeShuffle R A B (p+1) (q+1) w (((C₂).iCycles (q+1)).hom b), ?_⟩
    have hh := (h A B).1 p q w (((C₂).iCycles (q+1)).hom b)
    rw [cycle_d, map_zero, smul_zero, add_zero] at hh
    exact hh

/-- For the second variable we multiply the bounding chain by the Koszul sign. -/
theorem boundary_right (h : RelativeShuffleLeibniz R) (a : (C₁).cycles p) (b : (C₂).cycles q)
    (hb : ((C₂).homologyπ q).hom b = 0) : Boundary D (p+q) (onCycles R A B p q a b) := by
  obtain ⟨w,hw⟩ := class_zero_rep C₂ q b hb
  change Boundary D (p+q) (relativeShuffle R A B p q (((C₁).iCycles p).hom a) (((C₂).iCycles q).hom b))
  rw [← hw]
  cases p with
  | zero =>
    exact ⟨0+(q+1), relativeShuffle R A B 0 (q+1) (((C₁).iCycles 0).hom a) w,
      (h A B).2.1 q _ w⟩
  | succ p =>
    refine ⟨p+1+(q+1), (-1 : R)^(p+1) •
      relativeShuffle R A B (p+1) (q+1) (((C₁).iCycles (p+1)).hom a) w, ?_⟩
    have hh := (h A B).1 p q (((C₁).iCycles (p+1)).hom a) w
    rw [cycle_d, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hh
    rw [map_smul]
    exact (congrArg (fun z => (-1 : R)^(p+1) • z) hh).trans (by
      simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul])

variable (h : RelativeShuffleLeibniz R)

/-- The cycle whose underlying chain is the signed relative shuffle. -/
def shuffleCycle : (C₁).cycles p →ₗ[R] (C₂).cycles q →ₗ[R] (D).cycles (p+q) :=
  lift₂ D (onCycles R A B p q) (closed R A B p q h)

theorem shuffleCycle_rep (a : (C₁).cycles p) (b : (C₂).cycles q) :
    ((D).iCycles (p+q)).hom (shuffleCycle R A B p q h a b) =
      relativeShuffle R A B p q (((C₁).iCycles p).hom a) (((C₂).iCycles q).hom b) :=
  lift₂_apply D (onCycles R A B p q) (closed R A B p q h) a b

def onClasses : (C₁).cycles p →ₗ[R] (C₂).cycles q →ₗ[R] (D).homology (p+q) :=
  postcomp2 ((D).homologyπ (p+q)).hom (shuffleCycle R A B p q h)

theorem killRight (a : (C₁).cycles p) (b : (C₂).cycles q) (hb : ((C₂).homologyπ q).hom b = 0) :
    onClasses R A B p q h a b = 0 := by
  rw [onClasses, postcomp2_apply]
  apply class_zero
  rw [shuffleCycle_rep]
  exact boundary_right R A B p q h a b hb

def descendRight : (C₁).cycles p →ₗ[R] (C₂).homology q →ₗ[R] (D).homology (p+q) :=
  descendBilinearLi ((C₂).homologyπ q).hom (class_surjective C₂ q) (onClasses R A B p q h)
    (killRight R A B p q h)

theorem killLeft (a : (C₁).cycles p) (ha : ((C₁).homologyπ p).hom a = 0) :
    descendRight R A B p q h a = 0 := by
  apply LinearMap.ext
  intro t
  obtain ⟨b,rfl⟩ := class_surjective C₂ q t
  rw [descendRight, descendBilinearLi_apply, LinearMap.zero_apply, onClasses, postcomp2_apply]
  apply class_zero
  rw [shuffleCycle_rep]
  exact boundary_left R A B p q h a b ha

/-- Descent in both variables through the actual projections to homology. -/
def relativeCross : (C₁).homology p →ₗ[R] (C₂).homology q →ₗ[R] (D).homology (p+q) :=
  descendAlong ((C₁).homologyπ p).hom (class_surjective C₁ p) (descendRight R A B p q h)
    (killLeft R A B p q h)

theorem relativeCross_rep (a : (C₁).cycles p) (b : (C₂).cycles q) :
    relativeCross R A B p q h (((C₁).homologyπ p).hom a) (((C₂).homologyπ q).hom b) =
      ((D).homologyπ (p+q)).hom (shuffleCycle R A B p q h a b) := by
  rw [relativeCross, descendAlong_apply, descendRight, descendBilinearLi_apply]
  rfl

end Relative
end LocalProduct

section Point
variable {X Y : Type}

/-- The relative shuffle target is the punctured product. -/
theorem pointShuffleSet (x : X) (y : Y) :
    relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y) = {(x,y)}ᶜ := by
  ext ⟨u,v⟩
  simp only [relativeShuffleSet, Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_compl_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, and_true, true_and, not_and_or]

variable [TopologicalSpace X] [TopologicalSpace Y]
variable (R : Type) [CommRing R] (h : RelativeShuffleLeibniz R)
    (x : X) (y : Y) (p q : ℕ)

/-- The identification is induced solely by equality of the punctured subsets. -/
def pointCrossBilinear : pointH R x p →ₗ[R] pointH R y q →ₗ[R] pointH R (x,y) (p+q) :=
  postcomp2
    (relCast R (congrArg (fun S => (singularPair R S).homology (p+q)) (pointShuffleSet x y)))
    (LocalProduct.relativeCross R {x}ᶜ {y}ᶜ p q h)

/-- Exterior product of point-local homology classes. -/
def pointCross : (pointH R x p ⊗[R] pointH R y q) →ₗ[R] pointH R (x,y) (p+q) :=
  TensorProduct.lift (pointCrossBilinear R h x y p q)

/-- Representatives, with underlying chains given by `LocalProduct.shuffleCycle_rep`. -/
theorem pointCross_rep (a : (singularPair R ({x}ᶜ : Set X)).cycles p)
    (b : (singularPair R ({y}ᶜ : Set Y)).cycles q) :
    pointCross R h x y p q (((singularPair R {x}ᶜ).homologyπ p).hom a ⊗ₜ[R]
      ((singularPair R {y}ᶜ).homologyπ q).hom b) =
      relCast R (congrArg (fun S => (singularPair R S).homology (p+q)) (pointShuffleSet x y))
        (((singularPair R (relativeShuffleSet {x}ᶜ {y}ᶜ)).homologyπ (p+q)).hom
          (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a b)) := by
  rw [pointCross, TensorProduct.lift.tmul, pointCrossBilinear, postcomp2_apply,
    LocalProduct.relativeCross_rep]

end Point

/-- Naturality with respect to maps of punctured pairs. -/
def PointCrossNaturality (R : Type) [CommRing R] : Prop :=
  ∀ (h : RelativeShuffleLeibniz R)
    {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] (x : X) (y : Y) (x' : X') (y' : Y')
    (f : C(X,X')) (g : C(Y,Y')) (hf : Set.MapsTo f {x}ᶜ {x'}ᶜ)
    (hg : Set.MapsTo g {y}ᶜ {y'}ᶜ) (p q : ℕ) (a : pointH R x p) (b : pointH R y q),
      pointMap R (x,y) (x',y') (p+q) (ContinuousMap.prodMap f g)
        (by rw [← pointShuffleSet, ← pointShuffleSet]; exact relativeShuffleSet_mapsTo f g hf hg)
        (pointCross R h x y p q (a ⊗ₜ[R] b)) =
      pointCross R h x' y' p q (pointMap R x x' p f hf a ⊗ₜ[R] pointMap R y y' q g hg b)

/-- The graded symmetry of Pardon (4.2.2), with explicit change of total degree. -/
def PointCrossSymmetry (R : Type) [CommRing R] : Prop :=
  ∀ (h : RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p q : ℕ) (a : pointH R x p) (b : pointH R y q),
      pointMap R (x,y) (y,x) (p+q)
        ⟨Prod.swap, continuous_prod_mk.mpr ⟨continuous_snd,continuous_fst⟩⟩
        (by rw [← pointShuffleSet, ← pointShuffleSet]; exact relativeShuffleSet_swap _ _)
        (pointCross R h x y p q (a ⊗ₜ[R] b)) =
      (-1 : R)^(p*q) • relCast R (congrArg (pointH R (y,x)) (Nat.add_comm q p))
        (pointCross R h y x q p (b ⊗ₜ[R] a))

/-- Local top-degree assertion for actual Euclidean neighbourhoods, not a general
Künneth assertion. The chain Leibniz identity is a separate obligation. -/
def PointCrossLocalIso (R : Type) [CommRing R] : Prop :=
  ∀ (h : RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (x : X) (y : Y) (p q : ℕ)
    (e : PartialHomeomorph X (EuclideanSpace ℝ (Fin p)))
    (f : PartialHomeomorph Y (EuclideanSpace ℝ (Fin q))),
    x ∈ e.source → y ∈ f.source → Function.Bijective (pointCross R h x y p q)

end ImplicitAtlas.Full.HA
end
