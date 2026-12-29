import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Times
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

structure Move (U V : Base) where
  f : C(U.X,V.X)
  hf : Set.MapsTo f U.Z V.Z

variable {A B : Pair} {U V : Base} {ι : Type} [DecidableEq ι] [Fintype ι]
  {L : GA.Labels.{0,0} ι}

def post (a : Pairing A B (based L U)) (b : Move U V) :
    Pairing A B (based L V) :=
  ⟨b.f.comp a.f, b.hf.comp a.hf, a.obs⟩

def Move.map (b : Move U V) (L : GA.Labels.{0,0} ι) (n : ℕ) :
    Chains R (based L U) n →ₗ[R] Chains R (based L V) n :=
  TensorProduct.map ((pairMap R _ _ b.f b.hf).f n).hom' LinearMap.id

omit [DecidableEq ι] in
theorem push_cross (a : Pairing A B (based L U)) (b : Move U V)
    {p q n : ℕ} (h : p+q=n) (x : (singularPair R A.Z).X p) (y : (singularPair R B.Z).X q) :
    ((pairMap R _ _ b.f b.hf).f n).hom' (cross R a.f a.hf p q n h x y) =
      cross R (post a b).f (post a b).hf p q n h x y := by
  subst h
  have k := congrArg (fun f : singularPair R (relativeShuffleSet A.Z B.Z) ⟶ singularPair R V.Z =>
    (f.f (p+q)).hom' (relativeShuffle R A.Z B.Z p q x y))
    (pairMap_comp R _ _ _ a.f b.f a.hf b.hf)
  exact k

omit [DecidableEq ι] in
theorem post_mul (a : Pairing A B (based L U)) (b : Move U V)
    {p q n : ℕ} (h : p+q=n) (x : Chains R A p) (y : Chains R B q) :
    b.map R L n (a.mul R h x y) = (post a b).mul R h x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul x u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul y v =>
      rw [Pairing.mul_tmul, Pairing.mul_tmul, Move.map,TensorProduct.map_tmul,push_cross R a b]
      rfl
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
