import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Degrees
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
section
variable {C D Z N V W : Type}
  [AddCommMonoid C] [AddCommMonoid D] [AddCommMonoid Z] [AddCommMonoid N]
  [AddCommMonoid V] [AddCommMonoid W]
  [Module R C] [Module R D] [Module R Z] [Module R N] [Module R V] [Module R W]

theorem relay {X Y : Type} {x x' : X} {y y' : Y}
    (b : X → Y → V) (w : Z →ₗ[R] N →ₗ[R] W) (a : N)
    (f : C →ₗ[R] V) (g : D →ₗ[R] W) (s t : R) {c : C} {d : D} {z z' : Z} {u v : R}
    (hx : x=x') (hy : y=y') (hl : f c = u • b x y)
    (hr : g d = w z a) (hz : z = v • z')
    (hh : HEq ((s*u) • b x' y') ((t*v) • w z' a)) :
    HEq (f (s • c)) (g (t • d)) := by
  rw [map_smul,map_smul,hl,hr,hx,hy,hz,map_smul,LinearMap.smul_apply,smul_smul,smul_smul]
  exact hh
end

theorem blocks_count {i j i' j' a b c e f g h k l p q : ℕ}
    (h1 : i+e=i') (h2 : j+f=j') (h3 : i'+j'=a) (h4 : a+g=b)
    (h5 : i+j=c) (h6 : c+h=k) (h7 : k+l=b) :
    p+e+(q+f)+g=p+q+h+l := by omega

theorem new_degree {v a c m : ℤ} {i i' e p q : ℕ} (h : i+e=i')
    (hp : v-a+(i:ℤ)-p=m-a+q) : v-c+(i':ℤ)-(p+e:ℕ)=m-c+q := by omega

theorem total_degree {d e i j n : ℤ} {a b f g h p q z : ℕ}
    (ha : a+b=f) (hb : f+g=h) (hc : d+(a:ℤ)-p=i) (hd : e+(b:ℤ)-q=j)
    (he : i+j=n) (hz : p+q+g=z) : d+e+(h:ℤ)-z=n := by omega
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
