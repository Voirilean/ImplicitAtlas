import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VNorm
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsLaws

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
namespace Degree

variable {S : Type} [CommRing S]

structure Frame (S : Type) [CommRing S] where
  C : HA.ComplexOf S
  a : ℤ
  b : ℤ

abbrev Frame.p (X : Frame S) := shiftCx X.a (shiftCx X.b X.C)
def Frame.d (X : Frame S) := X.a + X.b
def Frame.up (X : Frame S) {i n : ℤ} (e : i=n-X.a-X.b) : X.C.X i →ₗ[S] X.p.X n :=
  (X.C.XIsoOfEq e).hom.hom

variable {X Y Z' W : Frame S}

def F (f : X.C ⟶ Y.C) (g : X.p ⟶ Y.p) : Prop :=
  X.d = Y.d ∧ ∀ (i n : ℤ) (h : i=n-X.a-X.b) (k : i=n-Y.a-Y.b) (x : X.C.X i),
    (g.f n).hom (X.up h x) = Y.up k ((f.f i).hom x)

abbrev pureT {K L : HA.ComplexOf S} {n i j : ℤ} (e : i+j=n)
    (x : K.X i) (y : L.X j) := HA.tensorIn K L n i j e (x ⊗ₜ[S] y)

def Pairs (f : HA.tensorCx X.C Y.C ⟶ Z'.C) (g : HA.tensorCx X.p Y.p ⟶ Z'.p) : Prop :=
  X.d + Y.d = Z'.d ∧ ∀ (i j n m : ℤ) (h : i=n-X.a-X.b) (k : j=m-Y.a-Y.b)
    (l : i+j=n+m-Z'.a-Z'.b) (x : X.C.X i) (y : Y.C.X j),
    (g.f (n+m)).hom (pureT (K := X.p) (L := Y.p) rfl (X.up h x) (Y.up k y)) =
      HA.shiftSign S (X.d*j) • Z'.up l ((f.f (i+j)).hom (pureT (K := X.C) (L := Y.C) rfl x y))

theorem shiftCore {V V' : HA.ComplexOf S} (f : V ⟶ V')
    (a b a' b' : ℤ) (ha : a'=a + -1) (hb : b= -1+b')
    (i n : ℤ) (h : i=n-a-b) (k : i=n-a'-b') (x : V.X i) :
    ((shiftedFace a a' ha (shiftMap f b ≫ shiftCast (-1) b' b hb V')).f n).hom
      ((V.XIsoOfEq h).hom.hom x) = (V'.XIsoOfEq k).hom.hom ((f.f i).hom x) := by
  subst i
  change ((shiftCx b' V').XIsoOfEq (show n-a-(-1)=n-a' by omega)).hom.hom
    ((V'.XIsoOfEq (show n-a-b=n-a-(-1)-b' by omega)).hom.hom ((f.f (n-a-b)).hom x)) = _
  exact (show ∀ {l m q : ℤ} (e : l=m-b') (r : m=q) (y : V'.X l),
    ((shiftCx b' V').XIsoOfEq r).hom.hom ((V'.XIsoOfEq e).hom.hom y) =
    (V'.XIsoOfEq (e.trans (congrArg (· - b') r))).hom.hom y from by intros l m q e r y; subst q l; rfl) _ _ _

theorem pure_cast {K L : HA.ComplexOf S} (i j n : ℤ) (e : i+j=n) (x : K.X i) (y : L.X j) :
    HA.tensorIn K L n i j e (x ⊗ₜ[S] y) =
      ((HA.tensorCx K L).XIsoOfEq e).hom.hom (HA.tensorIn K L (i+j) i j rfl (x ⊗ₜ[S] y)) := by
  subst n; rfl

theorem paired (f : HA.tensorCx X.C Y.C ⟶ Z'.C)
    (ha : Z'.a=X.a+Y.a + -1) (hb : X.b+Y.b= -1+Z'.b) :
    Pairs (X := X) (Y := Y) (Z' := Z') f (shiftedProd X.a Y.a Z'.a ha
      (shiftTensor X.b Y.b X.C Y.C ≫
        shiftMap ((((-X.a)*Y.b).negOnePow : ℤ) • f) (X.b+Y.b) ≫
          shiftCast (-1) Z'.b (X.b+Y.b) hb _)) := by
  refine ⟨by unfold Frame.d; omega, ?_⟩
  intro i j n m h k l x y
  subst i j
  let r : ℤ := (((-X.a)*Y.b).negOnePow : ℤ)
  let g := ((shiftedFace (X.a+Y.a) Z'.a ha
    (shiftMap (r • f) (X.b+Y.b) ≫ shiftCast (-1) Z'.b (X.b+Y.b) hb _)).f (n+m)).hom
  change g (shiftTensorAux X.b Y.b X.C Y.C (n+m-(X.a+Y.a))
    (shiftTensorAux X.a Y.a (shiftCx X.b X.C) (shiftCx Y.b Y.C) (n+m)
    (HA.tensorIn _ _ (n+m) n m rfl (x ⊗ₜ[S] y)))) = _
  rw [shiftTensorAux_in, map_smul, shiftTensorAux_in, map_smul, map_smul, pure_cast]
  unfold g
  rw [shiftCore _ _ _ _ _ ha hb _ _ _ l]
  change _ • _ • Z'.up l (r • (f.f _).hom _) = _
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul S, smul_smul, smul_smul]
  unfold r Frame.d
  rw [neg_pow, ← shift_add, ← shift_add]
  congr 2
  ring
theorem pure_map {A B C D : HA.ComplexOf S} (f : A ⟶ C) (g : B ⟶ D) {i j : ℤ}
    (x : A.X i) (y : B.X j) :
    ((HA.tensorMap f g).f (i+j)).hom (pureT (K := A) (L := B) rfl x y) =
      pureT (K := C) (L := D) rfl ((f.f i).hom x) ((g.f j).hom y) :=
  HA.tensorMapAux_in f g _ _ _ rfl x y

theorem pair_ext {A B C : HA.ComplexOf S} {f g : HA.tensorCx A B ⟶ C}
    (h : ∀ i j (x : A.X i) (y : B.X j),
      (f.f (i+j)).hom (pureT (K := A) (L := B) rfl x y) =
      (g.f (i+j)).hom (pureT (K := A) (L := B) rfl x y)) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext S fun ⟨⟨i,j⟩,e⟩ => ?_
  change i+j=n at e
  subst n
  exact TensorProduct.ext' (h i j)
variable {U V W' : Frame S}
theorem fcomp {f : X.C ⟶ U.C} {g : X.p ⟶ U.p}
    {f' : U.C ⟶ W.C} {g' : U.p ⟶ W.p} (hf : F (X:=X) (Y:=U) f g)
    (hf' : F (X:=U) (Y:=W) f' g') : F (X:=X) (Y:=W) (f ≫ f') (g ≫ g') := by
  refine ⟨hf.1.trans hf'.1, ?_⟩
  intro i n h k x
  have t := hf.1
  unfold Frame.d at t
  have u : i=n-U.a-U.b := by omega
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    hf.2 i n h u, hf'.2 i n u k]

theorem funiq {f : X.C ⟶ W.C} {g : X.p ⟶ W.p}
    {f' : X.C ⟶ W'.C} {g' : X.p ⟶ W'.p} (e : W=W')
    (hf : F (X:=X) (Y:=W) f g) (hf' : F (X:=X) (Y:=W') f' g') (he : HEq f f') :
    HEq g g' := by
  subst W'
  obtain rfl := eq_of_heq he
  apply heq_of_eq
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext ?_
  refine LinearMap.ext fun x => ?_
  have t := hf.1
  unfold Frame.d at t
  have k : n-X.a-X.b=n-W.a-W.b := by omega
  exact (hf.2 _ n rfl k x).trans (hf'.2 _ n rfl k x).symm
theorem pcomp {f : HA.tensorCx X.C Y.C ⟶ U.C} {g : HA.tensorCx X.p Y.p ⟶ U.p}
    {f' : U.C ⟶ W.C} {g' : U.p ⟶ W.p} (hf : Pairs (X:=X) (Y:=Y) (Z':=U) f g)
    (hf' : F (X:=U) (Y:=W) f' g') : Pairs (X:=X) (Y:=Y) (Z':=W) (f ≫ f') (g ≫ g') := by
  refine ⟨hf.1.trans hf'.1, ?_⟩
  intro i j n m h k l x y
  have t := hf'.1
  unfold Frame.d at t
  have u : i+j=n+m-U.a-U.b := by omega
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    hf.2 i j n m h k u, map_smul, hf'.2 (i+j) (n+m) u l]

theorem compP {f : X.C ⟶ U.C} {g : X.p ⟶ U.p}
    {f' : Y.C ⟶ V.C} {g' : Y.p ⟶ V.p}
    {p : HA.tensorCx U.C V.C ⟶ W.C} {q : HA.tensorCx U.p V.p ⟶ W.p}
    (hf : F (X:=X) (Y:=U) f g) (hf' : F (X:=Y) (Y:=V) f' g')
    (hp : Pairs (X:=U) (Y:=V) (Z':=W) p q) :
    Pairs (X:=X) (Y:=Y) (Z':=W) (HA.tensorMap f f' ≫ p) (HA.tensorMap g g' ≫ q) := by
  refine ⟨by rw [hf.1,hf'.1,hp.1], ?_⟩
  intro i j n m h k l x y
  have t := hf.1
  have t' := hf'.1
  unfold Frame.d at t t'
  have u : i=n-U.a-U.b := by omega
  have v : j=m-V.a-V.b := by omega
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, pure_map,
    hf.2 i n h u, hf'.2 j m k v, hp.2 i j n m u v l, hf.1]

theorem fid (X : Frame S) : F (X:=X) (Y:=X) (𝟙 _) (𝟙 _) := ⟨rfl, by intros; rfl⟩

theorem puniq {f : HA.tensorCx X.C Y.C ⟶ W.C} {g : HA.tensorCx X.p Y.p ⟶ W.p}
    {f' : HA.tensorCx X.C Y.C ⟶ W'.C} {g' : HA.tensorCx X.p Y.p ⟶ W'.p} (e : W=W')
    (hf : Pairs (X:=X) (Y:=Y) (Z':=W) f g) (hf' : Pairs (X:=X) (Y:=Y) (Z':=W') f' g')
    (he : HEq f f') : HEq g g' := by
  subst W'
  obtain rfl := eq_of_heq he
  apply heq_of_eq
  refine pair_ext fun n m x y => ?_
  have t := hf.1
  unfold Frame.d at t
  have k : n-X.a-X.b+(m-Y.a-Y.b)=n+m-W.a-W.b := by omega
  exact (hf.2 _ _ n m rfl rfl k x y).trans (hf'.2 _ _ n m rfl rfl k x y).symm

end Degree
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
