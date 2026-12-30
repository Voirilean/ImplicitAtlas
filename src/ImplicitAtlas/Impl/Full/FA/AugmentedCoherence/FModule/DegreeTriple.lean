import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Frame
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
namespace Degree

variable {S : Type} [CommRing S]

def atMul {K L M : HA.ComplexOf S} (p : HA.tensorCx K L ⟶ M)
    {i j n : ℤ} (e : i+j=n) (x : K.X i) (y : L.X j) :=
  (p.f n).hom (HA.tensorIn K L n i j e (x ⊗ₜ[S] y))

theorem assoc_iff {K L M U V W : HA.ComplexOf S}
    (a : HA.tensorCx K L ⟶ U) (b : HA.tensorCx U M ⟶ W)
    (c : HA.tensorCx L M ⟶ V) (d : HA.tensorCx K V ⟶ W) :
    (assocIso K L M).inv ≫ HA.tensorMap a (𝟙 _) ≫ b = HA.tensorMap (𝟙 _) c ≫ d ↔
    ∀ i j k n (h : i+j+k=n) (h' : i+(j+k)=n) (x : K.X i) (y : L.X j) (z : M.X k),
      atMul b h (atMul a rfl x y) z = atMul d h' x (atMul c rfl y z) := by
  rw [Iso.inv_comp_eq]
  let f := HA.tensorMap a (𝟙 M) ≫ b
  let g := (assocIso K L M).hom ≫ HA.tensorMap (𝟙 K) c ≫ d
  let w := fun i j k n (h : i+j+k=n) (x : K.X i) (y : L.X j) (z : M.X k) =>
    HA.tensorIn (HA.tensorCx K L) M n (i+j) k h
      (HA.tensorIn K L (i+j) i j rfl (x ⊗ₜ[S] y) ⊗ₜ[S] z)
  have hw (i j k n : ℤ) (h : i+j+k=n) (h' : i+(j+k)=n) (x : K.X i) (y : L.X j) (z : M.X k) :
      (f.f n).hom (w i j k n h x y z) = (g.f n).hom (w i j k n h x y z) ↔
        atMul b h (atMul a rfl x y) z = atMul d h' x (atMul c rfl y z) := by
    change (b.f n).hom (HA.tensorMapAux a (𝟙 _) n (w i j k n h x y z)) =
      (d.f n).hom (HA.tensorMapAux (𝟙 _) c n (fwdAux K L M n (w i j k n h x y z))) ↔ _
    unfold w
    rw [HA.tensorMapAux_in, fwdAux_gen _ _ _ n _ i j k (j+k) rfl h rfl h',
      HA.tensorMapAux_in]
    rfl
  constructor
  · intro e i j k n h h' x y z
    apply (hw i j k n h h' x y z).mp
    exact congrArg (fun q => (q.f n).hom (w i j k n h x y z)) (show f=g from e)
  · intro e
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    refine left_induction (A:=K) (B:=L) (C:=M) (P:=fun t => (f.f n).hom t = (g.f n).hom t)
      (by simp only [map_zero]) (fun x y hx hy => by dsimp only at hx hy ⊢; rw [map_add,map_add,hx,hy]) ?_ t
    intro i j k h x y z
    have h' : i+(j+k)=n := by omega
    exact (hw i j k n h h' x y z).mpr (e i j k n h h' x y z)

theorem atMul_smul {K L M : HA.ComplexOf S} (p : HA.tensorCx K L ⟶ M)
    {i j n : ℤ} (e : i+j=n) (x : K.X i) (y : L.X j) (r : S) :
    atMul p e (r • x) y = r • atMul p e x y ∧ atMul p e x (r • y) = r • atMul p e x y := by
  unfold atMul
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, and_self]

variable {X Y Z' U V W W' : Frame S}

theorem evalPairs {f : HA.tensorCx X.C Y.C ⟶ Z'.C} {g : HA.tensorCx X.p Y.p ⟶ Z'.p}
    (hf : Pairs (X:=X) (Y:=Y) (Z':=Z') f g)
    {i j n m p q : ℤ} (h : i=n-X.a-X.b) (k : j=m-Y.a-Y.b) (l : p=q-Z'.a-Z'.b)
    (e : i+j=p) (t : n+m=q) (x : X.C.X i) (y : Y.C.X j) :
    atMul g t (X.up h x) (Y.up k y) = HA.shiftSign S (X.d*j) • Z'.up l (atMul f e x y) := by
  subst e t
  exact hf.2 i j n m h k l x y

theorem ptriple {a : HA.tensorCx X.C Y.C ⟶ U.C} {b : HA.tensorCx U.C Z'.C ⟶ W.C}
    {c : HA.tensorCx Y.C Z'.C ⟶ V.C} {d : HA.tensorCx X.C V.C ⟶ W'.C}
    {a' : HA.tensorCx X.p Y.p ⟶ U.p} {b' : HA.tensorCx U.p Z'.p ⟶ W.p}
    {c' : HA.tensorCx Y.p Z'.p ⟶ V.p} {d' : HA.tensorCx X.p V.p ⟶ W'.p}
    (e : W=W') (ha : Pairs (X:=X) (Y:=Y) (Z':=U) a a')
    (hb : Pairs (X:=U) (Y:=Z') (Z':=W) b b')
    (hc : Pairs (X:=Y) (Y:=Z') (Z':=V) c c') (hd : Pairs (X:=X) (Y:=V) (Z':=W') d d')
    (he : HEq ((assocIso X.C Y.C Z'.C).inv ≫ HA.tensorMap a (𝟙 _) ≫ b)
      (HA.tensorMap (𝟙 _) c ≫ d)) :
    HEq ((assocIso X.p Y.p Z'.p).inv ≫ HA.tensorMap a' (𝟙 _) ≫ b')
      (HA.tensorMap (𝟙 _) c' ≫ d') := by
  subst W'
  have ht := (assoc_iff a b c d).mp (eq_of_heq he)
  apply heq_of_eq
  apply (assoc_iff a' b' c' d').mpr
  intro i j k n h h' x y z
  let l := i-X.a-X.b
  let m := j-Y.a-Y.b
  let p := k-Z'.a-Z'.b
  have q := ha.1
  have s := hb.1
  have t := hc.1
  unfold Frame.d at q s t
  have ij : l+m=i+j-U.a-U.b := by unfold l m; omega
  have jk : m+p=j+k-V.a-V.b := by unfold m p; omega
  have ijk : l+m+p=n-W.a-W.b := by unfold l m p; omega
  have H : l+(m+p)=l+m+p := by omega
  have hxy : atMul a' rfl x y = HA.shiftSign S (X.d*m) •
      U.up ij (atMul a rfl (i:=l) (j:=m) x y) := evalPairs ha rfl rfl ij rfl rfl x y
  have hyz : atMul c' rfl y z = HA.shiftSign S (Y.d*p) •
      V.up jk (atMul c rfl (i:=m) (j:=p) y z) := evalPairs hc rfl rfl jk rfl rfl y z
  rw [hxy, hyz, (atMul_smul _ _ _ _ _).1, (atMul_smul _ _ _ _ _).2]
  have hb' : atMul b' h (U.up ij (atMul a rfl (i:=l) (j:=m) x y)) z =
      HA.shiftSign S (U.d*p) • W.up ijk (atMul b rfl (atMul a rfl (i:=l) (j:=m) x y)
        (j:=p) z) := evalPairs hb ij rfl ijk rfl h _ z
  have hd' : atMul d' h' x (V.up jk (atMul c rfl (i:=m) (j:=p) y z)) =
      HA.shiftSign S (X.d*(m+p)) • W.up ijk (atMul d H x (atMul c rfl (i:=m) (j:=p) y z)) :=
    evalPairs hd rfl jk ijk H h' x _
  rw [hb', hd', ht l m p _ rfl H x y z, smul_smul, smul_smul, ← shift_add, ← shift_add,
    ← ha.1, show X.d*m + (X.d+Y.d)*p=Y.d*p + X.d*(m+p) by ring]

end Degree
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
