import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge.Coeff
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim.Basic

/-! Pardon, end of Definition 4.2.7: the base change comparisons are compatible with the
enlargement maps (4.2.13) and (4.2.14) of a sub-atlas. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Representatives -/

theorem scalarImage_zero' {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    {C : HA.ComplexOf R} {D : HA.ComplexOf T} (e : DR.extendComplex T C ⟶ D) (q : ℤ) :
    scalarImage e q 0 = 0 := by
  change (e.f q).hom (DR.coefficientMap T C q 0) = 0
  rw [map_zero, map_zero]

theorem scalarImage_add' {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    {C : HA.ComplexOf R} {D : HA.ComplexOf T} (e : DR.extendComplex T C ⟶ D) (q : ℤ)
    (x y : C.X q) : scalarImage e q (x + y) = scalarImage e q x + scalarImage e q y := by
  change (e.f q).hom (DR.coefficientMap T C q (x + y)) =
    (e.f q).hom (DR.coefficientMap T C q x) + (e.f q).hom (DR.coefficientMap T C q y)
  rw [map_add, map_add]

/-- A reverse-regraded complex consists of zero and of the representatives. -/
theorem regrade_induction {R : Type} [CommRing R] (m : ℤ)
    (C : ChainComplex (ModuleCat.{0} R) ℕ)
    {P : ∀ i, ((HA.regradeFunctor R m).obj C).X i → Prop} (h0 : ∀ i, P i 0)
    (h : ∀ (p : ℕ) (x : C.X p), P (m - (p : ℤ)) ((HA.regradeIso R m C p).inv.hom x))
    (i : ℤ) (x : ((HA.regradeFunctor R m).obj C).X i) : P i x := by
  by_cases hi : i ≤ m
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = m - (p : ℤ) := ⟨(m - i).toNat, by omega⟩
    have e : (HA.regradeIso R m C p).inv.hom ((HA.regradeIso R m C p).hom.hom x) = x :=
      (HA.regradeIso R m C p).hom_inv_id_apply x
    rw [← e]
    exact h p _
  · have hz : IsZero (((HA.regradeFunctor R m).obj C).X i) :=
      HA.regrade_isZero_of_lt R m i C (by omega)
    have hx : x = 0 := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x
    rw [hx]
    exact h0 i

/-! ## The square of the exterior product -/

section Product
variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]
  {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]
  {Y : Type} [TopologicalSpace Y] (Z : Set Y)
  (s : GA.Gamma (L.restrict S) Finset.univ → C(Y,Y)) (hs : ∀ γ, Set.MapsTo (s γ) Z Z)
  {Y' : Type} [TopologicalSpace Y'] (Z' : Set Y')
  (t : GA.Gamma L Finset.univ → C(Y',Y')) (ht : ∀ γ, Set.MapsTo (t γ) Z' Z')
  (f : C(Y × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y'))
  (hf : Set.MapsTo f (HA.relativeShuffleSet Z
    ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z')
  (heq : ∀ (γ : GA.Gamma L Finset.univ) (y : Y)
      (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
    f (s (Adjoin.oldGroup S L γ) y,
      GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
        (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t γ (f (y,v)))

theorem product_square (m n k : ℤ) (hk : k = m + n)
    (o1 : OrientationCoeff (L.restrict S) Finset.univ R T)
    (o2 : OrientationCoeff L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R T)
    (o3 : OrientationCoeff L Finset.univ R T)
    (φ : DR.extendComplex T ((HA.regradeFunctor R m).obj
          (DeformationProduct.src R L S Z s hs)) ⟶
        (HA.regradeFunctor T m).obj (DeformationProduct.src T L S Z s hs))
    (ψ : DR.extendComplex T ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)) ⟶
        (HA.regradeFunctor T n).obj (DeformationProduct.new T L S))
    (χ : DR.extendComplex T ((HA.regradeFunctor R k).obj
          (DeformationProduct.tgt R L Z' t ht)) ⟶
        (HA.regradeFunctor T k).obj (DeformationProduct.tgt T L Z' t ht))
    (hφ : ∀ (p : ℕ) (x : (DeformationProduct.src R L S Z s hs).X p),
      IsTwistedCoeff Z o1 (fun γ => HA.pairMap R Z Z (s γ) (hs γ))
        (fun γ => HA.pairMap T Z Z (s γ) (hs γ)) p x
        ((HA.regradeIso T m (DeformationProduct.src T L S Z s hs) p).hom.hom
          (scalarImage φ _
            ((HA.regradeIso R m (DeformationProduct.src R L S Z s hs) p).inv.hom x))))
    (hψ : ∀ (p : ℕ) (x : (DeformationProduct.new R L S).X p),
      IsTwistedCoeff ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) o2
        (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (vectorAction T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) p x
        ((HA.regradeIso T n (DeformationProduct.new T L S) p).hom.hom
          (scalarImage ψ _ ((HA.regradeIso R n (DeformationProduct.new R L S) p).inv.hom x))))
    (hχ : ∀ (p : ℕ) (x : (DeformationProduct.tgt R L Z' t ht).X p),
      IsTwistedCoeff Z' o3 (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ))
        (fun γ => HA.pairMap T Z' Z' (t γ) (ht γ)) p x
        ((HA.regradeIso T k (DeformationProduct.tgt T L Z' t ht) p).hom.hom
          (scalarImage χ _
            ((HA.regradeIso R k (DeformationProduct.tgt R L Z' t ht) p).inv.hom x))))
    (i j : ℤ) (x : ((HA.regradeFunctor R m).obj (DeformationProduct.src R L S Z s hs)).X i)
    (z : ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)).X j)
    (a : ℤ) (hij : i + j = a) :
    scalarImage χ a
        (((DeformationProduct.productMap R L S Z s hs Z' t ht f hf heq m n k hk).f a).hom
          (HA.tensorIn ((HA.regradeFunctor R m).obj (DeformationProduct.src R L S Z s hs))
            ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)) a i j hij
            (x ⊗ₜ[R] z))) =
      ((DeformationProduct.productMap T L S Z s hs Z' t ht f hf heq m n k hk).f a).hom
        (HA.tensorIn ((HA.regradeFunctor T m).obj (DeformationProduct.src T L S Z s hs))
          ((HA.regradeFunctor T n).obj (DeformationProduct.new T L S)) a i j hij
          (scalarImage φ i x ⊗ₜ[T] scalarImage ψ j z)) := by
  revert z a hij
  refine regrade_induction m (DeformationProduct.src R L S Z s hs)
    (P := fun i x => ∀ (z : ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)).X j)
      (a : ℤ) (hij : i + j = a), scalarImage χ a
        (((DeformationProduct.productMap R L S Z s hs Z' t ht f hf heq m n k hk).f a).hom
          (HA.tensorIn ((HA.regradeFunctor R m).obj (DeformationProduct.src R L S Z s hs))
            ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)) a i j hij
            (x ⊗ₜ[R] z))) =
      ((DeformationProduct.productMap T L S Z s hs Z' t ht f hf heq m n k hk).f a).hom
        (HA.tensorIn ((HA.regradeFunctor T m).obj (DeformationProduct.src T L S Z s hs))
          ((HA.regradeFunctor T n).obj (DeformationProduct.new T L S)) a i j hij
          (scalarImage φ i x ⊗ₜ[T] scalarImage ψ j z))) ?_ ?_ i x
  · intro i z a hij
    rw [TensorProduct.zero_tmul, map_zero, map_zero, scalarImage_zero', scalarImage_zero',
      TensorProduct.zero_tmul, map_zero, map_zero]
  intro p x0 z
  refine regrade_induction n (DeformationProduct.new R L S)
    (P := fun j z => ∀ (a : ℤ) (hij : m - (p:ℤ) + j = a), scalarImage χ a
        (((DeformationProduct.productMap R L S Z s hs Z' t ht f hf heq m n k hk).f a).hom
          (HA.tensorIn ((HA.regradeFunctor R m).obj (DeformationProduct.src R L S Z s hs))
            ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)) a (m - (p:ℤ)) j hij
            ((HA.regradeIso R m (DeformationProduct.src R L S Z s hs) p).inv.hom x0
              ⊗ₜ[R] z))) =
      ((DeformationProduct.productMap T L S Z s hs Z' t ht f hf heq m n k hk).f a).hom
        (HA.tensorIn ((HA.regradeFunctor T m).obj (DeformationProduct.src T L S Z s hs))
          ((HA.regradeFunctor T n).obj (DeformationProduct.new T L S)) a (m - (p:ℤ)) j hij
          (scalarImage φ (m - (p:ℤ))
              ((HA.regradeIso R m (DeformationProduct.src R L S Z s hs) p).inv.hom x0)
            ⊗ₜ[T] scalarImage ψ j z))) ?_ ?_ j z
  · intro j a hij
    rw [TensorProduct.tmul_zero, map_zero, map_zero, scalarImage_zero', scalarImage_zero',
      TensorProduct.tmul_zero, map_zero, map_zero]
  intro q z0 a hij
  obtain rfl : a = k - ((p+q : ℕ) : ℤ) := by
    push_cast
    omega
  have hinj : ∀ v v' : ((HA.regradeFunctor T k).obj
        (DeformationProduct.tgt T L Z' t ht)).X (k - ((p+q : ℕ) : ℤ)),
      (HA.regradeIso T k (DeformationProduct.tgt T L Z' t ht) (p+q)).hom.hom v =
        (HA.regradeIso T k (DeformationProduct.tgt T L Z' t ht) (p+q)).hom.hom v' → v = v' := by
    intro v v' h
    have e := (HA.regradeIso T k (DeformationProduct.tgt T L Z' t ht) (p+q)).hom_inv_id_apply
    exact (e v).symm.trans ((congrArg _ h).trans (e v'))
  apply hinj
  apply fixedVal_injective T L Finset.univ (HA.singularPair T Z')
    (fun γ => HA.pairMap T Z' Z' (t γ) (ht γ)) (p+q)
  set w := ((DeformationProduct.productMap R L S Z s hs Z' t ht f hf heq m n k hk).f
      (k - ((p+q : ℕ) : ℤ))).hom
    (HA.tensorIn ((HA.regradeFunctor R m).obj (DeformationProduct.src R L S Z s hs))
      ((HA.regradeFunctor R n).obj (DeformationProduct.new R L S)) (k - ((p+q : ℕ) : ℤ))
      (m - (p:ℤ)) (n - (q:ℤ)) hij
      ((HA.regradeIso R m (DeformationProduct.src R L S Z s hs) p).inv.hom x0 ⊗ₜ[R]
        (HA.regradeIso R n (DeformationProduct.new R L S) q).inv.hom z0)) with hw
  have ew : (HA.regradeIso R k (DeformationProduct.tgt R L Z' t ht) (p+q)).inv.hom
      ((HA.regradeIso R k (DeformationProduct.tgt R L Z' t ht) (p+q)).hom.hom w) = w :=
    (HA.regradeIso R k (DeformationProduct.tgt R L Z' t ht) (p+q)).hom_inv_id_apply w
  set x1 := (HA.regradeIso T m (DeformationProduct.src T L S Z s hs) p).hom.hom
    (scalarImage φ _ ((HA.regradeIso R m (DeformationProduct.src R L S Z s hs) p).inv.hom x0))
    with hx1
  have ex : (HA.regradeIso T m (DeformationProduct.src T L S Z s hs) p).inv.hom x1 =
      scalarImage φ _ ((HA.regradeIso R m (DeformationProduct.src R L S Z s hs) p).inv.hom x0) :=
    (HA.regradeIso T m (DeformationProduct.src T L S Z s hs) p).hom_inv_id_apply _
  set z1 := (HA.regradeIso T n (DeformationProduct.new T L S) q).hom.hom
    (scalarImage ψ _ ((HA.regradeIso R n (DeformationProduct.new R L S) q).inv.hom z0)) with hz1
  have ez : (HA.regradeIso T n (DeformationProduct.new T L S) q).inv.hom z1 =
      scalarImage ψ _ ((HA.regradeIso R n (DeformationProduct.new R L S) q).inv.hom z0) :=
    (HA.regradeIso T n (DeformationProduct.new T L S) q).hom_inv_id_apply _
  rw [← ex, ← ez]
  have h1 := hχ (p+q) ((HA.regradeIso R k (DeformationProduct.tgt R L Z' t ht) (p+q)).hom.hom w)
  rw [ew] at h1
  refine h1.trans ?_
  refine (congrArg (tensorCoeff R T (relCoeff R T Z' (p+q)) (relCoeff_smul R T Z' (p+q))
    o3.dual o3.dual_smul) (DeformationProduct.productMap_component R L S Z s hs Z' t ht f hf heq
      m n k hk p q x0 z0)).trans ?_
  refine (tensorCoeff_rawPair R T L S Z Z' f hf o1 o2 o3 (m * (n - (q:ℤ))) p q _ _).trans ?_
  have k1 := hφ p x0
  have k2 := hψ q z0
  unfold IsTwistedCoeff at k1 k2
  refine Eq.trans ?_ (DeformationProduct.productMap_component T L S Z s hs Z' t ht f hf heq
    m n k hk p q x1 z1).symm
  exact congrArg₂ (fun c e => HA.shiftSign T (m * (n - (q:ℤ))) •
    DeformationProduct.rawPair T L S Z Z' f hf p q c e) k1.symm k2.symm

end Product

/-! ## The enlargement squares -/

section Atlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T]
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
  (u : GA.UnitsAt (A.restrict S g).lab R)
  (b : VirtualComparison A R h T) (b' : VirtualComparison (A.restrict S g) R u T)

theorem rel_square (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((partialRel (A.restrict S g) R I J).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    scalarImage (b.rel (GA.upSet S I) (GA.upSet S J) K).hom n
        (((adjoinRel A R S g I J e K).f n).hom
          (HA.tensorIn ((partialRel (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((adjoinRel A T S g I J e K).f n).hom
        (HA.tensorIn ((partialRel (A.restrict S g) T I J).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.rel I J K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)) :=
  product_square R T A.lab S (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (b'.orient Finset.univ) (b.orient (Finset.univ \ GA.upSet S Finset.univ))
    (b.orient Finset.univ)
    (b'.rel I J K).hom (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom
    (b.rel (GA.upSet S I) (GA.upSet S J) K).hom
    (fun p y => b'.rel_formula I J K p y)
    (fun p y => b.obsIso_formula (Finset.univ \ GA.upSet S Finset.univ) p y)
    (fun p y => b.rel_formula (GA.upSet S I) (GA.upSet S J) K p y) i j x z n hij

theorem edge_square (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((boundaryK (A.restrict S g) R I J).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    scalarImage (b.bd (GA.upSet S I) (GA.upSet S J) K).hom n
        (((adjoinEdge A R S g I J e K).f n).hom
          (HA.tensorIn ((boundaryK (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((adjoinEdge A T S g I J e K).f n).hom
        (HA.tensorIn ((boundaryK (A.restrict S g) T I J).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.bd I J K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)) :=
  product_square R T A.lab S (boundarySupport (A.restrict S g) I J K)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J K)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J K)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e K)
    (extendBoundary_equivariant A S g I J e)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (b'.orient Finset.univ) (b.orient (Finset.univ \ GA.upSet S Finset.univ))
    (b.orient Finset.univ)
    (b'.bd I J K).hom (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom
    (b.bd (GA.upSet S I) (GA.upSet S J) K).hom
    (fun p y => b'.bd_formula I J K p y)
    (fun p y => b.obsIso_formula (Finset.univ \ GA.upSet S Finset.univ) p y)
    (fun p y => b.bd_formula (GA.upSet S I) (GA.upSet S J) K p y) i j x z n hij

theorem abs_square (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((partialAbs (A.restrict S g) R I J).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    scalarImage (b.abs (GA.upSet S I) (GA.upSet S J) K).hom n
        (((adjoinAbs A R S g I J e K).f n).hom
          (HA.tensorIn ((partialAbs (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((adjoinAbs A T S g I J e K).f n).hom
        (HA.tensorIn ((partialAbs (A.restrict S g) T I J).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.abs I J K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)) := by
  subst hij
  have key : ∀ (x1 : ((boundaryK (A.restrict S g) R I J).obj K).X (i+1))
      (y1 : ((partialRel (A.restrict S g) R I J).obj K).X i),
      scalarImage (b.abs (GA.upSet S I) (GA.upSet S J) K).hom (i+j)
          (((adjoinAbs A R S g I J e K).f (i+j)).hom
            (HA.tensorIn ((partialAbs (A.restrict S g) R I J).obj K)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (i+j) i j rfl ((x1,y1) ⊗ₜ[R] z))) =
        ((adjoinAbs A T S g I J e K).f (i+j)).hom
          (HA.tensorIn ((partialAbs (A.restrict S g) T I J).obj K)
            (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (i+j) i j rfl
            (scalarImage (b'.abs I J K).hom i (x1,y1) ⊗ₜ[T]
              scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)) := by
    intro x1 y1
    refine (congrArg (scalarImage (b.abs (GA.upSet S I) (GA.upSet S J) K).hom (i+j))
      (adjoinAbs_component A R S g I J e K i j x1 y1 z)).trans ?_
    refine (b.abs_formula (GA.upSet S I) (GA.upSet S J) K (i+j) _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun v => ((adjoinAbs A T S g I J e K).f (i+j)).hom
      (HA.tensorIn ((partialAbs (A.restrict S g) T I J).obj K)
        (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (i+j) i j rfl (v ⊗ₜ[T]
          scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)))
      (b'.abs_formula I J K i x1 y1)).symm
    refine Eq.trans ?_ (adjoinAbs_component A T S g I J e K i j _ _ _).symm
    exact congrArg₂ Prod.mk
      (edge_square A R h T S g u b b' I J e K (i+j+1) (i+1) j (by omega) x1 z)
      (rel_square A R h T S g u b b' I J e K (i+j) i j rfl y1 z)
  exact key x.1 x.2

theorem virtRel_square (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualRel (A.restrict S g) R u).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    scalarImage (b.virtRel K).hom n
        (((extendVirtualRel A R h S g u K).f n).hom
          (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((extendVirtualRel A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualRel (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.virtRel K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)) := by
  refine XPBaseChangeHocolim.flagSum_induction
    (F := relDiagram (A.restrict S g) R u K) (n := i)
    (P := fun x => scalarImage (b.virtRel K).hom n
        (((extendVirtualRel A R h S g u K).f n).hom
          (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((extendVirtualRel A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualRel (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.virtRel K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z))) x ?_ ?_ ?_
  · dsimp only
    rw [TensorProduct.zero_tmul, map_zero, map_zero, scalarImage_zero', scalarImage_zero',
      TensorProduct.zero_tmul, map_zero, map_zero]
  · intro a c ha hc
    dsimp only at ha hc ⊢
    rw [TensorProduct.add_tmul, map_add, map_add, scalarImage_add', scalarImage_add',
      TensorProduct.add_tmul, map_add, map_add, ha, hc]
  · intro p σ w
    refine (congrArg (scalarImage (b.virtRel K).hom n)
      (extendVirtualRel_flag A R h S g u K n i j hij p σ w z)).trans ?_
    refine (b.virtRel_formula K n p (extendFlag S σ) _).trans ?_
    refine Eq.trans ?_ (congrArg (fun v => ((extendVirtualRel A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualRel (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij (v ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)))
      (b'.virtRel_formula K i p σ w)).symm
    refine Eq.trans ?_ (extendVirtualRel_flag A T (unitsAt_map R T A.lab h) S g
      (unitsAt_map R T (A.restrict S g).lab u) K n i j hij p σ _ _).symm
    exact congrArg (fun v => HA.flagSumIn (relDiagram A T (unitsAt_map R T A.lab h) K) p n
        (HA.flagIn (relDiagram A T (unitsAt_map R T A.lab h) K) p (n + (p : ℤ))
          (extendFlag S σ) v))
      (rel_square A R h T S g u b b' (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) K
        (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) w z)

theorem virtAbs_square (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualAbs (A.restrict S g) R u).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    scalarImage (b.virtAbs K).hom n
        (((extendVirtualAbs A R h S g u K).f n).hom
          (HA.tensorIn ((virtualAbs (A.restrict S g) R u).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((extendVirtualAbs A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualAbs (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.virtAbs K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)) := by
  refine XPBaseChangeHocolim.flagSum_induction
    (F := absDiagram (A.restrict S g) R u K) (n := i)
    (P := fun x => scalarImage (b.virtAbs K).hom n
        (((extendVirtualAbs A R h S g u K).f n).hom
          (HA.tensorIn ((virtualAbs (A.restrict S g) R u).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((extendVirtualAbs A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualAbs (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.virtAbs K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z))) x ?_ ?_ ?_
  · dsimp only
    rw [TensorProduct.zero_tmul, map_zero, map_zero, scalarImage_zero', scalarImage_zero',
      TensorProduct.zero_tmul, map_zero, map_zero]
  · intro a c ha hc
    dsimp only at ha hc ⊢
    rw [TensorProduct.add_tmul, map_add, map_add, scalarImage_add', scalarImage_add',
      TensorProduct.add_tmul, map_add, map_add, ha, hc]
  · intro p σ w
    refine (congrArg (scalarImage (b.virtAbs K).hom n)
      (extendVirtualAbs_flag A R h S g u K n i j hij p σ w z)).trans ?_
    refine (b.virtAbs_formula K n p (extendFlag S σ) _).trans ?_
    refine Eq.trans ?_ (congrArg (fun v => ((extendVirtualAbs A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualAbs (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij (v ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z)))
      (b'.virtAbs_formula K i p σ w)).symm
    refine Eq.trans ?_ (extendVirtualAbs_flag A T (unitsAt_map R T A.lab h) S g
      (unitsAt_map R T (A.restrict S g).lab u) K n i j hij p σ _ _).symm
    exact congrArg (fun v => HA.flagSumIn (absDiagram A T (unitsAt_map R T A.lab h) K) p n
        (HA.flagIn (absDiagram A T (unitsAt_map R T A.lab h) K) p (n + (p : ℤ))
          (extendFlag S σ) v))
      (abs_square A R h T S g u b b' (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) K
        (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) w z)

/-- Any comparison of the sub-atlas is compatible with any comparison of the atlas. -/
theorem compatible : VirtualEnlargementCompatible A R h T S g u b b' where
  rel I J e K n i j hij x z := rel_square A R h T S g u b b' I J e K n i j hij x z
  abs I J e K n i j hij x z := abs_square A R h T S g u b b' I J e K n i j hij x z
  virtRel K n i j hij x z := virtRel_square A R h T S g u b b' K n i j hij x z
  virtAbs K n i j hij x z := virtAbs_square A R h T S g u b b' K n i j hij x z

end Atlas

/-- Base change commutes with the enlargement of a sub-atlas. -/
theorem proved : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T]
    (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (u : GA.UnitsAt (A.restrict S g).lab R) (b : VirtualComparison A R h T),
    ∃ b' : VirtualComparison (A.restrict S g) R u T,
      VirtualEnlargementCompatible A R h T S g u b b' := by
  intro X _ _ _ ι _ _ d A R _ h T _ _ S _ g u b
  obtain ⟨p⟩ := Partial.proved (A.restrict S g) R u T
  obtain ⟨b', _⟩ := Hocolim.proved (A.restrict S g) R u T p
  exact ⟨b', compatible A R h T S g u b b'⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge
end
