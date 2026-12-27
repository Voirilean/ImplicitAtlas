import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Adjoin.Generic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Geometry

/-!
The product with the new obstruction coordinates on the singular chains of the slices.  At a
point of `X` off the atlas boundary both slice supports are finite, and the product with a
generator of the top local homology of the new coordinates is bijective on the relative
homology of the manifold dimension: at each support point it is a point cross product.
-/

open CategoryTheory TopologicalSpace Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.AdjoinAux

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Naturality of the relative cross product -/

section Cross
variable (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)

theorem relativeCross_natural {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {A : Set X} {B : Set Y} {A' : Set X'}
    {B' : Set Y'} (f : C(X, X')) (g : C(Y, Y')) (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B')
    (hfg : Set.MapsTo (ContinuousMap.prodMap f g) (HA.relativeShuffleSet A B)
      (HA.relativeShuffleSet A' B'))
    (p q : ℕ) (a : (HA.singularPair R A).homology p) (b : (HA.singularPair R B).homology q) :
    (HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (ContinuousMap.prodMap f g) hfg) (p+q)).hom
        (HA.LocalProduct.relativeCross R A B p q l a b) =
      HA.LocalProduct.relativeCross R A' B' p q l
        ((HomologicalComplex.homologyMap (HA.pairMap R A A' f hf) p).hom a)
        ((HomologicalComplex.homologyMap (HA.pairMap R B B' g hg) q).hom b) := by
  obtain ⟨a0, rfl⟩ := HA.LocalProduct.class_surjective (HA.singularPair R A) p a
  obtain ⟨b0, rfl⟩ := HA.LocalProduct.class_surjective (HA.singularPair R B) q b
  let φ := HA.pairMap R A A' f hf
  let ψ := HA.pairMap R B B' g hg
  let Φ := HA.pairMap R (HA.relativeShuffleSet A B) (HA.relativeShuffleSet A' B')
    (ContinuousMap.prodMap f g) hfg
  let a1 := (HomologicalComplex.cyclesMap φ p).hom a0
  let b1 := (HomologicalComplex.cyclesMap ψ q).hom b0
  have ha : (HomologicalComplex.homologyMap φ p).hom
      (((HA.singularPair R A).homologyπ p).hom a0) =
      ((HA.singularPair R A').homologyπ p).hom a1 := π_map R φ p a0
  have hb : (HomologicalComplex.homologyMap ψ q).hom
      (((HA.singularPair R B).homologyπ q).hom b0) =
      ((HA.singularPair R B').homologyπ q).hom b1 := π_map R ψ q b0
  have hs : (HomologicalComplex.cyclesMap Φ (p+q)).hom
      (HA.LocalProduct.shuffleCycle R A B p q l a0 b0) =
      HA.LocalProduct.shuffleCycle R A' B' p q l a1 b1 := by
    apply i_inj R
    refine (i_map R Φ (p+q) _).trans ?_
    rw [HA.LocalProduct.shuffleCycle_rep]
    refine (ImplicitAtlas.Full.VA.adjoin_pairMap_shuffle R A B A' B' f g hf hg p q _ _).trans ?_
    refine Eq.trans ?_ (HA.LocalProduct.shuffleCycle_rep R A' B' p q l a1 b1).symm
    have ia : ((HA.singularPair R A').iCycles p).hom a1 =
        (φ.f p).hom (((HA.singularPair R A).iCycles p).hom a0) := i_map R φ p a0
    have ib : ((HA.singularPair R B').iCycles q).hom b1 =
        (ψ.f q).hom (((HA.singularPair R B).iCycles q).hom b0) := i_map R ψ q b0
    rw [ia, ib]
    rfl
  change (HomologicalComplex.homologyMap Φ (p+q)).hom _ =
    HA.LocalProduct.relativeCross R A' B' p q l
      ((HomologicalComplex.homologyMap φ p).hom _) ((HomologicalComplex.homologyMap ψ q).hom _)
  rw [ha, hb, HA.LocalProduct.relativeCross_rep, HA.LocalProduct.relativeCross_rep, ← hs]
  exact π_map R Φ (p+q) _

end Cross

/-! ## The slices -/

section Geometry
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I : Finset ↥S)

/-- The old normal coordinates of a normal vector of the enlarged slice. -/
def unglueOld (w : GA.E A.lab (Finset.univ \ GA.upSet S I)) :
    GA.E (A.lab.restrict S) (Finset.univ \ I) := fun a =>
  w ⟨a.val.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun k => by
    obtain ⟨_, hh⟩ := GA.mem_upSet.1 k
    exact (Finset.mem_sdiff.1 a.2).2 hh⟩⟩

/-- The new obstruction coordinates of a normal vector of the enlarged slice. -/
def unglueNew (w : GA.E A.lab (Finset.univ \ GA.upSet S I)) :
    GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) := fun b =>
  w ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun k =>
    (Finset.mem_sdiff.1 b.2).2 (GA.upSet_subset (Finset.subset_univ I) k)⟩⟩

/-- The map of slices underlying the product is a homeomorphism. -/
def joinHomeo : (SliceSpace (A.restrict S g) I ×
    GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ≃ₜ
      SliceSpace A (GA.upSet S I) where
  toFun := joinMap A S g I
  invFun m := ((m.1, unglueOld A S I m.2), unglueNew A S I m.2)
  left_inv := by
    rintro ⟨⟨y, v⟩, ν⟩
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext a
      show glue A S I v ν ⟨a.val.val, _⟩ = v a
      unfold glue
      rw [dif_pos a.val.property]
    · funext b
      show glue A S I v ν ⟨b.val, _⟩ = ν b
      unfold glue
      rw [dif_neg]
      intro h
      exact (Finset.mem_sdiff.1 b.2).2 (GA.mem_upSet.2 ⟨h, Finset.mem_univ _⟩)
  right_inv := by
    rintro ⟨y, w⟩
    refine Prod.ext rfl ?_
    funext a
    show glue A S I (unglueOld A S I w) (unglueNew A S I w) a = w a
    unfold glue
    split_ifs <;> rfl
  continuous_toFun := (joinMap A S g I).continuous
  continuous_invFun := by
    refine Continuous.prod_mk (Continuous.prod_mk continuous_fst (continuous_pi fun a => ?_))
      (continuous_pi fun b => ?_)
    · exact (continuous_apply _).comp continuous_snd
    · exact (continuous_apply _).comp continuous_snd

theorem join_mem (K : KSet X) (m : SliceSpace (A.restrict S g) I)
    (ν : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    joinMap A S g I (m, ν) ∈ sliceSupport A (GA.upSet S I) K ↔
      m ∈ sliceSupport (A.restrict S g) I K ∧ ν = 0 := by
  show sliceMap A (GA.upSet S I) (joinMap A S g I (m, ν)) ∈
      supp A (GA.upSet S I) (GA.upSet S I) K ↔
    sliceMap (A.restrict S g) I m ∈ supp (A.restrict S g) I I K ∧ ν = 0
  rw [compat]
  exact extendDeformation_supp A S g I I (Finset.Subset.refl I) _ ν K

end Geometry

section Support
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {κ : Type} [DecidableEq κ] [Fintype κ] {d : ℤ} (B : GA.Atlas X κ d) (J : Finset κ)

theorem finite_sliceSupport (x : X) :
    (sliceSupport B J ⟨{x}, isCompact_singleton⟩).Finite := by
  have hfib := PartialPurity.finite_fibre B J x
  refine ((hfib.preimage (f := fun y : B.Regular J => y.val)
    Subtype.val_injective.injOn).image (fun y => ((y, 0) : SliceSpace B J))).subset ?_
  rintro ⟨y, v⟩ h
  obtain ⟨h0, x', hx', hf⟩ := h
  obtain rfl : x' = x := hx'
  refine ⟨y, hf, Prod.ext rfl ?_⟩
  funext a
  have k := congrFun h0 ⟨a.val, Finset.mem_univ _⟩
  have ha := (Finset.mem_sdiff.1 a.2).2
  change sliceVec B J y v ⟨a.val, Finset.mem_univ _⟩ = 0 at k
  unfold sliceVec at k
  rw [dif_neg ha] at k
  exact k.symm

theorem support_not_bd (x : X) (hx : x ∉ B.boundary) (p : SliceSpace B J)
    (hp : p ∈ sliceSupport B J ⟨{x}, isCompact_singleton⟩) : p.1.val ∉ B.charts.bd J := by
  obtain ⟨_, x', hx', hf⟩ := hp
  obtain rfl : x' = x := hx'
  exact fun h => hx ((B.compatible.2.2.2.2.2.2 ∅ J _ _ hf).1 h)

theorem slice_chart (p : SliceSpace B J) (hp : p.1.val ∉ B.charts.bd J) (N : ℕ)
    (hN : GA.regDim B J + GA.dimE B.lab (Finset.univ \ J) = N) :
    ∃ e : PartialHomeomorph (SliceSpace B J) (EuclideanSpace ℝ (Fin N)), p ∈ e.source := by
  obtain ⟨e1, he1⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart B J p.1 hp
  have h2 : Module.finrank ℝ (GA.E B.lab (Finset.univ \ J)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (GA.dimE B.lab (Finset.univ \ J)))) := by
    rw [finrank_obstruction, finrank_euclideanSpace_fin]
  let e2 := (ContinuousLinearEquiv.ofFinrankEq h2).toHomeomorph
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (GA.regDim B J)) ×
        EuclideanSpace ℝ (Fin (GA.dimE B.lab (Finset.univ \ J)))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hN]
  let e3 := (ContinuousLinearEquiv.ofFinrankEq h3).toHomeomorph
  refine ⟨(e1.prod e2.toPartialHomeomorph).trans e3.toPartialHomeomorph, ?_⟩
  rw [PartialHomeomorph.trans_source]
  exact ⟨⟨he1, Set.mem_univ _⟩, Set.mem_univ _⟩

end Support

/-! ## The product on relative homology -/

section Raw
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I : Finset ↥S)
  (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)

theorem raw_bij (x : X) (hxb : x ∉ (A.restrict S g).boundary) (N m : ℕ)
    (hN : GA.regDim (A.restrict S g) I +
      GA.dimE (A.restrict S g).lab (Finset.univ \ I) = N)
    (hm : GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) = m)
    (b0 : HA.pointH R (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m)
    (hb0 : Function.Bijective fun r : R => r • b0) :
    Function.Bijective fun h : (HA.singularPair R
        (sliceSupport (A.restrict S g) I ⟨{x}, isCompact_singleton⟩)ᶜ).homology N =>
      (HomologicalComplex.homologyMap (HA.pairMap R _ _ (joinMap A S g I)
          (join_mapsTo A S g I ⟨{x}, isCompact_singleton⟩)) (N + m)).hom
        (HA.LocalProduct.relativeCross R
          (sliceSupport (A.restrict S g) I ⟨{x}, isCompact_singleton⟩)ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          N m l h b0) := by
  let K : KSet X := ⟨{x}, isCompact_singleton⟩
  let F := sliceSupport (A.restrict S g) I K
  let F' := sliceSupport A (GA.upSet S I) K
  let M := SliceSpace (A.restrict S g) I
  let Ec := GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
  let Ψ : (HA.singularPair R Fᶜ).homology N →ₗ[R] (HA.singularPair R F'ᶜ).homology (N + m) :=
    (HomologicalComplex.homologyMap (HA.pairMap R _ _ (joinMap A S g I)
      (join_mapsTo A S g I K)) (N + m)).hom ∘ₗ
      (HA.LocalProduct.relativeCross R Fᶜ ({0}ᶜ : Set Ec) N m l).flip b0
  show Function.Bijective Ψ
  let q : M → SliceSpace A (GA.upSet S I) := fun p => joinMap A S g I (p, 0)
  have hqF : ∀ p ∈ F, q p ∈ F' := fun p hp => (join_mem A S g I K p 0).2 ⟨hp, rfl⟩
  have hF'q : ∀ r ∈ F', ∃ p ∈ F, q p = r := by
    intro r hr
    have e : joinMap A S g I ((joinHomeo A S g I).symm r) = r :=
      (joinHomeo A S g I).apply_symm_apply r
    obtain ⟨⟨p, ν⟩, hw⟩ : ∃ w, (joinHomeo A S g I).symm r = w := ⟨_, rfl⟩
    rw [hw] at e
    rw [← e] at hr
    obtain ⟨h1, h2⟩ := (join_mem A S g I K p ν).1 hr
    refine ⟨p, h1, ?_⟩
    rw [h2] at e
    exact e
  have hFfin : F.Finite := finite_sliceSupport (A.restrict S g) I x
  have hF'fin : F'.Finite := (hFfin.image q).subset fun r hr => by
    obtain ⟨p, hp, e⟩ := hF'q r hr
    exact ⟨p, hp, e⟩
  have hmm : ∀ p : M, Set.MapsTo (joinMap A S g I) {(p, (0 : Ec))}ᶜ {q p}ᶜ :=
    fun p w hw e => hw ((joinHomeo A S g I).injective e)
  let L : ∀ p : M, HA.pointH R p N →ₗ[R] HA.pointH R (q p) (N + m) := fun p =>
    HA.pointMap R (p, (0 : Ec)) (q p) (N + m) (joinMap A S g I) (hmm p) ∘ₗ
      HA.pointCross R l p (0 : Ec) N m ∘ₗ
        (TensorProduct.mk R (HA.pointH R p N) (HA.pointH R (0 : Ec) m)).flip b0
  have hLbij : ∀ p ∈ F, Function.Bijective (L p) := by
    intro p hp
    obtain ⟨e1, he1⟩ := slice_chart (A.restrict S g) I p
      (support_not_bd (A.restrict S g) I x hxb p hp) N hN
    have h2 : Module.finrank ℝ Ec = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      rw [finrank_obstruction, finrank_euclideanSpace_fin, hm]
    have cross : Function.Bijective (HA.pointCross R l p (0 : Ec) N m) :=
      HA.Impl.LocalCross.pointCrossLocalIso R l p (0 : Ec) N m e1
        (ContinuousLinearEquiv.ofFinrankEq h2).toHomeomorph.toPartialHomeomorph he1
        (Set.mem_univ _)
    have tens : Function.Bijective
        ((TensorProduct.mk R (HA.pointH R p N) (HA.pointH R (0 : Ec) m)).flip b0) := by
      have e : ⇑((TensorProduct.mk R (HA.pointH R p N) (HA.pointH R (0 : Ec) m)).flip b0) =
          ⇑((TensorProduct.rid R (HA.pointH R p N)).symm.trans
            (TensorProduct.congr (LinearEquiv.refl R _)
              (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ b0) hb0))) := by
        funext v
        simp
      rw [e]
      exact LinearEquiv.bijective _
    exact (HA.Impl.LocalCross.pointMap_bijective R (joinMap A S g I)
      (joinHomeo A S g I).isOpenEmbedding (p, (0 : Ec)) (q p) rfl (N + m) (hmm p)).comp
      (cross.comp tens)
  have key : ∀ p (hp : p ∈ F) (h : (HA.singularPair R Fᶜ).homology N),
      res (R := R) F' (N + m) (q p) (hqF p hp) (Ψ h) = L p (res (R := R) F N p hp h) := by
    intro p hp h
    have h1 : Set.MapsTo (ContinuousMap.id M) Fᶜ ({p}ᶜ : Set M) := res_mapsTo F p hp
    have h2 : Set.MapsTo (ContinuousMap.id Ec) ({0}ᶜ : Set Ec) {0}ᶜ := fun _ h => h
    have nat := relativeCross_natural R l (ContinuousMap.id M) (ContinuousMap.id Ec) h1 h2
      (HA.relativeShuffleSet_mapsTo _ _ h1 h2) N m h b0
    have hb : (HomologicalComplex.homologyMap
        (HA.pairMap R ({0}ᶜ : Set Ec) {0}ᶜ (ContinuousMap.id Ec) h2) m).hom b0 = b0 := by
      rw [HA.pairMap_id R ({0}ᶜ : Set Ec) h2, HomologicalComplex.homologyMap_id]
      rfl
    rw [hb] at nat
    have hj : Set.MapsTo (joinMap A S g I)
        (HA.relativeShuffleSet ({p}ᶜ : Set M) ({0}ᶜ : Set Ec)) {q p}ᶜ := by
      rw [HA.pointShuffleSet]
      exact hmm p
    have ecross : HA.pointCross R l p (0 : Ec) N m (res (R := R) F N p hp h ⊗ₜ[R] b0) =
        HA.relCast R (congrArg (fun T => (HA.singularPair R T).homology (N + m))
            (HA.pointShuffleSet p (0 : Ec)))
          (HA.LocalProduct.relativeCross R ({p}ᶜ : Set M) ({0}ᶜ : Set Ec) N m l
            (res (R := R) F N p hp h) b0) := rfl
    have rhs : L p (res (R := R) F N p hp h) =
        (HomologicalComplex.homologyMap (HA.pairMap R _ _ (joinMap A S g I) hj) (N + m)).hom
          (HA.LocalProduct.relativeCross R ({p}ᶜ : Set M) ({0}ᶜ : Set Ec) N m l
            (res (R := R) F N p hp h) b0) := by
      change HA.pointMap R (p, (0 : Ec)) (q p) (N + m) (joinMap A S g I) (hmm p)
        (HA.pointCross R l p (0 : Ec) N m (res (R := R) F N p hp h ⊗ₜ[R] b0)) = _
      rw [ecross]
      exact HA.Impl.LocalCross.homologyMap_cast R (HA.pointShuffleSet p (0 : Ec)) rfl
        (joinMap A S g I) hj (hmm p) (N + m) _
    rw [rhs]
    change (HomologicalComplex.homologyMap (HA.pairMap R F'ᶜ ({q p}ᶜ : Set _)
          (ContinuousMap.id _) (res_mapsTo F' (q p) (hqF p hp))) (N + m)).hom
        ((HomologicalComplex.homologyMap (HA.pairMap R _ _ (joinMap A S g I)
          (join_mapsTo A S g I K)) (N + m)).hom
          (HA.LocalProduct.relativeCross R Fᶜ ({0}ᶜ : Set Ec) N m l h b0)) =
      (HomologicalComplex.homologyMap (HA.pairMap R _ _ (joinMap A S g I) hj) (N + m)).hom
        (HA.LocalProduct.relativeCross R ({p}ᶜ : Set M) ({0}ᶜ : Set Ec) N m l
          ((HomologicalComplex.homologyMap (HA.pairMap R Fᶜ ({p}ᶜ : Set M)
            (ContinuousMap.id M) h1) N).hom h) b0)
    rw [← nat, hm_comp, hm_comp]
    exact hm_congr (fun _ => rfl) _ _ _ _
  refine ⟨(injective_iff_map_eq_zero Ψ).2 fun h hh => ?_, fun t => ?_⟩
  · refine (res_bijective (R := R) F hFfin N).1 h fun p hp => ?_
    apply (hLbij p hp).1
    rw [map_zero, ← key p hp h, hh, map_zero]
  · classical
    let y : ∀ p : M, HA.pointH R p N := fun p =>
      if hp : p ∈ F then
        (LinearEquiv.ofBijective (L p) (hLbij p hp)).symm
          (res (R := R) F' (N + m) (q p) (hqF p hp) t)
      else 0
    obtain ⟨h, hh⟩ := (res_bijective (R := R) F hFfin N).2 y
    refine ⟨h, ?_⟩
    rw [← sub_eq_zero]
    refine (res_bijective (R := R) F' hF'fin (N + m)).1 _ fun r hr => ?_
    obtain ⟨p, hp, rfl⟩ := hF'q r hr
    rw [map_sub, sub_eq_zero, key p hp h, hh p hp]
    simp only [y, dif_pos hp]
    exact (LinearEquiv.ofBijective (L p) (hLbij p hp)).apply_symm_apply _

end Raw

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.AdjoinAux
end
