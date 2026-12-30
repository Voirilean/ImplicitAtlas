import ImplicitAtlas.Impl.Full.EQ.MFAtlasTerm.Main
import ImplicitAtlas.Impl.Full.EQ.MFAugHorizontal.Main
import ImplicitAtlas.Impl.Full.EQ.MFSquareZero.Main
import ImplicitAtlas.Specs.Full.VA.WeightedIntervals

/-!
# Interval transfers on relative and boundary MF chains

Pardon (4.2.1), (4.2.4)–(4.2.5), (4.2.8)–(4.2.10) and §8.7.3.
The two diagrams use the same order on simplex factors and the same
right-endpoint weight. The boundary complex is taken before forming a cone.
-/

open CategoryTheory
open scoped TensorProduct Classical

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFAtlasAssembly
open MFChainOps

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1200000

/-! The generator calculations follow the private lemmas of MFAtlasTerm.Main. -/
section InducedLaws

variable {I A X V W : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace W]
  {Y : MFSet I} {T : Set X} {U : Set V} {S : Set W} {R : Type} [CommRing R]

private def postGen (f : C(X, V)) (g : AugmentedGen Y A X) : AugmentedGen Y A V :=
  ⟨g.i, g.k, fun x => f (g.f x), f.continuous.comp g.cont⟩

private theorem post_augGen (f : C(X, V)) (n : ℕ) (g : AugmentedGen Y A X)
    (x : AugmentedOr Y A X g) :
    mfPostcompose Y A f n (augGen n g x) = augGen n (postGen f g) x := by
  by_cases hg : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree hg, augGen_of_degree (g := postGen f g) hg]
    unfold mfPostcompose
    rw [DirectSum.toModule_lof]
    rfl
  · rw [augGen_of_ne hg, augGen_of_ne (g := postGen f g) hg, map_zero]

private theorem post_id (Y : MFSet I) (A X : Type) [TopologicalSpace X] (n : ℕ) :
    mfPostcompose Y A (ContinuousMap.id X) n = LinearMap.id := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [post_augGen]
  rfl

private theorem post_comp (Y : MFSet I) (A : Type) (f : C(X, V)) (p : C(V, W)) (n : ℕ) :
    mfPostcompose Y A (p.comp f) n =
      (mfPostcompose Y A p n).comp (mfPostcompose Y A f n) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, post_augGen, post_augGen, post_augGen]
  rfl

private theorem induced_id (M : MFPairModel Y A T R) :
    M.Induced M (ContinuousMap.id X) (𝟙 M.C) := by
  intro n r x
  change M.rep n ((M.rep n).symm _) = _
  rw [LinearEquiv.apply_symm_apply, post_id]
  rfl

private theorem induced_comp (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (P : MFPairModel Y A S R) {f : C(X, V)} {p : C(V, W)} {g : M.C ⟶ N.C} {q : N.C ⟶ P.C}
    (hg : M.Induced N f g) (hq : N.Induced P p q) :
    M.Induced P (p.comp f) (g ≫ q) := by
  intro n r x
  have h : (g.f n).hom ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ x)) =
      (N.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A U n).mkQ (mfPostcompose Y A f n x)) := by
    apply (N.rep n).injective
    rw [LinearEquiv.apply_symm_apply, hg n r x]
  change P.rep n ((q.f n).hom ((g.f n).hom _)) = _
  rw [h, hq n, post_comp, LinearMap.comp_apply]

/-- Equality of the space maps suffices to compare two already constructed lifts.
This avoids having to choose new lifts for every composite. -/
private theorem induced_ext {M : MFPairModel Y A T R} {N : MFPairModel Y A U R}
    {f p : C(X, V)} {g q : M.C ⟶ N.C}
    (hg : M.Induced N f g) (hq : M.Induced N p q) (he : ∀ x, f x = p x) : g = q := by
  cases ContinuousMap.ext he
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (M.rep n).symm.surjective y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul r w =>
    obtain ⟨x, rfl⟩ := (mfPairSupported Y A T n).mkQ_surjective w
    exact (N.rep n).injective ((hg n r x).trans (hq n r x).symm)
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]

end InducedLaws

section Transfers

variable {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {Y : MFSet I} {Jdx R : Type} [CommRing R]
  [o : LinearOrder Jdx]
  (t : ∀ U V, MFAtlasTerm A Y Jdx R U V)
  (ht : ∀ U V, (t U V).rel.horiz.indexOrder = o ∧ (t U V).bd.horiz.indexOrder = o)
  {U V U' V' : Finset ι} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V)

include ht in
private theorem rel_lift :
    ∃! f : (t U V).rel.C ⟶ (t U' V').rel.C,
      (t U V).rel.Induced (t U' V').rel (VA.deformMap A U V a b c) f :=
  MFPair.existsUnique_induced _ _ ((ht U V).1.trans (ht U' V').1.symm) _
    (fun p hp hx => hp ((VA.deformMap_mem_supp_iff A U V a b c (VA.fullSupport X) p).mp hx))

include ht in
private theorem bd_lift :
    ∃! f : (t U V).bd.C ⟶ (t U' V').bd.C,
      (t U V).bd.Induced (t U' V').bd (VA.boundaryDeformMap A U V a b c) f :=
  MFPair.existsUnique_induced _ _ ((ht U V).2.trans (ht U' V').2.symm) _
    (fun p hp hx => hp ((VA.deformMap_mem_supp_iff A U V a b c (VA.fullSupport X) p.val).mp hx))

private def raw : (t U V).rel.C ⟶ (t U' V').rel.C :=
  (rel_lift t ht a b c).exists.choose

private def bd : (t U V).bd.C ⟶ (t U' V').bd.C :=
  (bd_lift t ht a b c).exists.choose

private theorem raw_eq :
    (t U V).rel.Induced (t U' V').rel (VA.deformMap A U V a b c) (raw t ht a b c) :=
  (rel_lift t ht a b c).exists.choose_spec

private theorem bd_eq :
    (t U V).bd.Induced (t U' V').bd (VA.boundaryDeformMap A U V a b c) (bd t ht a b c) :=
  (bd_lift t ht a b c).exists.choose_spec

private theorem raw_comm (g : GA.Gamma A.lab Finset.univ) :
    (t U V).act g ≫ raw t ht a b c = raw t ht a b c ≫ (t U' V').act g :=
  induced_ext (induced_comp _ _ _ ((t U V).act_eq g) (raw_eq t ht a b c))
    (induced_comp _ _ _ (raw_eq t ht a b c) ((t U' V').act_eq g))
    (VA.deformMap_equivariant A U V a b c g)

private theorem bd_comm (g : GA.Gamma A.lab Finset.univ) :
    (t U V).bdAct g ≫ bd t ht a b c = bd t ht a b c ≫ (t U' V').bdAct g :=
  induced_ext (induced_comp _ _ _ ((t U V).bdAct_eq g) (bd_eq t ht a b c))
    (induced_comp _ _ _ (bd_eq t ht a b c) ((t U' V').bdAct_eq g))
    (fun x => Subtype.ext (VA.deformMap_equivariant A U V a b c g x.val))

private theorem incl_square :
    bd t ht a b c ≫ (t U' V').incl = (t U V).incl ≫ raw t ht a b c :=
  induced_ext (induced_comp _ _ _ (bd_eq t ht a b c) (t U' V').incl_eq)
    (induced_comp _ _ _ (t U V).incl_eq (raw_eq t ht a b c)) (fun _ => rfl)

/-! Lift identity and composition through the twisted fixed chains and regrading. -/

private def relDiagram : HA.Diagram R (Finset ι) where
  obj U V _ := (t U V).relCx
  map {U V U' V'} _ b a c :=
    (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
      (VA.fixedMap R A.lab Finset.univ _ (t U V).act _ (t U' V').act
        (raw t ht a b c) (raw_comm t ht a b c))
  map_id {U V} h := by
    refine Eq.trans ?_ ((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map_id
      (VA.fixedChains R A.lab Finset.univ _ (t U V).act))
    apply congrArg
    refine Eq.trans ?_ (VA.fixedMap_id R A.lab Finset.univ _ (t U V).act)
    apply VA.RelativePartial.fixedCongr
    exact induced_ext (raw_eq t ht (Finset.Subset.refl U) h (Finset.Subset.refl V))
      (induced_id _) (DFunLike.congr_fun (VA.deformMap_id A U V h))
  map_comp {U V U' V' U'' V''} _ b b' a c a' c' := by
    rw [← Functor.map_comp, VA.fixedMap_comp]
    apply congrArg
    apply VA.RelativePartial.fixedCongr
    exact induced_ext
      (induced_comp _ _ _ (raw_eq t ht a b c) (raw_eq t ht a' b' c'))
      (raw_eq t ht (a.trans a') b' (c'.trans c))
      (VA.deformMap_comp A U V a b c a' b' c')

private def bdDiagram : HA.Diagram R (Finset ι) where
  obj U V _ := (t U V).bdCx
  map {U V U' V'} _ b a c :=
    (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
      (VA.fixedMap R A.lab Finset.univ _ (t U V).bdAct _ (t U' V').bdAct
        (bd t ht a b c) (bd_comm t ht a b c))
  map_id {U V} h := by
    refine Eq.trans ?_ ((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map_id
      (VA.fixedChains R A.lab Finset.univ _ (t U V).bdAct))
    apply congrArg
    refine Eq.trans ?_ (VA.fixedMap_id R A.lab Finset.univ _ (t U V).bdAct)
    apply VA.RelativePartial.fixedCongr
    exact induced_ext (bd_eq t ht (Finset.Subset.refl U) h (Finset.Subset.refl V))
      (induced_id _) (fun x => Subtype.ext (DFunLike.congr_fun (VA.deformMap_id A U V h) x.val))
  map_comp {U V U' V' U'' V''} _ b b' a c a' c' := by
    rw [← Functor.map_comp, VA.fixedMap_comp]
    apply congrArg
    apply VA.RelativePartial.fixedCongr
    exact induced_ext
      (induced_comp _ _ _ (bd_eq t ht a b c) (bd_eq t ht a' b' c'))
      (bd_eq t ht (a.trans a') b' (c'.trans c))
      (fun x => Subtype.ext (VA.deformMap_comp A U V a b c a' b' c' x.val))

private def boundaryArrow (units : GA.UnitsAt A.lab R) :
    HA.DiagramHom (VA.weightRight A.lab R units (bdDiagram t ht))
      (VA.weightRight A.lab R units (relDiagram t ht)) where
  app U V _ := (t U V).inclCx
  naturality {U V U' V'} h b a c := by
    dsimp only [VA.weightRight, bdDiagram, relDiagram, MFAtlasTerm.inclCx]
    rw [Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp, ← Functor.map_comp,
      VA.fixedMap_comp, VA.fixedMap_comp]
    apply congrArg
    apply congrArg
    exact VA.RelativePartial.fixedCongr (incl_square t ht a b c)

private def assemble (units : GA.UnitsAt A.lab R) : MFAtlasAssembly A Y Jdx R units where
  term := t
  rawTransfer := raw t ht
  rawTransfer_eq := raw_eq t ht
  transfer_comm := raw_comm t ht
  bdTransfer := bd t ht
  bdTransfer_eq := bd_eq t ht
  bdTransfer_comm := bd_comm t ht
  relDiag := VA.weightRight A.lab R units (relDiagram t ht)
  bdDiag := VA.weightRight A.lab R units (bdDiagram t ht)
  relIso _ _ _ := Iso.refl _
  bdIso _ _ _ := Iso.refl _
  bdArrow := boundaryArrow t ht units
  bdArrow_eq U V h := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  transfer_eq h a b c := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  bdTransfer_diagram h a b c := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

end Transfers

/-- The simplex-factor order can be prescribed simultaneously for both models,
even on pairs of endpoints which are not objects of the interval diagram. -/
theorem exists_assembly
    {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (Y : MFSet I) (Jdx R : Type) [CommRing R]
    [o : LinearOrder Jdx] (units : GA.UnitsAt A.lab R) :
    ∃ M : MFAtlasAssembly A Y Jdx R units, ∀ U V : Finset ι,
      (M.term U V).rel.horiz.indexOrder = o ∧
      (M.term U V).bd.horiz.indexOrder = o := by
  have terms : ∀ U V, ∃ T : MFAtlasTerm A Y Jdx R U V,
      T.rel.horiz.indexOrder = o ∧ T.bd.horiz.indexOrder = o := by
    intro U V
    obtain ⟨hr, er⟩ := MFHoriz.exists_augmentedHorizontal Y Jdx ↥(VA.deform A U V)
      (MFSquare.augmentedDiff_sq Y Jdx _)
    obtain ⟨hb, eb⟩ := MFHoriz.exists_augmentedHorizontal Y Jdx ↥(VA.boundaryPart A U V)
      (MFSquare.augmentedDiff_sq Y Jdx _)
    obtain ⟨T, hrel, hbd⟩ :=
      MFAtlasTerm.exists_term A Y Jdx R U V hr hb (er.trans eb.symm)
    exact ⟨T, by rw [hrel, hbd, er, eb]; exact ⟨rfl, rfl⟩⟩
  choose t ht using terms
  exact ⟨assemble t ht units, ht⟩

end ImplicitAtlas.Full.EQ.MFAtlasAssembly
end
