import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFPairModel.Main

/-!
# Construction of `MFAtlasTerm` (Pardon §8.7.3, (8.7.23)–(8.7.25))

Constructs the relative and boundary `MFPairModel`s together with the group actions
`act`, `bdAct` and the equivariant boundary inclusion `incl` on `VA.deform A U V`
and `VA.boundaryPart A U V`.
-/

open CategoryTheory
open scoped TensorProduct Classical

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFAtlasTerm

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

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

end InducedLaws

/-- Construction of an `MFAtlasTerm` realizing given `AugmentedHorizontal` structures on
`VA.deform A U V` and `VA.boundaryPart A U V` with matching `indexOrder`. -/
theorem exists_term
    {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (Y : MFSet I) (Jdx R : Type) [CommRing R]
    (U V : Finset ι) (hr : AugmentedHorizontal Y Jdx ↥(VA.deform A U V))
    (hb : AugmentedHorizontal Y Jdx ↥(VA.boundaryPart A U V))
    (hord : hr.indexOrder = hb.indexOrder) :
    ∃ T : MFAtlasTerm A Y Jdx R U V, T.rel.horiz = hr ∧ T.bd.horiz = hb := by
  obtain ⟨rel, hrel⟩ := MFPair.exists_model hr (VA.supp A U V (VA.fullSupport X))ᶜ R
  obtain ⟨bd, hbd⟩ := MFPair.exists_model hb (VA.boundarySupport A U V (VA.fullSupport X))ᶜ R
  have hord_bd_rel : bd.horiz.indexOrder = rel.horiz.indexOrder := by
    rw [hbd, hrel, hord]
  let deformMap (g : GA.Gamma A.lab Finset.univ) :
      C(↥(VA.deform A U V), ↥(VA.deform A U V)) :=
    ⟨VA.deformAct A U V g, VA.continuous_deformAct A U V g⟩
  let inclMap : C(↥(VA.boundaryPart A U V), ↥(VA.deform A U V)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hact_maps : ∀ g, Set.MapsTo (deformMap g)
      (VA.supp A U V (VA.fullSupport X))ᶜ (VA.supp A U V (VA.fullSupport X))ᶜ := by
    intro g x hx
    simp only [Set.mem_compl_iff] at hx ⊢
    exact fun h => hx ((VA.deformAct_mem_supp_iff A U V g (VA.fullSupport X) x).mp h)
  have hbdAct_maps : ∀ g, Set.MapsTo (VA.boundaryAct A U V g)
      (VA.boundarySupport A U V (VA.fullSupport X))ᶜ
      (VA.boundarySupport A U V (VA.fullSupport X))ᶜ := by
    intro g x hx
    simp only [Set.mem_compl_iff, VA.boundarySupport, Set.mem_preimage] at hx ⊢
    exact fun h => hx ((VA.deformAct_mem_supp_iff A U V g (VA.fullSupport X) x.1).mp h)
  have hincl_maps : Set.MapsTo inclMap
      (VA.boundarySupport A U V (VA.fullSupport X))ᶜ
      (VA.supp A U V (VA.fullSupport X))ᶜ := by
    intro x hx
    exact hx
  have hact_u := fun g => MFPair.existsUnique_induced rel rel rfl (deformMap g) (hact_maps g)
  choose act hact using fun g => (hact_u g).exists
  have hbdAct_u := fun g =>
    MFPair.existsUnique_induced bd bd rfl (VA.boundaryAct A U V g) (hbdAct_maps g)
  choose bdAct hbdAct using fun g => (hbdAct_u g).exists
  have hincl_u := MFPair.existsUnique_induced bd rel hord_bd_rel inclMap hincl_maps
  obtain ⟨incl, hincl, _⟩ := hincl_u
  have hact_one : act 1 = 𝟙 _ := by
    apply (hact_u 1).unique (hact 1)
    have h1 : deformMap 1 = ContinuousMap.id ↥(VA.deform A U V) :=
      ContinuousMap.ext fun x => VA.deformAct_one A U V x
    rw [h1]
    exact induced_id rel
  have hact_mul : ∀ g h, act (g * h) = act h ≫ act g := by
    intro g h
    apply (hact_u (g * h)).unique (hact (g * h))
    have hm : deformMap (g * h) = (deformMap g).comp (deformMap h) :=
      ContinuousMap.ext fun x => VA.deformAct_mul A U V g h x
    rw [hm]
    exact induced_comp rel rel rel (hact h) (hact g)
  have hbdAct_one : bdAct 1 = 𝟙 _ := by
    apply (hbdAct_u 1).unique (hbdAct 1)
    have h1 : VA.boundaryAct A U V 1 = ContinuousMap.id ↥(VA.boundaryPart A U V) :=
      ContinuousMap.ext fun x => Subtype.ext (VA.deformAct_one A U V x.1)
    rw [h1]
    exact induced_id bd
  have hbdAct_mul : ∀ g h, bdAct (g * h) = bdAct h ≫ bdAct g := by
    intro g h
    apply (hbdAct_u (g * h)).unique (hbdAct (g * h))
    have hm : VA.boundaryAct A U V (g * h) =
        (VA.boundaryAct A U V g).comp (VA.boundaryAct A U V h) :=
      ContinuousMap.ext fun x => Subtype.ext (VA.deformAct_mul A U V g h x.1)
    rw [hm]
    exact induced_comp bd bd bd (hbdAct h) (hbdAct g)
  have hincl_comm : ∀ g, bdAct g ≫ incl = incl ≫ act g := by
    intro g
    let fg : C(↥(VA.boundaryPart A U V), ↥(VA.deform A U V)) :=
      inclMap.comp (VA.boundaryAct A U V g)
    have hfg_maps : Set.MapsTo fg
        (VA.boundarySupport A U V (VA.fullSupport X))ᶜ
        (VA.supp A U V (VA.fullSupport X))ᶜ :=
      hincl_maps.comp (hbdAct_maps g)
    have hu := MFPair.existsUnique_induced bd rel hord_bd_rel fg hfg_maps
    have hL : bd.Induced rel fg (bdAct g ≫ incl) :=
      induced_comp bd bd rel (hbdAct g) hincl
    have hR : bd.Induced rel fg (incl ≫ act g) := by
      have hcomm_map : fg = (deformMap g).comp inclMap :=
        ContinuousMap.ext fun _ => rfl
      rw [hcomm_map]
      exact induced_comp bd rel rel hincl (hact g)
    exact hu.unique hL hR
  exact ⟨⟨rel, bd, act, hact, hact_one, hact_mul, bdAct, hbdAct, hbdAct_one, hbdAct_mul,
    incl, hincl, hincl_comm⟩, hrel, hbd⟩

end ImplicitAtlas.Full.EQ.MFAtlasTerm
end
