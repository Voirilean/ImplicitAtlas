import ImplicitAtlas.Impl.Full.EQ.MFCellRel.CompStep
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Reduce
import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Data
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellFace

/-! Pardon, arXiv:1309.2370v6, §7.3 (7.3.7): the components of one face step on a term of a
stratum diagram — the new seeds, the old and new obstruction coordinates, the old and new times
and the chart point. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace unitCLE deformCast newCLE NewIdx)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

variable {R : Type} [CommRing R]

/-! ### Seeds, one-point obstruction vectors and casts of deformation spaces -/

theorem ofVector_congr {A : Type} {a a' : A} (ha : a = a') {l l' : FA.IndexLabel} (hl : l = l')
    {s : (VA.vectorMinus R (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)).X 0}
    {s' : (VA.vectorMinus R (FA.CycleProduct.unitLabels l') (Finset.univ : Finset Unit)).X 0}
    (hs : HEq s s') : Seed.ofVector R a l s = Seed.ofVector R a' l' s' := by
  subst ha hl
  cases hs
  rfl

theorem unit_heq {l l' : FA.IndexLabel} (hl : l = l')
    {f : GA.E (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)}
    {g : GA.E (FA.CycleProduct.unitLabels l') (Finset.univ : Finset Unit)} (h : HEq f g) :
    HEq (f ⟨(), Finset.mem_univ _⟩) (g ⟨(), Finset.mem_univ _⟩) := by
  subst hl
  cases h
  rfl

theorem obsEq_heq_at {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {L : GA.Labels.{0,0} ι} {M : GA.Labels.{0,0} κ} {I : Finset ι} {K : Finset κ}
    (ψ : FinIso L I M K) (v : GA.E L I) (a : I) (b : K) (h : ψ.idx a = b) :
    HEq (obsEq ψ v b) (ψ.obs a (v a)) := by
  subst h
  exact heq_of_eq (obsEq_apply ψ v a)

section Cast
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (P : GA.Atlas X ι d) {I I' J J' : Finset ι} (h : I = I') (h' : J = J')
  (p : ↥(VA.deform P I J))

theorem deformCast_vec : (deformCast P h h' p).val.1 = p.val.1 := by
  subst h h'
  rfl

theorem deformCast_time : (deformCast P h h' p).val.2.1 = p.val.2.1 := by
  subst h h'
  rfl

end Cast

section Geom
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] (geom : AugmentationData Ab R)

theorem deformCast_closed_chart (T : FA.FlowTriple P) {s u : D.X.Strata T} (h : s ≤ u)
    {I I' J J' : Finset (FA.cornerIndex D Ab.index T u)} (e1 : I = I') (e2 : J = J')
    (p : ↥(VA.deform (closedA geom T h) I J)) :
    HEq (deformCast (closedA geom T h) e1 e2 p).val.2.2.val p.val.2.2.val := by
  subst e1 e2
  rfl

/-- Points of the deformation spaces of two stratum terms agree when all their components do. -/
theorem deform_heq (T : FA.FlowTriple P) {S S' U U' : D.X.Strata T} (h : S ≤ U) (h' : S' ≤ U')
    (hS : S = S') (hU : U = U')
    {I J : Finset (FA.cornerIndex D Ab.index T U)}
    {I' J' : Finset (FA.cornerIndex D Ab.index T U')} (hI : HEq I I') (hJ : HEq J J')
    (x : ↥(VA.deform (closedA geom T h) I J)) (y : ↥(VA.deform (closedA geom T h') I' J'))
    (h1 : ∀ (w : FA.cornerIndex D Ab.index T U) (w' : FA.cornerIndex D Ab.index T U'),
      HEq w w' → HEq (x.val.1 ⟨w, Finset.mem_univ _⟩) (y.val.1 ⟨w', Finset.mem_univ _⟩))
    (h2 : ∀ (w : FA.cornerIndex D Ab.index T U) (w' : FA.cornerIndex D Ab.index T U'),
      HEq w w' → x.val.2.1 w = y.val.2.1 w')
    (h3 : HEq x.val.2.2.val y.val.2.2.val) : HEq x y := by
  subst hS hU
  obtain rfl := eq_of_heq hI
  obtain rfl := eq_of_heq hJ
  refine heq_of_eq (Subtype.ext (Prod.ext (funext fun a => ?_)
    (Prod.ext (funext fun w => h2 w w HEq.rfl) (Subtype.ext (eq_of_heq h3)))))
  obtain ⟨w, hw⟩ := a
  exact eq_of_heq (h1 w w HEq.rfl)

/-! ### The components of one face step -/

section Step
variable {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) {s u : D.X.Strata X} (h : s ≤ u)
  {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
  (hφY : φY.Valid) (U V : Finset (FA.cornerIndex D Ab.index X u)) (hUV : U ⊆ V)
  (j : FA.cornerIndex D Ab.index X u →
    FA.cornerIndex D Ab.index T (FA.faceStratum D.X d u))
  (hj : Function.Injective j) (hjf : ∀ a, j a = FA.faceIdx Ab.index d u a)

theorem fstep_obs_old
    (e0 : (obsSpace (closedA geom X h).lab).V)
    (v : (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) →
      ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).seed n).obs.V)
    (a : FA.cornerIndex D Ab.index X u) :
    HEq ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).obsEquiv (e0, v)
        ⟨FA.faceIdx Ab.index d u a, Finset.mem_univ _⟩)
      (e0 ⟨a, Finset.mem_univ _⟩) := by
  have e1 : (CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).obsEquiv (e0, v) =
      Adjoin.vec (Set.range (FA.faceIdx Ab.index d u))
        (closedA geom T (FA.faceStratum_mono D.X d h)).lab
        (obsEq ((faceRestrMap geom d h).fin Finset.univ Finset.univ
          (faceRestrMap geom d h).mem_univ) e0)
        (newCLE (closedA geom T (FA.faceStratum_mono D.X d h)).lab v) := rfl
  rw [e1]
  refine (heq_of_eq (Adjoin.vec_in (Set.range (FA.faceIdx Ab.index d u)) _ _ _
    ⟨FA.faceIdx Ab.index d u a, Finset.mem_univ _⟩ (Set.mem_range_self a))).trans ?_
  have hidx : ((faceRestrMap geom d h).fin Finset.univ Finset.univ
      (faceRestrMap geom d h).mem_univ).idx ⟨a, Finset.mem_univ _⟩ =
      ⟨⟨FA.faceIdx Ab.index d u a, ⟨a, rfl⟩⟩, Finset.mem_univ _⟩ := Subtype.ext (Subtype.ext rfl)
  exact (obsEq_heq_at _ _ ⟨a, Finset.mem_univ _⟩ _ hidx).trans
    (FaceExtendGeom.faceRestrMap_obs_heq R geom d h a _)

theorem fstep_obs_new
    (e0 : (obsSpace (closedA geom X h).lab).V)
    (v : (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) →
      ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).seed n).obs.V)
    (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) :
    HEq ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).obsEquiv (e0, v)
        ⟨n.1, Finset.mem_univ _⟩)
      (v n ⟨(), Finset.mem_univ _⟩) := by
  have e1 : (CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).obsEquiv (e0, v) =
      Adjoin.vec (Set.range (FA.faceIdx Ab.index d u))
        (closedA geom T (FA.faceStratum_mono D.X d h)).lab
        (obsEq ((faceRestrMap geom d h).fin Finset.univ Finset.univ
          (faceRestrMap geom d h).mem_univ) e0)
        (newCLE (closedA geom T (FA.faceStratum_mono D.X d h)).lab v) := rfl
  rw [e1]
  exact heq_of_eq (Adjoin.vec_out _ _ _ _ ⟨n.1, Finset.mem_univ _⟩ (Adjoin.not_old _ n))

theorem fstep_g_vec
    (x : ↥(VA.deform (closedA geom X h) U V))
    (v : (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) →
      ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).seed n).obs.V) :
    ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).g (x, v)).val.1 =
      (CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).obsEquiv (x.val.1, v) := by
  dsimp only [CellSteps.faceStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_vec]
  rfl

theorem fstep_g_time_old
    (x : ↥(VA.deform (closedA geom X h) U V))
    (v : (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) →
      ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).seed n).obs.V)
    (a : FA.cornerIndex D Ab.index X u) :
    ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).g (x, v)).val.2.1
        (FA.faceIdx Ab.index d u a) = x.val.2.1 a := by
  dsimp only [CellSteps.faceStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_time]
  refine Eq.trans (VA.extendDeformation_old_time _ _ _ _ _ _ _ _
    (⟨FA.faceIdx Ab.index d u a, Set.mem_range_self a⟩ :
      ↥(Set.range (FA.faceIdx Ab.index d u)))) ?_
  exact congrArg x.val.2.1 ((faceRestrMap geom d h).idx.symm_apply_eq.2 (Subtype.ext rfl))

theorem fstep_g_time_new
    (x : ↥(VA.deform (closedA geom X h) U V))
    (v : (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) →
      ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).seed n).obs.V)
    (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) :
    ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).g (x, v)).val.2.1 n.1 = 0 := by
  dsimp only [CellSteps.faceStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_time]
  exact VA.extendDeformation_time _ _ _ _ _ _ _ _ n.1
    (fun hn => (Finset.mem_sdiff.1 n.2).2 (GA.mem_upSet.2 ⟨hn, Finset.mem_univ _⟩))

theorem fstep_g_chart
    (x : ↥(VA.deform (closedA geom X h) U V))
    (v : (n : NewIdx (Set.range (FA.faceIdx Ab.index d u))) →
      ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).seed n).obs.V) :
    HEq ((CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf).g (x, v)).val.2.2.val
      (geom.ident.face d u V x.val.2.2.val) := by
  dsimp only [CellSteps.faceStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  exact (deformCast_closed_chart geom _ _ _ _ _).trans
    (FaceExtendGeom.faceRestrMap_chart_heq R geom d h V _ _ x.val.2.2)

end Step
end Geom

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
