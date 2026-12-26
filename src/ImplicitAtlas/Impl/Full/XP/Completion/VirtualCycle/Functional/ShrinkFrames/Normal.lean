import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Basic
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Comparison
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Model

/-!
# Normal compatibility of the frames of a shrunken atlas

A local product chart of the shrunken atlas is pushed forward along the open embeddings of the
regular loci to a local product chart of the original atlas.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shr

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  {d : ℤ} {A : GA.Atlas X ι d} {Sh : GA.Shrinking A} {hv : GA.ShrinkValid Sh}
  {R : Type} [CommRing R] {I J : Finset ι}

/-- The push-forward of a normal model of the shrunken atlas. -/
def pushModel (h : I ⊆ J) (y : (A.shrink Sh hv).Regular I) (z : (A.shrink Sh hv).Regular J)
    (p : GA.Foot A.transitions I J (g J z).val (g I y).val)
    (c : NormalModel (A.shrink Sh hv) I J y z) : NormalModel A I J (g I y) (g J z) :=
  haveI : Nonempty ((A.shrink Sh hv).Regular J) := ⟨z⟩
  haveI : Nonempty ((A.shrink Sh hv).Regular I) := ⟨y⟩
  let eJ := IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) J)
  let eI := IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) I)
  let k : PartialHomeomorph (A.Regular J) (A.Regular I × E A.lab (J \ I)) :=
    eJ.symm.trans (c.chart.trans (eI.prod (PartialHomeomorph.refl (E A.lab (J \ I)))))
  have hsrc : ∀ w, w ∈ k.source → ∃ z' ∈ c.chart.source, g J z' = w := by
    intro w hw
    refine ⟨eJ.symm w, hw.2.1, ?_⟩
    exact eJ.right_inv hw.1
  have hmem : ∀ z' ∈ c.chart.source, g J z' ∈ k.source := by
    intro z' hz'
    have e1 : eJ.symm (g J z') = z' := eJ.left_inv (Set.mem_univ _)
    refine ⟨eJ.map_source (Set.mem_univ z'), ?_, ?_⟩
    · show eJ.symm (g J z') ∈ c.chart.source
      rw [e1]
      exact hz'
    · exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hval : ∀ z' : (A.shrink Sh hv).Regular J,
      k (g J z') = (g I (c.chart z').1, (c.chart z').2) := by
    intro z'
    have e1 : eJ.symm (g J z') = z' := eJ.left_inv (Set.mem_univ _)
    change (eI (c.chart (eJ.symm (g J z'))).1, (c.chart (eJ.symm (g J z'))).2) = _
    rw [e1]
    rfl
  { projection := (A.lifts I J h (g J z).val (g I y).val p (g I y).property).2.1
    chart := k
    atSource := hmem z c.atSource
    atPoint := by
      rw [hval, c.atPoint]
    normal := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact c.normal z' hz'
    slice := by
      intro w hw h0
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact shrink_foot I J z'.val (c.chart z').1.val (c.slice z' hz' h0)
    boundary := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact c.boundary z' hz' }

theorem pushModel_apply (h : I ⊆ J) (y : (A.shrink Sh hv).Regular I)
    (z : (A.shrink Sh hv).Regular J)
    (p : GA.Foot A.transitions I J (g J z).val (g I y).val)
    (c : NormalModel (A.shrink Sh hv) I J y z) (w : (A.shrink Sh hv).Regular J) :
    (pushModel h y z p c).chart (g J w) = (g I (c.chart w).1, (c.chart w).2) := by
  haveI : Nonempty ((A.shrink Sh hv).Regular J) := ⟨z⟩
  haveI : Nonempty ((A.shrink Sh hv).Regular I) := ⟨y⟩
  have e1 : (IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) J)).symm (g J w) =
      w := (IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) J)).left_inv
    (Set.mem_univ _)
  change (IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) I)
      (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) J)).symm
        (g J w))).1,
    (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hv := hv) J)).symm
      (g J w))).2) = _
  rw [e1]
  rfl

theorem decomposition_natural (uA : NormalProductLaws A R)
    (uB : NormalProductLaws (A.shrink Sh hv) R) (h : I ⊆ J) (y : (A.shrink Sh hv).Regular I)
    (z : (A.shrink Sh hv).Regular J)
    (pB : GA.Foot (A.shrink Sh hv).transitions I J z.val y.val)
    (pA : GA.Foot A.transitions I J (g J z).val (g I y).val)
    (c : NormalModel (A.shrink Sh hv) I J y z) (a : chartLine (A.shrink Sh hv) I y R)
    (nn : ObsLine A.lab (J \ I) R) :
    kappa R J z ((chartDecomposition (A.shrink Sh hv) R uB I J h y z pB c).symm (a ⊗ₜ[R] nn)) =
      (chartDecomposition A R uA I J h (g I y) (g J z) pA (pushModel h y z pA c)).symm
        (kappa R I y a ⊗ₜ[R] nn) := by
  have hbd : z.val ∈ (A.shrink Sh hv).charts.bd J ↔ y.val ∈ (A.shrink Sh hv).charts.bd I := by
    have b := c.boundary z c.atSource
    rw [c.atPoint] at b
    exact b
  have hid : ∀ (k : ℕ) (hm : Set.MapsTo (ContinuousMap.id (E (A.shrink Sh hv).lab (J \ I)))
        {(0 : E (A.shrink Sh hv).lab (J \ I))}ᶜ {(0 : E (A.shrink Sh hv).lab (J \ I))}ᶜ)
      (b : HA.pointH R (0 : E (A.shrink Sh hv).lab (J \ I)) k),
      HA.pointMap R (0 : E (A.shrink Sh hv).lab (J \ I)) (0 : E (A.shrink Sh hv).lab (J \ I)) k
        (ContinuousMap.id _) hm b = b :=
    fun k hm b => ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id R
      (0 : E (A.shrink Sh hv).lab (J \ I)) k (ContinuousMap.id _) (fun _ => rfl) hm b
  by_cases hy : y.val ∈ (A.shrink Sh hv).charts.bd I
  · have hz : z.val ∈ (A.shrink Sh hv).charts.bd J := hbd.2 hy
    have hy' : (g (hv := hv) I y).val ∈ A.charts.bd I := hy
    have hz' : (g (hv := hv) J z).val ∈ A.charts.bd J := hz
    let cA := pushModel h y z pA c
    have heB : (⟨z, hz⟩ : BoundaryRegular (A.shrink Sh hv) J) ∈ (c.edgeAt hz).source :=
      (c.edgeAtSource hz _).2 c.atSource
    have heA : (⟨g J z, hz'⟩ : BoundaryRegular A J) ∈ (cA.edgeAt hz').source :=
      (cA.edgeAtSource hz' _).2 cA.atSource
    have hqB : (c.edgeAt hz) ⟨z, hz⟩ =
        ((⟨y, hy⟩ : BoundaryRegular (A.shrink Sh hv) I), (0 : E A.lab (J \ I))) := by
      have e := (c.edgeAtEq hz _ heB).trans c.atPoint
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext e1) e2
    have hqA : (cA.edgeAt hz') ⟨g J z, hz'⟩ =
        ((⟨g I y, hy'⟩ : BoundaryRegular A I), (0 : E A.lab (J \ I))) := by
      have e := (cA.edgeAtEq hz' _ heA).trans cA.atPoint
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext e1) e2
    have hedge : ∀ w ∈ (c.edgeAt hz).source,
        boundaryRegularMap (A.shrink Sh hv) A J (g J) (g_bd J) w ∈ (cA.edgeAt hz').source →
        (cA.edgeAt hz') (boundaryRegularMap (A.shrink Sh hv) A J (g J) (g_bd J) w) =
          (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I) ((c.edgeAt hz) w).1,
            ((c.edgeAt hz) w).2) := by
      intro w hw hw'
      have e1 := c.edgeAtEq hz w hw
      have e2 := (cA.edgeAtEq hz' _ hw').trans (pushModel_apply h y z pA c w.val)
      obtain ⟨e21, e22⟩ := Prod.mk.inj e2
      obtain ⟨e11, e12⟩ := Prod.mk.inj (e1.trans (rfl : c.chart w.val =
        ((c.chart w.val).1, (c.chart w.val).2)))
      refine Prod.ext (Subtype.ext ?_) (e22.trans e12.symm)
      exact e21.trans (congrArg (g I) e11.symm)
    have hn : regDim A J - 1 = (regDim A I - 1) + dimE A.lab (J \ I) :=
      Impl.BoundaryExact.regDim_split_boundary A I J h (g I y) hy'
    rw [ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_boundary
        (A.shrink Sh hv) R uB I J h y z pB c hy hz heB hqB hn,
      ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_boundary A R uA I J h
        (g I y) (g J z) pA cA hy' hz' heA hqA hn]
    rw [kappa_of_bd J z hz, eqToHom_cancel]
    refine congrArg _ ?_
    have hsq := ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_cross_square R uA.excision
      uA.leibniz (c.edgeAt hz) (cA.edgeAt hz')
      (boundaryRegularMap (A.shrink Sh hv) A J (g J) (g_bd J))
      (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I)) (ContinuousMap.id _)
      (gb_openEmbedding (hv := hv) I).injective (fun _ _ e => e) rfl
      (⟨z, hz⟩ : BoundaryRegular (A.shrink Sh hv) J) heB
      (⟨y, hy⟩ : BoundaryRegular (A.shrink Sh hv) I) hqB
      (⟨g J z, hz'⟩ : BoundaryRegular A J) rfl heA (⟨g I y, hy'⟩ : BoundaryRegular A I) rfl hqA
      (fun w hw hw' => congrArg Prod.snd (hedge w hw hw'))
      (fun w hw hw' _ => congrArg Prod.fst (hedge w hw hw'))
      (regDim A J - 1) (regDim A I - 1) (dimE A.lab (J \ I)) hn
      (uB.boundary I J h y z pB c hy) (uA.boundary I J h (g I y) (g J z) pA cA hy')
      (gb_mapsTo J z hz) (gb_mapsTo I y hy) (fun _ hx e => hx e)
      ((eqToHom (chartLine_of_bd (A.shrink Sh hv) I y hy R)).hom a) nn
    refine hsq.trans ?_
    rw [hid, kappa_of_bd I y hy, eqToHom_cancel]
  · have hz : z.val ∉ (A.shrink Sh hv).charts.bd J := fun hz => hy (hbd.1 hz)
    have hy' : (g (hv := hv) I y).val ∉ A.charts.bd I := hy
    have hz' : (g (hv := hv) J z).val ∉ A.charts.bd J := hz
    let cA := pushModel h y z pA c
    have hn : regDim A J = regDim A I + dimE A.lab (J \ I) :=
      Impl.BoundaryExact.regDim_split A I J h (g I y)
    rw [ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_interior
        (A.shrink Sh hv) R uB I J h y z pB c hy hz hn,
      ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_interior A R uA I J h
        (g I y) (g J z) pA cA hy' hz' hn]
    rw [kappa_of_not_bd J z hz, eqToHom_cancel]
    refine congrArg _ ?_
    have hsq := ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_cross_square R uA.excision
      uA.leibniz c.chart cA.chart (g J) (g I) (ContinuousMap.id _)
      (g_injective (hv := hv) I) (fun _ _ e => e) rfl z c.atSource y c.atPoint (g J z) rfl
      cA.atSource (g I y) rfl cA.atPoint
      (fun w _ _ => congrArg Prod.snd (pushModel_apply h y z pA c w))
      (fun w _ _ _ => congrArg Prod.fst (pushModel_apply h y z pA c w))
      (regDim A J) (regDim A I) (dimE A.lab (J \ I)) hn
      (uB.interior I J h y z pB c hy) (uA.interior I J h (g I y) (g J z) pA cA hy')
      (g_mapsTo J z) (g_mapsTo I y) (fun _ hx e => hx e)
      ((eqToHom (chartLine_of_not_bd (A.shrink Sh hv) I y hy R)).hom a) nn
    refine hsq.trans ?_
    rw [hid, kappa_of_not_bd I y hy, eqToHom_cancel]

theorem normalCompatible_shrink {O : OrientationSystem X R} (e : ChartIdentification A R O)
    (he : NormalCompatible A R O e) :
    NormalCompatible (A.shrink Sh hv) R O (frames hv e) := by
  obtain ⟨uA, _, _, _, _, _, compat⟩ := he
  let uB : NormalComparisonLaws (A.shrink Sh hv) R :=
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
        ι X d (A.shrink Sh hv) R,
      ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne (A.shrink Sh hv) R _
        (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι X d (A.shrink Sh hv) R).1⟩
  refine ⟨uB, ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence
      (A.shrink Sh hv),
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (A.shrink Sh hv) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant (A.shrink Sh hv) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp (A.shrink Sh hv) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity (A.shrink Sh hv) R, ?_⟩
  intro I J h y z x pI pJI c v
  have pA : GA.Foot A.transitions I J (g (hv := hv) J z).val (g (hv := hv) I y).val :=
    shrink_foot I J z.val y.val pJI
  have pJ := ((A.shrink Sh hv).compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val
    ((A.shrink Sh hv).base x)).mpr ⟨y.val, pJI, pI⟩
  have key : normalExtension (A.shrink Sh hv) R uB.toNormalProductLaws I J h y z pJI c
      (frames hv e I x y pI v) = frames hv e J x z pJ v := by
    apply LinearMap.ext
    intro o
    apply (kappa R J z).injective
    have hA := compat I J h (g I y) (g J z) x (down I x y pI) pA (pushModel h y z pA c) v
    have hA' : normalExtension A R uA.toNormalProductLaws I J h (g I y) (g J z) pA
        (pushModel h y z pA c) (e I x (g I y) (down I x y pI) v) =
        e J x (g J z) (down J x z pJ) v := by
      rw [hA]
      exact (LinearEquiv.ofBijective _
        (uA.extension_bijective I J h (g I y) (g J z) pA (pushModel h y z pA c))).apply_symm_apply
        _
    have hA'' := LinearMap.congr_fun hA' o
    refine Eq.trans ?_ (frames_apply e J x z pJ v o).symm
    refine Eq.trans ?_ hA''
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply,
      ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply]
    have hobs : obsDecomposition (A.shrink Sh hv) R uB.toNormalProductLaws I J h o =
        obsDecomposition A R uA.toNormalProductLaws I J h o := rfl
    rw [hobs]
    generalize obsDecomposition A R uA.toNormalProductLaws I J h o = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      refine (decomposition_natural uA.toNormalProductLaws uB.toNormalProductLaws h y z pJI pA c
        _ n).trans ?_
      rw [frames_apply]
  rw [← key]
  exact ((LinearEquiv.ofBijective _ (uB.extension_bijective I J h y z pJI c)).symm_apply_apply
    _).symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shr
