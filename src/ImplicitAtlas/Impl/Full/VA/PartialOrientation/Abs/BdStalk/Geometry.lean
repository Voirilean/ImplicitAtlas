import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.GA.Restriction.Boundary
import ImplicitAtlas.Impl.Full.VA.BoundaryPartial.Boundary
import ImplicitAtlas.Impl.Full.VA.RelativePartial.Basic
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ChartTransport

/-!
# The boundary part of the deformation space is the deformation space of the boundary

For the restriction `∂A` of an atlas to its boundary, `(∂X)_{I,J,𝒜} ≃ X_{I,J,𝒜}(∂A)`,
compatibly with the finite group, with the transition maps and with the supports.
The restricted atlas is locally orientable when `A` is.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)

/-- The atlas of dimension `d - 1` on the boundary. -/
abbrev dA : GA.Atlas ↥A.boundary ι (d - 1) :=
  GA.boundaryAtlas A (GA.boundaryRestrictionValid A)

theorem dA_boundary : (dA A).boundary = ∅ := rfl

theorem dA_regularImage_iff (I : Finset ι) (x : ↥A.boundary) :
    x ∈ (dA A).regularImage I ↔ x.val ∈ A.regularImage I := by
  constructor
  · rintro ⟨y, hy, hf⟩
    exact ⟨y.val, hy, (GA.foot_boundary_iff A (I := ∅) (J := I) y _).mp hf⟩
  · rintro ⟨y, hy, hf⟩
    have hb : y ∈ A.charts.bd I :=
      (A.compatible.2.2.2.2.2.2 ∅ I _ _ hf).mpr x.property
    exact ⟨⟨y, hb⟩, hy, (GA.foot_boundary_iff A (I := ∅) (J := I) ⟨y, hb⟩
      ((dA A).base x)).mpr hf⟩

section Deform

variable (I J : Finset ι)

theorem bdMap_mem (p : ↥(boundaryPart A I J)) :
    ((p.val.val.1, p.val.val.2.1, (⟨p.val.val.2.2, p.property⟩ : ↥(A.charts.bd J))) :
      GA.E A.lab Finset.univ × (ι → ℝ) × (dA A).charts.space J) ∈ deform (dA A) I J := by
  obtain ⟨hIJ, hreg, hpos, hzero, hcoord, y, hy, hf⟩ := p.val.property
  have hyb : y ∈ A.charts.bd (positiveIndex p.val.val.2.1) :=
    (A.compatible.2.2.2.2.2.2 _ J _ y hf).mp p.property
  exact ⟨hIJ, hreg, hpos, hzero, hcoord, ⟨y, hyb⟩, hy,
    (GA.foot_boundary_iff A ⟨_, p.property⟩ ⟨y, hyb⟩).mpr hf⟩

theorem bdInv_mem (q : ↥(deform (dA A) I J)) :
    ((q.val.1, q.val.2.1, (q.val.2.2 : ↥(A.charts.bd J)).val) :
      GA.E A.lab Finset.univ × (ι → ℝ) × A.charts.space J) ∈ deform A I J := by
  obtain ⟨hIJ, hreg, hpos, hzero, hcoord, y, hy, hf⟩ := q.property
  exact ⟨hIJ, hreg, hpos, hzero, hcoord, (y : ↥(A.charts.bd _)).val, hy,
    (GA.foot_boundary_iff A _ _).mp hf⟩

/-- `(∂X)_{I,J,𝒜} → X_{I,J,𝒜}(∂A)`. -/
def bdMap : C(↥(boundaryPart A I J), ↥(deform (dA A) I J)) where
  toFun p := ⟨(p.val.val.1, p.val.val.2.1, ⟨p.val.val.2.2, p.property⟩), bdMap_mem A I J p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    · exact Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))) _

/-- The inverse of `bdMap`. -/
def bdInv : C(↥(deform (dA A) I J), ↥(boundaryPart A I J)) where
  toFun q := ⟨⟨(q.val.1, q.val.2.1, (q.val.2.2 : ↥(A.charts.bd J)).val), bdInv_mem A I J q⟩,
    (q.val.2.2 : ↥(A.charts.bd J)).property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)) _) _
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    · exact continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

theorem bdInv_bdMap (p : ↥(boundaryPart A I J)) : bdInv A I J (bdMap A I J p) = p := rfl

theorem bdMap_bdInv (q : ↥(deform (dA A) I J)) : bdMap A I J (bdInv A I J q) = q := rfl

theorem bdMap_act (g : GA.Gamma A.lab Finset.univ) (p : ↥(boundaryPart A I J)) :
    deformAct (dA A) I J g (bdMap A I J p) =
      bdMap A I J ⟨deformAct A I J g p.val,
        (deformAct_mem_boundaryPart_iff A I J g p.val).mpr p.property⟩ :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext rfl)))

theorem bdMap_transfer {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (p : ↥(boundaryPart A I J)) :
    deformMap (dA A) I J a b c (bdMap A I J p) =
      bdMap A I' J' ⟨deformMap A I J a b c p.val,
        (deformMap_mem_boundaryPart_iff A I J a b c p.val).mpr p.property⟩ :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext rfl)))

theorem bdMap_mem_supp_iff (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (p : ↥(boundaryPart A I J)) :
    bdMap A I J p ∈ supp (dA A) I J K' ↔ p ∈ boundarySupport A I J K := by
  rw [mem_boundarySupport]
  constructor
  · rintro ⟨he, x, hx, hf⟩
    have hf' := (GA.foot_boundary_iff A (I := ∅) (J := J) ⟨_, p.property⟩ ((dA A).base x)).mp hf
    exact ⟨he, x.val, ⟨(hK x).mp hx, x.property⟩, hf'⟩
  · rintro ⟨he, x, hx, hf⟩
    exact ⟨he, ⟨x, hx.2⟩, (hK ⟨x, hx.2⟩).mpr hx.1,
      (GA.foot_boundary_iff A (I := ∅) (J := J) ⟨_, p.property⟩
        ((dA A).base ⟨x, hx.2⟩)).mpr hf⟩

end Deform

/-! ## Local orientability of the boundary -/

theorem edgeLine_cast (I : Finset ι) (x z : (dA A).Regular I) (e : x = z)
    (e' : (⟨x.val.val, x.property⟩ : A.Regular I) = ⟨z.val.val, z.property⟩)
    (b : ↥(GA.chartLine A I ⟨x.val.val, x.property⟩ ℤ)) :
    GA.Impl.BoundaryExact.edgeLine A (GA.boundaryRestrictionValid A) ℤ I z
        ((eqToHom (GA.chartLine_congr A I e')).hom b) =
      (eqToHom (GA.chartLine_congr (dA A) I e)).hom
        (GA.Impl.BoundaryExact.edgeLine A (GA.boundaryRestrictionValid A) ℤ I x b) := by
  subst e
  rfl

theorem dA_locallyOrientable (hlo : GA.LocallyOrientable A) : GA.LocallyOrientable (dA A) := by
  intro I x hx g h f
  let y : A.Regular I := ⟨(x.val : ↥(A.charts.bd I)).val, x.property⟩
  have hy : A.charts.act I g y.val = y.val := congrArg Subtype.val h
  let hv := GA.boundaryRestrictionValid A
  let ed := GA.Impl.BoundaryExact.edgeLine A hv ℤ I x
  let ed' : GA.chartLine (dA A) I x ℤ ⟶ GA.chartLine A I y ℤ := ed.symm.toModuleIso.hom
  have key := hlo I y hx g hy (f ≫ ed')
  refine ConcreteCategory.hom_ext _ _ fun w => ?_
  have kw : ed.symm (f.hom ((GA.obsLineAction A.lab I g).hom w)) =
      (GA.chartLineAction A I y g hy).hom (ed.symm (f.hom w)) :=
    congrArg (fun m => m.hom w) key
  have hyg : (dA A).regularAct I g x = x := GA.regularAct_fixed (dA A) I x g h
  have hyg' : A.regularAct I g y = y := GA.regularAct_fixed A I y g hy
  have nat := GA.Impl.BoundaryExact.edgeLine_naturality A hv ℤ I x g (ed.symm (f.hom w))
  have f1 := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.chartTransportFixed
    (dA A) ℤ I x g h
  have f2 := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.chartTransportFixed
    A ℤ I y g hy
  unfold GA.ChartTransportFixed at f1 f2
  rw [f1] at nat
  have f2' : GA.chartTransport A ℤ I ⟨x.val.val, x.property⟩ g (ed.symm (f.hom w)) =
      (eqToHom (GA.chartLine_congr A I hyg'.symm)).hom
        ((GA.chartLineAction A I y g hy).hom (ed.symm (f.hom w))) :=
    congrArg (fun m => m (ed.symm (f.hom w))) f2
  rw [f2'] at nat
  have cast := edgeLine_cast A I x ((dA A).regularAct I g x) hyg.symm hyg'.symm
    ((GA.chartLineAction A I y g hy).hom (ed.symm (f.hom w)))
  have e3 := nat.trans cast
  have inj : Function.Injective (eqToHom (GA.chartLine_congr (dA A) (R := ℤ) I hyg.symm)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have e4 := inj e3
  rw [ed.apply_symm_apply] at e4
  change f.hom ((GA.obsLineAction A.lab I g).hom w) = (GA.chartLineAction (dA A) I x g h).hom (f.hom w)
  rw [e4, ← kw]
  exact (ed.apply_symm_apply _).symm

end ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
end
