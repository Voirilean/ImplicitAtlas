import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Boundary
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Pair

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

variable {δ : ℝ}

def modes (ι : Type) [Fintype ι] (src : Bool) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  if src then ⊤ else ⊥

lemma modeAllowed (src : Bool) (c : ι → ℝ) :
    (WithLp.equiv 2 _).symm c ∈ modes ι src ↔ (src = true ∨ c = 0) := by
  cases src with
  | true => simp [modes]
  | false =>
    simp only [modes,Bool.false_eq_true, if_false, Submodule.mem_bot, false_or]
    constructor
    · intro h
      exact funext fun i => congrArg (fun v : EuclideanSpace ℝ ι => v i) h
    · rintro rfl
      rfl

lemma modeSpec (src : Bool) (a : modes ι src) :
    src = true ∨ modeMap (modes ι src) a = 0 :=
  (modeAllowed _ _).mp a.property

theorem realizePiece (src : Bool) (kind : PieceKind) (hk : 2 ≤ k) (hδ : 0 < δ)
    (P : Submodule ℝ (cylGraph ι k kind.region δ)) (hP : IsClosed (P : Set (cylGraph ι k kind.region δ)))
    (hp : ∀ (v : cylGraph ι k kind.region δ) (f : Raw ι) (c : ι → ℝ),
      EqOn f (fun y => cylFn v y + c) kind.region.strip →
      ((if src then kind.IsConstant f c else c = 0) ↔
        (src = true ∨ c = 0) ∧ v ∈ P)) :
    Realization (ι := ι) kind.region.strip (OpenPiece src k δ kind) := by
  let r := kind.region
  let A := modes ι src
  haveI : CompleteSpace A := A.closed_of_finiteDimensional.completeSpace_coe
  haveI : CompleteSpace (cylGraph ι k kind.region δ) :=
    (cylClosed kind.region hk hδ).completeSpace_coe
  haveI : CompleteSpace P := hP.completeSpace_coe
  let B := PairH A P
  letI : NormedSpace ℝ B := pairStructure A P
  letI : CompleteSpace B := pairCompleteSpace A P
  let m : B →L[ℝ] (ι → ℝ) := (modeMap A).comp (firstPair A P)
  let p : B →L[ℝ] cylGraph ι k r δ := P.subtypeL.comp (secondPair A P)
  let ev : PlaneCoord → B →L[ℝ] (ι → ℝ) := fun z => (cylEv r hk hδ z).comp p + m
  have normEq : ∀ x : B, ‖x‖ ^ 2 = frameNormSq (m x) + ‖(p x).val‖ ^ 2 := by
    intro x
    exact (pairSq x).trans (congrArg (· + ‖(p x).val‖ ^ 2) (modeSq A (x false)))
  have evEq : ∀ x : B, EqOn (fun z => ev z x) (fun z => cylFn (p x) z + m x) r.strip :=
    fun x z hz => congrArg (· + m x) (cylEv_apply hk hδ (p x) hz)
  refine ⟨B,inferInstance,inferInstance,inferInstance,ev,m,?_,?_⟩
  · intro f c t
    constructor
    · rintro ⟨hf,pf,hc,hf'⟩
      obtain ⟨v,hv,ht⟩ := (offset_iff (k := k) (δ := δ) r.isOpen_strip hf (distanceCont r)
        (periodLE r) c t).mp hf'
      have hg : ContinuousOn (fun z => f z - c) r.strip := hf.sub continuousOn_const
      have pg : IsPeriodicIn r (fun z => f z - c) := by
        filter_upwards [pf] with z hz using congrArg (· - c) hz
      let u : cylGraph ι k r δ := ⟨v,_,hg,pg,hv⟩
      obtain ⟨hu,pu,ru⟩ := cylSpec u
      have he : EqOn f (fun z => cylFn u z + c) r.strip := fun z hz =>
        (sub_eq_iff_eq_add.mp (Rep.agreeStrip r hg hu pg pu hv ru hz))
      obtain ⟨hca,hup⟩ := (hp u f c he).mp hc
      let a : A := ⟨(WithLp.equiv 2 _).symm c,(modeAllowed src c).mpr hca⟩
      let x : B := packPair a (⟨u,hup⟩ : P)
      exact ⟨x,he.trans (evEq x).symm,rfl,ht.trans (normEq x).symm⟩
    · rintro ⟨x,hx,rfl,rfl⟩
      have he := hx.trans (evEq x)
      obtain ⟨hu,pu,ru⟩ := cylSpec (p x)
      have hf : ContinuousOn f r.strip := (hu.add continuousOn_const).congr he
      have pf : IsPeriodicIn r f := by
        filter_upwards [pu,ae_restrict_mem r.isOpen_strip.measurableSet] with y hy hym
        have hym' : y + planeDir 0 ∈ r.strip := by
          simpa using (ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.strip_add_dir_zero
            r y 1).mpr hym
        exact (he hym').trans ((congrArg (· + m x) hy).trans (he hym).symm)
      have hc := (hp _ _ _ he).mpr ⟨modeSpec src (x false : A),(x true : P).property⟩
      refine ⟨hf,pf,hc,(offset_iff (k := k) (δ := δ) r.isOpen_strip hf (distanceCont r)
        (periodLE r) (m x) _).mpr ⟨(p x).val,ru.congr ?_ r.isOpen_strip,normEq x⟩⟩
      intro y hy
      exact (sub_eq_iff_eq_add.mpr (he hy)).symm
  · intro x y hxy hm
    have he : EqOn (cylFn (p x)) (cylFn (p y)) r.strip := by
      intro z hz
      have hh := ((evEq x).symm.trans (hxy.trans (evEq y))) hz
      rw [hm] at hh
      exact add_right_cancel hh
    have hpx := (cylSpec (p x)).2.2
    have hpy := (cylSpec (p y)).2.2
    have heq := Rep.unique r.isOpen_strip (periodLE r) (hpx.congr he r.isOpen_strip) hpy
    refine PiLp.ext fun b => ?_
    cases b with
    | false => exact modeInj A hm
    | true => exact Subtype.ext (Subtype.ext heq : p x = p y)
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
