import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main
import ImplicitAtlas.Impl.Full.GA.Labels.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.GA.PullbackCounterexample
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

 /-- The historical incorrect whole-fibre predicate, retained only
for a negative regression against the corrected local pullback. -/
def LegacyPulledBackSection {X T R : Type} [TopologicalSpace X] [CommRing R]
    (O : OrientationSystem X R) (f : T → X) (s : ∀ t : T, O.fiber (f t)) : Prop :=
  ∀ t : T, ∃ (V : Opens X) (_ : f t ∈ V) (a : O.openModule.obj V),
    ∀ (t' : T) (h' : f t' ∈ V), s t' = HA.openGerm O.openModule V (f t') h' a

theorem old_constant_on_fiber {X T R : Type} [TopologicalSpace X] [CommRing R]
    (O : OrientationSystem X R) (x : X) (s : T → O.fiber x)
    (hs : LegacyPulledBackSection O (fun _ : T => x) s) (t u : T) : s t = s u := by
  obtain ⟨V,hV,a,ha⟩ := hs t
  exact (ha t hV).trans (ha u hV).symm

theorem local_discrete {X T R : Type} [TopologicalSpace X] [TopologicalSpace T]
    [DiscreteTopology T] [CommRing R] (O : OrientationSystem X R)
    (f : T → X) (s : ∀ t : T, O.fiber (f t)) : IsPulledBackSection O f s := by
  intro t
  obtain ⟨V,hV,a,ha⟩ := HA.Impl.AroundKernel.exists_rep (F := O.openModule) {f t} (s t)
  let W : Opens T := ⟨{t},isOpen_discrete _⟩
  have h (u : W) : f u.val ∈ V := by
    have hu : u.val = t := u.property
    rw [hu]
    exact hV (Set.mem_singleton _)
  refine ⟨W,Set.mem_singleton _,V,h,a,?_⟩
  intro u
  obtain ⟨u,hu⟩ := u
  have he : u = t := hu
  subst u
  exact ha.symm

section BoolSheet
local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩
theorem split_sheet {R X : Type} [CommRing R] [TopologicalSpace X]
    (O : OrientationSystem X R) (x : X) (a b : O.fiber x) (hab : a ≠ b) :
    IsPulledBackSection O (fun _ : Bool => x) (fun t => if t then a else b) ∧
      ¬ LegacyPulledBackSection O (fun _ : Bool => x) (fun t => if t then a else b) := by
  constructor
  · exact local_discrete _ _ _
  · intro h
    have he := old_constant_on_fiber O x (fun t : Bool => if t then a else b) h true false
    exact hab (by simpa using he)
end BoolSheet

/-- Actual finite-group covering atlas over a point. -/
def coverLabels : Labels.{0,0} Unit where
  Γ := fun _ => Multiplicative (ZMod 2)
  E := fun _ => VFC.Rn 0
  ρ := fun _ => 1

local instance (I : Finset Unit) : TopologicalSpace (Gamma coverLabels I) := ⊥
local instance (I : Finset Unit) : DiscreteTopology (Gamma coverLabels I) := ⟨rfl⟩

def coverCharts : Charts.{0,0,0} coverLabels where
  space I := Gamma coverLabels I
  topology := fun _ => inferInstance
  hausdorff := fun _ => inferInstance
  act := fun _ g y => g*y
  act_continuous := by
    intro I g
    letI : TopologicalSpace (Gamma coverLabels I) := ⊥
    letI : DiscreteTopology (Gamma coverLabels I) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  act_one := fun _ _ => one_mul _
  act_mul := fun _ _ _ _ => mul_assoc _ _ _
  coord := fun _ _ _ => 0
  continuous_coord := fun _ _ => continuous_const
  coord_act := by intros; simp [coverLabels]
  foot := fun _ _ => Set.univ
  foot_open := fun _ _ _ => isOpen_univ
  foot_act := fun _ _ _ _ _ _ => Set.mem_univ _
  reg := fun _ => Set.univ
  reg_act := fun _ _ _ _ => Set.mem_univ _
  bd := fun _ => ∅
  bd_closed := fun _ => isClosed_empty
  bd_act := fun _ _ _ hx => hx

local instance (I : Finset Unit) : Group (coverCharts.space I) := inferInstanceAs (Group (Gamma coverLabels I))
local instance (I : Finset Unit) : DiscreteTopology (coverCharts.space I) := ⟨rfl⟩
local instance (a : Unit) : Subsingleton (coverLabels.E a) := inferInstanceAs (Subsingleton (VFC.Rn 0))

theorem cover_zero (I J : Finset Unit) (y : coverCharts.space J) : y ∈ extraZero coverCharts I J :=
  fun _ _ => rfl

def coverTransitions : Footprints coverCharts where
  psi := fun I J h y => ⟨gammaRes coverLabels h y.val,Set.mem_univ _⟩
  cont := by intro I J h; exact continuous_of_discreteTopology
  opn := by intro I J h U hU; exact isOpen_discrete _
  surj := by
    intro I J h x
    refine ⟨⟨gammaExtend coverLabels h x.val,cover_zero I J _⟩,Subtype.ext ?_⟩
    funext a
    change gammaRes coverLabels h (gammaExtend coverLabels h x.val) a = x.val a
    rw [gammaRes_apply,gammaExtend_apply_of_mem coverLabels h _ _ a.property]
  orbit := by
    intro I J h y z
    constructor
    · intro he
      have hr : gammaRes coverLabels h y.val = gammaRes coverLabels h z.val := congrArg Subtype.val he
      refine ⟨z.val*y.val⁻¹, ?_, ?_⟩
      · change gammaRes coverLabels h (z.val*y.val⁻¹) = _
        rw [map_mul,map_inv,hr]
        exact mul_inv_cancel _
      · change (z.val*y.val⁻¹)*y.val = z.val
        simp [mul_assoc]
    · rintro ⟨g,hg,he⟩
      apply Subtype.ext
      change gammaRes coverLabels h y.val = gammaRes coverLabels h z.val
      change @Mul.mul (Gamma coverLabels J) _ g y.val = z.val at he
      have hm := congrArg (gammaRes coverLabels h) he
      have heq : gammaRes coverLabels h g * gammaRes coverLabels h y.val = gammaRes coverLabels h z.val :=
        (map_mul (gammaRes coverLabels h) g (y.val : Gamma coverLabels J)).symm.trans hm
      rw [hg,show gammaOne coverLabels I = 1 from rfl,one_mul] at heq
      exact heq
  equivariant := by intros; exact map_mul _ _ _

theorem coverFoot_iff {I J : Finset Unit} (h : I ⊆ J) (y : coverCharts.space J)
    (x : coverCharts.space I) : Foot coverTransitions I J y x ↔ gammaRes coverLabels h y = x :=
  ⟨fun ⟨_,_,he⟩ => he,fun he => ⟨h,cover_zero I J y,he⟩⟩

private theorem cover_dim (I : Finset Unit) : dimE coverLabels I = 0 := by
  simp [dimE,Labels.dim,coverLabels,VFC.Rn]

def coverBase : Unit ≃ₜ coverCharts.space ∅ where
  toFun := fun _ => 1
  invFun := fun _ => ()
  left_inv := fun _ => rfl
  right_inv := fun g => (Gamma.eq_one_of_empty coverLabels g).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def singletonProjection (I J : Finset Unit) (y : coverCharts.space J) :
    PartialHomeomorph (coverCharts.space J) (VFC.Rn 0 × E coverLabels (J \ I)) where
  toFun := fun _ => 0
  invFun := fun _ => y
  source := {y}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun _ _ => Set.mem_singleton _
  left_inv' := fun _ hx => (Set.mem_singleton_iff.mp hx).symm
  right_inv' := by
    intro x hx
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext a
      exact Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

def coverAtlas : Atlas Unit Unit 0 where
  lab := coverLabels
  charts := coverCharts
  transitions := coverTransitions
  base := coverBase
  compatible := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro I x y
      rw [coverFoot_iff (Finset.Subset.refl I)]
      exact eq_comm
    · intro I J K hij hjk z x
      rw [coverFoot_iff (hij.trans hjk)]
      constructor
      · intro he
        exact ⟨gammaRes coverLabels hjk z,(coverFoot_iff hjk _ _).mpr rfl,
          (coverFoot_iff hij _ _).mpr he⟩
      · rintro ⟨y,hy,hx⟩
        have he := (coverFoot_iff hjk _ _).mp hy
        have he' := (coverFoot_iff hij _ _).mp hx
        rw [← he] at he'
        exact he'
    · intros; rfl
    · intros; rfl
    · intros; exact Set.inter_self _
    · intros; exact Iff.rfl
    · intros; exact Iff.rfl
  reg_open := fun _ => isOpen_univ
  lifts := by
    intro I J h y x p hx
    refine ⟨Set.mem_univ _,Or.inl ⟨0,by simp [cover_dim],singletonProjection I J y,Set.mem_singleton _,?_⟩,?_⟩
    · intro z hz
      exact ⟨rfl,fun h => h⟩
    · intro g hg he
      change @Mul.mul (Gamma coverLabels J) _ g y = y at he
      have hmul : @Mul.mul (Gamma coverLabels J) _ g y = @Mul.mul (Gamma coverLabels J) _ 1 y := he.trans (one_mul _).symm
      exact mul_right_cancel hmul
  covering := fun x => ⟨∅,1,Set.mem_univ _,(coverFoot_iff (Finset.Subset.refl _) _ _).mpr rfl⟩

theorem coverLocallyOrientable : LocallyOrientable coverAtlas :=
  locallyOrientable_of_free coverAtlas (by
    intro I y hy g hg
    change @Mul.mul (Gamma coverLabels I) _ g y.val = y.val at hg
    have hmul : @Mul.mul (Gamma coverLabels I) _ g y.val = @Mul.mul (Gamma coverLabels I) _ 1 y.val := hg.trans (one_mul _).symm
    exact mul_right_cancel hmul)

def I₁ : Finset Unit := {()}

def firstSheet : RegularZero coverAtlas I₁ where
  base := ()
  chart := ⟨(1 : Gamma coverLabels I₁),Set.mem_univ _⟩
  foot := (coverFoot_iff (Finset.empty_subset I₁) _ _).mpr
    (Gamma.eq_one_of_empty coverLabels _)

def secondSheet : RegularZero coverAtlas I₁ where
  base := ()
  chart := ⟨(fun _ => Multiplicative.ofAdd (1 : ZMod 2)),Set.mem_univ _⟩
  foot := (coverFoot_iff (Finset.empty_subset I₁) _ _).mpr
    (Gamma.eq_one_of_empty coverLabels _)

theorem distinctSheets : firstSheet.chart ≠ secondSheet.chart := by
  intro h
  have hv := congrArg Subtype.val h
  have hv' := congrFun (show (1 : Gamma coverLabels I₁) =
      (fun _ => Multiplicative.ofAdd (1 : ZMod 2)) from hv) ⟨(),by simp [I₁]⟩
  change (Multiplicative.ofAdd (0 : ZMod 2)) = Multiplicative.ofAdd 1 at hv'
  exact (by decide : (Multiplicative.ofAdd (0 : ZMod 2)) ≠ Multiplicative.ofAdd 1) hv'

theorem sameBase : (fun z : RegularZero coverAtlas I₁ => z.base) = fun _ => () :=
  funext fun _ => Subsingleton.elim _ _

local instance : DiscreteTopology (coverAtlas.charts.space I₁) := ⟨rfl⟩

/-- The actual regular-zero graph of a genuine locally orientable atlas
has two sheets over the point; the old predicate does not allow independent
local representatives on them. -/
theorem actualAtlasSheetRegression {R : Type} [CommRing R] (O : OrientationSystem Unit R)
    (a b : O.fiber ()) (hab : a ≠ b) :
    ∃ s : ∀ z : RegularZero coverAtlas I₁, O.fiber ((fun _ : RegularZero coverAtlas I₁ => ()) z),
    IsPulledBackSection O (fun _ : RegularZero coverAtlas I₁ => ()) s ∧
      ¬ LegacyPulledBackSection O (fun _ : RegularZero coverAtlas I₁ => ()) s := by
  classical
  let s : RegularZero coverAtlas I₁ → O.fiber () :=
    fun z => if z.chart = firstSheet.chart then a else b
  refine ⟨s,?_,?_⟩
  · intro z
    obtain ⟨V,hV,c,hc⟩ := HA.Impl.AroundKernel.exists_rep (F := O.openModule) {()} (s z)
    let W : Opens (RegularZero coverAtlas I₁) :=
      ⟨(RegularZero.pr₂ coverAtlas I₁) ⁻¹' {z.chart},
        (isOpen_discrete _).preimage (RegularZero.pr₂ coverAtlas I₁).continuous⟩
    refine ⟨W,Set.mem_singleton _,V,fun _ => hV (Set.mem_singleton _),c,?_⟩
    intro t
    have ht : t.val.chart = z.chart := t.property
    change s t.val = _
    unfold s
    rw [ht]
    exact hc.symm
  · intro hs
    have h := old_constant_on_fiber O () s hs firstSheet secondSheet
    exact hab (by simpa [s,distinctSheets.symm] using h)

theorem actualPr1Regression {R : Type} [CommRing R] (O : OrientationSystem Unit R)
    (a b : O.fiber ()) (hab : a ≠ b) :
    ∃ s : ∀ z : RegularZero coverAtlas I₁, O.fiber ((RegularZero.pr₁ coverAtlas I₁) z),
      IsPulledBackSection O (RegularZero.pr₁ coverAtlas I₁) s ∧
      ¬ LegacyPulledBackSection O (RegularZero.pr₁ coverAtlas I₁) s := by
  rw [show (⇑(RegularZero.pr₁ coverAtlas I₁)) = (fun _ => ()) from sameBase]
  exact actualAtlasSheetRegression O a b hab

end ImplicitAtlas.Full.GA.PullbackCounterexample
end
