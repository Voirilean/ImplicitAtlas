import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Impl.Full.GA.QuotientFootprints.Basic

noncomputable section
namespace ImplicitAtlas.Full.GA.FootprintCorrection
set_option synthInstance.maxHeartbeats 1000000

/-- The historical, false quantification is retained only for a negative
regression, not as a required theorem. -/
def LegacyFootprintGeometry : Prop :=
  ∀ (ι : Type) (L : Labels.{0,0} ι) [DecidableEq ι] (C : Charts.{0,0,0} L)
    (P : Footprints C) (I J : Finset ι) (h : I ⊆ J),
    Compatible P ∧ GammaKernelEquiv L h ∧ FootprintQuotientHomeo P h

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

def labels : Labels.{0,0} Unit where
  Γ := fun _ => Unit
  E := fun _ => ℝ
  ρ := fun _ => 1

def charts : Charts.{0,0,0} labels where
  space := fun _ => Bool
  topology := fun _ => inferInstance
  hausdorff := fun _ => inferInstance
  act := fun _ _ => id
  act_continuous := fun _ _ => continuous_id
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  coord := fun _ _ _ => 0
  continuous_coord := fun _ _ => continuous_const
  coord_act := by intros; simp [labels]
  foot := fun _ _ => Set.univ
  foot_open := fun _ _ _ => isOpen_univ
  foot_act := fun _ _ _ _ _ _ => Set.mem_univ _
  reg := fun _ => Set.univ
  reg_act := fun _ _ _ _ => Set.mem_univ _
  bd := fun _ => ∅
  bd_closed := fun _ => isClosed_empty
  bd_act := fun _ _ _ h => h

theorem extraZero_all (I J : Finset Unit) (x : charts.space J) :
    x ∈ extraZero charts I J := fun _ _ => rfl

def rawFootprints (σ : Bool ≃ Bool) : Footprints charts where
  psi := fun I J _ y => ⟨σ y.val, Set.mem_univ _⟩
  cont := by
    intro I J h
    letI : DiscreteTopology (charts.space J) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  opn := by
    intro I J h U hU
    letI : DiscreteTopology (charts.space I) := ⟨rfl⟩
    exact isOpen_discrete _
  surj := by
    intro I J h x
    exact ⟨⟨σ.symm x.val,extraZero_all I J _⟩,Subtype.ext (σ.apply_symm_apply _)⟩
  orbit := by
    intro I J h y z
    constructor
    · intro e
      have hyz : y.val = z.val := σ.injective (congrArg Subtype.val e)
      exact ⟨1,by simp [gammaOne],hyz⟩
    · rintro ⟨_,_,h⟩
      exact Subtype.ext (congrArg σ h)
  equivariant := fun _ _ _ _ _ => rfl

def swapBool : Bool ≃ Bool :=
  ⟨Bool.not,Bool.not,fun b => by cases b <;> rfl,fun b => by cases b <;> rfl⟩

def bad : Footprints charts := rawFootprints swapBool
def good : Footprints charts := rawFootprints (Equiv.refl Bool)

theorem swap_foot : Foot bad ∅ ∅ true false :=
  ⟨Finset.Subset.refl _,extraZero_all _ _ _,rfl⟩

theorem bad_not_compatible : ¬ Compatible bad := by
  intro h
  have hf := (h.1 ∅ false true).mp swap_foot
  cases hf

theorem not_legacy : ¬ LegacyFootprintGeometry := by
  intro h
  exact bad_not_compatible (h Unit labels charts bad ∅ ∅ (Finset.Subset.refl _)).1

theorem good_foot_iff (I J : Finset Unit) (h : I ⊆ J)
    (y : charts.space J) (x : charts.space I) : Foot good I J y x ↔ y = x := by
  constructor
  · rintro ⟨_,_,he⟩
    exact he
  · intro he
    exact ⟨h,extraZero_all I J y,he⟩

theorem good_compatible : Compatible good := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro I x y
    rw [good_foot_iff I I (Finset.Subset.refl I)]
    exact eq_comm
  · intro I J K hIJ hJK z x
    rw [good_foot_iff I K (hIJ.trans hJK)]
    constructor
    · intro h
      exact ⟨x,(good_foot_iff J K hJK _ _).mpr h,
        (good_foot_iff I J hIJ _ _).mpr rfl⟩
    · rintro ⟨y,hy,hx⟩
      exact ((good_foot_iff J K hJK _ _).mp hy).trans
        ((good_foot_iff I J hIJ _ _).mp hx)
  · intros; rfl
  · intro I; rfl
  · intros; exact Set.inter_self _
  · intros; exact Iff.rfl
  · intros; exact Iff.rfl

/-- Both genuine quotient conclusions hold for every raw footprint system.
The corrected aggregate concerns precisely compatible systems. -/
theorem corrected : FootprintGeometry := by
  intro ι L _ C P I J h _
  exact ⟨gammaKernelEquiv h,footprintQuotientHomeo P h⟩

theorem good_quotient (I J : Finset Unit) (h : I ⊆ J) :
    GammaKernelEquiv labels h ∧ FootprintQuotientHomeo good h :=
  corrected Unit labels charts good I J h good_compatible

/-- For a genuine atlas the compatibility is an actual atlas field. -/
theorem atlas_quotient {ι X : Type} [DecidableEq ι] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (I J : Finset ι) (h : I ⊆ J) :
    GammaKernelEquiv A.lab h ∧ FootprintQuotientHomeo A.transitions h :=
  corrected ι A.lab A.charts A.transitions I J h A.compatible

end ImplicitAtlas.Full.GA.FootprintCorrection
end
