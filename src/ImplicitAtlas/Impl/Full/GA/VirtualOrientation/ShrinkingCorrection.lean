import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Impl.Full.GA.Restriction.Union

noncomputable section
namespace ImplicitAtlas.Full.GA.ShrinkingCorrection
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

section General
variable {ι X : Type} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : ℤ} (A : Atlas X ι d) (Sh : Shrinking A)

theorem foot_iff {I J : Finset ι} (y : Sh.charts.space J) (x : Sh.charts.space I) :
    Foot Sh.transitions I J y x ↔ Foot A.transitions I J y.val x.val := by
  constructor
  · rintro ⟨h,z,he⟩
    exact ⟨h,z,congrArg Subtype.val he⟩
  · rintro ⟨h,z,he⟩
    exact ⟨h,z,Subtype.ext he⟩

theorem diagonal_foot (I : Finset ι) : Sh.charts.foot I I = Set.univ := by
  ext x
  have p := (A.compatible.1 I x.val x.val).mpr rfl
  obtain ⟨h,z,he⟩ := p
  have hm := Sh.maps_to I I h ⟨x.val,z⟩ x.property
  rw [he] at hm
  exact ⟨fun _ => Set.mem_univ _,fun _ => hm⟩

theorem compatible_of_admissible (h : ShrinkAdmissible Sh) :
    Compatible Sh.transitions := by
  refine ⟨?_,?_,?_,diagonal_foot A Sh,h.foot_union,h.foot_inverse,?_⟩
  · intro I x y
    rw [foot_iff,A.compatible.1 I]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  · intro I J K hij hjk z x
    refine ⟨h.intermediate I J K hij hjk z x,?_⟩
    rintro ⟨y,hy,hx⟩
    exact (foot_iff A Sh z x).mpr ((A.compatible.2.1 I J K hij hjk z.val x.val).mpr
      ⟨y.val,(foot_iff A Sh z y).mp hy,(foot_iff A Sh y x).mp hx⟩)
  · intro I J hij y x p a
    exact A.compatible.2.2.1 I J hij y.val x.val ((foot_iff A Sh y x).mp p) a
  · intro I J y x p
    exact A.compatible.2.2.2.2.2.2 I J y.val x.val ((foot_iff A Sh y x).mp p)

theorem valid_iff : ShrinkValid Sh ↔ ShrinkAdmissible Sh := by
  constructor
  · intro h
    exact ⟨fun I J K hij hjk z x => (h.1.2.1 I J K hij hjk z x).mp,
      h.1.2.2.2.2.1,h.1.2.2.2.2.2.1,h.2.1,
      fun I J hij y x p hx => (h.2.2.1 I J hij y x p hx).1,h.2.2.2⟩
  · intro h
    refine ⟨compatible_of_admissible A Sh h,h.regular_open,?_,h.covering⟩
    intro I J hij y x p hx
    obtain ⟨hy,hproj,hfree⟩ := A.lifts I J hij y.val x.val
      ((foot_iff A Sh y x).mp p) (Sh.reg_sub I hx).1
    refine ⟨h.regular_lift I J hij y x p hx,?_,?_⟩
    · exact (localProjection_embed (C₁ := Sh.charts) (C₂ := A.charts) (I := I)
        (Subtype.val : Sh.charts.space J → A.charts.space J)
        ((Sh.space_open J).isOpenEmbedding_subtypeVal) (fun _ => Iff.rfl)
        (fun _ => rfl) y).mp hproj
    · intro g hg hact
      exact hfree g hg (congrArg Subtype.val hact)

/-- Retain all chart spaces and footprints, while specifying any invariant
subfamily of regular points. This exposes exactly which conditions still
need to be checked, rather than assuming every such choice is valid. -/
def regOnly (reg : ∀ I, Set (A.charts.space I))
    (hsub : ∀ I, reg I ⊆ A.charts.reg I)
    (hact : ∀ I (g : Gamma A.lab I) x, x ∈ reg I → A.charts.act I g x ∈ reg I) :
    Shrinking A where
  space := fun _ => Set.univ
  space_open := fun _ => isOpen_univ
  space_act := fun _ _ _ _ => Set.mem_univ _
  space_empty := rfl
  foot := A.charts.foot
  foot_open := A.charts.foot_open
  foot_sub := fun _ _ x hx => ⟨hx,Set.mem_univ _⟩
  foot_act := A.charts.foot_act
  reg := reg
  reg_sub := fun I _ hx => ⟨hsub I hx,Set.mem_univ _⟩
  reg_act := hact
  maps_to := fun _ _ _ _ _ => Subtype.property _
  surj := by
    intro I J h x hx
    obtain ⟨y,hy⟩ := A.transitions.surj I J h ⟨x,hx⟩
    exact ⟨y,Set.mem_univ _,congrArg Subtype.val hy⟩

def badShrink : Shrinking A := regOnly A (fun _ => ∅) (fun _ => Set.empty_subset _)
    (fun _ _ _ hx => hx)

theorem bad_invalid [Nonempty X] : ¬ ShrinkValid (badShrink A) := by
  intro hv
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨I,y,hy,_⟩ := hv.2.2.2 x
  exact hy

theorem bad_not_admissible [Nonempty X] : ¬ ShrinkAdmissible (badShrink A) :=
  fun h => bad_invalid A ((valid_iff A (badShrink A)).mpr h)

theorem regOnly_valid (reg : ∀ I, Set (A.charts.space I))
    (hsub : ∀ I, reg I ⊆ A.charts.reg I)
    (hact : ∀ I (g : Gamma A.lab I) x, x ∈ reg I → A.charts.act I g x ∈ reg I)
    (ho : ∀ I, IsOpen (reg I))
    (hl : ∀ (I J : Finset ι), I ⊆ J → ∀ y x, Foot A.transitions I J y x →
      x ∈ reg I → y ∈ reg J)
    (hc : ∀ x : X, ∃ (I : Finset ι) (y : A.charts.space I),
      y ∈ reg I ∧ Foot A.transitions ∅ I y (A.base x)) :
    ShrinkValid (regOnly A reg hsub hact) := by
  let S := regOnly A reg hsub hact
  apply (valid_iff A S).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro I J K hij hjk z x p
    obtain ⟨y,hy,hx⟩ := (A.compatible.2.1 I J K hij hjk z.val x.val).mp ((foot_iff A S z x).mp p)
    exact ⟨⟨y,Set.mem_univ _⟩,(foot_iff A S _ _).mpr hy,(foot_iff A S _ _).mpr hx⟩
  · intro I J K hij hik
    ext x
    change x.val ∈ A.charts.foot I J ∩ A.charts.foot I K ↔ x.val ∈ A.charts.foot I (J ∪ K)
    rw [A.compatible.2.2.2.2.1 I J K hij hik]
  · intro I J K hjk y x p
    exact A.compatible.2.2.2.2.2.1 I J K hjk y.val x.val ((foot_iff A S y x).mp p)
  · intro I
    exact (ho I).preimage continuous_subtype_val
  · intro I J hij y x p hx
    exact hl I J hij y.val x.val ((foot_iff A S y x).mp p) hx
  · intro x
    obtain ⟨I,y,hy,p⟩ := hc x
    exact ⟨I,⟨y,Set.mem_univ _⟩,hy,(foot_iff A S _ _).mpr p⟩

end General

section Concrete
/-- A genuine point atlas with one redundant zero-dimensional label. -/
def pointLabels : Labels.{0,0} Unit where
  Γ := fun _ => Unit
  E := fun _ => VFC.Rn 0
  ρ := fun _ => 1

def pointCharts : Charts.{0,0,0} pointLabels where
  space := fun _ => Unit
  act := fun _ _ => id
  act_continuous := fun _ _ => continuous_id
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  coord := fun _ _ _ => 0
  continuous_coord := fun _ _ => continuous_const
  coord_act := by intros; simp [pointLabels]
  foot := fun _ _ => Set.univ
  foot_open := fun _ _ _ => isOpen_univ
  foot_act := fun _ _ _ _ _ _ => Set.mem_univ _
  reg := fun _ => Set.univ
  reg_act := fun _ _ _ _ => Set.mem_univ _
  bd := fun _ => ∅
  bd_closed := fun _ => isClosed_empty
  bd_act := fun _ _ _ hx => hx

local instance (I : Finset Unit) : Subsingleton (pointCharts.space I) := inferInstanceAs (Subsingleton Unit)
local instance (a : Unit) : Subsingleton (pointLabels.E a) := inferInstanceAs (Subsingleton (VFC.Rn 0))
local instance (a : Unit) : Subsingleton (pointLabels.Γ a) := inferInstanceAs (Subsingleton Unit)

theorem point_zero (I J : Finset Unit) (y : pointCharts.space J) :
    y ∈ extraZero pointCharts I J := fun _ _ => rfl

def pointTransitions : Footprints pointCharts where
  psi := fun _ _ _ _ => ⟨(),Set.mem_univ _⟩
  cont := fun _ _ _ => continuous_const
  opn := by
    intro I J h U hU
    letI : DiscreteTopology (pointCharts.space I) := inferInstanceAs (DiscreteTopology Unit)
    exact isOpen_discrete _
  surj := fun I J _ x => ⟨⟨(),point_zero I J ()⟩,Subtype.ext (Subsingleton.elim _ _)⟩
  orbit := by
    intro I J h y z
    exact ⟨fun _ => ⟨1,by simp [gammaOne],Subsingleton.elim _ _⟩,
      fun _ => Subsingleton.elim _ _⟩
  equivariant := fun _ _ _ _ _ => Subsingleton.elim _ _

theorem pointFoot (I J : Finset Unit) (h : I ⊆ J) (y : pointCharts.space J)
    (x : pointCharts.space I) : Foot pointTransitions I J y x :=
  ⟨h,point_zero I J y,Subsingleton.elim _ _⟩

theorem point_dim (I : Finset Unit) : dimE pointLabels I = 0 := by
  simp [dimE,Labels.dim,pointLabels,VFC.Rn]

def pointModel (I J : Finset Unit) :
    pointCharts.space J ≃ₜ (VFC.Rn 0 × E pointLabels (J \ I)) where
  toFun := fun _ => 0
  invFun := fun _ => ()
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := by
    intro x
    apply Prod.ext
    · apply Subsingleton.elim
    · funext a
      exact Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def pointAtlas : Atlas Unit Unit 0 where
  lab := pointLabels
  charts := pointCharts
  transitions := pointTransitions
  base := Homeomorph.refl Unit
  compatible := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro I x y
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ => pointFoot I I (Finset.Subset.refl I) y x⟩
    · intro I J K hij hjk z x
      exact ⟨fun _ => ⟨(),pointFoot J K hjk z (),pointFoot I J hij () x⟩,
        fun _ => pointFoot I K (hij.trans hjk) z x⟩
    · intros; rfl
    · intros; rfl
    · intros; exact Set.inter_self _
    · intros; exact Iff.rfl
    · intros; exact Iff.rfl
  reg_open := fun _ => isOpen_univ
  lifts := by
    intro I J h y x p hx
    refine ⟨Set.mem_univ _,Or.inl ⟨0,by simp [point_dim],(pointModel I J).toPartialHomeomorph,?_,?_⟩,?_⟩
    · exact Set.mem_univ _
    · intro z hz
      exact ⟨rfl,fun he => he⟩
    · intro g hg hfix
      funext a
      exact Subsingleton.elim _ _
  covering := fun x => ⟨∅,(),Set.mem_univ _,pointFoot ∅ ∅ (Finset.Subset.refl _) () x⟩

/-- A proper shrinking: discard the empty-label regular locus while
retaining the other chart's regular point and all chart data. -/
def properReg (I : Finset Unit) : Set (pointAtlas.charts.space I) :=
    if I = ∅ then ∅ else Set.univ

theorem properReg_sub (I : Finset Unit) : properReg I ⊆ pointAtlas.charts.reg I :=
  Set.subset_univ _

theorem properReg_act (I : Finset Unit) (g : Gamma pointAtlas.lab I)
    (x : pointAtlas.charts.space I) (hx : x ∈ properReg I) :
    pointAtlas.charts.act I g x ∈ properReg I := hx

def properShrink : Shrinking pointAtlas :=
  regOnly pointAtlas properReg properReg_sub properReg_act

theorem properShrink_valid : ShrinkValid properShrink := by
  apply regOnly_valid pointAtlas properReg properReg_sub properReg_act
  · intro I
    unfold properReg
    split <;> simp
  · intro I J hij y x p hx
    by_cases hJ : J = ∅
    · have hI : I = ∅ := Finset.subset_empty.mp (hJ ▸ hij)
      simp [properReg,hI] at hx
    · simp [properReg,hJ]
  · intro x
    exact ⟨{()},(),by simp [properReg],pointFoot ∅ {()} (Finset.empty_subset _) () x⟩

theorem properShrink_strict : properShrink.reg ∅ ≠ pointAtlas.charts.reg ∅ := by
  intro h
  have hx : () ∈ pointAtlas.charts.reg ∅ := Set.mem_univ _
  rw [← h] at hx
  exact (by simpa [properShrink,regOnly,properReg] using hx)

theorem concrete_bad_not_valid : ¬ ShrinkValid (badShrink pointAtlas) :=
  bad_invalid pointAtlas

end Concrete
end ImplicitAtlas.Full.GA.ShrinkingCorrection
end
