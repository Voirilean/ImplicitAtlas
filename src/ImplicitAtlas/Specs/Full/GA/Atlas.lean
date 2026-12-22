import ImplicitAtlas.Specs.ChartData
import ImplicitAtlas.Specs.Full.GA.QuotientFootprints

/-! Pardon 3.1.1 (vi)–(x), 3.1.3 and 3.2.1.
Only finite subsets of the index type are used. The ambient atlas is topological. -/

noncomputable section
open scoped ContDiff Manifold
namespace ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

variable {ι : Type} [DecidableEq ι] {L : Labels.{0,0} ι}

/-- The added Kuranishi coordinates, in the actual obstruction representation. -/
def added (C : Charts.{0,0,0} L) (I J : Finset ι) (z : C.space J) : E L (J \ I) :=
  fun a => C.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z

/-- The two projection models of 3.1.1 (ix) and 3.2.1 (ii). The half-space
coordinate is first. The integer equations do not truncate negative dimensions.
At an interior point a chart may always be shrunk away from the closed boundary. -/
def LocalProjection (C : Charts.{0,0,0} L) (d : ℤ) (I J : Finset ι) (y : C.space J) : Prop :=
  (∃ m : ℕ, (m : ℤ) = d + (dimE L I : ℤ) ∧
    ∃ e : PartialHomeomorph (C.space J) (VFC.Rn m × E L (J \ I)),
      y ∈ e.source ∧ ∀ z ∈ e.source, (e z).2 = added C I J z ∧ z ∉ C.bd J) ∨
  (∃ m : ℕ, (m : ℤ) + 1 = d + (dimE L I : ℤ) ∧
    ∃ e : PartialHomeomorph (C.space J) ((Set.Ici (0 : ℝ) × VFC.Rn m) × E L (J \ I)),
      y ∈ e.source ∧ y ∈ C.bd J ∧ ∀ z ∈ e.source, (e z).2 = added C I J z ∧
        (z ∈ C.bd J ↔ (e z).1.1.val = 0))

/-- Pardon 3.1.1 and 3.2.1. The closed base boundary is pulled back along
the specified base homeomorphism. Freeness concerns only the kernel over
regular points, with no hypothesis of freeness for the full chart action. -/
structure Atlas (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ι : Type) [DecidableEq ι] (d : ℤ) where
  lab : Labels.{0,0} ι
  charts : Charts.{0,0,0} lab
  transitions : Footprints charts
  base : X ≃ₜ charts.space ∅
  compatible : Compatible transitions
  reg_open : ∀ I, IsOpen (charts.reg I)
  lifts : ∀ (I J : Finset ι) (h : I ⊆ J) y x,
    Foot transitions I J y x → x ∈ charts.reg I →
    y ∈ charts.reg J ∧ LocalProjection charts d I J y ∧
      ∀ g : Gamma lab J, gammaRes lab h g = gammaOne lab I →
        charts.act J g y = y → g = gammaOne lab J
  covering : ∀ x : X, ∃ (I : Finset ι) (y : charts.space I),
    y ∈ charts.reg I ∧ Foot transitions ∅ I y (base x)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}

namespace Atlas
variable (A : Atlas X ι d)

def boundary : Set X := A.base ⁻¹' A.charts.bd ∅

theorem boundary_closed : IsClosed A.boundary :=
  (A.charts.bd_closed ∅).preimage A.base.continuous

def Boundaryless : Prop := ∀ I, A.charts.bd I = ∅

def regularImage (I : Finset ι) : Set X :=
  {x | ∃ y ∈ A.charts.reg I, Foot A.transitions ∅ I y (A.base x)}

theorem cover (x : X) : ∃ I, x ∈ A.regularImage I := A.covering x

theorem regularImage_open (I : Finset ι) : IsOpen (A.regularImage I) := by
  let h := Finset.empty_subset I
  let U : Set ↥(extraZero A.charts ∅ I) := Subtype.val ⁻¹' A.charts.reg I
  have hu : IsOpen U := (A.reg_open I).preimage continuous_subtype_val
  have ho := A.transitions.opn ∅ I h U hu
  have hs := (A.charts.foot_open ∅ I h).isOpenMap_subtype_val _ ho
  convert hs.preimage A.base.continuous using 1
  ext x
  constructor
  · rintro ⟨y, hy, _, hz, he⟩
    exact ⟨_, ⟨⟨y, hz⟩, hy, rfl⟩, he⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    exact ⟨y.val, hy, h, y.property, he⟩

/-- At a regular point, (ix) with the identity footprint precludes a
negative chart dimension. For a boundary point, the normal direction also counts. -/
theorem regular_dimension (I : Finset ι) (y : A.charts.space I) (hy : y ∈ A.charts.reg I) :
    0 ≤ d + (dimE A.lab I : ℤ) ∧ (y ∈ A.charts.bd I → 1 ≤ d + (dimE A.lab I : ℤ)) := by
  have p := (A.compatible.1 I y y).2 rfl
  have hp := (A.lifts I I (Finset.Subset.refl I) y y p hy).2.1
  rcases hp with ⟨m, hm, e, he, h⟩ | ⟨m, hm, _⟩
  · exact ⟨by omega, fun hbd => False.elim ((h y he).2 hbd)⟩
  · omega

abbrev Regular (I : Finset ι) := ↥(A.charts.reg I)
abbrev Model (I : Finset ι) := VFC.Rn (d + (dimE A.lab I : ℤ)).toNat

def regularAct (I : Finset ι) (g : Gamma A.lab I) (y : A.Regular I) : A.Regular I :=
  ⟨A.charts.act I g y.val, A.charts.reg_act I g y.val y.property⟩

/-- A local smooth product chart on the regular locus of J. The second
coordinate is s_(J∖I), and the first on its zero slice is precisely ψ_IJ.
Thus the slice inherits its smooth structure from the submersion chart. -/
def SmoothFootAt (I J : Finset ι)
    [ChartedSpace (A.Model I) (A.Regular I)] [ChartedSpace (A.Model J) (A.Regular J)]
    (y : A.Regular J) : Prop :=
  ∃ e : PartialHomeomorph (A.Regular J) (A.Regular I × E A.lab (J \ I)),
    y ∈ e.source ∧
    ContMDiffOn 𝓘(ℝ, A.Model J) (𝓘(ℝ, A.Model I).prod 𝓘(ℝ, E A.lab (J \ I))) ∞ e e.source ∧
    ContMDiffOn (𝓘(ℝ, A.Model I).prod 𝓘(ℝ, E A.lab (J \ I))) 𝓘(ℝ, A.Model J) ∞ e.symm e.target ∧
    ∀ z ∈ e.source, (e z).2 = added A.charts I J z.val ∧
      (z.val ∈ extraZero A.charts I J → Foot A.transitions I J z.val (e z).1.val)

/-- Optional smooth structure, Def. 3.1.3. Regular points are the only
points carrying manifold charts. A simultaneous product chart expresses
both the smooth submersion and the local diffeomorphism on its zero fibre. -/
structure SmoothStructure where
  noBoundary : A.Boundaryless
  [charted : ∀ I, ChartedSpace (A.Model I) (A.Regular I)]
  [manifold : ∀ I, IsManifold 𝓘(ℝ, A.Model I) ∞ (A.Regular I)]
  smooth_act : ∀ I (g : Gamma A.lab I),
    ContMDiff 𝓘(ℝ, A.Model I) 𝓘(ℝ, A.Model I) ∞ (A.regularAct I g)
  smooth_obs : ∀ I, ContMDiff 𝓘(ℝ, A.Model I) 𝓘(ℝ, E A.lab I) ∞
    (fun y : A.Regular I => A.charts.obs (Finset.Subset.refl I) y.val)
  smooth_lifts : ∀ I J (y : A.Regular J) x, Foot A.transitions I J y.val x →
    x ∈ A.charts.reg I → A.SmoothFootAt I J y

end Atlas

/-! The boundaryless, trivial group case of the earlier chart data.
We preserve the actual maps, not just an abstract existence statement. -/
namespace Trivial
variable (T : ImplicitAtlas.ChartData ι)

def labels : Labels.{0,0} ι where
  Γ := fun _ => Unit
  E := fun a => VFC.Rn (T.dim a)
  ρ := fun _ =>
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (one_mul _).symm }

omit [DecidableEq ι] in
theorem dim_eq (I : Finset ι) :
    (dimE (labels T) I : ℤ) = ∑ a ∈ I, (T.dim a : ℤ) := by
  simp [dimE, Labels.dim, labels, VFC.Rn]

def charts : Charts.{0,0,0} (labels T) where
  space I := T.space I
  hausdorff := T.haus
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord := T.coord
  continuous_coord := T.continuous_coord
  coord_act _ _ _ _ := rfl
  foot := T.footprint
  foot_open := T.isOpen_footprint
  foot_act _ _ _ _ _ h := h
  reg := T.reg
  reg_act _ _ _ h := h
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ h := h

omit [DecidableEq ι] in
theorem gamma_eq (I : Finset ι) (g : Gamma (labels T) I) : g = gammaOne (labels T) I :=
  funext fun _ => Unit.ext _ _

def transitions (P : ImplicitAtlas.Footprints T) : Footprints (charts T) where
  psi I J h := P.psi I J h
  cont I J h := (P.psi I J h).continuous
  opn I J h := (P.psi I J h).isOpenMap
  surj I J h := (P.psi I J h).surjective
  orbit I J h y z := by
    constructor
    · intro he
      have hval := (P.psi I J h).injective he
      exact ⟨1, by simp [gammaOne], congrArg Subtype.val hval⟩
    · rintro ⟨_, _, hg⟩
      exact congrArg (P.psi I J h) (Subtype.ext hg)
  equivariant _ _ _ _ _ := rfl

theorem projection_iff (I J : Finset ι) (y : T.space J) :
    LocalProjection (charts T) d I J y ↔ ImplicitAtlas.ProjectionAt T d I J y := by
  constructor
  · rintro (⟨m, hm, e, he, hz⟩ | ⟨_, _, _, _, hbd, _⟩)
    · rw [dim_eq] at hm
      exact ⟨m, hm, e, he, fun z h a => congrFun (hz z h).1 a⟩
    · exact False.elim hbd
  · rintro ⟨m, hm, e, he, hz⟩
    left
    rw [dim_eq]
    exact ⟨m, hm, e, he, fun z h => ⟨funext (hz z h), fun hbd => hbd⟩⟩

end Trivial

/-- Embed the earlier boundaryless atlas with trivial group actions. -/
def ofTrivial (B : ImplicitAtlas.Atlas X ι d) : Atlas X ι d where
  lab := Trivial.labels B.charts
  charts := Trivial.charts B.charts
  transitions := Trivial.transitions B.charts B.transitions
  base := B.base
  compatible := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := B.valid.1
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, fun _ _ _ _ _ => Iff.rfl⟩
  reg_open := B.valid.2.1
  lifts I J _ y x p q := by
    obtain ⟨hy, hp⟩ := B.valid.2.2.1 I J y x p q
    exact ⟨hy, (Trivial.projection_iff B.charts I J y).2 hp,
      fun g _ _ => Trivial.gamma_eq B.charts J g⟩
  covering x := B.valid.2.2.2 (B.base x)

theorem ofTrivial_boundaryless (B : ImplicitAtlas.Atlas X ι d) :
    (ofTrivial B).Boundaryless := fun _ => rfl

theorem ofTrivial_foot (B : ImplicitAtlas.Atlas X ι d) (I J : Finset ι) y x :
    Foot (ofTrivial B).transitions I J y x ↔
      ImplicitAtlas.Foot B.charts B.transitions I J y x := Iff.rfl

end ImplicitAtlas.Full.GA
end
