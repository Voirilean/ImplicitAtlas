import ImplicitAtlas.Specs.Full.EQ.BorelDress
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation

/-! Pardon §§8.0–8.2. Geometry first, then restrictions on coefficients
on a specified locus. No freeness is imposed by the geometric structure. -/
noncomputable section
open TopologicalSpace
namespace ImplicitAtlas.Full.EQ

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

variable {X : Type} [TopologicalSpace X]

abbrev rotationStab (a : Rotation X) (x : X) := a.stabilizer x

def orbitUnits (R : Type) [CommRing R] (a : Rotation X) (U : Set X) : Prop :=
  ∀ x ∈ U, {t | a.act t x = x}.Finite ∧ IsUnit ((Nat.card ↥{t | a.act t x = x}) : R)

theorem orbitUnits_univ (R : Type) [CommRing R] (a : Rotation X) :
    orbitUnits R a Set.univ ↔ a.IsAlmostFree ∧ ∀ x, IsUnit (a.stabilizerOrder x : R) :=
  ⟨fun h => ⟨fun x => (h x trivial).1, fun x => (h x trivial).2⟩,
   fun h x _ => ⟨h.1 x, h.2 x⟩⟩

theorem orbitUnits_mono (R : Type) [CommRing R] {a : Rotation X} {U V : Set X}
    (h : orbitUnits R a V) (sub : U ⊆ V) : orbitUnits R a U :=
  fun x hx => h x (sub hx)

def chartActionLaws {E Γ S : Type} (a : Rotation X) (g : Γ → X → X)
    (ob : X → E) (reg bd : Set X) (s : X → S) : Prop :=
  ∀ t x, (∀ h, a.act t (g h x) = g h (a.act t x)) ∧ ob (a.act t x) = ob x ∧
    (a.act t x ∈ reg ↔ x ∈ reg) ∧ (a.act t x ∈ bd ↔ x ∈ bd) ∧ s (a.act t x) = s x

def trivialStabOnLine (a : Rotation X) (L : X → Type)
    (f : ∀ x, ↥(rotationStab a x) → L x → L x) : Prop :=
  ∀ x t v, f x t v = v

def Rotation.homeo (a : Rotation X) (t : Circle) : X ≃ₜ X where
  toFun := a.act t
  invFun := a.act t⁻¹
  left_inv x := by rw [← a.act_mul, inv_mul_cancel, a.act_one]
  right_inv x := by rw [← a.act_mul, mul_inv_cancel, a.act_one]
  continuous_toFun := a.continuous_act.comp (continuous_const.prod_mk continuous_id)
  continuous_invFun := a.continuous_act.comp (continuous_const.prod_mk continuous_id)

variable [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d}

/-- Def. 8.2.1. The graph is taken on the actual added-zero locus, with
the kernel quotient already built into the axioms of GA.Footprints. -/
structure CircleAtlas (A : GA.Atlas X ι d) where
  base : Rotation X
  chart : ∀ I, Rotation (A.charts.space I)
  base_eq : IsEquivariant base (chart ∅) A.base
  laws : ∀ I, chartActionLaws (chart I) (A.charts.act I)
    (fun y a => A.charts.coord I a y) (A.charts.reg I) (A.charts.bd I) (fun _ => ())
  foot : ∀ t I J y x, GA.Foot A.transitions I J y x →
    GA.Foot A.transitions I J ((chart J).act t y) ((chart I).act t x)

namespace CircleAtlas
variable (C : CircleAtlas A)

/-- For an atlas already equipped with a stratification, precisely the
additional requirement of 8.2.1. No choice of strata on an unstratified atlas. -/
def preservesStrata {S : Type} (s : ∀ I, A.charts.space I → S) : Prop :=
  ∀ I t y, s I ((C.chart I).act t y) = s I y

theorem chartLaws {S : Type} {s : ∀ I, A.charts.space I → S} (hs : C.preservesStrata s)
    (I : Finset ι) :
    chartActionLaws (C.chart I) (A.charts.act I) (fun y a => A.charts.coord I a y)
      (A.charts.reg I) (A.charts.bd I) (s I) := by
  intro t y
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := C.laws I t y
  exact ⟨h₁,h₂,h₃,h₄,hs I t y⟩

theorem coord (I : Finset ι) (t : Circle) (a : ↥I) (y : A.charts.space I) :
    A.charts.coord I a ((C.chart I).act t y) = A.charts.coord I a y :=
  congrFun (C.laws I t y).2.1 a

theorem reg (I : Finset ι) (t : Circle) (y : A.charts.space I) :
    (C.chart I).act t y ∈ A.charts.reg I ↔ y ∈ A.charts.reg I :=
  (C.laws I t y).2.2.1

theorem bd (I : Finset ι) (t : Circle) (y : A.charts.space I) :
    (C.chart I).act t y ∈ A.charts.bd I ↔ y ∈ A.charts.bd I :=
  (C.laws I t y).2.2.2.1

theorem boundary_iff (t : Circle) (x : X) :
    C.base.act t x ∈ A.boundary ↔ x ∈ A.boundary := by
  change A.base (C.base.act t x) ∈ A.charts.bd ∅ ↔ A.base x ∈ A.charts.bd ∅
  rw [C.base_eq t x]
  exact C.bd _ _ _

theorem extraZero {I J : Finset ι} (t : Circle) {y : A.charts.space J}
    (hy : y ∈ GA.extraZero A.charts I J) :
    (C.chart J).act t y ∈ GA.extraZero A.charts I J :=
  fun a ha => (C.coord J t a y).trans (hy a ha)

theorem psi {I J : Finset ι} (h : I ⊆ J) (t : Circle) (y : ↥(GA.extraZero A.charts I J)) :
    (A.transitions.psi I J h ⟨(C.chart J).act t y.val, C.extraZero t y.property⟩).val =
      (C.chart I).act t (A.transitions.psi I J h y).val := by
  obtain ⟨_, _, e⟩ := C.foot t I J y.val (A.transitions.psi I J h y).val ⟨h,y.property,rfl⟩
  exact e

theorem baseFoot (t : Circle) (I : Finset ι) (y : A.charts.space I) (x : X)
    (p : GA.Foot A.transitions ∅ I y (A.base x)) :
    GA.Foot A.transitions ∅ I ((C.chart I).act t y) (A.base (C.base.act t x)) := by
  rw [C.base_eq t x]
  exact C.foot t _ _ _ _ p

/-- 8.0.1 on the almost-free locus U. The global version takes U = univ. -/
def coefficients (R : Type) [CommRing R] (U : Set X) : Prop :=
  GA.UnitsAt A.lab R ∧ orbitUnits R C.base U

/-- The disjoint fixed part has no finite-stabilizer order requirement. -/
def fixedAndMoving (R : Type) [CommRing R] (F U : Set X) : Prop :=
  IsClosed F ∧ IsClosed U ∧ Disjoint F U ∧ F ∪ U = Set.univ ∧
    (∀ x ∈ F, ∀ t, C.base.act t x = x) ∧ C.base.IsInvariant U ∧ C.coefficients R U

section VA
variable [Fintype ι] (I J : Finset ι)

/-- The obstruction vector and deformation parameters are unchanged. -/
def deformRotation : Rotation ↥(VA.deform A I J) where
  act t p := ⟨(p.val.1, p.val.2.1, (C.chart J).act t p.val.2.2), by
    obtain ⟨y, hy, h⟩ := VA.deform_posFoot A I J p
    refine ⟨VA.deform_subset A I J p, (C.reg _ _ _).mpr (VA.deform_reg A I J p),
      VA.deform_nonneg A I J p, fun a ha => VA.deform_time_zero A I J p ha, ?_,
      _, (C.reg _ _ _).mpr hy, C.foot t _ _ _ _ h⟩
    intro a
    exact (C.coord J t a _).trans (VA.deform_coord A I J p a)⟩
  continuous_act := by
    apply Continuous.subtype_mk
    exact (continuous_snd.subtype_val.fst).prod_mk
      ((continuous_snd.subtype_val.snd.fst).prod_mk ( (C.chart J).continuous_act.comp
        (continuous_fst.prod_mk continuous_snd.subtype_val.snd.snd)))
  act_one p := Subtype.ext (Prod.ext rfl (Prod.ext rfl ((C.chart J).act_one _)))
  act_mul s t p := Subtype.ext (Prod.ext rfl (Prod.ext rfl ((C.chart J).act_mul _ _ _)))

theorem deform_commutes (g : GA.Gamma A.lab Finset.univ) (t : Circle)
    (p : ↥(VA.deform A I J)) :
    (C.deformRotation I J).act t (VA.deformAct A I J g p) =
      VA.deformAct A I J g ((C.deformRotation I J).act t p) :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl ((C.laws J t _).1 _)))

theorem deform_boundary (t : Circle) (p : ↥(VA.deform A I J)) :
    (C.deformRotation I J).act t p ∈ VA.boundaryPart A I J ↔ p ∈ VA.boundaryPart A I J :=
  C.bd J t _

theorem deform_face (i : ι) (t : Circle) (p : ↥(VA.deform A I J)) :
    (C.deformRotation I J).act t p ∈ VA.face A I J i ↔ p ∈ VA.face A I J i := Iff.rfl

theorem deform_supp (K : KSet X) (hK : C.base.IsInvariant K.val) :
    (C.deformRotation I J).IsInvariant (VA.supp A I J K) := by
  rintro t p ⟨h,x,hx,e⟩
  exact ⟨h,_,hK t x hx,C.baseFoot t J _ x e⟩

theorem deformMap_equivariant {I' J' : Finset ι} (hI : I ⊆ I') (hIJ : I' ⊆ J') (hJ : J' ⊆ J) :
    IsEquivariant (C.deformRotation I J) (C.deformRotation I' J')
      (VA.deformMap A I J hI hIJ hJ) := by
  intro t p
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact VA.foot_unique A
    (VA.Foot_deformMap A I J hI hIJ hJ ((C.deformRotation I J).act t p))
    (C.foot t _ _ _ _ (VA.Foot_deformMap A I J hI hIJ hJ p))

end VA
end CircleAtlas
end ImplicitAtlas.Full.EQ
end
