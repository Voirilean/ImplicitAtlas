import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTarget

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


namespace Pairing

variable {N E : Type} (br : E × Bool → N) (hi : Function.Injective br)

def paired (x y : N) := x = y ∨ ∃ e v w, br (e,v) = x ∧ br (e,w) = y

def relation (hi : Function.Injective br) : Setoid N where
  r := paired br
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro x y (h|⟨e,v,w,rfl,rfl⟩)
      · exact Or.inl h.symm
      exact Or.inr ⟨e,w,v,rfl,rfl⟩
    rintro x y z (rfl|⟨e,v,w,rfl,rfl⟩) h
    · exact h
    rcases h with rfl|⟨l,u,t,h,rfl⟩
    · exact Or.inr ⟨e,v,w,rfl,rfl⟩
    have hle : l = e := congrArg Prod.fst (hi h)
    subst l
    exact Or.inr ⟨e,v,t,rfl,rfl⟩

abbrev Base := Quotient (relation br hi)
def point (x : N) : Base br hi := Quotient.mk _ x
def node (e : E) := point br hi (br (e,true))

theorem point_eq (x y : N) : point br hi x = point br hi y ↔ paired br x y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := relation br hi) h⟩

theorem node_eq (e : E) (v : Bool) : point br hi (br (e,v)) = node br hi e :=
  (point_eq _ _ _ _).mpr (Or.inr ⟨e,v,true,rfl,rfl⟩)

theorem node_injective : Function.Injective (node br hi) := by
  intro e l h
  rcases (point_eq _ _ _ _).mp h with he|⟨k,v,w,hv,hw⟩
  · exact congrArg Prod.fst (hi he)
  exact (congrArg Prod.fst (hi hv)).symm.trans (congrArg Prod.fst (hi hw))

theorem other {x y : N} (h : point br hi x = point br hi y) (hne : x ≠ y) :
    ∃ e v, br (e,v) = x ∧ br (e,!v) = y := by
  obtain ⟨e,v,w,rfl,rfl⟩ := ((point_eq br hi x y).mp h).resolve_left hne
  have h : w = !v := by cases v <;> cases w <;> first | rfl | exact False.elim (hne rfl)
  exact ⟨e,v,rfl,by rw [h]⟩

theorem small_fibre (x y z : N)
    (h : point br hi x = point br hi y) (h' : point br hi x = point br hi z) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hy : x = y
  · exact Or.inl hy
  by_cases hz : x = z
  · exact Or.inr (Or.inl hz)
  obtain ⟨e,v,rfl,rfl⟩ := other br hi h hy
  obtain ⟨k,w,he,rfl⟩ := other br hi h' hz
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hi he)
  exact Or.inr (Or.inr rfl)

theorem node_set :
    {c | ∃ x y, x ≠ y ∧ point br hi x = c ∧ point br hi y = c} = range (node br hi) := by
  ext c
  constructor
  · rintro ⟨x,y,hxy,rfl,h⟩
    obtain ⟨e,v,rfl,_⟩ := other br hi h.symm hxy
    exact ⟨e,(node_eq br hi e v).symm⟩
  rintro ⟨e,rfl⟩
  exact ⟨br (e,true),br (e,false),fun h => (by decide : true ≠ false) (congrArg Prod.snd (hi h)),
    rfl,node_eq br hi e false⟩

variable [TopologicalSpace N]
theorem quotient_map : Topology.IsQuotientMap (point br hi) := isQuotientMap_quot_mk

def nodal [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ,ℂ) ω N] [Finite E] (hc : ConnectedSpace (Base br hi)) : NodalCurve where
  N := N
  C := Base br hi
  ν := point br hi
  isQuotientMap := quotient_map br hi
  fibre_le_two := small_fibre br hi
  nodes_finite := by rw [node_set];exact finite_range _
  connected := hc

end Pairing

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
