import ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.Projections

/-! Temporary refutation check: `VA.VirtualCycle` is false, witnessed by the empty atlas of
virtual dimension `-1`, for which no `n : ℕ` can be the dimension of `X_{∅,∅,𝒜}`. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Refute

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

def lab : GA.Labels.{0,0} Empty where
  Γ := fun a => a.elim
  group := fun a => a.elim
  finiteGroup := fun a => a.elim
  E := fun a => a.elim
  normed := fun a => a.elim
  normedSpace := fun a => a.elim
  finiteDimensional := fun a => a.elim
  ρ := fun a => a.elim

def ch : GA.Charts.{0,0,0} lab where
  space _ := Empty
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord _ a := a.val.elim
  continuous_coord _ a := a.val.elim
  coord_act _ a := a.val.elim
  foot _ _ := ∅
  foot_open _ _ _ := isOpen_empty
  foot_act _ _ _ _ _ h := h
  reg _ := ∅
  reg_act _ _ _ h := h
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ h := h

instance (I J : Finset Empty) : IsEmpty ↥(GA.extraZero ch I J) := ⟨fun y => Empty.elim y.val⟩
instance (I J : Finset Empty) : IsEmpty ↥(ch.foot I J) := ⟨fun y => Empty.elim y.val⟩

def tr : GA.Footprints ch where
  psi I J _ y := isEmptyElim y
  cont _ _ _ := continuous_iff_continuousAt.2 fun y => isEmptyElim y
  opn I J _ U _ := by
    rw [Set.eq_empty_of_isEmpty (_ '' U)]
    exact isOpen_empty
  surj _ _ _ x := isEmptyElim x
  orbit _ _ _ y _ := isEmptyElim y
  equivariant _ _ _ _ y := isEmptyElim y

def atl : GA.Atlas Empty Empty (-1) where
  lab := lab
  charts := ch
  transitions := tr
  base := Homeomorph.refl Empty
  compatible := by
    refine ⟨fun _ x => Empty.elim x, fun _ _ _ _ _ z => Empty.elim z, fun _ _ _ y => Empty.elim y,
      fun I => ?_, fun I J K _ _ => ?_, fun _ _ _ _ y => Empty.elim y, fun _ _ y => Empty.elim y⟩
    · exact Set.eq_univ_of_forall fun x => Empty.elim x
    · exact Set.inter_self _
  reg_open _ := isOpen_empty
  lifts _ _ _ y := Empty.elim y
  covering x := Empty.elim x

theorem not_manifold :
    ¬ ImplicitAtlas.Full.VA.DeformationManifoldStatement (A := atl) ∅ ∅ := by
  rintro ⟨n, H, hs, hr, I₀, C, hn, _⟩
  have h0 : GA.dimE atl.lab Finset.univ = 0 := by
    simp [GA.dimE, Finset.univ_eq_empty]
  rw [h0] at hn
  simp at hn

theorem not_virtualCycle : ¬ ImplicitAtlas.Full.VA.VirtualCycle := fun h =>
  not_manifold (h.deformationManifold atl ∅ ∅)

end ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Refute
end

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Refute.not_virtualCycle
