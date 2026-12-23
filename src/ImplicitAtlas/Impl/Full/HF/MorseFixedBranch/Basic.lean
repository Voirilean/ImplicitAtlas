import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch

noncomputable section
open Set
namespace ImplicitAtlas.Full.HF

variable {T : Type} [TopologicalSpace T]

theorem fixed_eq_circle (a : EQ.Rotation T) (x : T) :
    x ∈ fixedMorseBranch (fun z => a.act (circleModel.symm z)) ↔
      ∀ r : Circle, a.act r x = x := by
  constructor
  · intro h r
    change ∀ z : LoopCircle, a.act (circleModel.symm z) x = x at h
    simpa using h (circleModel r)
  · intro h z
    exact h _

theorem fixed_closed [T2Space T] (a : EQ.Rotation T) :
    IsClosed (fixedMorseBranch (fun z => a.act (circleModel.symm z))) := by
  have h : fixedMorseBranch (fun z => a.act (circleModel.symm z)) =
      ⋂ r : Circle, {x : T | a.act r x = x} := by
    ext x
    simp [fixed_eq_circle]
  rw [h]
  exact isClosed_iInter fun r =>
    isClosed_eq (a.continuous_act.comp (continuous_const.prod_mk continuous_id)) continuous_id

theorem stabilizer_closed [T2Space T] (a : EQ.Rotation T) (x : T) :
    IsClosed (a.stabilizer x : Set Circle) :=
  isClosed_eq (a.continuous_act.comp (continuous_id.prod_mk continuous_const)) continuous_const

theorem moving_stabilizer_proper (a : EQ.Rotation T) (x : T)
    (hx : x ∈ rotatingBranch (fun z => a.act (circleModel.symm z))) :
    a.stabilizer x ≠ ⊤ := by
  intro h
  apply hx
  intro z
  have hm : circleModel.symm z ∈ a.stabilizer x := by rw [h]; trivial
  exact hm

theorem moving_stabilizer_finite [T2Space T] (a : EQ.Rotation T)
    (classification : ProperClosedCircleSubgroupFinite)
    (x : T) (hx : x ∈ rotatingBranch (fun z => a.act (circleModel.symm z))) :
    (a.stabilizer x : Set Circle).Finite :=
  classification _ (stabilizer_closed a x) (moving_stabilizer_proper a x hx)

theorem moving_clopen (a : EQ.Rotation T) (reg : Set T)
    (h : MorseFixedBranchResult a reg) :
    IsOpen (rotatingBranch (fun z => a.act (circleModel.symm z))) ∧
    IsClosed (rotatingBranch (fun z => a.act (circleModel.symm z))) :=
  ⟨h.2.1.isOpen_compl, h.1.isClosed_compl⟩

theorem trivial_fixed :
    fixedMorseBranch (fun z => (EQ.Rotation.trivial T).act (circleModel.symm z)) = univ := by
  ext x
  simp [fixedMorseBranch, EQ.Rotation.trivial]

theorem trivial_moving :
    rotatingBranch (fun z => (EQ.Rotation.trivial T).act (circleModel.symm z)) = ∅ := by
  ext x
  simp [rotatingBranch, EQ.Rotation.trivial]

/-- No openness assertion is made without the same-dimensional corner input.
The fixed locus alone need not have finite stabilizers. -/
theorem fixed_stabilizer_top (a : EQ.Rotation T) (x : T)
    (hx : x ∈ fixedMorseBranch (fun z => a.act (circleModel.symm z))) :
    a.stabilizer x = ⊤ := by
  ext r
  have h := (fixed_eq_circle a x).mp hx r
  change a.act r x = x ↔ r ∈ (⊤ : Subgroup Circle)
  simp [h]

end ImplicitAtlas.Full.HF

