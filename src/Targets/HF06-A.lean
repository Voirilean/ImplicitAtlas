import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
noncomputable section
namespace ImplicitAtlas.Full.HF
example {T : Type} (rot : LoopCircle → T → T) (x:T) :
    x ∈ rotatingBranch rot ↔ ¬ ∀ z, rot z x = x := Iff.rfl
example {T : Type} (rot : LoopCircle → T → T) :
    rotatingBranch rot = (fixedMorseBranch rot)ᶜ := rfl
example {M : Type} (H₀ : M → ℝ) (ε : ℝ) (x : M) : smallMorse H₀ ε x = ε * H₀ x := rfl
example {M : Type} (crit : Set M) (PiCap : Type) : morseGenerator crit PiCap = (↥crit × PiCap) := rfl
example {T : Type} [TopologicalSpace T] (a : EQ.Rotation T) (reg : Set T) :
    MorseFixedBranchResult a reg ↔
    IsOpen (fixedMorseBranch (fun z => a.act (circleModel.symm z))) ∧
    IsClosed (fixedMorseBranch (fun z => a.act (circleModel.symm z))) ∧
    fixedMorseBranch (fun z => a.act (circleModel.symm z)) ⊆ reg ∧
    ∀ x ∈ rotatingBranch (fun z => a.act (circleModel.symm z)),
      (a.stabilizer x : Set Circle).Finite := Iff.rfl
end ImplicitAtlas.Full.HF
end
