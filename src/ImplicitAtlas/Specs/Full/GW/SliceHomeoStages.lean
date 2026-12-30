import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages

/-!
# Flat Decomposition of `XT3_GW_REG_SLICE_COMP` (Pardon B.1.9 Local Homeomorphism)

Splits `ImplicitAtlas.Full.GW.SliceComparisonStages.SliceHomeo` into four independent
proof obligations:
1. `SliceHomeoCenter`: `S.center.IsModuliPoint S.input` and center matching;
2. `SliceHomeoFwd`: continuous forward map from an open slice neighborhood to the moduli space;
3. `SliceHomeoBwd`: continuous local inverse from an open moduli neighborhood to the slice;
4. `SliceHomeoInj`: local left-injectivity and global right-uniqueness of `S.Same`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Full.GW.SliceHomeoStages

/-- Common hypothesis wrapper for the four flat sub-obligations of `SliceHomeo`. -/
abbrev Wrap
    (P : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] {M : ClosedSymplectic E X} {atlas : ThickeningAtlas}
      {J : TameJ M} {g n : ℕ} {Idx : Type} [DecidableEq Idx]
      (data : Idx → ThickeningDatum g n atlas J) (β : H₂ X) (_ : GraphMetrics X)
      (_ : Spaces data β) (_ B : Finset Idx)
      (a : StableThickened J β (FinFam data B)) (_ : Slice a.val), Prop) : Prop :=
  Statement (fun {_ _ _ _ _ _ _ _ J _ _ Idx _} data β D =>
    (∀ A : Finset Idx, ChartObligations J β (FinFam data A)) →
    ∀ (c : ℤ), FirstChernNumber J β c → ∀ τ : Spaces data β,
      (∀ A, TopologyFor D (τ A)) → (∀ A, @T2Space _ (τ A)) →
      ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∀ hs : ForgetStable (data := data) β A B h,
        ∀ a : StableThickened J β (FinFam data B),
          ∀ hx : a.classOf ∈ zeroLocus data β A B,
            forget hs a.classOf hx ∈ locus J β (FinFam data A) →
            ∀ S : Slice a.val, S.Assembled → S.RegularWith (supported data A B) →
              P data β D τ A B a S)

/-- Stage 1: the slice center is a moduli point of `S.input` and matches `a.classOf`. -/
def SliceHomeoCenter : Prop :=
  Wrap (fun _ _ _ _ _ _ a S =>
    S.center.IsModuliPoint S.input ∧
    ∀ h : S.center.IsModuliPoint S.input, S.Same ⟨S.center, h⟩ a.classOf)

/-- Stage 2: continuous forward map on an open neighborhood of the slice center. -/
def SliceHomeoFwd : Prop :=
  Wrap (fun {_ _ _ _ _ _ _ _ J _ _ _ _} data β _ τ _ B a S =>
    letI := τ B
    ∀ h : S.center.IsModuliPoint S.input,
      ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
        ∃ fwd : S.Solutions → ThickenedMapSpace J β (FinFam data B),
          ContinuousOn fwd U ∧ fwd ⟨S.center, h⟩ = a.classOf ∧
          ∀ z ∈ U, S.Same z (fwd z))

/-- Stage 3: continuous local inverse on an open neighborhood of `a.classOf`. -/
def SliceHomeoBwd : Prop :=
  Wrap (fun {_ _ _ _ _ _ _ _ J _ _ _ _} data β _ τ _ B a S =>
    letI := τ B
    ∀ h : S.center.IsModuliPoint S.input,
      ∃ V : Set (ThickenedMapSpace J β (FinFam data B)), IsOpen V ∧ a.classOf ∈ V ∧
        ∃ bwd : ThickenedMapSpace J β (FinFam data B) → S.Solutions,
          ContinuousOn bwd V ∧ bwd a.classOf = ⟨S.center, h⟩ ∧
          ∀ y ∈ V, S.Same (bwd y) y)

/-- Stage 4: local left-injectivity and global right-uniqueness of `S.Same`. -/
def SliceHomeoInj : Prop :=
  Wrap (fun {_ _ _ _ _ _ _ _ J _ _ _ _} data β _ _ _ B _ S =>
    ∀ h : S.center.IsModuliPoint S.input,
      (∃ W : Set S.Solutions, IsOpen W ∧ (⟨S.center, h⟩ : S.Solutions) ∈ W ∧
        ∀ z₁ ∈ W, ∀ z₂ ∈ W, ∀ y : ThickenedMapSpace J β (FinFam data B),
          S.Same z₁ y → S.Same z₂ y → z₁ = z₂) ∧
      (∀ z : S.Solutions, ∀ y₁ y₂ : ThickenedMapSpace J β (FinFam data B),
        S.Same z y₁ → S.Same z y₂ → y₁ = y₂))

end ImplicitAtlas.Full.GW.SliceHomeoStages
