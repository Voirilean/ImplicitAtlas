import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit

/-!
# Remaining three-pillar flat split for `XT3_HAMILTONIAN_FLOER`

After the six geometric/analytic pillars (`XT3_HF_CONTINUATION`, `XT3_HF_CAPPED_GEOMETRY`,
`XT3_HF_GLOBAL_FLOW`, `XT3_HF_NECK_DECAY`, `XT3_HF_TRAJECTORIES`, `XT3_HF_COMPONENTS`) are
completed in mainline, this file decomposes the remaining small-Morse localization and
connected MF-Novikov calculation into three mutually independent flat `PROOF` obligations
with zero shared-witness quantifier inversion:

1. `SmallMorseLocalAll` (`XT3_HF_SMALL_MORSE_LOCAL`): Pardon §§10.5–10.6,
   `HF06SmallMorseLocalStatement (M := M) U J H₀` over any universal Floer curve family `U`.
2. `SmallPointAtlasStep` (`XT3_HF_SMALL_POINT_ATLAS`): Pardon §§10.5–10.6,
   `SmallMorseLocalAll → SmallPointAtlasAll`, establishing
   `HF06SmallPointAtlasStatement (M := M) U Z J H₀`.
3. `ConnectedMFCalcStep` (`XT3_HF_CONNECTED_MF_CALC`): Pardon §§10.2–10.4, §10.7, §8.7.4 &
   Appendix C, `SmallMorseLocalAll → SmallPointAtlasAll → ConnectedCalculationAll`, keeping
   `W : HF08ConnectedArnoldWitness M H` and `∀ J H₀, HF08MFCalculationStatement ...` under the
   same existential witness `W`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.HamiltonianFloerMorseMF

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit

/-- Uncurried small autonomous Morse local contracts over any universal Floer curve `U`
on a connected closed symplectic manifold (Pardon §§10.5–10.6). -/
noncomputable def SmallMorseLocalAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X)
    {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
    {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
    {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
    {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
    {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
    {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
    {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
    [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)),
    (∀ r h, (U r h).IsUniversal) →
    ∀ J H₀, HF06SmallMorseLocalStatement (M := M) U J H₀

/-- Uncurried small autonomous Morse point implicit atlas over any universal Floer curve `U`
on a connected closed symplectic manifold (Pardon §§10.5–10.6). -/
noncomputable def SmallPointAtlasAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X)
    {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
    {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
    {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
    {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
    {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
    {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
    {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
    [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)),
    (∀ r h, (U r h).IsUniversal) →
    ∀ Z J H₀, HF06SmallPointAtlasStatement (M := M) U Z J H₀

/-- Child 2 (`XT3_HF_SMALL_POINT_ATLAS`): small Morse point atlas given local contracts. -/
noncomputable def SmallPointAtlasStep : Prop :=
  SmallMorseLocalAll → SmallPointAtlasAll

/-- Child 3 (`XT3_HF_CONNECTED_MF_CALC`): connected Floer implicit atlas witness and
MF-Novikov calculation given small Morse local contracts and point atlas. -/
noncomputable def ConnectedMFCalcStep : Prop :=
  SmallMorseLocalAll → SmallPointAtlasAll → ConnectedCalculationAll

end ImplicitAtlas.Full.HF.HamiltonianFloerMorseMF
end
