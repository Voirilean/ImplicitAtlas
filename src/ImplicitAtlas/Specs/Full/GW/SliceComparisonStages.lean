import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-!
# Flat Decomposition of `XT3_GW_REG_SLICE` (Pardon B.1.9)

Splits `ImplicitAtlas.Full.GW.AtlasRegularityStages.SliceComparison` into four independent
obligations:
1. `StabilizerExists`: minimal transverse stabilizing divisor (empty and nonempty families);
2. `SliceBuild`: curve patch, relabellings, and assembled cut-off perturbation;
3. `SliceRegular`: moving intersection tracking and `Slice.RegularWith (supported data A B)`;
4. `SliceHomeo`: `Slice.Comparison (τ B) a.classOf` local homeomorphism.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Full.GW.SliceComparisonStages

/-- Stage 1 (Pardon Lemma 9.2.8 & B.1.9): every stable thickened map admits a minimal
transverse stabilizing divisor (covering both nonempty and empty index families). -/
def StabilizerExists : Prop :=
  Statement (fun {E X _ _ _ _ M atlas J g n Idx _} data β _ =>
    ∀ B : Finset Idx, ∀ a : StableThickened J β (FinFam data B),
      Nonempty (Stabilizer a.val))

/-- Stage 2 (Pardon B.1.9): from any minimal stabilizer, construct a B.1 slice on an atlas
curve patch together with relabelling maps and an assembled cut-off nodal perturbation. -/
def SliceBuild : Prop :=
  Statement (fun {E X _ _ _ _ M atlas J g n Idx _} data β _ =>
    ∀ B : Finset Idx, ∀ a : StableThickened J β (FinFam data B),
      Stabilizer a.val →
        ∃ S : Slice a.val, S.Assembled)

/-- Stage 3 (Pardon B.1.8–B.1.9): on any assembled B.1 slice at a point of `zeroLocus` whose
image under `forget` is regular, establish `Slice.RegularWith (supported data A B)`. -/
def SliceRegular : Prop :=
  Statement (fun {E X _ _ _ _ M atlas J g n Idx _} data β _ =>
    (∀ A : Finset Idx, ChartObligations J β (FinFam data A)) →
    ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∀ hs : ForgetStable (data := data) β A B h,
      ∀ a : StableThickened J β (FinFam data B),
        ∀ hx : a.classOf ∈ zeroLocus data β A B,
          forget hs a.classOf hx ∈ locus J β (FinFam data A) →
          ∀ S : Slice a.val, S.Assembled → S.RegularWith (supported data A B))

/-- Stage 4 (Pardon B.1.9): on any assembled, regular B.1 slice, establish the local
homeomorphism `Slice.Comparison (τ B) a.classOf`. -/
def SliceHomeo : Prop :=
  Statement (fun {E X _ _ _ _ M atlas J g n Idx _} data β D =>
    (∀ A : Finset Idx, ChartObligations J β (FinFam data A)) →
    ∀ (c : ℤ), FirstChernNumber J β c → ∀ τ : Spaces data β,
      (∀ A, TopologyFor D (τ A)) → (∀ A, @T2Space _ (τ A)) →
      ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∀ hs : ForgetStable (data := data) β A B h,
        ∀ a : StableThickened J β (FinFam data B),
          ∀ hx : a.classOf ∈ zeroLocus data β A B,
            forget hs a.classOf hx ∈ locus J β (FinFam data A) →
            ∀ S : Slice a.val, S.Assembled → S.RegularWith (supported data A B) →
              S.Comparison (τ B) a.classOf)

end ImplicitAtlas.Full.GW.SliceComparisonStages
