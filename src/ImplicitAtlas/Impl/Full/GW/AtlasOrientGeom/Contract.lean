import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.AnchorTransport

/-!
# Pure-`def` Target Contract Mirror (Part 2): `EquivariantLocalStage` & `AtlasOrientGeomStatement`

Defines `EquivariantLocalModelsAnchored`, `EquivariantLocalStage`, and `AtlasOrientGeomStatement`
using only transparent `def` declarations (zero new `structure`/`inductive`), matching
`src/Targets/XT3_GW_ATLAS_ORIENT_GEOM.lean` by `isDefEq` without importing `Targets.*`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

section EquivariantStage

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(Vertical.locus J β α)]

/-- Purely additive equivariant strengthening of `LocalModelsAnchored` (`SmoothOrientGeometryStages`). -/
def EquivariantLocalModelsAnchored (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J)
    [TopologicalSpace ↥(Vertical.locus J β α)] (m : ℕ) : Prop :=
  let d := Module.finrank ℝ (Coeff α)
  ∃ (k : ℕ) (coeffBasis : Par d ≃ₗ[ℝ] Coeff α)
    (r : ∀ z : ↥(Vertical.locus J β α), Seen z m → ChartOf J β α m)
    (a : ∀ z : ↥(Vertical.locus J β α), Seen z m → ModelAt m d),
    (∀ z h, SmoothOrient.SmoothAt (r z h) z ∧ Anchored z (a z h)) ∧
    ∀ e : ChartOf J β α m, ∀ x, SmoothOrient.SmoothAt e x →
      ∃ (U : Set ↥(Vertical.locus J β α)), U ∈ 𝓝 x ∧ IsPathConnected U ∧
      ∃ (E H : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
        (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : CompleteSpace H)
        (I : ContinuousComplexStruct E) (K : ContinuousComplexStruct H)
        (f : ↥(Vertical.locus J β α) → Fibre m d E H I K),
        ContinuousOn (fun z => (f z).D) U ∧ ContinuousOn (fun z => (f z).C) U ∧
        (∀ q, ContinuousOn (fun z => ((f z).frame q).val) U) ∧
        ∀ z ∈ U,
          ∃ (H0 H1 : Type) (_ : AddCommGroup H0) (_ : Module ℂ H0)
            (_ : AddCommGroup H1) (_ : Module ℂ H1)
            (D₁ : AnchorData (m := m) k coeffBasis H0 H1 z (ModelAt.mk E H I K (f z))),
            (∀ hz : SmoothOrient.SmoothAt e z, ∀ L, Between e (r z ⟨e, hz⟩) z L →
              ∃ D₂ : AnchorData (m := m) k coeffBasis H0 H1 z (a z ⟨e, hz⟩),
                CompatibleAt D₂ D₁ L) ∧
            ∀ (γ : ThickenedMap.Gamma α)
              (T : ↥(Vertical.locus J β α) ≃ₜ ↥(Vertical.locus J β α))
              (_ : ∀ y, (T y).val = γ • y.val)
              (_ : SmoothOrient.SmoothAt e z)
              (hz' : SmoothOrient.SmoothAt (T.symm.toPartialHomeomorph.trans e) (T z))
              (L' : Par m ≃ₗ[ℝ] Par m),
              Between (T.symm.toPartialHomeomorph.trans e)
                (r (T z) ⟨T.symm.toPartialHomeomorph.trans e, hz'⟩) (T z) L' →
              ∃ D₂' : AnchorData (m := m) k coeffBasis H0 H1
                  ⟨γ • z.val, act_mem_locus γ z.2⟩
                  (a (T z) ⟨T.symm.toPartialHomeomorph.trans e, hz'⟩),
                CompatibleAt D₂' (actAnchor D₁ γ) L'

end EquivariantStage

/-- Purely additive equivariant strengthening of `SmoothOrient.IndexFrame.GeometryStages.LocalStage`. -/
def EquivariantLocalStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      (∀ (e f : ChartOf _ β (FinFam data A) m) z, SmoothOrient.SmoothAt e z →
        SmoothOrient.SmoothAt f z → TransitionPoint e f z) →
        EquivariantLocalModelsAnchored _ β (FinFam data A) m))

/-- Card C-b target statement (`isDefEq` with `Targets.XT3_GW_ATLAS_ORIENT_GEOM.AtlasOrientGeomStatement`). -/
def AtlasOrientGeomStatement : Prop :=
  SmoothOrient.ChartExistence →
  EquivariantLocalStage →
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (β : H₂ X) (D : GraphMetrics X) (g n : ℕ), D.DMCompatible → atlas.Holomorphic →
    ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J),
      (∀ I, ChartObligations J β (FinFam data I)) →
      Incidence data β D →
      Gluing data β D →
      ∀ (c : ℤ), FirstChernNumber J β c →
      ∀ τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        (∀ I, @T2Space _ (τ I)) →
        ∀ I : Finset Idx,
          letI := τ I
          letI := paramTopology (FinFam data I)
          let d := Module.finrank ℝ (Coeff (FinFam data I))
          let m := virtualDimension g n (Module.finrank ℝ V) c + (d : ℤ)
          let R := Vertical.locus J β (FinFam data I)
          IsOpen R →
          (∀ x ∈ R, localModel (τ I) ⊤ x ∧ 0 ≤ m) →
          (∀ (Y : Type) [TopologicalSpace Y] (_ : ↥R ≃ₜ Y),
            AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m.toNat) →
          ∃ Y : Type, ∃ _ : TopologicalSpace Y,
            ∃ e : ↥(Vertical.locus J β (FinFam data I)) ≃ₜ Y,
            ∃ f : ∀ x : ↥(e '' Vertical.smoothPart J β (FinFam data I)),
              Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I)) ≃ₗ[ℤ]
                Vertical.localLine (Y := Y) m.toNat x.val,
              Vertical.continuousOrientation m.toNat (e '' Vertical.smoothPart J β (FinFam data I)) f ∧
              ∀ (γ : ThickenedMap.Gamma (FinFam data I))
                (T : C(Y, Y)) (_ : ∀ y : Y, (e.symm (T y)).val = γ • (e.symm y).val)
                (ρ : C(Coeff (FinFam data I), Coeff (FinFam data I)))
                (_ : ∀ u i, ρ u i = (data i.val).obstruction.act (γ i) (u i))
                (x : ↥(e '' Vertical.smoothPart J β (FinFam data I)))
                (hx' : T x.val ∈ e '' Vertical.smoothPart J β (FinFam data I))
                (hmapsY : ∀ y ∈ ({x.val}ᶜ : Set Y), T y ∈ ({T x.val}ᶜ : Set Y))
                (hmapsE : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
                  ρ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))))
                (v : Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I))),
                AN.SingHom.relMap T hmapsY m.toNat (f x v) =
                  f ⟨T x.val, hx'⟩ (AN.SingHom.relMap ρ hmapsE d v)

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
