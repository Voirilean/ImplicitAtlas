import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Mean
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Realize

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

lemma targetRealization (kind : PieceKind) (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    Realization (ι := ι) kind.region.strip (OpenPiece false k δ kind) := by
  apply realizePiece false kind hk hδ ⊤
  · exact isClosed_univ
  · intro v f c _
    simp

lemma endRealization (src : Bool) (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    Realization (ι := ι) PieceKind.bubbleEnd.region.strip (OpenPiece src k δ .bubbleEnd) := by
  cases src with
  | false => exact targetRealization _ hk hδ
  | true =>
    refine realizePiece true .bubbleEnd hk hδ (decay ι k δ) (decayClosed hk hδ) ?_
    intro v f c he
    simpa using endMode v c he

lemma neckRealization (src : Bool) (hk : 2 ≤ k) {δ S : ℝ} (hδ : 0 < δ) (hs : 0 < S) :
    Realization (ι := ι) (PieceKind.bubbleNeck S).region.strip
      (OpenPiece src k δ (.bubbleNeck S)) := by
  cases src with
  | false => exact targetRealization _ hk hδ
  | true =>
    let T := midMean (ι := ι) hk hδ hs
    have hc : IsClosed (LinearMap.ker T.toLinearMap : Set (NeckH ι k δ S)) :=
      (show IsClosed ({0} : Set (ι → ℝ)) from isClosed_singleton).preimage T.continuous
    refine realizePiece true (.bubbleNeck S) hk hδ (LinearMap.ker T.toLinearMap) hc ?_
    intro v f c he
    simpa [T] using neckMode hk hδ hs v c he

/-- Pardon B.4.1–3. Local exact norm models, local Sobolev control and jet recovery. -/
theorem Basic.proved : ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Pieces := by
  intro ι _ k hk
  exact ⟨innerRealization hk,fun src _ hδ =>
    ⟨endRealization src hk hδ,fun _ hs => neckRealization src hk hδ hs⟩,
    fun _ _ _ h => innerLocal h, fun _ _ hδ _ _ _ _ _ h => openLocal hδ h, recover⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
