/-
Statement only (card XT3_FLOER_AUG_BDRY_CORNER_COHERENCE, face half; the product half is
`CornerCoherenceProdStatement`).  Uses `RefValue` of XT3_FLOER_AUG_BDRY_CORNER_TRANSPORT
(AugBoundaryCorner/Transport/Defs.lean).

(CC, face)  Let `σ` be a saturated chain of strata of `X` of length `p = codim (σ 0)` ending at
the top stratum, and `σ'` the chain of `T` which runs through the face strata of `σ` and ends at
the top stratum of `T` (length `p + 1`).  Then the iterated boundary of `ω_T` along `σ'` is the
transport of the iterated boundary of `ω_X` along `σ`, with the sign `-(-1)^{k + gr p}`,
independent of `p`:

  `V = -(-1)^{k + gr p} · cornerSection T σ'`,  `V` the transport of `cornerSection X σ`.

There is no `faceIso` below the top stratum, so `V` is returned by the `∃`.  "Transport" is the
hypothesis of `FaceVirtualValueStatement`: at one interior chart point over `x` the values
referred to `c.Atl (X, σ 0)` and to `c.Atl (T, face (σ 0))` agree.

`p = 0` is (7.2.5) with `Pinned.face_value`.  Longer chains: `d` commutes with the face
homeomorphism (`Pinned.boundary_value` on both sides), no new sign.  Hand check: together with
`CornerValueStatement` on `T` and on `X` this gives the residue identity of
`FaceResidueStatement` with `eps = (-1)^{k + gr p}` for every `p`.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Defs

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryCornerFace

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

/-- `V` (orientation of the face stratum of `T`) is the transport of `v` (orientation of the
stratum `s` of `X`): at some interior chart point over `x` the values of `v`, referred to
`c.Atl (X, s)`, and of `V`, referred to `c.Atl (T, face s)` through the face map, agree. -/
def IsFaceValue (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (s : c.F.X.Strata X)
    (x : ↥(VA.closedStratum (c.subB.atlas X s).baseStrata ⟨s, le_refl s⟩))
    (x' : CornerSpace c.F.toFlowCategoryDiagram T (faceStratum c.F.X d s))
    (v : ↥((c.ω.O X s).fiber x.val)) (V : ↥((c.ω.O T (faceStratum c.F.X d s)).fiber x')) :
    Prop :=
  ∃ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s))
    (y : (closedA c.data X (le_refl s)).Regular I)
    (_ : GA.Foot (closedA c.data X (le_refl s)).transitions ∅ I y.val
      ((closedA c.data X (le_refl s)).base x))
    (hy : y.val ∉ (closedA c.data X (le_refl s)).charts.bd I),
    ∀ (fP : cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s →
        cornerIndex c.F.toFlowCategoryDiagram c.Atl.index T (faceStratum c.F.X d s))
      (mP : ∀ J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s),
        C((closedA c.data X (le_refl s)).charts.space J,
          (c.Atl.atlas T (faceStratum c.F.X d s)).atlas.charts.space (J.image fP))),
      (∀ a, fP a = Resolution.incIdx c.e T (faceStratum c.F.X d s)
        (faceIdx c.subB.index d s a)) →
      (∀ (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s))
        (u : (closedA c.data X (le_refl s)).charts.space J),
        HEq (mP J u) (c.hc T (faceStratum c.F.X d s) (J.image (faceIdx c.subB.index d s))
          (c.data.ident.face d s J u.val))) →
      ∀ (w : GA.ObsLine (closedA c.data X (le_refl s)).lab I c.R)
        (l : GA.interiorLine (closedA c.data X (le_refl s)) I y c.R),
        RefValue (closedA c.data X (le_refl s)) c.R (c.Atl.atlas X s).atlas (c.ω.O X s)
            (c.ω.isOrientation X s) (Resolution.incIdx c.e X s)
            (fun J => ⟨fun u => c.hc X s J u.val,
              (c.hc X s J).continuous.comp continuous_subtype_val⟩)
            x.val ((1 : c.R) ⊗ₜ[ℤ] v) I y hy w l ↔
          RefValue (closedA c.data X (le_refl s)) c.R
            (c.Atl.atlas T (faceStratum c.F.X d s)).atlas (c.ω.O T (faceStratum c.F.X d s))
            (c.ω.isOrientation T (faceStratum c.F.X d s)) fP mP
            x' ((1 : c.R) ⊗ₜ[ℤ] V) I y hy w l

/-- **(CC, face)**: the iterated boundary orientation along the face of a chain is the transport
of the iterated boundary orientation of the chain, with the sign `-(-1)^{k + gr p}`. -/
def CornerCoherenceFaceStatement : Prop :=
  ∀ (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (hT : c.F.X.Supp T) (hX : c.F.X.Supp X)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p) (hσ : σ (Fin.last p) = c.top X hX),
    (σ 0).codim = p →
    ∀ (σ' : BarFlag (c.F.X.Strata T) (p + 1)),
    (∀ k : Fin (p + 1), σ' k.castSucc = faceStratum c.F.X d (σ k)) →
    ∀ (hσ' : σ' (Fin.last (p + 1)) = c.top T hT)
      (x : ↥(VA.closedStratum (c.subB.atlas X (σ 0)).baseStrata ⟨σ 0, le_refl _⟩)),
      (c.subB.atlas X (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩ →
    ∀ (x' : CornerSpace c.F.toFlowCategoryDiagram T (faceStratum c.F.X d (σ 0)))
      (z' : CornerSpace c.F.toFlowCategoryDiagram T (σ' 0)),
      x'.val = c.F.X.toFModuleData.faceMap d x.val.val →
      z'.val = x'.val →
      ∃ V : ↥((c.ω.O T (faceStratum c.F.X d (σ 0))).fiber x'),
        HEq V ((-(SystemLift.eps T d.k.val)) • cornerSection c T hT (p + 1) σ' hσ' z') ∧
        IsFaceValue c d (σ 0) x x' (cornerSection c X hX p σ hσ x.val) V

end ImplicitAtlas.Full.FA.AugBoundaryCornerFace
end
