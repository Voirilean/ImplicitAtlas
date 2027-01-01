import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Constraint

/-!
# The cylindrical model (reduction of `INDEX_WEIGHTED`)

`ModelAt w p` isolates the geometric part: the linearization on the frozen subspace of the nearby
domain at `p` is, up to Fredholm maps of the source and of the target, the operator of a cylindrical
elliptic datum (bubble ends at the node preimages of the fibre). The cylindrical Fredholm theory
then gives the Fredholm property (Pardon, arXiv:1309.2370v6, Lemma B.5.2).
-/

noncomputable section
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Weighted
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

variable {I : Context} {g : G I} (w : W g)

/-- A cylindrical elliptic datum modelling the linearization at `p` on the frozen subspace. -/
def ModelAt (p : g.D.P) : Prop :=
  ∃ (n : ℕ) (E : CylindricalEllipticData (Fin n)) (k : ℕ) (δb δm : ℝ),
    E.Admissible k δb δm ∧
      ∀ R : CylindricalFredholmRealization E k δb δm,
        ∃ (S : frozen w p →L[ℝ] R.Xs) (T : (w.f p).H →L[ℝ] R.Xt),
          fredholmCondition S ∧ fredholmCondition T ∧ ∀ x, R.op (S x) = T ((w.f p).D x)

theorem fredholmCondition_of_modelAt {p : g.D.P} (hX : CompleteSpace (w.f p).X)
    (hV : IsClosed (frozen w p : Set (w.f p).X)) (h : ModelAt w p) :
    fredholmCondition ((w.f p).D.comp (frozen w p).subtypeL) := by
  haveI := hX
  haveI : CompleteSpace (frozen w p) := hV.completeSpace_coe
  obtain ⟨n, E, k, δb, δm, hE, hR⟩ := h
  obtain ⟨R⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.cylindrical (Fin n) E k δb δm hE
  obtain ⟨S, T, hS, hT, hcomm⟩ := hR R
  exact fredholmCondition_of_square _ R.op S T hS hT R.fredholm (fun x => hcomm x)

/-- The geometric model at all nearby parameters implies the nearby Fredholm property. -/
theorem nearbyFredholm_of_model
    (h : ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), ModelAt w p) :
    ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D := by
  refine nearbyFredholm_of_frozen fun I g w hg hw => ?_
  have heqs : ∀ᶠ p in 𝓝 (0 : g.D.P), w.EquationAt p := hw.2.2.2.2.2.mono fun _ h => h.2.1
  filter_upwards [h I g w hg hw, eventually_frozen w hg hw.2.2.2.2.1 heqs] with p hp hfr
  exact fredholmCondition_of_modelAt w (hw.1 p) hfr.1 hp

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted
