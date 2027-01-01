import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyPieces
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyEnd
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic

/-!
# Source Energy Assembly and Kernel Lifting (`exists_frozen_of_ker`)

Combines `reconstruct_field`, `diskEnergy_reconstructed`, `finiteNeck_openPiece`,
`bubbleEnd_openPiece`, and `Assemble.fromInterior` to lift any kernel element of the
finite-dimensional constraint into `FrozenSubspace w p` with zero weighted source norm error.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
  (LocalChanges Index diskEnergy capsule energy interiorEnergy fromInterior)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

/-! ### 1. Zero-norm lemmas for a.e.-vanishing sections -/

lemma chartWeakDeriv_zero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v 0 0 :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

lemma chartWeakDerivWord_zero_of_ae_zero {U : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] 0) (w : List PlaneCoord) :
    chartWeakDerivWord U w f 0 := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact ⟨0, ih, chartWeakDeriv_zero U v⟩

lemma chartSobolevNormVec_eq_zero_of_ae_zero {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNormVec U k 2 f = 0 := by
  unfold chartSobolevNormVec
  refine Finset.sum_eq_zero fun i _ => ?_
  have hjet : HasChartWeakJet U k 2 (fun y => f y i) (fun _ _ => 0) :=
    fun ab _ => ⟨chartWeakDerivWord_zero_of_ae_zero
      (hf.mono fun y hy => congrFun hy i) _, Memℒp.zero⟩
  have hpow : chartSobolevNormPow U k 2 (fun y => f y i) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    exact (iInf₂_le (fun _ _ => (0 : ℝ)) hjet).trans_eq (by simp [chartJetNormPow])
  simp [chartSobolevNorm, chartSobolevENorm, hpow]

lemma endSobolevNormVec_eq_zero_of_ae_zero {ι : Type} [Fintype ι]
    {r : CylinderRegion} {k : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : f =ᵐ[volume.restrict r.strip] 0) :
    endSobolevNormVec r k f = 0 := by
  unfold endSobolevNormVec
  refine Finset.sum_eq_zero fun i _ => ?_
  have hjet : HasEndWeakJet r k (fun y => f y i) (fun _ _ => 0) :=
    fun ab _ => ⟨chartWeakDerivWord_zero_of_ae_zero
      (hf.mono fun y hy => congrFun hy i) _, by simp⟩
  have hinf : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k (fun y => f y i) G),
      endJetNormPow r k G) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    exact (iInf₂_le (fun _ _ => (0 : ℝ)) hjet).trans_eq (by simp [endJetNormPow])
  simp [endSobolevNorm, hinf]

/-! ### 2. Kernel lifting to `FrozenSubspace w p` -/

variable {I : Context} {g : G I} {p : g.D.P}

lemma exists_frozen_of_ker {w : W g} (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (hc : LocalChanges g p)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    (hnode : ∀ j : {j : Fin g.D.N // p.1 j = 0},
      s.2.1 ⟨(j.1, true), j.2⟩ = s.2.1 ⟨(j.1, false), j.2⟩)
    (htip : ∀ i : Fin g.D.S.stab.ℓ, ∃ l : Fin g.c.m,
      ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
      g.c.pos p l z = g.tip p i ∧
      ∃ v : I.V, v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i)) ∧
        IsPointValue (modelWeightedAtlasData hg hp).S s.1 (.inl l) (g.c.patch p l z)
          (g.frame l z v))
    (hpt : ∀ i : Fin I.r, ∃ l : Fin g.c.m,
      ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
      g.c.pos p l z = w.pts p 0 i ∧
      IsPointValue (modelWeightedAtlasData hg hp).S s.1 (.inl l) (g.c.patch p l z) 0) :
    ∃ ξ : ↥(FrozenSubspace w p),
      srcNorm (modelWeightedAtlasData hg hp).dummyData g.D.k
        (s - (modelWeightedAtlasData hg hp).srcMap w ξ) = 0 := by
  classical
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  obtain ⟨v, ρ, hρ, hcore, hv_end, hv_node, hv_tip, hv_pt⟩ :=
    reconstruct_field (w := w) hg hp hs hnode htip hpt
  have hex : ∀ idx : Index g, ∃ r : ℝ, energy g p idx v r := by
    intro idx
    cases idx with
    | inl l =>
      exact diskEnergy_reconstructed hg hp hs (fun e => ⟨(hρ e).1, (hρ e).2.1⟩) hcore hv_end hc l
    | inr j =>
      change ∃ r, capsule g p j v r
      by_cases hj : p.1 j = 0
      · obtain ⟨r₁, hr₁⟩ := bubbleEnd_openPiece hg hp hs hρ hcore hv_end hc ⟨(j, true), hj⟩
        obtain ⟨r₂, hr₂⟩ := bubbleEnd_openPiece hg hp hs hρ hcore hv_end hc ⟨(j, false), hj⟩
        rw [← hv_node ⟨(j, true), hj⟩] at hr₁
        rw [← hv_node ⟨(j, false), hj⟩] at hr₂
        exact ⟨r₁ + r₂, by simp only [capsule, if_pos hj]; exact ⟨r₁, r₂, hr₁, hr₂, rfl⟩⟩
      · obtain ⟨c, r, hr⟩ := finiteNeck_openPiece hg hp hs
          (fun e => ⟨(hρ e).1, (hρ e).2.1⟩) hcore hv_end hc j hj
        exact ⟨r, by simp only [capsule, if_neg hj]; exact ⟨c, hr⟩⟩
  choose a ha using hex
  have hint : interiorEnergy g p v 0 (‖(0 : g.D.S.E)‖ ^ 2 + ∑ idx, a idx) :=
    ⟨hv_tip, a, ha, rfl⟩
  have hsq : g.SourceSq p v 0 (‖(0 : g.D.S.E)‖ ^ 2 + ∑ idx, a idx) :=
    fromInterior g p hg hp
      ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
      hc v 0 _ hint
  obtain ⟨ξ₀, hfld, hcoeff⟩ := (hsp.1 v 0).mpr ⟨_, hsq⟩
  let ξ : ↥(FrozenSubspace w p) := ⟨ξ₀, hcoeff, fun i => by rw [hfld]; exact hv_pt i⟩
  refine ⟨ξ, ?_⟩
  unfold srcNorm CylindricalEllipticData.puncturedSobolevNorm
  have hcore_zero : ∀ a : A.A,
      chartSobolevNormVec (D.puncturedCore a) g.D.k 2 ((s - A.srcMap w ξ).1 a) = 0 := by
    intro a
    refine chartSobolevNormVec_eq_zero_of_ae_zero ?_
    filter_upwards [(hcore a).2] with y hy
    change s.1 a y - A.srcTriv a ((A.S.chart a).symm y)
        (w.fld p ξ₀ ((g.D.norm p).ν ((A.S.chart a).symm y))) = 0
    rw [hfld, hy, sub_self]
  have hconst_zero : ∀ e : NodeEnd g p,
      ∑ i, |(s - A.srcMap w ξ).2.1 e i| = 0 := by
    intro e
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdiff : (s - A.srcMap w ξ).2.1 e = 0 := by
      change s.2.1 e - g.nodeFrame e.1.1 (w.fld p ξ₀ (g.c.pair p e.1.1 0)) = 0
      rw [hfld, hv_node e, sub_self]
    rw [hdiff]; simp
  have hend_zero : ∀ e : NodeEnd g p,
      endSobolevNormVec (D.endData e).region g.D.k ((s - A.srcMap w ξ).2.2 e) = 0 := by
    intro e
    refine endSobolevNormVec_eq_zero_of_ae_zero ?_
    filter_upwards [(hρ e).2.1, ae_restrict_mem (D.endData e).region.isOpen_strip.measurableSet]
      with y hsy hyS
    change s.2.2 e y -
        Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
          (g.neckField p (w.fld p ξ₀) e.1.1 e.1.2 y -
            g.nodeFrame e.1.1 (w.fld p ξ₀ (g.c.pair p e.1.1 0))) = 0
    rw [hfld, hv_node e, hv_end e y hyS, add_sub_cancel_left]
    have hdist : ((A.endGeom e).direction.region (A.endGeom e).start).distance y = y 1 - 1 := rfl
    rw [hdist, smul_smul, ← Real.exp_add]
    have harg : g.D.δ * (y 1 - 1) + -g.D.δ * (y 1 - 1) = 0 := by ring
    rw [harg, Real.exp_zero, one_smul, hsy, sub_self]
  have h1 : ∑ x : D.A, chartSobolevNormVec (D.puncturedCore x) g.D.k 2 ((s - A.srcMap w ξ).1 x) = 0 :=
    Finset.sum_eq_zero fun x _ => hcore_zero x
  have h2 : ∑ x : D.E, ((∑ i, |(s - A.srcMap w ξ).2.1 x i|) +
      endSobolevNormVec (D.endData x).region g.D.k ((s - A.srcMap w ξ).2.2 x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hconst_zero x, hend_zero x, add_zero]
  change (∑ x : D.A, chartSobolevNormVec (D.puncturedCore x) g.D.k 2 ((s - A.srcMap w ξ).1 x)) +
      (∑ x : D.E, ((∑ i, |(s - A.srcMap w ξ).2.1 x i|) +
        endSobolevNormVec (D.endData x).region g.D.k ((s - A.srcMap w ξ).2.2 x))) = 0
  rw [h1, h2, add_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
