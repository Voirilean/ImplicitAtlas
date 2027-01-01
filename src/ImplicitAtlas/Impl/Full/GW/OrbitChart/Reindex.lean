import ImplicitAtlas.Specs.Full.DM.GeometricCurveAtlas
import ImplicitAtlas.Impl.Full.GW.ThickeningDatum.Geometry

/-!
# Reindexing a `CurvePatch` by a permutation of the auxiliary markings

Given `P : DM.CurvePatch g (n + r)` and `σ : Equiv.Perm (Fin r)`, we construct
`reindexPatch P σ : DM.CurvePatch g (n + r)` sharing the exact same base, total space,
projection, nodal geometry, and group action, while permuting the last `r` marking sections
and fibres via `DM.auxIndex n σ`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.GW.OrbitChart

variable {g n r : ℕ}

lemma auxIndex_one : auxIndex (r := r) n 1 = Equiv.refl _ := by
  ext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  rw [auxIndex_apply]
  cases z <;> rfl

lemma auxIndex_mul (σ τ : Equiv.Perm (Fin r)) :
    auxIndex n (σ * τ) = (auxIndex n σ).trans (auxIndex n τ) := by
  ext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  rw [auxIndex_apply, Equiv.trans_apply, auxIndex_apply, auxIndex_apply]
  cases z <;> rfl

lemma auxIndex_inj {σ τ : Equiv.Perm (Fin r)} (h : auxIndex n σ = auxIndex n τ) : σ = τ := by
  have hsymm : σ.symm = τ.symm := by
    refine Equiv.ext fun j => ?_
    have hj := Equiv.congr_fun h (finSumFinEquiv (Sum.inr j))
    rw [auxIndex_apply, auxIndex_apply] at hj
    have hsum := finSumFinEquiv.injective hj
    simpa [Equiv.sumCongr_apply] using hsum
  simpa using congrArg Equiv.symm hsymm

/-- Reindex the `n + r` marking sections of a nodal curve family by `σ : Equiv.Perm (Fin r)`. -/
def reindexFamily {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    (F : NodalCurveFamily B T (n + r)) (σ : Equiv.Perm (Fin r)) :
    NodalCurveFamily B T (n + r) where
  proj := F.proj
  mark i := F.mark (auxIndex n σ i)
  mark_section i s := F.mark_section (auxIndex n σ i) s
  distinct s := (F.distinct s).comp (auxIndex n σ).injective
  proj_continuous := F.proj_continuous
  mark_continuous i := F.mark_continuous (auxIndex n σ i)

/-- The differential geometry of `reindexFamily F σ` is identical to that of `F`. -/
def reindexGeometry {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    {EM HM EC HC : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HM B] [ChartedSpace HC T]
    {F : NodalCurveFamily B T (n + r)} (G : NodalGeometry F IM IC)
    (σ : Equiv.Perm (Fin r)) :
    NodalGeometry (reindexFamily F σ) IM IC where
  base := G.base
  total := G.total
  base_finite := G.base_finite
  total_finite := G.total_finite
  base_hausdorff := G.base_hausdorff
  total_hausdorff := G.total_hausdorff
  projection := G.projection
  sections i := G.sections (auxIndex n σ i)
  marked_smooth i s := G.marked_smooth (auxIndex n σ i) s
  open_smooth := G.open_smooth
  nodes := G.nodes
  norm s :=
    { surface := (G.norm s).surface
      ν := (G.norm s).ν
      continuous := (G.norm s).continuous
      onto := (G.norm s).onto
      unique_lift := (G.norm s).unique_lift
      two_lifts := (G.norm s).two_lifts
      smooth := (G.norm s).smooth
      vertical := (G.norm s).vertical
      immersion := (G.norm s).immersion
      spans := (G.norm s).spans }
  j := G.j
  sq := G.sq
  smooth_j := G.smooth_j
  compatible := G.compatible

/-- Un-reindex an isomorphism `reindex A σ ≃ reindex B σ` back to `A ≃ B`. -/
def unreindexIso {A B : MarkedCurve g (n + r)} (σ : Equiv.Perm (Fin r))
    (e : MarkedCurve.Iso (reindex (n := n) A σ) (reindex (n := n) B σ)) :
    MarkedCurve.Iso A B where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := by
    obtain ⟨j, rfl⟩ := (auxIndex n σ).surjective i
    exact e.hom_mark j

/-- Reindex a `CurvePatch g (n + r)` by permuting its last `r` markings via `σ`. -/
def reindexPatch (P : CurvePatch g (n + r)) (σ : Equiv.Perm (Fin r)) :
    CurvePatch g (n + r) where
  B := P.B
  topB := P.topB
  chartsB := P.chartsB
  analyticB := P.analyticB
  T := P.T
  topT := P.topT
  chartsT := P.chartsT
  analyticT := P.analyticT
  F := reindexFamily P.F σ
  geom := reindexGeometry P.geom σ
  hol := P.hol
  proper := P.proper
  sections i := P.sections (auxIndex n σ i)
  obj b := reindexStable (P.obj b) σ
  realise b := P.realise b
  mark b i := P.mark b (auxIndex n σ i)
  norm b := P.norm b
  descent b z := P.descent b z
  G := P.G
  grp := P.grp
  fin := P.fin
  baseAction := P.baseAction
  totalAction := P.totalAction
  actB := P.actB
  actT := P.actT
  equivariant := P.equivariant
  lift γ b := reindexIso σ (P.lift γ b)
  transport γ b x := P.transport γ b x
  full b c e := P.full b c (unreindexIso σ e)

/-- Reindexing preserves `WT.HolomorphicPatch`. -/
theorem holomorphic_reindexPatch (P : CurvePatch g (n + r)) (hP : WT.HolomorphicPatch P)
    (σ : Equiv.Perm (Fin r)) : WT.HolomorphicPatch (reindexPatch P σ) :=
  hP

end ImplicitAtlas.Impl.Full.GW.OrbitChart
