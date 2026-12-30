import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Core
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform


open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
variable {m : FloerModelledDatum T p q k δ} {n : FloerModelledDatum T p r k δ}
  {A : FloerTube q} {P : FloerRealTransport T}
  {S : ConstOrbitSetup m A} {X : Track n}
variable {u v : FloerStage T q q k δ 0} {t : unitInterval}

theorem Core.local (J : Core S X u P)
    (h : (X.γ t).includeData ∈ X.V) (hv : v.includeData ∈ S.Uq) (hv' : v.path = u.path)
    (he : ∀ y : PlaneCoord, |y 1| < 3/2 → (X.γ t).map.outward true y = v.map.outward true y)
    {w : n.W} {f : S.g.W} {ξ : PlaneCoord → T.E}
    {η θ : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hξ : n.src.rel w ξ) (hη : n.tgt.rel (X.op ⟨_,h⟩ w) η)
    (hf : S.g.toTrivialization.srcRef.rel f
      (fun y => (shortSrc S u J.hu y).symm (neckCut98 (y 1) • ξ y)))
    (hθ : S.g.toTrivialization.tgtRef.rel (shortOp S v hv f) θ) :
    ∀ᵐ y : PlaneCoord, neckCut17 (y 1) • η y =
      neckCut17 (y 1) • (shortTgt S u J.hu y).toContinuousLinearMap.comp (θ y) := by
  have hs := pull_physical (a := S.sq) S.g S.D S.hD v hv f hf hθ
  have ht := X.op_physical (X.γ t) h w hξ hη
  let U := {s : ℝ | |s| < 9/8}
  have hu : IsOpen U := isOpen_lt continuous_id.abs continuous_const
  have hk : ∀ s ∈ U, |s| < 3/2 := fun s hs =>
    (show |s| < 9/8 from hs).trans (by norm_num)
  have hp := hs.local_eq ht U hu
    (by rw [X.path,hv']; exact fun s hs => J.hH s (hk s hs))
    (by rw [X.path,hv']; exact fun s hs => J.hJ s (hk s hs))
    (fun y hy => he y (hk _ hy))
    (fun y hy => by
      rw [(J.move h hv hv' y (hk _ hy) (he y (hk _ hy))).1,
        neckCut98_eq_one (show |y 1| < 9/8 from hy).le,one_smul]
      rfl)
  filter_upwards [hp] with y hy
  by_cases hlt : |y 1| < 9/8
  · have hly := hy hlt
    rw [(J.move h hv hv' y (hk _ hlt) (he y (hk _ hlt))).2] at hly
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    have hh : shortTgt S v hv y ((shortTgt S u J.hu y).symm (η y x)) = shortTgt S v hv y (θ y x) :=
      congrArg (fun A : PlaneCoord →L[ℝ] T.E => A x) hly
    exact (shortTgt S u J.hu y).symm_apply_eq.mp ((shortTgt S v hv y).injective hh)
  rw [neckCut17_eq_zero (not_lt.mp hlt),zero_smul,zero_smul]
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
