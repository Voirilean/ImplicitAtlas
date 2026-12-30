import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Track
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Pull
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

abbrev shortSrc (S : ConstOrbitSetup m A) (u : FloerStage T q q k δ 0)
    (h : u.includeData ∈ S.Uq) (y : PlaneCoord) : T.E ≃L[ℝ] T.E :=
  S.g.toTrivialization.srcTransport ⟨u.includeData,h⟩ y

abbrev shortTgt (S : ConstOrbitSetup m A) (u : FloerStage T q q k δ 0)
    (h : u.includeData ∈ S.Uq) (y : PlaneCoord) : T.E ≃L[ℝ] T.E :=
  S.g.toTrivialization.tgtTransport ⟨u.includeData,h⟩ y

abbrev shortOp (S : ConstOrbitSetup m A) (u : FloerStage T q q k δ 0)
    (h : u.includeData ∈ S.Uq) : S.g.W →L[ℝ] S.g.Y :=
  S.g.toTrivialization.pull S.D ⟨u.includeData,h⟩

variable {u v : FloerStage T q q k δ 0} {t : unitInterval}

structure Core (S : ConstOrbitSetup m A) (X : Track n) (u : FloerStage T q q k δ 0)
    (P : FloerRealTransport T) : Prop where
  hp : X.g.transport = P
  hg : S.g.transport = P
  hu : u.includeData ∈ S.Uq
  path : u.path = (constOrbitStage m A).path
  hH : ∀ s : ℝ, |s| < 3/2 → n.stage.path.H s = u.path.H s
  hJ : ∀ s : ℝ, |s| < 3/2 → n.stage.path.J s = u.path.J s
  hmap : ∀ y : PlaneCoord, |y 1| < 3/2 → n.stage.map.outward true y = u.map.outward true y
  hcenter : ∀ y : PlaneCoord, |y 1| < 3/2 → X.center.map.outward true y = q.loop (y 0 : FloerTime)

theorem Core.fibers (J : Core S X u P)
    (s : FloerStage T p r k δ R) (h : s.includeData ∈ X.V)
    (hv : v.includeData ∈ S.Uq) (hs : s.path = n.stage.path) (hv' : v.path = u.path)
    (y : PlaneCoord) (hy : |y 1| < 3/2) (he : s.map.outward true y = v.map.outward true y) :
    X.g.toTrivialization.srcTransport ⟨s.includeData,h⟩ y = shortSrc S v hv y ∧
      X.g.toTrivialization.tgtTransport ⟨s.includeData,h⟩ y = shortTgt S v hv y := by
  have hc : X.center.map.outward true y = S.sq.map.outward true y := by
    rw [S.sq_eq]
    exact J.hcenter _ hy
  have hj : X.center.path.J (y 1) = S.sq.path.J (y 1) := by
    rw [X.center_path,S.sq_eq,J.hJ _ hy,J.path]
  constructor
  · apply DFunLike.ext
    intro w
    refine (X.src_eq J.hp s h y w).trans ?_
    rw [hc,he,← J.hg]
    exact (S.g.srcTransport_eq ⟨v.includeData,hv⟩ y w).symm
  · apply DFunLike.ext
    intro w
    refine (X.tgt_eq J.hp s h y w).trans ?_
    rw [hc,he,hj,hs,J.hJ _ hy,← hv',← J.hg]
    exact (S.g.tgtTransport_eq ⟨v.includeData,hv⟩ y w).symm

theorem Core.move (J : Core S X u P)
    (h : (X.γ t).includeData ∈ X.V) (hv : v.includeData ∈ S.Uq) (hv' : v.path = u.path)
    (y : PlaneCoord) (hy : |y 1| < 3/2)
    (he : (X.γ t).map.outward true y = v.map.outward true y) :
    X.src (X.γ t) h y = (shortSrc S u J.hu y).symm.trans (shortSrc S v hv y) ∧
    X.tgt (X.γ t) h y = (shortTgt S u J.hu y).symm.trans (shortTgt S v hv y) := by
  obtain ⟨h₁,h₂⟩ := J.fibers n.stage X.mem J.hu rfl rfl y hy (J.hmap _ hy)
  obtain ⟨h₃,h₄⟩ := J.fibers (X.γ t) h hv (X.path t) hv' y hy he
  unfold Window.src Window.tgt
  rw [h₁,h₂,h₃,h₄]
  exact ⟨rfl,rfl⟩
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
