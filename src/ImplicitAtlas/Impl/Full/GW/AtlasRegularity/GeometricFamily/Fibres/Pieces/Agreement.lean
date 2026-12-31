import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.JetL2

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000


open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (ae_strip_of_ae_period)
variable {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {μ : Measure PlaneCoord} {δ : ℝ} {d : PlaneCoord → ℝ}
    {f g : Raw ι} {J K : Jets ι} {v w : Hilbert ι k μ}

lemma wordCongr (h : f =ᵐ[volume.restrict U] g) (a : List (Fin 2))
    {F : Raw ι} (hf : chartWeakCovWord U 0 a f F) : chartWeakCovWord U 0 a g F := by
  induction a generalizing F with
  | nil => exact h.symm.trans hf
  | cons e a ih =>
    obtain ⟨G, hG, h'⟩ := hf
    exact ⟨G, ih hG, h'⟩

lemma Rep.congr (hv : Rep U δ d f v) (h : EqOn f g U) (ho : IsOpen U) :
    Rep U δ d g v := by
  obtain ⟨J,hJ,he⟩ := hv
  have hae : f =ᵐ[volume.restrict U] g := (ae_restrict_iff' ho.measurableSet).mpr
    (ae_of_all _ (fun _ hx => h hx))
  exact ⟨J,fun a ha => wordCongr hae a (hJ a ha),he⟩

lemma Rep.agreeAE (hm : μ ≤ volume.restrict U) (hf : Rep U δ d f v)
    (hg : Rep U δ d g v) : f =ᵐ[μ] g := by
  obtain ⟨J,hJ,h₁⟩ := hf
  obtain ⟨K,hK,h₂⟩ := hg
  have hf : f =ᵐ[volume.restrict U] J [] := hJ [] (Nat.zero_le k)
  have hg : g =ᵐ[volume.restrict U] K [] := hK [] (Nat.zero_le k)
  filter_upwards [hf.filter_mono (ae_mono hm), hg.filter_mono (ae_mono hm), h₁, h₂]
    with x hfx hgx hx hy
  rw [hfx,hgx]
  funext i
  apply mul_left_cancel₀ (Real.exp_pos (δ * d x)).ne'
  exact congrArg (fun t : Fibre ι k => t 0 Fin.elim0 i) (hx.symm.trans hy)

lemma Rep.agree (ho : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {u : Hilbert ι k (volume.restrict U)} (hf' : Rep U δ d f u) (hg' : Rep U δ d g u) :
    EqOn f g U :=
  Measure.eqOn_open_of_ae_eq (Rep.agreeAE le_rfl hf' hg') ho hf hg

lemma Rep.agreeStrip (r : CylinderRegion) (hf : ContinuousOn f r.strip)
    (hg : ContinuousOn g r.strip) (pf : IsPeriodicIn r f) (pg : IsPeriodicIn r g)
    {u : Hilbert ι k (volume.restrict r.period)}
    (hf' : Rep r.strip δ d f u) (hg' : Rep r.strip δ d g u) : EqOn f g r.strip := by
  have he := Rep.agreeAE (periodLE r) hf' hg'
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ r.isOpen_strip hf hg
  have hall : ∀ᵐ x ∂volume.restrict r.strip, ∀ i, f x i - g x i = 0 := by
    refine ae_all_iff.mpr fun i => ae_strip_of_ae_period
      (r := r) (f := fun y => f y i - g y i) ?_ ?_
    · filter_upwards [pf, pg] with x hx hy
      rw [hx,hy]
    · filter_upwards [he.filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))] with x hx
      rw [hx, sub_self]
  filter_upwards [hall] with x hx using funext fun i => sub_eq_zero.mp (hx i)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
variable {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {μ : Measure PlaneCoord} {δ : ℝ} {d : PlaneCoord → ℝ}
    {f : Raw ι} {J : Jets ι}

def constJet (c : ι → ℝ) : Jets ι
  | [] => fun _ => c
  | _ :: _ => 0

lemma constHasJet (ho : IsOpen U) (c : ι → ℝ) :
    HasCovJet U 0 k (fun _ => c) (constJet c) := by
  intro a ha
  clear ha
  induction a with
  | nil => exact EventuallyEq.rfl
  | cons e w ih =>
    refine ⟨constJet c w, ih, derive_iff.mpr ?_⟩
    intro i
    cases w with
    | nil =>
      simpa [constJet] using
        (extClassical_weak (v := planeDir e) ho (f := fun _ => c i) contDiffOn_const)
    | cons d w =>
      simpa [constJet] using
        (extClassical_weak (v := planeDir e) ho (f := fun _ => (0 : ℝ)) contDiffOn_const)

lemma offset_iff (ho : IsOpen U) (hf : ContinuousOn f U) (hd : Continuous d)
    (hm : μ ≤ volume.restrict U) (c : ι → ℝ) (r : ℝ) :
    (∃ J, HasCovJet U 0 k f J ∧ HasWeightedNormSq μ k δ d (frameNormSq c) (pieceJets c f J) r) ↔
    ∃ v : Hilbert ι k μ, Rep U δ d (fun x => f x - c) v ∧ r = frameNormSq c + ‖v‖ ^ 2 := by
  have he := rep_iff (k := k) (δ := δ) ho (hf.sub (continuousOn_const (c := c))) hd hm
    (r - frameNormSq c)
  have step : (∃ J, HasCovJet U 0 k f J ∧ HasWeightedNormSq μ k δ d (frameNormSq c) (pieceJets c f J) r) ↔
      ∃ J, HasCovJet U 0 k (fun x => f x - c) J ∧
        HasWeightedNormSq μ k δ d 0 (pieceJets 0 (fun x => f x - c) J) (r - frameNormSq c) := by
    constructor
    · rintro ⟨J,hJ,hi,hr⟩
      have hs : HasCovJet U 0 k (fun x => f x - c) (J + constJet (-c)) :=
        fun w hw => wordAdd ho w (hJ w hw) (constHasJet ho (-c) w hw)
      have hjet : pieceJets 0 (fun x => f x - c) (J + constJet (-c)) = pieceJets c f J := by
        funext x j
        cases j with
        | zero => simp [pieceJets]
        | succ j => simp [pieceJets, covTensorNormSq, List.ofFn_succ, constJet]
      refine ⟨_, hs, ?_⟩
      rw [hjet]
      exact ⟨hi,by linarith⟩
    · rintro ⟨J,hJ,hi,hr⟩
      have hs : HasCovJet U 0 k f (J + constJet c) := by
        have h : HasCovJet U 0 k (fun x => (f x - c) + c) (J + constJet c) :=
          fun w hw => wordAdd ho w (hJ w hw) (constHasJet ho c w hw)
        simpa only [sub_add_cancel] using h
      have hjet : pieceJets c f (J + constJet c) = pieceJets 0 (fun x => f x - c) J := by
        funext x j
        cases j with
        | zero => simp [pieceJets]
        | succ j => simp [pieceJets, covTensorNormSq, List.ofFn_succ, constJet]
      refine ⟨_,hs,?_⟩
      rw [hjet]
      exact ⟨hi,by linarith⟩
  rw [step, he]
  exact exists_congr fun v => and_congr_right fun _ => by constructor <;> intro h <;> linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
