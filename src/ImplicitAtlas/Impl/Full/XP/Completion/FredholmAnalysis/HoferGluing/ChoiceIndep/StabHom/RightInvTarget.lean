import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target

/-!
# Target Splitting Infrastructure (`StabHom.RightInvTarget`)

Provides:
1. `periodize` and `periodize_ae_eq`: strict `planeDir 0`-periodic representative of any
   `IsPeriodicAE` function.
2. `mkAntiLinear_mem_targetCarrier`: any `v ∈ (componentSpace c).sub` lifts via `mkAntiLinear`
   to an element of `c.targetCarrier` (using `FloerBridge.jField_local` and `FloerBridge.jField_tail`).
3. `target_norm_le_dir1`: by the Bounded Inverse Theorem on a fixed datum `m`, `‖y‖` is uniformly
   controlled by the `∂_s` (`planeDir 1`) component norm
   `c.alongNorm (k - 1) δ (fun z => η z (planeDir 1))`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (Carrier componentSpace component targetSpace targetSpace_sub four_le_pred_order
   mem_targetCarrier_iff targetNorm_component alongNorm_eq_zero alongSet_change)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
  (jField jField_local jField_tail)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Strictly periodic a.e. representative and `mkAntiLinear` membership -/

section AntiLinearLift

/-- Make any function on `PlaneCoord` strictly `1`-periodic in `y 0` via `Int.fract`. -/
def periodize {α : Type*} (f : PlaneCoord → α) (y : PlaneCoord) : α :=
  f (!₂[Int.fract (y 0), y 1])

theorem periodize_periodic {α : Type*} (f : PlaneCoord → α) :
    Function.Periodic (periodize f) (planeDir 0) := by
  intro y
  simp only [periodize]
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  rw [h0, h1, Int.fract_add_one]

private theorem isPeriodicAE_add_int {α : Type*} {f : PlaneCoord → α} (hf : IsPeriodicAE f)
    (n : ℤ) : ∀ᵐ y : PlaneCoord, f (y + (n : ℝ) • planeDir 0) = f y := by
  induction n using Int.induction_on with
  | hz =>
    exact Eventually.of_forall fun y => by simp
  | hp k ih =>
    have hshift : ∀ᵐ y : PlaneCoord,
        f ((y + ((k : ℤ) : ℝ) • planeDir 0) + planeDir 0) = f (y + ((k : ℤ) : ℝ) • planeDir 0) :=
      (measurePreserving_add_right volume (((k : ℤ) : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hf
    filter_upwards [ih, hshift] with y hy1 hy2
    have hadd : y + ((k + 1 : ℤ) : ℝ) • planeDir 0 = (y + ((k : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
      push_cast; module
    rw [hadd, hy2, hy1]
  | hn k ih =>
    have hneg : ∀ᵐ y : PlaneCoord, f (y - planeDir 0) = f y := by
      have hshift : ∀ᵐ y : PlaneCoord,
          f ((y + (-planeDir 0)) + planeDir 0) = f (y + (-planeDir 0)) :=
        (measurePreserving_add_right volume (-planeDir 0)).quasiMeasurePreserving.ae hf
      filter_upwards [hshift] with y hy
      have h1 : y + (-planeDir 0) + planeDir 0 = y := by abel
      have h2 : y + (-planeDir 0) = y - planeDir 0 := by abel
      rw [h1, h2] at hy
      exact hy.symm
    have hshift : ∀ᵐ y : PlaneCoord,
        f ((y + ((-k : ℤ) : ℝ) • planeDir 0) - planeDir 0) = f (y + ((-k : ℤ) : ℝ) • planeDir 0) :=
      (measurePreserving_add_right volume (((-k : ℤ) : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hneg
    filter_upwards [ih, hshift] with y hy1 hy2
    have hadd : y + ((-k - 1 : ℤ) : ℝ) • planeDir 0 = (y + ((-k : ℤ) : ℝ) • planeDir 0) - planeDir 0 := by
      push_cast; module
    rw [hadd, hy2, hy1]

theorem periodize_ae_eq {α : Type*} {f : PlaneCoord → α} (hf : IsPeriodicAE f) :
    ∀ᵐ y : PlaneCoord, periodize f y = f y := by
  have hall : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + (n : ℝ) • planeDir 0) = f y :=
    ae_all_iff.2 fun n => isPeriodicAE_add_int hf n
  filter_upwards [hall] with y hy
  have hpt : !₂[Int.fract (y 0), y 1] = y + (((-⌊y 0⌋ : ℤ) : ℝ)) • planeDir 0 := by
    ext i
    fin_cases i
    · change Int.fract (y 0) = y 0 + ((-⌊y 0⌋ : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 0
      have h0 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
      rw [h0, Int.fract, Int.cast_neg]
      ring
    · change y 1 = y 1 + ((-⌊y 0⌋ : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 1
      have h1 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
      rw [h1]
      ring
  change f (!₂[Int.fract (y 0), y 1]) = f y
  rw [hpt]
  exact hy (-⌊y 0⌋)

/-- Enlarge the cut of an existing `FloerNormChoice` so `jField_tail` applies directly. -/
private theorem exists_jField_normChoice {x : FloerOperatorDatum}
    (c₀ : FloerNormChoice x.raw) :
    ∃ c : FloerNormChoice x.raw,
      (∀ s, c.cut ≤ s → x.raw.path.J s = x.raw.path.plus) ∧
      (∀ s, s ≤ -c.cut → x.raw.path.J s = x.raw.path.minus) ∧
      (∀ (b : Bool) (y : PlaneCoord), c.cut - 1 / 2 ≤ y 1 →
        x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime)) := by
  obtain ⟨R₁, hJp⟩ := Filter.eventually_atTop.mp x.raw.path.atPlus
  obtain ⟨R₂, hJm⟩ := Filter.eventually_atBot.mp x.raw.path.atMinus
  let R_J : ℝ := max R₁ (-R₂)
  let M : ℝ := max (c₀.cut + 1) (max R_J 0)
  have hM0 : 0 ≤ M := le_trans (le_max_right R_J 0) (le_max_right _ _)
  have hin : ∀ b : Bool, x.raw.map.inTube b (c₀.tube b) M := fun b y hy =>
    c₀.inTube b y (by linarith [le_max_left (c₀.cut + 1) (max R_J 0)])
  obtain ⟨c, hcut, htube⟩ := mkAdaptedNormChoice x M hM0 c₀.tube hin
  refine ⟨c, ?_, ?_, ?_⟩
  · intro s hs
    exact (hJp s (by
      have h1 : R₁ ≤ R_J := le_max_left R₁ (-R₂)
      have h2 : R_J ≤ M := (le_max_left R_J 0).trans (le_max_right _ _)
      linarith)).2
  · intro s hs
    exact (hJm s (by
      have h1 : -R₂ ≤ R_J := le_max_right R₁ (-R₂)
      have h2 : R_J ≤ M := (le_max_left R_J 0).trans (le_max_right _ _)
      linarith)).2
  · intro b y hy
    rw [htube]
    exact c₀.inTube b y (by linarith [le_max_left (c₀.cut + 1) (max R_J 0), hcut])

/-- Any section `v ∈ (componentSpace c).sub` lifts via `mkAntiLinear` to an element of
`c.targetCarrier`. -/
theorem mkAntiLinear_mem_targetCarrier {x : FloerOperatorDatum}
    (c : FloerNormChoice x.raw) {v : FloerAlong x.raw}
    (hv : v ∈ (componentSpace c).sub) :
    (fun y => mkAntiLinear (x.raw.path.J (y 1)) (x.raw.liftMap y) (v y)) ∈ c.targetCarrier := by
  obtain ⟨c', hJp, hJm, hin⟩ := exists_jField_normChoice c
  have hv_per : IsPeriodicAE v := hv.1
  let v' : FloerAlong x.raw := periodize v
  have hv'_ae : ∀ᵐ y : PlaneCoord, v' y = v y := periodize_ae_eq hv_per
  have hv'_per : Function.Periodic v' (planeDir 0) := periodize_periodic v
  have hv'_diff : v' - v ∈ (componentSpace c).sub :=
    ((FloerConnectionSection.Model.Seminorm.alongSeminorm x c (x.raw.k - 1)).1 (v' - v)
      (by filter_upwards [hv'_ae] with y hy; simp [Pi.sub_apply, hy])).1
  have hv'_mem_c : v' ∈ (componentSpace c).sub := by
    have heq : v' = (v' - v) + v := by abel
    rw [heq]
    exact (componentSpace c).sub.add_mem hv'_diff hv
  have hsub_c' : v' ∈ (componentSpace c').sub :=
    alongSet_change c c' (x.raw.k - 1) (four_le_pred_order x) (Nat.sub_le _ _) hv'_mem_c
  have hj_loc : x.raw.IsLocalSobolev (x.raw.k - 1) (jField x.raw v') :=
    jField_local x (four_le_pred_order x) (Nat.sub_le _ _) v' hsub_c'.2.1
  have hj_tail : ∀ b : Bool, IsFloerTail (x.raw.k - 1) x.raw.δ c'.cut
      (x.raw.tubeExpr b (c'.tube b) (jField x.raw v')) := fun b =>
    jField_tail x c' (four_le_pred_order x) (Nat.sub_le _ _) hJp hJm hin v' hv'_per
      hsub_c'.2.1 b (hsub_c'.2.2 b)
  have hj_per : IsPeriodicAE (jField x.raw v') :=
    Eventually.of_forall (FloerBridge.jField_periodic x.raw hv'_per)
  have hj_mem_c' : jField x.raw v' ∈ (componentSpace c').sub := ⟨hj_per, hj_loc, hj_tail⟩
  let η' : FloerForms x.raw := fun y => mkAntiLinear (x.raw.path.J (y 1)) (x.raw.liftMap y) (v' y)
  have hη'_mem_c' : η' ∈ c'.targetCarrier := by
    rw [mem_targetCarrier_iff]
    refine ⟨?_, ?_, fun d => ?_⟩
    · refine Eventually.of_forall fun y => ?_
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hpt : x.raw.liftMap (y + planeDir 0) = x.raw.liftMap y := by
        change x.raw.map.u (((y + planeDir 0) 0 : FloerTime), (y + planeDir 0) 1) =
          x.raw.map.u ((y 0 : FloerTime), y 1)
        have h0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
          have : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
          rw [this]
          exact QuotientAddGroup.eq.mpr (by simp [AddSubgroup.mem_zmultiples_iff])
        rw [h0, h1]
      show mkAntiLinear (x.raw.path.J ((y + planeDir 0) 1)) (x.raw.liftMap (y + planeDir 0))
          (v' (y + planeDir 0)) =
        mkAntiLinear (x.raw.path.J (y 1)) (x.raw.liftMap y) (v' y)
      rw [h1, hpt, hv'_per y]
    · exact Eventually.of_forall fun y w => mkAntiLinear_rot (x.raw.path.J (y 1)) (x.raw.liftMap y) (v' y) w
    · fin_cases d
      · change component x 0 η' ∈ (componentSpace c').sub
        have hcomp0 : component x 0 η' = -jField x.raw v' := by
          funext y
          exact mkAntiLinear_dir0 (x.raw.path.J (y 1)) (x.raw.liftMap y) (v' y)
        rw [hcomp0]
        exact (componentSpace c').sub.neg_mem hj_mem_c'
      · change component x 1 η' ∈ (componentSpace c').sub
        have hcomp1 : component x 1 η' = v' := by
          funext y
          exact mkAntiLinear_dir1 (x.raw.path.J (y 1)) (x.raw.liftMap y) (v' y)
        rw [hcomp1]
        exact hsub_c'
  have hη'_mem_c : η' ∈ c.targetCarrier := by
    have hsub := targetSpace_sub (x := x) c' c
    have h1 : η' ∈ (targetSpace c').sub := hη'_mem_c'
    rw [hsub] at h1
    exact h1
  let η : FloerForms x.raw := fun y => mkAntiLinear (x.raw.path.J (y 1)) (x.raw.liftMap y) (v y)
  have hη_diff_ae : ∀ᵐ y : PlaneCoord, (η - η') y = 0 := by
    filter_upwards [hv'_ae] with y hy
    simp [η, η', Pi.sub_apply, hy]
  have hη_diff_mem : η - η' ∈ c.targetCarrier := by
    rw [mem_targetCarrier_iff]
    refine ⟨?_, ?_, fun d => ?_⟩
    · have hsh := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hη_diff_ae
      filter_upwards [hη_diff_ae, hsh] with y hy1 hy2
      rw [hy1, hy2]
    · filter_upwards [hη_diff_ae] with y hy w
      simp [hy]
    · refine ((FloerConnectionSection.Model.Seminorm.alongSeminorm x c (x.raw.k - 1)).1 _ ?_).1
      filter_upwards [hη_diff_ae] with y hy
      simp [component, hy]
  have heq : η = (η - η') + η' := by abel
  change η ∈ c.targetCarrier
  rw [heq]
  exact FloerModels.target_add c hη_diff_mem hη'_mem_c

/-- On any fixed Floer datum `m` and norm choice `c`, `‖y‖` is uniformly controlled by the `∂_s`
(`planeDir 1`) component norm `c.alongNorm (k - 1) δ (fun z => η z (planeDir 1))`. -/
theorem target_norm_le_dir1 {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (c : FloerNormChoice m.stage.includeData.1.raw) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y : m.Y) (η : FloerForms m.stage.includeData.1.raw), m.tgt.rel y η →
        ‖y‖ ≤ C * c.alongNorm (k - 1) δ (fun z => η z (planeDir 1)) := by
  let x := m.stage.includeData.1
  let S := componentSpace c
  obtain ⟨V, _, _, relV, hrelV⟩ := S.exists_realization
  haveI : CompleteSpace V := S.completeSpace hrelV
  obtain ⟨K₁, K₂, hK₁, hK₂, hequiv⟩ := normChoice_equiv_target m c
  -- Build bounded linear bijection `π : m.Y →L[ℝ] V` sending `y` (rep `η`) to `η · (planeDir 1)`
  have hpi_ex : ∀ y : m.Y, ∃ v : V, ∀ η, m.tgt.rel y η → relV v (component x 1 η) := by
    intro y
    obtain ⟨η₀, hη₀⟩ := m.tgt.isRealization.exists_rep y
    have hm₀ : η₀ ∈ c.targetCarrier := by
      have hsub := targetSpace_sub (x := x) m.tgt.choice c
      have h1 : η₀ ∈ (targetSpace m.tgt.choice).sub := m.tgt.isRealization.rep_mem y η₀ hη₀
      rw [hsub] at h1
      exact h1
    have hcomp₀ : component x 1 η₀ ∈ S.sub := (mem_targetCarrier_iff.1 hm₀).2.2 1
    obtain ⟨v, hv⟩ := hrelV.surj (component x 1 η₀) hcomp₀
    refine ⟨v, fun η hη => ?_⟩
    have hae : ∀ᵐ z : PlaneCoord, η z = η₀ z := FloerOperatorBound.target_rep_ae m.tgt hη hη₀
    have hm : η ∈ c.targetCarrier := by
      have hsub := targetSpace_sub (x := x) m.tgt.choice c
      have h1 : η ∈ (targetSpace m.tgt.choice).sub := m.tgt.isRealization.rep_mem y η hη
      rw [hsub] at h1
      exact h1
    have hcomp : component x 1 η ∈ S.sub := (mem_targetCarrier_iff.1 hm).2.2 1
    obtain ⟨v', hv'⟩ := hrelV.surj (component x 1 η) hcomp
    have hdiff_ae : ∀ᵐ z : PlaneCoord, (component x 1 η - component x 1 η₀) z = 0 := by
      filter_upwards [hae] with z hz
      simp [component, Pi.sub_apply, hz]
    have hdiff_rel : relV (v' - v) (component x 1 η - component x 1 η₀) := by
      have h := hrelV.rel_add _ _ _ _ hv' (hrelV.rel_smul (-1) v _ hv)
      rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    have hnorm0 : ‖v' - v‖ = 0 := by
      rw [hrelV.norm_rep _ _ hdiff_rel]
      exact alongNorm_eq_zero hdiff_ae
    have hvv' : v' = v := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    rwa [← hvv']
  choose π hπ using hpi_ex
  let πLin : m.Y →ₗ[ℝ] V :=
    { toFun := π
      map_add' := fun y₁ y₂ => by
        obtain ⟨η₁, hη₁⟩ := m.tgt.isRealization.exists_rep y₁
        obtain ⟨η₂, hη₂⟩ := m.tgt.isRealization.exists_rep y₂
        have h1 := hπ y₁ η₁ hη₁
        have h2 := hπ y₂ η₂ hη₂
        have h12 := hπ (y₁ + y₂) (η₁ + η₂) (m.tgt.isRealization.rel_add _ _ _ _ hη₁ hη₂)
        have hadd := hrelV.rel_add _ _ _ _ h1 h2
        exact hrelV.unique _ _ _ h12 hadd
      map_smul' := fun r y => by
        obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep y
        have h1 := hπ y η hη
        have hr := hπ (r • y) (r • η) (m.tgt.isRealization.rel_smul r _ _ hη)
        have hsm := hrelV.rel_smul r _ _ h1
        exact hrelV.unique _ _ _ hr hsm }
  let πCLM : m.Y →L[ℝ] V :=
    πLin.mkContinuous K₂ fun y => by
      obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep y
      have hv := hπ y η hη
      have h1 : ‖π y‖ = S.nrm (component x 1 η) := hrelV.norm_rep _ _ hv
      have h2 : S.nrm (component x 1 η) ≤ c.targetNorm η := targetNorm_component c η 1
      have h3 : c.targetNorm η ≤ K₂ * ‖y‖ := (hequiv y η hη).2
      exact h1.trans_le (h2.trans h3)
  have hker : LinearMap.ker πCLM.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep y
    have hv := hπ y η hη
    have hnorm0 : ‖π y‖ = 0 := by
      have : π y = 0 := hy
      rw [this, norm_zero]
    have halong0 : c.alongNorm (x.raw.k - 1) x.raw.δ (component x 1 η) = 0 := by
      show S.nrm (component x 1 η) = 0
      rw [← hrelV.norm_rep _ _ hv, hnorm0]
    have hm : η ∈ c.targetCarrier := by
      have hsub := targetSpace_sub (x := x) m.tgt.choice c
      have h1 : η ∈ (targetSpace m.tgt.choice).sub := m.tgt.isRealization.rep_mem y η hη
      rw [hsub] at h1
      exact h1
    have h1_ae : ∀ᵐ z : PlaneCoord, η z (planeDir 1) = 0 :=
      FloerOperatorBound.ae_zero_of_alongNorm c (x.raw.k - 1)
        (by filter_upwards [hm.1] with z hz; exact congrArg (fun L => L (planeDir 1)) hz)
        (hm.2.2 1).1 (hm.2.2 1).2 halong0
    have hη_ae : ∀ᵐ z : PlaneCoord, η z = 0 := by
      filter_upwards [h1_ae, hm.2.1] with z hz1 hanti
      have heq := mkAntiLinear_eq_of_antiLinear (x.raw.path.J (z 1)) (x.raw.liftMap z) (η z) hanti
      rw [← heq, hz1, mkAntiLinear_zero]
    have hzero : m.tgt.rel 0 (0 : FloerForms x.raw) := by
      have h := m.tgt.isRealization.rel_smul 0 y η hη
      simpa using h
    have hrel0 : m.tgt.rel 0 η :=
      m.tgt.ae_rep 0 0 η hzero (by filter_upwards [hη_ae] with z hz; exact hz.symm)
        (m.tgt.isRealization.rep_mem y η hη)
    exact m.tgt.isRealization.unique y 0 η hη hrel0
  have hrange : LinearMap.range πCLM.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    obtain ⟨f, hf⟩ := hrelV.exists_rep v
    have hf_mem : f ∈ S.sub := hrelV.rep_mem v f hf
    let η : FloerForms x.raw := fun z => mkAntiLinear (x.raw.path.J (z 1)) (x.raw.liftMap z) (f z)
    have hη_c : η ∈ c.targetCarrier := mkAntiLinear_mem_targetCarrier c hf_mem
    have hη_mt : η ∈ m.tgt.choice.targetCarrier := by
      have hsub := targetSpace_sub (x := x) c m.tgt.choice
      have h1 : η ∈ (targetSpace c).sub := hη_c
      rw [hsub] at h1
      exact h1
    obtain ⟨y, hy⟩ := m.tgt.isRealization.surj η hη_mt
    refine ⟨y, ?_⟩
    have hcomp1 : component x 1 η = f := by
      funext z
      exact mkAntiLinear_dir1 (x.raw.path.J (z 1)) (x.raw.liftMap z) (f z)
    have h1 := hπ y η hy
    rw [hcomp1] at h1
    exact hrelV.unique _ _ _ h1 hf
  let e : m.Y ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective πCLM hker hrange
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1,
    by linarith [norm_nonneg e.symm.toContinuousLinearMap], fun y η hη => ?_⟩
  have hv := hπ y η hη
  have hnormV : ‖e y‖ = c.alongNorm (k - 1) δ (fun z => η z (planeDir 1)) :=
    hrelV.norm_rep (π y) (component x 1 η) hv
  calc
    ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e y‖ := e.symm.toContinuousLinearMap.le_opNorm (e y)
    _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖e y‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ = (‖e.symm.toContinuousLinearMap‖ + 1) * c.alongNorm (k - 1) δ (fun z => η z (planeDir 1)) := by
          rw [hnormV]

end AntiLinearLift

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget

end
