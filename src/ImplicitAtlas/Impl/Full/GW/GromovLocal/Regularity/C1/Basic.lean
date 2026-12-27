import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Local
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Cauchy

/-!
# `C¹` regularity at a puncture

The planar singular integral operators of the smoothness step are plugged into
`Local.of_ops`.
-/

noncomputable section
set_option maxSynthPendingDepth 3

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic

open Core

theorem adm_to {n : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {w : ℂ → Cn n} {D : ℝ}
    (h : Core.Adm α w D) : Smooth.Adm α w D 1 :=
  { pos := hα
    lt_one := hα1
    one_le := le_rfl
    hol := { nonneg := h.nonneg, bound := h.bound, holder := h.holder }
    supp := h.supp }

def ops (n : ℕ) : Core.Ops n where
  T := (Smooth.cauchyOps n).T
  S := (Smooth.cauchyOps n).S
  deriv _ hα hα1 _ _ h :=
    ⟨(Smooth.cauchyOps n).contDiff (adm_to hα hα1 h),
      (Smooth.cauchyOps n).pd_one (adm_to hα hα1 h),
      (Smooth.cauchyOps n).pd_I (adm_to hα hα1 h)⟩
  holder α hα hα1 := by
    obtain ⟨K, hK, h⟩ := (Smooth.cauchyOps n).S_bound α 1 hα hα1 le_rfl
    exact ⟨K, hK, fun w D hw => ⟨(h w D (adm_to hα hα1 hw)).bound,
      (h w D (adm_to hα hα1 hw)).holder⟩⟩
  add α hα hα1 w w' D D' hw hw' z := by
    have hneg : Core.Adm α (fun x => (-1 : ℝ) • w' x) D' :=
      ⟨fun x => by simpa using hw'.bound x,
        fun x y => by
          rw [← smul_sub, norm_smul]
          simpa using hw'.holder x y,
        fun x hx => by rw [hw'.supp x hx, smul_zero]⟩
    have e : (fun y => w y + w' y) = fun x => w x - (-1 : ℝ) • w' x := by
      funext x
      rw [neg_one_smul, sub_neg_eq_add]
    rw [e, (Smooth.cauchyOps n).S_sub (adm_to hα hα1 hw) (adm_to hα hα1 hneg),
      (Smooth.cauchyOps n).S_smul (adm_to hα hα1 hw'), neg_one_smul, sub_neg_eq_add]
  decay α hα hα1 w D h := by
    obtain ⟨K, hK⟩ := (Smooth.cauchyOps n).decay (adm_to hα hα1 h)
    exact ⟨K, fun z hz => hK z (by linarith)⟩
  energy := (Smooth.cauchyOps n).l2

theorem proved : ImplicitAtlas.Full.GW.PunctureRegularityC1 :=
  Local.of_ops fun n => ⟨ops n⟩

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic
