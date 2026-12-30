import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Move
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

structure Allows (c C G R b ε ρ : ℝ) : Prop where
  hc : 0 < c
  hC : 0 ≤ C
  hG : 0 ≤ G
  hR : 0 ≤ R
  hε : 0 < ε
  hb : ε * b ≤ 1/2
  split : ρ * R ≤ 1/2
  pre : 2 * C * (G * (2 * (ε * b))) ≤ (c / 2) / 16
  residual : 2 * C * (2 * R * (ρ * G + ε)) ≤ (c / 2) / 16

private theorem tiny {f : ℝ → ℝ} (hc : Continuous f) (hf : f 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ≤ r :=
  ((hc.tendsto _).mono_left nhdsWithin_le_nhds).eventually
    (ge_mem_nhds (by rwa [hf]))

theorem exists_allows {c C G R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (b M : ℝ) : ∃ ε : ℝ, Allows c C G R b ε (M * ε) := by
  have ha : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * b ≤ 1/2 := tiny (by fun_prop) (by simp) (by norm_num)
  have hd : ∀ᶠ x in 𝓝[>] (0 : ℝ), M * x * R ≤ 1/2 := tiny (by fun_prop) (by simp) (by norm_num)
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), 2 * C * (G * (2 * (x * b))) ≤ (c / 2) / 16 :=
    tiny (by fun_prop) (by simp) (by positivity)
  have hf : ∀ᶠ x in 𝓝[>] (0 : ℝ), 2 * C * (2 * R * (M * x * G + x)) ≤ (c / 2) / 16 :=
    tiny (by fun_prop) (by simp) (by positivity)
  have h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨ε,hε,hb,hs,hp,hr⟩ := (h0.and (ha.and (hd.and (he.and hf)))).exists
  exact ⟨ε,hc,hC,hG,hR,hε,hb,hs,hp,hr⟩

variable {c C G R b ε ρ : ℝ}

theorem Allows.ratio (h : Allows c C G R b ε ρ) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ ρ) (hy : 0 ≤ y) (hy' : y ≤ R) : x * y ≤ 1/2 :=
  (mul_le_mul hx' hy' hy (hx.trans hx')).trans h.split

theorem Allows.move (h : Allows c C G R b ε ρ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ G * (2 * (ε * b) * x)) : 2 * C * y ≤ (c / 2) / 16 * x := by
  rw [← mul_assoc] at hy
  exact (mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) h.hC)).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h.pre hx))

theorem Allows.err (h : Allows c C G R b ε ρ) {x y w q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hq' : q ≤ R)
    (hw : w ≤ y * x) (hw' : y ≤ ρ * G + ε) :
    2 * C * (2 * q * w) ≤ (c / 2) / 16 * x := by
  have hc := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) h.hC
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) hq)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num))
        (mul_le_mul_of_nonneg_right hw' hx) (mul_nonneg hy hx)
        (mul_nonneg (by norm_num) h.hR))) hc) ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h.residual hx

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
