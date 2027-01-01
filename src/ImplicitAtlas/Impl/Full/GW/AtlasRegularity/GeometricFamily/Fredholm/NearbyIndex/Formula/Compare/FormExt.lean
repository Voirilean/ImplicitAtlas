import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FormExtNeck

/-!
# Form extensionality (`form_ext`) on a normalized atlas

Proves that a weighted `(0,1)`-form `η : (w.f p).H` is uniquely determined by the a.e. values of
`formVal w B η a` on the chart cores `B.bundle.S.core a`. Uses only `B.e_cont` (no `SmoothFrame`).
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

/-- A weighted `(0,1)`-form vanishing a.e. in chart coordinates on every core is zero. -/
theorem form_eq_zero_of_ae_zero {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p)
    (B : BundleData I g p) (η : (w.f p).H)
    (h0 : ∀ a : B.A, formVal w B η a =ᵐ[volume.restrict (B.bundle.S.core a)] 0) :
    η = 0 := by
  have hzero_on_reg : ∀ (a : B.A) (y : PlaneCoord),
      y ∈ B.bundle.S.core a → (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg →
      formVal w B η a y = 0 := by
    intro a y hy hreg
    have hsub : B.bundle.S.core a ⊆ (B.bundle.S.chart a).target :=
      subset_closure.trans (B.bundle.S.relCompact_core a).2
    let U : Set PlaneCoord :=
      B.bundle.S.core a \ {u : PlaneCoord | u ∈ (B.bundle.S.chart a).target ∧
        (point g p ((B.bundle.S.chart a).symm u)).val ∉ g.D.reg}
    have hU_open : IsOpen U :=
      (B.bundle.S.isOpen_core a).sdiff (finite_singular_chart B a).isClosed
    have hU_sub : U ⊆ B.bundle.S.core a := diff_subset
    have hcont : ContinuousOn (formVal w B η a) U := by
      intro u hu
      have hu_tgt : u ∈ (B.bundle.S.chart a).target := hsub (hU_sub hu)
      have hu_reg : (point g p ((B.bundle.S.chart a).symm u)).val ∈ g.D.reg :=
        by_contra fun h => hu.2 ⟨hu_tgt, h⟩
      have htx : letI := I.J.ac.manifold
          ContinuousAt (fun x => (⟨baseMap B a x,
            w.form p η (chartMap B a x) (chartDir B a x)⟩ : I.TX)) u := by
        by_cases hmid : point g p ((B.bundle.S.chart a).symm u) ∈ g.c.middle p (Real.exp (-1 / 4))
        · exact form_tx_continuousAt_neck hg hp hsp B η a hu_tgt hu_reg hmid
        · exact form_tx_continuousAt_core hg hp hsp B η a hu_tgt hu_reg hmid
      exact (frameSymm_apply_continuousAt hg B a hu_tgt htx).continuousWithinAt
    have hae_U : formVal w B η a =ᵐ[volume.restrict U] (0 : PlaneCoord → I.R) :=
      ae_restrict_of_ae_restrict_of_subset hU_sub (h0 a)
    have heq_U : EqOn (formVal w B η a) (0 : PlaneCoord → I.R) U :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hae_U hU_open hcont continuousOn_const
    exact heq_U ⟨hy, fun h => h.2 hreg⟩
  -- Deduce `w.form p η = 0` everywhere on `g.D.Riem p`.
  have hform0 : w.form p η = 0 := by
    funext r v
    set z : (fibCurve g p).N := (g.D.S.P.norm (g.D.base p)).symm r
    have hr : toRiem g p z = r := (g.D.S.P.norm (g.D.base p)).apply_symm_apply r
    have htg := (hsp.2.2.2.1 η).1 r
    by_cases hreg : ((g.D.norm p).ν r).val ∈ g.D.reg
    · obtain ⟨a, hza, hca⟩ := B.bundle.S.core_cover z
      set y : PlaneCoord := B.bundle.S.chart a z
      have hy_tgt : y ∈ (B.bundle.S.chart a).target := (B.bundle.S.chart a).map_source hza
      have hsymm : (B.bundle.S.chart a).symm y = z := (B.bundle.S.chart a).left_inv hza
      have hreg_y : (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg := by
        rw [hsymm, point_eq_norm_ν, hr]; exact hreg
      have hf0 : formVal w B η a y = 0 := hzero_on_reg a y hca hreg_y
      have hv0 : w.form p η r (chartDir B a y) = 0 := by
        have h1 : (B.e a z).symm (w.form p η r (chartDir B a y)) = 0 := by
          simpa [formVal, chartMap, hsymm, hr] using hf0
        have := congrArg (B.e a z) h1
        simpa using this
      set v₀ : ℂ := chartDir B a y
      have hv₀_ne : v₀ ≠ 0 := chartDir_ne_zero B a hy_tgt
      set q : ℂ := v / v₀
      have hv_decomp : v = (q.re : ℝ) • v₀ + (q.im : ℝ) • (Complex.I * v₀) := by
        have hq : v = q * v₀ := (div_mul_cancel₀ v hv₀_ne).symm
        calc v = q * v₀ := hq
          _ = ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * v₀ := by rw [Complex.re_add_im]
          _ = (q.re : ℝ) • v₀ + (q.im : ℝ) • (Complex.I * v₀) := by
            simp only [Complex.real_smul]; ring
      obtain ⟨l, hl⟩ := htg.1
      rw [hv_decomp, hl, map_add, _root_.map_smul, _root_.map_smul, ← hl, htg.2.2 v₀, hv0]
      simp
    · have h0r : w.form p η r = 0 := htg.2.1 hreg
      simp [h0r]
  apply hsp.2.2.2.2.2
  rw [hform0, map_zero]

/-- Form extensionality: two elements of `(w.f p).H` whose chart expressions agree a.e. on
every core `B.bundle.S.core a` are equal. -/
theorem form_ext {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p)
    (B : BundleData I g p) {η₁ η₂ : (w.f p).H}
    (heq : ∀ a : B.A, formVal w B η₁ a =ᵐ[volume.restrict (B.bundle.S.core a)] formVal w B η₂ a) :
    η₁ = η₂ := by
  apply sub_eq_zero.mp
  refine form_eq_zero_of_ae_zero hg hp hsp B (η₁ - η₂) fun a => ?_
  filter_upwards [heq a] with y hy
  simp only [formVal, map_sub, Pi.sub_apply, Pi.zero_apply] at hy ⊢
  rw [hy, sub_self]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
