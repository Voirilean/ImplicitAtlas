import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformKersSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight.SobolevIncl
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic

/-! # Weight-scaling reduction of kernel gluing orientation naturality (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_WEIGHT`)

Proves `FloerPathKersWeightReduce`: for `0 < δ' < δ` and matching pairs `(m₁, m₂)` / `(m₁', m₂')`
sharing `(stage.path, stage.map)` with low-weight partners `(m₁_lo, m₂_lo)` / `(m₁'_lo, m₂'_lo)`,
long-neck orientation naturality (`FloerGluingSignNatural`) at weight `δ'` implies long-neck
orientation naturality at weight `δ`.

Key ingredients:
1. `pushCompactStab`: pushes a compactly supported surjective stabilization `C` from weight `δ`
   to weight `δ'` via `targetIncl`.
2. `glued_stage_eq_of_isPregluing`: any two pregluing diagrams at the same `(A, L)` for data
   sharing `(stage.path, stage.map)` have identical glued `(stage.path, stage.map)`.
3. `gluing_weight_compat_of_matches`: along the three `WeightRay`s connecting `(m₁, m₂, d.glued)`
   to `(m₁_lo, m₂_lo, d_lo.glued)`, the `WeightRay.orientUp` isomorphisms intertwine `Φ_lo` and `Φ`
   (by `L²`-orthogonality uniqueness of projected pregluing and `weightRay_gluing_compat`).
4. `liftWeightTransport_orientation` + `HoferLocal.proved` + `HoferLocal.PathIndependence.proved`:
   factors the high-weight transports `(t₁, t₂, t₃)` through low-weight transports and `WeightRay`s
   to close the naturality square.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped TensorProduct

/-! ### Pushing compact stabilizations down in weight -/

private def pushCompactStab {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hlt : δ' < δ)
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (C : FloerCompactStabilization m_hi) :
    FloerCompactStabilization m_lo where
  n := C.n
  L := (targetIncl hδ' hlt.le m_hi m_lo hp hm).toLinearMap.comp C.L
  surj := by
    have h0 := ray.surjective_stabilizedValue C.L C.surj 0
    have hp0 : (ray.path 0).1 = m_lo.op := congrArg Subtype.val ray.path.source
    have ht0 : ray.targetMultExp 0 = targetIncl hδ' hlt.le m_hi m_lo hp hm :=
      ray.targetMultExp_zero hp hm
    rwa [hp0, ht0] at h0
  away := fun a => by
    obtain ⟨η, hη, R, hR⟩ := C.away a
    exact ⟨η, targetIncl_rep hδ' hlt.le m_hi m_lo hp hm (C.L a) η hη, R, hR⟩

/-! ### Equality of glued `(stage.path, stage.map)` under `IsPregluing` -/

private lemma glued_stage_eq_of_isPregluing {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {m₁_lo : FloerModelledDatum T p q k δ'} {m₂_lo : FloerModelledDatum T q r k δ'}
    (hp₁ : m₁_lo.stage.path = m₁.stage.path) (hm₁ : m₁_lo.stage.map = m₁.stage.map)
    (hp₂ : m₂_lo.stage.path = m₂.stage.path) (hm₂ : m₂_lo.stage.map = m₂.stage.map)
    {A : FloerTube q} {L : ℝ}
    (d : FloerGluingDiagram m₁ m₂) (d_lo : FloerGluingDiagram m₁_lo m₂_lo)
    (hpre : d.IsPregluing A L) (hpre_lo : d_lo.IsPregluing A L) :
    d_lo.glued.stage.path = d.glued.stage.path ∧
      d_lo.glued.stage.map = d.glued.stage.map := by
  constructor
  · have hH : d_lo.glued.stage.path.H = d.glued.stage.path.H := by
      funext s
      rcases le_total 0 s with hs | hs
      · rw [(hpre_lo.2.2.2.1 s hs).1, (hpre.2.2.2.1 s hs).1, hp₁]
      · rw [(hpre_lo.2.2.2.2.1 s hs).1, (hpre.2.2.2.2.1 s hs).1, hp₂]
    have hJ : d_lo.glued.stage.path.J = d.glued.stage.path.J := by
      funext s
      rcases le_total 0 s with hs | hs
      · rw [(hpre_lo.2.2.2.1 s hs).2, (hpre.2.2.2.1 s hs).2, hp₁]
      · rw [(hpre_lo.2.2.2.2.1 s hs).2, (hpre.2.2.2.2.1 s hs).2, hp₂]
    have hminus : d_lo.glued.stage.path.minus = d.glued.stage.path.minus := by
      obtain ⟨s, hs1, hs2⟩ := (d_lo.glued.stage.path.atMinus.and d.glued.stage.path.atMinus).exists
      rw [← hs1.2, ← hs2.2, hJ]
    have hplus : d_lo.glued.stage.path.plus = d.glued.stage.path.plus := by
      obtain ⟨s, hs1, hs2⟩ := (d_lo.glued.stage.path.atPlus.and d.glued.stage.path.atPlus).exists
      rw [← hs1.2, ← hs2.2, hJ]
    cases hp_lo : d_lo.glued.stage.path
    cases hp_hi : d.glued.stage.path
    rw [hp_lo, hp_hi] at hH hJ hminus hplus
    dsimp only at hH hJ hminus hplus
    subst hH; subst hJ; subst hminus; subst hplus
    rfl
  · rcases h1 : d_lo.glued.stage.map with ⟨u₁, _, _⟩
    rcases h2 : d.glued.stage.map with ⟨u₂, _, _⟩
    congr 1
    refine ContinuousMap.ext fun ⟨t, s⟩ => ?_
    by_cases hs1 : 1 ≤ s
    · have a1 := hpre_lo.2.2.2.2.2.1 t s hs1
      have a2 := hpre.2.2.2.2.2.1 t s hs1
      rw [h1] at a1; rw [h2] at a2
      rw [a1, a2, hm₁]
    · by_cases hs2 : s ≤ -1
      · have a1 := hpre_lo.2.2.2.2.2.2.1 t s hs2
        have a2 := hpre.2.2.2.2.2.2.1 t s hs2
        rw [h1] at a1; rw [h2] at a2
        rw [a1, a2, hm₂]
      · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have a1 := (hpre_lo.2.2.2.2.2.2.2 t s habs).2.2
        have a2 := (hpre.2.2.2.2.2.2.2 t s habs).2.2
        rw [h1] at a1; rw [h2] at a2
        rw [a1, a2, hm₁, hm₂]

/-! ### Compatibility of pregluing and `L²` inner product with `sourceIncl` -/

private lemma preglue_sourceIncl {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {m₁_lo : FloerModelledDatum T p q k δ'} {m₂_lo : FloerModelledDatum T q r k δ'}
    (hp₁ : m₁_lo.stage.path = m₁.stage.path) (hm₁ : m₁_lo.stage.map = m₁.stage.map)
    (hp₂ : m₂_lo.stage.path = m₂.stage.path) (hm₂ : m₂_lo.stage.map = m₂.stage.map)
    (d : FloerGluingDiagram m₁ m₂) (d_lo : FloerGluingDiagram m₁_lo m₂_lo)
    (hp₃ : d_lo.glued.stage.path = d.glued.stage.path)
    (hm₃ : d_lo.glued.stage.map = d.glued.stage.map)
    (hshift : d_lo.shift = d.shift)
    (w₁ : m₁.W) (w₂ : m₂.W) :
    d_lo.preglue (sourceIncl hδ' hle m₁ m₁_lo hp₁ hm₁ w₁,
      sourceIncl hδ' hle m₂ m₂_lo hp₂ hm₂ w₂) =
      sourceIncl hδ' hle d.glued d_lo.glued hp₃ hm₃ (d.preglue (w₁, w₂)) := by
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  have hξ₁_lo := sourceIncl_rep hδ' hle m₁ m₁_lo hp₁ hm₁ w₁ ξ₁ hξ₁
  have hξ₂_lo := sourceIncl_rep hδ' hle m₂ m₂_lo hp₂ hm₂ w₂ ξ₂ hξ₂
  obtain ⟨ξ₃, hξ₃, hae⟩ := d.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  obtain ⟨ξ₃_lo, hξ₃_lo, hae_lo⟩ := d_lo.preglue_rep _ _ ξ₁ ξ₂ hξ₁_lo hξ₂_lo
  have hξ₃_in_lo := sourceIncl_rep hδ' hle d.glued d_lo.glued hp₃ hm₃ (d.preglue (w₁, w₂)) ξ₃ hξ₃
  rw [hshift] at hae_lo
  have hae_eq : AEEqOnPlane ξ₃_lo ξ₃ :=
    Filter.Eventually.mono (hae_lo.and hae) fun _ ⟨h1, h2⟩ => h1.trans h2.symm
  exact d_lo.glued.src.isRealization.unique _ _ _
    (d_lo.glued.src.ae_rep _ ξ₃_lo ξ₃ hξ₃_lo hae_eq
      (d_lo.glued.src.isRealization.rep_mem _ _ hξ₃_in_lo))
    hξ₃_in_lo

private lemma inner_sourceIncl {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {m₁_lo : FloerModelledDatum T p q k δ'} {m₂_lo : FloerModelledDatum T q r k δ'}
    (d : FloerGluingDiagram m₁ m₂) (d_lo : FloerGluingDiagram m₁_lo m₂_lo)
    (hp₃ : d_lo.glued.stage.path = d.glued.stage.path)
    (hm₃ : d_lo.glued.stage.map = d.glued.stage.map)
    (w z : d.glued.W) (hw : w ∈ d.L2Sub) (hz : z ∈ d.L2Sub)
    (hw_lo : sourceIncl hδ' hle d.glued d_lo.glued hp₃ hm₃ w ∈ d_lo.L2Sub)
    (hz_lo : sourceIncl hδ' hle d.glued d_lo.glued hp₃ hm₃ z ∈ d_lo.L2Sub) :
    d_lo.inner ⟨sourceIncl hδ' hle d.glued d_lo.glued hp₃ hm₃ w, hw_lo⟩
      ⟨sourceIncl hδ' hle d.glued d_lo.glued hp₃ hm₃ z, hz_lo⟩ =
      d.inner ⟨w, hw⟩ ⟨z, hz⟩ := by
  obtain ⟨ξ, hξ⟩ := d.glued.src.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := d.glued.src.isRealization.exists_rep z
  have hξ_lo := sourceIncl_rep hδ' hle d.glued d_lo.glued hp₃ hm₃ w ξ hξ
  have hζ_lo := sourceIncl_rep hδ' hle d.glued d_lo.glued hp₃ hm₃ z ζ hζ
  have h_hi := (d.inner_l2 w z ξ ζ hw hz hξ hζ).2
  have h_lo := (d_lo.inner_l2 _ _ ξ ζ hw_lo hz_lo hξ_lo hζ_lo).2
  rw [h_lo, h_hi, hm₃]
  congr 1
  funext y
  have hmet : ∀ (x₁ x₂ : FloerOperatorDatum), x₁ = x₂ →
      ∀ (ht₁ : x₁.raw.target = T) (ht₂ : x₂.raw.target = T)
        (s : ℝ) (p : T.M) (u v : T.E),
      x₁.raw.floerMetric s (ht₁ ▸ p) (ht₁ ▸ u) (ht₁ ▸ v) =
        x₂.raw.floerMetric s (ht₂ ▸ p) (ht₂ ▸ u) (ht₂ ▸ v) := by
    rintro x _ rfl ht₁ ht₂ s p u v; rfl
  exact hmet _ _ (withWeightDatum_eq_includeData hδ' hle hp₃ hm₃).symm rfl rfl (y 1) _ _ _

/-! ### Gluing compatibility from `Matches` and `Glued` -/

private lemma gluing_weight_compat_of_matches (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {m₁_lo : FloerModelledDatum T p q k δ'} {m₂_lo : FloerModelledDatum T q r k δ'}
    (hp₁ : m₁_lo.stage.path = m₁.stage.path) (hm₁ : m₁_lo.stage.map = m₁.stage.map)
    (hp₂ : m₂_lo.stage.path = m₂.stage.path) (hm₂ : m₂_lo.stage.map = m₂.stage.map)
    (d : FloerGluingDiagram m₁ m₂) (d_lo : FloerGluingDiagram m₁_lo m₂_lo)
    (hp₃ : d_lo.glued.stage.path = d.glued.stage.path)
    (hm₃ : d_lo.glued.stage.map = d.glued.stage.map)
    (hshift : d_lo.shift = d.shift)
    (ray₁ : WeightRay hδ' hlt m₁ m₁_lo)
    (ray₂ : WeightRay hδ' hlt m₂ m₂_lo)
    (ray₃ : WeightRay hδ' hlt d.glued d_lo.glued)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (S : FloerStabilization d) (S_lo : FloerStabilization d_lo)
    (hS : S.Matches C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n)))
    (hS_lo : S_lo.Matches (pushCompactStab hδ' hlt hp₁ hm₁ ray₁ C₁)
      (pushCompactStab hδ' hlt hp₂ hm₂ ray₂ C₂) (stdAuxInnerProduct (C₁.n + C₂.n)))
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (κ_lo : (stabilizedKernel m₁_lo.op S_lo.L₁ × stabilizedKernel m₂_lo.op S_lo.L₂) ≃ₗ[ℝ]
      stabilizedKernel d_lo.glued.op S_lo.L₃)
    (hκ : S.Glued κ) (hκ_lo : S_lo.Glued κ_lo)
    (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
    (Φ_lo : (m₁_lo.orientation ⊗[ℤ] m₂_lo.orientation) ≃ₗ[ℤ] d_lo.glued.orientation)
    (hΦ : FloerGluingFormula d S κ Φ) (hΦ_lo : FloerGluingFormula d_lo S_lo κ_lo Φ_lo)
    (y₁ : m₁_lo.orientation) (y₂ : m₂_lo.orientation) :
    ray₃.orientUp h (Φ_lo (y₁ ⊗ₜ[ℤ] y₂)) =
      Φ (ray₁.orientUp h y₁ ⊗ₜ[ℤ] ray₂.orientUp h y₂) := by
  rcases S with ⟨n₁, n₂, L₁, L₂, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
    e, e_apply, Λ_glued, innerF, innerF_symm, innerF_nonneg, innerF_pos,
    kernel_le, proj, proj_mem, proj_ortho⟩
  rcases S_lo with ⟨n₁', n₂', L₁', L₂', L₃', surj₁', surj₂', surj₃', away₁', away₂', away₃',
    e', e'_apply, Λ_glued', innerF', innerF'_symm, innerF'_nonneg, innerF'_pos,
    kernel_le', proj', proj'_mem, proj'_ortho⟩
  dsimp only [FloerStabilization.Matches, pushCompactStab] at hS hS_lo
  rcases hS with ⟨hn₁, hn₂, hL₁_heq, hL₂_heq, hinner_heq⟩
  rcases hS_lo with ⟨hn₁', hn₂', hL₁'_heq, hL₂'_heq, hinner'_heq⟩
  subst hn₁; subst hn₂; subst hn₁'; subst hn₂'
  have hL₁_eq : L₁ = C₁.L := eq_of_heq hL₁_heq
  have hL₂_eq : L₂ = C₂.L := eq_of_heq hL₂_heq
  have hL₁'_eq : L₁' = (targetIncl hδ' hlt.le m₁ m₁_lo hp₁ hm₁).toLinearMap.comp C₁.L :=
    eq_of_heq hL₁'_heq
  have hL₂'_eq : L₂' = (targetIncl hδ' hlt.le m₂ m₂_lo hp₂ hm₂).toLinearMap.comp C₂.L :=
    eq_of_heq hL₂'_heq
  have hinner_eq : innerF' = innerF := (eq_of_heq hinner'_heq).trans (eq_of_heq hinner_heq).symm
  have hL₁ : ∀ a, L₁' a = targetIncl hδ' hlt.le m₁ m₁_lo hp₁ hm₁ (L₁ a) := fun a => by
    rw [hL₁'_eq, hL₁_eq]; rfl
  have hL₂ : ∀ a, L₂' a = targetIncl hδ' hlt.le m₂ m₂_lo hp₂ hm₂ (L₂ a) := fun a => by
    rw [hL₂'_eq, hL₂_eq]; rfl
  have he_eq : e' = e := by
    apply LinearEquiv.ext
    rintro ⟨a₁, a₂⟩
    ext i
    rw [show e' (a₁, a₂) i = e'.toLinearMap (a₁, a₂) i from rfl, e'_apply,
      show e (a₁, a₂) i = e.toLinearMap (a₁, a₂) i from rfl, e_apply]
  have hL₃ : ∀ a, L₃' a = targetIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (L₃ a) := by
    intro a
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := e.surjective a
    subst ha
    obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (L₁ a₁)
    obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (L₂ a₂)
    have hη₁_lo : m₁_lo.tgt.rel (L₁' a₁) η₁ := by
      rw [hL₁ a₁]; exact targetIncl_rep hδ' hlt.le m₁ m₁_lo hp₁ hm₁ (L₁ a₁) η₁ hη₁
    have hη₂_lo : m₂_lo.tgt.rel (L₂' a₂) η₂ := by
      rw [hL₂ a₂]; exact targetIncl_rep hδ' hlt.le m₂ m₂_lo hp₂ hm₂ (L₂ a₂) η₂ hη₂
    obtain ⟨η₃, hη₃, hae⟩ := Λ_glued a₁ a₂ η₁ η₂ hη₁ hη₂
    obtain ⟨η₃_lo, hη₃_lo, hae_lo⟩ := Λ_glued' a₁ a₂ η₁ η₂ hη₁_lo hη₂_lo
    have hη₃_in_lo := targetIncl_rep hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (L₃ (e.toLinearMap (a₁, a₂))) η₃ hη₃
    rw [hshift] at hae_lo
    have hae_eq : AEEqOnPlane η₃_lo η₃ :=
      Filter.Eventually.mono (hae_lo.and hae) fun _ ⟨h1, h2⟩ => h1.trans h2.symm
    have hL₃'_eq' : L₃' (e'.toLinearMap (a₁, a₂)) =
        targetIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (L₃ (e.toLinearMap (a₁, a₂))) :=
      d_lo.glued.tgt.isRealization.unique _ _ _
        (d_lo.glued.tgt.ae_rep _ η₃_lo η₃ hη₃_lo hae_eq
          (d_lo.glued.tgt.isRealization.rep_mem _ _ hη₃_in_lo))
        hη₃_in_lo
    rw [he_eq] at hL₃'_eq'
    exact hL₃'_eq'
  -- Build stabilized kernel isomorphisms `ι₁, ι₂, ι₃` induced by `sourceIncl`
  have mkIota : ∀ {p' q' : FloerEnd T}
      {m_hi : FloerModelledDatum T p' q' k δ} {m_lo : FloerModelledDatum T p' q' k δ'}
      (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
      (ray : WeightRay hδ' hlt m_hi m_lo) {n : ℕ}
      (L_hi : Aux n →ₗ[ℝ] m_hi.Y) (L_lo : Aux n →ₗ[ℝ] m_lo.Y)
      (hs_hi : Function.Surjective (stabilizedValue m_hi.op L_hi))
      (hL_eq : ∀ a, L_lo a = targetIncl hδ' hlt.le m_hi m_lo hp hm (L_hi a)),
      ∃ ι : stabilizedKernel m_hi.op L_hi ≃ₗ[ℝ] stabilizedKernel m_lo.op L_lo,
        ∀ x, (ι x : Aux n × m_lo.W) = (x.1.1, sourceIncl hδ' hlt.le m_hi m_lo hp hm x.1.2) := by
    intro p' q' m_hi m_lo hp hm ray n L_hi L_lo hs_hi hL_eq
    have hp0 : (ray.path 0).1 = m_lo.op := congrArg Subtype.val ray.path.source
    have ht0 : (ray.targetMultExp 0).toLinearMap.comp L_hi = L_lo :=
      LinearMap.ext fun a => by
        change ray.targetMultExp 0 (L_hi a) = L_lo a
        rw [ray.targetMultExp_zero hp hm, hL_eq a]
    let e0 := ray.stabilizedKernelEquiv hp hm L_hi hs_hi 0
    let ι : stabilizedKernel m_hi.op L_hi ≃ₗ[ℝ] stabilizedKernel m_lo.op L_lo :=
      { toFun := fun x => ⟨(e0 x).1, by
          set p : Aux n × m_lo.W := (e0 x).1
          have hx : ((ray.targetMultExp 0).toLinearMap.comp L_hi) p.1 + (ray.path 0).1 p.2 = 0 :=
            (e0 x).2
          rw [hp0, ht0] at hx
          exact hx⟩
        invFun := fun y => e0.symm ⟨y.1, by
          have hy : L_lo y.1.1 + m_lo.op y.1.2 = 0 := y.2
          change ((ray.targetMultExp 0).toLinearMap.comp L_hi) y.1.1 + (ray.path 0).1 y.1.2 = 0
          rw [hp0, ht0]
          exact hy⟩
        left_inv := fun x => by
          change e0.symm ⟨(e0 x).1, _⟩ = x
          exact e0.symm_apply_apply x
        right_inv := fun y => by
          apply Subtype.ext
          change (e0 (e0.symm ⟨y.1, _⟩)).1 = y.1
          rw [e0.apply_symm_apply]
        map_add' := fun x y => by
          apply Subtype.ext
          change (e0 (x + y)).1 = (e0 x).1 + (e0 y).1
          rw [map_add]; rfl
        map_smul' := fun r x => by
          apply Subtype.ext
          change (e0 (r • x)).1 = r • (e0 x).1
          rw [_root_.map_smul]; rfl }
    refine ⟨ι, fun x => ?_⟩
    change (x.1.1, ray.sourceMultExp 0 x.1.2) = _
    rw [ray.sourceMultExp_zero hp hm]
  obtain ⟨ι₁, hι₁⟩ := mkIota hp₁ hm₁ ray₁ L₁ L₁' surj₁ hL₁
  obtain ⟨ι₂, hι₂⟩ := mkIota hp₂ hm₂ ray₂ L₂ L₂' surj₂ hL₂
  obtain ⟨ι₃, hι₃⟩ := mkIota hp₃ hm₃ ray₃ L₃ L₃' surj₃ hL₃
  -- Prove `κ_lo (ι₁ x₁, ι₂ x₂) = ι₃ (κ (x₁, x₂))` by `L²`-orthogonality uniqueness
  have hκ_comm : ∀ x₁ x₂, κ_lo (ι₁ x₁, ι₂ x₂) = ι₃ (κ (x₁, x₂)) := by
    intro x₁ x₂
    set u : stabilizedKernel d_lo.glued.op L₃' := κ_lo (ι₁ x₁, ι₂ x₂)
    set v : stabilizedKernel d_lo.glued.op L₃' := ι₃ (κ (x₁, x₂))
    set p_hi := FloerGluingDiagram.preglueKernel d e L₁ L₂ (x₁, x₂)
    set p_lo := FloerGluingDiagram.preglueKernel d_lo e' L₁' L₂' (ι₁ x₁, ι₂ x₂)
    have hp_fst : p_lo.1 = p_hi.1 := by
      dsimp only [p_lo, p_hi, FloerGluingDiagram.preglueKernel]
      rw [he_eq, hι₁ x₁, hι₂ x₂]
    have hp_snd : p_lo.2 = sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ p_hi.2 := by
      dsimp only [p_lo, p_hi, FloerGluingDiagram.preglueKernel]
      rw [hι₁ x₁, hι₂ x₂]
      exact preglue_sourceIncl hδ' hlt.le hp₁ hm₁ hp₂ hm₂ d d_lo hp₃ hm₃ hshift x₁.1.2 x₂.1.2
    have hu_eq : (u : Aux (C₁.n + C₂.n) × d_lo.glued.W) = proj' p_lo := hκ_lo (ι₁ x₁, ι₂ x₂)
    have hv_hi_eq : (κ (x₁, x₂) : Aux (C₁.n + C₂.n) × d.glued.W) = proj p_hi := hκ (x₁, x₂)
    have hmem_p_hi : p_hi.2 ∈ d.L2Sub := d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    have hmem_p_lo : p_lo.2 ∈ d_lo.L2Sub := d_lo.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    have hmem_u : u.1.2 ∈ d_lo.L2Sub := kernel_le' u.1 u.2
    have hmem_v : v.1.2 ∈ d_lo.L2Sub := kernel_le' v.1 v.2
    -- Orthogonality of `p_lo - u` to any `k : stabilizedKernel d_lo.glued.op L₃'`
    have hortho_u : ∀ k : stabilizedKernel d_lo.glued.op L₃',
        innerF' (p_lo.1 - u.1.1) k.1.1 +
          d_lo.inner ⟨p_lo.2 - u.1.2, d_lo.L2Sub.sub_mem hmem_p_lo hmem_u⟩
            ⟨k.1.2, kernel_le' k.1 k.2⟩ = 0 := by
      intro k
      have h0 := proj'_ortho (ι₁ x₁, ι₂ x₂) k
      have hu' : (u : Aux (C₁.n + C₂.n) × d_lo.glued.W) =
          proj' (d_lo.preglueKernel e' L₁' L₂' (ι₁ x₁, ι₂ x₂)) := hu_eq
      change innerF' (p_lo.1 - (proj' p_lo).1) k.1.1 +
          d_lo.inner ⟨p_lo.2 - (proj' p_lo).2, _⟩ ⟨k.1.2, kernel_le' k.1 k.2⟩ = 0 at h0
      simpa only [← hu_eq] using h0
    -- Orthogonality of `p_lo - v` to any `k : stabilizedKernel d_lo.glued.op L₃'`
    have hortho_v : ∀ k : stabilizedKernel d_lo.glued.op L₃',
        innerF' (p_lo.1 - v.1.1) k.1.1 +
          d_lo.inner ⟨p_lo.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_p_lo hmem_v⟩
            ⟨k.1.2, kernel_le' k.1 k.2⟩ = 0 := by
      intro k
      obtain ⟨k_hi, rfl⟩ := ι₃.surjective k
      have hv_val : (v : Aux (C₁.n + C₂.n) × d_lo.glued.W) =
          ((κ (x₁, x₂)).1.1, sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (κ (x₁, x₂)).1.2) :=
        hι₃ (κ (x₁, x₂))
      have hk_val : (ι₃ k_hi : Aux (C₁.n + C₂.n) × d_lo.glued.W) =
          (k_hi.1.1, sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ k_hi.1.2) :=
        hι₃ k_hi
      have hfst1 : p_lo.1 - v.1.1 = p_hi.1 - (κ (x₁, x₂)).1.1 := by
        rw [hp_fst, hv_val]
      have hsnd1 : p_lo.2 - v.1.2 =
          sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (p_hi.2 - (κ (x₁, x₂)).1.2) := by
        rw [hp_snd, hv_val, map_sub]
      have hinner_eq_l2 :
          d_lo.inner ⟨p_lo.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_p_lo hmem_v⟩
            ⟨(ι₃ k_hi).1.2, kernel_le' (ι₃ k_hi).1 (ι₃ k_hi).2⟩ =
          d.inner ⟨p_hi.2 - (κ (x₁, x₂)).1.2,
              d.L2Sub.sub_mem hmem_p_hi (kernel_le (κ (x₁, x₂)).1 (κ (x₁, x₂)).2)⟩
            ⟨k_hi.1.2, kernel_le k_hi.1 k_hi.2⟩ := by
        have h1 : (⟨p_lo.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_p_lo hmem_v⟩ : d_lo.L2Sub) =
            ⟨sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (p_hi.2 - (κ (x₁, x₂)).1.2),
              hsnd1 ▸ d_lo.L2Sub.sub_mem hmem_p_lo hmem_v⟩ := Subtype.ext hsnd1
        have hk_snd : (ι₃ k_hi).1.2 = sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ k_hi.1.2 :=
          congrArg Prod.snd hk_val
        have h2 : (⟨(ι₃ k_hi).1.2, kernel_le' (ι₃ k_hi).1 (ι₃ k_hi).2⟩ : d_lo.L2Sub) =
            ⟨sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ k_hi.1.2,
              hk_snd ▸ kernel_le' (ι₃ k_hi).1 (ι₃ k_hi).2⟩ :=
          Subtype.ext hk_snd
        rw [h1, h2]
        exact inner_sourceIncl hδ' hlt.le d d_lo hp₃ hm₃ _ _ _ _ _ _
      rw [hfst1, congrArg Prod.fst hk_val, hinner_eq, hinner_eq_l2]
      have h0 := proj_ortho (x₁, x₂) k_hi
      change innerF (p_hi.1 - (proj p_hi).1) k_hi.1.1 +
          d.inner ⟨p_hi.2 - (proj p_hi).2, _⟩ ⟨k_hi.1.2, kernel_le k_hi.1 k_hi.2⟩ = 0 at h0
      simpa only [← hv_hi_eq] using h0
    -- Apply both orthogonality equations to `k := u - v`
    have hdiff := sub_eq_zero.mpr ((hortho_v (u - v)).trans (hortho_u (u - v)).symm)
    have hF_sub : innerF' (p_lo.1 - v.1.1) (u - v).1.1 - innerF' (p_lo.1 - u.1.1) (u - v).1.1 =
        innerF' (u.1.1 - v.1.1) (u.1.1 - v.1.1) := by
      have : (p_lo.1 - v.1.1) - (p_lo.1 - u.1.1) = u.1.1 - v.1.1 := by abel
      rw [← LinearMap.sub_apply, ← map_sub, this]; rfl
    have hL2_sub :
        d_lo.inner ⟨p_lo.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_p_lo hmem_v⟩
          ⟨(u - v).1.2, kernel_le' (u - v).1 (u - v).2⟩ -
        d_lo.inner ⟨p_lo.2 - u.1.2, d_lo.L2Sub.sub_mem hmem_p_lo hmem_u⟩
          ⟨(u - v).1.2, kernel_le' (u - v).1 (u - v).2⟩ =
        d_lo.inner ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩
          ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩ := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 1
      · congr 1
        apply Subtype.ext; change (p_lo.2 - v.1.2) - (p_lo.2 - u.1.2) = u.1.2 - v.1.2; abel
    have hsum_zero : innerF' (u.1.1 - v.1.1) (u.1.1 - v.1.1) +
        d_lo.inner ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩
          ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩ = 0 := by
      linarith
    have hF0 : innerF' (u.1.1 - v.1.1) (u.1.1 - v.1.1) = 0 :=
      le_antisymm (by linarith [d_lo.inner_nonneg ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩])
        (innerF'_nonneg _)
    have hL20 : d_lo.inner ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩
        ⟨u.1.2 - v.1.2, d_lo.L2Sub.sub_mem hmem_u hmem_v⟩ = 0 := by linarith
    have h1 : u.1.1 = v.1.1 := sub_eq_zero.mp ((innerF'_pos _).mp hF0)
    have h2 : u.1.2 = v.1.2 := sub_eq_zero.mp (congrArg Subtype.val ((d_lo.inner_pos _).mp hL20))
    exact Subtype.ext (Prod.ext h1 h2)
  exact weightRay_gluing_compat h hp₁ hm₁ hp₂ hm₂ d d_lo hp₃ hm₃ ray₁ ray₂ ray₃
    ⟨C₁.n, C₂.n, L₁, L₂, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
      e, e_apply, Λ_glued, innerF, innerF_symm, innerF_nonneg, innerF_pos,
      kernel_le, proj, proj_mem, proj_ortho⟩
    ⟨C₁.n, C₂.n, L₁', L₂', L₃', surj₁', surj₂', surj₃', away₁', away₂', away₃',
      e', e'_apply, Λ_glued', innerF', innerF'_symm, innerF'_nonneg, innerF'_pos,
      kernel_le', proj', proj'_mem, proj'_ortho⟩
    rfl rfl hL₁ hL₂ hL₃ κ κ_lo ι₁ ι₂ ι₃ hι₁ hι₂ hι₃ hκ_comm Φ Φ_lo hΦ hΦ_lo y₁ y₂

/-! ### Main theorem: `FloerPathKersWeightReduce` -/

theorem proved : FloerPathKersWeightReduce := by
  intro hpre hlin h T p q r k δ δ' hδ' hlt
    m₁ m₁' m₂ m₂' m₁_lo m₁'_lo m₂_lo m₂'_lo
    hmatch hmatch' hm₁_eq hm₂_eq _hs₁ _hs₂
    hp₁₀ hm₁₀ hp₂₀ hm₂₀ hp₁₁ hm₁₁ hp₂₁ hm₂₁
    A C₁₀ C₂₀ C₁₁ C₂₁ hlo
  -- Construct the four weight rays
  let ray₁₀ := mkWeightRay hδ' hlt m₁ m₁_lo hp₁₀ hm₁₀
  let ray₂₀ := mkWeightRay hδ' hlt m₂ m₂_lo hp₂₀ hm₂₀
  let ray₁₁ := mkWeightRay hδ' hlt m₁' m₁'_lo hp₁₁ hm₁₁
  let ray₂₁ := mkWeightRay hδ' hlt m₂' m₂'_lo hp₂₁ hm₂₁
  -- Push the four compact stabilizations down to weight `δ'`
  let C₁₀_lo := pushCompactStab hδ' hlt hp₁₀ hm₁₀ ray₁₀ C₁₀
  let C₂₀_lo := pushCompactStab hδ' hlt hp₂₀ hm₂₀ ray₂₀ C₂₀
  let C₁₁_lo := pushCompactStab hδ' hlt hp₁₁ hm₁₁ ray₁₁ C₁₁
  let C₂₁_lo := pushCompactStab hδ' hlt hp₂₁ hm₂₁ ray₂₁ C₂₁
  -- Matching hypotheses at weight `δ'`
  have hmatch_lo : m₁_lo.stage.path.matches m₂_lo.stage.path := by
    rw [hp₁₀, hp₂₀]; exact hmatch
  have hmatch'_lo : m₁'_lo.stage.path.matches m₂'_lo.stage.path := by
    rw [hp₁₁, hp₂₁]; exact hmatch'
  -- Assemble the combined neck-length threshold `L₀`
  obtain ⟨L₀_lo, hL₀_lo⟩ := hlo C₁₀_lo C₂₀_lo C₁₁_lo C₂₁_lo
  obtain ⟨L₀_pre0, hL₀_pre0⟩ := hpre.1 m₁_lo m₂_lo hmatch_lo A
  obtain ⟨L₀_pre1, hL₀_pre1⟩ := hpre.1 m₁'_lo m₂'_lo hmatch'_lo A
  obtain ⟨L₀_lin0, hL₀_lin0⟩ := hlin m₁_lo m₂_lo hmatch_lo A C₁₀_lo C₂₀_lo
    (stdAuxInnerProduct (C₁₀_lo.n + C₂₀_lo.n))
  obtain ⟨L₀_lin1, hL₀_lin1⟩ := hlin m₁'_lo m₂'_lo hmatch'_lo A C₁₁_lo C₂₁_lo
    (stdAuxInnerProduct (C₁₁_lo.n + C₂₁_lo.n))
  refine ⟨max L₀_lo (max (max L₀_pre0 L₀_pre1) (max L₀_lin0 L₀_lin1)), ?_⟩
  intro L hL d₀ S₀ κ₀ Φ₀ d₁ S₁ κ₁ Φ₁ t₁ t₂ t₃
    hpre₀ _hL2₀ hM₀ hG₀ hF₀ hpre₁ _hL2₁ hM₁ hG₁ hF₁ x₁ x₂
  have hL_lo : L₀_lo ≤ L := (le_max_left _ _).trans hL
  have hL_pre0 : L₀_pre0 ≤ L :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hL_pre1 : L₀_pre1 ≤ L :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hL_lin0 : L₀_lin0 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  have hL_lin1 : L₀_lin1 ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  -- Obtain low-weight pregluing diagrams, glued stabilizations, and gluing formulas
  obtain ⟨d₀_lo, hpre₀_lo, hL2₀_lo⟩ := hL₀_pre0 L hL_pre0
  obtain ⟨d₁_lo, hpre₁_lo, hL2₁_lo⟩ := hL₀_pre1 L hL_pre1
  obtain ⟨S₀_lo, κ₀_lo, hM₀_lo, hG₀_lo⟩ := hL₀_lin0 L d₀_lo hpre₀_lo hL2₀_lo hL_lin0
  obtain ⟨S₁_lo, κ₁_lo, hM₁_lo, hG₁_lo⟩ := hL₀_lin1 L d₁_lo hpre₁_lo hL2₁_lo hL_lin1
  obtain ⟨Φ₀_lo, hF₀_lo, _⟩ := Formula.proved d₀_lo S₀_lo κ₀_lo
  obtain ⟨Φ₁_lo, hF₁_lo, _⟩ := Formula.proved d₁_lo S₁_lo κ₁_lo
  -- Glued stages agree between weight `δ'` and weight `δ`
  obtain ⟨hp₃₀, hm₃₀⟩ := glued_stage_eq_of_isPregluing hp₁₀ hm₁₀ hp₂₀ hm₂₀ d₀ d₀_lo hpre₀ hpre₀_lo
  obtain ⟨hp₃₁, hm₃₁⟩ := glued_stage_eq_of_isPregluing hp₁₁ hm₁₁ hp₂₁ hm₂₁ d₁ d₁_lo hpre₁ hpre₁_lo
  have hshift₀ : d₀_lo.shift = d₀.shift := hpre₀_lo.1.trans hpre₀.1.symm
  have hshift₁ : d₁_lo.shift = d₁.shift := hpre₁_lo.1.trans hpre₁.1.symm
  -- Build the glued weight rays
  let ray₃₀ := mkWeightRay hδ' hlt d₀.glued d₀_lo.glued hp₃₀ hm₃₀
  let ray₃₁ := mkWeightRay hδ' hlt d₁.glued d₁_lo.glued hp₃₁ hm₃₁
  -- Obtain low-weight transports `t₁_lo, t₂_lo, t₃_lo`
  have hcls₁ : floerRelativeClass m₁_lo.stage.map = floerRelativeClass m₁'_lo.stage.map := by
    rw [hm₁₀, hm₁₁, hm₁_eq]
  have hcls₂ : floerRelativeClass m₂_lo.stage.map = floerRelativeClass m₂'_lo.stage.map := by
    rw [hm₂₀, hm₂₁, hm₂_eq]
  have hcls₃ : floerRelativeClass d₀_lo.glued.stage.map = floerRelativeClass d₁_lo.glued.stage.map := by
    rw [d₀_lo.gluedClass, d₁_lo.gluedClass, hcls₁, hcls₂]
  obtain ⟨_, ⟨t₁_lo, _⟩, _⟩ := HoferLocal.proved.1 h T p q k δ' m₁'_lo m₁_lo hcls₁
  obtain ⟨_, ⟨t₂_lo, _⟩, _⟩ := HoferLocal.proved.1 h T q r k δ' m₂'_lo m₂_lo hcls₂
  obtain ⟨_, ⟨t₃_lo, _⟩, _⟩ := HoferLocal.proved.1 h T p r k δ' d₁_lo.glued d₀_lo.glued hcls₃
  -- Factor high-weight transports through low-weight transports and weight rays
  obtain ⟨t₁_hi, ht₁_hi⟩ := liftWeightTransport_orientation h hδ' hlt m₁ m₁' m₁_lo m₁'_lo
    hp₁₀ hm₁₀ hp₁₁ hm₁₁ ray₁₀ ray₁₁ t₁_lo
  obtain ⟨t₂_hi, ht₂_hi⟩ := liftWeightTransport_orientation h hδ' hlt m₂ m₂' m₂_lo m₂'_lo
    hp₂₀ hm₂₀ hp₂₁ hm₂₁ ray₂₀ ray₂₁ t₂_lo
  obtain ⟨t₃_hi, ht₃_hi⟩ := liftWeightTransport_orientation h hδ' hlt d₀.glued d₁.glued
    d₀_lo.glued d₁_lo.glued hp₃₀ hm₃₀ hp₃₁ hm₃₁ ray₃₀ ray₃₁ t₃_lo
  have ht₁_eq : t₁.orientation h = t₁_hi.orientation h :=
    HoferLocal.PathIndependence.proved h T p q k δ m₁ m₁' t₁ t₁_hi
  have ht₂_eq : t₂.orientation h = t₂_hi.orientation h :=
    HoferLocal.PathIndependence.proved h T q r k δ m₂ m₂' t₂ t₂_hi
  have ht₃_eq : t₃.orientation h = t₃_hi.orientation h :=
    HoferLocal.PathIndependence.proved h T p r k δ d₀.glued d₁.glued t₃ t₃_hi
  -- Low-weight naturality
  let y₁ : m₁_lo.orientation := (ray₁₀.orientUp h).symm x₁
  let y₂ : m₂_lo.orientation := (ray₂₀.orientUp h).symm x₂
  have hnat_lo : Φ₁_lo (t₁_lo.orientation h y₁ ⊗ₜ[ℤ] t₂_lo.orientation h y₂) =
      t₃_lo.orientation h (Φ₀_lo (y₁ ⊗ₜ[ℤ] y₂)) :=
    hL₀_lo L hL_lo d₀_lo S₀_lo κ₀_lo Φ₀_lo d₁_lo S₁_lo κ₁_lo Φ₁_lo
      t₁_lo t₂_lo t₃_lo hpre₀_lo hL2₀_lo hM₀_lo hG₀_lo hF₀_lo
      hpre₁_lo hL2₁_lo hM₁_lo hG₁_lo hF₁_lo y₁ y₂
  -- Gluing compatibility along weight rays at both endpoints
  have hcompat₀ := gluing_weight_compat_of_matches h hp₁₀ hm₁₀ hp₂₀ hm₂₀ d₀ d₀_lo hp₃₀ hm₃₀
    hshift₀ ray₁₀ ray₂₀ ray₃₀ C₁₀ C₂₀ S₀ S₀_lo hM₀ hM₀_lo κ₀ κ₀_lo hG₀ hG₀_lo Φ₀ Φ₀_lo hF₀ hF₀_lo
    y₁ y₂
  have hcompat₁ := gluing_weight_compat_of_matches h hp₁₁ hm₁₁ hp₂₁ hm₂₁ d₁ d₁_lo hp₃₁ hm₃₁
    hshift₁ ray₁₁ ray₂₁ ray₃₁ C₁₁ C₂₁ S₁ S₁_lo hM₁ hM₁_lo κ₁ κ₁_lo hG₁ hG₁_lo Φ₁ Φ₁_lo hF₁ hF₁_lo
    (t₁_lo.orientation h y₁) (t₂_lo.orientation h y₂)
  -- Chase the diagram
  have hx₁ : t₁.orientation h x₁ = ray₁₁.orientUp h (t₁_lo.orientation h y₁) := by
    rw [ht₁_eq, ht₁_hi]
    simp only [LinearEquiv.trans_apply, y₁]
  have hx₂ : t₂.orientation h x₂ = ray₂₁.orientUp h (t₂_lo.orientation h y₂) := by
    rw [ht₂_eq, ht₂_hi]
    simp only [LinearEquiv.trans_apply, y₂]
  have hΦ₀_eq : Φ₀ (x₁ ⊗ₜ[ℤ] x₂) = ray₃₀.orientUp h (Φ₀_lo (y₁ ⊗ₜ[ℤ] y₂)) := by
    rw [hcompat₀]
    simp only [y₁, y₂, LinearEquiv.apply_symm_apply]
  rw [hx₁, hx₂, ← hcompat₁, hnat_lo, hΦ₀_eq, ht₃_eq, ht₃_hi]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight
end
