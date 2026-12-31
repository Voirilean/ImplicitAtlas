import Mathlib
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.Basic

noncomputable section

open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

/-! ### Local chart Sobolev space `W^{k,p}(U)` as a normed space -/

section ChartW

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult

variable {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞}

theorem aestronglyMeasurable_of_isChartSobolev {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) : AEStronglyMeasurable f (volume.restrict U) := by
  obtain ⟨G, hG⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  exact (hG (0, 0) h00).2.1.congr (hG (0, 0) h00).1.symm

/-- Subtype of almost-everywhere classes in `W^{k,p}(U)`. -/
abbrev ChartW (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) : Type :=
  {F : PlaneCoord →ₘ[volume.restrict U] ℝ // F ∈ ChartSobolevClasses U k p}

/-- Submodule structure on `ChartSobolevClasses U k p`. -/
def chartSobolevSubmodule (hU : IsOpen U) (hp : IsSobolevExponent p) :
    Submodule ℝ (PlaneCoord →ₘ[volume.restrict U] ℝ) where
  carrier := ChartSobolevClasses U k p
  zero_mem' := by
    refine ⟨_, congrJet U k p _ _ _ (AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ)).symm
      (zeroJet U k p)⟩
  add_mem' := by
    rintro f g ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨_, congrJet U k p _ _ _ (AEEqFun.coeFn_add f g).symm
      (addJet U hU k p hp f g F G hF hG)⟩
  smul_mem' := by
    rintro c f ⟨F, hF⟩
    exact ⟨_, congrJet U k p _ _ _ (AEEqFun.coeFn_smul c f).symm
      (smulJet U k p c f F hF)⟩

def chartWNormedAddCommGroup (hU : IsOpen U) (hp : IsSobolevExponent p) :
    NormedAddCommGroup (ChartW U k p) :=
  letI S := chartSobolevSubmodule (U := U) (k := k) (p := p) hU hp
  letI : AddCommGroup (ChartW U k p) := S.toAddSubgroup.toAddCommGroup
  have hnorm_zero : ∀ f : ChartW U k p, chartSobolevClassNorm U k p f.val = 0 ↔ f = 0 := fun f => by
    change chartSobolevNorm U k p f.val = 0 ↔ f = 0
    rw [chartNorm_eq_zero_iff U hU k p hp f.val f.property]
    constructor
    · intro h
      exact Subtype.ext (AEEqFun.ext (h.trans (AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ)).symm))
    · rintro rfl
      exact AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ)
  have hnorm_add : ∀ f g : ChartW U k p,
      chartSobolevClassNorm U k p (f + g).val ≤
        chartSobolevClassNorm U k p f.val + chartSobolevClassNorm U k p g.val := fun f g => by
    change chartSobolevNorm U k p (f.val + g.val : PlaneCoord →ₘ[volume.restrict U] ℝ) ≤ _
    rw [chartSobolevNorm_congr_ae (AEEqFun.coeFn_add f.val g.val)]
    exact chartNorm_add_le U hU k p hp f.val g.val f.property g.property
  have hnorm_neg : ∀ f : ChartW U k p,
      chartSobolevClassNorm U k p (-f).val = chartSobolevClassNorm U k p f.val := fun f => by
    change chartSobolevNorm U k p (-f.val : PlaneCoord →ₘ[volume.restrict U] ℝ) =
      chartSobolevNorm U k p f.val
    have hneg : ((-f.val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) =ᵐ[volume.restrict U]
        fun x => (-1 : ℝ) * f.val x := by
      filter_upwards [AEEqFun.coeFn_neg f.val] with x hx
      simp [hx]
    rw [chartSobolevNorm_congr_ae hneg, chartNorm_smul U hU k p hp (-1) f.val f.property]
    simp
  { norm := fun f => chartSobolevClassNorm U k p f.val
    dist := fun f g => chartSobolevClassNorm U k p (f - g).val
    dist_self := fun f => by
      change chartSobolevClassNorm U k p (f - f).val = 0
      rw [sub_self]
      exact (hnorm_zero 0).2 rfl
    dist_comm := fun f g => by
      change chartSobolevClassNorm U k p (f - g).val = chartSobolevClassNorm U k p (g - f).val
      rw [← neg_sub, hnorm_neg]
    dist_triangle := fun f g h => by
      change chartSobolevClassNorm U k p (f - h).val ≤
        chartSobolevClassNorm U k p (f - g).val + chartSobolevClassNorm U k p (g - h).val
      have heq : f - h = (f - g) + (g - h) := by abel
      rw [heq]
      exact hnorm_add (f - g) (g - h)
    eq_of_dist_eq_zero := fun h => sub_eq_zero.1 ((hnorm_zero _).1 h)
    dist_eq := fun _ _ => rfl }

def chartWNormedSpace (hU : IsOpen U) (hp : IsSobolevExponent p) :
    letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
    NormedSpace ℝ (ChartW U k p) :=
  letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
  letI S := chartSobolevSubmodule (U := U) (k := k) (p := p) hU hp
  { smul := fun c f => ⟨c • f.val, S.smul_mem c f.property⟩
    one_smul := fun f => Subtype.ext (one_smul ℝ f.val)
    mul_smul := fun a b f => Subtype.ext (mul_smul a b f.val)
    smul_zero := fun c => Subtype.ext (smul_zero c)
    smul_add := fun c f g => Subtype.ext (smul_add c f.val g.val)
    add_smul := fun a b f => Subtype.ext (add_smul a b f.val)
    zero_smul := fun f => Subtype.ext (zero_smul ℝ f.val)
    norm_smul_le := fun c f => by
      change chartSobolevNorm U k p (c • f.val : PlaneCoord →ₘ[volume.restrict U] ℝ) ≤
        ‖c‖ * chartSobolevNorm U k p f.val
      rw [chartSobolevNorm_congr_ae (AEEqFun.coeFn_smul c f.val)]
      have h : (c • (f.val : PlaneCoord → ℝ)) = (fun x => c * f.val x) := rfl
      rw [h, chartNorm_smul U hU k p hp c f.val f.property, Real.norm_eq_abs] }

/-- Construct an element of `ChartW U k p` from a Sobolev function. -/
def toChartW {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) : ChartW U k p :=
  ⟨AEEqFun.mk f (aestronglyMeasurable_of_isChartSobolev hf), by
    obtain ⟨G, hG⟩ := hf
    exact ⟨G, congrJet U k p _ _ _ (AEEqFun.coeFn_mk f _).symm hG⟩⟩

theorem norm_toChartW (hU : IsOpen U) (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) :
    letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
    ‖toChartW hf‖ = chartSobolevNorm U k p f := by
  letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
  change chartSobolevNorm U k p (AEEqFun.mk f _) = chartSobolevNorm U k p f
  exact chartSobolevNorm_congr_ae (AEEqFun.coeFn_mk f _)

theorem toChartW_eq_iff {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) :
    toChartW hf = toChartW hg ↔ f =ᵐ[volume.restrict U] g := by
  constructor
  · intro h
    have hval : (toChartW hf).val = (toChartW hg).val := congrArg Subtype.val h
    exact AEEqFun.mk_eq_mk.1 hval
  · intro h
    exact Subtype.ext (AEEqFun.mk_eq_mk.2 h)

theorem toChartW_add (hU : IsOpen U) (hp : IsSobolevExponent p) {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) (hg : IsChartSobolev U k p g)
    (hfg : IsChartSobolev U k p (fun x => f x + g x)) :
    letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
    toChartW hfg = toChartW hf + toChartW hg := by
  letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
  exact Subtype.ext (AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans
    (((AEEqFun.coeFn_mk f _).symm.add (AEEqFun.coeFn_mk g _).symm).trans
      (AEEqFun.coeFn_add _ _).symm)))

theorem toChartW_smul (hU : IsOpen U) (hp : IsSobolevExponent p) (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) (hcf : IsChartSobolev U k p (fun x => c * f x)) :
    letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
    letI := chartWNormedSpace (U := U) (k := k) (p := p) hU hp
    toChartW hcf = c • toChartW hf := by
  letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
  letI := chartWNormedSpace (U := U) (k := k) (p := p) hU hp
  exact Subtype.ext (AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans
    (((AEEqFun.coeFn_mk f _).symm.const_smul c).trans
      (AEEqFun.coeFn_smul c _).symm)))

/-- Continuous bilinear multiplication `W^{j,p}(U) × W^{j,p}(U) → W^{j,p}(V)` for `V ⊂⊂ U`
when `j p > 2`. -/
theorem exists_mulCLM {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (j : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hc : ChartSobolevPointwiseCondition j 0 p) :
    letI := chartWNormedAddCommGroup (U := U) (k := j) (p := p) hU hp
    letI := chartWNormedSpace (U := U) (k := j) (p := p) hU hp
    letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
    letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
    ∃ B : ChartW U j p →L[ℝ] ChartW U j p →L[ℝ] ChartW V j p,
      (∀ f g : ChartW U j p,
        ((B f g).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V] fun y => f.val y * g.val y) ∧
      ∀ (f g : PlaneCoord → ℝ) (hf : IsChartSobolev U j p f) (hg : IsChartSobolev U j p g)
        (hfg : IsChartSobolev V j p (fun y => f y * g y)),
        B (toChartW hf) (toChartW hg) = toChartW hfg := by
  letI := chartWNormedAddCommGroup (U := U) (k := j) (p := p) hU hp
  letI := chartWNormedSpace (U := U) (k := j) (p := p) hU hp
  letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
  letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
  obtain ⟨C, _, hprod⟩ := product_local hU hV hVU j p hp hc
  have hsub : V ⊆ U := subset_closure.trans hVU.2
  let Bfun : ChartW U j p → ChartW U j p → ChartW V j p := fun f g =>
    toChartW (hprod f.val g.val f.property g.property).1
  let Blin : ChartW U j p →ₗ[ℝ] ChartW U j p →ₗ[ℝ] ChartW V j p :=
    LinearMap.mk₂ ℝ Bfun
      (fun f₁ f₂ g => by
        rw [← toChartW_add hV hp (hprod f₁.val g.val f₁.property g.property).1
          (hprod f₂.val g.val f₂.property g.property).1
          (by
            obtain ⟨G1, hG1⟩ := (hprod f₁.val g.val f₁.property g.property).1
            obtain ⟨G2, hG2⟩ := (hprod f₂.val g.val f₂.property g.property).1
            exact ⟨_, addJet V hV j p hp _ _ G1 G2 hG1 hG2⟩), toChartW_eq_iff]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (AEEqFun.coeFn_add f₁.val f₂.val)]
          with y hy
        change ((f₁.val + f₂.val : PlaneCoord →ₘ[volume.restrict U] ℝ) y) * g.val y =
          f₁.val y * g.val y + f₂.val y * g.val y
        rw [hy, Pi.add_apply, add_mul])
      (fun c f g => by
        rw [← toChartW_smul hV hp c (hprod f.val g.val f.property g.property).1
          (by
            obtain ⟨G1, hG1⟩ := (hprod f.val g.val f.property g.property).1
            exact ⟨_, smulJet V j p c _ G1 hG1⟩), toChartW_eq_iff]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (AEEqFun.coeFn_smul c f.val)]
          with y hy
        change ((c • f.val : PlaneCoord →ₘ[volume.restrict U] ℝ) y) * g.val y =
          c * (f.val y * g.val y)
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun f g₁ g₂ => by
        rw [← toChartW_add hV hp (hprod f.val g₁.val f.property g₁.property).1
          (hprod f.val g₂.val f.property g₂.property).1
          (by
            obtain ⟨G1, hG1⟩ := (hprod f.val g₁.val f.property g₁.property).1
            obtain ⟨G2, hG2⟩ := (hprod f.val g₂.val f.property g₂.property).1
            exact ⟨_, addJet V hV j p hp _ _ G1 G2 hG1 hG2⟩), toChartW_eq_iff]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (AEEqFun.coeFn_add g₁.val g₂.val)]
          with y hy
        change f.val y * ((g₁.val + g₂.val : PlaneCoord →ₘ[volume.restrict U] ℝ) y) =
          f.val y * g₁.val y + f.val y * g₂.val y
        rw [hy, Pi.add_apply, mul_add])
      (fun c f g => by
        rw [← toChartW_smul hV hp c (hprod f.val g.val f.property g.property).1
          (by
            obtain ⟨G1, hG1⟩ := (hprod f.val g.val f.property g.property).1
            exact ⟨_, smulJet V j p c _ G1 hG1⟩), toChartW_eq_iff]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (AEEqFun.coeFn_smul c g.val)]
          with y hy
        change f.val y * ((c • g.val : PlaneCoord →ₘ[volume.restrict U] ℝ) y) =
          c * (f.val y * g.val y)
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm])
  let B := Blin.mkContinuous₂ C fun f g => by
    change ‖toChartW (hprod f.val g.val f.property g.property).1‖ ≤
      C * chartSobolevNorm U j p f.val * chartSobolevNorm U j p g.val
    rw [norm_toChartW hV hp]
    exact (hprod f.val g.val f.property g.property).2
  refine ⟨B, fun f g => AEEqFun.coeFn_mk _ _, fun f g hf hg hfg => ?_⟩
  change toChartW (hprod (toChartW hf).val (toChartW hg).val (toChartW hf).property
    (toChartW hg).property).1 = toChartW hfg
  rw [toChartW_eq_iff]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (AEEqFun.coeFn_mk f _),
    ae_restrict_of_ae_restrict_of_subset hsub (AEEqFun.coeFn_mk g _)] with y hyf hyg
  dsimp only [toChartW]
  rw [hyf, hyg]

end ChartW

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
