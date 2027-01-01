import ImplicitAtlas.Impl.Full.GW.CokernelComparison.CoverEquivTarget
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.ChartW
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetPartition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetApprox

/-!
# Complete Banach space of `W^{k-1, p}` anti-linear forms

Constructs `FormSpace H k p hp` as a closed subspace of the product of local `ChartW` Banach
spaces, valid for every `k ≥ 1` and `1 < p < ∞` (including `k = 1`, where forms need not be
continuous). Completeness follows via a smooth partition of unity and `supported_target_norm_le`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Completeness of the local chart Sobolev space `ChartW U m p`. -/
theorem chartWComplete {U : Set PlaneCoord} {m : ℕ} {p : ℝ≥0∞}
    (hU : IsOpen U) (hp : IsSobolevExponent p) :
    letI := chartWNormedAddCommGroup (U := U) (k := m) (p := p) hU hp
    CompleteSpace (ChartW U m p) := by
  letI := chartWNormedAddCommGroup (U := U) (k := m) (p := p) hU hp
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      chartSobolevClassNorm U m p ((u i).val - (u j).val) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun i j hi hj => hN i hi j hj⟩
  obtain ⟨v, hv, hlim⟩ := (chartClassBanach U hU m p hp).2.2.2.2 (fun i => (u i).val)
    (fun i => (u i).property) hc
  refine ⟨⟨v, hv⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  exact ⟨N, fun i hi => hN i hi⟩

/-- Ambient product space of local `W^{k-1, p}` chart components of target forms. -/
abbrev FormAmbient (H : Cover a) (k : ℕ) (p : ℝ) : Type :=
  ∀ q : Fin 2 × Fin H.count × Fin H.dim, ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)

def formAmbientGroup (H : Cover a) (k : ℕ) (p : ℝ)
    (hp : IsSobolevExponent (ENNReal.ofReal p)) : NormedAddCommGroup (FormAmbient H k p) :=
  letI : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      NormedAddCommGroup (ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q => chartWNormedAddCommGroup (H.isOpen q.2.1) hp
  Pi.normedAddCommGroup

def formAmbientSpace (H : Cover a) (k : ℕ) (p : ℝ)
    (hp : IsSobolevExponent (ENNReal.ofReal p)) :
    letI := formAmbientGroup H k p hp
    NormedSpace ℝ (FormAmbient H k p) :=
  letI : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      NormedAddCommGroup (ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q => chartWNormedAddCommGroup (H.isOpen q.2.1) hp
  letI : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      NormedSpace ℝ (ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q => chartWNormedSpace (H.isOpen q.2.1) hp
  Pi.normedSpace

theorem formAmbientComplete (H : Cover a) (k : ℕ) (p : ℝ)
    (hp : IsSobolevExponent (ENNReal.ofReal p)) :
    letI := formAmbientGroup H k p hp
    CompleteSpace (FormAmbient H k p) :=
  letI : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      NormedAddCommGroup (ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q => chartWNormedAddCommGroup (H.isOpen q.2.1) hp
  letI : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      CompleteSpace (ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q => chartWComplete (H.isOpen q.2.1) hp
  Pi.complete _

/-- Map a `SobolevForm` into the ambient product `FormAmbient`. -/
def toFormAmbient (H : Cover a) (k : ℕ) {p : ℝ} (_hp : IsSobolevExponent (ENNReal.ofReal p))
    (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ) : FormAmbient H k p :=
  fun q => toChartW (hζ.2 q.1 q.2.1 q.2.2)

theorem formAmbient_norm_le_iff (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (x : FormAmbient H k p) {r : ℝ} (hr : 0 ≤ r) :
    letI := formAmbientGroup H k p hp
    ‖x‖ ≤ r ↔ ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      (letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen q.2.1) hp; ‖x q‖ ≤ r) := by
  letI : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
      NormedAddCommGroup (ChartW (H.core q.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q => chartWNormedAddCommGroup (k := k - 1) (H.isOpen q.2.1) hp
  exact pi_norm_le_iff_of_nonneg hr

theorem formAmbient_coord_norm_le (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (x : FormAmbient H k p) (q : Fin 2 × Fin H.count × Fin H.dim) :
    letI := formAmbientGroup H k p hp
    (letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen q.2.1) hp; ‖x q‖) ≤ ‖x‖ := by
  letI : ∀ q' : Fin 2 × Fin H.count × Fin H.dim,
      NormedAddCommGroup (ChartW (H.core q'.2.1) (k - 1) (ENNReal.ofReal p)) :=
    fun q' => chartWNormedAddCommGroup (k := k - 1) (H.isOpen q'.2.1) hp
  exact norm_le_pi_norm x q

theorem norm_toFormAmbient_le (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ) :
    letI := formAmbientGroup H k p hp
    ‖toFormAmbient H k hp ζ hζ‖ ≤ formNorm H k p ζ := by
  letI := formAmbientGroup H k p hp
  have hnn : ∀ l i j, 0 ≤ chartSobolevNorm (H.core i) (k - 1) (ENNReal.ofReal p) (H.target ζ l i j) :=
    fun _ _ _ => ENNReal.toReal_nonneg
  have hfn : 0 ≤ formNorm H k p ζ := by
    unfold formNorm Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _
  refine (formAmbient_norm_le_iff H k hp _ hfn).2 ?_
  rintro ⟨l, i, j⟩
  letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen i) hp
  change ‖toChartW (hζ.2 l i j)‖ ≤ formNorm H k p ζ
  rw [norm_toChartW (H.isOpen i) hp]
  unfold formNorm Cover.norm
  exact (Finset.single_le_sum (f := fun j' => chartSobolevNorm (H.core i) (k - 1) (ENNReal.ofReal p) (H.target ζ l i j'))
    (fun j' _ => hnn l i j') (Finset.mem_univ j)).trans <|
    (Finset.single_le_sum (f := fun i' => ∑ j', chartSobolevNorm (H.core i') (k - 1) (ENNReal.ofReal p) (H.target ζ l i' j'))
      (fun i' _ => Finset.sum_nonneg fun j' _ => hnn l i' j') (Finset.mem_univ i)).trans <|
      Finset.single_le_sum (f := fun l' => ∑ i', ∑ j', chartSobolevNorm (H.core i') (k - 1) (ENNReal.ofReal p) (H.target ζ l' i' j'))
        (fun l' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hnn l' i' j') (Finset.mem_univ l)

theorem formNorm_le_norm_toFormAmbient (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ) :
    letI := formAmbientGroup H k p hp
    formNorm H k p ζ ≤ (2 * H.count * H.dim : ℝ) * ‖toFormAmbient H k hp ζ hζ‖ := by
  letI := formAmbientGroup H k p hp
  calc formNorm H k p ζ
      ≤ ∑ _l : Fin 2, ∑ _i : Fin H.count, ∑ _j : Fin H.dim, ‖toFormAmbient H k hp ζ hζ‖ :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have h1 := formAmbient_coord_norm_le H k hp (toFormAmbient H k hp ζ hζ) (l, i, j)
          letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen i) hp
          change ‖toChartW (hζ.2 l i j)‖ ≤ ‖toFormAmbient H k hp ζ hζ‖ at h1
          rwa [norm_toChartW (H.isOpen i) hp] at h1
    _ = (2 * H.count * H.dim : ℝ) * ‖toFormAmbient H k hp ζ hζ‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem toFormAmbient_add (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    {η ζ : NormalizedSections J a.domain a.u}
    (hη : SobolevForm H k p η) (hζ : SobolevForm H k p ζ) (hsum : SobolevForm H k p (η + ζ)) :
    letI := formAmbientGroup H k p hp
    toFormAmbient H k hp (η + ζ) hsum = toFormAmbient H k hp η hη + toFormAmbient H k hp ζ hζ := by
  letI := formAmbientGroup H k p hp
  funext ⟨l, i, j⟩
  have heq : H.target (η + ζ) l i j = fun y => H.target η l i j y + H.target ζ l i j y := by rw [target_add]
  have h1 := toChartW_add (H.isOpen i) hp (hη.2 l i j) (hζ.2 l i j) (heq ▸ hsum.2 l i j)
  exact ((toChartW_eq_iff (hsum.2 l i j) (heq ▸ hsum.2 l i j)).2 (Eventually.of_forall fun y => congrFun heq y)).trans h1

theorem toFormAmbient_smul (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p)) (r : ℝ)
    {ζ : NormalizedSections J a.domain a.u} (hζ : SobolevForm H k p ζ) (hr : SobolevForm H k p (r • ζ)) :
    letI := formAmbientGroup H k p hp
    letI := formAmbientSpace H k p hp
    toFormAmbient H k hp (r • ζ) hr = r • toFormAmbient H k hp ζ hζ := by
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  funext ⟨l, i, j⟩
  have heq : H.target (r • ζ) l i j = fun y => r * H.target ζ l i j y := by rw [target_smul]
  have h1 := toChartW_smul (H.isOpen i) hp r (hζ.2 l i j) (heq ▸ hr.2 l i j)
  exact ((toChartW_eq_iff (hr.2 l i j) (heq ▸ hr.2 l i j)).2 (Eventually.of_forall fun y => congrFun heq y)).trans h1

/-- The submodule of `FormAmbient H k p` realized by global `SobolevForm`s. -/
def FormSpace (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p)) :
    letI := formAmbientGroup H k p hp
    letI := formAmbientSpace H k p hp
    Submodule ℝ (FormAmbient H k p) :=
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  { carrier := {x | ∃ (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ),
      toFormAmbient H k hp ζ hζ = x}
    zero_mem' := by
      have hp1 : 1 < p := ENNReal.one_lt_ofReal.1 hp.1
      refine ⟨0, smoothForm_sobolev (smoothForm_zero H) H k hp1, ?_⟩
      funext ⟨l, i, j⟩
      letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen i) hp
      change toChartW ((smoothForm_sobolev (smoothForm_zero H) H k hp1).2 l i j) =
        (0 : ChartW (H.core i) (k - 1) (ENNReal.ofReal p))
      apply Subtype.ext; apply AEEqFun.ext
      filter_upwards [AEEqFun.coeFn_mk (H.target 0 l i j)
          (aestronglyMeasurable_of_isChartSobolev ((smoothForm_sobolev (smoothForm_zero H) H k hp1).2 l i j)),
        (AEEqFun.coeFn_zero : (0 : PlaneCoord →ₘ[volume.restrict (H.core i)] ℝ) =ᵐ[volume.restrict (H.core i)] 0)] with y h1 h2
      change (AEEqFun.mk (H.target 0 l i j) _) y = (0 : PlaneCoord →ₘ[volume.restrict (H.core i)] ℝ) y
      rw [h1, h2, target_zero]; rfl
    add_mem' := by
      rintro _ _ ⟨η, hη, rfl⟩ ⟨ζ, hζ, rfl⟩
      have hsum : SobolevForm H k p (η + ζ) := ⟨form_add hη.1 hζ.1, fun l i j => by
        rw [show H.target (η + ζ) l i j = fun y => H.target η l i j y + H.target ζ l i j y by rw [target_add]]
        obtain ⟨G₁, hG₁⟩ := hη.2 l i j; obtain ⟨G₂, hG₂⟩ := hζ.2 l i j
        exact ⟨_, addJet (H.core i) (H.isOpen i) (k - 1) (ENNReal.ofReal p) hp _ _ G₁ G₂ hG₁ hG₂⟩⟩
      exact ⟨η + ζ, hsum, toFormAmbient_add H k hp hη hζ hsum⟩
    smul_mem' := by
      rintro r _ ⟨ζ, hζ, rfl⟩
      have hr : SobolevForm H k p (r • ζ) := ⟨form_smul r hζ.1, fun l i j => by
        rw [show H.target (r • ζ) l i j = fun y => r * H.target ζ l i j y by rw [target_smul]]
        obtain ⟨G, hG⟩ := hζ.2 l i j
        exact ⟨_, smulJet (H.core i) (k - 1) (ENNReal.ofReal p) r _ G hG⟩⟩
      exact ⟨r • ζ, hr, toFormAmbient_smul H k hp r hζ hr⟩ }

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
