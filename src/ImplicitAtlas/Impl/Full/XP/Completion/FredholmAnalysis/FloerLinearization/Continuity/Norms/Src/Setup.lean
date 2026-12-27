import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart

/-!
# Setup and topology helpers for `FloerGeometricSrcNormsContinuous`

Unpacks `SameNormChoiceData` casts into fixed-target expressions, constructs open neighborhoods in
`FloerOperatorTopology` from `FloerBasic.core` and `FloerBasic.tail`, bounds extra patches via
`FloerModels` comparison, and provides reverse triangle inequalities and thickening helpers.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open scoped Manifold ContDiff Topology ENNReal BigOperators

/-! ### Pairing vectors in `Fin (n + n) → ℝ` -/

/-- Continuous linear equivalence pairing two `Fin n → ℝ` vectors into `Fin (n + n) → ℝ`. -/
def pairEquiv (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun v => (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
      left_inv := fun p => by
        ext i
        · exact Fin.append_left p.1 p.2 i
        · exact Fin.append_right p.1 p.2 i
      right_inv := fun v => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact Fin.append_left _ _ j
        · exact Fin.append_right _ _ j
      map_add' := fun p q => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact (Fin.append_left _ _ j).trans (by
            show p.1 j + q.1 j = Fin.append p.1 p.2 (Fin.castAdd n j) + Fin.append q.1 q.2 (Fin.castAdd n j)
            rw [Fin.append_left, Fin.append_left])
        · exact (Fin.append_right _ _ j).trans (by
            show p.2 j + q.2 j = Fin.append p.1 p.2 (Fin.natAdd n j) + Fin.append q.1 q.2 (Fin.natAdd n j)
            rw [Fin.append_right, Fin.append_right])
      map_smul' := fun r p => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact (Fin.append_left _ _ j).trans (by
            show r * p.1 j = r * Fin.append p.1 p.2 (Fin.castAdd n j)
            rw [Fin.append_left])
        · exact (Fin.append_right _ _ j).trans (by
            show r * p.2 j = r * Fin.append p.1 p.2 (Fin.natAdd n j)
            rw [Fin.append_right]) }

@[simp] theorem pairEquiv_apply_castAdd {n : ℕ} (u v : Fin n → ℝ) (i : Fin n) :
    pairEquiv n (u, v) (Fin.castAdd n i) = u i := by
  change Fin.append u v (Fin.castAdd n i) = u i
  exact Fin.append_left u v i

@[simp] theorem pairEquiv_apply_natAdd {n : ℕ} (u v : Fin n → ℝ) (i : Fin n) :
    pairEquiv n (u, v) (Fin.natAdd n i) = v i := by
  change Fin.append u v (Fin.natAdd n i) = v i
  exact Fin.append_right u v i

theorem norm_pairEquiv_sub {n : ℕ} (u v₁ v₂ : Fin n → ℝ) :
    ‖pairEquiv n (u, v₂) - pairEquiv n (u, v₁)‖ = ‖v₂ - v₁‖ := by
  have h1 : ∀ i : Fin (n + n), ‖(pairEquiv n (u, v₂) - pairEquiv n (u, v₁)) i‖ ≤ ‖v₂ - v₁‖ := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [norm_nonneg]
    · simp only [Pi.sub_apply, pairEquiv_apply_natAdd]
      exact norm_le_pi_norm (v₂ - v₁) j
  have h2 : ∀ j : Fin n, ‖(v₂ - v₁) j‖ ≤ ‖pairEquiv n (u, v₂) - pairEquiv n (u, v₁)‖ := by
    intro j
    have := norm_le_pi_norm (pairEquiv n (u, v₂) - pairEquiv n (u, v₁)) (Fin.natAdd n j)
    simpa only [Pi.sub_apply, pairEquiv_apply_natAdd] using this
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h1)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h2)

/-! ### Thickening helpers -/

/-- Given `closure V ⊆ O` with `IsCompact (closure V)` and `IsOpen O`, find an intermediate open
set `U` with `IsChartRelCompact V U` and `IsChartRelCompact U O`. -/
theorem exists_relCompact_thickening {V O : Set PlaneCoord}
    (hVc : IsCompact (closure V)) (hOo : IsOpen O) (hVO : closure V ⊆ O) :
    ∃ U : Set PlaneCoord, IsOpen U ∧ IsChartRelCompact V U ∧ IsChartRelCompact U O := by
  by_cases hne : (closure V).Nonempty
  · obtain ⟨r, hr, hsub⟩ := hVc.exists_thickening_subset_open hOo hVO
    refine ⟨Metric.thickening (r / 2) (closure V), Metric.isOpen_thickening,
      ⟨hVc, Metric.self_subset_thickening (half_pos hr) _⟩, ?_⟩
    have hcl : closure (Metric.thickening (r / 2) (closure V)) ⊆
        Metric.cthickening (r / 2) (closure V) :=
      Metric.closure_thickening_subset_cthickening _ _
    have hct : Metric.cthickening (r / 2) (closure V) ⊆ Metric.thickening r (closure V) :=
      Metric.cthickening_subset_thickening' (by positivity) (half_lt_self hr) _
    exact ⟨hVc.cthickening.of_isClosed_subset isClosed_closure hcl, (hcl.trans hct).trans hsub⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hVe : V = ∅ := Set.subset_eq_empty subset_closure hne
    refine ⟨∅, isOpen_empty, ⟨by simp [hVe], by simp [hVe]⟩, ⟨by simp, by simp⟩⟩

/-! ### Compact neighborhood helper in `ℝ × (Fin n → ℝ)` -/

theorem exists_compact_cthickening {n : ℕ} {W K₀ : Set (ℝ × (Fin n → ℝ))}
    (hWo : IsOpen W) (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (Metric.cthickening r K₀) ∧ Metric.cthickening r K₀ ⊆ W := by
  by_cases hne : K₀.Nonempty
  · obtain ⟨r, hr, hsub'⟩ := hK₀.exists_thickening_subset_open hWo hsub
    refine ⟨r / 2, half_pos hr, hK₀.cthickening,
      (Metric.cthickening_subset_thickening' (by positivity) (half_lt_self hr) K₀).trans hsub'⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, one_pos, by simp, by simp⟩

/-! ### Openness of `FloerBasic.core` and `FloerBasic.tail` in `FloerOperatorTopology` -/

section OpenSets

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

def fiberCoreSet (u₁ : FloerCylinderMap T p q) (base : T.M) (V : Set PlaneCoord)
    (dim : ℕ) (frame : T.E ≃L[ℝ] (Fin dim → ℝ)) (η : ℝ) :
    Set (FloerParameterFiber T p q k δ) :=
  {x | x.castMap.inPatch base V ∧
    ∀ i, chartSobolevENorm V k 2
      (fun y => x.castMap.coord base frame y i - u₁.coord base frame y i) < ENNReal.ofReal η}

theorem isOpen_fiberCoreSet {u₁ : FloerCylinderMap T p q} (hu₁ : u₁.weighted k δ)
    (base : T.M) (V : Set PlaneCoord) (hVo : IsOpen V) (hVc : IsCompact (closure V))
    (hin : u₁.inPatch base V) (dim : ℕ) (frame : T.E ≃L[ℝ] (Fin dim → ℝ))
    {η : ℝ} (hη : 0 < η) :
    @IsOpen _ (FloerOperatorTopology T p q k δ) (fiberCoreSet u₁ base V dim frame η) := by
  unfold FloerOperatorTopology
  rw [isOpen_iSup_iff]
  intro R
  rw [isOpen_coinduced]
  refine ⟨{z : FloerPair T p q | z.2.inPatch base V ∧
    ∀ i, chartSobolevENorm V k 2 (fun y => z.2.coord base frame y i - u₁.coord base frame y i) <
      ENNReal.ofReal η}, ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem
      (FloerBasic.core u₁ hu₁ base V hVo hVc hin dim frame η hη)
  · ext a
    rfl

theorem mem_fiberCoreSet_self {x₁ : FloerParameterFiber T p q k δ}
    (base : T.M) (V : Set PlaneCoord)
    (hin : x₁.castMap.inPatch base V) (dim : ℕ) (frame : T.E ≃L[ℝ] (Fin dim → ℝ))
    {η : ℝ} (hη : 0 < η) :
    x₁ ∈ fiberCoreSet x₁.castMap base V dim frame η := by
  refine ⟨hin, fun i => ?_⟩
  have h0 : (fun y => x₁.castMap.coord base frame y i - x₁.castMap.coord base frame y i) =
      fun _ => 0 := by funext y; simp
  rw [h0, FloerEndMap.Topo.enorm_zero]
  exact ENNReal.ofReal_pos.2 hη

def fiberTailSet (u₁ : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (N : ℝ) (η : ℝ) :
    Set (FloerParameterFiber T p q k δ) :=
  {x | x.castMap.inTube b A N ∧
    FloerTailBound k δ N (fun y => x.castMap.logAt b A y - u₁.logAt b A y)
      (ENNReal.ofReal (η ^ 2))}

theorem isOpen_fiberTailSet {u₁ : FloerCylinderMap T p q} (hu₁ : u₁.weighted k δ)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) (N : ℝ) (hN : 0 ≤ N)
    (hon : u₁.onEnd b A k δ N) {η : ℝ} (hη : 0 < η) :
    @IsOpen _ (FloerOperatorTopology T p q k δ) (fiberTailSet u₁ b A N η) := by
  unfold FloerOperatorTopology
  rw [isOpen_iSup_iff]
  intro R
  rw [isOpen_coinduced]
  refine ⟨{z : FloerPair T p q | z.2.inTube b A N ∧
    FloerTailBound k δ N (fun y => z.2.logAt b A y - u₁.logAt b A y)
      (ENNReal.ofReal (η ^ 2))}, ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem
      (FloerBasic.tail u₁ hu₁ b A (Set.mem_univ A) N hN hon η hη)
  · ext a
    rfl

theorem mem_fiberTailSet_self {x₁ : FloerParameterFiber T p q k δ} (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (N : ℝ)
    (hin : x₁.castMap.inTube b A N) {η : ℝ} (hη : 0 < η) :
    x₁ ∈ fiberTailSet x₁.castMap b A N η := by
  refine ⟨hin, fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  · have h0 : (fun y => (x₁.castMap.logAt b A y - x₁.castMap.logAt b A y) i) = fun _ => 0 := by
      funext y; simp
    rw [h0]
    exact FloerEndMap.Topo.word_zero (endStrip N) (chartDirectionWord ab)
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero, lintegral_zero,
      Finset.sum_const_zero]
    exact ENNReal.ofReal_pos.2 (sq_pos_of_pos hη)

end OpenSets

/-! ### Reverse triangle inequalities -/

theorem abs_sub_sobolevNormVec_le {ι : Type*} [Fintype ι] {V : Set PlaneCoord} (hVo : IsOpen V)
    {m : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec V m 2 f) (hg : IsChartSobolevVec V m 2 g) :
    |chartSobolevNormVec V m 2 f - chartSobolevNormVec V m 2 g| ≤
      chartSobolevNormVec V m 2 (f - g) := by
  have hneg : ∀ h : PlaneCoord → ι → ℝ, IsChartSobolevVec V m 2 h →
      IsChartSobolevVec V m 2 (-h) ∧ chartSobolevNormVec V m 2 (-h) = chartSobolevNormVec V m 2 h := by
    intro h hh
    have hsm : -h = (-1 : ℝ) • h := by funext y; simp
    have hh' : IsChartSobolevVec V m 2 (-h) := fun i => by
      obtain ⟨G, hG⟩ := hh i
      exact ⟨fun ab y => -G ab y, fun ab hab =>
        ⟨FloerEndMap.Topo.word_neg (chartDirectionWord ab) _ _ (hG ab hab).1, (hG ab hab).2.neg⟩⟩
    refine ⟨hh', ?_⟩
    rw [hsm, sobolevNormVec_smul hVo (-1) hh, abs_neg, abs_one, one_mul]
  have hsub : IsChartSobolevVec V m 2 (f - g) := fun i => by
    obtain ⟨Gf, hGf⟩ := hf i
    obtain ⟨Gg, hGg⟩ := hg i
    refine ⟨fun ab y => Gf ab y - Gg ab y, fun ab hab =>
      ⟨FloerEndMap.Topo.word_sub hVo (chartDirectionWord ab) _ _ _ _ (hGf ab hab).1 (hGg ab hab).1,
        (hGf ab hab).2.sub (hGg ab hab).2⟩⟩
  have h1 : chartSobolevNormVec V m 2 f ≤
      chartSobolevNormVec V m 2 (f - g) + chartSobolevNormVec V m 2 g := by
    have heq : f = (f - g) + g := by abel
    conv_lhs => rw [heq]
    exact sobolevNormVec_add hVo hsub hg
  have h2 : chartSobolevNormVec V m 2 g ≤
      chartSobolevNormVec V m 2 (f - g) + chartSobolevNormVec V m 2 f := by
    have heq : g = (g - f) + f := by abel
    have hgf : g - f = -(f - g) := by abel
    conv_lhs => rw [heq, hgf]
    exact (sobolevNormVec_add hVo (hneg _ hsub).1 hf).trans (by rw [(hneg _ hsub).2])
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem abs_sub_floerTailNorm_le {n m : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) (hg : IsFloerTail m δ N g) :
    |floerTailNorm m δ N f - floerTailNorm m δ N g| ≤
      floerTailNorm m δ N (fun y => f y - g y) := by
  obtain ⟨Gf, hGf, hGf_fin⟩ := isFloerTail_iff_jetQ.1 hf
  obtain ⟨Gg, hGg, hGg_fin⟩ := isFloerTail_iff_jetQ.1 hg
  have hsub_jet : FloerTailJet m N (fun y => f y - g y) (fun i ab y => Gf i ab y - Gg i ab y) := by
    intro i ab hab
    refine ⟨?_, fun y => ?_, (hGf i ab hab).2.2.sub (hGg i ab hab).2.2⟩
    · exact FloerEndMap.Topo.word_sub (isOpen_endStrip' N) (chartDirectionWord ab) _ _ _ _
        (hGf i ab hab).1 (hGg i ab hab).1
    · show Gf i ab (y + planeDir 0) - Gg i ab (y + planeDir 0) = Gf i ab y - Gg i ab y
      rw [(hGf i ab hab).2.1 y, (hGg i ab hab).2.1 y]
  have hGf_eq : floerTailNorm m δ N f = (jetQ m δ N Gf).toReal := floerTailNorm_eq hGf
  have hGg_eq : floerTailNorm m δ N g = (jetQ m δ N Gg).toReal := floerTailNorm_eq hGg
  have hsub_eq : floerTailNorm m δ N (fun y => f y - g y) =
      (jetQ m δ N (fun i ab y => Gf i ab y - Gg i ab y)).toReal := floerTailNorm_eq hsub_jet
  have hsub_fin : jetQ m δ N (fun i ab y => Gf i ab y - Gg i ab y) < ⊤ := by
    have h1 : (fun i ab y => Gf i ab y - Gg i ab y) =
        fun i ab y => Gf i ab y + (-1 : ℝ) * Gg i ab y := by funext i ab y; ring
    rw [h1]
    have hle := jetQ_add_le (δ := δ) hGf (jet_smul (-1) hGg)
    rw [jetQ_smul] at hle
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.2 ⟨hGf_fin, ENNReal.mul_lt_top (by simp) hGg_fin⟩)
  have h1 : jetQ m δ N Gf ≤
      jetQ m δ N (fun i ab y => Gf i ab y - Gg i ab y) + jetQ m δ N Gg := by
    have heq : Gf = fun i ab y => (Gf i ab y - Gg i ab y) + Gg i ab y := by
      funext i ab y; ring
    conv_lhs => rw [heq]
    exact jetQ_add_le hsub_jet hGg
  have h2 : jetQ m δ N Gg ≤
      jetQ m δ N (fun i ab y => Gf i ab y - Gg i ab y) + jetQ m δ N Gf := by
    have heq : Gg = fun i ab y => (-1 : ℝ) * (Gf i ab y - Gg i ab y) + Gf i ab y := by
      funext i ab y; ring
    conv_lhs => rw [heq]
    have hle := jetQ_add_le (δ := δ) (jet_smul (-1) hsub_jet) hGf
    rw [jetQ_smul] at hle
    simpa using hle
  have h1r : (jetQ m δ N Gf).toReal ≤
      (jetQ m δ N (fun i ab y => Gf i ab y - Gg i ab y)).toReal + (jetQ m δ N Gg).toReal := by
    rw [← ENNReal.toReal_add hsub_fin.ne hGg_fin.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsub_fin.ne, hGg_fin.ne⟩) h1
  have h2r : (jetQ m δ N Gg).toReal ≤
      (jetQ m δ N (fun i ab y => Gf i ab y - Gg i ab y)).toReal + (jetQ m δ N Gf).toReal := by
    rw [← ENNReal.toReal_add hsub_fin.ne hGf_fin.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsub_fin.ne, hGf_fin.ne⟩) h2
  rw [hGf_eq, hGg_eq, hsub_eq]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-! ### Unpacking `SameNormChoiceData` casts -/

def castPatchExpr {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (base : T.M) (dim : ℕ) (frame : T.E ≃L[ℝ] (Fin dim → ℝ))
    (ζ : PlaneCoord → T.E) (y : PlaneCoord) : Fin dim → ℝ :=
  frame (T.toCoords base (u.outward true y) (ζ y))

def castTubeExpr {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b))
    (ζ : PlaneCoord → T.E) (y : PlaneCoord) : Fin A.n → ℝ :=
  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (u.outward b y) (ζ (reflectAt b y))

theorem cast_sourceNorm_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (x₀ x : FloerParameterFiber T p q k δ)
    (c₀ : FloerNormChoice x₀.1.raw) (c : FloerNormChoice x.1.raw)
    (hsame : SameNormChoiceData x₀ x c₀ c) (ζ : FloerAlong x.1.raw) :
    let ζT : PlaneCoord → T.E := fun y => x.targetEquiv (ζ y)
    let fr : ∀ j : Fin c₀.m, T.E ≃L[ℝ] (Fin (c₀.patch j).dim → ℝ) := fun j =>
      x₀.targetEquiv.symm.trans (c₀.patch j).frame
    c.sourceNorm ζ =
      (∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2
        (castPatchExpr x.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζT)) +
      (∑ b : Bool, floerTailNorm k δ c₀.cut
        (castTubeExpr x.castMap b (x₀.castTube b (c₀.tube b)) ζT)) := by
  rcases x₀ with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  rcases x with ⟨⟨⟨T₁, p₁, q₁, P₁, u₁, k₁, δ₁, hs₁⟩, hw₁⟩, hT₁, hp₁, hq₁, hk₁, hδ₁⟩
  change T₀ = T at hT₀; cases hT₀
  change T₁ = T at hT₁; cases hT₁
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change HEq p₁ p at hp₁; cases eq_of_heq hp₁
  change HEq q₁ q at hq₁; cases eq_of_heq hq₁
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  change k₁ = k at hk₁; cases hk₁
  change δ₁ = δ at hδ₁; cases hδ₁
  obtain ⟨hcut, htube, hm, hpatch⟩ := hsame
  dsimp only [FloerNormChoice.sourceNorm, FloerNormChoice.alongNorm]
  congr 1
  · refine Finset.sum_equiv (Fin.castOrderIso hm).toEquiv (fun _ => by simp) fun j _ => ?_
    obtain ⟨hbase, hreg, hd, hfr⟩ := hpatch j
    set j₀ : Fin c₀.m := j.cast hm
    change chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr ζ) =
      chartSobolevNormVec (c₀.patch j₀).region k 2
        (castPatchExpr _ _ (c₀.patch j₀).dim _ _)
    have heq_reg : (c.patch j).region = (c₀.patch j₀).region := hreg
    have heq_base : (c.patch j).base = (c₀.patch j₀).base := hbase
    rw [heq_reg]
    unfold chartSobolevNormVec
    refine Finset.sum_equiv (Fin.castOrderIso hd).toEquiv (fun _ => by simp) fun i _ => ?_
    congr 1
    funext y
    dsimp only [FloerPatch.expr, castPatchExpr, FloerTarget.toCoords, FloerCylinderInput.liftMap,
      FloerParameterFiber.targetEquiv, FloerParameterFiber.castMap, FloerParameterFiber.castPoint,
      floerTargetEquiv, floerCastMap, floerCastPoint, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, id_eq]
    rw [heq_base]
    exact congrFun (hfr _) i
  · refine Finset.sum_congr rfl fun b _ => ?_
    have htb : c.tube b = c₀.tube b := htube b
    rw [hcut, htb]
    rfl

theorem cast_sourceCarrier_mem {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (x₀ x : FloerParameterFiber T p q k δ)
    (c₀ : FloerNormChoice x₀.1.raw) (c : FloerNormChoice x.1.raw)
    (hsame : SameNormChoiceData x₀ x c₀ c) {ζ : FloerAlong x.1.raw} (hζ : ζ ∈ c.sourceCarrier) :
    let ζT : PlaneCoord → T.E := fun y => x.targetEquiv (ζ y)
    let fr : ∀ j : Fin c₀.m, T.E ≃L[ℝ] (Fin (c₀.patch j).dim → ℝ) := fun j =>
      x₀.targetEquiv.symm.trans (c₀.patch j).frame
    (∀ j : Fin c₀.m, IsChartSobolevVec (c₀.patch j).region k 2
      (castPatchExpr x.castMap (x₀.castPoint (c₀.patch j).base) (c₀.patch j).dim (fr j) ζT)) ∧
    (∀ b : Bool, IsFloerTail k δ c₀.cut
      (castTubeExpr x.castMap b (x₀.castTube b (c₀.tube b)) ζT)) := by
  rcases x₀ with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  rcases x with ⟨⟨⟨T₁, p₁, q₁, P₁, u₁, k₁, δ₁, hs₁⟩, hw₁⟩, hT₁, hp₁, hq₁, hk₁, hδ₁⟩
  change T₀ = T at hT₀; cases hT₀
  change T₁ = T at hT₁; cases hT₁
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change HEq p₁ p at hp₁; cases eq_of_heq hp₁
  change HEq q₁ q at hq₁; cases eq_of_heq hq₁
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  change k₁ = k at hk₁; cases hk₁
  change δ₁ = δ at hδ₁; cases hδ₁
  obtain ⟨hcut, htube, hm, hpatch⟩ := hsame
  constructor
  · intro j₀
    let j : Fin c.m := j₀.cast hm.symm
    have hj₀ : j.cast hm = j₀ := by ext; rfl
    have hpj := hpatch j
    dsimp only at hpj
    rw [hj₀] at hpj
    obtain ⟨hbase, hreg, hd, hfr⟩ := hpj
    intro i₀
    have hloc := hζ.2.1 (c.patch j) (i₀.cast hd.symm)
    rw [hreg] at hloc
    convert hloc using 1
    funext y
    dsimp only [FloerPatch.expr, castPatchExpr, FloerTarget.toCoords, FloerCylinderInput.liftMap,
      FloerParameterFiber.targetEquiv, FloerParameterFiber.castMap, FloerParameterFiber.castPoint,
      floerTargetEquiv, floerCastMap, floerCastPoint, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, id_eq]
    have hb' : (c.patch j).base = (c₀.patch j₀).base := hbase
    rw [hb']
    have h1 := congrFun (hfr (T.toCoords (c₀.patch j₀).base (u₁.outward true y) (ζ y)))
      (i₀.cast hd.symm)
    simpa using h1.symm
  · intro b
    have htb : c.tube b = c₀.tube b := htube b
    have ht := hζ.2.2 b
    rw [hcut, htb] at ht
    exact ht

/-! ### Extra patches norm bound via `FloerModels` comparison -/

theorem extra_patches_bound {x₀ : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m₀ : FloerSourceModel x₀ W) {L : ℕ} (extra : Fin L → FloerPatch x₀.raw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : FloerAlong x₀.raw), ξ ∈ m₀.choice.sourceCarrier →
      ∀ l : Fin L,
        IsChartSobolevVec (extra l).region x₀.raw.k 2 ((extra l).expr ξ) ∧
        chartSobolevNormVec (extra l).region x₀.raw.k 2 ((extra l).expr ξ) ≤
          C * m₀.choice.sourceNorm ξ := by
  let c₀ := m₀.choice
  let c' : FloerNormChoice x₀.raw :=
    { cut := c₀.cut
      zero_le_cut := c₀.zero_le_cut
      tube := c₀.tube
      inTube := c₀.inTube
      m := c₀.m + L
      patch := Fin.append c₀.patch extra
      covers := fun y hy => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (c₀.covers hy)
        refine Set.mem_iUnion.2 ⟨Fin.castAdd L j, ?_⟩
        simpa [Fin.append_left] using hj }
  obtain ⟨W', _, _, _, m', hm'⟩ := FloerModels.proved.1 x₀ c'
  obtain ⟨e, he, -⟩ := FloerModels.proved.2.2.1 x₀ W W' m₀ m'
  refine ⟨‖(e : W →L[ℝ] W')‖, norm_nonneg _, fun ξ hξ l => ?_⟩
  obtain ⟨w, hw⟩ := m₀.isRealization.surj ξ hξ
  have hrel' : m'.rel (e w) ξ := he w ξ hw
  have hmem' : ξ ∈ c'.sourceCarrier := hm' ▸ m'.isRealization.rep_mem (e w) ξ hrel'
  have hsob : IsChartSobolevVec (extra l).region x₀.raw.k 2 ((extra l).expr ξ) := by
    have hpat : c'.patch (Fin.natAdd c₀.m l) = extra l := Fin.append_right c₀.patch extra l
    have hloc := hmem'.2.1 (c'.patch (Fin.natAdd c₀.m l))
    rw [hpat] at hloc
    exact hloc
  have h1 : chartSobolevNormVec (extra l).region x₀.raw.k 2 ((extra l).expr ξ) ≤
      c'.sourceNorm ξ := by
    have hle := patch_le_alongNorm (x := x₀) (c := c') (m := x₀.raw.k) (Fin.natAdd c₀.m l) ξ
    have hpat : c'.patch (Fin.natAdd c₀.m l) = extra l := Fin.append_right c₀.patch extra l
    rw [hpat] at hle
    exact hle
  have h2 : c'.sourceNorm ξ = ‖e w‖ := by
    rw [← hm']
    exact (m'.isRealization.norm_rep (e w) ξ hrel').symm
  have h3 : ‖e w‖ ≤ ‖(e : W →L[ℝ] W')‖ * ‖w‖ := (e : W →L[ℝ] W').le_opNorm w
  have h4 : ‖w‖ = m₀.choice.sourceNorm ξ := m₀.isRealization.norm_rep w ξ hw
  rw [h4] at h3
  exact ⟨hsob, by linarith⟩

/-! ### Sobolev ENorm monotonicity and cast helpers -/

theorem chartSobolevENorm_mono {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} (f : PlaneCoord → ℝ) :
    chartSobolevENorm V m 2 f ≤ chartSobolevENorm U m 2 f := by
  unfold chartSobolevENorm chartSobolevNormPow
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by norm_num)
  have hGV : HasChartWeakJet V m 2 f G := fun ab hab =>
    ⟨FloerEndMap.Tube.word_restrict hV hU hVU (chartDirectionWord ab) f (G ab) (hG ab hab).1,
      (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  refine (iInf₂_le G hGV).trans (Finset.sum_le_sum fun ab _ => ?_)
  exact lintegral_mono_set hVU

theorem cast_weighted {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (x : FloerParameterFiber T p q k δ) : x.castMap.weighted k δ := by
  rcases x with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  change T₀ = T at hT₀; cases hT₀
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  exact hw₀

theorem cast_admissible {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (x : FloerParameterFiber T p q k δ) : x.castPath.admissible k δ := by
  rcases x with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  change T₀ = T at hT₀; cases hT₀
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  exact hs₀

theorem cast_patch_inPatch {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ x : FloerParameterFiber T p q k δ}
    {c₀ : FloerNormChoice x₀.1.raw} {c : FloerNormChoice x.1.raw}
    (hsame : SameNormChoiceData x₀ x c₀ c) (j₀ : Fin c₀.m) :
    x.castMap.inPatch (x₀.castPoint (c₀.patch j₀).base) (c₀.patch j₀).region := by
  rcases x₀ with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  rcases x with ⟨⟨⟨T₁, p₁, q₁, P₁, u₁, k₁, δ₁, hs₁⟩, hw₁⟩, hT₁, hp₁, hq₁, hk₁, hδ₁⟩
  change T₀ = T at hT₀; cases hT₀
  change T₁ = T at hT₁; cases hT₁
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change HEq p₁ p at hp₁; cases eq_of_heq hp₁
  change HEq q₁ q at hq₁; cases eq_of_heq hq₁
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  change k₁ = k at hk₁; cases hk₁
  change δ₁ = δ at hδ₁; cases hδ₁
  obtain ⟨-, -, hm, hpatch⟩ := hsame
  let j : Fin c.m := j₀.cast hm.symm
  have hj₀ : j.cast hm = j₀ := by ext; rfl
  have hpj := hpatch j
  dsimp only at hpj
  rw [hj₀] at hpj
  obtain ⟨hbase, hreg, -, -⟩ := hpj
  have hin := (c.patch j).inPatch
  change u₁.inPatch (c.patch j).base (c.patch j).region at hin
  have hb' : (c.patch j).base = (c₀.patch j₀).base := hbase
  rw [hb', hreg] at hin
  exact hin

theorem cast_tube_inTube {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ x : FloerParameterFiber T p q k δ}
    {c₀ : FloerNormChoice x₀.1.raw} {c : FloerNormChoice x.1.raw}
    (hsame : SameNormChoiceData x₀ x c₀ c) (b : Bool) :
    x.castMap.inTube b (x₀.castTube b (c₀.tube b)) c₀.cut := by
  rcases x₀ with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  rcases x with ⟨⟨⟨T₁, p₁, q₁, P₁, u₁, k₁, δ₁, hs₁⟩, hw₁⟩, hT₁, hp₁, hq₁, hk₁, hδ₁⟩
  change T₀ = T at hT₀; cases hT₀
  change T₁ = T at hT₁; cases hT₁
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change HEq p₁ p at hp₁; cases eq_of_heq hp₁
  change HEq q₁ q at hq₁; cases eq_of_heq hq₁
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  change k₁ = k at hk₁; cases hk₁
  change δ₁ = δ at hδ₁; cases hδ₁
  obtain ⟨hcut, htube, -, -⟩ := hsame
  have hin := c.inTube b
  have htb : c.tube b = c₀.tube b := htube b
  rw [hcut, htb] at hin
  exact hin

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src
end
