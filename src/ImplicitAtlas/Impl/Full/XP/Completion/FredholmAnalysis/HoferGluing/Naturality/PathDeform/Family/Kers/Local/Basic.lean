import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformKersSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.KernelFamilyBuild
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic

/-!
# C.13.5 · Local fixed-weight path-deformation naturality for Floer gluing orientations

Formal proof of `FloerPathKersFixedWeightLocal` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_LOCAL`,
[FH93, Proposition 9 & Theorem 10]; Pardon `arXiv:1309.2370v6` §C.13.5).

Given continuous matching `FloerStage` curves `(γ₁, γ₂)` with fixed smooth end-constant cylinder
maps, a tube `A : FloerTube q`, and basepoint `t₀ : unitInterval`:
1. Constructs canonical basepoint adapted pieces `(P₁_ref, P₂_ref)` and geometric trivializations
   `(g₁, g₂)` covering `(γ₁ t₀, γ₂ t₀)`, and chooses an open convex ball `U = Metric.ball t₀ ρ`
   on which `(γᵢ s).includeData ∈ Uᵢ` and `C_PZ k δ * ‖Dᵢ s - Pᵢ_ref.op‖ * ‖Pᵢ_ref.Q‖ ≤ 1 / 4`.
2. For any `t ∈ U` and any modelled data `(m₁₀, m₁t, m₂₀, m₂t)` realizing `(γ₁ t₀, γ₁ t, γ₂ t₀,
   γ₂ t)`, pulls `(γ₁, γ₂)` back along the convex segment `t₀ → t`, transfers `(P₁_ref, P₂_ref)`
   to `(m₁₀, m₂₀)`, constructs fixed-map transports `(t₁*, t₂*)` and pushed compactly supported
   stabilizations `(C₁₀, C₂₀, C₁t, C₂t)`.
3. Assembles uniform-in-`L` commutator bounds (`TrigComm`), two-sided metric ratios
   (`MetricClose`), uniform `L²` lower bounds and pregluing defect decay (`OrthoFamily`), and
   `L`-uniform Neumann right inverses (`TwoPieceNeumann`) to produce a `FloerGluingKernelFamily`
   (`KernelFamilyBuild`) at every `L ≥ L₀`.
4. Concludes `FloerGluingSignNatural` by `HoferGluing.Naturality.DetFamily.Basic.proved` and
   `HoferLocal.PathIndependence.Basic.proved`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip exists_modelledDatum)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
  (absSmooth)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open scoped Manifold ContDiff TensorProduct

section LocalHelpers

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem basic_includeData_eq {p' q' : FloerEnd T} {R_a R_b : ℕ}
    {s_a : FloerStage T p' q' k δ R_a} {s_b : FloerStage T p' q' k δ R_b}
    (hp : s_a.path = s_b.path) (hm : s_a.map = s_b.map) :
    s_a.includeData.1 = s_b.includeData.1 := by
  cases s_a; cases s_b; simp only at hp hm; subst hp; subst hm; rfl

/-- Convex segment in `unitInterval` from `t₀` to `t`. -/
private def convexSeg (t₀ t : unitInterval) (τ : unitInterval) : unitInterval :=
  ⟨(1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ),
    ⟨by nlinarith [t₀.2.1, t.2.1, τ.2.1, τ.2.2],
     by nlinarith [t₀.2.2, t.2.2, τ.2.1, τ.2.2]⟩⟩

private theorem continuous_convexSeg (t₀ t : unitInterval) : Continuous (convexSeg t₀ t) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private theorem convexSeg_zero (t₀ t : unitInterval) : convexSeg t₀ t 0 = t₀ := by
  ext; change (1 - 0) * (t₀ : ℝ) + 0 * (t : ℝ) = (t₀ : ℝ); ring

private theorem convexSeg_one (t₀ t : unitInterval) : convexSeg t₀ t 1 = t := by
  ext; change (1 - 1) * (t₀ : ℝ) + 1 * (t : ℝ) = (t : ℝ); ring

private theorem dist_convexSeg_le (t₀ t τ : unitInterval) :
    dist (convexSeg t₀ t τ) t₀ ≤ dist t t₀ := by
  change |((1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ)) - (t₀ : ℝ)| ≤ |(t : ℝ) - (t₀ : ℝ)|
  have heq : (1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ) - (t₀ : ℝ) =
      (τ : ℝ) * ((t : ℝ) - (t₀ : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg τ.2.1]
  nlinarith [τ.2.2, abs_nonneg ((t : ℝ) - (t₀ : ℝ))]

/-- Uniform support radius for a `FloerCompactStabilization`. -/
private theorem exists_stab_supp_radius {m : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m) :
    ∃ R_C : ℕ, ∀ a : Aux C.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m.tgt.rel (C.L a) η ∧ ∀ y : PlaneCoord, (R_C : ℝ) ≤ |y 1| → η y = 0 := by
  have hb : ∀ i : Fin C.n, ∃ (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (R : ℝ),
      m.tgt.rel (C.L (Pi.single i (1 : ℝ))) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := fun i => by
    obtain ⟨η, hη, R, hR⟩ := C.away (Pi.single i (1 : ℝ))
    exact ⟨η, R, hη, hR⟩
  choose ηb Rb hηb hRb using hb
  let R_C : ℕ := ∑ i : Fin C.n, Nat.ceil (max (Rb i) 0)
  refine ⟨R_C, fun a => ?_⟩
  let η : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => ∑ i : Fin C.n, a i • ηb i y
  have hrel : m.tgt.rel (C.L a) η := by
    have ha : a = ∑ i : Fin C.n, a i • (Pi.single i (1 : ℝ) : Aux C.n) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [ha, map_sum]
    have hsum : ∀ s : Finset (Fin C.n),
        m.tgt.rel (∑ i ∈ s, C.L (a i • (Pi.single i (1 : ℝ) : Aux C.n)))
          (fun y => ∑ i ∈ s, a i • ηb i y) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        obtain ⟨η₀, hη₀⟩ := m.tgt.isRealization.exists_rep 0
        have := m.tgt.isRealization.rel_smul 0 0 η₀ hη₀
        simpa using this
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        have h1 : m.tgt.rel (C.L (a i • (Pi.single i (1 : ℝ) : Aux C.n))) (a i • ηb i) := by
          rw [_root_.map_smul]; exact m.tgt.isRealization.rel_smul (a i) _ _ (hηb i)
        have h2 := m.tgt.isRealization.rel_add _ _ _ _ h1 ih
        have hfun : a i • ηb i + (fun y => ∑ j ∈ s, a j • ηb j y) =
            fun y => ∑ j ∈ insert i s, a j • ηb j y := by
          funext y; rw [Finset.sum_insert hi]; rfl
        rwa [hfun] at h2
    exact hsum Finset.univ
  refine ⟨η, hrel, fun y hy => ?_⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  have hRi : Rb i ≤ (R_C : ℝ) := by
    have h1 : Rb i ≤ (Nat.ceil (max (Rb i) 0) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have h2 : Nat.ceil (max (Rb i) 0) ≤ R_C :=
      Finset.single_le_sum (f := fun j => Nat.ceil (max (Rb j) 0))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h1.trans (Nat.cast_le.mpr h2)
  rw [hRb i y (hRi.trans hy), smul_zero]

/-- Uniform two-sided metric ratio `M ≥ 1` on `unitInterval` along a continuous `FloerStage` curve. -/
private theorem exists_twoSided_metric_ratio {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (γ τ).includeData.1.raw.floerMetric s x v v ≤ M * (γ 0).includeData.1.raw.floerMetric s x v v ∧
      (γ 0).includeData.1.raw.floerMetric s x v v ≤ M * (γ τ).includeData.1.raw.floerMetric s x v v := by
  have hcov : ∀ a : unitInterval, ∃ V : Set unitInterval, IsOpen V ∧ a ∈ V ∧
      ∀ t ∈ V, ∀ s x v,
        (γ t).includeData.1.raw.floerMetric s x v v ≤ 2 * (γ a).includeData.1.raw.floerMetric s x v v ∧
        (γ a).includeData.1.raw.floerMetric s x v v ≤ 2 * (γ t).includeData.1.raw.floerMetric s x v v := by
    intro a
    obtain ⟨V, hVo, haV, hbd⟩ := floerMetric_uniform_close_of_stage_cont γ hγ a (ε := 1 / 2) (by norm_num)
    refine ⟨V, hVo, haV, fun t ht s x v => ?_⟩
    have h1 := hbd t ht s x v v
    have hnn := floerMetric_nonneg' (γ a).includeData.1.raw s x v
    rw [mul_assoc, Real.mul_self_sqrt hnn] at h1
    have habs := abs_le.mp h1
    exact ⟨by linarith, by linarith⟩
  let S : Set unitInterval := {t | ∃ c : ℝ, 0 < c ∧
    ∀ s x v, (γ t).includeData.1.raw.floerMetric s x v v ≤ c * (γ 0).includeData.1.raw.floerMetric s x v v ∧
             (γ 0).includeData.1.raw.floerMetric s x v v ≤ c * (γ t).includeData.1.raw.floerMetric s x v v}
  have h0S : (0 : unitInterval) ∈ S := ⟨1, one_pos, fun _ _ _ => by simp⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro a ⟨c, hc, hca⟩
    obtain ⟨V, hVo, haV, hV⟩ := hcov a
    refine ⟨V, fun t ht => ⟨2 * c, by positivity, fun s x v => ?_⟩, hVo, haV⟩
    have h1 := (hV t ht s x v).1; have h2 := (hV t ht s x v).2
    have h3 := (hca s x v).1; have h4 := (hca s x v).2
    exact ⟨by nlinarith [floerMetric_nonneg' (γ 0).includeData.1.raw s x v],
           by nlinarith [floerMetric_nonneg' (γ t).includeData.1.raw s x v]⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro a ha
    obtain ⟨V, hVo, haV, hV⟩ := hcov a
    refine ⟨V, fun t ht htS => ha ?_, hVo, haV⟩
    rcases htS with ⟨c, hc, hct⟩
    refine ⟨2 * c, by positivity, fun s x v => ?_⟩
    have h1 := (hV t ht s x v).1; have h2 := (hV t ht s x v).2
    have h3 := (hct s x v).1; have h4 := (hct s x v).2
    exact ⟨by nlinarith [floerMetric_nonneg' (γ 0).includeData.1.raw s x v],
           by nlinarith [floerMetric_nonneg' (γ a).includeData.1.raw s x v]⟩
  have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (by
    intro hemp; rw [hemp] at h0S; exact h0S)
  choose V hVo haV hV using hcov
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVo (fun a _ => Set.mem_iUnion.mpr ⟨a, haV a⟩)
  have hc_ex : ∀ a : unitInterval, ∃ c : ℝ, 0 < c ∧ ∀ s x v,
      (γ a).includeData.1.raw.floerMetric s x v v ≤ c * (γ 0).includeData.1.raw.floerMetric s x v v ∧
      (γ 0).includeData.1.raw.floerMetric s x v v ≤ c * (γ a).includeData.1.raw.floerMetric s x v v :=
    fun a => by change a ∈ S; rw [hS_univ]; exact mem_univ a
  choose c hc hca using hc_ex
  let M' : ℝ := 1 + 2 * ∑ a ∈ F, c a
  have hM' : 1 ≤ M' := by dsimp [M']; linarith [Finset.sum_nonneg fun a (_ : a ∈ F) => (hc a).le]
  refine ⟨M', hM', fun τ s x v => ?_⟩
  obtain ⟨a, haF, hτa⟩ := Set.mem_iUnion₂.mp (hF (mem_univ τ))
  have h1 := (hV a τ hτa s x v).1; have h2 := (hV a τ hτa s x v).2
  have h3 := (hca a s x v).1; have h4 := (hca a s x v).2
  have hsum : c a ≤ ∑ b ∈ F, c b := Finset.single_le_sum (fun b _ => (hc b).le) haF
  have hnn0 := floerMetric_nonneg' (γ 0).includeData.1.raw s x v
  have hnnτ := floerMetric_nonneg' (γ τ).includeData.1.raw s x v
  have h4' : (γ 0).includeData.1.raw.floerMetric s x v v ≤
      (2 * c a) * (γ τ).includeData.1.raw.floerMetric s x v v := by nlinarith [hc a]
  dsimp only [M']; exact ⟨by nlinarith, by nlinarith⟩

private def transferEquivW {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg) : m.W ≃L[ℝ] P.W :=
  Classical.choose (FloerModels.proved.2.2.1 m.stage.includeData.1 m.W P.W m.src
    ((basic_includeData_eq hp hm).symm ▸ P.ms))

private theorem transferEquivW_comp {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg) :
    m.src.Compares ((basic_includeData_eq hp hm).symm ▸ P.ms) (transferEquivW hp hm P) :=
  (Classical.choose_spec (FloerModels.proved.2.2.1 m.stage.includeData.1 m.W P.W m.src
    ((basic_includeData_eq hp hm).symm ▸ P.ms))).1

private def transferEquivY {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg) : m.Y ≃L[ℝ] P.Y :=
  Classical.choose (FloerModels.proved.2.2.2 m.stage.includeData.1 m.Y P.Y m.tgt
    ((basic_includeData_eq hp hm).symm ▸ P.mt))

private theorem transferEquivY_comp {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg) :
    m.tgt.Compares ((basic_includeData_eq hp hm).symm ▸ P.mt) (transferEquivY hp hm P) :=
  (Classical.choose_spec (FloerModels.proved.2.2.2 m.stage.includeData.1 m.Y P.Y m.tgt
    ((basic_includeData_eq hp hm).symm ▸ P.mt))).1

private theorem transferStab_supp_aux {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg)
    (hC_supp : ∀ a : Aux C_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m_ref.tgt.rel (C_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    (a : Aux C_ref.n) :
    ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m.tgt.rel ((transferEquivY hp hm P).symm (P.L a)) η ∧
        ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0 := by
  have hd : m.stage.includeData.1 = m_ref.stage.includeData.1 := basic_includeData_eq hp hm
  let mt' : FloerTargetModel m.stage.includeData.1 P.Y := hd.symm ▸ P.mt
  have hmt_cast : ∀ (y : P.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      P.mt.rel y η → mt'.rel y η := by
    intro y η hη
    have hstage : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1)
        (η' : FloerForms d.raw), HEq η η' → (h.symm ▸ P.mt : FloerTargetModel d P.Y).rel y η' := by
      rintro _ rfl _ hq; cases eq_of_heq hq; exact hη
    exact hstage m.stage.includeData.1 hd η HEq.rfl
  obtain ⟨η, hη, hsupp⟩ := hC_supp a
  have hηP : P.mt.rel (P.L a) η := by rw [P.L_eq]; exact P.eY_comp _ η hη
  have hη_mt' : mt'.rel (P.L a) η := hmt_cast _ η hηP
  obtain ⟨η₀, hη₀⟩ := m.tgt.isRealization.exists_rep ((transferEquivY hp hm P).symm (P.L a))
  have h1 : mt'.rel (P.L a) η₀ := by
    have := transferEquivY_comp hp hm P _ η₀ hη₀; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  exact ⟨η, targetModel_rel_of_ae m.tgt hη₀ (targetModel_rel_ae_eq mt' h1 hη_mt'), hsupp⟩

/-- Transfer a `FloerCompactStabilization` along `(path, map)` equality, keeping `n = C_ref.n`
definitionally. -/
private def transferStab {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg)
    (hC_supp : ∀ a : Aux C_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m_ref.tgt.rel (C_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0) :
    FloerCompactStabilization m :=
  { n := C_ref.n
    L := (transferEquivY hp hm P).symm.toLinearMap.comp P.L
    surj := fun y => by
      have hd : m.stage.includeData.1 = m_ref.stage.includeData.1 := basic_includeData_eq hp hm
      have hmod' : IsFloerLinearizationOn (hd.symm ▸ P.ms) (hd.symm ▸ P.mt) P.op := by
        have htr : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
            IsFloerLinearizationOn (h.symm ▸ P.ms : FloerSourceModel d P.W)
              (h.symm ▸ P.mt : FloerTargetModel d P.Y) P.op := by rintro _ rfl; exact P.models
        exact htr m.stage.includeData.1 hd
      let eW' := transferEquivW hp hm P
      let eY' := transferEquivY hp hm P
      have hcomm : conjugated m.op eW' eY' = P.op := by
        ext w; change eY' (m.op (eW'.symm w)) = P.op w
        have h := m.models.commutes hmod' (transferEquivW_comp hp hm P) (transferEquivY_comp hp hm P) (eW'.symm w)
        rwa [eW'.apply_symm_apply] at h
      obtain ⟨⟨a, w⟩, h⟩ : ∃ u : Aux C_ref.n × P.W, augmented P.op P.L u = eY' y :=
        ⟨P.Q (eY' y), P.Q_split (eY' y)⟩
      refine ⟨(a, eW'.symm w), eY'.injective ?_⟩
      change eY' (eY'.symm (P.L a) + m.op (eW'.symm w)) = eY' y
      rw [map_add]
      change eY' (eY'.symm (P.L a)) + conjugated m.op eW' eY' w = eY' y
      rw [hcomm, eY'.apply_symm_apply]; exact h
    away := fun a => by
      obtain ⟨η, hη, hsupp⟩ := transferStab_supp_aux hp hm P hC_supp a
      exact ⟨η, hη, (R₀ : ℝ), hsupp⟩ }

/-- Transfer an `AdaptedPiece` from `m_ref` to `m` with identical `(path, map)`, preserving
`(W, Y, op, L, Q, C_L2)` definitionally. -/
private def transferAdaptedPiece {m_ref m : FloerModelledDatum T p q k δ}
    (hp : m.stage.path = m_ref.stage.path) (hm : m.stage.map = m_ref.stage.map)
    {C_ref : FloerCompactStabilization m_ref} {R₀ : ℕ}
    {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m_ref C_ref R₀ A_pos A_neg)
    (hC_supp : ∀ a : Aux C_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m_ref.tgt.rel (C_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0) :
    AdaptedPiece m (transferStab hp hm P hC_supp) R₀ A_pos A_neg :=
  let hd : m.stage.includeData.1 = m_ref.stage.includeData.1 := basic_includeData_eq hp hm
  let ms' : FloerSourceModel m.stage.includeData.1 P.W := hd.symm ▸ P.ms
  let mt' : FloerTargetModel m.stage.includeData.1 P.Y := hd.symm ▸ P.mt
  let c' : FloerNormChoice m.stage.includeData.1.raw := (congrArg FloerOperatorDatum.raw hd).symm ▸ P.c
  { c := c'
    cut_eq := by
      have h : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          ((congrArg FloerOperatorDatum.raw h).symm ▸ P.c : FloerNormChoice d.raw).cut = (R₀ : ℝ) + 1 := by
        rintro _ rfl; exact P.cut_eq
      exact h m.stage.includeData.1 hd
    tube_true := by
      have h : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          HEq ((congrArg FloerOperatorDatum.raw h).symm ▸ P.c : FloerNormChoice d.raw).tube P.c.tube := by
        rintro _ rfl; exact HEq.rfl
      exact (congrFun (eq_of_heq (h m.stage.includeData.1 hd)) true).trans P.tube_true
    tube_false := by
      have h : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          HEq ((congrArg FloerOperatorDatum.raw h).symm ▸ P.c : FloerNormChoice d.raw).tube P.c.tube := by
        rintro _ rfl; exact HEq.rfl
      exact (congrFun (eq_of_heq (h m.stage.includeData.1 hd)) false).trans P.tube_false
    patch_bound := by
      have h : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          ∀ j : Fin ((congrArg FloerOperatorDatum.raw h).symm ▸ P.c : FloerNormChoice d.raw).m,
          ∀ y ∈ (((congrArg FloerOperatorDatum.raw h).symm ▸ P.c : FloerNormChoice d.raw).patch j).region,
            |y 1| < (R₀ : ℝ) + 2 := by rintro _ rfl; exact P.patch_bound
      exact h m.stage.includeData.1 hd
    W := P.W, Y := P.Y
    instW := P.instW, instSW := P.instSW, instY := P.instY, instSY := P.instSY
    completeW := P.completeW, completeY := P.completeY
    ms := ms', mt := mt'
    ms_choice := by
      have h : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          (h.symm ▸ P.ms : FloerSourceModel d P.W).choice = (congrArg FloerOperatorDatum.raw h).symm ▸ P.c := by
        rintro _ rfl; exact P.ms_choice
      exact h m.stage.includeData.1 hd
    mt_choice := by
      have h : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          (h.symm ▸ P.mt : FloerTargetModel d P.Y).choice = (congrArg FloerOperatorDatum.raw h).symm ▸ P.c := by
        rintro _ rfl; exact P.mt_choice
      exact h m.stage.includeData.1 hd
    eW := transferEquivW hp hm P, eY := transferEquivY hp hm P
    eW_comp := transferEquivW_comp hp hm P, eY_comp := transferEquivY_comp hp hm P
    op := P.op
    models := by
      have htr : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1),
          IsFloerLinearizationOn (h.symm ▸ P.ms : FloerSourceModel d P.W)
            (h.symm ▸ P.mt : FloerTargetModel d P.Y) P.op := by rintro _ rfl; exact P.models
      exact htr m.stage.includeData.1 hd
    L := P.L, L_eq := fun a => ((transferEquivY hp hm P).apply_symm_apply (P.L a)).symm
    Q := P.Q, Q_split := P.Q_split
    C_L2 := P.C_L2, C_L2_nonneg := P.C_L2_nonneg
    l2_le := fun w ξ hξ => by
      have hξP : P.ms.rel w ξ := by
        have hstage : ∀ (d : FloerOperatorDatum) (h : d = m_ref.stage.includeData.1)
            (ξ' : FloerAlong d.raw), HEq ξ ξ' →
            (h.symm ▸ P.ms : FloerSourceModel d P.W).rel w ξ' → P.ms.rel w ξ := by
          rintro _ rfl _ hq hr; cases eq_of_heq hq; exact hr
        exact hstage m.stage.includeData.1 hd ξ HEq.rfl hξ
      have hmet : (fun y : PlaneCoord =>
          m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) =
          fun y => m_ref.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m_ref.stage.map y) (ξ y) (ξ y) := by
        funext y; simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega (floerPoint m.stage.map y) (ξ y) ((m.stage.path.J (y 1)).endo _ (ξ y)) =
          T.σ.omega (floerPoint m_ref.stage.map y) (ξ y) ((m_ref.stage.path.J (y 1)).endo _ (ξ y))
        rw [hp, hm]
      rw [hmet]; exact P.l2_le w ξ hξP }

/-- Transport a geometric trivialization and its pulled-back operator family across a basepoint
equality `x₀ = x₁`, preserving exact equality of pulled-back operators on `(W, Y)`. -/
private theorem pullback_on_cast_triv
    {x₀ x₁ : FloerParameterFiber T p q k δ} (hx : x₀ = x₁)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x₀ U)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d₀ : FloerOperatorDatum} (hd₀ : d₀ = x₀.1) (hd₁ : d₀ = x₁.1)
    (ms₀ : FloerSourceModel d₀ W) (mt₀ : FloerTargetModel d₀ Y)
    (eW : W ≃L[ℝ] g.W) (heW : (hd₀ ▸ ms₀ : FloerSourceModel x₀.1 W).Compares g.toTrivialization.srcRef eW)
    (eY : Y ≃L[ℝ] g.Y) (heY : (hd₀ ▸ mt₀ : FloerTargetModel x₀.1 Y).Compares g.toTrivialization.tgtRef eY)
    (D_fib : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD_mod : ∀ x : U, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
      (g.toTrivialization.tgtModel x) (D_fib x)) :
    ∃ (g' : FloerGeometricTrivialization x₁ U)
      (eW' : W ≃L[ℝ] g'.W) (eY' : Y ≃L[ℝ] g'.Y),
      (hd₁ ▸ ms₀ : FloerSourceModel x₁.1 W).Compares g'.toTrivialization.srcRef eW' ∧
      (hd₁ ▸ mt₀ : FloerTargetModel x₁.1 Y).Compares g'.toTrivialization.tgtRef eY' ∧
      ∀ (D_fib' : ∀ x : U, g'.toTrivialization.Ws x →L[ℝ] g'.toTrivialization.Ys x),
        (∀ x, IsFloerLinearizationOn (g'.toTrivialization.srcModel x)
          (g'.toTrivialization.tgtModel x) (D_fib' x)) →
        ∀ x : U,
          eY'.symm.toContinuousLinearMap.comp ((g'.toTrivialization.pull D_fib' x).comp eW'.toContinuousLinearMap) =
          eY.symm.toContinuousLinearMap.comp ((g.toTrivialization.pull D_fib x).comp eW.toContinuousLinearMap) := by
  subst hx
  refine ⟨g, eW, eY, heW, heY, fun D_fib' hD_mod' x => ?_⟩
  have hfib : D_fib' x = D_fib x := (hD_mod' x).unique (hD_mod x)
  ext w
  change eY.symm ((g.toTrivialization.tgtIso x).symm (D_fib' x (g.toTrivialization.srcIso x (eW w)))) =
    eY.symm ((g.toTrivialization.tgtIso x).symm (D_fib x (g.toTrivialization.srcIso x (eW w))))
  rw [hfib]

/-- Algebraic kernel-isomorphism properties of `project (augmented D L) (correct (augmented D L) Q)`
whenever `SplitBy (augmented D₀ L) Q` and `CanCorrect (augmented D L) Q`. -/
private theorem kernel_proj_bijective_of_canCorrect
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (D₀ D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) (Q : Y →L[ℝ] Aux n × W)
    (hQ₀ : SplitBy (augmented D₀ L) Q) (hCan : CanCorrect (augmented D L) Q) :
    let A₀ := augmented D₀ L
    let A := augmented D L
    let Pc := project A (correct A Q)
    (∀ z : operatorKernel A₀, A (Pc z.1) = 0) ∧
    Function.Injective (fun z : operatorKernel A₀ => Pc z.1) ∧
    (∀ v : Aux n × W, A v = 0 → ∃ z : operatorKernel A₀, Pc z.1 = v) := by
  intro A₀ A Pc
  have hQc : SplitBy A (correct A Q) := hCan.split
  obtain ⟨e, he⟩ := hCan
  have hPc_Q : ∀ y : Y, Pc (Q y) = 0 := fun y => by
    change Q y - (Q.comp (A.comp Q).inverse) (A (Q y)) = 0
    have hinv : (A.comp Q).inverse (A (Q y)) = y := by
      change (A.comp Q).inverse ((A.comp Q) y) = y
      rw [he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply y
    change Q y - Q ((A.comp Q).inverse (A (Q y))) = 0
    rw [hinv, sub_self]
  let P₀ : (Aux n × W) →L[ℝ] (Aux n × W) := project A₀ Q
  have hP₀_Q : ∀ y : Y, P₀ (Q y) = 0 := fun y => by
    change Q y - Q (A₀ (Q y)) = 0; rw [hQ₀ y, sub_self]
  have hP₀_mem : ∀ v, A₀ (P₀ v) = 0 := fun v => by
    change A₀ (v - Q (A₀ v)) = 0; rw [map_sub, hQ₀, sub_self]
  refine ⟨fun z => by
      change A (z.1 - correct A Q (A z.1)) = 0; rw [map_sub, hQc, sub_self],
    fun z₁ z₂ h => ?_, fun v hv => ?_⟩
  · have hleft : ∀ z : operatorKernel A₀, P₀ (Pc z.1) = z.1 := fun z => by
      change P₀ (z.1 - Q ((A.comp Q).inverse (A z.1))) = z.1
      rw [map_sub, hP₀_Q, sub_zero]
      change z.1 - Q (A₀ z.1) = z.1
      rw [show A₀ z.1 = 0 from z.2, map_zero, sub_zero]
    dsimp only at h
    apply Subtype.ext
    rw [← hleft z₁, ← hleft z₂, h]
  · refine ⟨⟨P₀ v, hP₀_mem v⟩, ?_⟩
    change Pc (v - Q (A₀ v)) = v
    rw [map_sub, hPc_Q, sub_zero]
    change v - correct A Q (A v) = v
    rw [hv, map_zero, sub_zero]

end LocalHelpers

section MainTheorem

/-- Per-target local gluing naturality on the convex segment `t₀ → t` inside `Metric.ball t₀ ρ`. -/
private theorem proved_at_target
    (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hγ₁ : @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) γ₁)
    (hγ₂ : @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) γ₂)
    (hmap₁ : ∀ s, (γ₁ s).map = (γ₁ 0).map) (hmap₂ : ∀ s, (γ₂ s).map = (γ₂ 0).map)
    (hm : ∀ s, (γ₁ s).path.matches (γ₂ s).path)
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r} (t₀ : unitInterval)
    {R₀ : ℕ} (hR₁_le : R₁ ≤ R₀) (hR₂_le : R₂ ≤ R₀)
    {m₁₀_ref : FloerModelledDatum T p q k δ} {m₂₀_ref : FloerModelledDatum T q r k δ}
    (hp₁₀_ref : m₁₀_ref.stage.path = (γ₁ t₀).path) (hm₁₀_ref : m₁₀_ref.stage.map = (γ₁ t₀).map)
    (hp₂₀_ref : m₂₀_ref.stage.path = (γ₂ t₀).path) (hm₂₀_ref : m₂₀_ref.stage.map = (γ₂ t₀).map)
    (hSm₁_R₀ : IsSmoothEndConstantAt m₁₀_ref R₀) (hSm₂_R₀ : IsSmoothEndConstantAt m₂₀_ref R₀)
    {C₁₀_ref : FloerCompactStabilization m₁₀_ref} {C₂₀_ref : FloerCompactStabilization m₂₀_ref}
    (hC1_supp_ref : ∀ a : Aux C₁₀_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₁₀_ref.tgt.rel (C₁₀_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    (hC2_supp_ref : ∀ a : Aux C₂₀_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₂₀_ref.tgt.rel (C₂₀_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    (P₁_ref : AdaptedPiece m₁₀_ref C₁₀_ref R₀ A_p A_q)
    (P₂_ref : AdaptedPiece m₂₀_ref C₂₀_ref R₀ A_q A_r)
    {U₁ : Set (FloerParameterFiber T p q k δ)} {U₂ : Set (FloerParameterFiber T q r k δ)}
    (hU₁_open : @IsOpen (FloerParameterFiber T p q k δ) (FloerOperatorTopology T p q k δ) U₁)
    (hU₂_open : @IsOpen (FloerParameterFiber T q r k δ) (FloerOperatorTopology T q r k δ) U₂)
    (g₁ : FloerGeometricTrivialization (γ₁ t₀).includeData U₁)
    (g₂ : FloerGeometricTrivialization (γ₂ t₀).includeData U₂)
    (hd1_ref : m₁₀_ref.stage.includeData.1 = (γ₁ t₀).includeData.1)
    (hd2_ref : m₂₀_ref.stage.includeData.1 = (γ₂ t₀).includeData.1)
    (eW₁ : P₁_ref.W ≃L[ℝ] g₁.W) (heW₁ : (hd1_ref ▸ P₁_ref.ms).Compares g₁.toTrivialization.srcRef eW₁)
    (eY₁ : P₁_ref.Y ≃L[ℝ] g₁.Y) (heY₁ : (hd1_ref ▸ P₁_ref.mt).Compares g₁.toTrivialization.tgtRef eY₁)
    (eW₂ : P₂_ref.W ≃L[ℝ] g₂.W) (heW₂ : (hd2_ref ▸ P₂_ref.ms).Compares g₂.toTrivialization.srcRef eW₂)
    (eY₂ : P₂_ref.Y ≃L[ℝ] g₂.Y) (heY₂ : (hd2_ref ▸ P₂_ref.mt).Compares g₂.toTrivialization.tgtRef eY₂)
    (D1_fib : ∀ x : U₁, g₁.toTrivialization.Ws x →L[ℝ] g₁.toTrivialization.Ys x)
    (hD1_mod : ∀ x : U₁, IsFloerLinearizationOn (g₁.toTrivialization.srcModel x)
      (g₁.toTrivialization.tgtModel x) (D1_fib x))
    (D2_fib : ∀ x : U₂, g₂.toTrivialization.Ws x →L[ℝ] g₂.toTrivialization.Ys x)
    (hD2_mod : ∀ x : U₂, IsFloerLinearizationOn (g₂.toTrivialization.srcModel x)
      (g₂.toTrivialization.tgtModel x) (D2_fib x))
    {ρ : ℝ}
    (hball_prop : ∀ s ∈ Metric.ball t₀ ρ,
      ∃ (hs1 : (γ₁ s).includeData ∈ U₁) (hs2 : (γ₂ s).includeData ∈ U₂),
        C_PZ k δ * ‖eY₁.symm.toContinuousLinearMap.comp
            ((g₁.toTrivialization.pull D1_fib ⟨(γ₁ s).includeData, hs1⟩).comp eW₁.toContinuousLinearMap) -
          P₁_ref.op‖ * ‖P₁_ref.Q‖ ≤ 1 / 4 ∧
        C_PZ k δ * ‖eY₂.symm.toContinuousLinearMap.comp
            ((g₂.toTrivialization.pull D2_fib ⟨(γ₂ s).includeData, hs2⟩).comp eW₂.toContinuousLinearMap) -
          P₂_ref.op‖ * ‖P₂_ref.Q‖ ≤ 1 / 4)
    (t : unitInterval) (ht : t ∈ Metric.ball t₀ ρ)
    (m₁₀ m₁t : FloerModelledDatum T p q k δ) (m₂₀ m₂t : FloerModelledDatum T q r k δ)
    (hp₁₀ : m₁₀.stage.path = (γ₁ t₀).path) (hm₁₀ : m₁₀.stage.map = (γ₁ t₀).map)
    (hp₁t : m₁t.stage.path = (γ₁ t).path) (hm₁t : m₁t.stage.map = (γ₁ t).map)
    (hp₂₀ : m₂₀.stage.path = (γ₂ t₀).path) (hm₂₀ : m₂₀.stage.map = (γ₂ t₀).map)
    (hp₂t : m₂t.stage.path = (γ₂ t).path) (hm₂t : m₂t.stage.map = (γ₂ t).map) :
    ∃ (C₁₀ : FloerCompactStabilization m₁₀) (C₂₀ : FloerCompactStabilization m₂₀)
      (C₁t : FloerCompactStabilization m₁t) (C₂t : FloerCompactStabilization m₂t),
      FloerGluingSignNatural h m₁₀ m₁t m₂₀ m₂t A_q C₁₀ C₂₀ C₁t C₂t := by
  let D1_u : U₁ → (P₁_ref.W →L[ℝ] P₁_ref.Y) := fun x =>
    eY₁.symm.toContinuousLinearMap.comp ((g₁.toTrivialization.pull D1_fib x).comp eW₁.toContinuousLinearMap)
  let D2_u : U₂ → (P₂_ref.W →L[ℝ] P₂_ref.Y) := fun x =>
    eY₂.symm.toContinuousLinearMap.comp ((g₂.toTrivialization.pull D2_fib x).comp eW₂.toContinuousLinearMap)
  -- Pull `(γ₁, γ₂)` back along the convex segment `t₀ → t`
  let σ : unitInterval → unitInterval := convexSeg t₀ t
  let α₁ : unitInterval → FloerStage T p q k δ R₁ := fun τ => γ₁ (σ τ)
  let α₂ : unitInterval → FloerStage T q r k δ R₂ := fun τ => γ₂ (σ τ)
  have hα₁ : @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) α₁ := by
    letI := FloerStage.standard T p q k δ R₁; exact hγ₁.comp (continuous_convexSeg t₀ t)
  have hα₂ : @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) α₂ := by
    letI := FloerStage.standard T q r k δ R₂; exact hγ₂.comp (continuous_convexSeg t₀ t)
  have hα₁_0 : α₁ 0 = γ₁ t₀ := congrArg γ₁ (convexSeg_zero t₀ t)
  have hα₁_1 : α₁ 1 = γ₁ t := congrArg γ₁ (convexSeg_one t₀ t)
  have hα₂_0 : α₂ 0 = γ₂ t₀ := congrArg γ₂ (convexSeg_zero t₀ t)
  have hα₂_1 : α₂ 1 = γ₂ t := congrArg γ₂ (convexSeg_one t₀ t)
  have hmap_α₁ : ∀ τ, (α₁ τ).map = (α₁ 0).map := fun τ => (hmap₁ (σ τ)).trans (hmap₁ (σ 0)).symm
  have hmap_α₂ : ∀ τ, (α₂ τ).map = (α₂ 0).map := fun τ => (hmap₂ (σ τ)).trans (hmap₂ (σ 0)).symm
  have hm_α : ∀ τ, (α₁ τ).path.matches (α₂ τ).path := fun τ => hm (σ τ)
  have hσ_ball : ∀ τ : unitInterval, σ τ ∈ Metric.ball t₀ ρ := fun τ =>
    Metric.mem_ball.mpr ((dist_convexSeg_le t₀ t τ).trans_lt (Metric.mem_ball.mp ht))
  have hmem_α₁ : ∀ τ, (α₁ τ).includeData ∈ U₁ := fun τ => (hball_prop (σ τ) (hσ_ball τ)).1
  have hmem_α₂ : ∀ τ, (α₂ τ).includeData ∈ U₂ := fun τ => (hball_prop (σ τ) (hσ_ball τ)).2.1
  -- Transfer `P₁_ref, P₂_ref` to `(m₁₀, m₂₀)` (preserving `W, Y, op, L, Q` definitionally)
  let C₁₀ := transferStab (hp₁₀.trans hp₁₀_ref.symm) (hm₁₀.trans hm₁₀_ref.symm) P₁_ref hC1_supp_ref
  let P₁ := transferAdaptedPiece (hp₁₀.trans hp₁₀_ref.symm) (hm₁₀.trans hm₁₀_ref.symm) P₁_ref hC1_supp_ref
  have hC1_supp : ∀ a : Aux C₁₀.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₁₀.tgt.rel (C₁₀.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0 :=
    transferStab_supp_aux (hp₁₀.trans hp₁₀_ref.symm) (hm₁₀.trans hm₁₀_ref.symm) P₁_ref hC1_supp_ref
  let C₂₀ := transferStab (hp₂₀.trans hp₂₀_ref.symm) (hm₂₀.trans hm₂₀_ref.symm) P₂_ref hC2_supp_ref
  let P₂ := transferAdaptedPiece (hp₂₀.trans hp₂₀_ref.symm) (hm₂₀.trans hm₂₀_ref.symm) P₂_ref hC2_supp_ref
  have hC2_supp : ∀ a : Aux C₂₀.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₂₀.tgt.rel (C₂₀.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0 :=
    transferStab_supp_aux (hp₂₀.trans hp₂₀_ref.symm) (hm₂₀.trans hm₂₀_ref.symm) P₂_ref hC2_supp_ref
  have hSm₁_m : IsSmoothEndConstantAt m₁₀ R₀ := by
    have hmap_eq : m₁₀.stage.map = m₁₀_ref.stage.map := hm₁₀.trans hm₁₀_ref.symm
    exact ⟨by rw [hmap_eq]; exact hSm₁_R₀.1, fun y hy => by rw [hmap_eq]; exact hSm₁_R₀.2 y hy⟩
  have hSm₂_m : IsSmoothEndConstantAt m₂₀ R₀ := by
    have hmap_eq : m₂₀.stage.map = m₂₀_ref.stage.map := hm₂₀.trans hm₂₀_ref.symm
    exact ⟨by rw [hmap_eq]; exact hSm₂_R₀.1, fun y hy => by rw [hmap_eq]; exact hSm₂_R₀.2 y hy⟩
  -- Cast `g₁, g₂` to basepoint `(α₁ 0).includeData, (α₂ 0).includeData` cleanly
  have hinc1_0 : (γ₁ t₀).includeData = (α₁ 0).includeData := congrArg FloerStage.includeData hα₁_0.symm
  have hinc2_0 : (γ₂ t₀).includeData = (α₂ 0).includeData := congrArg FloerStage.includeData hα₂_0.symm
  have hd10 : m₁₀.stage.includeData.1 = (α₁ 0).includeData.1 :=
    basic_includeData_eq (by rw [hα₁_0]; exact hp₁₀) (by rw [hα₁_0]; exact hm₁₀)
  have hd20 : m₂₀.stage.includeData.1 = (α₂ 0).includeData.1 :=
    basic_includeData_eq (by rw [hα₂_0]; exact hp₂₀) (by rw [hα₂_0]; exact hm₂₀)
  have hd1_m : m₁₀_ref.stage.includeData.1 = (α₁ 0).includeData.1 := hd1_ref.trans (congrArg Subtype.val hinc1_0)
  have hd2_m : m₂₀_ref.stage.includeData.1 = (α₂ 0).includeData.1 := hd2_ref.trans (congrArg Subtype.val hinc2_0)
  obtain ⟨g₁', eW₁', eY₁', heW₁'_ref, heY₁'_ref, hD₁_eq_u_fn⟩ :=
    pullback_on_cast_triv hinc1_0 g₁ hd1_ref hd1_m P₁_ref.ms P₁_ref.mt eW₁ heW₁ eY₁ heY₁ D1_fib hD1_mod
  obtain ⟨g₂', eW₂', eY₂', heW₂'_ref, heY₂'_ref, hD₂_eq_u_fn⟩ :=
    pullback_on_cast_triv hinc2_0 g₂ hd2_ref hd2_m P₂_ref.ms P₂_ref.mt eW₂ heW₂ eY₂ heY₂ D2_fib hD2_mod
  have heW₁' : (hd10 ▸ P₁.ms : FloerSourceModel (α₁ 0).includeData.1 P₁.W).Compares
      g₁'.toTrivialization.srcRef eW₁' := by
    have hms_eq : (hd10 ▸ P₁.ms : FloerSourceModel (α₁ 0).includeData.1 P₁_ref.W) = (hd1_m ▸ P₁_ref.ms) := by
      have : ∀ (d₁ d₂ d₃ : FloerOperatorDatum) (h12 : d₁ = d₂) (h23 : d₂ = d₃) (h13 : d₁ = d₃)
          (ms : FloerSourceModel d₁ P₁_ref.W), (h23 ▸ (h12 ▸ ms : FloerSourceModel d₂ P₁_ref.W)) = (h13 ▸ ms) := by
        rintro _ _ _ rfl rfl _ _; rfl
      exact this _ _ _ (basic_includeData_eq (hp₁₀.trans hp₁₀_ref.symm) (hm₁₀.trans hm₁₀_ref.symm)).symm hd10 hd1_m P₁_ref.ms
    rw [hms_eq]; exact heW₁'_ref
  have heY₁' : (hd10 ▸ P₁.mt : FloerTargetModel (α₁ 0).includeData.1 P₁.Y).Compares
      g₁'.toTrivialization.tgtRef eY₁' := by
    have hmt_eq : (hd10 ▸ P₁.mt : FloerTargetModel (α₁ 0).includeData.1 P₁_ref.Y) = (hd1_m ▸ P₁_ref.mt) := by
      have : ∀ (d₁ d₂ d₃ : FloerOperatorDatum) (h12 : d₁ = d₂) (h23 : d₂ = d₃) (h13 : d₁ = d₃)
          (mt : FloerTargetModel d₁ P₁_ref.Y), (h23 ▸ (h12 ▸ mt : FloerTargetModel d₂ P₁_ref.Y)) = (h13 ▸ mt) := by
        rintro _ _ _ rfl rfl _ _; rfl
      exact this _ _ _ (basic_includeData_eq (hp₁₀.trans hp₁₀_ref.symm) (hm₁₀.trans hm₁₀_ref.symm)).symm hd10 hd1_m P₁_ref.mt
    rw [hmt_eq]; exact heY₁'_ref
  have heW₂' : (hd20 ▸ P₂.ms : FloerSourceModel (α₂ 0).includeData.1 P₂.W).Compares
      g₂'.toTrivialization.srcRef eW₂' := by
    have hms_eq : (hd20 ▸ P₂.ms : FloerSourceModel (α₂ 0).includeData.1 P₂_ref.W) = (hd2_m ▸ P₂_ref.ms) := by
      have : ∀ (d₁ d₂ d₃ : FloerOperatorDatum) (h12 : d₁ = d₂) (h23 : d₂ = d₃) (h13 : d₁ = d₃)
          (ms : FloerSourceModel d₁ P₂_ref.W), (h23 ▸ (h12 ▸ ms : FloerSourceModel d₂ P₂_ref.W)) = (h13 ▸ ms) := by
        rintro _ _ _ rfl rfl _ _; rfl
      exact this _ _ _ (basic_includeData_eq (hp₂₀.trans hp₂₀_ref.symm) (hm₂₀.trans hm₂₀_ref.symm)).symm hd20 hd2_m P₂_ref.ms
    rw [hms_eq]; exact heW₂'_ref
  have heY₂' : (hd20 ▸ P₂.mt : FloerTargetModel (α₂ 0).includeData.1 P₂.Y).Compares
      g₂'.toTrivialization.tgtRef eY₂' := by
    have hmt_eq : (hd20 ▸ P₂.mt : FloerTargetModel (α₂ 0).includeData.1 P₂_ref.Y) = (hd2_m ▸ P₂_ref.mt) := by
      have : ∀ (d₁ d₂ d₃ : FloerOperatorDatum) (h12 : d₁ = d₂) (h23 : d₂ = d₃) (h13 : d₁ = d₃)
          (mt : FloerTargetModel d₁ P₂_ref.Y), (h23 ▸ (h12 ▸ mt : FloerTargetModel d₂ P₂_ref.Y)) = (h13 ▸ mt) := by
        rintro _ _ _ rfl rfl _ _; rfl
      exact this _ _ _ (basic_includeData_eq (hp₂₀.trans hp₂₀_ref.symm) (hm₂₀.trans hm₂₀_ref.symm)).symm hd20 hd2_m P₂_ref.mt
    rw [hmt_eq]; exact heY₂'_ref
  -- Build fixed-map transports `t₁*, t₂*` on `g₁', g₂'`
  obtain ⟨t₁s, eW₁s_t, eY₁s_t, D1s_fib, hD1s_mod, ht₁s_e0, ht₁s_x0, ht₁s_e1, ht₁s_x1, ht₁s_peq⟩ :=
    exists_fixedMapTransport α₁ hα₁ hmap_α₁ hU₁_open hmem_α₁ g₁' m₁₀ m₁t
      (by rw [hα₁_0]; exact hp₁₀) (by rw [hα₁_0]; exact hm₁₀)
      (by rw [hα₁_1]; exact hp₁t) (by rw [hα₁_1]; exact hm₁t)
  obtain ⟨t₂s, eW₂s_t, eY₂s_t, D2s_fib, hD2s_mod, ht₂s_e0, ht₂s_x0, ht₂s_e1, ht₂s_x1, ht₂s_peq⟩ :=
    exists_fixedMapTransport α₂ hα₂ hmap_α₂ hU₂_open hmem_α₂ g₂' m₂₀ m₂t
      (by rw [hα₂_0]; exact hp₂₀) (by rw [hα₂_0]; exact hm₂₀)
      (by rw [hα₂_1]; exact hp₂t) (by rw [hα₂_1]; exact hm₂t)
  -- Pulled-back piece operator families `D₁_p : unitInterval → (P₁.W →L[ℝ] P₁.Y)` and `D₂_p`
  let D₁_p : unitInterval → (P₁.W →L[ℝ] P₁.Y) := fun τ =>
    eY₁'.symm.toContinuousLinearMap.comp
      ((g₁'.toTrivialization.pull D1s_fib ⟨(α₁ τ).includeData, hmem_α₁ τ⟩).comp
        eW₁'.toContinuousLinearMap)
  let D₂_p : unitInterval → (P₂.W →L[ℝ] P₂.Y) := fun τ =>
    eY₂'.symm.toContinuousLinearMap.comp
      ((g₂'.toTrivialization.pull D2s_fib ⟨(α₂ τ).includeData, hmem_α₂ τ⟩).comp
        eW₂'.toContinuousLinearMap)
  have hD₁_p_cont : Continuous D₁_p := by
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    letI : TopologicalSpace (FloerStage T p q k δ R₁) := FloerStage.standard T p q k δ R₁
    have hβ : Continuous (fun τ : unitInterval => (⟨(α₁ τ).includeData, hmem_α₁ τ⟩ : U₁)) :=
      ((FloerStage.continuous_includeData (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R₁)).comp hα₁).subtype_mk hmem_α₁
    exact continuous_const.clm_comp (((FloerLinearization.Continuity.Operator.proved T p q k δ
      (α₁ 0).includeData U₁ hU₁_open (hmem_α₁ 0) g₁' D1s_fib hD1s_mod).comp hβ).clm_comp continuous_const)
  have hD₂_p_cont : Continuous D₂_p := by
    letI : TopologicalSpace (FloerParameterFiber T q r k δ) := FloerOperatorTopology T q r k δ
    letI : TopologicalSpace (FloerStage T q r k δ R₂) := FloerStage.standard T q r k δ R₂
    have hβ : Continuous (fun τ : unitInterval => (⟨(α₂ τ).includeData, hmem_α₂ τ⟩ : U₂)) :=
      ((FloerStage.continuous_includeData (T := T) (p := q) (q := r) (k := k) (δ := δ) (R := R₂)).comp hα₂).subtype_mk hmem_α₂
    exact continuous_const.clm_comp (((FloerLinearization.Continuity.Operator.proved T q r k δ
      (α₂ 0).includeData U₂ hU₂_open (hmem_α₂ 0) g₂' D2s_fib hD2s_mod).comp hβ).clm_comp continuous_const)
  -- `D₁_p τ = D1_u ⟨(α₁ τ).includeData, _⟩` and `D₂_p τ = D2_u ⟨(α₂ τ).includeData, _⟩`
  have hD₁_eq_u : ∀ τ, D₁_p τ = D1_u ⟨(α₁ τ).includeData, hmem_α₁ τ⟩ := fun τ =>
    hD₁_eq_u_fn D1s_fib hD1s_mod ⟨(α₁ τ).includeData, hmem_α₁ τ⟩
  have hD₂_eq_u : ∀ τ, D₂_p τ = D2_u ⟨(α₂ τ).includeData, hmem_α₂ τ⟩ := fun τ =>
    hD₂_eq_u_fn D2s_fib hD2s_mod ⟨(α₂ τ).includeData, hmem_α₂ τ⟩
  -- Norm closeness `≤ 1/4`
  have hD_close : ∀ τ : unitInterval,
      C_PZ k δ * max (‖D₁_p τ - P₁.op‖ * ‖P₁.Q‖) (‖D₂_p τ - P₂.op‖ * ‖P₂.Q‖) ≤ 1 / 4 := by
    intro τ
    obtain ⟨hs1, hs2, h1, h2⟩ := hball_prop (σ τ) (hσ_ball τ)
    rw [hD₁_eq_u τ, hD₂_eq_u τ, mul_max_of_nonneg _ _ (C_PZ_pos k δ).le]
    exact max_le (by rw [← mul_assoc]; exact h1) (by rw [← mul_assoc]; exact h2)
  -- `CanCorrect` for `D₁_p τ` and `D₂_p τ` from `hD_close` and `C_PZ k δ ≥ 1`
  have hC_PZ_ge1 : 1 ≤ C_PZ k δ := by
    unfold C_PZ
    have : 0 ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * (1 + Real.exp δ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by positivity) (twoPieceStepBound_nonneg k)))
        (by positivity)
    linarith
  have hCan₁ : ∀ τ, CanCorrect (augmented (D₁_p τ) P₁.L) P₁.Q := fun τ => by
    refine canCorrect_of_norm_lt (augmented (D₁_p τ) P₁.L) P₁.Q ?_
    have heq : ContinuousLinearMap.id ℝ P₁.Y - (augmented (D₁_p τ) P₁.L).comp P₁.Q =
        ((P₁.op - D₁_p τ).comp (ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W)).comp P₁.Q := by
      ext y
      have hsp : P₁.L (P₁.Q y).1 + P₁.op (P₁.Q y).2 = y := P₁.Q_split y
      calc y - (P₁.L (P₁.Q y).1 + D₁_p τ (P₁.Q y).2)
          = (P₁.L (P₁.Q y).1 + P₁.op (P₁.Q y).2) - (P₁.L (P₁.Q y).1 + D₁_p τ (P₁.Q y).2) := by rw [hsp]
        _ = (P₁.op - D₁_p τ) (P₁.Q y).2 := by rw [ContinuousLinearMap.sub_apply]; abel
    rw [heq]
    have hsnd : ‖ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [one_mul]; exact norm_snd_le p
    have h1 : ‖((P₁.op - D₁_p τ).comp (ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W)).comp P₁.Q‖ ≤
        ‖D₁_p τ - P₁.op‖ * ‖P₁.Q‖ := by
      calc _ ≤ ‖(P₁.op - D₁_p τ).comp (ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W)‖ * ‖P₁.Q‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖P₁.op - D₁_p τ‖ * ‖ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W‖) * ‖P₁.Q‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ (‖P₁.op - D₁_p τ‖ * 1) * ‖P₁.Q‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _)) (norm_nonneg _)
        _ = ‖D₁_p τ - P₁.op‖ * ‖P₁.Q‖ := by rw [mul_one, norm_sub_rev]
    have h2 : C_PZ k δ * (‖D₁_p τ - P₁.op‖ * ‖P₁.Q‖) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (C_PZ_pos k δ).le).trans (hD_close τ)
    nlinarith [norm_nonneg (D₁_p τ - P₁.op), norm_nonneg P₁.Q]
  have hCan₂ : ∀ τ, CanCorrect (augmented (D₂_p τ) P₂.L) P₂.Q := fun τ => by
    refine canCorrect_of_norm_lt (augmented (D₂_p τ) P₂.L) P₂.Q ?_
    have heq : ContinuousLinearMap.id ℝ P₂.Y - (augmented (D₂_p τ) P₂.L).comp P₂.Q =
        ((P₂.op - D₂_p τ).comp (ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W)).comp P₂.Q := by
      ext y
      have hsp : P₂.L (P₂.Q y).1 + P₂.op (P₂.Q y).2 = y := P₂.Q_split y
      calc y - (P₂.L (P₂.Q y).1 + D₂_p τ (P₂.Q y).2)
          = (P₂.L (P₂.Q y).1 + P₂.op (P₂.Q y).2) - (P₂.L (P₂.Q y).1 + D₂_p τ (P₂.Q y).2) := by rw [hsp]
        _ = (P₂.op - D₂_p τ) (P₂.Q y).2 := by rw [ContinuousLinearMap.sub_apply]; abel
    rw [heq]
    have hsnd : ‖ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [one_mul]; exact norm_snd_le p
    have h1 : ‖((P₂.op - D₂_p τ).comp (ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W)).comp P₂.Q‖ ≤
        ‖D₂_p τ - P₂.op‖ * ‖P₂.Q‖ := by
      calc _ ≤ ‖(P₂.op - D₂_p τ).comp (ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W)‖ * ‖P₂.Q‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖P₂.op - D₂_p τ‖ * ‖ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W‖) * ‖P₂.Q‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ (‖P₂.op - D₂_p τ‖ * 1) * ‖P₂.Q‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _)) (norm_nonneg _)
        _ = ‖D₂_p τ - P₂.op‖ * ‖P₂.Q‖ := by rw [mul_one, norm_sub_rev]
    have h2 : C_PZ k δ * (‖D₂_p τ - P₂.op‖ * ‖P₂.Q‖) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (C_PZ_pos k δ).le).trans (hD_close τ)
    nlinarith [norm_nonneg (D₂_p τ - P₂.op), norm_nonneg P₂.Q]
  -- Build pushed compactly supported stabilizations `C₁t, C₂t` on `m₁t, m₂t`
  have hD₁_t_eq : ∀ τ, (t₁s.path τ).1 =
      eY₁s_t.toContinuousLinearMap.comp
        ((eY₁'.toContinuousLinearMap.comp ((D₁_p τ).comp eW₁'.symm.toContinuousLinearMap)).comp
          eW₁s_t.symm.toContinuousLinearMap) := fun τ => by
    rw [ht₁s_peq τ]; ext w
    change eY₁s_t (g₁'.toTrivialization.pull D1s_fib ⟨(α₁ τ).includeData, hmem_α₁ τ⟩ (eW₁s_t.symm w)) =
      eY₁s_t (eY₁' (eY₁'.symm (g₁'.toTrivialization.pull D1s_fib ⟨(α₁ τ).includeData, hmem_α₁ τ⟩
        (eW₁' (eW₁'.symm (eW₁s_t.symm w))))))
    rw [eW₁'.apply_symm_apply, eY₁'.apply_symm_apply]
  have hD₂_t_eq : ∀ τ, (t₂s.path τ).1 =
      eY₂s_t.toContinuousLinearMap.comp
        ((eY₂'.toContinuousLinearMap.comp ((D₂_p τ).comp eW₂'.symm.toContinuousLinearMap)).comp
          eW₂s_t.symm.toContinuousLinearMap) := fun τ => by
    rw [ht₂s_peq τ]; ext w
    change eY₂s_t (g₂'.toTrivialization.pull D2s_fib ⟨(α₂ τ).includeData, hmem_α₂ τ⟩ (eW₂s_t.symm w)) =
      eY₂s_t (eY₂' (eY₂'.symm (g₂'.toTrivialization.pull D2s_fib ⟨(α₂ τ).includeData, hmem_α₂ τ⟩
        (eW₂' (eW₂'.symm (eW₂s_t.symm w))))))
    rw [eW₂'.apply_symm_apply, eY₂'.apply_symm_apply]
  have hP1_ms_g1 : ∀ w ξ, P₁.ms.rel w ξ → g₁'.toTrivialization.srcRef.rel (eW₁' w) ξ := fun w ξ hξ => by
    have h : ∀ (d : FloerOperatorDatum) (hd : m₁₀.stage.includeData.1 = d) (ξ' : FloerAlong d.raw),
        HEq ξ ξ' → (hd ▸ P₁.ms : FloerSourceModel d P₁.W).rel w ξ' := by rintro _ rfl _ hq; cases eq_of_heq hq; exact hξ
    exact heW₁' w ξ (h _ hd10 ξ HEq.rfl)
  have hP1_mt_g1 : ∀ y η, P₁.mt.rel y η → g₁'.toTrivialization.tgtRef.rel (eY₁' y) η := fun y η hη => by
    have h : ∀ (d : FloerOperatorDatum) (hd : m₁₀.stage.includeData.1 = d) (η' : FloerForms d.raw),
        HEq η η' → (hd ▸ P₁.mt : FloerTargetModel d P₁.Y).rel y η' := by rintro _ rfl _ hq; cases eq_of_heq hq; exact hη
    exact heY₁' y η (h _ hd10 η HEq.rfl)
  have hP2_ms_g2 : ∀ w ξ, P₂.ms.rel w ξ → g₂'.toTrivialization.srcRef.rel (eW₂' w) ξ := fun w ξ hξ => by
    have h : ∀ (d : FloerOperatorDatum) (hd : m₂₀.stage.includeData.1 = d) (ξ' : FloerAlong d.raw),
        HEq ξ ξ' → (hd ▸ P₂.ms : FloerSourceModel d P₂.W).rel w ξ' := by rintro _ rfl _ hq; cases eq_of_heq hq; exact hξ
    exact heW₂' w ξ (h _ hd20 ξ HEq.rfl)
  have hP2_mt_g2 : ∀ y η, P₂.mt.rel y η → g₂'.toTrivialization.tgtRef.rel (eY₂' y) η := fun y η hη => by
    have h : ∀ (d : FloerOperatorDatum) (hd : m₂₀.stage.includeData.1 = d) (η' : FloerForms d.raw),
        HEq η η' → (hd ▸ P₂.mt : FloerTargetModel d P₂.Y).rel y η' := by rintro _ rfl _ hq; cases eq_of_heq hq; exact hη
    exact heY₂' y η (h _ hd20 η HEq.rfl)
  let exit₁' : m₁t.Y ≃L[ℝ] g₁'.Y := t₁s.exit'.trans eY₁s_t.symm
  let exit₂' : m₂t.Y ≃L[ℝ] g₂'.Y := t₂s.exit'.trans eY₂s_t.symm
  let entry₁' : m₁t.W ≃L[ℝ] g₁'.W := t₁s.entry'.trans eW₁s_t.symm
  let entry₂' : m₂t.W ≃L[ℝ] g₂'.W := t₂s.entry'.trans eW₂s_t.symm
  let C₁t : FloerCompactStabilization m₁t :=
    { n := C₁₀.n
      L := exit₁'.symm.toLinearMap.comp (eY₁'.toLinearMap.comp P₁.L)
      surj := fun y => by
        obtain ⟨⟨a, w⟩, h⟩ : ∃ u : Aux C₁₀.n × P₁.W, augmented (D₁_p 1) P₁.L u = eY₁'.symm (exit₁' y) :=
          ⟨correct (augmented (D₁_p 1) P₁.L) P₁.Q (eY₁'.symm (exit₁' y)), (hCan₁ 1).split _⟩
        refine ⟨(a, entry₁'.symm (eW₁' w)), exit₁'.injective ?_⟩
        change exit₁' (exit₁'.symm (eY₁' (P₁.L a)) + m₁t.op (entry₁'.symm (eW₁' w))) = exit₁' y
        rw [map_add]
        have htgt : (t₁s.path 1).1 = conjugated m₁t.op t₁s.entry' t₁s.exit' := congrArg Subtype.val t₁s.path.target
        have h1 : exit₁' (m₁t.op (entry₁'.symm (eW₁' w))) = eY₁' (D₁_p 1 w) := by
          have hp1 := hD₁_t_eq 1; rw [htgt] at hp1
          have happly := congrArg (fun f : t₁s.W →L[ℝ] t₁s.Y => eY₁s_t.symm (f (eW₁s_t (eW₁' w)))) hp1
          change eY₁s_t.symm (t₁s.exit' (m₁t.op (t₁s.entry'.symm (eW₁s_t (eW₁' w))))) =
            eY₁s_t.symm (eY₁s_t (eY₁' (D₁_p 1 (eW₁'.symm (eW₁s_t.symm (eW₁s_t (eW₁' w))))))) at happly
          rw [eW₁s_t.symm_apply_apply, eW₁'.symm_apply_apply, eY₁s_t.symm_apply_apply] at happly
          exact happly
        have h2 : exit₁' (exit₁'.symm (eY₁' (P₁.L a))) = eY₁' (P₁.L a) := exit₁'.apply_symm_apply _
        rw [h1, h2, ← map_add]
        change eY₁' (augmented (D₁_p 1) P₁.L (a, w)) = exit₁' y
        rw [h, eY₁'.apply_symm_apply]
      away := fun a => by
        obtain ⟨η, hη, hsupp⟩ := hC1_supp a
        have hηP : P₁.mt.rel (P₁.L a) η := by rw [P₁.L_eq]; exact P₁.eY_comp _ η hη
        let x1₁ : U₁ := ⟨(α₁ 1).includeData, hmem_α₁ 1⟩
        have hrep := g₁'.toTrivialization.tgt_rep x1₁ (eY₁' (P₁.L a)) η (hP1_mt_g1 _ η hηP)
        obtain ⟨η', hη'⟩ := m₁t.tgt.isRealization.exists_rep (exit₁'.symm (eY₁' (P₁.L a)))
        have h1' := ht₁s_x1 _ η' hη'
        have h1'' : (g₁'.toTrivialization.tgtModel x1₁).rel
            (g₁'.toTrivialization.tgtIso x1₁ (eY₁' (P₁.L a))) η' := by
          have heq : eY₁s_t.symm (t₁s.exit' (exit₁'.symm (eY₁' (P₁.L a)))) = eY₁' (P₁.L a) :=
            exit₁'.apply_symm_apply _
          rwa [heq] at h1'
        refine ⟨floerTransportForm (g₁'.toTrivialization.tgtTransport x1₁) η,
          targetModel_rel_of_ae m₁t.tgt hη'
            (targetModel_rel_ae_eq (g₁'.toTrivialization.tgtModel x1₁) h1'' hrep),
          (R₀ : ℝ), fun y hy => ?_⟩
        ext v
        change (g₁'.toTrivialization.tgtTransport x1₁ y) (η y v) = 0
        rw [hsupp y hy, ContinuousLinearMap.zero_apply, map_zero]
    }
  let C₂t : FloerCompactStabilization m₂t :=
    { n := C₂₀.n
      L := exit₂'.symm.toLinearMap.comp (eY₂'.toLinearMap.comp P₂.L)
      surj := fun y => by
        obtain ⟨⟨a, w⟩, h⟩ : ∃ u : Aux C₂₀.n × P₂.W, augmented (D₂_p 1) P₂.L u = eY₂'.symm (exit₂' y) :=
          ⟨correct (augmented (D₂_p 1) P₂.L) P₂.Q (eY₂'.symm (exit₂' y)), (hCan₂ 1).split _⟩
        refine ⟨(a, entry₂'.symm (eW₂' w)), exit₂'.injective ?_⟩
        change exit₂' (exit₂'.symm (eY₂' (P₂.L a)) + m₂t.op (entry₂'.symm (eW₂' w))) = exit₂' y
        rw [map_add]
        have htgt : (t₂s.path 1).1 = conjugated m₂t.op t₂s.entry' t₂s.exit' := congrArg Subtype.val t₂s.path.target
        have h1 : exit₂' (m₂t.op (entry₂'.symm (eW₂' w))) = eY₂' (D₂_p 1 w) := by
          have hp2 := hD₂_t_eq 1; rw [htgt] at hp2
          have happly := congrArg (fun f : t₂s.W →L[ℝ] t₂s.Y => eY₂s_t.symm (f (eW₂s_t (eW₂' w)))) hp2
          change eY₂s_t.symm (t₂s.exit' (m₂t.op (t₂s.entry'.symm (eW₂s_t (eW₂' w))))) =
            eY₂s_t.symm (eY₂s_t (eY₂' (D₂_p 1 (eW₂'.symm (eW₂s_t.symm (eW₂s_t (eW₂' w))))))) at happly
          rw [eW₂s_t.symm_apply_apply, eW₂'.symm_apply_apply, eY₂s_t.symm_apply_apply] at happly
          exact happly
        have h2 : exit₂' (exit₂'.symm (eY₂' (P₂.L a))) = eY₂' (P₂.L a) := exit₂'.apply_symm_apply _
        rw [h1, h2, ← map_add]
        change eY₂' (augmented (D₂_p 1) P₂.L (a, w)) = exit₂' y
        rw [h, eY₂'.apply_symm_apply]
      away := fun a => by
        obtain ⟨η, hη, hsupp⟩ := hC2_supp a
        have hηP : P₂.mt.rel (P₂.L a) η := by rw [P₂.L_eq]; exact P₂.eY_comp _ η hη
        let x2₁ : U₂ := ⟨(α₂ 1).includeData, hmem_α₂ 1⟩
        have hrep := g₂'.toTrivialization.tgt_rep x2₁ (eY₂' (P₂.L a)) η (hP2_mt_g2 _ η hηP)
        obtain ⟨η', hη'⟩ := m₂t.tgt.isRealization.exists_rep (exit₂'.symm (eY₂' (P₂.L a)))
        have h2' := ht₂s_x1 _ η' hη'
        have h2'' : (g₂'.toTrivialization.tgtModel x2₁).rel
            (g₂'.toTrivialization.tgtIso x2₁ (eY₂' (P₂.L a))) η' := by
          have heq : eY₂s_t.symm (t₂s.exit' (exit₂'.symm (eY₂' (P₂.L a)))) = eY₂' (P₂.L a) :=
            exit₂'.apply_symm_apply _
          rwa [heq] at h2'
        refine ⟨floerTransportForm (g₂'.toTrivialization.tgtTransport x2₁) η,
          targetModel_rel_of_ae m₂t.tgt hη'
            (targetModel_rel_ae_eq (g₂'.toTrivialization.tgtModel x2₁) h2'' hrep),
          (R₀ : ℝ), fun y hy => ?_⟩
        ext v
        change (g₂'.toTrivialization.tgtTransport x2₁ y) (η y v) = 0
        rw [hsupp y hy, ContinuousLinearMap.zero_apply, map_zero]
    }
  -- Return `(C₁₀, C₂₀, C₁t, C₂t)` and prove `FloerGluingSignNatural`
  refine ⟨C₁₀, C₂₀, C₁t, C₂t, ?_⟩
  -- Build commutators `K₁, K₂`, metric ratio `M_met`, `L²` lower bound `(c₀, M)`, defect decay `L_app`
  obtain ⟨K₁, hK₁_cont, ⟨C_K₁, hCK₁_nn, hCK₁_bd⟩, hK₁_rep⟩ :=
    exists_trigComm_family α₁ (hd10 ▸ P₁.ms) (hd10 ▸ P₁.mt) D₁_p hD₁_p_cont
      (fun τ => g₁'.toTrivialization.Ws ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => g₁'.toTrivialization.Ys ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => g₁'.toTrivialization.srcModel ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => g₁'.toTrivialization.tgtModel ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => D1s_fib ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => hD1s_mod ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => eW₁'.trans (g₁'.toTrivialization.srcIso ⟨(α₁ τ).includeData, hmem_α₁ τ⟩))
      (fun τ => eY₁'.trans (g₁'.toTrivialization.tgtIso ⟨(α₁ τ).includeData, hmem_α₁ τ⟩))
      (fun τ => g₁'.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem_α₁ τ⟩)
      (fun τ => by ext w; rfl)
      (fun τ w ξ hξ => by
        have h := g₁'.toTrivialization.src_rep ⟨(α₁ τ).includeData, hmem_α₁ τ⟩ (eW₁' w) ξ (heW₁' w ξ hξ)
        have hσs : ∀ y, g₁'.toTrivialization.srcTransport ⟨(α₁ τ).includeData, hmem_α₁ τ⟩ y =
            ContinuousLinearEquiv.refl ℝ T.E :=
          fun y => srcTransport_eq_refl_of_same_map g₁' (hmem_α₁ τ) (hmap_α₁ τ) y
        have heq : floerTransportSection (g₁'.toTrivialization.srcTransport ⟨(α₁ τ).includeData, hmem_α₁ τ⟩) ξ = ξ := by
          funext y; simp only [floerTransportSection, hσs y]; rfl
        rwa [heq] at h)
      (fun τ u η hη => g₁'.toTrivialization.tgt_rep ⟨(α₁ τ).includeData, hmem_α₁ τ⟩ (eY₁' u) η (heY₁' u η hη))
  obtain ⟨K₂, hK₂_cont, ⟨C_K₂, hCK₂_nn, hCK₂_bd⟩, hK₂_rep⟩ :=
    exists_trigComm_family α₂ (hd20 ▸ P₂.ms) (hd20 ▸ P₂.mt) D₂_p hD₂_p_cont
      (fun τ => g₂'.toTrivialization.Ws ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => g₂'.toTrivialization.Ys ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => g₂'.toTrivialization.srcModel ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => g₂'.toTrivialization.tgtModel ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => D2s_fib ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => hD2s_mod ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => eW₂'.trans (g₂'.toTrivialization.srcIso ⟨(α₂ τ).includeData, hmem_α₂ τ⟩))
      (fun τ => eY₂'.trans (g₂'.toTrivialization.tgtIso ⟨(α₂ τ).includeData, hmem_α₂ τ⟩))
      (fun τ => g₂'.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem_α₂ τ⟩)
      (fun τ => by ext w; rfl)
      (fun τ w ξ hξ => by
        have h := g₂'.toTrivialization.src_rep ⟨(α₂ τ).includeData, hmem_α₂ τ⟩ (eW₂' w) ξ (heW₂' w ξ hξ)
        have hσs : ∀ y, g₂'.toTrivialization.srcTransport ⟨(α₂ τ).includeData, hmem_α₂ τ⟩ y =
            ContinuousLinearEquiv.refl ℝ T.E :=
          fun y => srcTransport_eq_refl_of_same_map g₂' (hmem_α₂ τ) (hmap_α₂ τ) y
        have heq : floerTransportSection (g₂'.toTrivialization.srcTransport ⟨(α₂ τ).includeData, hmem_α₂ τ⟩) ξ = ξ := by
          funext y; simp only [floerTransportSection, hσs y]; rfl
        rwa [heq] at h)
      (fun τ u η hη => g₂'.toTrivialization.tgt_rep ⟨(α₂ τ).includeData, hmem_α₂ τ⟩ (eY₂' u) η (heY₂' u η hη))
  obtain ⟨M₁_m, hM₁_1, hM₁_bd⟩ := exists_twoSided_metric_ratio α₁ hα₁
  obtain ⟨M₂_m, hM₂_1, hM₂_bd⟩ := exists_twoSided_metric_ratio α₂ hα₂
  let M_met : ℝ := max M₁_m M₂_m
  have hM_met1 : 1 ≤ M_met := hM₁_1.trans (le_max_left _ _)
  have hM_met₁ : ∀ τ s x v,
      (α₁ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₁ 0).includeData.1.raw.floerMetric s x v v ∧
      (α₁ 0).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₁ τ).includeData.1.raw.floerMetric s x v v :=
    fun τ s x v =>
      ⟨(hM₁_bd τ s x v).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (floerMetric_nonneg' _ _ _ _)),
       (hM₁_bd τ s x v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (floerMetric_nonneg' _ _ _ _))⟩
  have hM_met₂ : ∀ τ s x v,
      (α₂ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₂ 0).includeData.1.raw.floerMetric s x v v ∧
      (α₂ 0).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₂ τ).includeData.1.raw.floerMetric s x v v :=
    fun τ s x v =>
      ⟨(hM₂_bd τ s x v).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (floerMetric_nonneg' _ _ _ _)),
       (hM₂_bd τ s x v).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (floerMetric_nonneg' _ _ _ _))⟩
  let I₀ := stdAuxInnerProduct (C₁₀.n + C₂₀.n)
  obtain ⟨C_I, hCI_nn, hCI_bd⟩ := exists_auxInner_bound (n₁ := C₁₀.n) (n₂ := C₂₀.n) I₀
  -- Build continuous kernel parametrizations `vK₁, vK₂` via `Correction.project`
  let K₁₀ := operatorKernel (augmented P₁.op P₁.L)
  let K₂₀ := operatorKernel (augmented P₂.op P₂.L)
  have hP1_fred : fredholmCondition P₁.op := by
    have hconj : conjugated m₁₀.op P₁.eW P₁.eY = P₁.op := by
      ext w; change P₁.eY (m₁₀.op (P₁.eW.symm w)) = P₁.op w
      have h := m₁₀.models.commutes P₁.models P₁.eW_comp P₁.eY_comp (P₁.eW.symm w)
      rwa [P₁.eW.apply_symm_apply] at h
    rw [← hconj]; exact (mkConjugation' m₁₀.op m₁₀.fredholm P₁.eW P₁.eY).fredholm
  have hP2_fred : fredholmCondition P₂.op := by
    have hconj : conjugated m₂₀.op P₂.eW P₂.eY = P₂.op := by
      ext w; change P₂.eY (m₂₀.op (P₂.eW.symm w)) = P₂.op w
      have h := m₂₀.models.commutes P₂.models P₂.eW_comp P₂.eY_comp (P₂.eW.symm w)
      rwa [P₂.eW.apply_symm_apply] at h
    rw [← hconj]; exact (mkConjugation' m₂₀.op m₂₀.fredholm P₂.eW P₂.eY).fredholm
  haveI : FiniteDimensional ℝ K₁₀ := finiteDimensional_ker_augmented P₁.op hP1_fred P₁.L
  haveI : FiniteDimensional ℝ K₂₀ := finiteDimensional_ker_augmented P₂.op hP2_fred P₂.L
  let vK₁ : unitInterval → K₁₀ →L[ℝ] Aux C₁₀.n × P₁.W := fun τ =>
    (project (augmented (D₁_p τ) P₁.L) (correct (augmented (D₁_p τ) P₁.L) P₁.Q)).comp
      (LinearMap.ker (augmented P₁.op P₁.L).toLinearMap).subtypeL
  let vK₂ : unitInterval → K₂₀ →L[ℝ] Aux C₂₀.n × P₂.W := fun τ =>
    (project (augmented (D₂_p τ) P₂.L) (correct (augmented (D₂_p τ) P₂.L) P₂.Q)).comp
      (LinearMap.ker (augmented P₂.op P₂.L).toLinearMap).subtypeL
  have hvK₁_cont : Continuous vK₁ :=
    (continuousOn_project.comp_continuous
      ((continuous_augmented D₁_p hD₁_p_cont P₁.L).prod_mk continuous_const) hCan₁).clm_comp continuous_const
  have hvK₂_cont : Continuous vK₂ :=
    (continuousOn_project.comp_continuous
      ((continuous_augmented D₂_p hD₂_p_cont P₂.L).prod_mk continuous_const) hCan₂).clm_comp continuous_const
  have hvK₁_props := fun τ => kernel_proj_bijective_of_canCorrect P₁.op (D₁_p τ) P₁.L P₁.Q P₁.Q_split (hCan₁ τ)
  have hvK₂_props := fun τ => kernel_proj_bijective_of_canCorrect P₂.op (D₂_p τ) P₂.L P₂.Q P₂.Q_split (hCan₂ τ)
  -- Uniform `L²` lower bound `(c₀, M)` and defect decay `L_app`
  obtain ⟨c₀, M, hc₀, hL2_low⟩ := exists_twoPiece_l2_lower P₁ P₂ I₀ hM_met1 vK₁ hvK₁_cont
    (fun τ => (hvK₁_props τ).2.1) vK₂ hvK₂_cont (fun τ => (hvK₂_props τ).2.1)
  let C_Rinv : ℝ := 4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))
  have hCRinv_nn : 0 ≤ C_Rinv := by
    have h1 := P₁.C_L2_nonneg; have h2 := P₂.C_L2_nonneg; dsimp [C_Rinv]; positivity
  let ε : ℝ := Real.sqrt (c₀ / (2 * (M_met * C_Rinv + 1)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_sq : M_met * C_Rinv * ε ^ 2 ≤ c₀ / 2 := by
    have hsq : ε ^ 2 = c₀ / (2 * (M_met * C_Rinv + 1)) := Real.sq_sqrt (by positivity)
    rw [hsq]
    have hden : 0 < 2 * (M_met * C_Rinv + 1) := by positivity
    have hle : M_met * C_Rinv ≤ M_met * C_Rinv + 1 := by linarith
    have h1 : M_met * C_Rinv * (c₀ / (2 * (M_met * C_Rinv + 1))) ≤
        (M_met * C_Rinv + 1) * (c₀ / (2 * (M_met * C_Rinv + 1))) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have h2 : (M_met * C_Rinv + 1) * (c₀ / (2 * (M_met * C_Rinv + 1))) = c₀ / 2 := by
      field_simp [(show M_met * C_Rinv + 1 ≠ 0 by positivity)]; ring
    linarith
  obtain ⟨L_app, _, hL_def⟩ := exists_twoPiece_defect_small P₁ P₂ K₁ hK₁_cont K₂ hK₂_cont
    vK₁ hvK₁_cont vK₂ hvK₂_cont hε_pos
  -- Commutator decay threshold `L_comm`
  have hδ_pos : 0 < δ := (γ₁ t₀).small.2.1
  let B_comm : ℝ := C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖)
  have hBcomm_nn : 0 ≤ B_comm := mul_nonneg (C_comm_base_nonneg k δ)
    (le_trans (mul_nonneg hCK₁_nn (norm_nonneg _)) (le_max_left _ _))
  obtain ⟨L_comm, hL_comm⟩ : ∃ L_comm : ℝ, ∀ L : ℝ, L_comm ≤ L → B_comm * Real.exp (-δ * L) ≤ 1 / 4 := by
    have htend : Tendsto (fun L : ℝ => Real.exp (-δ * L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id)
    have hev := (tendsto_order.mp htend).2 (1 / (4 * (B_comm + 1))) (by positivity)
    obtain ⟨L_c, hLc⟩ := eventually_atTop.mp hev
    refine ⟨L_c, fun L hL => ?_⟩
    have h1 := (hLc L hL).le
    have h2 : B_comm * Real.exp (-δ * L) ≤ (B_comm + 1) * (1 / (4 * (B_comm + 1))) :=
      mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by positivity)
    have h3 : (B_comm + 1) * (1 / (4 * (B_comm + 1))) = 1 / 4 := by
      field_simp [(show B_comm + 1 ≠ 0 by positivity)]; ring
    linarith
  -- Uniform neck threshold `L₀`
  let L₀ : ℝ := max (max (2 * (R₀ : ℝ) + 12) (max ((R₁ : ℝ) + 2) ((R₂ : ℝ) + 2)))
    (max ((M : ℝ) + 2) (max L_app L_comm))
  refine ⟨L₀, fun L hL d₀ S₀ κ₀ Φ₀ d₁ S₁ κ₁ Φ₁ t₁ t₂ t₃ hd₀ hL2₀ hS₀ hκ₀ hΦ₀ hd₁ hL2₁ hS₁ hκ₁ hΦ₁ x₁ x₂ => ?_⟩
  have hL_2R : 2 * (R₀ : ℝ) + 12 ≤ L :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL
  have hL₁ : (R₁ : ℝ) + 1 ≤ L := by
    have : (R₁ : ℝ) + 2 ≤ L := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hL
    linarith
  have hL₂ : (R₂ : ℝ) + 1 ≤ L := by
    have : (R₂ : ℝ) + 2 ≤ L := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hL
    linarith
  have hL_M : (M : ℝ) + 2 ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL
  have hL_app : L_app ≤ L := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hL
  have hL_cm : L_comm ≤ L := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hL
  -- Weak equation & transport compatibility on pieces 1 and 2
  have ht1s_e0_eq : ∀ w : m₁₀.W, eW₁s_t.symm (t₁s.entry w) = eW₁' (P₁.eW w) := fun w => by
    obtain ⟨ξ, hξ⟩ := m₁₀.src.isRealization.exists_rep w
    exact g₁'.toTrivialization.srcRef.rel_injective (ht₁s_e0 w ξ hξ) (hP1_ms_g1 _ ξ (P₁.eW_comp w ξ hξ))
  have ht1s_x0_eq : ∀ y : m₁₀.Y, eY₁s_t.symm (t₁s.exit y) = eY₁' (P₁.eY y) := fun y => by
    obtain ⟨η, hη⟩ := m₁₀.tgt.isRealization.exists_rep y
    exact g₁'.toTrivialization.tgtRef.rel_injective (ht₁s_x0 y η hη) (hP1_mt_g1 _ η (P₁.eY_comp y η hη))
  have ht2s_e0_eq : ∀ w : m₂₀.W, eW₂s_t.symm (t₂s.entry w) = eW₂' (P₂.eW w) := fun w => by
    obtain ⟨ξ, hξ⟩ := m₂₀.src.isRealization.exists_rep w
    exact g₂'.toTrivialization.srcRef.rel_injective (ht₂s_e0 w ξ hξ) (hP2_ms_g2 _ ξ (P₂.eW_comp w ξ hξ))
  have ht2s_x0_eq : ∀ y : m₂₀.Y, eY₂s_t.symm (t₂s.exit y) = eY₂' (P₂.eY y) := fun y => by
    obtain ⟨η, hη⟩ := m₂₀.tgt.isRealization.exists_rep y
    exact g₂'.toTrivialization.tgtRef.rel_injective (ht₂s_x0 y η hη) (hP2_mt_g2 _ η (P₂.eY_comp y η hη))
  have ht1s_e1_ref : ∀ w ξ, m₁t.src.rel w ξ → g₁'.toTrivialization.srcRef.rel (eW₁s_t.symm (t₁s.entry' w)) ξ := by
    intro w ξ hξ
    have h1 := ht₁s_e1 w ξ hξ
    obtain ⟨ξ_ref, hξ_ref⟩ := g₁'.toTrivialization.srcRef.isRealization.exists_rep (eW₁s_t.symm (t₁s.entry' w))
    have h2 := g₁'.toTrivialization.src_rep ⟨(α₁ 1).includeData, hmem_α₁ 1⟩ (eW₁s_t.symm (t₁s.entry' w)) ξ_ref hξ_ref
    have hσs : ∀ y, g₁'.toTrivialization.srcTransport ⟨(α₁ 1).includeData, hmem_α₁ 1⟩ y =
        ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₁' (hmem_α₁ 1) (hmap_α₁ 1) y
    have h2' : (g₁'.toTrivialization.srcModel ⟨(α₁ 1).includeData, hmem_α₁ 1⟩).rel
        (g₁'.toTrivialization.srcIso ⟨(α₁ 1).includeData, hmem_α₁ 1⟩ (eW₁s_t.symm (t₁s.entry' w))) ξ_ref := by
      have heq : floerTransportSection (g₁'.toTrivialization.srcTransport ⟨(α₁ 1).includeData, hmem_α₁ 1⟩) ξ_ref = ξ_ref := by
        funext y; simp only [floerTransportSection, hσs y]; rfl
      rwa [heq] at h2
    exact sourceModel_rel_of_ae g₁'.toTrivialization.srcRef hξ_ref
      (sourceModel_rel_ae_eq (g₁'.toTrivialization.srcModel ⟨(α₁ 1).includeData, hmem_α₁ 1⟩) h2' h1)
  have ht2s_e1_ref : ∀ w ξ, m₂t.src.rel w ξ → g₂'.toTrivialization.srcRef.rel (eW₂s_t.symm (t₂s.entry' w)) ξ := by
    intro w ξ hξ
    have h1 := ht₂s_e1 w ξ hξ
    obtain ⟨ξ_ref, hξ_ref⟩ := g₂'.toTrivialization.srcRef.isRealization.exists_rep (eW₂s_t.symm (t₂s.entry' w))
    have h2 := g₂'.toTrivialization.src_rep ⟨(α₂ 1).includeData, hmem_α₂ 1⟩ (eW₂s_t.symm (t₂s.entry' w)) ξ_ref hξ_ref
    have hσs : ∀ y, g₂'.toTrivialization.srcTransport ⟨(α₂ 1).includeData, hmem_α₂ 1⟩ y =
        ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₂' (hmem_α₂ 1) (hmap_α₂ 1) y
    have h2' : (g₂'.toTrivialization.srcModel ⟨(α₂ 1).includeData, hmem_α₂ 1⟩).rel
        (g₂'.toTrivialization.srcIso ⟨(α₂ 1).includeData, hmem_α₂ 1⟩ (eW₂s_t.symm (t₂s.entry' w))) ξ_ref := by
      have heq : floerTransportSection (g₂'.toTrivialization.srcTransport ⟨(α₂ 1).includeData, hmem_α₂ 1⟩) ξ_ref = ξ_ref := by
        funext y; simp only [floerTransportSection, hσs y]; rfl
      rwa [heq] at h2
    exact sourceModel_rel_of_ae g₂'.toTrivialization.srcRef hξ_ref
      (sourceModel_rel_ae_eq (g₂'.toTrivialization.srcModel ⟨(α₂ 1).includeData, hmem_α₂ 1⟩) h2' h1)
  have hD₁_weak : ∀ (τ : unitInterval) (w : P₁.W) (ξ : FloerAlong (α₁ τ).includeData.1.raw)
      (η : FloerForms m₁₀.stage.includeData.1.raw),
      P₁.ms.rel w ξ → P₁.mt.rel (D₁_p τ w) η →
      ∀ Cconn : FloerConnectionData (α₁ τ).includeData.1.raw,
        FloerWeakEquation Cconn .trajectory ξ
          (floerTransportForm (g₁'.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem_α₁ τ⟩) η) := by
    intro τ w ξ η hξ hη Cconn
    let xτ : U₁ := ⟨(α₁ τ).includeData, hmem_α₁ τ⟩
    have h1 := g₁'.toTrivialization.src_rep xτ (eW₁' w) ξ (hP1_ms_g1 w ξ hξ)
    have hσs : ∀ y, g₁'.toTrivialization.srcTransport xτ y = ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₁' (hmem_α₁ τ) (hmap_α₁ τ) y
    have h1' : (g₁'.toTrivialization.srcModel xτ).rel (g₁'.toTrivialization.srcIso xτ (eW₁' w)) ξ := by
      have heq : floerTransportSection (g₁'.toTrivialization.srcTransport xτ) ξ = ξ := by
        funext y; simp only [floerTransportSection, hσs y]; rfl
      rwa [heq] at h1
    have h2 := g₁'.toTrivialization.tgt_rep xτ (g₁'.toTrivialization.pull D1s_fib xτ (eW₁' w)) η
      (by have h0 := hP1_mt_g1 (D₁_p τ w) η hη
          change g₁'.toTrivialization.tgtRef.rel
            (eY₁' (eY₁'.symm (g₁'.toTrivialization.pull D1s_fib xτ (eW₁' w)))) η at h0
          rwa [eY₁'.apply_symm_apply] at h0)
    have h2' : (g₁'.toTrivialization.tgtModel xτ).rel (D1s_fib xτ (g₁'.toTrivialization.srcIso xτ (eW₁' w)))
        (floerTransportForm (g₁'.toTrivialization.tgtTransport xτ) η) := by
      simpa [FloerTrivialization.pull] using h2
    exact ((hD1s_mod xτ).2 Cconn _ ξ h1' _
      ((g₁'.toTrivialization.tgtModel xτ).isRealization.rep_mem _ _ h2')).mp h2'
  have hD₂_weak : ∀ (τ : unitInterval) (w : P₂.W) (ξ : FloerAlong (α₂ τ).includeData.1.raw)
      (η : FloerForms m₂₀.stage.includeData.1.raw),
      P₂.ms.rel w ξ → P₂.mt.rel (D₂_p τ w) η →
      ∀ Cconn : FloerConnectionData (α₂ τ).includeData.1.raw,
        FloerWeakEquation Cconn .trajectory ξ
          (floerTransportForm (g₂'.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem_α₂ τ⟩) η) := by
    intro τ w ξ η hξ hη Cconn
    let xτ : U₂ := ⟨(α₂ τ).includeData, hmem_α₂ τ⟩
    have h1 := g₂'.toTrivialization.src_rep xτ (eW₂' w) ξ (hP2_ms_g2 w ξ hξ)
    have hσs : ∀ y, g₂'.toTrivialization.srcTransport xτ y = ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₂' (hmem_α₂ τ) (hmap_α₂ τ) y
    have h1' : (g₂'.toTrivialization.srcModel xτ).rel (g₂'.toTrivialization.srcIso xτ (eW₂' w)) ξ := by
      have heq : floerTransportSection (g₂'.toTrivialization.srcTransport xτ) ξ = ξ := by
        funext y; simp only [floerTransportSection, hσs y]; rfl
      rwa [heq] at h1
    have h2 := g₂'.toTrivialization.tgt_rep xτ (g₂'.toTrivialization.pull D2s_fib xτ (eW₂' w)) η
      (by have h0 := hP2_mt_g2 (D₂_p τ w) η hη
          change g₂'.toTrivialization.tgtRef.rel
            (eY₂' (eY₂'.symm (g₂'.toTrivialization.pull D2s_fib xτ (eW₂' w)))) η at h0
          rwa [eY₂'.apply_symm_apply] at h0)
    have h2' : (g₂'.toTrivialization.tgtModel xτ).rel (D2s_fib xτ (g₂'.toTrivialization.srcIso xτ (eW₂' w)))
        (floerTransportForm (g₂'.toTrivialization.tgtTransport xτ) η) := by
      simpa [FloerTrivialization.pull] using h2
    exact ((hD2s_mod xτ).2 Cconn _ ξ h1' _
      ((g₂'.toTrivialization.tgtModel xτ).isRealization.rep_mem _ _ h2')).mp h2'
  -- Cast `hK₁_rep, hK₂_rep` from `hd10 ▸ P₁.ms/mt` to `P₁.ms/mt`
  have hK₁_rep' : ∀ (τ : unitInterval) (w : P₁.W) (ξ : FloerAlong (α₁ τ).includeData.1.raw),
      P₁.ms.rel w ξ →
      P₁.mt.rel (K₁ τ w) (fun y => deriv absSmooth (y 1) •
        ((g₁'.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem_α₁ τ⟩ y).symm.toContinuousLinearMap.comp
          (commForm (α₁ τ).includeData.1.raw id ξ y))) := by
    intro τ w ξ hξ
    have h1 : (hd10 ▸ P₁.ms : FloerSourceModel (α₁ 0).includeData.1 P₁.W).rel w ξ := by
      have h : ∀ (d : FloerOperatorDatum) (hd : m₁₀.stage.includeData.1 = d) (ξ' : FloerAlong d.raw),
          HEq ξ ξ' → (hd ▸ P₁.ms : FloerSourceModel d P₁.W).rel w ξ' := by rintro _ rfl _ hq; cases eq_of_heq hq; exact hξ
      exact h _ hd10 ξ HEq.rfl
    have h2 := hK₁_rep τ w ξ h1
    have h3 : ∀ (d : FloerOperatorDatum) (hd : m₁₀.stage.includeData.1 = d)
        (η : FloerForms m₁₀.stage.includeData.1.raw) (η' : FloerForms d.raw),
        HEq η η' → (hd ▸ P₁.mt : FloerTargetModel d P₁.Y).rel (K₁ τ w) η' → P₁.mt.rel (K₁ τ w) η := by
      rintro _ rfl _ _ hq hr; cases eq_of_heq hq; exact hr
    exact h3 _ hd10 _ _ HEq.rfl h2
  have hK₂_rep' : ∀ (τ : unitInterval) (w : P₂.W) (ξ : FloerAlong (α₂ τ).includeData.1.raw),
      P₂.ms.rel w ξ →
      P₂.mt.rel (K₂ τ w) (fun y => deriv absSmooth (y 1) •
        ((g₂'.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem_α₂ τ⟩ y).symm.toContinuousLinearMap.comp
          (commForm (α₂ τ).includeData.1.raw id ξ y))) := by
    intro τ w ξ hξ
    have h1 : (hd20 ▸ P₂.ms : FloerSourceModel (α₂ 0).includeData.1 P₂.W).rel w ξ := by
      have h : ∀ (d : FloerOperatorDatum) (hd : m₂₀.stage.includeData.1 = d) (ξ' : FloerAlong d.raw),
          HEq ξ ξ' → (hd ▸ P₂.ms : FloerSourceModel d P₂.W).rel w ξ' := by rintro _ rfl _ hq; cases eq_of_heq hq; exact hξ
      exact h _ hd20 ξ HEq.rfl
    have h2 := hK₂_rep τ w ξ h1
    have h3 : ∀ (d : FloerOperatorDatum) (hd : m₂₀.stage.includeData.1 = d)
        (η : FloerForms m₂₀.stage.includeData.1.raw) (η' : FloerForms d.raw),
        HEq η η' → (hd ▸ P₂.mt : FloerTargetModel d P₂.Y).rel (K₂ τ w) η' → P₂.mt.rel (K₂ τ w) η := by
      rintro _ rfl _ _ hq hr; cases eq_of_heq hq; exact hr
    exact h3 _ hd20 _ _ HEq.rfl h2
  -- Build the glued `FloerTransport` `t₃*` and `FloerGluingKernelFamily`
  obtain ⟨t₃s, ⟨KFam⟩⟩ := build_twoPiece_kernelFamily α₁ α₂ hα₁ hα₂ hm_α hmap_α₁ hmap_α₂
    hR₁_le hR₂_le
    (by rw [hα₁_0]; exact hp₁₀) (by rw [hα₁_0]; exact hm₁₀)
    (by rw [hα₁_1]; exact hp₁t) (by rw [hα₁_1]; exact hm₁t)
    (by rw [hα₂_0]; exact hp₂₀) (by rw [hα₂_0]; exact hm₂₀)
    (by rw [hα₂_1]; exact hp₂t) (by rw [hα₂_1]; exact hm₂t)
    hSm₁_m hSm₂_m (C₁₁ := C₁t) (C₂₁ := C₂t) rfl rfl hC1_supp hC2_supp P₁ P₂ hmem_α₁ hmem_α₂ g₁' g₂' t₁s t₂s
    eW₁s_t eY₁s_t eW₂s_t eY₂s_t eW₁' eY₁' eW₂' eY₂' hP1_ms_g1 hP1_mt_g1 hP2_ms_g2 hP2_mt_g2
    ht1s_e0_eq ht1s_x0_eq ht2s_e0_eq ht2s_x0_eq ht1s_e1_ref ht2s_e1_ref ht₁s_x1 ht₂s_x1
    (fun a => by change exit₁' (exit₁'.symm (eY₁' (P₁.L a))) = _; exact exit₁'.apply_symm_apply _)
    (fun a => by change exit₂' (exit₂'.symm (eY₂' (P₂.L a))) = _; exact exit₂'.apply_symm_apply _)
    D₁_p D₂_p hD₁_t_eq hD₂_t_eq hD₁_weak hD₂_weak K₁ K₂ hK₁_rep' hK₂_rep'
    hCK₁_nn hCK₂_nn hCK₁_bd hCK₂_bd hCan₁ hCan₂ hD_close
    hM_met1 hM_met₁ hM_met₂ hCI_nn hCI_bd vK₁ vK₂
    (fun τ z₁ => (hvK₁_props τ).1 z₁) (fun τ z₂ => (hvK₂_props τ).1 z₂)
    (fun τ u hu => (hvK₁_props τ).2.2 u hu) (fun τ u hu => (hvK₂_props τ).2.2 u hu)
    (fun τ => (hvK₁_props τ).2.1) (fun τ => (hvK₂_props τ).2.1)
    hc₀ hL2_low hε_sq hL_2R hL₁ hL₂ hL_M (hL_comm L hL_cm) (hL_def L hL_app)
    d₀ S₀ κ₀ hd₀ hL2₀ hS₀ hκ₀ d₁ S₁ κ₁ hd₁ hL2₁ hS₁ hκ₁
  -- 4. Apply `DetFamily.proved` and `PathIndependence.proved`!
  have hnat := @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily.proved
    h T p q r k δ m₁₀ m₁t m₂₀ m₂t d₀ S₀ κ₀ d₁ S₁ κ₁ t₁s t₂s t₃s KFam Φ₀ Φ₁ hΦ₀ hΦ₁ x₁ x₂
  have ht1_eq := @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.proved
    h T p q k δ m₁₀ m₁t t₁ t₁s
  have ht2_eq := @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.proved
    h T q r k δ m₂₀ m₂t t₂ t₂s
  have ht3_eq := @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.proved
    h T p r k δ d₀.glued d₁.glued t₃ t₃s
  rw [ht1_eq, ht2_eq, ht3_eq]
  exact hnat


/-- Target proof of `FloerPathKersFixedWeightLocal` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_LOCAL`). -/
theorem proved : FloerPathKersFixedWeightLocal := by
  intro hPreglue _hLinear _hRinv h T p q r k δ R₁ R₂ γ₁ γ₂ hγ₁ hγ₂ hmap₁ hmap₂ hm hSm₁ hSm₂ A_q t₀
  -- 1. Build canonical basepoint modelled data, compact stabilizations, adapted pieces, and
  -- geometric trivializations `(g₁, g₂)` at `t₀`
  obtain ⟨m₁₀_ref, hp₁₀_ref, hm₁₀_ref⟩ := exists_modelledDatum (γ₁ t₀)
  obtain ⟨m₂₀_ref, hp₂₀_ref, hm₂₀_ref⟩ := exists_modelledDatum (γ₂ t₀)
  obtain ⟨C₁₀_ref⟩ := hPreglue.2 m₁₀_ref
  obtain ⟨C₂₀_ref⟩ := hPreglue.2 m₂₀_ref
  obtain ⟨R_C1, hRC1⟩ := exists_stab_supp_radius C₁₀_ref
  obtain ⟨R_C2, hRC2⟩ := exists_stab_supp_radius C₂₀_ref
  obtain ⟨hSm1_cd, S₁, hS₁⟩ := hSm₁
  obtain ⟨hSm2_cd, S₂, hS₂⟩ := hSm₂
  let R₀ : ℕ := max (max (max R₁ R₂) (max m₁₀_ref.R m₂₀_ref.R))
    (max (max R_C1 R_C2) (max (Nat.ceil (max S₁ 0)) (Nat.ceil (max S₂ 0))))
  have hR₁_le : R₁ ≤ R₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hR₂_le : R₂ ≤ R₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hm1R_le : m₁₀_ref.R ≤ R₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hm2R_le : m₂₀_ref.R ≤ R₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hSm₁_R₀ : IsSmoothEndConstantAt m₁₀_ref R₀ := by
    have hmap_eq : m₁₀_ref.stage.map = (γ₁ 0).map := hm₁₀_ref.trans (hmap₁ t₀)
    refine ⟨by rw [hmap_eq]; exact hSm1_cd, fun y hy => ?_⟩
    rw [hmap_eq]
    have hS1_le : S₁ ≤ (R₀ : ℝ) := by
      have h1 : S₁ ≤ (Nat.ceil (max S₁ 0) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h2 : Nat.ceil (max S₁ 0) ≤ R₀ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      exact h1.trans (Nat.cast_le.mpr h2)
    exact hS₁ y (hS1_le.trans hy)
  have hSm₂_R₀ : IsSmoothEndConstantAt m₂₀_ref R₀ := by
    have hmap_eq : m₂₀_ref.stage.map = (γ₂ 0).map := hm₂₀_ref.trans (hmap₂ t₀)
    refine ⟨by rw [hmap_eq]; exact hSm2_cd, fun y hy => ?_⟩
    rw [hmap_eq]
    have hS2_le : S₂ ≤ (R₀ : ℝ) := by
      have h1 : S₂ ≤ (Nat.ceil (max S₂ 0) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h2 : Nat.ceil (max S₂ 0) ≤ R₀ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      exact h1.trans (Nat.cast_le.mpr h2)
    exact hS₂ y (hS2_le.trans hy)
  have hC1_supp_ref : ∀ a : Aux C₁₀_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₁₀_ref.tgt.rel (C₁₀_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0 := fun a => by
    obtain ⟨η, hη, hsupp⟩ := hRC1 a
    have hle : (R_C1 : ℝ) ≤ (R₀ : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    exact ⟨η, hη, fun y hy => hsupp y (hle.trans hy)⟩
  have hC2_supp_ref : ∀ a : Aux C₂₀_ref.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₂₀_ref.tgt.rel (C₂₀_ref.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0 := fun a => by
    obtain ⟨η, hη, hsupp⟩ := hRC2 a
    have hle : (R_C2 : ℝ) ≤ (R₀ : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    exact ⟨η, hη, fun y hy => hsupp y (hle.trans hy)⟩
  let A_p : FloerTube p := m₁₀_ref.src.choice.tube true
  let A_r : FloerTube r := m₂₀_ref.src.choice.tube false
  let P₁_ref := mkAdaptedPiece m₁₀_ref C₁₀_ref R₀ hm1R_le hSm₁_R₀ A_p A_q
  let P₂_ref := mkAdaptedPiece m₂₀_ref C₂₀_ref R₀ hm2R_le hSm₂_R₀ A_q A_r
  -- Geometric trivializations `(g₁, g₂)` centered at `(γ₁ t₀, γ₂ t₀)`
  have hd1_ref : m₁₀_ref.stage.includeData.1 = (γ₁ t₀).includeData.1 :=
    basic_includeData_eq hp₁₀_ref hm₁₀_ref
  have hd2_ref : m₂₀_ref.stage.includeData.1 = (γ₂ t₀).includeData.1 :=
    basic_includeData_eq hp₂₀_ref hm₂₀_ref
  let c₁_0 : FloerNormChoice (γ₁ t₀).includeData.1.raw := (congrArg FloerOperatorDatum.raw hd1_ref) ▸ P₁_ref.c
  let c₂_0 : FloerNormChoice (γ₂ t₀).includeData.1.raw := (congrArg FloerOperatorDatum.raw hd2_ref) ▸ P₂_ref.c
  obtain ⟨P₁_tr, hU₁_open, h0U₁, g₁, _, _, _⟩ := exists_geomTriv_on_domain (γ₁ t₀).includeData c₁_0
  obtain ⟨P₂_tr, hU₂_open, h0U₂, g₂, _, _, _⟩ := exists_geomTriv_on_domain (γ₂ t₀).includeData c₂_0
  let U₁ := floerTrivializationDomain (γ₁ t₀).includeData P₁_tr c₁_0
  let U₂ := floerTrivializationDomain (γ₂ t₀).includeData P₂_tr c₂_0
  -- Compare `P₁_ref.W / Y` with `g₁.W / Y` and `P₂_ref.W / Y` with `g₂.W / Y`
  obtain ⟨eW₁, heW₁, _⟩ := FloerModels.proved.2.2.1 (γ₁ t₀).includeData.1 P₁_ref.W g₁.W
    (hd1_ref ▸ P₁_ref.ms) g₁.toTrivialization.srcRef
  obtain ⟨eY₁, heY₁, _⟩ := FloerModels.proved.2.2.2 (γ₁ t₀).includeData.1 P₁_ref.Y g₁.Y
    (hd1_ref ▸ P₁_ref.mt) g₁.toTrivialization.tgtRef
  obtain ⟨eW₂, heW₂, _⟩ := FloerModels.proved.2.2.1 (γ₂ t₀).includeData.1 P₂_ref.W g₂.W
    (hd2_ref ▸ P₂_ref.ms) g₂.toTrivialization.srcRef
  obtain ⟨eY₂, heY₂, _⟩ := FloerModels.proved.2.2.2 (γ₂ t₀).includeData.1 P₂_ref.Y g₂.Y
    (hd2_ref ▸ P₂_ref.mt) g₂.toTrivialization.tgtRef
  -- Choose fiberwise linearizations on `U₁, U₂` and pull them back to `P₁_ref.W →L[ℝ] P₁_ref.Y`
  have hD1_ex : ∀ x : U₁, ∃ D : g₁.toTrivialization.Ws x →L[ℝ] g₁.toTrivialization.Ys x,
      IsFloerLinearizationOn (g₁.toTrivialization.srcModel x) (g₁.toTrivialization.tgtModel x) D := fun x => by
    obtain ⟨_, _, D, hD, _⟩ := FloerDerivative.proved.2.1 x.1.1 _ _
      (g₁.toTrivialization.srcModel x) (g₁.toTrivialization.tgtModel x)
    exact ⟨D, hD⟩
  let D1_fib : ∀ x : U₁, g₁.toTrivialization.Ws x →L[ℝ] g₁.toTrivialization.Ys x :=
    fun x => Classical.choose (hD1_ex x)
  have hD1_mod : ∀ x : U₁, IsFloerLinearizationOn (g₁.toTrivialization.srcModel x)
      (g₁.toTrivialization.tgtModel x) (D1_fib x) := fun x => Classical.choose_spec (hD1_ex x)
  have hD2_ex : ∀ x : U₂, ∃ D : g₂.toTrivialization.Ws x →L[ℝ] g₂.toTrivialization.Ys x,
      IsFloerLinearizationOn (g₂.toTrivialization.srcModel x) (g₂.toTrivialization.tgtModel x) D := fun x => by
    obtain ⟨_, _, D, hD, _⟩ := FloerDerivative.proved.2.1 x.1.1 _ _
      (g₂.toTrivialization.srcModel x) (g₂.toTrivialization.tgtModel x)
    exact ⟨D, hD⟩
  let D2_fib : ∀ x : U₂, g₂.toTrivialization.Ws x →L[ℝ] g₂.toTrivialization.Ys x :=
    fun x => Classical.choose (hD2_ex x)
  have hD2_mod : ∀ x : U₂, IsFloerLinearizationOn (g₂.toTrivialization.srcModel x)
      (g₂.toTrivialization.tgtModel x) (D2_fib x) := fun x => Classical.choose_spec (hD2_ex x)
  let D1_u : U₁ → (P₁_ref.W →L[ℝ] P₁_ref.Y) := fun x =>
    eY₁.symm.toContinuousLinearMap.comp ((g₁.toTrivialization.pull D1_fib x).comp eW₁.toContinuousLinearMap)
  let D2_u : U₂ → (P₂_ref.W →L[ℝ] P₂_ref.Y) := fun x =>
    eY₂.symm.toContinuousLinearMap.comp ((g₂.toTrivialization.pull D2_fib x).comp eW₂.toContinuousLinearMap)
  have hD1_u_0 : D1_u ⟨(γ₁ t₀).includeData, h0U₁⟩ = P₁_ref.op := by
    let x0 : U₁ := ⟨(γ₁ t₀).includeData, h0U₁⟩
    have hmod_ref : IsFloerLinearizationOn (hd1_ref ▸ P₁_ref.ms) (hd1_ref ▸ P₁_ref.mt) P₁_ref.op := by
      have h : ∀ (d : FloerOperatorDatum) (hd : m₁₀_ref.stage.includeData.1 = d),
          IsFloerLinearizationOn (hd ▸ P₁_ref.ms : FloerSourceModel d P₁_ref.W)
            (hd ▸ P₁_ref.mt : FloerTargetModel d P₁_ref.Y) P₁_ref.op := by
        rintro _ rfl; exact P₁_ref.models
      exact h _ hd1_ref
    have hσs0 : ∀ y, g₁.toTrivialization.srcTransport x0 y = ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₁ h0U₁ rfl y
    have hσt0 : ∀ y, g₁.toTrivialization.tgtTransport x0 y = ContinuousLinearEquiv.refl ℝ T.E := by
      intro y; ext v
      rw [tgtTransport_apply_of_same_map g₁ h0U₁ rfl y v]; unfold halfComplexDiff
      let J0 : T.E →L[ℝ] T.E := ((γ₁ t₀).path.J (y 1)).endo ((γ₁ t₀).map.outward true y)
      let v' : T.E := v
      have hsq : J0 (J0 v') = -v' := ((γ₁ t₀).path.J (y 1)).sq ((γ₁ t₀).map.outward true y) v'
      change (1 / 2 : ℝ) • (v' - J0 (J0 v')) = v'
      rw [hsq, sub_neg_eq_add, smul_add, ← add_smul]; norm_num
    have hcompW : (hd1_ref ▸ P₁_ref.ms).Compares (g₁.toTrivialization.srcModel x0)
        (eW₁.trans (g₁.toTrivialization.srcIso x0)) := fun w ξ hw => by
      have h1 := g₁.toTrivialization.src_rep x0 (eW₁ w) ξ (heW₁ w ξ hw)
      have heq : floerTransportSection (g₁.toTrivialization.srcTransport x0) ξ = ξ := by
        funext y; simp only [floerTransportSection, hσs0 y]; rfl
      rwa [heq] at h1
    have hcompY : (hd1_ref ▸ P₁_ref.mt).Compares (g₁.toTrivialization.tgtModel x0)
        (eY₁.trans (g₁.toTrivialization.tgtIso x0)) := fun u η hη => by
      have h2 := g₁.toTrivialization.tgt_rep x0 (eY₁ u) η (heY₁ u η hη)
      have heq : floerTransportForm (g₁.toTrivialization.tgtTransport x0) η = η := by
        funext y; ext v; simp only [floerTransportForm, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, hσt0 y]; rfl
      rwa [heq] at h2
    ext w
    have hcomm := hmod_ref.commutes (hD1_mod x0) hcompW hcompY w
    dsimp only [ContinuousLinearEquiv.trans_apply] at hcomm
    change eY₁.symm ((g₁.toTrivialization.tgtIso x0).symm (D1_fib x0 (g₁.toTrivialization.srcIso x0 (eW₁ w)))) =
      P₁_ref.op w
    rw [← hcomm]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hD2_u_0 : D2_u ⟨(γ₂ t₀).includeData, h0U₂⟩ = P₂_ref.op := by
    let x0 : U₂ := ⟨(γ₂ t₀).includeData, h0U₂⟩
    have hmod_ref : IsFloerLinearizationOn (hd2_ref ▸ P₂_ref.ms) (hd2_ref ▸ P₂_ref.mt) P₂_ref.op := by
      have h : ∀ (d : FloerOperatorDatum) (hd : m₂₀_ref.stage.includeData.1 = d),
          IsFloerLinearizationOn (hd ▸ P₂_ref.ms : FloerSourceModel d P₂_ref.W)
            (hd ▸ P₂_ref.mt : FloerTargetModel d P₂_ref.Y) P₂_ref.op := by
        rintro _ rfl; exact P₂_ref.models
      exact h _ hd2_ref
    have hσs0 : ∀ y, g₂.toTrivialization.srcTransport x0 y = ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₂ h0U₂ rfl y
    have hσt0 : ∀ y, g₂.toTrivialization.tgtTransport x0 y = ContinuousLinearEquiv.refl ℝ T.E := by
      intro y; ext v
      rw [tgtTransport_apply_of_same_map g₂ h0U₂ rfl y v]; unfold halfComplexDiff
      let J0 : T.E →L[ℝ] T.E := ((γ₂ t₀).path.J (y 1)).endo ((γ₂ t₀).map.outward true y)
      let v' : T.E := v
      have hsq : J0 (J0 v') = -v' := ((γ₂ t₀).path.J (y 1)).sq ((γ₂ t₀).map.outward true y) v'
      change (1 / 2 : ℝ) • (v' - J0 (J0 v')) = v'
      rw [hsq, sub_neg_eq_add, smul_add, ← add_smul]; norm_num
    have hcompW : (hd2_ref ▸ P₂_ref.ms).Compares (g₂.toTrivialization.srcModel x0)
        (eW₂.trans (g₂.toTrivialization.srcIso x0)) := fun w ξ hw => by
      have h1 := g₂.toTrivialization.src_rep x0 (eW₂ w) ξ (heW₂ w ξ hw)
      have heq : floerTransportSection (g₂.toTrivialization.srcTransport x0) ξ = ξ := by
        funext y; simp only [floerTransportSection, hσs0 y]; rfl
      rwa [heq] at h1
    have hcompY : (hd2_ref ▸ P₂_ref.mt).Compares (g₂.toTrivialization.tgtModel x0)
        (eY₂.trans (g₂.toTrivialization.tgtIso x0)) := fun u η hη => by
      have h2 := g₂.toTrivialization.tgt_rep x0 (eY₂ u) η (heY₂ u η hη)
      have heq : floerTransportForm (g₂.toTrivialization.tgtTransport x0) η = η := by
        funext y; ext v; simp only [floerTransportForm, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, hσt0 y]; rfl
      rwa [heq] at h2
    ext w
    have hcomm := hmod_ref.commutes (hD2_mod x0) hcompW hcompY w
    dsimp only [ContinuousLinearEquiv.trans_apply] at hcomm
    change eY₂.symm ((g₂.toTrivialization.tgtIso x0).symm (D2_fib x0 (g₂.toTrivialization.srcIso x0 (eW₂ w)))) =
      P₂_ref.op w
    rw [← hcomm]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  -- 2. Choose an open convex ball `U = Metric.ball t₀ ρ` on which `(γᵢ s).includeData ∈ Uᵢ` and
  -- `C_PZ k δ * ‖Dᵢ_u ... - Pᵢ_ref.op‖ * ‖Pᵢ_ref.Q‖ ≤ 1 / 4` (which implies `CanCorrect`)
  have hU_open_ex : ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ Metric.ball t₀ ρ,
      ∃ (hs1 : (γ₁ s).includeData ∈ U₁) (hs2 : (γ₂ s).includeData ∈ U₂),
        C_PZ k δ * ‖D1_u ⟨(γ₁ s).includeData, hs1⟩ - P₁_ref.op‖ * ‖P₁_ref.Q‖ ≤ 1 / 4 ∧
        C_PZ k δ * ‖D2_u ⟨(γ₂ s).includeData, hs2⟩ - P₂_ref.op‖ * ‖P₂_ref.Q‖ ≤ 1 / 4 := by
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    letI : TopologicalSpace (FloerParameterFiber T q r k δ) := FloerOperatorTopology T q r k δ
    letI : TopologicalSpace (FloerStage T p q k δ R₁) := FloerStage.standard T p q k δ R₁
    letI : TopologicalSpace (FloerStage T q r k δ R₂) := FloerStage.standard T q r k δ R₂
    have hV1_open : IsOpen ((fun s => (γ₁ s).includeData) ⁻¹' U₁) :=
      hU₁_open.preimage ((FloerStage.continuous_includeData (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R₁)).comp hγ₁)
    have hV2_open : IsOpen ((fun s => (γ₂ s).includeData) ⁻¹' U₂) :=
      hU₂_open.preimage ((FloerStage.continuous_includeData (T := T) (p := q) (q := r) (k := k) (δ := δ) (R := R₂)).comp hγ₂)
    have hD1_u_cont : Continuous D1_u :=
      continuous_const.clm_comp ((FloerLinearization.Continuity.Operator.proved T p q k δ
        (γ₁ t₀).includeData U₁ hU₁_open h0U₁ g₁ D1_fib hD1_mod).clm_comp continuous_const)
    have hD2_u_cont : Continuous D2_u :=
      continuous_const.clm_comp ((FloerLinearization.Continuity.Operator.proved T q r k δ
        (γ₂ t₀).includeData U₂ hU₂_open h0U₂ g₂ D2_fib hD2_mod).clm_comp continuous_const)
    let r₁ : ℝ := 1 / (4 * C_PZ k δ * (‖P₁_ref.Q‖ + 1))
    let r₂ : ℝ := 1 / (4 * C_PZ k δ * (‖P₂_ref.Q‖ + 1))
    have hr₁_pos : 0 < r₁ := by have := C_PZ_pos k δ; positivity
    have hr₂_pos : 0 < r₂ := by have := C_PZ_pos k δ; positivity
    have hS1_open : IsOpen {x : U₁ | ‖D1_u x - P₁_ref.op‖ < r₁} :=
      isOpen_lt (hD1_u_cont.sub continuous_const).norm continuous_const
    have hS2_open : IsOpen {x : U₂ | ‖D2_u x - P₂_ref.op‖ < r₂} :=
      isOpen_lt (hD2_u_cont.sub continuous_const).norm continuous_const
    have hW1_open : IsOpen {s : unitInterval | ∃ hs : (γ₁ s).includeData ∈ U₁,
        ‖D1_u ⟨(γ₁ s).includeData, hs⟩ - P₁_ref.op‖ < r₁} := by
      obtain ⟨W₁, hW₁o, hW₁eq⟩ := isOpen_induced_iff.mp hS1_open
      have hset : {s : unitInterval | ∃ hs : (γ₁ s).includeData ∈ U₁,
          ‖D1_u ⟨(γ₁ s).includeData, hs⟩ - P₁_ref.op‖ < r₁} =
          ((fun s => (γ₁ s).includeData) ⁻¹' (U₁ ∩ W₁)) := by
        ext s; constructor
        · rintro ⟨hs, hlt⟩
          have hmem : (⟨(γ₁ s).includeData, hs⟩ : U₁) ∈ Subtype.val ⁻¹' W₁ := by
            rw [hW₁eq]; exact hlt
          exact ⟨hs, hmem⟩
        · rintro ⟨hs, hw⟩
          refine ⟨hs, ?_⟩
          have : (⟨(γ₁ s).includeData, hs⟩ : U₁) ∈ Subtype.val ⁻¹' W₁ := hw
          rwa [hW₁eq] at this
      rw [hset]
      exact (hU₁_open.inter hW₁o).preimage ((FloerStage.continuous_includeData (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R₁)).comp hγ₁)
    have hW2_open : IsOpen {s : unitInterval | ∃ hs : (γ₂ s).includeData ∈ U₂,
        ‖D2_u ⟨(γ₂ s).includeData, hs⟩ - P₂_ref.op‖ < r₂} := by
      obtain ⟨W₂, hW₂o, hW₂eq⟩ := isOpen_induced_iff.mp hS2_open
      have hset : {s : unitInterval | ∃ hs : (γ₂ s).includeData ∈ U₂,
          ‖D2_u ⟨(γ₂ s).includeData, hs⟩ - P₂_ref.op‖ < r₂} =
          ((fun s => (γ₂ s).includeData) ⁻¹' (U₂ ∩ W₂)) := by
        ext s; constructor
        · rintro ⟨hs, hlt⟩
          have hmem : (⟨(γ₂ s).includeData, hs⟩ : U₂) ∈ Subtype.val ⁻¹' W₂ := by
            rw [hW₂eq]; exact hlt
          exact ⟨hs, hmem⟩
        · rintro ⟨hs, hw⟩
          refine ⟨hs, ?_⟩
          have : (⟨(γ₂ s).includeData, hs⟩ : U₂) ∈ Subtype.val ⁻¹' W₂ := hw
          rwa [hW₂eq] at this
      rw [hset]
      exact (hU₂_open.inter hW₂o).preimage ((FloerStage.continuous_includeData (T := T) (p := q) (q := r) (k := k) (δ := δ) (R := R₂)).comp hγ₂)
    have h0_mem : t₀ ∈ {s : unitInterval | ∃ hs : (γ₁ s).includeData ∈ U₁,
        ‖D1_u ⟨(γ₁ s).includeData, hs⟩ - P₁_ref.op‖ < r₁} ∩
      {s : unitInterval | ∃ hs : (γ₂ s).includeData ∈ U₂,
        ‖D2_u ⟨(γ₂ s).includeData, hs⟩ - P₂_ref.op‖ < r₂} :=
      ⟨⟨h0U₁, by rw [hD1_u_0, sub_self, norm_zero]; exact hr₁_pos⟩,
       ⟨h0U₂, by rw [hD2_u_0, sub_self, norm_zero]; exact hr₂_pos⟩⟩
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp (hW1_open.inter hW2_open) t₀ h0_mem
    refine ⟨ρ, hρ_pos, fun s hs => ?_⟩
    obtain ⟨⟨hs1, hlt1⟩, ⟨hs2, hlt2⟩⟩ := hball hs
    refine ⟨hs1, hs2, ?_, ?_⟩
    · have hCPZ := C_PZ_pos k δ
      have hQ1 : ‖P₁_ref.Q‖ ≤ ‖P₁_ref.Q‖ + 1 := by linarith
      have h1 : C_PZ k δ * ‖D1_u ⟨(γ₁ s).includeData, hs1⟩ - P₁_ref.op‖ * ‖P₁_ref.Q‖ ≤
          C_PZ k δ * r₁ * (‖P₁_ref.Q‖ + 1) := by
        have hlt1' := hlt1.le
        have := mul_le_mul_of_nonneg_left hlt1' hCPZ.le
        exact mul_le_mul this hQ1 (norm_nonneg _) (by positivity)
      have heq : C_PZ k δ * r₁ * (‖P₁_ref.Q‖ + 1) = 1 / 4 := by
        dsimp only [r₁]; field_simp [hCPZ.ne', (show ‖P₁_ref.Q‖ + 1 ≠ 0 by positivity)]; ring
      linarith
    · have hCPZ := C_PZ_pos k δ
      have hQ2 : ‖P₂_ref.Q‖ ≤ ‖P₂_ref.Q‖ + 1 := by linarith
      have h2 : C_PZ k δ * ‖D2_u ⟨(γ₂ s).includeData, hs2⟩ - P₂_ref.op‖ * ‖P₂_ref.Q‖ ≤
          C_PZ k δ * r₂ * (‖P₂_ref.Q‖ + 1) := by
        have hlt2' := hlt2.le
        have := mul_le_mul_of_nonneg_left hlt2' hCPZ.le
        exact mul_le_mul this hQ2 (norm_nonneg _) (by positivity)
      have heq : C_PZ k δ * r₂ * (‖P₂_ref.Q‖ + 1) = 1 / 4 := by
        dsimp only [r₂]; field_simp [hCPZ.ne', (show ‖P₂_ref.Q‖ + 1 ≠ 0 by positivity)]; ring
      linarith
  obtain ⟨ρ, hρ_pos, hball_prop⟩ := hU_open_ex
  -- 3. Return the open neighborhood `Metric.ball t₀ ρ`
  refine ⟨Metric.ball t₀ ρ, isOpen_ball, mem_ball_self hρ_pos, ?_⟩
  intro t ht m₁₀ m₁t m₂₀ m₂t hp₁₀ hm₁₀ hp₁t hm₁t hp₂₀ hm₂₀ hp₂t hm₂t
  exact proved_at_target h γ₁ γ₂ hγ₁ hγ₂ hmap₁ hmap₂ hm t₀ hR₁_le hR₂_le
    hp₁₀_ref hm₁₀_ref hp₂₀_ref hm₂₀_ref hSm₁_R₀ hSm₂_R₀ hC1_supp_ref hC2_supp_ref
    P₁_ref P₂_ref hU₁_open hU₂_open g₁ g₂ hd1_ref hd2_ref eW₁ heW₁ eY₁ heY₁ eW₂ heW₂ eY₂ heY₂
    D1_fib hD1_mod D2_fib hD2_mod hball_prop t ht m₁₀ m₁t m₂₀ m₂t
    hp₁₀ hm₁₀ hp₁t hm₁t hp₂₀ hm₂₀ hp₂t hm₂t

end MainTheorem

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
