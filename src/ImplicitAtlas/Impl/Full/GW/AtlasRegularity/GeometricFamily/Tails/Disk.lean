import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Limit
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.PDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Interior
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Jets
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Linear.Basic

/-!
# The compact disks

Along a sequence of solutions tending to the centre, the logarithmic field against the preglued
map is small in the compact disk norms.  On each disk the actual map satisfies the perturbed
Cauchy–Riemann equation in a fibre coordinate and a target chart, so interior estimates give
uniform jet bounds; together with uniform convergence this forces all jets of the field to zero.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.LinearAux
  (D D_nil D_cons contDiffOn_D norm_D_ofFn_le)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance diskManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance diskFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

local instance diskTotal (g k : ℕ) (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := Q.geom.total

theorem JetNull.congr' {ι E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι} {f f' : ι → E → V} {s : Set E}
    (hs : IsOpen s) (h : JetNull l f s) (he : ∀ᶠ i in l, EqOn (f i) (f' i) s) :
    JetNull l f' s := by
  intro m ε hε
  filter_upwards [h m ε hε, he] with i hi hei w hw
  have e : iteratedFDeriv ℝ m (f' i) w = iteratedFDeriv ℝ m (f i) w := by
    rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hs hw,
      ← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hs hw]
    exact iteratedFDerivWithin_congr (fun y hy => (hei hy).symm) hw m
  rw [e]
  exact hi w hw

/-! ### From small jets to the compact norm -/

theorem compactSq_small {ι : Type} [Fintype ι] (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ f : PlaneCoord → ι → ℝ, ContDiffOn ℝ ∞ f (disk 2) →
      (∀ m ≤ k, ∀ y ∈ disk 1, ‖iteratedFDeriv ℝ m f y‖ ≤ ε) → ∃ a ≤ η, CompactSq k f a := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (k+1 : ℝ) * (2^k * Fintype.card ι) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (volume (disk 1)).toReal := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; exact ENNReal.toReal_nonneg
  have hden : 0 < C * v + 1 := by
    have := mul_nonneg hC0 hv0
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.sqrt (η / (C * v + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact Real.sqrt_pos.2 (div_pos hη hden)
  have hε2 : ε^2 = η / (C * v + 1) := by rw [hε]; exact Real.sq_sqrt (div_pos hη hden).le
  refine ⟨ε, hε0, fun f hf hb => ?_⟩
  have hsub : disk 1 ⊆ disk 2 := ball_subset_ball one_le_two
  have hword : ∀ w : List (Fin 2),
      chartWeakCovWord (disk 2) (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) w f (D w f) := by
    intro w
    induction w with
    | nil =>
      show f =ᵐ[volume.restrict (disk 2)] D [] f
      exact Filter.EventuallyEq.of_eq (by rw [D_nil])
    | cons d w ih =>
      refine ⟨D w f, ih, fun x i => fderiv ℝ (fun y => D w f y i) x (planeDir d), ?_, ?_⟩
      · intro i
        have h1 : ContDiffOn ℝ ∞ (D w f) (disk 2) := contDiffOn_D isOpen_ball hf w
        exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.chartWeakDeriv_of_contDiffOn
          isOpen_ball ((contDiffOn_pi.1 h1 i).of_le (by exact_mod_cast le_top)) d
      · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
        have hd : DifferentiableAt ℝ (D w f) x :=
          ((contDiffOn_D isOpen_ball hf w).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
            (by exact_mod_cast le_top)
        funext i
        have h2 : fderiv ℝ (fun y => D w f y i) x =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
              (fderiv ℝ (D w f) x) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp x
            hd.hasFDerivAt).fderiv
        simp [D_cons, h2, Matrix.zero_mulVec]
  have hfr : ∀ u : ι → ℝ, ‖u‖ ≤ ε → frameNormSq u ≤ Fintype.card ι * ε^2 := by
    intro u hu
    calc frameNormSq u = ∑ i, (u i)^2 := rfl
      _ ≤ ∑ _i : ι, ε^2 := Finset.sum_le_sum fun i _ => by
          have h := (norm_le_pi_norm u i).trans hu
          rw [Real.norm_eq_abs] at h
          exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      _ = Fintype.card ι * ε^2 := by simp
  have hjet : ∀ j, ContinuousOn (fun y => pieceJets 0 f (fun w => D w f) y j) (disk 2) := by
    intro j
    have hcf : ∀ u : PlaneCoord → ι → ℝ, ContinuousOn u (disk 2) →
        ContinuousOn (fun y => frameNormSq (u y)) (disk 2) := fun u hu =>
      continuousOn_finset_sum _ fun i _ => ((continuous_apply i).comp_continuousOn hu).pow 2
    cases j with
    | zero => exact (hcf _ (hf.continuousOn.sub continuousOn_const)).sqrt
    | succ j =>
      exact (continuousOn_finset_sum _ fun w _ =>
        hcf _ (contDiffOn_D isOpen_ball hf (List.ofFn w)).continuousOn).sqrt
  have hbound : ∀ y ∈ disk 1,
      (∑ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2) ≤ C * ε^2 := by
    intro y hy
    have hy2 := hsub hy
    have hj : ∀ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2 ≤
        2^k * Fintype.card ι * ε^2 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h2k : (1:ℝ) ≤ 2^k := one_le_pow₀ one_le_two
      have hc0 : (0:ℝ) ≤ Fintype.card ι * ε^2 := by positivity
      cases j with
      | zero =>
        show (Real.sqrt (frameNormSq (f y - 0)))^2 ≤ _
        have hnn : 0 ≤ frameNormSq (f y - 0) := Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [Real.sq_sqrt hnn, sub_zero]
        have h0 : ‖f y‖ ≤ ε := by
          have := hb 0 (Nat.zero_le _) y hy
          rwa [norm_iteratedFDeriv_zero] at this
        refine (hfr _ h0).trans ?_
        nlinarith [mul_nonneg (sub_nonneg.2 h2k) hc0]
      | succ j =>
        show (Real.sqrt (covTensorNormSq (fun w => D w f) (j+1) y))^2 ≤ _
        have hnn : 0 ≤ covTensorNormSq (fun w => D w f) (j+1) y :=
          Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [Real.sq_sqrt hnn]
        have h1 : covTensorNormSq (fun w => D w f) (j+1) y ≤
            2^(j+1) * (Fintype.card ι * ε^2) := by
          calc covTensorNormSq (fun w => D w f) (j+1) y
              = ∑ w : Fin (j+1) → Fin 2, frameNormSq (D (List.ofFn w) f y) := rfl
            _ ≤ ∑ _w : Fin (j+1) → Fin 2, (Fintype.card ι * ε^2 : ℝ) :=
              Finset.sum_le_sum fun w _ => hfr _
                ((norm_D_ofFn_le isOpen_ball hf w hy2).trans (hb _ hjk y hy))
            _ = 2^(j+1) * (Fintype.card ι * ε^2) := by simp
        refine h1.trans ?_
        have hpow : (2:ℝ)^(j+1) ≤ 2^k := pow_le_pow_right₀ one_le_two hjk
        calc (2:ℝ)^(j+1) * (Fintype.card ι * ε^2) ≤ 2^k * (Fintype.card ι * ε^2) :=
              mul_le_mul_of_nonneg_right hpow hc0
          _ = 2^k * Fintype.card ι * ε^2 := by ring
    calc (∑ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2)
        ≤ ∑ _j ∈ Finset.range (k+1), (2^k * Fintype.card ι * ε^2 : ℝ) := Finset.sum_le_sum hj
      _ = C * ε^2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hC]
          push_cast
          ring
  have hFc : ContinuousOn
      (fun y => ∑ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2) (disk 2) :=
    continuousOn_finset_sum _ fun j _ => (hjet j).pow 2
  have hFi : IntegrableOn
      (fun y => ∑ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2)
      (disk 1) volume := by
    have h1 := hFc.mono (closedBall_subset_ball (x := (0 : PlaneCoord)) one_lt_two)
    exact (h1.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hfin : volume (disk 1) < ⊤ := measure_ball_lt_top
  have hint : ∫ y in disk 1,
      (∑ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2) ≤ η := by
    have h1 : ∫ y in disk 1,
        (∑ j ∈ Finset.range (k+1), (pieceJets 0 f (fun w => D w f) y j)^2) ≤
        ∫ _y in disk 1, C * ε^2 :=
      setIntegral_mono_on hFi (integrableOn_const.2 (Or.inr hfin)) measurableSet_ball hbound
    rw [setIntegral_const, smul_eq_mul, ← hv, hε2] at h1
    refine h1.trans ?_
    rw [← mul_assoc, mul_comm v C, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  refine ⟨_, hint, hf.continuousOn, fun w => D w f, fun w _ => hword w, ?_, ?_⟩
  · show Integrable (fun y => (∑ j ∈ Finset.range (k+1),
      (pieceJets 0 f (fun w => D w f) y j)^2) * Real.exp (2 * 0 * (0:ℝ)))
      (volume.restrict (disk 1))
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact hFi
  · show _ = 0 + ∫ y in disk 1, (∑ j ∈ Finset.range (k+1),
      (pieceJets 0 f (fun w => D w f) y j)^2) * Real.exp (2 * 0 * (0:ℝ))
    simp only [mul_zero, Real.exp_zero, mul_one, zero_add]

section

variable {I : Context} {g : G I}

/-! ### The logarithmic field -/

/-- The logarithmic field of the `i`-th solution against the preglued map. -/
def sfield (σ : Seq g) (i : ℕ) : g.Field (σ.p i) := fun q =>
  g.tube.log (g.u (σ.p i) q) (σ.map i q)

theorem tube_open (T : Tube I) (hT : T.Good) : IsOpen T.target := by
  obtain ⟨-, h, -⟩ := hT
  exact h

theorem tube_log_smooth (T : Tube I) (hT : T.Good) :
    ContMDiffOn (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun z : I.X × I.X => (⟨z.1, T.log z.1 z.2⟩ : I.TX)) T.target := by
  obtain ⟨-, -, -, h, -⟩ := hT
  exact h

theorem tendsto_map_val (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center)) {K : Type} (U : Ultrafilter K) {n : K → ℕ}
    (hn : Tendsto n U atTop) (x : ∀ k, g.D.C (σ.p (n k))) (q0 : g.D.C 0)
    (hx : Tendsto (fun k => (x k).val) U (𝓝 q0.val)) :
    Tendsto (fun k => σ.map (n k) (x k)) U (𝓝 (g.u 0 q0)) := by
  haveI := I.M.hausdorff
  obtain ⟨hp, hm⟩ := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.tendsto_map
    (I := g.D.S.input) U (fun k => σ.tuple (n k)) g.D.S.center (center_continuous hg)
    (hconv.comp hn) x hx
  have heq : g.D.S.center.map ⟨q0.val, hp⟩ = g.u 0 q0 :=
    (hg.2.2.2.2.1.1 ⟨q0.val, hp⟩ q0 rfl).symm
  rwa [heq] at hm

theorem contDiffOn_coreField (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) :
    ∀ᶠ i in atTop, ∀ l, ContDiffOn ℝ ∞ (g.coreField (σ.p i) (sfield σ i) l) (disk 2) := by
  haveI := I.M.hausdorff
  have hT := hg.2.2.2.1
  obtain ⟨O, hOdef⟩ : ∃ O : Set (I.X × I.X),
      O = (⋃ x : I.X, (chartAt I.V x).source ×ˢ (chartAt I.V x).source) ∩ g.tube.target :=
    ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hOdef]
    exact (isOpen_iUnion fun x => (chartAt I.V x).open_source.prod
      (chartAt I.V x).open_source).inter (tube_open g.tube hT)
  have hOd : ∀ x, (x, x) ∈ O := fun x => by
    rw [hOdef]
    exact ⟨mem_iUnion.2 ⟨x, mem_chart_source I.V x, mem_chart_source I.V x⟩,
      (tube_zero g.tube hT x).2.1⟩
  filter_upwards [eventually_close hg σ hconv hOo hOd, hmod, σ.hΩ] with i hclose hm hp
  intro l z1 hz1
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨-, hs, -⟩ := hm
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun w => σ.map i ((g.D.norm (σ.p i)).ν w)) := hs
  have hpatch : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.patch (σ.p i) l) z1 :=
    (((hg.2.1.2 _ hp).2.2.2.1 l).1).contMDiffAt (isOpen_ball.mem_nhds hz1)
  have hcomp : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun z => σ.map i (g.c.pos (σ.p i) l z)) z1 := hs'.contMDiffAt.comp z1 hpatch
  have hmem := hclose (g.c.pos (σ.p i) l z1)
  rw [hOdef] at hmem
  obtain ⟨h1, h2⟩ := hmem
  obtain ⟨x, hx1, hx2⟩ := mem_iUnion.1 h1
  have hφ : chartAt I.V x ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas I.V x)
  have hfield := contDiffOn_field hφ g.tube.log (tube_open g.tube hT)
    (tube_log_smooth g.tube hT) (y0 := fun z => g.u 0 (g.c.pos 0 l z)) (s := disk 2)
    isOpen_ball (g.frame l) (hg.2.2.2.2.1.2.1 l)
  have h3 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (chartAt I.V x)
      (σ.map i (g.c.pos (σ.p i) l z1)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt I.V x).open_source.mem_nhds hx2)
  have hξ : ContDiffAt ℝ ∞ (fun z => chartAt I.V x (σ.map i (g.c.pos (σ.p i) l z))) z1 :=
    contMDiffAt_iff_contDiffAt.1 (h3.comp z1 hcomp)
  have hy0 : g.u (σ.p i) (g.c.pos (σ.p i) l z1) = g.u 0 (g.c.pos 0 l z1) :=
    (hg.2.2.2.2.1.2.2 _ hp).2.1 l z1 hz1
  have hG : ContDiffAt ℝ ∞ (fun q : PlaneCoord × I.V =>
      g.frame l q.1 (g.tube.log (g.u 0 (g.c.pos 0 l q.1)) ((chartAt I.V x).symm q.2)))
      (z1, chartAt I.V x (σ.map i (g.c.pos (σ.p i) l z1))) := by
    refine hfield.2.2.contDiffAt (hfield.2.1.mem_nhds ⟨hz1, ?_, ?_, ?_⟩)
    · show g.u 0 (g.c.pos 0 l z1) ∈ (chartAt I.V x).source
      rw [← hy0]
      exact hx1
    · exact (chartAt I.V x).map_source hx2
    · show (g.u 0 (g.c.pos 0 l z1), (chartAt I.V x).symm (chartAt I.V x
        (σ.map i (g.c.pos (σ.p i) l z1)))) ∈ g.tube.target
      rw [(chartAt I.V x).left_inv hx2, ← hy0]
      exact h2
  refine (hG.comp z1 (contDiffAt_id.prod hξ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz1,
    hcomp.continuousAt.eventually ((chartAt I.V x).open_source.mem_nhds hx2)] with z hz hzs
  change g.frame l z (g.tube.log (g.u (σ.p i) (g.c.pos (σ.p i) l z))
      (σ.map i (g.c.pos (σ.p i) l z))) =
    g.frame l z (g.tube.log (g.u 0 (g.c.pos 0 l z))
      ((chartAt I.V x).symm (chartAt I.V x (σ.map i (g.c.pos (σ.p i) l z)))))
  rw [(hg.2.2.2.2.1.2.2 _ hp).2.1 l z hz, (chartAt I.V x).left_inv hzs]

/-! ### All jets of the field tend to zero -/

theorem jetNull_coreField (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (l : Fin g.c.m)
    {z0 : PlaneCoord} (hz0 : z0 ∈ closedBall (0 : PlaneCoord) 1) :
    ∃ r > (0:ℝ), JetNull atTop (fun i => g.coreField (σ.p i) (sfield σ i) l) (ball z0 r) := by
  classical
  haveI := I.M.hausdorff
  haveI := I.M.compact
  have hT := hg.2.2.2.1
  have hz2 : z0 ∈ disk 2 := closedBall_subset_ball one_lt_two hz0
  obtain ⟨q0, hq0⟩ : ∃ q0 : g.D.C 0, q0 = g.c.pos 0 l z0 := ⟨_, rfl⟩
  have hreg : q0.val ∈ g.D.reg := by
    rw [hq0]
    exact (((hg.2.1.2 0 (zero_mem_dom hg)).2.2.2.1 l).2 z0 hz2).1
  have hproj : g.D.S.P.F.proj q0.val = g.D.S.s := by
    have h2 : g.D.S.P.F.proj q0.val = g.D.base 0 := q0.2
    exact h2.trans (base_zero hg)
  obtain ⟨triv⟩ := exists_localFibreTriv g.D.S.P g.D.S.s q0.val hproj hreg
  obtain ⟨hxs, -⟩ := center_moduli hg
  have T : ∀ a, LocalFibreTriv g.D.S.P g.D.S.s (g.D.S.center.pts a).val := fun a =>
    Classical.choice (exists_localFibreTriv g.D.S.P g.D.S.s (g.D.S.center.pts a).val
      (g.D.S.center.pts a).2 (hxs a))
  have hQ : CurvePatchHolomorphic g.D.S.P := by
    obtain ⟨x, hx'⟩ := g.D.S.fromAtlas
    rw [hx']
    exact I.hol _ _ _ x
  obtain ⟨xc, hxc0⟩ : ∃ xc : I.X, xc = g.u 0 q0 := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V xc := ⟨_, rfl⟩
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X := by
    rw [hφdef]
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas I.V xc)
  have hxc : xc ∈ φ.source := by
    rw [hφdef]
    exact mem_chart_source I.V xc
  obtain ⟨N, cf, hN, heqn⟩ := exists_chart_equation hQ I.J g.D.S.lam triv T φ hφ
  have hbase : ∀ {p' : g.D.S.P.T} (T' : LocalFibreTriv g.D.S.P g.D.S.s p'),
      extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s g.D.S.s ∈ trivBaseDom T' := by
    intro p' T'
    refine ⟨mem_extChartAt_target (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))) _, ?_⟩
    rw [mem_preimage, (extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s).left_inv
      (mem_extChartAt_source (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))) g.D.S.s)]
    exact T'.b₀_mem
  let p0 : PertParam I.g (I.n + g.D.S.stab.ℓ) I.r (Module.finrank ℝ g.D.S.E) :=
    (extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s g.D.S.s,
      fun a => (T a).coord (g.D.S.center.pts a).val, cf g.D.S.center.param)
  have h0 : (p0, (0:ℂ), φ xc) ∈ pertDom triv T φ (Module.finrank ℝ g.D.S.E) :=
    ⟨⟨hbase triv, mem_ball_self triv.R_pos, φ.map_source hxc⟩,
      fun a => ⟨hbase (T a), (T a).W_T_coord _ (T a).p_mem⟩⟩
  obtain ⟨η, hη, hint⟩ := uniform_interior (J := chartJ I.J φ) (Q := φ.target) φ.open_target
    (chartJ_contDiffOn I.J φ hφ) (fun y hy v => chartJ_sq I.J φ hφ hy v)
    (isOpen_pertDom triv T φ _) hN (p0 := p0) (x0 := (0 : ℂ)) h0 (φ.map_source hxc)
  obtain ⟨O, hOdef⟩ : ∃ O : Set I.X, O = φ.source ∩ φ ⁻¹' ball (φ xc) η := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hOdef]
    exact φ.isOpen_inter_preimage isOpen_ball
  have hxcO : xc ∈ O := by
    rw [hOdef]
    exact ⟨hxc, mem_ball_self hη⟩
  have hbaseT : Tendsto (fun i => g.D.base (σ.p i)) atTop (𝓝 g.D.S.s) :=
    ((AN.GWTuple.continuous_base g.D.S.input).tendsto g.D.S.center).comp hconv
  have hclaim : ∀ᶠ k : ℕ × ℂ in atTop ×ˢ 𝓝 0, ∀ w : g.D.C (σ.p k.1),
      w.val = triv.Φ (g.D.base (σ.p k.1), k.2) → σ.map k.1 w ∈ O := by
    by_contra hc
    rw [not_eventually] at hc
    let S : Set (ℕ × ℂ) := {k | ∃ w : g.D.C (σ.p k.1),
      w.val = triv.Φ (g.D.base (σ.p k.1), k.2) ∧ σ.map k.1 w ∉ O}
    have hfreq : ∃ᶠ k in atTop ×ˢ 𝓝 (0:ℂ), k ∈ S := hc.mono fun k hk => by
      obtain ⟨w, hw⟩ := not_forall.1 hk
      exact ⟨w, Classical.not_imp.1 hw⟩
    haveI : ((atTop ×ˢ 𝓝 (0:ℂ)) ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hfreq
    let U := Ultrafilter.of ((atTop ×ˢ 𝓝 (0:ℂ)) ⊓ 𝓟 S)
    have hU1 : (U : Filter (ℕ × ℂ)) ≤ atTop ×ˢ 𝓝 0 := (Ultrafilter.of_le _).trans inf_le_left
    have hfst : Tendsto Prod.fst (U : Filter (ℕ × ℂ)) atTop := tendsto_fst.mono_left hU1
    have hsnd : Tendsto Prod.snd (U : Filter (ℕ × ℂ)) (𝓝 (0:ℂ)) := tendsto_snd.mono_left hU1
    have hUS : ∀ᶠ k in (U : Filter (ℕ × ℂ)), k ∈ S :=
      (Ultrafilter.of_le ((atTop ×ˢ 𝓝 (0:ℂ)) ⊓ 𝓟 S)).trans inf_le_right (mem_principal_self S)
    have hex : ∀ k : ℕ × ℂ, ∃ w : g.D.C (σ.p k.1), k ∈ S →
        w.val = triv.Φ (g.D.base (σ.p k.1), k.2) ∧ σ.map k.1 w ∉ O := by
      intro k
      by_cases h : k ∈ S
      · obtain ⟨w, hw⟩ := h
        exact ⟨w, fun _ => hw⟩
      · have : Nonempty (g.D.C (σ.p k.1)) :=
          ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.nonempty_fibre
            (I := g.D.S.input) (g.D.base (σ.p k.1))
        exact ⟨Classical.choice this, fun h' => absurd h' h⟩
    choose w hw using hex
    have hpt : Tendsto (fun k => (w k).val) U (𝓝 q0.val) := by
      have hb : Tendsto (fun k : ℕ × ℂ => (g.D.base (σ.p k.1), k.2)) U
          (𝓝 (g.D.S.s, (0:ℂ))) := (hbaseT.comp hfst).prod_mk_nhds hsnd
      have hΦc : ContinuousAt triv.Φ (g.D.S.s, (0:ℂ)) :=
        triv.Φ_cont.continuousAt ((triv.U_B_open.prod isOpen_ball).mem_nhds
          ⟨triv.b₀_mem, mem_ball_self triv.R_pos⟩)
      have h := hΦc.tendsto.comp hb
      rw [triv.Φ_center] at h
      refine h.congr' ?_
      filter_upwards [hUS] with k hk
      exact (hw k hk).1.symm
    have hm := tendsto_map_val hg σ hconv U (n := fun k => k.1) hfst w q0 hpt
    rw [← hxc0] at hm
    obtain ⟨k, hk1, hk2⟩ := (hUS.and (hm.eventually (hOo.mem_nhds hxcO))).exists
    exact (hw k hk1).2 hk2
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 hclaim
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  let R₁ : ℝ := min δ triv.R
  have hR₁ : 0 < R₁ := lt_min hδ triv.R_pos
  let H : ℕ → ℂ → I.V := fun i ζ =>
    if h : g.D.S.P.F.proj (triv.Φ (g.D.base (σ.p i), ζ)) = g.D.base (σ.p i) then
      φ (σ.map i ⟨triv.Φ (g.D.base (σ.p i), ζ), h⟩)
    else φ xc
  have hΦ : ∀ᶠ i in atTop, ∀ ζ ∈ ball (0:ℂ) R₁, ∃ w : g.D.C (σ.p i),
      w.val = triv.Φ (g.D.base (σ.p i), ζ) ∧ H i ζ = φ (σ.map i w) ∧ σ.map i w ∈ O := by
    filter_upwards [hpa, hbaseT.eventually (triv.U_B_open.mem_nhds triv.b₀_mem)]
      with i hi hU ζ hζ
    have hζR : ζ ∈ ball (0:ℂ) triv.R := ball_subset_ball (min_le_right _ _) hζ
    have hpr := triv.Φ_proj _ hU ζ hζR
    refine ⟨⟨_, hpr⟩, rfl, ?_, hP hi (hb ζ (ball_subset_ball (min_le_left _ _) hζ)) _ rfl⟩
    exact dif_pos hpr
  let P : ℕ → PertParam I.g (I.n + g.D.S.stab.ℓ) I.r (Module.finrank ℝ g.D.S.E) := fun i =>
    (extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s (g.D.base (σ.p i)),
      fun a => (T a).coord (σ.pts i a).val, cf (σ.param i))
  have hptsT : Tendsto (fun i => fun a => (σ.pts i a).val) atTop
      (𝓝 fun a => (g.D.S.center.pts a).val) :=
    ((AN.GWTuple.continuous_pts g.D.S.input).tendsto g.D.S.center).comp hconv
  have hTev : ∀ᶠ i in atTop, ∀ a, g.D.base (σ.p i) ∈ (T a).U_B ∧
      (σ.pts i a).val ∈ (T a).W_T := by
    rw [eventually_all]
    intro a
    exact (hbaseT.eventually ((T a).U_B_open.mem_nhds (T a).b₀_mem)).and
      ((((continuous_apply a).tendsto _).comp hptsT).eventually
        ((T a).W_T_open.mem_nhds (T a).p_mem))
  have hPt : Tendsto P atTop (𝓝 p0) := by
    refine Tendsto.prod_mk_nhds ?_ (Tendsto.prod_mk_nhds (tendsto_pi_nhds.2 fun a => ?_) ?_)
    · exact (continuousAt_extChartAt (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)))
        g.D.S.s).tendsto.comp hbaseT
    · exact ((T a).coord_cont.continuousAt ((T a).W_T_open.mem_nhds (T a).p_mem)).tendsto.comp
        (((continuous_apply a).tendsto _).comp hptsT)
    · exact (cf.continuous.tendsto _).comp
        (((AN.GWTuple.continuous_param g.D.S.input).tendsto g.D.S.center).comp hconv)
  have hev : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (H i) (ball 0 R₁) ∧
      (∀ ζ ∈ ball (0:ℂ) R₁, fderiv ℝ (H i) ζ Complex.I =
        chartJ I.J φ (H i ζ) (fderiv ℝ (H i) ζ 1) + N (P i, ζ, H i ζ)) ∧ P i ∈ ball p0 η := by
    filter_upwards [hΦ, hbaseT.eventually (triv.U_B_open.mem_nhds triv.b₀_mem),
      hbaseT.eventually (extChartAt_source_mem_nhds
        (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))) g.D.S.s), hTev, hmod,
      hPt.eventually (ball_mem_nhds _ hη)] with i hi hU hsrc hTi hm hPi
    obtain ⟨hx, hs, -, -, -, -, heq⟩ := hm
    have hcond : ∀ ζ ∈ ball (0:ℂ) R₁, ∀ w : g.D.C (σ.p i),
        w.val = triv.Φ (g.D.base (σ.p i), ζ) →
          σ.map i w ∈ φ.source ∧ H i ζ = φ (σ.map i w) := by
      intro ζ hζ w hw
      obtain ⟨w', hw', hH, hO'⟩ := hi ζ hζ
      have e : w = w' := Subtype.ext (hw.trans hw'.symm)
      rw [e]
      rw [hOdef] at hO'
      exact ⟨hO'.1, hH⟩
    have hsol := heqn (g.D.base (σ.p i)) hU hsrc (σ.map i) hs (σ.pts i) hTi (σ.param i)
      (fun _ z v => heq z v) (H i) R₁ (min_le_right _ _) hcond
    exact ⟨hsol.1, hsol.2, hPi⟩
  let r : ℝ := min R₁ η / 2
  have hr : 0 < r := half_pos (lt_min hR₁ hη)
  have hrR : r + r ≤ R₁ := by
    have := min_le_left R₁ η
    show min R₁ η / 2 + min R₁ η / 2 ≤ R₁
    linarith
  have hrη : r ≤ η := by
    have h1 := min_le_right R₁ η
    show min R₁ η / 2 ≤ η
    linarith
  have hsub : ∀ x ∈ ball (0:ℂ) r, ball x r ⊆ ball 0 R₁ := by
    intro x hx w hw
    rw [mem_ball] at hx hw ⊢
    calc dist w 0 ≤ dist w x + dist x 0 := dist_triangle _ _ _
      _ < r + r := add_lt_add hw hx
      _ ≤ R₁ := hrR
  have hHb : JetBounded atTop H (ball 0 r) := by
    intro m
    obtain ⟨C, hC⟩ := hint r hr hrη m
    refine ⟨C, ?_⟩
    filter_upwards [hev, hΦ] with i hi hiΦ x hx'
    refine hC (P i) hi.2.2 x (ball_subset_ball hrη hx') (H i)
      (fun w hw => hi.1.contDiffAt (isOpen_ball.mem_nhds (hsub x hx' hw))) (fun w hw => ?_)
      (fun w hw => hi.2.1 w (hsub x hx' hw))
    obtain ⟨w', -, hH, hO'⟩ := hiΦ w (hsub x hx' hw)
    rw [hH, ← dist_eq_norm]
    rw [hOdef] at hO'
    exact hO'.2
  let Z : g.D.P × PlaneCoord → ℂ := fun q => triv.coord (g.c.fromDisk l q)
  let OZ : Set (g.D.P × PlaneCoord) := (g.D.Ω ×ˢ disk 2) ∩ g.c.fromDisk l ⁻¹' triv.W_T
  have hfd : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord)
      𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞ (g.c.fromDisk l) (g.D.Ω ×ˢ disk 2) :=
    (hg.2.1.1 l).2.2.1
  have hOZo : IsOpen OZ :=
    hfd.continuousOn.isOpen_inter_preimage ((isOpen_dom hg).prod isOpen_ball) triv.W_T_open
  have hZc : ContDiffOn ℝ ∞ Z OZ :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_real_of_hol triv.W_T_open triv.coord_hol).comp
      (hfd.mono inter_subset_left) (fun q hq => hq.2))
  have hz0' : g.c.fromDisk l (0, z0) = triv.Φ (g.D.S.s, 0) := by
    rw [triv.Φ_center, hq0]
  have hOZ0 : ((0 : g.D.P), z0) ∈ OZ := by
    refine ⟨⟨zero_mem_dom hg, hz2⟩, ?_⟩
    show g.c.fromDisk l (0, z0) ∈ triv.W_T
    rw [hz0']
    exact triv.Φ_mem _ triv.b₀_mem _ (mem_ball_self triv.R_pos)
  have hZ0 : Z (0, z0) = 0 := by
    show triv.coord (g.c.fromDisk l (0, z0)) = 0
    rw [hz0']
    exact triv.coord_Φ _ triv.b₀_mem _ (mem_ball_self triv.R_pos)
  have hV0 : IsOpen (OZ ∩ Z ⁻¹' ball 0 r) :=
    hZc.continuousOn.isOpen_inter_preimage hOZo isOpen_ball
  have hV00 : ((0 : g.D.P), z0) ∈ OZ ∩ Z ⁻¹' ball 0 r :=
    ⟨hOZ0, by rw [mem_preimage, hZ0]; exact mem_ball_self hr⟩
  have hy0c : ContinuousOn (fun z => g.u 0 (g.c.pos 0 l z)) (disk 2) :=
    (continuous_u0 hg).comp_continuousOn (((g.D.norm 0).continuous).comp_continuousOn
      (((hg.2.1.2 0 (zero_mem_dom hg)).2.2.2.1 l).1.continuousOn))
  obtain ⟨W, hWn, hWc, hWs⟩ := exists_mem_nhds_isClosed_subset (φ.open_source.mem_nhds hxc)
  have hy0z : g.u 0 (g.c.pos 0 l z0) = xc := by rw [hxc0, hq0]
  have hy0W : ∀ᶠ z in 𝓝 z0, g.u 0 (g.c.pos 0 l z) ∈ interior W := by
    have hc : ContinuousAt (fun z => g.u 0 (g.c.pos 0 l z)) z0 :=
      hy0c.continuousAt (isOpen_ball.mem_nhds hz2)
    have hn : interior W ∈ 𝓝 (g.u 0 (g.c.pos 0 l z0)) := by
      rw [hy0z]
      exact interior_mem_nhds.2 hWn
    exact hc.tendsto.eventually hn
  have hnhds : (OZ ∩ Z ⁻¹' ball 0 r) ∩
      (univ ×ˢ {z | g.u 0 (g.c.pos 0 l z) ∈ interior W}) ∈ 𝓝 ((0 : g.D.P), z0) :=
    inter_mem (hV0.mem_nhds hV00) (prod_mem_nhds univ_mem hy0W)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  let h : ℕ → PlaneCoord → I.V := fun i z => H i (Z (σ.p i, z))
  have hpρ : ∀ᶠ i in atTop, dist (σ.p i) 0 < ρ := Metric.tendsto_nhds.1 σ.hp ρ hρ
  have hmap : ∀ᶠ i in atTop, MapsTo (fun z => (σ.p i, z)) (ball z0 ρ)
      (ball ((0 : g.D.P), z0) ρ) := by
    filter_upwards [hpρ] with i hi z hz
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hi (mem_ball.1 hz)
  have hin : JetBounded atTop (fun i (z : PlaneCoord) => (σ.p i, z)) (ball z0 ρ) :=
    JetBounded.prodMk isOpen_ball (Eventually.of_forall fun _ => contDiffOn_const)
      (Eventually.of_forall fun _ => contDiffOn_id) (jetBounded_const σ.hp _)
      (jetBounded_id z0 ρ)
  have hcsub : closedBall ((0 : g.D.P), z0) ρ ⊆ OZ := fun q hq => (hρs hq).1.1
  have hZb : JetBounded atTop (fun _ : ℕ => Z) (ball ((0 : g.D.P), z0) ρ) :=
    (jetBounded_fixed hOZo hZc (isCompact_closedBall _ _) hcsub).mono ball_subset_closedBall
  have hZin : JetBounded atTop (fun i z => Z (σ.p i, z)) (ball z0 ρ) :=
    JetBounded.comp (G := fun _ => Z) (h := fun i z => (σ.p i, z)) isOpen_ball isOpen_ball
      (Eventually.of_forall fun _ => hZc.mono (ball_subset_closedBall.trans hcsub)) hZb
      (Eventually.of_forall fun _ => contDiffOn_const.prod contDiffOn_id) hmap hin
  have hZm : ∀ᶠ i in atTop, MapsTo (fun z => Z (σ.p i, z)) (ball z0 ρ) (ball (0:ℂ) r) := by
    filter_upwards [hmap] with i hi z hz
    exact (hρs (ball_subset_closedBall (hi hz))).1.2
  have hZd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun z => Z (σ.p i, z)) (ball z0 ρ) := by
    filter_upwards [hmap] with i hi
    exact hZc.comp (contDiffOn_const.prod contDiffOn_id) fun z hz =>
      hcsub (ball_subset_closedBall (hi hz))
  have hrR₁ : ball (0:ℂ) r ⊆ ball 0 R₁ := ball_subset_ball (by linarith)
  have hHd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (H i) (ball 0 r) :=
    hev.mono fun i hi => hi.1.mono hrR₁
  have hhb : JetBounded atTop h (ball z0 ρ) :=
    JetBounded.comp (G := H) (h := fun i z => Z (σ.p i, z)) isOpen_ball isOpen_ball
      hHd hHb hZd hZm hZin
  have hhd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (h i) (ball z0 ρ) := by
    filter_upwards [hHd, hZd, hZm] with i h1 h2 h3
    exact h1.comp h2 h3
  have hrep : ∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ,
      h i z = φ (σ.map i (g.c.pos (σ.p i) l z)) ∧
        σ.map i (g.c.pos (σ.p i) l z) ∈ φ.source := by
    filter_upwards [hZm, hmap, hΦ] with i hm1 hm2 hiΦ z hz
    have hZr : Z (σ.p i, z) ∈ ball (0:ℂ) R₁ := hrR₁ (hm1 hz)
    obtain ⟨w, hw, hH, hO'⟩ := hiΦ _ hZr
    have hq : (σ.p i, z) ∈ OZ := hcsub (ball_subset_closedBall (hm2 hz))
    have hw' : w = g.c.pos (σ.p i) l z := by
      apply Subtype.ext
      rw [hw]
      have hpr : g.D.S.P.F.proj (g.c.fromDisk l (σ.p i, z)) = g.D.base (σ.p i) :=
        (g.c.pos (σ.p i) l z).2
      have e := triv.Φ_coord (g.c.fromDisk l (σ.p i, z)) hq.2
      rw [hpr] at e
      exact e
    rw [hw'] at hH hO'
    rw [hOdef] at hO'
    exact ⟨hH, hO'.1⟩
  let h0' : PlaneCoord → I.V := fun z => φ (g.u 0 (g.c.pos 0 l z))
  have hy0ρ : ∀ z ∈ ball z0 ρ, z ∈ disk 2 ∧ g.u 0 (g.c.pos 0 l z) ∈ interior W := by
    intro z hz
    have hmemq : ((0 : g.D.P), z) ∈ closedBall ((0 : g.D.P), z0) ρ := by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le (by rw [dist_self]; exact hρ.le) (le_of_lt (mem_ball.1 hz))
    have hq := hρs hmemq
    exact ⟨hq.1.1.1.2, hq.2.2⟩
  have hc0 : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ, ‖h i z - h0' z‖ ≤ ε := by
    intro ε hε
    obtain ⟨Oε, hOε'⟩ : ∃ Oε : Set (I.X × I.X), Oε = ((φ.source ×ˢ φ.source) ∩
        (fun a => φ a.2 - φ a.1) ⁻¹' ball 0 ε) ∪ (Wᶜ ×ˢ univ) := ⟨_, rfl⟩
    have hOε : IsOpen Oε := by
      rw [hOε']
      refine IsOpen.union ?_ (hWc.isOpen_compl.prod isOpen_univ)
      exact ((φ.continuousOn.comp continuousOn_snd fun a ha => ha.2).sub
        (φ.continuousOn.comp continuousOn_fst fun a ha => ha.1)).isOpen_inter_preimage
        (φ.open_source.prod φ.open_source) isOpen_ball
    have hdiag : ∀ a, (a, a) ∈ Oε := by
      intro a
      rw [hOε']
      by_cases ha : a ∈ W
      · refine Or.inl ⟨⟨hWs ha, hWs ha⟩, ?_⟩
        show φ a - φ a ∈ ball (0 : I.V) ε
        rw [sub_self]
        exact mem_ball_self hε
      · exact Or.inr ⟨ha, mem_univ _⟩
    filter_upwards [eventually_close hg σ hconv hOε hdiag, hrep, σ.hΩ] with i hcl hrp hp z hz
    have hu : g.u (σ.p i) (g.c.pos (σ.p i) l z) = g.u 0 (g.c.pos 0 l z) :=
      (hg.2.2.2.2.1.2.2 _ hp).2.1 l z (hy0ρ z hz).1
    have hm := hcl (g.c.pos (σ.p i) l z)
    rw [hu, hOε'] at hm
    rcases hm with hm | hm
    · have h2 := mem_ball_zero_iff.1 hm.2
      rw [(hrp z hz).1]
      exact h2.le
    · exact absurd (interior_subset (hy0ρ z hz).2) hm.1
  have hfield := contDiffOn_field hφ g.tube.log (tube_open g.tube hT)
    (tube_log_smooth g.tube hT) (y0 := fun z => g.u 0 (g.c.pos 0 l z)) (s := disk 2)
    isOpen_ball (g.frame l) (hg.2.2.2.2.1.2.1 l)
  have hh0 : ContinuousAt h0' z0 := by
    have h1 : ContinuousAt (fun z => g.u 0 (g.c.pos 0 l z)) z0 :=
      hy0c.continuousAt (isOpen_ball.mem_nhds hz2)
    have h2 : ContinuousAt φ (g.u 0 (g.c.pos 0 l z0)) := by
      rw [hy0z]
      exact φ.continuousAt hxc
    exact ContinuousAt.comp (g := φ) h2 h1
  have hmemG : (z0, h0' z0) ∈
      fieldDom φ g.tube.target (fun z => g.u 0 (g.c.pos 0 l z)) (disk 2) := by
    refine ⟨hz2, ?_, ?_, ?_⟩
    · show g.u 0 (g.c.pos 0 l z0) ∈ φ.source
      rw [hy0z]
      exact hxc
    · show φ (g.u 0 (g.c.pos 0 l z0)) ∈ φ.target
      rw [hy0z]
      exact φ.map_source hxc
    · show (g.u 0 (g.c.pos 0 l z0), φ.symm (φ (g.u 0 (g.c.pos 0 l z0)))) ∈ g.tube.target
      rw [hy0z, φ.left_inv hxc]
      exact (tube_zero g.tube hT xc).2.1
  have hzero : ∀ᶠ z in 𝓝 z0,
      g.frame l z (g.tube.log (g.u 0 (g.c.pos 0 l z)) (φ.symm (h0' z))) = 0 := by
    filter_upwards [ball_mem_nhds z0 hρ] with z hz
    have hzW := (hy0ρ z hz).2
    show g.frame l z (g.tube.log (g.u 0 (g.c.pos 0 l z))
      (φ.symm (φ (g.u 0 (g.c.pos 0 l z))))) = 0
    rw [φ.left_inv (hWs (interior_subset hzW)), (tube_zero g.tube hT _).2.2,
      LinearEquiv.map_zero]
  obtain ⟨r', hr', hnull⟩ := jetNull_graph hfield.2.1 hfield.2.2 hh0 hmemG hzero hρ hhd hhb hc0
  refine ⟨min r' ρ, lt_min hr' hρ, ?_⟩
  have hnull' : JetNull atTop (fun i w => g.frame l w (g.tube.log (g.u 0 (g.c.pos 0 l w))
      (φ.symm (h i w)))) (ball z0 (min r' ρ)) := fun m ε hε =>
    (hnull m ε hε).mono fun i hi w hw => hi w (ball_subset_ball (min_le_left _ _) hw)
  refine JetNull.congr' isOpen_ball hnull' ?_
  filter_upwards [hrep, σ.hΩ] with i hrp hp z hz
  have hz' : z ∈ ball z0 ρ := ball_subset_ball (min_le_right _ _) hz
  have hu : g.u (σ.p i) (g.c.pos (σ.p i) l z) = g.u 0 (g.c.pos 0 l z) :=
    (hg.2.2.2.2.1.2.2 _ hp).2.1 l z (hy0ρ z hz').1
  show g.frame l z (g.tube.log (g.u 0 (g.c.pos 0 l z)) (φ.symm (h i z))) =
    g.frame l z (g.tube.log (g.u (σ.p i) (g.c.pos (σ.p i) l z))
      (σ.map i (g.c.pos (σ.p i) l z)))
  rw [(hrp z hz').1, φ.left_inv (hrp z hz').2, hu]

/-- The compact disk norms of the field tend to zero. -/
theorem disk_small (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ l, ∃ a ≤ η, CompactSq g.D.k (g.coreField (σ.p i) (sfield σ i) l) a := by
  obtain ⟨ε, hε, hsmall⟩ := compactSq_small (ι := Fin (Module.finrank ℝ I.V)) g.D.k hη
  rw [eventually_all]
  intro l
  have h1 : ∀ᶠ i in atTop, ∀ z ∈ closedBall (0 : PlaneCoord) 1,
      ∀ m ∈ Finset.range (g.D.k+1),
        ‖iteratedFDeriv ℝ m (g.coreField (σ.p i) (sfield σ i) l) z‖ ≤ ε := by
    refine eventually_forall_mem_of_isCompact (isCompact_closedBall _ _) fun z hz => ?_
    obtain ⟨r, hr, hnull⟩ := jetNull_coreField hg σ hconv hmod l hz
    refine ⟨r, hr, ?_⟩
    have := (Finset.eventually_all (Finset.range (g.D.k+1))).2 fun m _ => hnull m ε hε
    filter_upwards [this] with i hi w hw m hm
    exact hi m hm w hw
  filter_upwards [h1, contDiffOn_coreField hg σ hconv hmod] with i hi hc
  refine hsmall _ (hc l) fun m hm y hy => ?_
  exact hi y (ball_subset_closedBall hy) m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
