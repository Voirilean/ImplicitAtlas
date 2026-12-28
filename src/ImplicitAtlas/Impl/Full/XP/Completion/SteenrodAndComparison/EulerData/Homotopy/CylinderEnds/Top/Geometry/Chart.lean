import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Collar

/-!
# The interior chart at an end of the cylinder
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

section Chart

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

variable {I : Finset ι} {x : ↥(famZeros S)} {t₀ : Set.Icc (0:ℝ) 1}
  {e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)}
  [MemTrivializationAtlas e₀] (d : EndData S φ I x t₀ e₀)

/-- The domain of the interior chart. -/
def endDom : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular I) :=
  ⟨{m | ‖m.1‖ < d.δ ∧ (cylPoint S φ hv I m.2).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source ∧
      dist (endCz S φ hv x t₀ m.2) (endBase φ I x.val.1) < d.δ},
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (((continuousOn_endCz S φ hv x t₀).isOpen_inter_preimage (isOpen_endSrc S φ hv x)
        (Metric.isOpen_ball (x := endBase φ I x.val.1) (ε := d.δ))).preimage continuous_snd)⟩

def endPm (m : ↥(endDom S φ hv d)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  endCz S φ hv x t₀ m.1.2

def endQm (m : ↥(endDom S φ hv d)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  (d.𝔐.Ψ m.1.1 (endPm S φ hv d m), (endPm S φ hv d m).2)

theorem endQm_dist (m : ↥(endDom S φ hv d)) :
    dist (endQm S φ hv d m) (endBase φ I x.val.1) < d.𝔐.a/2 :=
  d.hΨ _ _ m.2.1 m.2.2.2

theorem endQm_distb (m : ↥(endDom S φ hv d)) :
    dist (endQm S φ hv d m) (endBase φ I x.val.1) < d.𝔐.b :=
  (endQm_dist S φ hv d m).trans_le (by linarith [d.𝔐.ha, d.𝔐.hab])

theorem endQm_target (m : ↥(endDom S φ hv d)) :
    (endQm S φ hv d m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).target :=
  (d.𝔐.good _ (endQm_distb S φ hv d m)).1

theorem endQm_nonneg (m : ↥(endDom S φ hv d)) : 0 ≤ (endQm S φ hv d m).2 := abs_nonneg _

theorem endQm_le_one (m : ↥(endDom S φ hv d)) : (endQm S φ hv d m).2 ≤ 1 := by
  have h : dist (endPm S φ hv d m).2 0 < d.δ := lt_of_le_of_lt (le_max_right _ _) m.2.2.2
  rw [Real.dist_0_eq_abs] at h
  have := (abs_lt.1 h).2
  show (endPm S φ hv d m).2 ≤ 1
  linarith [d.hδ8]

theorem continuous_endPm : Continuous (endPm S φ hv d) :=
  (continuousOn_endCz S φ hv x t₀).comp_continuous
    (continuous_snd.comp continuous_subtype_val) fun m => m.2.2.1

theorem continuous_endQm : Continuous (endQm S φ hv d) :=
  (d.𝔐.cont.comp_continuous
    ((continuous_fst.comp continuous_subtype_val).prod_mk (continuous_endPm S φ hv d))
    (fun m => ⟨mem_ball_zero_iff.2 (m.2.1.trans d.hδlt), m.2.2.2.trans d.hδlt⟩)).prod_mk
    (continuous_snd.comp (continuous_endPm S φ hv d))

/-- The interior chart. -/
def endPsi : C(↥(endDom S φ hv d), (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) :=
  ⟨fun m => endPoint φ I x.val.1 t₀ (endQm S φ hv d m),
    (continuousOn_endPoint (I := I) (b₀ := x.val.1) (t₀ := t₀) φ).comp_continuous
      (continuous_endQm S φ hv d) fun m => endQm_target S φ hv d m⟩

theorem endPsi_solves (m : ↥(endDom S φ hv d)) :
    endEq S φ I x.val.1 t₀ e₀ (endPm S φ hv d m) = 0 :=
  endCz_solves S φ hv d m.1.2 m.2.2.1 m.2.2.2

theorem endPm_nonneg (m : ↥(endDom S φ hv d)) : 0 ≤ (endPm S φ hv d m).2 := abs_nonneg _

theorem endPsi_zeroPsi (m : ↥(endDom S φ hv d)) :
    d.𝔐.Ψ 0 (endPm S φ hv d m) = (endPm S φ hv d m).1 :=
  psi_sol S φ d.𝔐 0 (endPm S φ hv d m) d.hn0 (m.2.2.2.trans d.hδb) (endPm_nonneg S φ hv d m)
    (endPsi_solves S φ hv d m)

theorem endQm_coords (m : ↥(endDom S φ hv d)) :
    endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m)) =
      endQm S φ hv d m :=
  endCoords_endPoint φ I x.val.1 d.ht₀ _ (endQm_target S φ hv d m) (endQm_nonneg S φ hv d m)
    (endQm_le_one S φ hv d m)

theorem endQm_eq (m : ↥(endDom S φ hv d)) :
    endEq S φ I x.val.1 t₀ e₀ (endQm S φ hv d m) = m.1.1 :=
  d.𝔐.solve _ _ (m.2.1.trans d.hδlt) (m.2.2.2.trans d.hδlt) (endPm_nonneg S φ hv d m)

theorem endQm_psi (m : ↥(endDom S φ hv d)) :
    d.𝔐.Ψ 0 (endQm S φ hv d m) = (endPm S φ hv d m).1 :=
  (psi_psi S φ d.𝔐 m.1.1 0 (endPm S φ hv d m) (m.2.1.trans d.hδlt) d.hn0 (m.2.2.2.trans d.hδlt)
    (endPm_nonneg S φ hv d m)
    ((endQm_dist S φ hv d m).trans (half_lt_self d.𝔐.ha))).trans (endPsi_zeroPsi S φ hv d m)

theorem endPsi_source (m : ↥(endDom S φ hv d)) :
    (endPsi S φ hv d m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source :=
  (chartAt (VFC.Rn n) x.val.1).map_target (endQm_target S φ hv d m)

theorem endPsi_base (m : ↥(endDom S φ hv d)) :
    (endPsi S φ hv d m).1.1 ∈ e₀.baseSet ∧
      (endPsi S φ hv d m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source :=
  ⟨(d.𝔐.good _ (endQm_distb S φ hv d m)).2.1, endPsi_source S φ hv d m⟩

theorem endPsi_zero (m : ↥(endDom S φ hv d)) (hm0 : m.val.1 = 0) :
    endPsi S φ hv d m = cylPoint S φ hv I m.val.2 := by
  show endPoint φ I x.val.1 t₀ (endQm S φ hv d m) = cylPoint S φ hv I m.1.2
  have : endQm S φ hv d m = endPm S φ hv d m := by
    show (d.𝔐.Ψ m.1.1 (endPm S φ hv d m), (endPm S φ hv d m).2) = endPm S φ hv d m
    rw [hm0, endPsi_zeroPsi S φ hv d m]
  rw [this]
  exact endPoint_endCoords φ I x.val.1 d.ht₀ _ m.2.2.1

theorem endPsi_isOpenEmbedding : Topology.IsOpenEmbedding (endPsi S φ hv d) := by
  let U1 : Set ((B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) :=
    {P | P.1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source} ∩
      (endCoords φ I x.val.1 t₀) ⁻¹' Metric.ball (endBase φ I x.val.1) d.𝔐.a
  let F : (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I →
      VFC.Rn r × ((VFC.Rn n × Obs (famDim φ) I) × ℝ) :=
    fun P => (endEq S φ I x.val.1 t₀ e₀ (endCoords φ I x.val.1 t₀ P),
      (d.𝔐.Ψ 0 (endCoords φ I x.val.1 t₀ P), (endCoords φ I x.val.1 t₀ P).2))
  have hU1 : IsOpen U1 :=
    (continuousOn_endCoords (I := I) (b₀ := x.val.1) (t₀ := t₀) φ).isOpen_inter_preimage
      ((chartAt (VFC.Rn n) x.val.1).open_source.preimage (continuous_fst.comp continuous_fst))
      Metric.isOpen_ball
  have hF : ContinuousOn F U1 := by
    have hc1 : ContinuousOn (endCoords φ I x.val.1 t₀) U1 :=
      (continuousOn_endCoords (I := I) (b₀ := x.val.1) (t₀ := t₀) φ).mono Set.inter_subset_left
    have hE : ContinuousOn (fun P => endEq S φ I x.val.1 t₀ e₀ (endCoords φ I x.val.1 t₀ P)) U1 :=
      d.𝔐.contEq.comp hc1 fun P hP => ⟨Metric.ball_subset_ball d.𝔐.hab hP.2,
        show 0 ≤ endSig t₀ P.1.2 from abs_nonneg _⟩
    have hΨc : ContinuousOn (fun P => d.𝔐.Ψ 0 (endCoords φ I x.val.1 t₀ P)) U1 :=
      d.𝔐.cont.comp ((continuousOn_const (c := (0 : VFC.Rn r))).prod hc1)
        fun P hP => ⟨Metric.mem_ball_self d.𝔐.ha, hP.2⟩
    exact hE.prod (hΨc.prod (continuous_snd.comp_continuousOn hc1))
  let Nψ : Set ((B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) :=
    U1 ∩ F ⁻¹' (Metric.ball 0 d.δ ×ˢ Metric.ball (endBase φ I x.val.1) d.δ)
  have hNo : IsOpen Nψ :=
    hF.isOpen_inter_preimage hU1 (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hmemN : ∀ m : ↥(endDom S φ hv d),
      endPoint φ I x.val.1 t₀ (endQm S φ hv d m) ∈ Nψ := by
    intro m
    refine ⟨⟨(chartAt (VFC.Rn n) x.val.1).map_target (endQm_target S φ hv d m), ?_⟩, ?_, ?_⟩
    · show endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m)) ∈
        Metric.ball (endBase φ I x.val.1) d.𝔐.a
      rw [endQm_coords]
      exact (endQm_dist S φ hv d m).trans (half_lt_self d.𝔐.ha)
    · show endEq S φ I x.val.1 t₀ e₀
        (endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))) ∈
          Metric.ball 0 d.δ
      rw [endQm_coords, endQm_eq]
      exact mem_ball_zero_iff.2 m.2.1
    · show (d.𝔐.Ψ 0 (endCoords φ I x.val.1 t₀
          (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))),
        (endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))).2) ∈
          Metric.ball (endBase φ I x.val.1) d.δ
      rw [endQm_coords, endQm_psi]
      exact m.2.2.2
  have hFr : Continuous fun P : ↥Nψ => F P.1 := (hF.mono Set.inter_subset_left).restrict
  have hNs : ∀ P : ↥Nψ, P.1.1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source := fun P => P.2.1.1
  have hNa : ∀ P : ↥Nψ, dist (endCoords φ I x.val.1 t₀ P.1) (endBase φ I x.val.1) < d.𝔐.a :=
    fun P => P.2.1.2
  have hNv : ∀ P : ↥Nψ, ‖(F P.1).1‖ < d.δ := fun P => mem_ball_zero_iff.1 P.2.2.1
  have hNr : ∀ P : ↥Nψ, dist (F P.1).2 (endBase φ I x.val.1) < d.δ := fun P => P.2.2.2
  have hNr0 : ∀ P : ↥Nψ, 0 ≤ (F P.1).2.2 := fun P => abs_nonneg _
  have hNrE : ∀ P : ↥Nψ, endEq S φ I x.val.1 t₀ e₀ (F P.1).2 = 0 :=
    fun P => d.𝔐.solve 0 _ d.hn0 (hNa P) (abs_nonneg _)
  let zN : ↥Nψ → (boundaryAtlas S φ hv).Regular I := fun P =>
    mkReg S φ hv I d.𝔐 (F P.1).2 ((hNr P).trans d.hδb) (hNr0 P) (hNrE P)
  have hzco : ∀ P : ↥Nψ, endCz S φ hv x t₀ (zN P) = (F P.1).2 := by
    intro P
    have hle : (F P.1).2.2 ≤ 1 := by
      have h : dist (F P.1).2.2 0 < d.δ := lt_of_le_of_lt (le_max_right _ _) (hNr P)
      rw [Real.dist_0_eq_abs] at h
      linarith [(abs_lt.1 h).2, d.hδ8]
    exact endCoords_endPoint φ I x.val.1 d.ht₀ _ (d.𝔐.good _ ((hNr P).trans d.hδb)).1 (hNr0 P)
      hle
  have hzs : ∀ P : ↥Nψ,
      (cylPoint S φ hv I (zN P)).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source := fun P =>
    (chartAt (VFC.Rn n) x.val.1).map_target (d.𝔐.good _ ((hNr P).trans d.hδb)).1
  have hmemM : ∀ P : ↥Nψ, ((F P.1).1, zN P) ∈ endDom S φ hv d := fun P =>
    ⟨hNv P, hzs P, by
      show dist (endCz S φ hv x t₀ (zN P)) (endBase φ I x.val.1) < d.δ
      rw [hzco]
      exact hNr P⟩
  have hleft : ∀ m : ↥(endDom S φ hv d),
      (F (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))).2 = endPm S φ hv d m := by
    intro m
    show (d.𝔐.Ψ 0 (endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))),
      (endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))).2) =
        endPm S φ hv d m
    rw [endQm_coords, endQm_psi]
    rfl
  let hh : ↥(endDom S φ hv d) ≃ₜ ↥Nψ :=
    { toFun := fun m => ⟨endPoint φ I x.val.1 t₀ (endQm S φ hv d m), hmemN m⟩
      invFun := fun P => ⟨((F P.1).1, zN P), hmemM P⟩
      left_inv := fun m => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · show endEq S φ I x.val.1 t₀ e₀
            (endCoords φ I x.val.1 t₀ (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))) = m.1.1
          rw [endQm_coords, endQm_eq]
        · refine cylPoint_injective S φ hv I ?_
          show endPoint φ I x.val.1 t₀ (F (endPoint φ I x.val.1 t₀ (endQm S φ hv d m))).2 =
            cylPoint S φ hv I m.1.2
          rw [hleft]
          exact endPoint_endCoords φ I x.val.1 d.ht₀ _ m.2.2.1
      right_inv := fun P => by
        refine Subtype.ext ?_
        have e1 : d.𝔐.Ψ (F P.1).1 (F P.1).2 = (endCoords φ I x.val.1 t₀ P.1).1 := by
          have hv' : ‖(F P.1).1‖ < d.𝔐.a := (hNv P).trans d.hδlt
          exact (psi_psi S φ d.𝔐 0 (F P.1).1 (endCoords φ I x.val.1 t₀ P.1) d.hn0 hv' (hNa P)
            (abs_nonneg _) ((hNr P).trans d.hδlt)).trans
            (psi_sol S φ d.𝔐 _ (endCoords φ I x.val.1 t₀ P.1) hv' ((hNa P).trans_le d.𝔐.hab)
              (abs_nonneg _) rfl)
        show endPoint φ I x.val.1 t₀
          (d.𝔐.Ψ (F P.1).1 (endCz S φ hv x t₀ (zN P)), (endCz S φ hv x t₀ (zN P)).2) = P.1
        rw [hzco, e1]
        show endPoint φ I x.val.1 t₀ (endCoords φ I x.val.1 t₀ P.1) = P.1
        exact endPoint_endCoords φ I x.val.1 d.ht₀ _ (hNs P)
      continuous_toFun := (endPsi S φ hv d).continuous.subtype_mk _
      continuous_invFun :=
        Continuous.subtype_mk ((continuous_fst.comp hFr).prod_mk
          (continuous_of_cylPoint S φ hv I zN
            ((continuousOn_endPoint (I := I) (b₀ := x.val.1) (t₀ := t₀) φ).comp_continuous
              (continuous_snd.comp hFr) fun P => (d.𝔐.good _ ((hNr P).trans d.hδb)).1))) _ }
  exact hNo.isOpenEmbedding_subtypeVal.comp hh.isOpenEmbedding

theorem continuous_single : Continuous fun c : ℝ => EuclideanSpace.single (0:Fin 1) c := by
  have : (fun c : ℝ => EuclideanSpace.single (0:Fin 1) c) =
      fun c => c • EuclideanSpace.single (0:Fin 1) (1:ℝ) := by
    funext c
    ext i
    fin_cases i
    simp
  rw [this]
  exact continuous_id.smul continuous_const

/-- The interior chart in the coordinates at `(x, τ)`. -/
def endChi (τ : ℝ) :
    C(↥(endDom S φ hv d), (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I) :=
  ⟨fun m => (((chartAt (VFC.Rn n) x.val.1 (endPsi S φ hv d m).1.1 -
        chartAt (VFC.Rn n) x.val.1 x.val.1,
      EuclideanSpace.single (0 : Fin 1) (((endPsi S φ hv d m).1.2 : ℝ) - τ)),
        (endPsi S φ hv d m).2) :
      (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I), by
    refine ((((chartAt (VFC.Rn n) x.val.1).continuousOn.comp_continuous
      (continuous_fst.comp (continuous_fst.comp (endPsi S φ hv d).continuous))
      (endPsi_source S φ hv d)).sub continuous_const).prod_mk
      (continuous_single.comp ((continuous_subtype_val.comp (continuous_snd.comp
        (continuous_fst.comp (endPsi S φ hv d).continuous))).sub continuous_const))).prod_mk ?_
    exact continuous_snd.comp (endPsi S φ hv d).continuous⟩

/-- The collar points over a point with base coordinates. -/
theorem endG_base (w : ↥(endBd S φ hv d))
    (hw : endCz S φ hv x t₀ w.1.val = endBase φ I x.val.1) (s : unitInterval) :
    cylPoint S φ hv I (endG S φ hv d (w, s)) = ((x.val.1, endTau t₀ (d.δ/2 * (s:ℝ))), 0) := by
  have hp : endPw S φ hv d w s = ((endBase φ I x.val.1).1, d.δ/2 * (s:ℝ)) := by
    refine Prod.ext ?_ rfl
    show (endCz S φ hv x t₀ w.1.val).1 = (endBase φ I x.val.1).1
    rw [hw]
  have he : endEq S φ I x.val.1 t₀ e₀ (endPw S φ hv d w s) = 0 := by
    rw [hp]
    exact endEq_collar S φ I x.val.1 t₀ e₀ d.hx d.s₀ d.hcol d.h00 _ (d.hτs s).1
      (by linarith [(d.hτs s).2, d.hδ8])
  have hq : endQw S φ hv d w s = endPw S φ hv d w s := by
    show (d.𝔐.Ψ 0 (endPw S φ hv d w s), (endPw S φ hv d w s).2) = endPw S φ hv d w s
    rw [psi_sol S φ d.𝔐 0 (endPw S φ hv d w s) d.hn0 ((endPw_dist S φ hv d w s).trans d.hδb)
      (d.hτs s).1 he]
  show endPoint φ I x.val.1 t₀ (endQw S φ hv d w s) = _
  rw [hq, hp]
  exact Prod.ext (Prod.ext ((chartAt (VFC.Rn n) x.val.1).left_inv (mem_chart_source _ _)) rfl) rfl

theorem endG_mem_dom (w : ↥(endBd S φ hv d))
    (hw : endCz S φ hv x t₀ w.1.val = endBase φ I x.val.1) (s : unitInterval) :
    ((0 : VFC.Rn r), endG S φ hv d (w, s)) ∈ endDom S φ hv d := by
  have hτs := d.hτs s
  have hcμ : endCz S φ hv x t₀ (endG S φ hv d (w, s)) =
      ((endBase φ I x.val.1).1, d.δ/2 * (s:ℝ)) := by
    show endCoords φ I x.val.1 t₀ (cylPoint S φ hv I (endG S φ hv d (w, s))) = _
    rw [endG_base S φ hv d w hw]
    refine Prod.ext rfl ?_
    show endSig t₀ (endTau t₀ (d.δ/2 * (s:ℝ))) = d.δ/2 * (s:ℝ)
    exact endSig_endTau d.ht₀ hτs.1 (by linarith [hτs.2, d.hδ8])
  refine ⟨d.hn0δ, ?_, ?_⟩
  · show (cylPoint S φ hv I (endG S φ hv d (w, s))).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source
    rw [endG_base S φ hv d w hw]
    exact mem_chart_source _ _
  · show dist (endCz S φ hv x t₀ (endG S φ hv d (w, s))) (endBase φ I x.val.1) < d.δ
    rw [hcμ]
    refine max_lt (by show dist (endBase φ I x.val.1).1 (endBase φ I x.val.1).1 < d.δ
                      rw [dist_self]; exact d.hδ) ?_
    show dist (d.δ/2 * (s:ℝ)) 0 < d.δ
    rw [Real.dist_0_eq_abs, abs_of_nonneg hτs.1]
    linarith [hτs.2, d.hδ]

theorem endChi_mapsTo (z : (boundaryAtlas S φ hv).Regular I)
    (hz : ((0 : VFC.Rn r), z) ∈ endDom S φ hv d) (τ : Set.Icc (0:ℝ) 1)
    (hzτ : cylPoint S φ hv I z = ((x.val.1, τ), 0)) :
    Set.MapsTo (endChi S φ hv d (τ : ℝ)) {(⟨(0, z), hz⟩ : ↥(endDom S φ hv d))}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ := by
  intro m hm h
  apply hm
  apply (endPsi_isOpenEmbedding S φ hv d).injective
  rw [endPsi_zero S φ hv d ⟨(0, z), hz⟩ rfl]
  show endPsi S φ hv d m = cylPoint S φ hv I z
  rw [hzτ]
  have hA := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
  have hB := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).2
  have hC := (Prod.ext_iff.1 h).2
  refine Prod.ext (Prod.ext ?_ (Subtype.ext ?_)) hC
  · exact (chartAt (VFC.Rn n) x.val.1).injOn (endPsi_source S φ hv d m) (mem_chart_source _ _)
      (sub_eq_zero.1 hA)
  · have h' := congrArg (fun v : VFC.Rn 1 => v 0) hB
    have h'' : ((endPsi S φ hv d m).1.2 : ℝ) - (τ : ℝ) = 0 := by
      have h3 : (EuclideanSpace.single (0 : Fin 1)
          (((endPsi S φ hv d m).1.2 : ℝ) - (τ : ℝ))) 0 =
          ((endPsi S φ hv d m).1.2 : ℝ) - (τ : ℝ) := by simp
      rw [← h3]
      exact h'
    exact sub_eq_zero.1 h''

end Chart

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
