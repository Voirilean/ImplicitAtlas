import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Setup

/-!
# The boundary neighbourhood and collar at an end of the cylinder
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

section Collar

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
  [MemTrivializationAtlas e₀]

/-- The coordinates of a regular point near the end point over `x`. -/
def endCz (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1) (z : (boundaryAtlas S φ hv).Regular I) :
    (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  endCoords φ I x.val.1 t₀ (cylPoint S φ hv I z)

theorem isOpen_endSrc (x : ↥(famZeros S)) :
    IsOpen {z : (boundaryAtlas S φ hv).Regular I |
      (cylPoint S φ hv I z).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source} :=
  (chartAt (VFC.Rn n) x.val.1).open_source.preimage
    (continuous_fst.comp (continuous_fst.comp (continuous_cylPoint S φ hv I)))

theorem continuousOn_endCz (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1) :
    ContinuousOn (endCz S φ hv (I := I) x t₀) {z : (boundaryAtlas S φ hv).Regular I |
      (cylPoint S φ hv I z).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source} :=
  (continuousOn_endCoords (I := I) (b₀ := x.val.1) (t₀ := t₀) φ).comp
    (continuous_cylPoint S φ hv I).continuousOn fun _ h => h

variable (d : EndData S φ I x t₀ e₀)

theorem endCz_solves (z : (boundaryAtlas S φ hv).Regular I)
    (hs : (cylPoint S φ hv I z).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (hd : dist (endCz S φ hv x t₀ z) (endBase φ I x.val.1) < d.δ) :
    endEq S φ I x.val.1 t₀ e₀ (endCz S φ hv x t₀ z) = 0 :=
  coords_solves S φ hv I d.𝔐 d.ht₀ z hs (hd.trans d.hδb)

/-- The boundary neighbourhood of the end point. -/
def endBd : Set (GA.BoundaryRegular (boundaryAtlas S φ hv) I) :=
  {w | (cylPoint S φ hv I w.val).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source ∧
    dist (endCz S φ hv x t₀ w.val) (endBase φ I x.val.1) < d.δ}

theorem isOpen_endBd : IsOpen (endBd S φ hv d) :=
  ((continuousOn_endCz S φ hv x t₀).isOpen_inter_preimage (isOpen_endSrc S φ hv x)
    (Metric.isOpen_ball (x := endBase φ I x.val.1) (ε := d.δ))).preimage
      continuous_subtype_val

theorem endBd_time (w : ↥(endBd S φ hv d)) : (cylPoint S φ hv I w.1.val).1.2 = t₀ := by
  have hb := (mem_bd_iff S φ hv I w.1.val).1 w.1.property
  have hd : dist (endSig t₀ (cylPoint S φ hv I w.1.val).1.2) 0 < d.δ :=
    lt_of_le_of_lt (le_max_right _ _) w.2.2
  rw [Real.dist_0_eq_abs] at hd
  unfold endSig at hd
  rw [abs_abs] at hd
  have hd' := abs_lt.1 hd
  have hδ8 := d.hδ8
  refine Subtype.ext ?_
  rcases hb with h | h <;> rcases d.ht₀ with h' | h' <;> rw [h, h'] at hd' ⊢ <;>
    (exfalso; linarith [hd'.1, hd'.2])

theorem endBd_zero (w : ↥(endBd S φ hv d)) : (endCz S φ hv x t₀ w.1.val).2 = 0 := by
  show endSig t₀ (cylPoint S φ hv I w.1.val).1.2 = 0
  rw [endBd_time S φ hv d w]
  unfold endSig
  rw [sub_self, abs_zero]

/-- The coordinates of the collar points. -/
def endPw (w : ↥(endBd S φ hv d)) (s : unitInterval) : (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  ((endCz S φ hv x t₀ w.1.val).1, d.δ/2 * (s:ℝ))

theorem endPw_dist (w : ↥(endBd S φ hv d)) (s : unitInterval) :
    dist (endPw S φ hv d w s) (endBase φ I x.val.1) < d.δ := by
  refine max_lt (lt_of_le_of_lt (le_max_left _ _) w.2.2) ?_
  show dist (d.δ/2 * (s:ℝ)) 0 < d.δ
  rw [Real.dist_0_eq_abs, abs_of_nonneg (d.hτs s).1]
  linarith [(d.hτs s).2, d.hδ]

/-- The solved coordinates of the collar points. -/
def endQw (w : ↥(endBd S φ hv d)) (s : unitInterval) : (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  (d.𝔐.Ψ 0 (endPw S φ hv d w s), (endPw S φ hv d w s).2)

theorem endQw_dist (w : ↥(endBd S φ hv d)) (s : unitInterval) :
    dist (endQw S φ hv d w s) (endBase φ I x.val.1) < d.𝔐.b :=
  (d.hΨ 0 (endPw S φ hv d w s) d.hn0δ (endPw_dist S φ hv d w s)).trans_le
    (by linarith [d.𝔐.ha, d.𝔐.hab])

theorem endQw_eq (w : ↥(endBd S φ hv d)) (s : unitInterval) :
    endEq S φ I x.val.1 t₀ e₀ (endQw S φ hv d w s) = 0 :=
  d.𝔐.solve 0 (endPw S φ hv d w s) d.hn0 ((endPw_dist S φ hv d w s).trans d.hδlt) (d.hτs s).1

/-- The collar point, as a regular point. -/
def endGfun (u : ↥(endBd S φ hv d) × unitInterval) : (boundaryAtlas S φ hv).Regular I :=
  mkReg S φ hv I d.𝔐 (endQw S φ hv d u.1 u.2) (endQw_dist S φ hv d u.1 u.2) (d.hτs u.2).1
    (endQw_eq S φ hv d u.1 u.2)

theorem continuous_endCzBd :
    Continuous fun w : ↥(endBd S φ hv d) => endCz S φ hv x t₀ w.1.val :=
  (continuousOn_endCz S φ hv x t₀).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun w => w.2.1

theorem continuous_endGfun : Continuous (endGfun S φ hv d) := by
  refine continuous_of_cylPoint S φ hv I _ ?_
  show Continuous fun u : ↥(endBd S φ hv d) × unitInterval =>
    endPoint φ I x.val.1 t₀ (endQw S φ hv d u.1 u.2)
  have hpc : Continuous fun u : ↥(endBd S φ hv d) × unitInterval => endPw S φ hv d u.1 u.2 :=
    (continuous_fst.comp ((continuous_endCzBd S φ hv d).comp continuous_fst)).prod_mk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hqc : Continuous fun u : ↥(endBd S φ hv d) × unitInterval =>
      endQw S φ hv d u.1 u.2 := by
    refine Continuous.prod_mk ?_ (continuous_snd.comp hpc)
    exact d.𝔐.cont.comp_continuous
      ((continuous_const (y := (0 : VFC.Rn r))).prod_mk hpc)
      fun u => ⟨Metric.mem_ball_self d.𝔐.ha, (endPw_dist S φ hv d u.1 u.2).trans d.hδlt⟩
  exact (continuousOn_endPoint (I := I) (b₀ := x.val.1) (t₀ := t₀) φ).comp_continuous hqc
    fun u => (d.𝔐.good _ (endQw_dist S φ hv d u.1 u.2)).1

/-- The collar of the boundary neighbourhood. -/
def endG : C(↥(endBd S φ hv d) × unitInterval, (boundaryAtlas S φ hv).Regular I) :=
  ⟨endGfun S φ hv d, continuous_endGfun S φ hv d⟩

theorem cylPoint_endG (w : ↥(endBd S φ hv d)) (s : unitInterval) :
    cylPoint S φ hv I (endG S φ hv d (w, s)) =
      endPoint φ I x.val.1 t₀ (endQw S φ hv d w s) := rfl

theorem endG_zero (w : ↥(endBd S φ hv d)) : endG S φ hv d (w, 0) = w.1.val := by
  refine cylPoint_injective S φ hv I ?_
  show endPoint φ I x.val.1 t₀ (endQw S φ hv d w 0) = cylPoint S φ hv I w.1.val
  have hp0 : endPw S φ hv d w 0 = endCz S φ hv x t₀ w.1.val := by
    refine Prod.ext rfl ?_
    show d.δ/2 * ((0:unitInterval):ℝ) = (endCz S φ hv x t₀ w.1.val).2
    rw [endBd_zero S φ hv d w]
    simp
  have hq0 : endQw S φ hv d w 0 = endCz S φ hv x t₀ w.1.val := by
    show (d.𝔐.Ψ 0 (endPw S φ hv d w 0), (endPw S φ hv d w 0).2) = endCz S φ hv x t₀ w.1.val
    rw [hp0, psi_sol S φ d.𝔐 0 (endCz S φ hv x t₀ w.1.val) d.hn0 (w.2.2.trans d.hδb)
      (endBd_zero S φ hv d w).ge (endCz_solves S φ hv d w.1.val w.2.1 w.2.2)]
  rw [hq0]
  exact endPoint_endCoords φ I x.val.1 d.ht₀ _ w.2.1

/-- The distance to the two ends. -/
def endSigma : C((boundaryAtlas S φ hv).Regular I, ℝ) :=
  ⟨fun z => min ((cylPoint S φ hv I z).1.2.val) (1 - (cylPoint S φ hv I z).1.2.val),
    have htc : Continuous fun z : (boundaryAtlas S φ hv).Regular I =>
        (cylPoint S φ hv I z).1.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp
        (continuous_cylPoint S φ hv I)))
    htc.min (continuous_const.sub htc)⟩

theorem endTau_collar (s : unitInterval) : (endTau t₀ (d.δ/2 * (s:ℝ))).val =
    t₀.val + endEps t₀ * (d.δ/2 * (s:ℝ)) :=
  endTau_val d.ht₀ (d.hτs s).1 (by linarith [(d.hτs s).2, d.hδ8])

theorem endSigma_G (w : ↥(endBd S φ hv d)) (s : unitInterval) :
    endSigma S φ hv (I := I) (endG S φ hv d (w, s)) = d.δ/2 * s.1 := by
  have hmin : ∀ c : ℝ, 0 ≤ c → c ≤ 1/2 →
      min (t₀.val + endEps t₀ * c) (1 - (t₀.val + endEps t₀ * c)) = c := by
    intro c hc0 hc
    unfold endEps
    rcases d.ht₀ with h | h
    · rw [if_pos h, h, zero_add, one_mul, min_eq_left (by linarith)]
    · rw [if_neg (by rw [h]; exact one_ne_zero), h, min_eq_right (by linarith)]
      ring
  show min (endTau t₀ (d.δ/2 * (s:ℝ))).val (1 - (endTau t₀ (d.δ/2*(s:ℝ))).val) =
    d.δ/2 * (s:ℝ)
  rw [endTau_collar S φ d]
  exact hmin _ (d.hτs s).1 (by linarith [(d.hτs s).2, d.hδ8])

theorem endSigma_bd : ∀ z ∈ bdSet (boundaryAtlas S φ hv) I, endSigma S φ hv (I := I) z = 0 := by
  intro z hz
  show min ((cylPoint S φ hv I z).1.2.val) (1 - (cylPoint S φ hv I z).1.2.val) = (0:ℝ)
  rcases (mem_bd_iff S φ hv I z).1 hz with h | h <;> rw [h] <;> norm_num

theorem endCz_G (w : ↥(endBd S φ hv d)) (s : unitInterval) :
    endCz S φ hv x t₀ (endG S φ hv d (w, s)) = endQw S φ hv d w s :=
  endCoords_endPoint φ I x.val.1 d.ht₀ (endQw S φ hv d w s)
    (d.𝔐.good _ (endQw_dist S φ hv d w s)).1 (d.hτs s).1
    (by show d.δ/2*(s:ℝ) ≤ 1; linarith [(d.hτs s).2, d.hδ8])

theorem endG_injective : Function.Injective (endG S φ hv d) := by
  rintro ⟨w, s⟩ ⟨w', s'⟩ h
  have hs : d.δ/2 * (s:ℝ) = d.δ/2 * (s':ℝ) := by
    rw [← endSigma_G S φ hv d w s, ← endSigma_G S φ hv d w' s', h]
  have hss : s = s' := Subtype.ext (mul_left_cancel₀ (half_pos d.hδ).ne' hs)
  subst hss
  have hq : endQw S φ hv d w s = endQw S φ hv d w' s := by
    rw [← endCz_G S φ hv d w s, ← endCz_G S φ hv d w' s, h]
  have hrec : ∀ w : ↥(endBd S φ hv d), d.𝔐.Ψ 0 ((endQw S φ hv d w s).1, 0) =
      (endCz S φ hv x t₀ w.1.val).1 := by
    intro w
    have hc0 : ((endCz S φ hv x t₀ w.1.val).1, (0:ℝ)) = endCz S φ hv x t₀ w.1.val :=
      Prod.ext rfl (endBd_zero S φ hv d w).symm
    exact psi_back S φ d.𝔐 (endPw S φ hv d w s) ((endPw_dist S φ hv d w s).trans d.hδlt)
      (by show dist ((endCz S φ hv x t₀ w.1.val).1, (0:ℝ)) (endBase φ I x.val.1) < d.𝔐.b
          rw [hc0]; exact w.2.2.trans d.hδb)
      (by show endEq S φ I x.val.1 t₀ e₀ ((endCz S φ hv x t₀ w.1.val).1, (0:ℝ)) = 0
          rw [hc0]; exact endCz_solves S φ hv d w.1.val w.2.1 w.2.2)
      (endQw_dist S φ hv d w s)
  have hc1 : (endCz S φ hv x t₀ w.1.val).1 = (endCz S φ hv x t₀ w'.1.val).1 := by
    rw [← hrec w, ← hrec w', hq]
  have hc : endCz S φ hv x t₀ w.1.val = endCz S φ hv x t₀ w'.1.val :=
    Prod.ext hc1 ((endBd_zero S φ hv d w).trans (endBd_zero S φ hv d w').symm)
  have hP : cylPoint S φ hv I w.1.val = cylPoint S φ hv I w'.1.val := by
    have a1 : endPoint φ I x.val.1 t₀ (endCz S φ hv x t₀ w.1.val) = cylPoint S φ hv I w.1.val :=
      endPoint_endCoords φ I x.val.1 d.ht₀ _ w.2.1
    have a2 : endPoint φ I x.val.1 t₀ (endCz S φ hv x t₀ w'.1.val) =
        cylPoint S φ hv I w'.1.val :=
      endPoint_endCoords φ I x.val.1 d.ht₀ _ w'.2.1
    rw [← a1, ← a2, hc]
  have hw : w = w' := Subtype.ext (Subtype.ext (cylPoint_injective S φ hv I hP))
  rw [hw]

/-- A collar time inside a given neighbourhood. -/
theorem endG_time (W' : Opens ((boundaryAtlas S φ hv).Regular I))
    (w : ↥(endBd S φ hv d)) (hW : w.1.val ∈ W') :
    ∃ μ : unitInterval, μ ≠ 0 ∧ μ ≠ 1 ∧ 0 < (μ:ℝ) ∧ (μ:ℝ) ≤ 1/2 ∧ endG S φ hv d (w, μ) ∈ W' := by
  have hUμ : IsOpen ((fun s : unitInterval => endG S φ hv d (w, s)) ⁻¹' (W' : Set _)) :=
    W'.isOpen.preimage ((endG S φ hv d).continuous.comp (continuous_const.prod_mk continuous_id))
  have h0U : (0 : unitInterval) ∈ (fun s : unitInterval => endG S φ hv d (w, s)) ⁻¹'
      (W' : Set _) := by
    show endG S φ hv d (w, 0) ∈ W'
    rw [endG_zero S φ hv d w]
    exact hW
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUμ 0 h0U
  let μ : unitInterval := ⟨min (ρ/2) (1/2), le_min (half_pos hρ).le (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have hμpos : 0 < (μ:ℝ) := lt_min (half_pos hρ) (by norm_num)
  have hμhalf : (μ:ℝ) ≤ 1/2 := min_le_right _ _
  refine ⟨μ, fun h => hμpos.ne' (congrArg Subtype.val h), fun h => ?_, hμpos, hμhalf, ?_⟩
  · have h' : (μ:ℝ) = 1 := congrArg Subtype.val h
    linarith
  · refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_0_eq_abs, abs_of_pos hμpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hρ)

end Collar

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
