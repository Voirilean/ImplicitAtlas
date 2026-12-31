import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev

/-!
Sequential weak compactness in Hilbert spaces and classical derivatives along words of
coordinate directions, for `XT3_GW_REG_FAMILY_LIMITS`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology InnerProductSpace ContDiff
open ImplicitAtlas.Full.EL

/-- Sequential weak compactness of bounded sequences in a Hilbert space. -/
theorem exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : ℕ → H) (M : ℝ) (hM : ∀ n, ‖F n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : H, ∀ x : H,
      Tendsto (fun n => ⟪F (φ n), x⟫_ℝ) atTop (𝓝 ⟪G, x⟫_ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  let a : ℕ → ℕ → ℝ := fun n m => ⟪F n, F m⟫_ℝ
  have hc : IsCompact (Set.pi univ fun _ : ℕ => Icc (-(M * M)) (M * M)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have ha : ∀ n, a n ∈ Set.pi univ fun _ : ℕ => Icc (-(M * M)) (M * M) := by
    intro n m _
    have h := abs_real_inner_le_norm (F n) (F m)
    have h' : ‖F n‖ * ‖F m‖ ≤ M * M := mul_le_mul (hM n) (hM m) (norm_nonneg _) hM0
    exact abs_le.1 (h.trans h')
  obtain ⟨L, -, φ, hφ, hL⟩ := hc.tendsto_subseq ha
  refine ⟨φ, hφ, ?_⟩
  let S : Submodule ℝ H :=
    { carrier := {x | CauchySeq fun n => ⟪F (φ n), x⟫_ℝ}
      add_mem' := fun {x y} hx hy => by
        have := CauchySeq.add hx hy
        simpa only [mem_setOf_eq, inner_add_right, Pi.add_def] using this
      zero_mem' := by simpa only [mem_setOf_eq, inner_zero_right] using cauchySeq_const (0 : ℝ)
      smul_mem' := fun c x hx => by
        have := (uniformContinuous_const_smul c).comp_cauchySeq hx
        simpa only [mem_setOf_eq, inner_smul_right, Function.comp_def, smul_eq_mul] using this }
  have hS : IsClosed (S : Set H) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    show CauchySeq _
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / (4 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hb : ∀ l, dist ⟪F (φ l), x⟫_ℝ ⟪F (φ l), y⟫_ℝ ≤ ε / 4 := by
      intro l
      rw [Real.dist_eq, ← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [← dist_eq_norm]
      calc ‖F (φ l)‖ * dist x y ≤ (M + 1) * (ε / (4 * (M + 1))) :=
            mul_le_mul ((hM _).trans (by linarith)) hxy.le dist_nonneg (by linarith)
        _ = ε / 4 := by
            have : M + 1 ≠ 0 := by linarith
            field_simp
            ring
    have h := hN m hm n hn
    have h1 := dist_triangle4 ⟪F (φ m), x⟫_ℝ ⟪F (φ m), y⟫_ℝ ⟪F (φ n), y⟫_ℝ ⟪F (φ n), x⟫_ℝ
    have h2 := hb n
    rw [dist_comm] at h2
    linarith [hb m]
  have hmem : ∀ m, F m ∈ S := by
    intro m
    have : Tendsto (fun n => ⟪F (φ n), F m⟫_ℝ) atTop (𝓝 (L m)) := tendsto_pi_nhds.1 hL m
    exact this.cauchySeq
  have hall : ∀ x, x ∈ S := by
    intro x
    let K := (Submodule.span ℝ (range F)).topologicalClosure
    have hK : K ≤ S :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
        rintro _ ⟨m, rfl⟩; exact hmem m)) hS
    haveI : CompleteSpace K :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hp : (orthogonalProjection K x : H) ∈ S := hK (orthogonalProjection K x).2
    have hq : x - (orthogonalProjection K x : H) ∈ S := by
      have h0 : ∀ n, ⟪F (φ n), x - (orthogonalProjection K x : H)⟫_ℝ = 0 := by
        intro n
        have hFn : F (φ n) ∈ K :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
        exact Submodule.inner_right_of_mem_orthogonal hFn
          (sub_orthogonalProjection_mem_orthogonal x)
      show CauchySeq _
      simp only [h0]
      exact cauchySeq_const (0 : ℝ)
    simpa using S.add_mem hp hq
  choose Λ hΛ using fun x => cauchySeq_tendsto_of_complete (hall x)
  have hlim : Tendsto (fun n x => innerSL ℝ (F (φ n)) x) atTop (𝓝 Λ) :=
    tendsto_pi_nhds.2 fun x => by simpa only [innerSL_apply] using hΛ x
  let Λ' : H →L[ℝ] ℝ := continuousLinearMapOfTendsto (fun n => innerSL ℝ (F (φ n))) hlim
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Λ', fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hΛ x

/-- Classical derivative along a word of coordinate directions; the last letter acts first. -/
def wd : List (Fin 2) → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], g => g
  | d :: w, g => fun x => fderiv ℝ (wd w g) x (planeDir d)

theorem wd_contDiffOn {U : Set PlaneCoord} (hU : IsOpen U) {g : PlaneCoord → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) : ∀ w, ContDiffOn ℝ ∞ (wd w g) U
  | [] => hg
  | _ :: w => ((wd_contDiffOn hU hg w).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

abbrev Word (k : ℕ) := {w : List (Fin 2) // w.length ≤ k}

instance (k : ℕ) : Fintype (Word k) := (List.finite_length_le (Fin 2) k).fintype

theorem sum_words (k : ℕ) (g : List (Fin 2) → ℝ) :
    ∑ j ∈ Finset.range (k + 1), ∑ v : Fin j → Fin 2, g (List.ofFn v) =
      ∑ w : Word k, g w.1 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p hp => (⟨List.ofFn p.2, by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)⟩ : Word k))
    (fun _ _ => Finset.mem_univ _) (fun p _ q _ h => ?_) (fun w _ => ?_) (fun _ _ => rfl)
  · exact List.ofFn_inj'.1 (Subtype.ext_iff.1 h)
  · refine ⟨⟨w.1.length, w.1.get⟩, Finset.mem_sigma.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 w.2), Finset.mem_univ _⟩, ?_⟩
    exact Subtype.ext (List.ofFn_get _)

theorem euclidean_norm_sq {J : Type*} [Fintype J] (v : EuclideanSpace ℝ J) :
    ‖v‖ ^ 2 = ∑ j, v j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [Real.norm_eq_abs, sq_abs]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
