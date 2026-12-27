import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Jets
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Disc
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound.Basic

/-!
# The order zero part of the ordinary row is compact

`Z.ordinary` of any order zero part is determined by the equations on representatives, hence is
the multiplication operator by the coefficient `Z`.  Compactness: a bounded sequence of sources is
glued along the collars (cut off radially on the bubble ends), so that the core sections converge
in `W^{k-1,2}` and the end functions converge on every finite piece of the ends; on the disc of a
bubble end the discs converge by the local sources; far out on a main end the exponential decay of
`Z` makes the tail uniformly small (Pardon, arXiv:1309.2370v6, §B.5, §C.5).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

open MeasureTheory Set Filter Matrix ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
  (incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero)
open scoped ENNReal Topology ContDiff Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : LinearizedDatum ι} {k : ℕ} {δb δm : ℝ}

/-! ### General facts -/

theorem tendsto_pair {a : ℕ → ℕ → ℝ} (h0 : ∀ i j, 0 ≤ a i j)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → a i j < ε) :
    Tendsto (fun p : ℕ × ℕ => a p.1 p.2) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨(N, N), fun p hp => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 _ _)]
  exact hN _ _ hp.1 hp.2

theorem compact_of_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (h : ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun i => T (x (φ i))) :
    IsCompactOperator T := by
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) := by
    refine IsSeqCompact.isCompact fun y hy => ?_
    have h1 : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ dist (y n) (T x) < 1 / (n + 1) := by
      intro n
      obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ :=
        Metric.mem_closure_iff.1 (hy n) (1 / (n + 1)) Nat.one_div_pos_of_nat
      exact ⟨x, by simpa using hx, hz⟩
    choose x hx hd using h1
    obtain ⟨φ, hφ, hc⟩ := h x hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    have hya : Tendsto (fun i => y (φ i)) atTop (𝓝 a) := by
      have h0 : Tendsto (fun i => dist (T (x (φ i))) (y (φ i))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        rw [dist_comm]
        exact (hd (φ i)).le
      exact (tendsto_iff_of_dist h0).1 ha
    exact ⟨a, isClosed_closure.mem_of_tendsto hya (Eventually.of_forall fun i => hy (φ i)), φ, hφ,
      hya⟩
  exact ⟨_, hK, mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun x hx =>
    subset_closure (mem_image_of_mem _ hx)⟩

theorem exists_piece (dir : EndDirection) (N b : ℝ) : ∃ a c : ℝ,
    (CylinderRegion.finite a c).strip ⊆ (dir.region N).strip ∧
    (CylinderRegion.finite a c).period ⊆ (dir.region N).period ∧
    ∀ x ∈ (dir.region N).period, (dir.region N).distance x < b →
      x ∈ (CylinderRegion.finite a c).period := by
  cases dir
  · refine ⟨N, N + b, fun y hy => hy.1, fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩,
      fun x hx hd => ?_⟩
    have h : x 1 - N < b := hd
    exact ⟨hx.1, hx.2.1, hx.2.2, by linarith⟩
  · refine ⟨N - b, N, fun y hy => hy.2, fun y hy => ⟨hy.1, hy.2.1, hy.2.2.2⟩,
      fun x hx hd => ?_⟩
    have h : N - x 1 < b := hd
    exact ⟨hx.1, hx.2.1, by linarith, hx.2.2⟩

theorem region_norm_mono {r : CylinderRegion}
    (hr : volume.restrict r.period ≤ volume.restrict r.strip) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {f : PlaneCoord → ℝ} (hf : ∃ G, HasEndWeakJet r n f G) :
    endSobolevNorm r m f ≤ (chartMultiIndices m).card * endSobolevNorm r n f := by
  obtain ⟨G, hG⟩ := hf
  have hGm : HasEndWeakJet r m f G := fun ab hab => hG ab (idx_mono hmn hab)
  refine (region_jet_norm hr hm hGm).2.trans ?_
  refine (Finset.sum_le_sum fun ab hab =>
    (region_jet_norm hr (hm.trans hmn) hG).1 ab (idx_mono hmn hab)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem region_scalar_le {r : CylinderRegion}
    (hr : volume.restrict r.period ≤ volume.restrict r.strip) (hd : ∀ x ∈ r.strip, 0 ≤ r.distance x)
    {m : ℕ} (hm : 1 ≤ m) {α : PlaneCoord → ℝ} (hα : SmoothOnAll r.strip α) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n ≤ m, ∀ x ∈ r.strip, ‖iteratedFDeriv ℝ n α x‖ ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : PlaneCoord → ι → ℝ, (∀ j, ∃ G, HasEndWeakJet r m (fun x => g x j) G) →
      ∀ i, endSobolevNorm r m (fun x => α x * g x i) ≤ A * endSobolevNormVec r m g := by
  set M : PlaneCoord → Matrix ι ι ℝ := fun x => diagonal fun _ => α x with hM
  have he : ∀ i j : ι, (fun y => M y i j) = if i = j then α else 0 := by
    intro i j
    funext y
    by_cases h : i = j
    · rw [if_pos h, hM, h]
      exact diagonal_apply_eq _ _
    · rw [if_neg h]
      exact diagonal_apply_ne _ h
  have hMs : ∀ i j, SmoothOnAll r.strip (fun x => M x i j) := by
    intro i j n
    rw [he]
    split_ifs
    · exact hα n
    · exact contDiffOn_const
  have hMb : ∀ i j, ∀ n ≤ m, ∀ x ∈ r.strip,
      ‖iteratedFDeriv ℝ n (fun y => M y i j) x‖ ≤ K * Real.exp (-0 * r.distance x) := by
    intro i j n hn x hx
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, he]
    split_ifs
    · exact hb n hn x hx
    · have h00 : (0 : PlaneCoord → ℝ) = fun _ => 0 := rfl
      simp only [h00, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      exact hK
  set A : ℝ := Fintype.card ι * ((chartMultiIndices m).card *
    ((chartMultiIndices m).card * (2 ^ m * K))) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * 2, by positivity, fun g hg i => ?_⟩
  have h := tail_le (r := r) (s := r) hr hr Subset.rfl Subset.rfl (b := 0)
    (fun x hx _ => hx) hm hMs hK le_rfl hd hMb hg
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, ← hA] at h
  have e : (fun x => α x * g x i) = fun x => (M x *ᵥ g x) i := by
    funext x
    rw [hM, mulVec_diagonal]
  rw [e]
  refine (endNorm_le_vec r m (fun x => M x *ᵥ g x) i).trans (h.trans_eq ?_)
  ring

/-! ### The norms of the ordinary row, end by end -/

def srcTerm (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ) (u : OrdinaryTuple L.data)
    (e : L.data.E) : ℝ :=
  match ordinaryEndModel L.data δb δm e with
  | none => chartSobolevNormVec bubbleDisc k 2 (u.2 e)
  | some _ => endSobolevNormVec (L.data.endData e).region k (u.2 e)

def tgtTerm (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ) (η : OrdinaryTuple L.data)
    (e : L.data.E) : ℝ :=
  match ordinaryEndModel L.data δb δm e with
  | none => chartSobolevNormVec bubbleDisc (k - 1) 2 (η.2 e)
  | some δ => endSobolevNormVec (L.data.endData e).region (k - 1)
      (fun y => Real.exp (δ * (L.data.endData e).region.distance y) • η.2 e y)

theorem srcTerm_nonneg (u : OrdinaryTuple L.data) (e : L.data.E) :
    0 ≤ srcTerm L k δb δm u e :=
  ordSummand_nonneg (L := L) (k := k) (δb := δb) (δm := δm) u e

theorem tgtTerm_nonneg (u : OrdinaryTuple L.data) (e : L.data.E) :
    0 ≤ tgtTerm L k δb δm u e :=
  tgtSummand_nonneg (L := L) (k := k) (δb := δb) (δm := δm) u e

theorem model_cases (e : L.data.E) :
    (ordinaryEndModel L.data δb δm e = none ∧
        ∃ J A, (L.data.endData e).spectral = .bubble J A) ∨
      (ordinaryEndModel L.data δb δm e = some δm ∧ ∃ A, (L.data.endData e).spectral = .main A) := by
  cases h : (L.data.endData e).spectral with
  | bubble J A => exact Or.inl ⟨model_bubble L δb δm h, J, A, rfl⟩
  | main A => exact Or.inr ⟨model_main L δb δm h, A, rfl⟩

/-! ### The glued end family -/

/-- The radial cutoff on bubble ends, and one on main ends. -/
def chi (L : LinearizedDatum ι) (δb δm R0 : ℝ) (e : L.data.E) (y : PlaneCoord) : ℝ :=
  match ordinaryEndModel L.data δb δm e with
  | none => cut (L.data.endData e).direction (L.data.endData e).start R0 y
  | some _ => 1

/-- The source expression on an end, cut off far out on bubble ends. -/
def endFam (L : LinearizedDatum ι) (δb δm : ℝ) (R0 : L.data.E → ℝ) (u : OrdinaryTuple L.data)
    (e : L.data.E) (y : PlaneCoord) : ι → ℝ :=
  chi L δb δm (R0 e) e y • ordinarySrcExpr L.data δb δm u e y

theorem chi_eq_one {R0 : ℝ} {e : L.data.E} {y : PlaneCoord}
    (h : (L.data.endData e).region.distance y ≤ R0) : chi L δb δm R0 e y = 1 := by
  unfold chi
  split
  · exact cut_eq_one h
  · rfl

theorem chi_facts (R0 : ℝ) (e : L.data.E) (m : ℕ) :
    SmoothOnAll (L.data.endData e).region.strip (chi L δb δm R0 e) ∧
    (∀ y, chi L δb δm R0 e (y + planeDir 0) = chi L δb δm R0 e y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ m, ∀ x ∈ (L.data.endData e).region.strip,
      ‖iteratedFDeriv ℝ n (chi L δb δm R0 e) x‖ ≤ C := by
  rcases model_cases (δb := δb) (δm := δm) e with ⟨h, -⟩ | ⟨h, -⟩
  · have e1 : chi L δb δm R0 e =
        cut (L.data.endData e).direction (L.data.endData e).start R0 := by
      funext y
      simp only [chi, h]
    rw [e1]
    obtain ⟨hs, hp, C, hC, hb⟩ :=
      cut_decay (L.data.endData e).direction (L.data.endData e).start R0 m
    refine ⟨hs, fun y => ?_, C, hC, fun n hn x hx => (hb n hn x hx).trans
      (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_))⟩
    · have h1 := hp 1 y
      rwa [one_smul] at h1
    · have hd := (Rows.Lifting.mem_strip_iff (L.data.endData e).direction
        (L.data.endData e).start x).1 hx
      linarith
  · have e1 : chi L δb δm R0 e = fun _ => (1 : ℝ) := by
      funext y
      simp only [chi, h]
    rw [e1]
    have h1 := derBdd_exp (L.data.endData e).region.strip (0 : PlaneCoord →L[ℝ] ℝ) 0 m
    simp only [ContinuousLinearMap.zero_apply, add_zero, Real.exp_zero] at h1
    obtain ⟨K, hK, hb⟩ := h1.uniform (fun _ => zero_le_one)
    refine ⟨fun n => contDiffOn_const, fun _ => rfl, K, hK, fun n hn x hx => ?_⟩
    have h2 := hb n hn x hx
    rwa [mul_one] at h2

theorem alpha_facts (hD : L.data.Admissible k δb δm) (R0 : ℝ) (e : L.data.E) (m : ℕ) :
    SmoothOnAll (L.data.endData e).region.strip (fun y => chi L δb δm R0 e y *
      Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y)) ∧
    (∀ y, chi L δb δm R0 e (y + planeDir 0) *
        Real.exp (-(L.data.endWeight δb δm e) *
          (L.data.endData e).region.distance (y + planeDir 0)) =
      chi L δb δm R0 e y *
        Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ m, ∀ x ∈ (L.data.endData e).region.strip,
      ‖iteratedFDeriv ℝ n (fun y => chi L δb δm R0 e y *
        Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y)) x‖ ≤ C := by
  obtain ⟨hs, hp, C, hC, hb⟩ := chi_facts (L := L) (δb := δb) (δm := δm) R0 e m
  obtain ⟨σ, -, hdist, -, -, -⟩ :=
    region_affine (L.data.endData e).direction (L.data.endData e).start
  have hU := (L.data.endData e).region.isOpen_strip
  set w := L.data.endWeight δb δm e with hw
  have hw0 : 0 < w := weight_pos hD e
  set Lc : PlaneCoord →L[ℝ] ℝ := (-w * σ) • EuclideanSpace.proj (1 : Fin 2) with hLc
  have hexp : (fun y => Real.exp (-w * (L.data.endData e).region.distance y)) =
      fun y => Real.exp (Lc y + w * σ * (L.data.endData e).start) := by
    funext y
    have h1 : (L.data.endData e).region.distance y = σ * (y 1 - (L.data.endData e).start) :=
      hdist y
    have h2 : Lc y = -w * σ * y 1 := by simp [hLc]
    rw [h1, h2]
    congr 1
    ring
  have hes : SmoothOnAll (L.data.endData e).region.strip
      (fun y => Real.exp (-w * (L.data.endData e).region.distance y)) := fun n => by
    rw [hexp]
    exact (Real.contDiff_exp.comp (Lc.contDiff.add contDiff_const)).contDiffOn
  have heb : DerBdd (L.data.endData e).region.strip
      (fun y => Real.exp (-w * (L.data.endData e).region.distance y)) m
      (fun y => Real.exp (-w * (L.data.endData e).region.distance y)) := by
    rw [hexp]
    exact derBdd_exp _ Lc _ m
  have hcb : DerBdd (L.data.endData e).region.strip (fun _ => (1 : ℝ)) m
      (chi L δb δm R0 e) := fun n hn => ⟨C, hC, fun x hx => by
    rw [mul_one]
    exact hb n hn x hx⟩
  have hprod := DerBdd.mul hU hs hes (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
    hcb heb
  obtain ⟨K, hK, hKb⟩ := hprod.uniform
    (fun _ => mul_nonneg zero_le_one (Real.exp_pos _).le)
  refine ⟨fun n => (hs n).mul (hes n), fun y => ?_, K, hK, fun n hn x hx =>
    (hKb n hn x hx).trans (mul_le_of_le_one_right hK ?_)⟩
  · have h1 := (L.data.endData e).region.distance_add_period y 1
    rw [one_smul] at h1
    rw [hp y, h1]
  · have hd := (Rows.Lifting.mem_strip_iff (L.data.endData e).direction
      (L.data.endData e).start x).1 hx
    rw [one_mul, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.2 (mul_nonneg hw0.le hd.le)

theorem endFam_eq (R0 : L.data.E → ℝ) (u : OrdinaryTuple L.data) (e : L.data.E) (i : ι) :
    (fun y => endFam L δb δm R0 u e y i) = fun y =>
      chi L δb δm (R0 e) e y * (incSrcRep L.data δb δm u).2.1 e i +
        (chi L δb δm (R0 e) e y * Real.exp (-(L.data.endWeight δb δm e) *
          (L.data.endData e).region.distance y)) * (incSrcRep L.data δb δm u).2.2 e y i := by
  funext y
  have h := congrFun (srcEndExpr_incSrcRep (D := L.data) (δb := δb) (δm := δm) u e) y
  unfold endFam
  rw [← h]
  unfold srcEndExpr
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The two parts of the glued family, with their norms. -/
theorem endFam_bound (hD : L.data.Admissible k δb δm) (R0 : L.data.E → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (e : L.data.E) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : OrdinaryTuple L.data,
      incSrcRep L.data δb δm u ∈ srcSections L.data k δb δm →
      srcNorm L.data k (incSrcRep L.data δb δm u) ≤ S →
      IsEndSobolevVec (L.data.endData e).region k (endFam L δb δm R0 u e) ∧
        endSobolevNormVec (L.data.endData e).region k (endFam L δb δm R0 u e) ≤ B := by
  have hk : 1 ≤ k := order_one hD
  obtain ⟨hs, hp, C, hC, hb⟩ := alpha_facts hD (R0 e) e k
  have hd : ∀ x ∈ (L.data.endData e).region.strip, 0 ≤ (L.data.endData e).region.distance x :=
    fun x hx => ((Rows.Lifting.mem_strip_iff (L.data.endData e).direction
      (L.data.endData e).start x).1 hx).le
  obtain ⟨A, hA, hAb⟩ := region_scalar_le (ι := ι)
    (period_le_strip (L.data.endData e).direction (L.data.endData e).start) hd hk hs hC hb
  obtain ⟨hcs, hcp, Cc, hCc, hcb⟩ :=
    cut_decay (L.data.endData e).direction (L.data.endData e).start (R0 e) k
  have hcut : IsEndSobolev (L.data.endData e).region k
      (cut (L.data.endData e).direction (L.data.endData e).start (R0 e)) :=
    end_decay (dir := (L.data.endData e).direction) (N := (L.data.endData e).start) hk hcs hCc
      one_pos hcb (fun y _ => by
        have h1 := hcp 1 y
        rwa [one_smul] at h1)
  set N0 := endSobolevNorm (L.data.endData e).region k
    (cut (L.data.endData e).direction (L.data.endData e).start (R0 e)) with hN0
  have hN00 : 0 ≤ N0 := endNorm_nonneg _ _ _
  refine ⟨Fintype.card ι * (S * N0 + A * S), by positivity, fun u hu hn => ?_⟩
  set c := (incSrcRep L.data δb δm u).2.1 e with hc
  set ρ := (incSrcRep L.data δb δm u).2.2 e with hρ
  have hρm : IsEndSobolevVec (L.data.endData e).region k ρ := hu.2.2.1 e
  have hsum : (∑ i, |c i|) + endSobolevNormVec (L.data.endData e).region k ρ ≤ S := by
    refine le_trans ?_ hn
    unfold srcNorm
    refine le_trans (Finset.single_le_sum (f := fun e =>
      (∑ i, |(incSrcRep L.data δb δm u).2.1 e i|) +
        endSobolevNormVec (L.data.endData e).region k ((incSrcRep L.data δb δm u).2.2 e))
      (fun e _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (endVecNorm_nonneg _ _ _)) (Finset.mem_univ e)) (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _))
  have hci : ∀ i, |c i| ≤ S := fun i =>
    (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right (endVecNorm_nonneg _ _ _)).trans hsum)
  have hρS : endSobolevNormVec (L.data.endData e).region k ρ ≤ S :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hsum
  have h1 : ∀ i, IsEndSobolev (L.data.endData e).region k
      (fun y => chi L δb δm (R0 e) e y * c i) ∧
      endSobolevNorm (L.data.endData e).region k (fun y => chi L δb δm (R0 e) e y * c i) ≤
        S * N0 := by
    intro i
    rcases model_cases (δb := δb) (δm := δm) e with ⟨h, -⟩ | ⟨h, -⟩
    · have e1 : (fun y => chi L δb δm (R0 e) e y * c i) = fun y =>
          c i * cut (L.data.endData e).direction (L.data.endData e).start (R0 e) y := by
        funext y
        simp only [chi, h]
        ring
      rw [e1]
      refine ⟨endSobolev_smul (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) hk _ hcut, ?_⟩
      refine (endNorm_smul (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) hk _ hcut).le.trans ?_
      exact mul_le_mul_of_nonneg_right (hci i) hN00
    · have hc0 : c = 0 := by
        rw [hc]
        simp only [incSrcRep, h]
      have e1 : (fun y => chi L δb δm (R0 e) e y * c i) = fun _ => (0 : ℝ) := by
        funext y
        rw [hc0, Pi.zero_apply, mul_zero]
      rw [e1]
      refine ⟨endSobolev_zero (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start), ?_⟩
      exact (endNorm_zero (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) hk).le.trans (mul_nonneg hS hN00)
  have h2 : ∀ i, IsEndSobolev (L.data.endData e).region k
      (fun y => (chi L δb δm (R0 e) e y * Real.exp (-(L.data.endWeight δb δm e) *
        (L.data.endData e).region.distance y)) * ρ y i) := fun i =>
    end_mul (dir := (L.data.endData e).direction) (N := (L.data.endData e).start) hk hs hC hb
      (fun y _ => hp y) (hρm i)
  have h3 : ∀ i, IsEndSobolev (L.data.endData e).region k
      (fun y => endFam L δb δm R0 u e y i) := by
    intro i
    rw [endFam_eq]
    exact endSobolev_add (dir := (L.data.endData e).direction)
      (N := (L.data.endData e).start) hk (h1 i).1 (h2 i)
  refine ⟨h3, ?_⟩
  have h4 : ∀ i, endSobolevNorm (L.data.endData e).region k
      (fun y => endFam L δb δm R0 u e y i) ≤ S * N0 + A * S := by
    intro i
    rw [endFam_eq]
    refine (endNorm_add_le (dir := (L.data.endData e).direction)
      (N := (L.data.endData e).start) hk (h1 i).1 (h2 i)).trans (add_le_add (h1 i).2 ?_)
    exact (hAb ρ (fun j => (hρm j).2) i).trans (mul_le_mul_of_nonneg_left hρS hA)
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The order zero part is the multiplication operator -/

theorem zeroOrder_unique (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm) (Zp : ZeroOrderPart L k δb δm R)
    (Zo : R.XsOrd →L[ℝ] R.XtOrd)
    (hZ : ∀ x u, R.relSOrd x u → R.relTOrd (Zo x) (ordImg L δb δm u)) : Zp.ordinary = Zo := by
  refine ContinuousLinearMap.ext fun x => R.incT_injective ?_
  obtain ⟨u, hu⟩ := R.classSOrd.exists_rep x
  obtain ⟨η, hη⟩ := R.classTOrd.exists_rep (Zp.ordinary x)
  have himg := Zp.actsOnRepresentatives.1 x u η hu hη
  have h := R.classTW.rel_add _ _ _ _ (R.incT_rep _ _ hη)
    (R.classTW.rel_smul (-1) _ _ (R.incT_rep _ _ (hZ x u hu)))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  set d := incTgtRep L.data η - incTgtRep L.data (ordImg L δb δm u) with hd
  have hmem := R.classTW.rep_mem _ _ h
  have hk1 : 1 ≤ k - 1 := order_pred_one_le hD
  have hcore : ∀ a i, chartSobolevNorm (L.data.puncturedCore a) (k - 1) 2
      (fun y => d.1 a y i) = 0 := by
    intro a i
    refine chartNorm_ae_zero (hD.isOpen_puncturedCore a) _ ?_
    have hsub : L.data.puncturedCore a ⊆ L.data.puncturedTarget a := fun y hy =>
      ⟨puncturedCore_target a hy, hy.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (himg.1 a)] with y hy
    show (incTgtRep L.data η).1 a y i - (incTgtRep L.data (ordImg L δb δm u)).1 a y i = 0
    rw [hy]
    exact sub_self _
  have hend : ∀ e i, endSobolevNorm (L.data.endData e).region (k - 1)
      (fun y => tgtWeighted L.data δb δm d e y i) = 0 := by
    intro e i
    refine endNorm_ae_zero (dir := (L.data.endData e).direction)
      (N := (L.data.endData e).start) hk1 (hmem.2.1 e i).1 ?_
    have hz : ∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip, d.2 e y = 0 := by
      filter_upwards [himg.2 e,
        ae_restrict_mem (L.data.endData e).region.isOpen_strip.measurableSet] with y hy hm
      show (incTgtRep L.data η).2 e y - (incTgtRep L.data (ordImg L δb δm u)).2 e y = 0
      rw [incTgt_ordImg L δb δm u e hm, hy, sub_self]
    filter_upwards [ae_mono (period_le_strip (L.data.endData e).direction
      (L.data.endData e).start) hz] with y hy
    show (Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
      d.2 e y) i = 0
    rw [hy, smul_zero, Pi.zero_apply]
  have h0 : tgtNorm L.data k δb δm d = 0 := by
    have h1 : L.data.puncturedSobolevNorm (k - 1) 2 d.1 = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => hcore a i
    have h2 : ∀ e : L.data.E, endSobolevNormVec (L.data.endData e).region (k - 1)
        (tgtWeighted L.data δb δm d e) = 0 := fun e => Finset.sum_eq_zero fun i _ => hend e i
    unfold tgtNorm
    rw [h1, zero_add]
    exact Finset.sum_eq_zero fun e _ => h2 e
  have hn := R.classTW.norm_rep _ _ h
  rw [h0, norm_eq_zero, sub_eq_zero] at hn
  exact hn

/-! ### Compactness -/

set_option maxHeartbeats 1600000 in
theorem cauchy_subseq (hD : L.data.Admissible k δb δm) (hdec : L.endDecay)
    (R : ComparisonRealization L.data k δb δm) (Zo : R.XsOrd →L[ℝ] R.XtOrd)
    (hZ : ∀ x u, R.relSOrd x u → R.relTOrd (Zo x) (ordImg L δb δm u))
    (x : ℕ → R.XsOrd) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun i => Zo (x (φ i)) := by
  have hk : 1 ≤ k := order_one hD
  have hk1 : 1 ≤ k - 1 := order_pred_one_le hD
  choose u hu using fun n => R.classSOrd.exists_rep (x n)
  have hus := fun n => R.classSOrd.rep_mem _ _ (hu n)
  have hun : ∀ n, ordinarySrcNorm L.data k δb δm (u n) ≤ 1 := fun n => by
    rw [← R.classSOrd.norm_rep _ _ (hu n)]
    exact hx n
  have hsplit : ∀ n, L.data.puncturedSobolevNorm k 2 (u n).1 ≤ 1 ∧
      ∀ e, srcTerm L k δb δm (u n) e ≤ 1 := by
    intro n
    have h3 : L.data.puncturedSobolevNorm k 2 (u n).1 + ∑ e, srcTerm L k δb δm (u n) e ≤ 1 :=
      hun n
    have h4 := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) =>
      srcTerm_nonneg (L := L) (k := k) (δb := δb) (δm := δm) (u n) e
    have h6 : 0 ≤ L.data.puncturedSobolevNorm k 2 (u n).1 :=
      Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _
    refine ⟨by linarith, fun e => ?_⟩
    have h5 := Finset.single_le_sum (f := fun e => srcTerm L k δb δm (u n) e)
      (fun e _ => srcTerm_nonneg (u n) e) (Finset.mem_univ e)
    linarith
  have hincS : ∀ n, incSrcRep L.data δb δm (u n) ∈ srcSections L.data k δb δm ∧
      srcNorm L.data k (incSrcRep L.data δb δm (u n)) ≤ ‖R.incS‖ := by
    intro n
    have h := R.incS_rep _ _ (hu n)
    refine ⟨R.classSW.rep_mem _ _ h, ?_⟩
    rw [← R.classSW.norm_rep _ _ h]
    exact (R.incS.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n))
  have hcol : ∀ e : L.data.E, ∃ w : ℝ,
      ∀ y ∈ (L.data.endData e).collar, (L.data.endData e).region.distance y < w := by
    intro e
    obtain ⟨w, ε, -, -, -, hrest⟩ := (hD.ends e).collar_gluing
    obtain ⟨hc, -⟩ := hrest
    refine ⟨w, fun y hy => ?_⟩
    rw [hc] at hy
    exact hy.2
  choose w hwc using hcol
  set R0 : L.data.E → ℝ := fun e => max (w e) 1 with hR0
  choose B hB0 hB using fun e => endFam_bound (L := L) hD R0 ‖R.incS‖ (norm_nonneg _) e
  set C : ℝ := 1 + ∑ e, B e with hC
  have hBC : ∀ e, B e ≤ C := fun e =>
    (Finset.single_le_sum (fun e _ => hB0 e) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h1C : (1 : ℝ) ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hB0 e)
  have hfmem : ∀ n e, IsEndSobolevVec (L.data.endData e).region k
      (endFam L δb δm R0 (u n) e) := fun n e => (hB e _ (hincS n).1 (hincS n).2).1
  have hfcomp : ∀ n e, ∀ᵐ y ∂(volume.restrict (L.data.endData e).collar),
      (u n).1 (L.data.endData e).chartIdx ((L.data.endData e).change y) =
        ((L.data.endData e).srcFrame y).mulVec (endFam L δb δm R0 (u n) e y) := by
    intro n e
    filter_upwards [(hus n).2.2 e,
      ae_restrict_mem (L.data.endData e).isOpen_collar.measurableSet] with y hy hm
    have h1 : chi L δb δm (R0 e) e y = 1 := chi_eq_one ((hwc e y hm).le.trans (le_max_left _ _))
    rw [hy]
    unfold endFam
    rw [h1, one_smul]
  have hsb : ∀ n, L.data.puncturedSobolevNorm k 2 (u n).1 ≤ C := fun n =>
    (hsplit n).1.trans h1C
  have hfb : ∀ n e, endSobolevNormVec (L.data.endData e).region k
      (endFam L δb δm R0 (u n) e) ≤ C := fun n e =>
    (hB e _ (hincS n).1 (hincS n).2).2.trans (hBC e)
  have hDo : IsOpen bubbleDisc := Metric.isOpen_ball
  have hDc : IsCompact (closure bubbleDisc) :=
    (Metric.isBounded_ball (x := (0 : PlaneCoord)) (r := 1)).isCompact_closure
  have hbub : ∀ e, ordinaryEndModel L.data δb δm e = none → ∀ n,
      IsChartSobolevVec bubbleDisc k 2 ((u n).2 e) ∧
        chartSobolevNormVec bubbleDisc k 2 ((u n).2 e) ≤ 1 := by
    intro e he n
    have h1 := (hus n).2.1 e
    simp only [he] at h1
    refine ⟨h1.1, ?_⟩
    have h2 := (hsplit n).2 e
    simp only [srcTerm, he] at h2
    exact h2
  have hloc : ∀ t : {e : L.data.E // ordinaryEndModel L.data δb δm e = none},
      ∀ z ∈ closure bubbleDisc, Glue.LocalSource k bubbleDisc (fun n => (u n).2 t.1) z := by
    intro t z hz
    refine disc_source hD (s := fun n => (u n).1) (f := fun n e => endFam L δb δm R0 (u n) e)
      (C := C) (fun n => (hus n).1) hfmem hfcomp hsb hfb t.1 (fun n => (u n).2 t.1) 1
      (fun n => (hbub t.1 t.2 n).1) (fun n => (hbub t.1 t.2 n).2) (fun n y _ h1 => ?_) z hz
    have h2 : chi L δb δm (R0 t.1) t.1 y = 1 := chi_eq_one (h1.trans (le_max_right _ _))
    unfold endFam
    beta_reduce
    rw [h2, one_smul]
    simp only [ordinarySrcExpr, t.2]
  obtain ⟨φ1, hφ1, hdisc⟩ := Glue.exists_cauchy_subseq hk
    (fun _ : {e : L.data.E // ordinaryEndModel L.data δb δm e = none} => bubbleDisc)
    (fun _ => hDo) (fun _ => hDc) (fun t n => (u n).2 t.1) hloc
  obtain ⟨φ2, hφ2, hcore, hends⟩ := Glue.proved ι L.data k δb δm hD (fun n => (u (φ1 n)).1)
    (fun n e => endFam L δb δm R0 (u (φ1 n)) e) C (fun n => (hus _).1) (fun n => hfmem _)
    (fun n => hfcomp _) (fun n => hsb _) (fun n => hfb _)
  set φ : ℕ → ℕ := fun n => φ1 (φ2 n) with hφ
  refine ⟨φ, hφ1.comp hφ2, ?_⟩
  have hrel : ∀ i j, R.relSOrd (x (φ i) - x (φ j)) (u (φ i) - u (φ j)) := by
    intro i j
    have h := R.classSOrd.rel_add _ _ _ _ (hu (φ i))
      (R.classSOrd.rel_smul (-1) _ _ (hu (φ j)))
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have hdiff : ∀ i j, u (φ i) - u (φ j) ∈ ordinarySrcSections L.data k δb δm := fun i j =>
    R.classSOrd.rep_mem _ _ (hrel i j)
  have hdist : ∀ i j, dist (Zo (x (φ i))) (Zo (x (φ j))) =
      L.data.puncturedSobolevNorm (k - 1) 2 (ordImg L δb δm (u (φ i) - u (φ j))).1 +
        ∑ e, tgtTerm L k δb δm (ordImg L δb δm (u (φ i) - u (φ j))) e := by
    intro i j
    rw [dist_eq_norm, ← map_sub]
    exact R.classTOrd.norm_rep _ _ (hZ _ _ (hrel i j))
  have hT1 : Tendsto (fun p : ℕ × ℕ => L.data.puncturedSobolevNorm (k - 1) 2
      (ordImg L δb δm (u (φ p.1) - u (φ p.2))).1) atTop (𝓝 0) := by
    have hcoreB : ∀ a : L.data.A, ∃ A : ℝ, 0 ≤ A ∧ ∀ g : PlaneCoord → ι → ℝ,
        IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2 g →
        chartSobolevNormVec (L.data.puncturedCore a) (k - 1) 2 (fun y => L.coreZ a y *ᵥ g y) ≤
          A * chartSobolevNormVec (L.data.puncturedCore a) (k - 1) 2 g := by
      intro a
      have hb : ∀ p : ι × ι, ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ k, ∀ x ∈ L.data.puncturedCore a,
          ‖iteratedFDeriv ℝ m (fun y => L.coreZ a y p.1 p.2) x‖ ≤ K := fun p =>
        coreZ_bound hD a p.1 p.2
      choose K hK hKb using hb
      have hK0 : 0 ≤ ∑ p, K p := Finset.sum_nonneg fun p _ => hK p
      refine ⟨_, ?_, fun g hg => chart_matrix_le (hD.isOpen_puncturedCore a) hk1
        (M := L.coreZ a)
        (fun i j m => (coreZ_smooth hD a i j m).mono (puncturedCore_target a)) hK0
        (fun i j n hn y hy => (hKb (i, j) n (hn.trans (Nat.sub_le _ _)) y hy).trans
          (Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ (i, j)))) hg⟩
      positivity
    choose Ac hAc0 hAc using hcoreB
    have hbound : ∀ i j, L.data.puncturedSobolevNorm (k - 1) 2
        (ordImg L δb δm (u (φ i) - u (φ j))).1 ≤
        (∑ a, Ac a) * L.data.puncturedSobolevNorm (k - 1) 2 ((u (φ i)).1 - (u (φ j)).1) := by
      intro i j
      unfold CylindricalEllipticData.puncturedSobolevNorm
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hg : IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2
          ((u (φ i) - u (φ j)).1 a) := fun c =>
        chartSobolev_mono (Nat.sub_le _ _) ((hdiff i j).1.2 a c)
      refine (hAc a _ hg).trans (mul_le_mul_of_nonneg_right ?_
        (sobolevNormVec_nonneg _ _ _))
      exact Finset.single_le_sum (fun a _ => hAc0 a) (Finset.mem_univ a)
    have hlim := (tendsto_pair (a := fun i j => L.data.puncturedSobolevNorm (k - 1) 2
      ((u (φ i)).1 - (u (φ j)).1))
      (fun _ _ => Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _) hcore).const_mul
      (∑ a, Ac a)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _)
      (fun p => hbound p.1 p.2) hlim
  have hT2 : ∀ e, Tendsto (fun p : ℕ × ℕ =>
      tgtTerm L k δb δm (ordImg L δb δm (u (φ p.1) - u (φ p.2))) e) atTop (𝓝 0) := by
    intro e
    refine tendsto_pair (a := fun i j =>
      tgtTerm L k δb δm (ordImg L δb δm (u (φ i) - u (φ j))) e)
      (fun _ _ => tgtTerm_nonneg _ _) fun ε hε => ?_
    rcases model_cases (δb := δb) (δm := δm) e with ⟨he, J, A, hsp⟩ | ⟨he, A, hsp⟩
    · have hbc := (bubbleCoeff_spec L hsp).1
      have hb : ∀ p : ι × ι, ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ k, ∀ x ∈ bubbleDisc,
          ‖iteratedFDeriv ℝ m (fun y => bubbleCoeff L e y p.1 p.2) x‖ ≤ K := fun p =>
        (bounded_on_disc (hbc p.1 p.2) k).2
      choose K hK hKb using hb
      have hK0 : 0 ≤ ∑ p, K p := Finset.sum_nonneg fun p _ => hK p
      set Ab : ℝ := Fintype.card ι * ((chartMultiIndices (k - 1)).card *
        ((chartMultiIndices (k - 1)).card * (2 ^ (k - 1) * ∑ p, K p))) with hAb
      have hAb0 : 0 ≤ Ab := by positivity
      obtain ⟨N, hN⟩ := hdisc ⟨e, he⟩ (ε / (Ab + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun i j hi hj => ?_⟩
      have h1 := hN (φ2 i) (φ2 j) (hi.trans (hφ2.id_le i)) (hj.trans (hφ2.id_le j))
      have hg : IsChartSobolevVec bubbleDisc (k - 1) 2 ((u (φ i) - u (φ j)).2 e) := by
        have h2 := (hdiff i j).2.1 e
        simp only [he] at h2
        exact fun c => chartSobolev_mono (Nat.sub_le _ _) (h2.1 c)
      have h3 : tgtTerm L k δb δm (ordImg L δb δm (u (φ i) - u (φ j))) e ≤
          Ab * chartSobolevNormVec bubbleDisc (k - 1) 2 ((u (φ i) - u (φ j)).2 e) := by
        have e1 : (ordImg L δb δm (u (φ i) - u (φ j))).2 e = fun y =>
            bubbleCoeff L e y *ᵥ (u (φ i) - u (φ j)).2 e y := by
          funext y
          simp only [ordImg, he]
        have e2 : tgtTerm L k δb δm (ordImg L δb δm (u (φ i) - u (φ j))) e =
            chartSobolevNormVec bubbleDisc (k - 1) 2
              ((ordImg L δb δm (u (φ i) - u (φ j))).2 e) := by
          simp only [tgtTerm, he]
        rw [e2, e1]
        exact chart_matrix_le hDo hk1 (M := bubbleCoeff L e)
          (fun a b => (bounded_on_disc (hbc a b) k).1) hK0
          (fun a b n hn y hy => (hKb (a, b) n (hn.trans (Nat.sub_le _ _)) y hy).trans
            (Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ (a, b)))) hg
      have h4 : chartSobolevNormVec bubbleDisc (k - 1) 2 ((u (φ i) - u (φ j)).2 e) <
          ε / (Ab + 1) := h1
      refine h3.trans_lt ?_
      calc Ab * chartSobolevNormVec bubbleDisc (k - 1) 2 ((u (φ i) - u (φ j)).2 e)
          ≤ Ab * (ε / (Ab + 1)) := mul_le_mul_of_nonneg_left h4.le hAb0
        _ < (Ab + 1) * (ε / (Ab + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by linarith))
        _ = ε := by field_simp
    · have hw : L.data.endWeight δb δm e = δm := by
        unfold CylindricalEllipticData.endWeight
        rw [hsp]
        rfl
      have hU := (L.data.endData e).region.isOpen_strip
      have hd : ∀ x ∈ (L.data.endData e).region.strip,
          0 ≤ (L.data.endData e).region.distance x := fun x hx =>
        ((Rows.Lifting.mem_strip_iff (L.data.endData e).direction
          (L.data.endData e).start x).1 hx).le
      obtain ⟨σ, -, hdist', -, -, -⟩ :=
        region_affine (L.data.endData e).direction (L.data.endData e).start
      set Lc : PlaneCoord →L[ℝ] ℝ := (δm * σ) • EuclideanSpace.proj (1 : Fin 2) with hLc
      have hexp : (fun y => Real.exp (δm * (L.data.endData e).region.distance y)) =
          fun y => Real.exp (Lc y + -(δm * σ * (L.data.endData e).start)) := by
        funext y
        have h1 : (L.data.endData e).region.distance y =
            σ * (y 1 - (L.data.endData e).start) := hdist' y
        have h2 : Lc y = δm * σ * y 1 := by simp [hLc]
        rw [h1, h2]
        congr 1
        ring
      have hes : SmoothOnAll (L.data.endData e).region.strip
          (fun y => Real.exp (δm * (L.data.endData e).region.distance y)) := fun n => by
        rw [hexp]
        exact (Real.contDiff_exp.comp (Lc.contDiff.add contDiff_const)).contDiffOn
      have heb : DerBdd (L.data.endData e).region.strip
          (fun y => Real.exp (δm * (L.data.endData e).region.distance y)) k
          (fun y => Real.exp (δm * (L.data.endData e).region.distance y)) := by
        rw [hexp]
        exact derBdd_exp _ Lc _ k
      have hZd : ∀ p : ι × ι, ∃ C ν : ℝ, 0 ≤ C ∧ δm < ν ∧
          ∀ m ≤ k, ∀ x ∈ (L.data.endData e).region.strip,
            ‖iteratedFDeriv ℝ m (fun y => (L.ends e).Z y p.1 p.2) x‖ ≤
              C * Real.exp (-ν * (L.data.endData e).region.distance x) := fun p => by
        have h := Z_decay hD hdec e p.1 p.2
        rwa [hw] at h
      choose Cz ν hCz hν hZb using hZd
      set μ : ℝ := (1 + ∑ p, (ν p - δm)⁻¹)⁻¹ with hμ
      have hinv : ∀ p, 0 ≤ (ν p - δm)⁻¹ := fun p => (inv_pos.2 (sub_pos.2 (hν p))).le
      have hμ0 : 0 < μ :=
        inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => hinv p))
      have hμp : ∀ p, μ ≤ ν p - δm := by
        intro p
        have h1 : (ν p - δm)⁻¹ ≤ 1 + ∑ q, (ν q - δm)⁻¹ :=
          (Finset.single_le_sum (f := fun q => (ν q - δm)⁻¹) (fun q _ => hinv q)
            (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
        have h2 := inv_anti₀ (inv_pos.2 (sub_pos.2 (hν p))) h1
        rwa [inv_inv] at h2
      have hZK : ∀ p : ι × ι, ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ k, ∀ x ∈ (L.data.endData e).region.strip,
          ‖iteratedFDeriv ℝ m (fun y => Real.exp (δm * (L.data.endData e).region.distance y) *
            (L.ends e).Z y p.1 p.2) x‖ ≤
              K * Real.exp (-μ * (L.data.endData e).region.distance x) := by
        intro p
        have hzb : DerBdd (L.data.endData e).region.strip
            (fun y => Real.exp (-(ν p) * (L.data.endData e).region.distance y)) k
            (fun y => (L.ends e).Z y p.1 p.2) := fun m hm => ⟨Cz p, hCz p, fun x hx =>
          hZb p m hm x hx⟩
        have hprod := DerBdd.mul hU hes (Z_smooth e p.1 p.2) (fun _ => (Real.exp_pos _).le)
          (fun _ => (Real.exp_pos _).le) heb hzb
        obtain ⟨K, hK, hKb⟩ := hprod.uniform
          (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        refine ⟨K, hK, fun m hm x hx => (hKb m hm x hx).trans
          (mul_le_mul_of_nonneg_left ?_ hK)⟩
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 := mul_le_mul_of_nonneg_right (hμp p) (hd x hx)
        linarith
      choose K hK hKb using hZK
      have hK0 : 0 ≤ ∑ p, K p := Finset.sum_nonneg fun p _ => hK p
      set Zw : PlaneCoord → Matrix ι ι ℝ := fun y =>
        Real.exp (δm * (L.data.endData e).region.distance y) • (L.ends e).Z y with hZw
      have hZws : ∀ a b, SmoothOnAll (L.data.endData e).region.strip (fun y => Zw y a b) :=
        fun a b n => (hes n).mul (Z_smooth e a b n)
      have hZwb : ∀ a b, ∀ n ≤ k - 1, ∀ x ∈ (L.data.endData e).region.strip,
          ‖iteratedFDeriv ℝ n (fun y => Zw y a b) x‖ ≤
            (∑ p, K p) * Real.exp (-μ * (L.data.endData e).region.distance x) := by
        intro a b n hn y hy
        exact (hKb (a, b) n (hn.trans (Nat.sub_le _ _)) y hy).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ (a, b))) (Real.exp_pos _).le)
      set At : ℝ := Fintype.card ι * ((chartMultiIndices (k - 1)).card *
        ((chartMultiIndices (k - 1)).card * (2 ^ (k - 1) * ∑ p, K p))) with hAt
      have hAt0 : 0 ≤ At := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg zero_le_two _) hK0)))
      set Q : ℝ := Fintype.card ι * ((chartMultiIndices (k - 1)).card * (C + C)) with hQ
      have hsmall : Tendsto (fun b : ℝ => At * (Real.exp (-μ * b) * Q)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun b : ℝ => Real.exp (-μ * b)) atTop (𝓝 0) := by
          have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hμ0)
          refine h2.congr fun b => ?_
          rw [neg_mul]
          rfl
        have h3 := (h1.mul_const Q).const_mul At
        rwa [zero_mul, mul_zero] at h3
      obtain ⟨b, hb⟩ := (hsmall.eventually (gt_mem_nhds (half_pos hε))).exists
      obtain ⟨a, c, hsr, hsp', hsb'⟩ :=
        exists_piece (L.data.endData e).direction (L.data.endData e).start b
      have hAt1 : 0 < 2 * (At + 1) := by linarith
      obtain ⟨N, hN⟩ := hends e a c hsr (ε / (2 * (At + 1))) (div_pos hε hAt1)
      refine ⟨N, fun i j hi hj => ?_⟩
      set F : ℕ → PlaneCoord → ι → ℝ := fun n => endFam L δb δm R0 (u (φ n)) e with hF
      set g : PlaneCoord → ι → ℝ := F i - F j with hg
      have hfin : endSobolevNormVec (CylinderRegion.finite a c) (k - 1) g <
          ε / (2 * (At + 1)) := hN i j hi hj
      have hgk : ∀ q, IsEndSobolev (L.data.endData e).region k (fun y => g y q) := fun q =>
        endSobolev_sub (dir := (L.data.endData e).direction) (N := (L.data.endData e).start) hk
          (hfmem (φ i) e q) (hfmem (φ j) e q)
      have hgj : ∀ q, ∃ G, HasEndWeakJet (L.data.endData e).region (k - 1) (fun y => g y q) G :=
        fun q => (endSobolev_mono (Nat.sub_le _ _) (hgk q)).2
      have hgQ : endSobolevNormVec (L.data.endData e).region (k - 1) g ≤ Q := by
        have h1 : ∀ q, endSobolevNorm (L.data.endData e).region (k - 1) (fun y => g y q) ≤
            (chartMultiIndices (k - 1)).card * (C + C) := by
          intro q
          refine (region_norm_mono (period_le_strip (L.data.endData e).direction
            (L.data.endData e).start) hk1 (Nat.sub_le _ _) (hgk q).2).trans
            (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          have e1 : (fun y => g y q) = fun y => F i y q + (-1) * F j y q := by
            funext y
            show F i y q - F j y q = F i y q + (-1) * F j y q
            ring
          have hFi : IsEndSobolev (L.data.endData e).region k (fun y => F i y q) :=
            hfmem (φ i) e q
          have hFj : IsEndSobolev (L.data.endData e).region k (fun y => F j y q) :=
            hfmem (φ j) e q
          rw [e1]
          refine (endNorm_add_le (dir := (L.data.endData e).direction)
            (N := (L.data.endData e).start) hk hFi (endSobolev_smul
              (dir := (L.data.endData e).direction) (N := (L.data.endData e).start) hk (-1)
              hFj)).trans (add_le_add ?_ ?_)
          · exact (endNorm_le_vec _ _ (F i) q).trans (hfb (φ i) e)
          · refine (endNorm_smul (dir := (L.data.endData e).direction)
              (N := (L.data.endData e).start) hk (-1) hFj).le.trans ?_
            rw [abs_neg, abs_one, one_mul]
            exact (endNorm_le_vec _ _ (F j) q).trans (hfb (φ j) e)
        refine (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => h1 q).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have htail := tail_le (r := (L.data.endData e).region) (s := CylinderRegion.finite a c)
        (period_le_strip (L.data.endData e).direction (L.data.endData e).start)
        (finite_period_le_strip a c) hsr hsp' hsb' hk1 hZws hK0 hμ0.le hd hZwb hgj
      rw [← hAt] at htail
      have e3 : tgtTerm L k δb δm (ordImg L δb δm (u (φ i) - u (φ j))) e =
          endSobolevNormVec (L.data.endData e).region (k - 1) (fun y => Zw y *ᵥ g y) := by
        have e1 : (fun y => Real.exp (δm * (L.data.endData e).region.distance y) •
            (ordImg L δb δm (u (φ i) - u (φ j))).2 e y) = fun y => Zw y *ᵥ g y := by
          funext y
          have e2 : (ordImg L δb δm (u (φ i) - u (φ j))).2 e y = (L.ends e).Z y *ᵥ
              (Real.exp (-δm * (L.data.endData e).region.distance y) •
                ((u (φ i)).2 e y - (u (φ j)).2 e y)) := by
            simp only [ordImg, he]
            rfl
          have e4 : ∀ n, F n y = Real.exp (-δm * (L.data.endData e).region.distance y) •
              (u (φ n)).2 e y := by
            intro n
            show chi L δb δm (R0 e) e y • ordinarySrcExpr L.data δb δm (u (φ n)) e y = _
            simp only [chi, ordinarySrcExpr, he, one_smul]
          have e5 : g y = Real.exp (-δm * (L.data.endData e).region.distance y) •
              ((u (φ i)).2 e y - (u (φ j)).2 e y) := by
            show F i y - F j y = _
            rw [e4, e4, smul_sub]
          rw [e2, e5, hZw]
          exact (smul_mulVec_assoc _ _ _).symm
        have e6 : tgtTerm L k δb δm (ordImg L δb δm (u (φ i) - u (φ j))) e =
            endSobolevNormVec (L.data.endData e).region (k - 1)
              (fun y => Real.exp (δm * (L.data.endData e).region.distance y) •
                (ordImg L δb δm (u (φ i) - u (φ j))).2 e y) := by
          simp only [tgtTerm, he]
        rw [e6, e1]
      beta_reduce
      rw [e3]
      refine htail.trans_lt ?_
      have h1 : At * endSobolevNormVec (CylinderRegion.finite a c) (k - 1) g ≤ ε / 2 := by
        refine (mul_le_mul_of_nonneg_left hfin.le hAt0).trans ?_
        rw [mul_div_assoc', div_le_div_iff hAt1 two_pos]
        nlinarith
      have h2 : At * (Real.exp (-μ * b) * endSobolevNormVec (L.data.endData e).region (k - 1) g) ≤
          At * (Real.exp (-μ * b) * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgQ (Real.exp_pos _).le) hAt0
      rw [mul_add]
      linarith
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hsum := hT1.add (tendsto_finset_sum Finset.univ fun e _ => hT2 e)
  rw [Finset.sum_const_zero, add_zero] at hsum
  exact hsum.congr fun p => (hdist p.1 p.2).symm

theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ∀ Z : ZeroOrderPart L k δb δm R, IsCompactOperator Z.ordinary := by
  intro ι _ _ L k δb δm hD hdec R Z
  obtain ⟨Zo, hZo⟩ := exists_ordinary hD hdec R
  rw [zeroOrder_unique hD R Z Zo hZo]
  exact compact_of_seq Zo fun x hx => cauchy_subseq hD hdec R Zo hZo x hx

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
