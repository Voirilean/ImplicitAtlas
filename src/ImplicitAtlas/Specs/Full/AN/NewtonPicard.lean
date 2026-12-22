import ImplicitAtlas.Specs.Full.AN.NeumannCorrection

/-! Pardon, B.8–9 and C.8–9. Separate the formal Banach-space argument
from the uniform estimates for the moving weighted spaces. -/

noncomputable section
namespace ImplicitAtlas.Full.AN
open Filter
open scoped Topology NNReal

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section Fiber
variable (F : W → Y) (Q : Y →L[ℝ] W) (κ : W) (r c : ℝ)

/-- B.8.1, C.8.1. The domain condition on the original local section
is imposed separately in UniformQuadraticEstimate. -/
def quadraticBound (F : W → Y) (r c : ℝ) : Prop :=
  ∀ x y : W, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖(fderiv ℝ F 0) (x - y) - (F x - F y)‖ ≤ c * ‖x - y‖ * (‖x‖ + ‖y‖)

def newtonStep (x : W) : W := x - Q (F x)

def newtonSeq (n : ℕ) : W := (newtonStep F Q)^[n] κ

/-- The moving correction vector in B.9.3–5, C.9.2–4. Only use on the
small-parameter locus where convergence has been established. -/
def newtonCorrection : W := limUnder atTop (newtonSeq F Q κ)

def newtonSlice : Set W := {x | x - κ ∈ Set.range Q ∧ ‖x‖ ≤ r}

def smallSolutions : Set W := {x | x - κ ∈ Set.range Q ∧ ‖x‖ ≤ r ∧ F x = 0}

theorem newtonSeq_zero : newtonSeq F Q κ 0 = κ := rfl

theorem newtonSeq_succ (n : ℕ) :
    newtonSeq F Q κ (n+1) = newtonSeq F Q κ n - Q (F (newtonSeq F Q κ n)) :=
  Function.iterate_succ_apply' _ _ _

/-- B.9.1, C.9.1. No contraction across different affine slices. -/
def ImageContraction : Prop :=
  ∀ x y : W, x - y ∈ Set.range Q → ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖newtonStep F Q x - newtonStep F Q y‖ ≤ (1/2 : ℝ) * ‖x - y‖

/-- B.9.2 (display), also used in C.9.1. The derivative can be retracted
by Q only on its image. -/
theorem imageContraction_of_quadratic (hD : ∀ y, fderiv ℝ F 0 (Q y) = y)
    (hb : quadraticBound F r c) (hc : 0 ≤ c) (hs : ‖Q‖ * c * (r+r) ≤ 1/2) :
    ImageContraction F Q r := by
  intro x y hxy hx hy
  have hproj : Q (fderiv ℝ F 0 (x-y)) = x-y := by
    obtain ⟨z, hz⟩ := hxy
    rw [← hz, hD]
  calc
    _ = ‖Q (fderiv ℝ F 0 (x-y) - (F x - F y))‖ := by
      rw [map_sub, hproj, map_sub]
      unfold newtonStep
      congr 1
      abel
    _ ≤ ‖Q‖ * ‖fderiv ℝ F 0 (x-y) - (F x - F y)‖ := Q.le_opNorm _
    _ ≤ ‖Q‖ * (c * ‖x-y‖ * (‖x‖ + ‖y‖)) :=
      mul_le_mul_of_nonneg_left (hb x y hx hy) (norm_nonneg _)
    _ ≤ ‖Q‖ * (c * ‖x-y‖ * (r+r)) := by gcongr
    _ = ‖Q‖ * c * (r+r) * ‖x-y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem newtonSlice_sub {x y : W} (hx : x ∈ newtonSlice Q κ r)
    (hy : y ∈ newtonSlice Q κ r) : x-y ∈ Set.range Q := by
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.1
  exact ⟨a-b, by rw [map_sub, ha, hb]; abel⟩

theorem newtonSlice_closed (hD : ∀ y, fderiv ℝ F 0 (Q y) = y) :
    IsClosed (newtonSlice Q κ r) := by
  have he : newtonSlice Q κ r =
      {x : W | Q (fderiv ℝ F 0 (x - κ)) = x - κ} ∩ {x : W | ‖x‖ ≤ r} := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩, hn⟩
      exact ⟨by change Q (fderiv ℝ F 0 (x - κ)) = x - κ; rw [← hy, hD], hn⟩
    · exact fun h => ⟨⟨_, h.1⟩, h.2⟩
  rw [he]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le continuous_norm continuous_const)

/-- A quantitative sufficient form of the last step of B.9.2 / C.9.2.
The defect here is the displacement of the preglued vector. -/
theorem newtonSlice_mapsTo (h : ImageContraction F Q r)
    (hκ : ‖κ‖ ≤ r) (he : 3 * ‖κ‖ + 2 * ‖Q (F κ)‖ ≤ r) :
    Set.MapsTo (newtonStep F Q) (newtonSlice Q κ r) (newtonSlice Q κ r) := by
  intro x hx
  obtain ⟨a, ha⟩ := hx.1
  constructor
  · exact ⟨a - F x, by rw [map_sub, ha]; unfold newtonStep; abel⟩
  · have hb := h x κ hx.1 hx.2 hκ
    have hn : ‖newtonStep F Q κ‖ ≤ ‖κ‖ + ‖Q (F κ)‖ := norm_sub_le _ _
    have ht := norm_add_le (newtonStep F Q x - newtonStep F Q κ) (newtonStep F Q κ)
    rw [sub_add_cancel] at ht
    linarith [norm_sub_le x κ, hx.2]

/-- The conclusions, including uniqueness only among the small solutions. -/
def NewtonConclusion : Prop :=
  κ ∈ newtonSlice Q κ r ∧
  Set.MapsTo (newtonStep F Q) (newtonSlice Q κ r) (newtonSlice Q κ r) ∧
  Tendsto (newtonSeq F Q κ) atTop (𝓝 (newtonCorrection F Q κ)) ∧
  newtonCorrection F Q κ ∈ smallSolutions F Q κ r ∧
  ∀ x ∈ smallSolutions F Q κ r, x = newtonCorrection F Q κ

theorem newtonConclusion_of_small [CompleteSpace W]
    (hD : ∀ y, fderiv ℝ F 0 (Q y) = y)
    (h : ImageContraction F Q r) (hκ : ‖κ‖ ≤ r)
    (he : 3 * ‖κ‖ + 2 * ‖Q (F κ)‖ ≤ r) : NewtonConclusion F Q κ r := by
  have h₀ : κ ∈ newtonSlice Q κ r := ⟨⟨0, by simp⟩, hκ⟩
  have hm := newtonSlice_mapsTo F Q κ r h hκ he
  have hc : ContractingWith (1/2 : ℝ≥0) (Set.MapsTo.restrict _ _ _ hm) := by
    refine ⟨half_lt_self zero_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (newtonStep F Q x.val) (newtonStep F Q y.val) ≤
      ((↑(1/2 : ℝ≥0)) : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact h _ _ (newtonSlice_sub Q κ r x.property y.property) x.property.2 y.property.2
  obtain ⟨z, hz, hfix, ht, _⟩ := ContractingWith.exists_fixedPoint'
    (newtonSlice_closed F Q κ r hD).isComplete hm hc h₀ (edist_ne_top _ _)
  have hlim : newtonCorrection F Q κ = z := ht.limUnder_eq
  have hf : F z = 0 := by
    have hq : z - Q (F z) = z := hfix
    have heq : Q (F z) = 0 := sub_eq_self.mp hq
    rw [← hD (F z), heq, map_zero]
  unfold NewtonConclusion
  rw [hlim]
  refine ⟨h₀, hm, ht, ⟨hz.1, hz.2, hf⟩, ?_⟩
  intro x hx
  have hc' := h x z (newtonSlice_sub Q κ r ⟨hx.1, hx.2.1⟩ hz) hx.2.1 hz.2
  simp only [newtonStep, hx.2.2, hf, map_zero, sub_zero] at hc'
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-z)]))

/-- Apply the quadratic bound at κ and 0, as in B.9.9 and C.9.8. -/
theorem newton_residual_bound (hb : quadraticBound F r c) (hk : ‖κ‖ ≤ r) :
    ‖F κ‖ ≤ ‖F 0‖ + ‖fderiv ℝ F 0 κ‖ + c * ‖κ‖ * ‖κ‖ := by
  have h := hb κ 0 hk (by rw [norm_zero]; exact le_trans (norm_nonneg _) hk)
  rw [sub_zero, norm_zero, add_zero] at h
  set u := fderiv ℝ F 0 κ
  calc
    _ = ‖(F 0 + u) - (u - (F κ - F 0))‖ := by congr 1; abel
    _ ≤ ‖F 0 + u‖ + ‖u - (F κ - F 0)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (norm_add_le _ _) h
end Fiber

section Families
variable {P Z : Type} (l : Filter P) (f : P → GluingFiber)
  (dom : ∀ p, Set (f p).X)

/-- Use l = 𝓝[allowed] 0 for the parameter of B or C. The local domain
is recorded explicitly because a total extension alone carries no radius.
The constant can always be enlarged to a strictly positive real. -/
def UniformQuadraticEstimate : Prop :=
  ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ᶠ p in l,
    (∀ x, ‖x‖ ≤ R → x ∈ dom p) ∧ quadraticBound (f p).F R c

variable (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
  (T : ∀ p, (f p).H →L[ℝ] (f p).X)

/-- AN05 Neumann inverse. The zero extension away from the convergence
locus is unused: the family conclusion requires operator convergence. -/
def iterationInverse (p : P) : (f p).H →L[ℝ] (f p).X := by
  classical
  exact if h : OperatorConvergence (f p).D (T p) then correctedOperator (f p).D (T p) h else 0

/-- κ is a direction in the *based* kernel. Its pregluing need not be
in the kernel of the deformed operator. -/
def correctedKernelVector (p : P) (κ : BasedDirections F₀) : (f p).X :=
  newtonCorrection (f p).F (iterationInverse f T p) (pre p κ)

/-- B.9.1–2 and C.9.1–2. The radius precedes both parameter quantifiers.
For the second assertion, shrink the joint neighborhood also in κ. -/
def UniformNewtonIteration : Prop :=
  ∃ r : ℝ, 0 < r ∧
    (∀ᶠ p in l, OperatorConvergence (f p).D (T p) ∧
      (∀ x, ‖x‖ ≤ r → x ∈ dom p) ∧ ImageContraction (f p).F (iterationInverse f T p) r) ∧
    ∀ᶠ q in l ×ˢ 𝓝 (0 : BasedDirections F₀),
      NewtonConclusion (f q.1).F (iterationInverse f T q.1) (pre q.1 q.2) r

/-- Given the actual geometric readout (the exponential graph and coefficient
in B.10/C.10), ask for continuity on a relative neighborhood where the
iteration solves the constrained problem. No identification of moving
weighted spaces and no assertion for arbitrary readouts is implicit. -/
def CorrectionContinuity [TopologicalSpace P] [Zero P] {M : Type} [TopologicalSpace M]
    (allowed : Set P) (readout : ∀ p, (f p).X → M) : Prop :=
  ∃ U ∈ 𝓝[allowed ×ˢ Set.univ] ((0 : P), (0 : BasedDirections F₀)),
    U ⊆ allowed ×ˢ Set.univ ∧
    (∃ r : ℝ, 0 < r ∧ ∀ q ∈ U,
      OperatorConvergence (f q.1).D (T q.1) ∧
      (∀ x, ‖x‖ ≤ r → x ∈ dom q.1) ∧
      NewtonConclusion (f q.1).F (iterationInverse f T q.1) (pre q.1 q.2) r) ∧
    ContinuousOn (fun q => readout q.1 (correctedKernelVector f F₀ pre T q.1 q.2)) U

/-- Uniform analytic input still to establish for the weighted geometric
families. The based directions are small jointly with the parameters. -/
def PregluedSmall : Prop :=
  Tendsto (fun q : P × BasedDirections F₀ => ‖pre q.1 q.2‖)
    (l ×ˢ 𝓝 (0 : BasedDirections F₀)) (𝓝 0)

theorem residual_tendsto (rate : P → ℝ)
    (hr : Tendsto rate l (𝓝 0)) (hp : PregluingBounds l f F₀ pre rate)
    (hu : UniformQuadraticEstimate l f dom) (hk : PregluedSmall l f F₀ pre) :
    Tendsto (fun q : P × BasedDirections F₀ => ‖(f q.1).F (pre q.1 q.2)‖)
      (l ×ˢ 𝓝 (0 : BasedDirections F₀)) (𝓝 0) := by
  obtain ⟨R,c,hR,_,hb⟩ := hu
  obtain ⟨C,_,hs⟩ := hp
  let m := l ×ˢ 𝓝 (0 : BasedDirections F₀)
  have hf : Tendsto Prod.fst m l := tendsto_fst
  have h₂ : Tendsto (fun q : P × BasedDirections F₀ => ‖q.2‖) m (𝓝 0) := by
    simpa only [norm_zero] using
      (show Tendsto Prod.snd m (𝓝 (0 : BasedDirections F₀)) from tendsto_snd).norm
  unfold PregluedSmall at hk
  have ht := (hr.comp hf).const_mul C
  have hupp := (ht.add (ht.mul h₂)).add ((hk.const_mul c).mul hk)
  simp only [mul_zero, add_zero, Function.comp_def] at hupp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [hf.eventually hb, hf.eventually hs, hk.eventually (gt_mem_nhds hR)]
      with q hq he hsmall
    exact (newton_residual_bound _ _ _ _ hq.2 hsmall.le).trans
      (add_le_add (add_le_add he.1 (he.2 q.2)) le_rfl)

variable [Zero Z] (L : ∀ p, (f p).X → Z)

/-- Choose a common smaller radius from B.8/C.8 and AN05. This deduction
does not require right inverses at parameters outside the neighborhood. -/
theorem uniformNewton_of_estimates (hcomp : ∀ p, CompleteSpace (f p).X)
    (hu : UniformQuadraticEstimate l f dom)
    (hi : CorrectedEstimates l f L T)
    (hk : PregluedSmall l f F₀ pre)
    (herr : Tendsto (fun q : P × BasedDirections F₀ => ‖(f q.1).F (pre q.1 q.2)‖)
      (l ×ˢ 𝓝 (0 : BasedDirections F₀)) (𝓝 0)) :
    UniformNewtonIteration l f dom F₀ pre T := by
  obtain ⟨R,c,hR,hc,hb⟩ := hu
  obtain ⟨C,hC,hi⟩ := hi
  let r := min R (1 / (4 * C * c))
  have hr : 0 < r := lt_min hR (by positivity)
  have hrR : r ≤ R := min_le_left _ _
  have hrc : C * c * (r+r) ≤ 1/2 := by
    have hl := (le_div_iff₀ (by positivity : 0 < 4 * C * c)).mp
      (show r ≤ 1 / (4 * C * c) from min_le_right _ _)
    linarith
  have hv : ∀ᶠ p in l, OperatorConvergence (f p).D (T p) ∧
      (∀ x, ‖x‖ ≤ r → x ∈ dom p) ∧ ImageContraction (f p).F (iterationInverse f T p) r ∧
      ‖iterationInverse f T p‖ ≤ C ∧ normalizedInverse (f p).D (iterationInverse f T p) (L p) := by
    filter_upwards [hb, hi] with p hp he
    obtain ⟨hn, hnQ, hnorm⟩ := he
    unfold iterationInverse
    rw [dif_pos hn]
    refine ⟨hn, fun x hx => hp.1 x (hx.trans hrR), ?_, hnQ, hnorm⟩
    apply imageContraction_of_quadratic _ _ _ c hnorm.1 _ hc.le
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnQ hc.le) (add_nonneg hr.le hr.le)).trans hrc
    · exact fun x y hx hy => hp.2 x y (hx.trans hrR) (hy.trans hrR)
  refine ⟨r,hr,hv.mono (fun p h => ⟨h.1,h.2.1,h.2.2.1⟩),?_⟩
  unfold PregluedSmall at hk
  have hv' := (hk.const_mul 3).add ((herr.const_mul C).const_mul 2)
  simp only [mul_zero, add_zero] at hv'
  have hf : Tendsto Prod.fst (l ×ˢ 𝓝 (0 : BasedDirections F₀)) l := tendsto_fst
  filter_upwards [hf.eventually hv, hk.eventually (gt_mem_nhds hr), hv'.eventually (gt_mem_nhds hr)]
    with q hq hsmall hdefect
  letI := hcomp q.1
  apply newtonConclusion_of_small _ _ _ _ hq.2.2.2.2.1 hq.2.2.1 hsmall.le
  have hbd := (iterationInverse f T q.1).le_opNorm ((f q.1).F (pre q.1 q.2))
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hbd.trans (mul_le_mul_of_nonneg_right hq.2.2.2.1 (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)))
    hdefect.le

end Families
end ImplicitAtlas.Full.AN
end
