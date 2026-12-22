import ImplicitAtlas.Specs.Full.AN.Floer.FloerBrokenSource

/-!
# Deformed Floer maps (Pardon, arXiv:1309.2370v6, C.1.5, p. 169)

We separate the map conditions in (iv) from (vii), equation (C.1.7).
The stabilizing incidence conditions and moving marks belong to the moduli
problem. No weighted estimates or transversality of the equation enter here.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory
namespace ImplicitAtlas.Full.AN.FloerDeformedMap
open FloerBrokenSource

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  (L : FloerLocalInput I M)

/-- Parameters, glued trajectory in piece coordinates, a representative of
the map on the normalization, and the obstruction coefficient. -/
structure Data where
  a : L.Parameters
  ℓ : Fin L.k → ℝ → FloerSimplex L.n
  map : L.T.Preimage → M
  param : L.Coefficients

/-- (C.1.7): the trajectory is the prescribed one. On every retained smooth
point the (0,1)-part of the entire perturbed differential vanishes. -/
def IsSolution (d : Data L) : Prop :=
  L.IsTrajectory d.a d.ℓ ∧
    ∀ q : L.T.Preimage, L.D.Kept (L.alpha d.a) q → L.T.IsSmoothPoint q →
      ∀ v : TangentSpace 𝓘(ℝ, ℂ) q.2, L.residual d.a d.ℓ d.map d.param q v = 0

/-- The fibre of the capped family selected by the very same parameters. -/
def base (d : Data L) : Base L where
  gluing := L.alpha d.a
  breaks := d.a.admissible.1.1
  small := d.a.small

/-- The retained normalization without the main punctures. It includes both
preimages of a surviving bubble node and both charts of each overlap. -/
def branch (d : Data L) (c : L.T.Branch) : Set RiemannSphere :=
  L.T.retainedDomain L.D.bubbleEnd L.D.N (L.alpha d.a) c

/-- The image in the capped fibre, restricted to the punctured curve. -/
def point (d : Data L) (q : L.T.Preimage) (h : q.2 ∈ branch L d q.1) :
    fibre L (base L d) :=
  ofPreimage L (base L d) q (Or.inl h)

/-- Smooth on each normalized branch and single-valued on the quotient,
including at the surviving bubble nodes. No value is tested at a puncture. -/
def IsSmooth (d : Data L) : Prop :=
  (∀ c, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (fun x => d.map (c, x)) (branch L d c)) ∧
  ∀ (q r : L.T.Preimage) (hq : q.2 ∈ branch L d q.1) (hr : r.2 ∈ branch L d r.1),
    point L d q hq = point L d r hr → d.map q = d.map r

/-- In particular, values agree along every generating identification that
lies on the punctured source. -/
theorem IsSmooth.eq_of_identification {d : Data L} (h : IsSmooth L d)
    {q r : L.T.Preimage} (hq : q.2 ∈ branch L d q.1) (hr : r.2 ∈ branch L d r.1)
    (hid : L.D.Identification (L.alpha d.a) q r) : d.map q = d.map r := by
  apply h.2 q r hq hr
  apply congrArg (curveInj L (base L d))
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ hid

/-- Actual compactified source: only the retained nonpuncture points and
the circles of genuine ends. The auxiliary isolated punctures and the circles
indexed by smoothed necks in the ambient fibre are not part of the graph. -/
def capped (d : Data L) : Set (fibre L (base L d)) :=
  {x | (∃ (q : L.T.Preimage) (hq : q.2 ∈ branch L d q.1), point L d q hq = x) ∨
    ∃ i, isEnd L (L.alpha d.a) i ∧ ∃ t, circle L (base L d) i t = x}

/-- Extension to the circles in C.1.5. At a broken node there is just one
boundary value for both sides. Angles are in radians; the orbit is in turns. -/
def IsAsymptotic (d : Data L) : Prop :=
  ∃ f : fibre L (base L d) → M, ContinuousOn f (capped L d) ∧
    (∀ (q : L.T.Preimage) (hq : q.2 ∈ branch L d q.1), f (point L d q hq) = d.map q) ∧
    ∀ i, isEnd L (L.alpha d.a) i → ∀ t : AngleCircle,
      f (circle L (base L d) i (AddCircle.toCircle t)) = (L.u.orbit i).angleLoop t

/-- Along any approach in the normalization converging to a boundary angle,
the map tends to the orbit at that angle. -/
theorem IsAsymptotic.tendsto {d : Data L} (h : IsAsymptotic L d)
    {i : Fin (L.k + 1)} (hi : isEnd L (L.alpha d.a) i) (t : AngleCircle)
    {ι : Type*} {l : Filter ι} (q : ι → L.T.Preimage)
    (hq : ∀ j, (q j).2 ∈ branch L d (q j).1)
    (ht : Filter.Tendsto (fun j => point L d (q j) (hq j)) l
      (𝓝 (circle L (base L d) i (AddCircle.toCircle t)))) :
    Filter.Tendsto (fun j => d.map (q j)) l (𝓝 ((L.u.orbit i).angleLoop t)) := by
  obtain ⟨f, hf, he, ho⟩ := h
  have hx : circle L (base L d) i (AddCircle.toCircle t) ∈ capped L d :=
    Or.inr ⟨i, hi, _, rfl⟩
  have hm : ∀ᶠ j in l, point L d (q j) (hq j) ∈ capped L d :=
    Filter.Eventually.of_forall fun j => Or.inl ⟨q j, hq j, rfl⟩
  have hl := (hf _ hx).tendsto.comp (Filter.tendsto_inf.2 ⟨ht, Filter.tendsto_principal.2 hm⟩)
  simpa only [Function.comp_def, he, ho i hi] using hl

/-- Cylinder coordinates on the main ends, where the deformation fixes A₀. -/
def lift (d : Data L) (i : Fin L.k) (q : ℝ × ℝ) : M :=
  d.map (L.T.mainPoint i ((q.1 : AngleCircle), q.2))

/-- Floer ℝ-direction energy density: the square of the s-derivative for
the form ω(·,J(ℓ(s))·). The time derivative of the limiting orbit does
not contribute. -/
def realDensity (d : Data L) (i : Fin L.k) (q : ℝ × ℝ) : ℝ :=
  let x := lift L d i q
  let v : TangentSpace I x :=
    mfderiv 𝓘(ℝ, ℝ) I (fun s => lift L d i (q.1, s)) q.2 (1 : ℝ)
  L.symp.omega x v ((L.σ.almostComplex (d.ℓ i q.2)).endo x v)

/-- One angular period on the specified half-cylinder, outside the fixed
central strip (C.1.3). -/
def tailRegion (b : Fin 2) : Set (ℝ × ℝ) :=
  Set.Ico 0 (2 * Real.pi) ×ˢ (if b = 0 then Set.Iio (-L.D.N) else Set.Ioi L.D.N)

/-- We use the ℝ-energy convention for finite energy in C.1.5(iv).
Only the genuine infinite tails need a test: the remaining core, including
any finite necks and bubble components, is compact for each fixed source
and the map is required separately to be smooth on the normalization. -/
def HasFiniteEnergy (d : Data L) : Prop :=
  ∀ sd : Side L, sideKept L (L.alpha d.a) sd →
    (∫⁻ q in tailRegion L sd.2, ENNReal.ofReal (realDensity L d sd.1 q)) < ⊤

/-- The base building as data, prior to imposing (C.1.1). -/
def origin : Data L := ⟨L.origin, L.p.line, L.u.value, L.P.baseVector⟩

theorem lift_origin (i : Fin L.k) :
    lift L (origin L) i = fun q : ℝ × ℝ =>
      L.T.mainCylinderMap L.u.map i ((q.1 : AngleCircle), q.2) := by
  funext q
  simp only [lift, origin, FloerSmoothBuilding.value, FloerCylinderTree.mainPoint,
    L.T.main_piece, FloerCylinderTree.mainCylinderMap]

/-- The ℝ-direction term is bounded by twice the corrected cylinder density
used for the undeformed building. Tameness gives the sign of the second term. -/
theorem realDensity_le (d : Data L) (i : Fin L.k) (q : ℝ × ℝ) :
    realDensity L d i q ≤ 2 * floerEnergyDensity L.σ (d.ℓ i) (lift L d i) q.1 q.2 := by
  have hn (v : TangentSpace I (lift L d i q)) :
      0 ≤ L.symp.omega _ v ((L.σ.almostComplex (d.ℓ i q.2)).endo _ v) := by
    by_cases hv : v = 0
    · simp [hv]
    exact (L.σ.tame (d.ℓ i q.2) _ v hv).le
  unfold realDensity floerEnergyDensity
  dsimp only
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact le_add_of_nonneg_right (hn _)

/-- In particular, the energy test on the deformed problem holds at the
distinguished base data, directly from the input energy bound. -/
theorem origin_finiteEnergy : HasFiniteEnergy L (origin L) := by
  intro sd _
  let i := sd.1
  let F := fun q : ℝ × ℝ =>
    ENNReal.ofReal (floerEnergyDensity L.σ (L.p.line i) (lift L (origin L) i) q.1 q.2)
  have hf : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), F q) < ⊤ := by
    unfold F
    rw [lift_origin]
    exact L.u.finite_energy i
  have hr : tailRegion L sd.2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ) :=
    fun _ h => ⟨h.1, Set.mem_univ _⟩
  have hb := lt_of_le_of_lt (lintegral_mono_set hr) hf
  calc
    _ ≤ ∫⁻ q in tailRegion L sd.2, ENNReal.ofReal 2 * F q := by
      apply lintegral_mono
      intro q
      have ht := ENNReal.ofReal_le_ofReal (realDensity_le L (origin L) i q)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at ht
      exact ht
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb

end ImplicitAtlas.Full.AN.FloerDeformedMap
end
