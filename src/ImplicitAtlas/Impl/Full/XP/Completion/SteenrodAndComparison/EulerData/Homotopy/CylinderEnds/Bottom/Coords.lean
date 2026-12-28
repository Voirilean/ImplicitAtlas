import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.LProj
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Solve

/-!
# The section chart at an end of the cylinder

At a zero `b₀` of `s₀` over the end `t₀` of `B × [0,1]`, where the cylinder section is the product of
`s₀`, the local equation in the coordinates `(u, e, σ)` (`σ` the distance from the end) can be
solved for `(u, e)` in a fixed affine slice, with the value `v` of the equation as a parameter.
-/

open Bundle Topology
open scoped Manifold ContDiff
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.LProj

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

/-! ### The distance from an end of the interval -/

/-- The inward direction at the end `t₀`. -/
def endEps (t₀ : Set.Icc (0:ℝ) 1) : ℝ := if t₀.val = 0 then 1 else -1

/-- The point at distance `x` from the end `t₀`. -/
def endTau (t₀ : Set.Icc (0:ℝ) 1) (x : ℝ) : Set.Icc (0:ℝ) 1 :=
  Set.projIcc (0:ℝ) 1 zero_le_one (t₀.val + endEps t₀ * x)

/-- The distance from the end `t₀`. -/
def endSig (t₀ t : Set.Icc (0:ℝ) 1) : ℝ := |t.val - t₀.val|

theorem endTau_val {t₀ : Set.Icc (0:ℝ) 1} (ht₀ : t₀.val = 0 ∨ t₀.val = 1) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : (endTau t₀ x).val = t₀.val + endEps t₀ * x := by
  have h : t₀.val + endEps t₀ * x ∈ Set.Icc (0:ℝ) 1 := by
    unfold endEps
    rcases ht₀ with h | h
    · rw [if_pos h, h, zero_add, one_mul]
      exact ⟨h0, h1⟩
    · rw [if_neg (by rw [h]; exact one_ne_zero), h]
      exact ⟨by linarith, by linarith⟩
  unfold endTau
  rw [Set.projIcc_of_mem zero_le_one h]

theorem abs_endEps (t₀ : Set.Icc (0:ℝ) 1) : |endEps t₀| = 1 := by
  unfold endEps
  split_ifs <;> simp

theorem endEps_ne_zero (t₀ : Set.Icc (0:ℝ) 1) : endEps t₀ ≠ 0 := by
  unfold endEps
  split_ifs <;> norm_num

theorem endSig_endTau {t₀ : Set.Icc (0:ℝ) 1} (ht₀ : t₀.val = 0 ∨ t₀.val = 1) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) : endSig t₀ (endTau t₀ x) = x := by
  unfold endSig
  rw [endTau_val ht₀ h0 h1, add_sub_cancel_left, abs_mul, abs_endEps, one_mul, abs_of_nonneg h0]

theorem endTau_endSig {t₀ : Set.Icc (0:ℝ) 1} (ht₀ : t₀.val = 0 ∨ t₀.val = 1)
    (t : Set.Icc (0:ℝ) 1) : endTau t₀ (endSig t₀ t) = t := by
  have h : t₀.val + endEps t₀ * endSig t₀ t = t.val := by
    unfold endEps endSig
    rcases ht₀ with h | h
    · rw [if_pos h, h, sub_zero, abs_of_nonneg t.2.1]
      ring
    · rw [if_neg (by rw [h]; exact one_ne_zero), h, abs_of_nonpos (sub_nonpos.2 t.2.2)]
      ring
  unfold endTau
  rw [h]
  exact Set.projIcc_val zero_le_one t

theorem endTau_zero (t₀ : Set.Icc (0:ℝ) 1) : endTau t₀ 0 = t₀ := by
  unfold endTau
  rw [mul_zero, add_zero]
  exact Set.projIcc_val zero_le_one t₀

theorem continuous_endTau (t₀ : Set.Icc (0:ℝ) 1) : Continuous (endTau t₀) :=
  continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id))

theorem continuous_endSig (t₀ : Set.Icc (0:ℝ) 1) : Continuous (endSig t₀) :=
  (continuous_subtype_val.sub continuous_const).abs

/-- The half line chart of `[0,1]` at the end `t₀`. -/
theorem endTau_chart {t₀ : Set.Icc (0:ℝ) 1} (ht₀ : t₀.val = 0 ∨ t₀.val = 1) :
    ∀ x : ℝ, 0 ≤ x → x < 1 →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ (extChartAt (𝓡∂ 1) t₀).target ∧
      (extChartAt (𝓡∂ 1) t₀).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        endTau t₀ x := by
  have he0 : ∀ x : ℝ, (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = x := fun x => by
    simp
  have hsymm : ∀ (x : ℝ) (hx : 0 ≤ (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0),
      (𝓡∂ 1).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        (⟨x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), hx⟩ : EuclideanHalfSpace 1) :=
    fun x hx => (𝓡∂ 1).left_inv ⟨x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), hx⟩
  have hrange : ∀ (x : ℝ), 0 ≤ x →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Set.range (𝓡∂ 1) := fun x hx =>
    ⟨⟨x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by rw [he0]; exact hx⟩, rfl⟩
  intro x h0 h1
  have hpos : 0 ≤ (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
    rw [he0]
    exact h0
  by_cases h : t₀.val < 1
  · have h00 : t₀.val = 0 := by
      rcases ht₀ with h' | h'
      · exact h'
      · exact absurd h (by rw [h']; exact lt_irrefl _)
    have hc : chartAt (EuclideanHalfSpace 1) t₀ = IccLeftChart (0 : ℝ) 1 := if_pos h
    have hext : extChartAt (𝓡∂ 1) t₀ = (IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
      unfold extChartAt
      rw [hc]
    rw [hext]
    refine ⟨?_, ?_⟩
    · rw [PartialHomeomorph.extend_target]
      refine ⟨?_, hrange x h0⟩
      rw [Set.mem_preimage, hsymm x hpos]
      show (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 1 - 0
      rw [he0, sub_zero]
      exact h1
    · rw [PartialHomeomorph.extend_coe_symm, Function.comp_apply, hsymm x hpos]
      refine Subtype.ext ?_
      show min ((x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 + 0) 1 = (endTau t₀ x).val
      rw [he0, add_zero, min_eq_left h1.le, endTau_val ht₀ h0 h1.le]
      unfold endEps
      rw [if_pos h00, h00, zero_add, one_mul]
  · have h11 : t₀.val = 1 := le_antisymm t₀.2.2 (not_lt.1 h)
    have hc : chartAt (EuclideanHalfSpace 1) t₀ = IccRightChart (0 : ℝ) 1 := if_neg h
    have hext : extChartAt (𝓡∂ 1) t₀ = (IccRightChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
      unfold extChartAt
      rw [hc]
    rw [hext]
    refine ⟨?_, ?_⟩
    · rw [PartialHomeomorph.extend_target]
      refine ⟨?_, hrange x h0⟩
      rw [Set.mem_preimage, hsymm x hpos]
      show (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 1 - 0
      rw [he0, sub_zero]
      exact h1
    · rw [PartialHomeomorph.extend_coe_symm, Function.comp_apply, hsymm x hpos]
      refine Subtype.ext ?_
      show max (1 - (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) 0 = (endTau t₀ x).val
      rw [he0, max_eq_left (by linarith), endTau_val ht₀ h0 h1.le]
      unfold endEps
      rw [if_neg (by rw [h11]; exact one_ne_zero), h11]
      ring

/-! ### The equation at an end -/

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

/-- The point with coordinates `z = ((u, e), σ)`. -/
def endPoint (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (z : (VFC.Rn n × Obs (famDim φ) I) × ℝ) : (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I :=
  (((chartAt (VFC.Rn n) b₀).symm z.1.1, endTau t₀ z.2), z.1.2)

/-- The coordinates of a point. -/
def endCoords (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (P : (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) : (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  ((chartAt (VFC.Rn n) b₀ P.1.1, P.2), endSig t₀ P.1.2)

/-- The coordinates of `((b₀, t₀), 0)`. -/
def endBase (I : Finset ι) (b₀ : B) : (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
  ((chartAt (VFC.Rn n) b₀ b₀, 0), 0)

/-- The equation in coordinates, read in the trivialization `e₀`. -/
def endEq (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    (z : (VFC.Rn n × Obs (famDim φ) I) × ℝ) : VFC.Rn r :=
  (e₀ (TotalSpace.mk' (VFC.Rn r) (endPoint φ I b₀ t₀ z).1.1
    (famEq S φ I (endPoint φ I b₀ t₀ z).1 (endPoint φ I b₀ t₀ z).2))).2

theorem endPoint_endCoords (I : Finset ι) (b₀ : B) {t₀ : Set.Icc (0:ℝ) 1}
    (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (P : (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I)
    (h : P.1.1 ∈ (chartAt (VFC.Rn n) b₀).source) :
    endPoint φ I b₀ t₀ (endCoords φ I b₀ t₀ P) = P :=
  Prod.ext (Prod.ext ((chartAt (VFC.Rn n) b₀).left_inv h) (endTau_endSig ht₀ _)) rfl

theorem endCoords_endPoint (I : Finset ι) (b₀ : B) {t₀ : Set.Icc (0:ℝ) 1}
    (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (z : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
    (h : z.1.1 ∈ (chartAt (VFC.Rn n) b₀).target) (h0 : 0 ≤ z.2) (h1 : z.2 ≤ 1) :
    endCoords φ I b₀ t₀ (endPoint φ I b₀ t₀ z) = z :=
  Prod.ext (Prod.ext ((chartAt (VFC.Rn n) b₀).right_inv h) rfl) (endSig_endTau ht₀ h0 h1)

theorem endPoint_base (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1) :
    endPoint φ I b₀ t₀ (endBase φ I b₀) = ((b₀, t₀), 0) :=
  Prod.ext (Prod.ext ((chartAt (VFC.Rn n) b₀).left_inv (mem_chart_source _ b₀))
    (endTau_zero t₀)) rfl

theorem endEq_zero_iff (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (z : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
    (h : (chartAt (VFC.Rn n) b₀).symm z.1.1 ∈ e₀.baseSet) :
    endEq S φ I b₀ t₀ e₀ z = 0 ↔
      famEq S φ I (endPoint φ I b₀ t₀ z).1 (endPoint φ I b₀ t₀ z).2 = 0 :=
  (e₀.continuousLinearEquivAt ℝ ((chartAt (VFC.Rn n) b₀).symm z.1.1) h).map_eq_zero_iff

/-- In the collar the zero `(b₀, σ, 0)` persists. -/
theorem endEq_collar (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : b₀ ∈ e₀.baseSet) (s₀ : VFC.Sec n r E)
    (hcol : ∀ (b : B) (x : ℝ), 0 ≤ x → x ≤ 1/4 → S (b, endTau t₀ x) = s₀ b) (h0 : s₀ b₀ = 0)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/4) :
    endEq S φ I b₀ t₀ e₀ (((chartAt (VFC.Rn n) b₀ b₀, 0), x)) = 0 := by
  have hb : (chartAt (VFC.Rn n) b₀).symm (chartAt (VFC.Rn n) b₀ b₀) = b₀ :=
    (chartAt (VFC.Rn n) b₀).left_inv (mem_chart_source _ b₀)
  rw [endEq_zero_iff S φ I b₀ t₀ e₀ _ (by rw [hb]; exact hx)]
  have hP : endPoint φ I b₀ t₀ (((chartAt (VFC.Rn n) b₀ b₀, 0), x)) = ((b₀, endTau t₀ x), 0) :=
    Prod.ext (Prod.ext hb rfl) rfl
  rw [hP]
  show S (b₀, endTau t₀ x) + ∑ a : ↥I, (φ a.val).L (b₀, endTau t₀ x)
    ((0 : Obs (famDim φ) I) a) = 0
  rw [hcol b₀ x hx0 hx1, h0, zero_add]
  exact Finset.sum_eq_zero fun a _ => map_zero _

/-! ### The slice solver at an end -/

/-- The solutions of the equation near `((b₀, t₀), 0)`, with the value `v` as a parameter. -/
structure EndModel (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)) where
  Ψ : VFC.Rn r → (VFC.Rn n × Obs (famDim φ) I) × ℝ → VFC.Rn n × Obs (famDim φ) I
  N : VFC.Rn r →L[ℝ] VFC.Rn n × Obs (famDim φ) I
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  hb : b ≤ 1/4
  cont : ContinuousOn (fun p : VFC.Rn r × ((VFC.Rn n × Obs (famDim φ) I) × ℝ) => Ψ p.1 p.2)
    (Metric.ball 0 a ×ˢ Metric.ball (endBase φ I b₀) a)
  maps : ∀ v p, ‖v‖ < a → dist p (endBase φ I b₀) < a → dist (Ψ v p, p.2) (endBase φ I b₀) < b
  good : ∀ z, dist z (endBase φ I b₀) < b →
    z.1.1 ∈ (chartAt (VFC.Rn n) b₀).target ∧
    (chartAt (VFC.Rn n) b₀).symm z.1.1 ∈ e₀.baseSet ∧
    (∀ a ∈ I, (endPoint φ I b₀ t₀ z).1 ∈ (φ a).V) ∧
    (0 ≤ z.2 → ∀ h : endPoint φ I b₀ t₀ z ∈ famSpace S φ I,
      (⟨_, h⟩ : ↥(famSpace S φ I)) ∈ famRegular S φ I)
  solve : ∀ v p, ‖v‖ < a → dist p (endBase φ I b₀) < a → 0 ≤ p.2 →
    endEq S φ I b₀ t₀ e₀ (Ψ v p, p.2) = v
  range : ∀ v p, ‖v‖ < a → dist p (endBase φ I b₀) < a → ∃ ν, Ψ v p = p.1 + N ν
  contEq : ContinuousOn (endEq S φ I b₀ t₀ e₀)
    (Metric.ball (endBase φ I b₀) b ∩ {z | 0 ≤ z.2})
  unique : ∀ v p ν, ‖v‖ < a → dist p (endBase φ I b₀) < b →
    dist (p.1 + N ν) (endBase φ I b₀).1 < b → 0 ≤ p.2 →
    endEq S φ I b₀ t₀ e₀ (p.1 + N ν, p.2) = v → Ψ v p = p.1 + N ν

theorem exists_endModel (I : Finset ι) (b₀ : B) (t₀ : Set.Icc (0:ℝ) 1)
    (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (s₀ : VFC.Sec n r E)
    (hcol : ∀ (b : B) (x : ℝ), 0 ≤ x → x ≤ 1/4 → S (b, endTau t₀ x) = s₀ b) (h0 : s₀ b₀ = 0)
    (hV : ∀ a ∈ I, ((b₀, t₀) : B × Set.Icc (0:ℝ) 1) ∈ (φ a).V)
    (hp : (((b₀, t₀), 0) : (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) ∈ famSpace S φ I)
    (hreg : (⟨_, hp⟩ : ↥(famSpace S φ I)) ∈ famRegular S φ I)
    (hopen : IsOpen (famRegular S φ I))
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : b₀ ∈ e₀.baseSet) :
    Nonempty (EndModel S φ I b₀ t₀ e₀) := by
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  set p₀ : B × Set.Icc (0:ℝ) 1 := (b₀, t₀) with hp₀
  set c := chartAt (VFC.Rn n) b₀ with hc
  have hch := endTau_chart ht₀
  set z₀ := endBase φ I b₀ with hz₀
  have hcb : c.symm (c b₀) = b₀ := c.left_inv (mem_chart_source _ b₀)
  set U : Set ((VFC.Rn n × Obs (famDim φ) I) × ℝ) :=
    cylDomain φ I p₀ (endTau t₀) ∩ {z | c.symm z.1.1 ∈ e₀.baseSet} with hU
  have hcyo : IsOpen (cylDomain φ I p₀ (endTau t₀)) :=
    isOpen_cylDomain φ I p₀ (endTau t₀) (continuous_endTau t₀)
  have hUo : IsOpen U := by
    have h : ContinuousOn (fun z : (VFC.Rn n × Obs (famDim φ) I) × ℝ => c.symm z.1.1)
        (cylDomain φ I p₀ (endTau t₀)) :=
      c.continuousOn_symm.comp (continuous_fst.comp continuous_fst).continuousOn
        (fun z hz => hz.1)
    exact h.isOpen_inter_preimage hcyo e₀.open_baseSet
  have hPz₀ : endPoint φ I b₀ t₀ z₀ = (p₀, 0) := endPoint_base φ I b₀ t₀
  have hz₀c : z₀ ∈ cylDomain φ I p₀ (endTau t₀) := by
    refine ⟨c.map_source (mem_chart_source _ b₀), by show (0:ℝ) < 1; norm_num, ?_, ?_⟩
    · show (endPoint φ I b₀ t₀ z₀).1 ∈ _
      rw [hPz₀]
      exact FiberBundle.mem_baseSet_trivializationAt _ _ p₀
    · intro a ha
      show (endPoint φ I b₀ t₀ z₀).1 ∈ (φ a).V
      rw [hPz₀]
      exact hV a ha
  have hz₀U : z₀ ∈ U := by
    refine ⟨hz₀c, ?_⟩
    show c.symm (c b₀) ∈ e₀.baseSet
    rw [hcb]
    exact hx
  set e₁ := trivializationAt (VFC.Rn r) E b₀ with he₁
  let A : B → (VFC.Rn r →L[ℝ] VFC.Rn r) := fun b =>
    (e₁.coordChangeL ℝ e₀ b : VFC.Rn r →L[ℝ] VFC.Rn r)
  have hGA : ∀ z ∈ U, 0 ≤ z.2 →
      endEq S φ I b₀ t₀ e₀ z = A (c.symm z.1.1) (cylEq S φ I p₀ z) := by
    intro z hz h0z
    obtain ⟨hzc, hze⟩ := hz
    have hs := (cylLin_symm φ I p₀ (endTau t₀) hch z hzc.1 h0z hzc.2.1).2
    have key : ∀ x : B × Set.Icc (0:ℝ) 1, x = (endPoint φ I b₀ t₀ z).1 →
        (trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) p₀
          (TotalSpace.mk' (VFC.Rn r) x (famEq S φ I x z.1.2))).2 =
        (e₁ (TotalSpace.mk' (VFC.Rn r) (endPoint φ I b₀ t₀ z).1.1
          (famEq S φ I (endPoint φ I b₀ t₀ z).1 z.1.2))).2 := by
      rintro x rfl
      rfl
    have hc1 : cylEq S φ I p₀ z = (e₁ (TotalSpace.mk' (VFC.Rn r) (endPoint φ I b₀ t₀ z).1.1
        (famEq S φ I (endPoint φ I b₀ t₀ z).1 z.1.2))).2 := key _ hs
    have hb1 : c.symm z.1.1 ∈ e₁.baseSet := hzc.2.2.1
    rw [hc1]
    show _ = (e₁.coordChangeL ℝ e₀ (c.symm z.1.1)) _
    rw [Trivialization.coordChangeL_apply e₁ e₀ ⟨hb1, hze⟩]
    show (e₀ (TotalSpace.mk' (VFC.Rn r) (c.symm z.1.1)
        (famEq S φ I (endPoint φ I b₀ t₀ z).1 z.1.2))).2 =
      (e₀ (TotalSpace.mk' (VFC.Rn r) (c.symm z.1.1) (e₁.symm (c.symm z.1.1)
        (e₁ (TotalSpace.mk' (VFC.Rn r) (c.symm z.1.1)
          (famEq S φ I (endPoint φ I b₀ t₀ z).1 z.1.2))).2))).2
    rw [e₁.symm_apply_apply_mk hb1]
  have hA : ContDiffOn ℝ ∞ (fun z : (VFC.Rn n × Obs (famDim φ) I) × ℝ => A (c.symm z.1.1)) U := by
    have h1 : ContMDiffOn 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r →L[ℝ] VFC.Rn r) ∞
        (A ∘ c.symm) (c.target ∩ c.symm ⁻¹' (e₁.baseSet ∩ e₀.baseSet)) :=
      (contMDiffOn_coordChangeL (n := ∞) (IB := 𝓘(ℝ, VFC.Rn n)) e₁ e₀).comp
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n)) (x := b₀)).mono Set.inter_subset_left)
        (fun u hu => hu.2)
    have h2 := contMDiffOn_iff_contDiffOn.1 h1
    have h3 : ContDiffOn ℝ ∞ (fun z : (VFC.Rn n × Obs (famDim φ) I) × ℝ => z.1.1) U :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    exact h2.comp h3 (fun z hz => ⟨hz.1.1, hz.1.2.2.1, hz.2⟩)
  have hcyl : ContDiffOn ℝ ∞ (cylEq S φ I p₀) (U ∩ {z | 0 ≤ z.2}) :=
    (contDiffOn_cylEq S φ I p₀ (endTau t₀) hch).mono
      (Set.inter_subset_inter_left _ Set.inter_subset_left)
  have hG : ContDiffOn ℝ ∞ (endEq S φ I b₀ t₀ e₀) (U ∩ {z | 0 ≤ z.2}) :=
    ((hA.mono Set.inter_subset_left).clm_apply hcyl).congr (fun z hz => hGA z hz.1 hz.2)
  have hGz₀ : endEq S φ I b₀ t₀ e₀ z₀ = 0 :=
    endEq_collar S φ I b₀ t₀ e₀ hx s₀ hcol h0 0 le_rfl (by norm_num)
  have hcylz₀ : cylEq S φ I p₀ z₀ = 0 := by
    rw [cylEq_zero_iff S φ I p₀ (endTau t₀) hch z₀ hz₀c (le_refl (0:ℝ))]
    show famEq S φ I (endPoint φ I b₀ t₀ z₀).1 (endPoint φ I b₀ t₀ z₀).2 = 0
    rw [hPz₀]
    exact hp.2
  have hext : extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) p₀ p₀ =
      (c b₀, (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [extChartAt_prod]
    refine Prod.ext ?_ ?_
    · show extChartAt 𝓘(ℝ, VFC.Rn n) b₀ b₀ = _
      simp [extChartAt, PartialHomeomorph.extend, hc]
    · show extChartAt (𝓡∂ 1) t₀ t₀ = 0
      obtain ⟨hmem, hs⟩ := hch 0 le_rfl one_pos
      rw [zero_smul] at hmem hs
      have h := (extChartAt (𝓡∂ 1) t₀).right_inv hmem
      rwa [hs, endTau_zero] at h
  have hd : HasFDerivWithinAt (cylEq S φ I p₀)
      ((jointLinearization S φ I (p₀, 0)).comp (cylLin φ I)) {z | 0 ≤ z.2} z₀ := by
    have h := hasFDerivWithinAt_localEq S φ I p₀ 0 hV
    have hLz : cylLin φ I z₀ = (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) p₀ p₀, 0) := by
      rw [hext]
      show ((c b₀, (0:ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), (0 : Obs (famDim φ) I)) = _
      rw [zero_smul]
    rw [← hLz] at h
    refine h.comp z₀ (cylLin φ I).hasFDerivWithinAt ?_
    intro z hz
    refine ⟨?_, trivial⟩
    rw [ModelWithCorners.range_prod]
    refine ⟨?_, ?_⟩
    · show z.1.1 ∈ Set.range (𝓘(ℝ, VFC.Rn n))
      simp
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (z.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      simpa using hz
  have huniq : UniqueDiffWithinAt ℝ (U ∩ {z | 0 ≤ z.2}) z₀ := by
    have hH : {z : (VFC.Rn n × Obs (famDim φ) I) × ℝ | 0 ≤ z.2} = Set.univ ×ˢ Set.Ici 0 := by
      ext z
      simp
    rw [Set.inter_comm, hH]
    exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)).inter hUo) _
      ⟨⟨trivial, le_refl (0:ℝ)⟩, hz₀U⟩
  have hsurj : ∀ w : VFC.Rn r, ∃ v : VFC.Rn n × Obs (famDim φ) I,
      fderivWithin ℝ (endEq S φ I b₀ t₀ e₀) (U ∩ {z | 0 ≤ z.2}) z₀ (v, 0) = w := by
    intro w
    obtain ⟨v, hv, e, he⟩ := hreg ((e₁.coordChangeL ℝ e₀ b₀).symm w)
    have hv2 : v.2 = 0 := by
      have hv' : v ∈ tangentDirections (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
          (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) p₀ p₀) := hv
      rw [hext] at hv'
      exact tangent_boundary _ v hv'
    have hAd : DifferentiableAt ℝ
        (fun z : (VFC.Rn n × Obs (famDim φ) I) × ℝ => A (c.symm z.1.1)) z₀ :=
      ((hA z₀ hz₀U).contDiffAt (hUo.mem_nhds hz₀U)).differentiableAt (by simp)
    have hprod := (hAd.hasFDerivAt.hasFDerivWithinAt (s := U ∩ {z | 0 ≤ z.2})).clm_apply
      (hd.mono Set.inter_subset_right)
    have hGd := hprod.congr (fun z hz => hGA z hz.1 hz.2) (hGA z₀ hz₀U (le_refl (0:ℝ)))
    refine ⟨(v.1, e), ?_⟩
    rw [hGd.fderivWithin huniq, hcylz₀, map_zero, add_zero]
    have hcl : cylLin φ I ((v.1, e), 0) = (v, e) := by
      rw [cylLin_apply, zero_smul]
      exact Prod.ext (Prod.ext rfl hv2.symm) rfl
    show A (c.symm (c b₀)) (jointLinearization S φ I (p₀, 0) (cylLin φ I ((v.1, e), 0))) = w
    rw [hcb, hcl]
    have he' : jointLinearization S φ I (p₀, 0) (v, e) = (e₁.coordChangeL ℝ e₀ b₀).symm w := he
    rw [he']
    exact (e₁.coordChangeL ℝ e₀ b₀).apply_symm_apply w
  obtain ⟨Gt, N, Ψ, δ, hδ, hGt, hcont, hrange, hsolve, huni⟩ :=
    exists_slice_solver U hUo (endEq S φ I b₀ t₀ e₀) hG (c b₀, 0) hz₀U hGz₀ hsurj
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hopen
  have hW : IsOpen ((U ∩ endPoint φ I b₀ t₀ ⁻¹' O) ∩ {z | z.2 < 1/4}) := by
    have h : ContinuousOn (endPoint φ I b₀ t₀) U :=
      (continuousOn_cylPoint φ I p₀ (endTau t₀) (continuous_endTau t₀)).mono
        (fun z hz => hz.1.1)
    exact (h.isOpen_inter_preimage hUo hO).inter (isOpen_lt continuous_snd continuous_const)
  have hz₀W : z₀ ∈ (U ∩ endPoint φ I b₀ t₀ ⁻¹' O) ∩ {z | z.2 < 1/4} := by
    refine ⟨⟨hz₀U, ?_⟩, by show (0:ℝ) < 1/4; norm_num⟩
    show endPoint φ I b₀ t₀ z₀ ∈ O
    rw [hPz₀]
    have h : (⟨_, hp⟩ : ↥(famSpace S φ I)) ∈ Subtype.val ⁻¹' O := by
      rw [hOeq]
      exact hreg
    exact h
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW z₀ hz₀W
  set b : ℝ := min (min ρ δ) (1/4) with hbdef
  have hb0 : 0 < b := lt_min (lt_min hρ hδ) (by norm_num)
  have hbρ : b ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hbδ : b ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hΨ0 : Ψ 0 z₀ = (c b₀, 0) := by
    have h := huni 0 z₀ 0 (by rw [norm_zero]; exact hδ) (lt_of_le_of_lt (dist_self z₀).le hδ)
      (by rw [map_zero, add_zero]; exact lt_of_le_of_lt (dist_self z₀.1).le hδ)
      (by
        rw [map_zero, add_zero]
        rw [hGt _ (by exact le_refl (0:ℝ))]
        exact hGz₀)
    rw [map_zero, add_zero] at h
    exact h
  have hcat : ContinuousAt (fun p : VFC.Rn r × ((VFC.Rn n × Obs (famDim φ) I) × ℝ) =>
      (Ψ p.1 p.2, p.2.2)) (0, z₀) := by
    have h1 : ContinuousAt (fun p : VFC.Rn r × ((VFC.Rn n × Obs (famDim φ) I) × ℝ) => Ψ p.1 p.2)
        (0, z₀) :=
      hcont.continuousAt (prod_mem_nhds (Metric.ball_mem_nhds _ hδ) (Metric.ball_mem_nhds _ hδ))
    exact h1.prod (continuous_snd.comp continuous_snd).continuousAt
  have hev : ∀ᶠ p in 𝓝 ((0 : VFC.Rn r), z₀), dist (Ψ p.1 p.2, p.2.2) z₀ < b := by
    have h := hcat.preimage_mem_nhds (t := Metric.ball z₀ b) (by
      show Metric.ball z₀ b ∈ 𝓝 (Ψ 0 z₀, z₀.2)
      rw [hΨ0]
      exact Metric.ball_mem_nhds z₀ hb0)
    exact h
  obtain ⟨a₁, ha₁, h₁⟩ := Metric.eventually_nhds_iff.1 hev
  set a : ℝ := min a₁ b with hadef
  have ha0 : 0 < a := lt_min ha₁ hb0
  have haa : a ≤ a₁ := min_le_left _ _
  have hab : a ≤ b := min_le_right _ _
  have haδ : a ≤ δ := hab.trans hbδ
  refine ⟨{ Ψ := Ψ, N := N, a := a, b := b, ha := ha0, hab := hab, hb := min_le_right _ _,
            cont := ?_, maps := ?_, good := ?_, solve := ?_, range := ?_, contEq := ?_,
            unique := ?_ }⟩
  · exact hcont.mono (Set.prod_mono (Metric.ball_subset_ball haδ) (Metric.ball_subset_ball haδ))
  · intro v p hv hpd
    have h : dist (v, p) ((0 : VFC.Rn r), z₀) < a₁ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (lt_of_lt_of_le hpd haa)
      show dist v 0 < a₁
      rw [dist_zero_right]
      exact lt_of_lt_of_le hv haa
    have h' := h₁ h
    exact h'
  · intro z hz
    have hzW := hρW (Metric.mem_ball.2 (lt_of_lt_of_le hz hbρ))
    obtain ⟨⟨hzU, hzO⟩, _⟩ := hzW
    refine ⟨hzU.1.1, hzU.2, hzU.1.2.2.2, fun _ h => ?_⟩
    have h' : (⟨_, h⟩ : ↥(famSpace S φ I)) ∈ Subtype.val ⁻¹' O := hzO
    rwa [hOeq] at h'
  · intro v p hv hpd h0p
    have h := hsolve v p (lt_of_lt_of_le hv haδ) (lt_of_lt_of_le hpd haδ)
    rwa [hGt (Ψ v p, p.2) h0p] at h
  · intro v p hv hpd
    exact hrange v p (lt_of_lt_of_le hv haδ) (lt_of_lt_of_le hpd haδ)
  · refine hG.continuousOn.mono (fun z hz => ⟨?_, hz.2⟩)
    exact (hρW (Metric.ball_subset_ball hbρ hz.1)).1.1
  · intro v p ν hv hpd hq h0p hG'
    refine huni v p ν (lt_of_lt_of_le hv haδ) (lt_of_lt_of_le hpd hbδ)
      (lt_of_lt_of_le hq hbδ) ?_
    rw [hGt (p.1 + N ν, p.2) h0p]
    exact hG'

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom
end
