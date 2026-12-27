import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Prism

/-! Uniqueness of the local orientation class of a Riemann surface.

Vertices are measured from the image `w` of the point.  A positive triangle containing `w` in its
interior is the same thing as a triple with all three signed areas `det (vᵢ, vᵢ₊₁)` positive, and
this set of triples is path connected.  Shrinking first keeps every intermediate triangle inside
the chart. -/

noncomputable section

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic

/-- The signed area `det (u, v)`. -/
noncomputable def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Vertex triples of positive triangles containing `0` in their interior. -/
def Good (v : Fin 3 → ℂ) : Prop :=
  0 < cross (v 0) (v 1) ∧ 0 < cross (v 1) (v 2) ∧ 0 < cross (v 2) (v 0)

theorem cross_smul_left (s : ℝ) (u v : ℂ) : cross (s • u) v = s * cross u v := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem cross_smul_right (s : ℝ) (u v : ℂ) : cross u (s • v) = s * cross u v := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem cross_mul (m u v : ℂ) : cross (m * u) (m * v) = Complex.normSq m * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem good_smul {v : Fin 3 → ℂ} (hv : Good v) {s : ℝ} (hs : 0 < s) : Good (s • v) := by
  obtain ⟨h0, h1, h2⟩ := hv
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Pi.smul_apply, cross_smul_left, cross_smul_right]
      exact mul_pos hs (mul_pos hs (by assumption))

theorem good_mul {v : Fin 3 → ℂ} (hv : Good v) {m : ℂ} (hm : m ≠ 0) :
    Good (fun i => m * v i) := by
  obtain ⟨h0, h1, h2⟩ := hv
  have := Complex.normSq_pos.2 hm
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [cross_mul]
      exact mul_pos this (by assumption)

/-- The point of the triangle with vertex triple `v`. -/
noncomputable def tri (v : Fin 3 → ℂ) (p : stdSimplex ℝ (Fin 3)) : ℂ :=
  triangleMap (v 0) (v 1) (v 2) p

theorem sum_three (p : stdSimplex ℝ (Fin 3)) : p.1 0 + p.1 1 + p.1 2 = 1 := by
  have := p.2.2
  rwa [Fin.sum_univ_three] at this

theorem triangle_translate (w a b c : ℂ) (p : stdSimplex ℝ (Fin 3)) :
    triangleMap a b c p = w + tri ![a - w, b - w, c - w] p := by
  have h : ((p.1 0 : ℝ) : ℂ) + (p.1 1 : ℂ) + (p.1 2 : ℂ) = 1 := by exact_mod_cast sum_three p
  show p.1 0 • a + p.1 1 • b + p.1 2 • c =
    w + (p.1 0 • (a - w) + p.1 1 • (b - w) + p.1 2 • (c - w))
  simp only [Complex.real_smul]
  linear_combination w * h

theorem tri_smul (s : ℝ) (v : Fin 3 → ℂ) (p : stdSimplex ℝ (Fin 3)) :
    tri (s • v) p = s • tri v p := by
  show p.1 0 • (s • v 0) + p.1 1 • (s • v 1) + p.1 2 • (s • v 2) =
    s • (p.1 0 • v 0 + p.1 1 • v 1 + p.1 2 • v 2)
  simp only [Complex.real_smul]
  ring

theorem continuous_tri {X : Type*} [TopologicalSpace X] (u : X → Fin 3 → ℂ) (hu : Continuous u)
    (q : X → stdSimplex ℝ (Fin 3)) (hq : Continuous q) : Continuous fun x => tri (u x) (q x) := by
  have hp : ∀ i, Continuous fun x => (q x).1 i :=
    fun i => (continuous_apply i).comp (continuous_subtype_val.comp hq)
  have hv : ∀ i, Continuous fun x => u x i := fun i => (continuous_apply i).comp hu
  exact (((hp 0).smul (hv 0)).add ((hp 1).smul (hv 1))).add ((hp 2).smul (hv 2))

theorem norm_tri_le (v : Fin 3 → ℂ) (p : stdSimplex ℝ (Fin 3)) {M : ℝ} (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖tri v p‖ ≤ M := by
  have h : ∀ i, ‖p.1 i • v i‖ ≤ p.1 i * M := by
    intro i
    rw [norm_smul, Real.norm_of_nonneg (p.2.1 i)]
    exact mul_le_mul_of_nonneg_left (hv i) (p.2.1 i)
  calc ‖tri v p‖ ≤ ‖p.1 0 • v 0‖ + ‖p.1 1 • v 1‖ + ‖p.1 2 • v 2‖ := norm_add₃_le
    _ ≤ p.1 0 * M + p.1 1 * M + p.1 2 * M := add_le_add (add_le_add (h 0) (h 1)) (h 2)
    _ = M := by rw [← add_mul, ← add_mul, sum_three, one_mul]

/-- The boundary of a good triangle misses `0`. -/
theorem tri_ne_zero {v : Fin 3 → ℂ} (hv : Good v) (p : stdSimplex ℝ (Fin 3)) (k : Fin 3)
    (hk : p.1 k = 0) : tri v p ≠ 0 := by
  intro h0
  obtain ⟨c01, c12, c20⟩ := hv
  have e1 : cross (v 1) (tri v p) = p.1 2 * cross (v 1) (v 2) - p.1 0 * cross (v 0) (v 1) := by
    simp only [tri, triangleMap, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    ring
  have e2 : cross (v 2) (tri v p) = p.1 0 * cross (v 2) (v 0) - p.1 1 * cross (v 1) (v 2) := by
    simp only [tri, triangleMap, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    ring
  have e0 : cross (v 0) (tri v p) = p.1 1 * cross (v 0) (v 1) - p.1 2 * cross (v 2) (v 0) := by
    simp only [tri, triangleMap, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    ring
  have z : ∀ u : ℂ, cross u (tri v p) = 0 := fun u => by rw [h0]; simp [cross]
  rw [z] at e0 e1 e2
  have hs := sum_three p
  have zero_of : ∀ {a c : ℝ}, 0 < c → a * c = 0 → a = 0 := fun hc h =>
    (mul_eq_zero.1 h).resolve_right hc.ne'
  have all : p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.1 2 = 0 := by
    fin_cases k
    · have h0' : p.1 0 = 0 := hk
      rw [h0', zero_mul] at e1 e2
      exact ⟨h0', zero_of c12 (by linarith), zero_of c12 (by linarith)⟩
    · have h1' : p.1 1 = 0 := hk
      rw [h1', zero_mul] at e0 e2
      exact ⟨zero_of c20 (by linarith), h1', zero_of c20 (by linarith)⟩
    · have h2' : p.1 2 = 0 := hk
      rw [h2', zero_mul] at e0 e1
      exact ⟨zero_of c01 (by linarith), zero_of c01 (by linarith), h2'⟩
  rw [all.1, all.2.1, all.2.2] at hs
  norm_num at hs

/-- A point interior to a positive triangle lies strictly to the left of an edge. -/
theorem edge_pos {a b c w : ℂ} (h : 0 < cross (b - a) (c - a))
    (hw : w ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ))) : 0 < cross (b - a) (w - a) := by
  have nonneg : ∀ y ∈ convexHull ℝ ({a, b, c} : Set ℂ), 0 ≤ cross (b - a) (y - a) := by
    intro y hy
    have hconv : Convex ℝ {y : ℂ | 0 ≤ cross (b - a) (y - a)} := by
      intro y hy y' hy' s t hs ht hst
      show 0 ≤ cross (b - a) (s • y + t • y' - a)
      have key : cross (b - a) (s • y + t • y' - a) =
          s * cross (b - a) (y - a) + t * cross (b - a) (y' - a) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
      rw [key]
      exact add_nonneg (mul_nonneg hs hy) (mul_nonneg ht hy')
    refine convexHull_min ?_ hconv hy
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    show 0 ≤ cross (b - a) (y - a)
    rcases hy with h' | h' | h'
    · rw [h', sub_self]
      simp [cross]
    · rw [h']
      have : cross (b - a) (b - a) = 0 := by
        unfold cross
        ring
      exact this.ge
    · rw [h']
      exact h.le
  refine lt_of_le_of_ne (nonneg w (interior_subset hw)) fun h0 => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  have hne : c - a ≠ 0 := by
    intro h'
    rw [h'] at h
    simp [cross] at h
  have hnorm : 0 < ‖c - a‖ := norm_pos_iff.2 hne
  set t : ℝ := ε / 2 / ‖c - a‖ with ht
  have htpos : 0 < t := by
    rw [ht]
    positivity
  have hmem : w - t • (c - a) ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : w - t • (c - a) - w = -(t • (c - a)) := by abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg htpos.le, ht,
      div_mul_cancel₀ _ hnorm.ne']
    linarith
  have h1 := nonneg _ (interior_subset hmem)
  have e : cross (b - a) (w - t • (c - a) - a) =
      cross (b - a) (w - a) - t * cross (b - a) (c - a) := by
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  rw [e, ← h0] at h1
  linarith [mul_pos htpos h]

theorem good_of {a b c w : ℂ} (h : IsPositiveTriangle a b c)
    (hw : w ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ))) : Good ![a - w, b - w, c - w] := by
  have h1 : 0 < cross (b - a) (c - a) := by
    have e : ((starRingEnd ℂ) (b - a) * (c - a)).im = cross (b - a) (c - a) := by
      simp only [cross, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    exact e ▸ h
  have h2 : 0 < cross (c - b) (a - b) := by
    have e : cross (c - b) (a - b) = cross (b - a) (c - a) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]
      ring
    rw [e]
    exact h1
  have h3 : 0 < cross (a - c) (b - c) := by
    have e : cross (a - c) (b - c) = cross (b - a) (c - a) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]
      ring
    rw [e]
    exact h1
  have r1 : ({b, c, a} : Set ℂ) = {a, b, c} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have r2 : ({c, a, b} : Set ℂ) = {a, b, c} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have e1 := edge_pos h1 hw
  have e2 : 0 < cross (c - b) (w - b) := edge_pos (c := a) h2 (by rw [r1]; exact hw)
  have e3 : 0 < cross (a - c) (w - c) := edge_pos (c := b) h3 (by rw [r2]; exact hw)
  have f : ∀ x y : ℂ, cross (x - w) (y - w) = cross (y - x) (w - x) := fun x y => by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  refine ⟨?_, ?_, ?_⟩
  · show 0 < cross (a - w) (b - w)
    rw [f]
    exact e1
  · show 0 < cross (b - w) (c - w)
    rw [f]
    exact e2
  · show 0 < cross (c - w) (a - w)
    rw [f]
    exact e3

/-! ### Connectedness of the good triples -/

/-- The reference triple `(1, -1/2 + i, -1/2 - i)`. -/
noncomputable def base : Fin 3 → ℂ :=
  ![1, ((-(1/2) : ℝ) : ℂ) + Complex.I, ((-(1/2) : ℝ) : ℂ) - Complex.I]

theorem joined_of_line {u v : Fin 3 → ℂ} (f : ℝ → Fin 3 → ℂ) (hf : Continuous f) (h0 : f 0 = u)
    (h1 : f 1 = v) (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Good (f t)) :
    JoinedIn {v | Good v} u v := by
  refine JoinedIn.ofLine hf.continuousOn h0 h1 ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hg t ht

theorem convex_pos {t α : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hα : 0 < α) :
    0 < (1 - t) + t * α := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
    linarith
  · have := mul_nonneg ht.1 hα.le
    linarith

theorem good_norm {x y : ℝ} (h : x + y < 0) :
    Good ![1, (x : ℂ) + Complex.I, (y : ℂ) - Complex.I] := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 < cross 1 ((x : ℂ) + Complex.I)
    simp [cross]
  · show 0 < cross ((x : ℂ) + Complex.I) ((y : ℂ) - Complex.I)
    simp [cross]
    linarith
  · show 0 < cross ((y : ℂ) - Complex.I) 1
    simp [cross]

theorem join_base {v : Fin 3 → ℂ} (hv : Good v) : JoinedIn {v | Good v} v base := by
  have hv0 : v 0 ≠ 0 := by
    intro h
    have := hv.1
    rw [h] at this
    simp [cross] at this
  set v' : Fin 3 → ℂ := fun i => (v 0)⁻¹ * v i with hv'
  have g' : Good v' := good_mul hv (inv_ne_zero hv0)
  have v'0 : v' 0 = 1 := inv_mul_cancel₀ hv0
  have step1 : JoinedIn {v | Good v} v v' := by
    refine joined_of_line (fun t i => Complex.exp ((t : ℂ) * Complex.log (v 0)⁻¹) * v i) ?_ ?_ ?_ ?_
    · refine continuous_pi fun i => ?_
      exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const
    · funext i
      simp
    · funext i
      simp only [hv', Complex.ofReal_one, one_mul, Complex.exp_log (inv_ne_zero hv0)]
    · intro t _
      exact good_mul hv (Complex.exp_ne_zero _)
  set α : ℝ := (v' 1).im with hα
  set β : ℝ := -(v' 2).im with hβ
  have αpos : 0 < α := by
    have := g'.1
    rw [v'0] at this
    simpa [cross] using this
  have βpos : 0 < β := by
    have := g'.2.2
    rw [v'0] at this
    simp [cross] at this
    rw [hβ]
    linarith
  set x : ℝ := (v' 1).re / α with hx
  set y : ℝ := (v' 2).re / β with hy
  set v'' : Fin 3 → ℂ := ![1, (x : ℂ) + Complex.I, (y : ℂ) - Complex.I] with hv''
  have e1 : α⁻¹ • v' 1 = (x : ℂ) + Complex.I := by
    refine Complex.ext ?_ ?_
    · simp [hx, div_eq_inv_mul]
    · simp [← hα, αpos.ne']
  have e2 : β⁻¹ • v' 2 = (y : ℂ) - Complex.I := by
    refine Complex.ext ?_ ?_
    · simp [hy, div_eq_inv_mul]
    · have : (v' 2).im = -β := by rw [hβ, neg_neg]
      simp [this, βpos.ne']
  have step2 : JoinedIn {v | Good v} v' v'' := by
    refine joined_of_line
      (fun t => ![1, ((1 - t) + t * α⁻¹) • v' 1, ((1 - t) + t * β⁻¹) • v' 2]) ?_ ?_ ?_ ?_
    · refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact ((continuous_const.sub continuous_id).add
          (continuous_id.mul continuous_const)).smul continuous_const
      · exact ((continuous_const.sub continuous_id).add
          (continuous_id.mul continuous_const)).smul continuous_const
    · funext i
      fin_cases i <;> simp [v'0]
    · funext i
      fin_cases i <;> simp [hv'', e1, e2]
    · intro t ht
      have s1 := convex_pos ht (inv_pos.2 αpos)
      have s2 := convex_pos ht (inv_pos.2 βpos)
      obtain ⟨c01, c12, c20⟩ := g'
      rw [v'0] at c01 c20
      refine ⟨?_, ?_, ?_⟩
      · show 0 < cross 1 (((1 - t) + t * α⁻¹) • v' 1)
        rw [cross_smul_right]
        exact mul_pos s1 c01
      · show 0 < cross (((1 - t) + t * α⁻¹) • v' 1) (((1 - t) + t * β⁻¹) • v' 2)
        rw [cross_smul_left, cross_smul_right]
        exact mul_pos s1 (mul_pos s2 c12)
      · show 0 < cross (((1 - t) + t * β⁻¹) • v' 2) 1
        rw [cross_smul_left]
        exact mul_pos s2 c20
  have hxy : x + y < 0 := by
    have g'' : Good v'' := step2.target_mem
    have h : 0 < cross ((x : ℂ) + Complex.I) ((y : ℂ) - Complex.I) := g''.2.1
    simp [cross] at h
    linarith
  have step3 : JoinedIn {v | Good v} v'' base := by
    refine joined_of_line (fun t => ![1, (((1 - t) * x + t * (-(1/2)) : ℝ) : ℂ) + Complex.I,
      (((1 - t) * y + t * (-(1/2)) : ℝ) : ℂ) - Complex.I]) ?_ ?_ ?_ ?_
    · have c : ∀ z : ℝ, Continuous fun t : ℝ => (((1 - t) * z + t * (-(1/2)) : ℝ) : ℂ) := fun z =>
        Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact (c x).add continuous_const
      · exact (c y).sub continuous_const
    · funext i
      fin_cases i <;> simp [hv'']
    · funext i
      fin_cases i <;> simp [base]
    · intro t ht
      refine good_norm ?_
      have := convex_pos (α := -(x + y)) ht (by linarith)
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        linarith
      · have h2 : (1 - t) * (x + y) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hxy.le
        nlinarith
  exact step1.trans (step2.trans step3)

/-! ### Passing to the surface -/

variable {S : NormalizingSurface}

/-- The singular triangle of the surface with vertex triple `v` around `z`. -/
noncomputable def simplexOf (z : S.carrier) (v : Fin 3 → ℂ)
    (h : ∀ p, chartAt ℂ z z + tri v p ∈ (chartAt ℂ z).target) : Simplex 2 S.carrier :=
  ⟨fun p => (chartAt ℂ z).symm (chartAt ℂ z z + tri v p),
    (chartAt ℂ z).continuousOn_symm.comp_continuous
      (continuous_const.add (continuous_tri (fun _ => v) continuous_const id continuous_id)) h⟩

theorem symm_ne (z : S.carrier) {v : Fin 3 → ℂ} (hv : Good v) (p : stdSimplex ℝ (Fin 3))
    (k : Fin 3) (hk : p.1 k = 0)
    (h : chartAt ℂ z z + tri v p ∈ (chartAt ℂ z).target) :
    (chartAt ℂ z).symm (chartAt ℂ z z + tri v p) ∈ ({z}ᶜ : Set S.carrier) := by
  intro heq
  have h2 : chartAt ℂ z ((chartAt ℂ z).symm (chartAt ℂ z z + tri v p)) = chartAt ℂ z z :=
    congrArg (chartAt ℂ z) (Set.mem_singleton_iff.1 heq)
  rw [(chartAt ℂ z).right_inv h] at h2
  exact tri_ne_zero hv p k hk (add_right_eq_self.1 h2)

theorem cyc (z : S.carrier) (v : Fin 3 → ℂ)
    (h : ∀ p, chartAt ℂ z z + tri v p ∈ (chartAt ℂ z).target) (hv : Good v) :
    Finsupp.single (simplexOf z v h) (1 : ℤ) ∈ relCycles ({z}ᶜ : Set S.carrier) 2 :=
  mem_relCycles_of_boundary _ fun p k hk => symm_ne z hv p k hk (h p)

/-- The relative class of the triangle with vertex triple `v`. -/
noncomputable def cls (z : S.carrier) (v : Fin 3 → ℂ)
    (h : ∀ p, chartAt ℂ z z + tri v p ∈ (chartAt ℂ z).target) (hv : Good v) :
    relHomology 2 S.carrier ({z}ᶜ : Set S.carrier) :=
  relClass (Finsupp.single (simplexOf z v h) 1) (cyc z v h hv)

theorem cls_eq_of_path (z : S.carrier) (u : unitInterval → Fin 3 → ℂ) (hu : Continuous u)
    (hg : ∀ s, Good (u s))
    (ht : ∀ s p, chartAt ℂ z z + tri (u s) p ∈ (chartAt ℂ z).target)
    (v₀ v₁ : Fin 3 → ℂ) (e₀ : u 0 = v₀) (e₁ : u 1 = v₁)
    (h₀ : ∀ p, chartAt ℂ z z + tri v₀ p ∈ (chartAt ℂ z).target)
    (h₁ : ∀ p, chartAt ℂ z z + tri v₁ p ∈ (chartAt ℂ z).target)
    (g₀ : Good v₀) (g₁ : Good v₁) : cls z v₀ h₀ g₀ = cls z v₁ h₁ g₁ := by
  subst e₀ e₁
  let H : C(unitInterval × stdSimplex ℝ (Fin 3), S.carrier) :=
    ⟨fun x => (chartAt ℂ z).symm (chartAt ℂ z z + tri (u x.1) x.2),
      (chartAt ℂ z).continuousOn_symm.comp_continuous
        (continuous_const.add (continuous_tri (fun x : unitInterval × stdSimplex ℝ (Fin 3) => u x.1)
          (hu.comp continuous_fst) (fun x => x.2) continuous_snd))
        (fun x => ht x.1 x.2)⟩
  exact class_eq_of_homotopy H (fun s p k hk => symm_ne z (hg s) p k hk (ht s p)) _ _
    (fun _ => rfl) (fun _ => rfl) _ _

theorem proved : ∀ S : NormalizingSurface,
    ∀ z : S.carrier, (localOrientationClasses S z).Subsingleton := by
  rintro S z γ₁ ⟨σ₁, a₁, b₁, c₁, k₁, pos₁, int₁, tgt₁, eq₁, rfl⟩
    γ₂ ⟨σ₂, a₂, b₂, c₂, k₂, pos₂, int₂, tgt₂, eq₂, rfl⟩
  set w : ℂ := chartAt ℂ z z with hw
  set v₁ : Fin 3 → ℂ := ![a₁ - w, b₁ - w, c₁ - w] with hv₁
  set v₂ : Fin 3 → ℂ := ![a₂ - w, b₂ - w, c₂ - w] with hv₂
  have g₁ : Good v₁ := good_of pos₁ int₁
  have g₂ : Good v₂ := good_of pos₂ int₂
  have wtgt : w ∈ (chartAt ℂ z).target := (chartAt ℂ z).map_source (mem_chart_source ℂ z)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (chartAt ℂ z).open_target w wtgt
  have joined : JoinedIn {v | Good v} v₁ v₂ := (join_base g₁).trans (join_base g₂).symm
  set P := joined.somePath with hP
  have gP : ∀ s, Good (P s) := fun s => joined.somePath_mem s
  have bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s i, ‖P s i‖ ≤ M := by
    have : IsCompact (Set.range P) := isCompact_range P.continuous
    obtain ⟨M, hM⟩ := this.isBounded.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun s i =>
      (norm_le_pi_norm (P s) i).trans ((hM _ ⟨s, rfl⟩).trans (le_max_left _ _))⟩
  obtain ⟨M, M0, hM⟩ := bound
  set r : ℝ := min 1 (ρ / (M + 1)) with hr
  have rpos : 0 < r := lt_min one_pos (div_pos hρ (by linarith))
  have r1 : r ≤ 1 := min_le_left _ _
  have small : ∀ s p, w + tri (r • P s) p ∈ (chartAt ℂ z).target := by
    intro s p
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, tri_smul, norm_smul,
      Real.norm_of_nonneg rpos.le]
    have h1 : ‖tri (P s) p‖ ≤ M := norm_tri_le _ _ (hM s)
    have h2 : r * (M + 1) ≤ ρ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    calc r * ‖tri (P s) p‖ ≤ r * M := mul_le_mul_of_nonneg_left h1 rpos.le
      _ < ρ := by linarith
  -- shrinking one of the given triangles
  have shrink : ∀ (a b c : ℂ) (v : Fin 3 → ℂ), v = ![a - w, b - w, c - w] →
      (∀ p, triangleMap a b c p ∈ (chartAt ℂ z).target) →
      w ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) → ∀ (g : Good v)
      (h₀ : ∀ p, w + tri v p ∈ (chartAt ℂ z).target)
      (h₁ : ∀ p, w + tri (r • v) p ∈ (chartAt ℂ z).target),
      cls z v h₀ g = cls z (r • v) h₁ (good_smul g rpos) := by
    intro a b c v hv tgt int g h₀ h₁
    have hr' : Convex ℝ (Set.range (triangleMap a b c)) := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ s t hs ht hst
      refine ⟨⟨s • p.1 + t • q.1, convex_stdSimplex ℝ (Fin 3) p.2 q.2 hs ht hst⟩, ?_⟩
      show (s * p.1 0 + t * q.1 0) • a + (s * p.1 1 + t * q.1 1) • b +
          (s * p.1 2 + t * q.1 2) • c =
        s • (p.1 0 • a + p.1 1 • b + p.1 2 • c) + t • (q.1 0 • a + q.1 1 • b + q.1 2 • c)
      simp only [Complex.real_smul]
      push_cast
      ring
    have hull : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ Set.range (triangleMap a b c) := by
      refine convexHull_min ?_ hr'
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with h' | h' | h'
      · exact ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩, by simp [triangleMap, h']⟩
      · exact ⟨⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩, by simp [triangleMap, h']⟩
      · exact ⟨⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩, by simp [triangleMap, h']⟩
    have coef : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) + s * r := fun s => convex_pos s.2 rpos
    have coef1 : ∀ s : unitInterval, (1 - (s : ℝ)) + s * r ≤ 1 := fun s => by
      have := mul_le_mul_of_nonneg_left r1 s.2.1
      linarith
    have tgtu : ∀ (s : unitInterval) p,
        w + tri (((1 - (s : ℝ)) + s * r) • v) p ∈ (chartAt ℂ z).target := by
      intro s p
      set t : ℝ := (1 - (s : ℝ)) + s * r with ht
      have m1 : w ∈ Set.range (triangleMap a b c) := hull (interior_subset int)
      have m2 : w + tri v p ∈ Set.range (triangleMap a b c) := by
        rw [hv, ← triangle_translate]
        exact ⟨p, rfl⟩
      have m := hr' m1 m2 (sub_nonneg.2 (coef1 s)) (coef s).le (by ring : (1 - t) + t = 1)
      have e : (1 - t) • w + t • (w + tri v p) = w + tri (t • v) p := by
        rw [tri_smul, smul_add, sub_smul, one_smul]
        abel
      rw [e] at m
      obtain ⟨q, hq⟩ := m
      rw [← hq]
      exact tgt q
    refine cls_eq_of_path z (fun s => ((1 - (s : ℝ)) + s * r) • v) ?_
      (fun s => good_smul g (coef s)) tgtu _ _ ?_ ?_ _ _ _ _
    · exact ((continuous_const.sub continuous_subtype_val).add
        (continuous_subtype_val.mul continuous_const)).smul continuous_const
    · simp
    · simp
  have h₁ : ∀ p, w + tri v₁ p ∈ (chartAt ℂ z).target := fun p => by
    rw [hv₁, ← triangle_translate]
    exact tgt₁ p
  have h₂ : ∀ p, w + tri v₂ p ∈ (chartAt ℂ z).target := fun p => by
    rw [hv₂, ← triangle_translate]
    exact tgt₂ p
  have s₁ : σ₁ = simplexOf z v₁ h₁ := by
    refine ContinuousMap.ext fun p => ?_
    show σ₁ p = (chartAt ℂ z).symm (w + tri v₁ p)
    rw [eq₁ p, hv₁, ← triangle_translate]
  have s₂ : σ₂ = simplexOf z v₂ h₂ := by
    refine ContinuousMap.ext fun p => ?_
    show σ₂ p = (chartAt ℂ z).symm (w + tri v₂ p)
    rw [eq₂ p, hv₂, ← triangle_translate]
  have t₁ : ∀ p, w + tri (r • v₁) p ∈ (chartAt ℂ z).target := by
    intro p
    have := small 0 p
    rwa [hP, Path.source] at this
  have t₂ : ∀ p, w + tri (r • v₂) p ∈ (chartAt ℂ z).target := by
    intro p
    have := small 1 p
    rwa [hP, Path.target] at this
  have mid : cls z (r • v₁) t₁ (good_smul g₁ rpos) = cls z (r • v₂) t₂ (good_smul g₂ rpos) := by
    refine cls_eq_of_path z (fun s => r • P s) (P.continuous.const_smul r)
      (fun s => good_smul (gP s) rpos) small _ _ ?_ ?_ _ _ _ _
    · show r • P 0 = r • v₁
      rw [P.source]
    · show r • P 1 = r • v₂
      rw [P.target]
  have total : cls z v₁ h₁ g₁ = cls z v₂ h₂ g₂ := by
    rw [shrink a₁ b₁ c₁ v₁ hv₁ tgt₁ int₁ g₁ h₁ t₁, mid,
      ← shrink a₂ b₂ c₂ v₂ hv₂ tgt₂ int₂ g₂ h₂ t₂]
  subst s₁ s₂
  exact total

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic

end
