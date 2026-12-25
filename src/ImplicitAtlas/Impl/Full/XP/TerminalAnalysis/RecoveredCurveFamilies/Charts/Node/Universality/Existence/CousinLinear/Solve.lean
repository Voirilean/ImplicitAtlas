import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Datum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Lift

/-!
# Solving the linearised nodal Cousin problem with uniform bounds

On a buffered working cover of a nodal central fibre, the linear problem
`(v, w, u, uy) ↦ (KS v + δw, KSx v + δx, KSy v + δy, dτ v)` is solved for every compatible datum,
given that the homogeneous problem has no solutions (`hinj`) and that the data with `v = 0` are
spanned modulo coboundaries by `3g - 3 + n - δ` classes. When every compatible datum is solvable,
the solution operator is bounded for the supremum norms.

`solve`: the quotient of the compatible data by the coboundaries of admissible fields has dimension
at most `3g - 3 + n` (the given classes and the `δ` smoothing directions), and the base directions
embed into it, so they fill it.

`solve_bounded`: the unique solution of a bounded datum is bounded, and the graph of the solution
operator between the Banach spaces of bounded holomorphic functions is closed. Compactness is read
in a slightly larger working cover, still inside the radius buffer.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.SolveAux

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

private lemma analyticAt_deriv' {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (deriv f) x := by
  obtain ⟨s, hs, ho, hx⟩ := _root_.mem_nhds_iff.1 h.eventually_analyticAt
  exact AnalyticOnNhd.deriv (s := s) (fun y hy => hs hy) x hx

/-! ## Linearity in the base direction -/

/-- The derivative of a function on the base at a point. -/
def dB (c : F.B) (f : F.B → ℂ) : BaseModel g n →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) f c

theorem KS_dB (i j : Fin D.m) (v : BaseModel g n) (z : ℂ) :
    D.KS i j v z = dB b (fun s => D.φ j (D.ψ i z s)) v / deriv (D.G i j) z := rfl

theorem KSx_dB (i : Fin D.m) (j : Fin D.δ) (v : BaseModel g n) (z : ℂ) :
    D.KSx i j v z = dB b (fun s => D.X j (D.ψ i z s)) v / deriv (D.Xb i j) z := rfl

theorem KSy_dB (i : Fin D.m) (j : Fin D.δ) (v : BaseModel g n) (z : ℂ) :
    D.KSy i j v z = dB b (fun s => D.Y j (D.ψ i z s)) v / deriv (D.Yb i j) z := rfl

theorem dτ_dB (v : BaseModel g n) (j : Fin D.δ) : D.dτ v j = dB b (D.τ j) v := rfl

theorem KS_add (i j : Fin D.m) (v v' : BaseModel g n) (z : ℂ) :
    D.KS i j (v + v') z = D.KS i j v z + D.KS i j v' z := by
  simp only [KS_dB, map_add, add_div]

theorem KS_smul (i j : Fin D.m) (c : ℂ) (v : BaseModel g n) (z : ℂ) :
    D.KS i j (c • v) z = c * D.KS i j v z := by
  simp only [KS_dB, map_smul, smul_eq_mul, mul_div_assoc]

theorem KS_sub (i j : Fin D.m) (v v' : BaseModel g n) (z : ℂ) :
    D.KS i j (v - v') z = D.KS i j v z - D.KS i j v' z := by
  simp only [KS_dB, map_sub, sub_div]

theorem KSx_add (i : Fin D.m) (j : Fin D.δ) (v v' : BaseModel g n) (z : ℂ) :
    D.KSx i j (v + v') z = D.KSx i j v z + D.KSx i j v' z := by
  simp only [KSx_dB, map_add, add_div]

theorem KSx_smul (i : Fin D.m) (j : Fin D.δ) (c : ℂ) (v : BaseModel g n) (z : ℂ) :
    D.KSx i j (c • v) z = c * D.KSx i j v z := by
  simp only [KSx_dB, map_smul, smul_eq_mul, mul_div_assoc]

theorem KSx_sub (i : Fin D.m) (j : Fin D.δ) (v v' : BaseModel g n) (z : ℂ) :
    D.KSx i j (v - v') z = D.KSx i j v z - D.KSx i j v' z := by
  simp only [KSx_dB, map_sub, sub_div]

theorem KSy_add (i : Fin D.m) (j : Fin D.δ) (v v' : BaseModel g n) (z : ℂ) :
    D.KSy i j (v + v') z = D.KSy i j v z + D.KSy i j v' z := by
  simp only [KSy_dB, map_add, add_div]

theorem KSy_smul (i : Fin D.m) (j : Fin D.δ) (c : ℂ) (v : BaseModel g n) (z : ℂ) :
    D.KSy i j (c • v) z = c * D.KSy i j v z := by
  simp only [KSy_dB, map_smul, smul_eq_mul, mul_div_assoc]

theorem KSy_sub (i : Fin D.m) (j : Fin D.δ) (v v' : BaseModel g n) (z : ℂ) :
    D.KSy i j (v - v') z = D.KSy i j v z - D.KSy i j v' z := by
  simp only [KSy_dB, map_sub, sub_div]

theorem dτ_add (v v' : BaseModel g n) (j : Fin D.δ) : D.dτ (v + v') j = D.dτ v j + D.dτ v' j := by
  simp only [dτ_dB, map_add]

theorem dτ_smul (c : ℂ) (v : BaseModel g n) (j : Fin D.δ) : D.dτ (c • v) j = c * D.dτ v j := by
  simp only [dτ_dB, map_smul, smul_eq_mul]

theorem dτ_sub (v v' : BaseModel g n) (j : Fin D.δ) : D.dτ (v - v') j = D.dτ v j - D.dτ v' j := by
  simp only [dτ_dB, map_sub]

/-! ## Linearity of the coboundaries -/

theorem δw_add (w w' : Fin D.m → ℂ → ℂ) (i j : Fin D.m) (z : ℂ) :
    D.δw (w + w') i j z = D.δw w i j z + D.δw w' i j z := by
  simp only [WorkingCover.δw, Pi.add_apply]; ring

theorem δw_smul (c : ℂ) (w : Fin D.m → ℂ → ℂ) (i j : Fin D.m) (z : ℂ) :
    D.δw (c • w) i j z = c * D.δw w i j z := by
  simp only [WorkingCover.δw, Pi.smul_apply, smul_eq_mul]; ring

theorem δw_sub (w w' : Fin D.m → ℂ → ℂ) (i j : Fin D.m) (z : ℂ) :
    D.δw (w - w') i j z = D.δw w i j z - D.δw w' i j z := by
  simp only [WorkingCover.δw, Pi.sub_apply]; ring

theorem δx_add (w w' : Fin D.m → ℂ → ℂ) (u u' : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ)
    (z : ℂ) : D.δx (w + w') (u + u') i j z = D.δx w u i j z + D.δx w' u' i j z := by
  simp only [WorkingCover.δx, Pi.add_apply]; ring

theorem δx_smul (c : ℂ) (w : Fin D.m → ℂ → ℂ) (u : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ)
    (z : ℂ) : D.δx (c • w) (c • u) i j z = c * D.δx w u i j z := by
  simp only [WorkingCover.δx, Pi.smul_apply, smul_eq_mul]; ring

theorem δx_sub (w w' : Fin D.m → ℂ → ℂ) (u u' : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ)
    (z : ℂ) : D.δx (w - w') (u - u') i j z = D.δx w u i j z - D.δx w' u' i j z := by
  simp only [WorkingCover.δx, Pi.sub_apply]; ring

theorem δy_add (w w' : Fin D.m → ℂ → ℂ) (u u' : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ)
    (z : ℂ) : D.δy (w + w') (u + u') i j z = D.δy w u i j z + D.δy w' u' i j z := by
  simp only [WorkingCover.δy, Pi.add_apply]; ring

theorem δy_smul (c : ℂ) (w : Fin D.m → ℂ → ℂ) (u : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ)
    (z : ℂ) : D.δy (c • w) (c • u) i j z = c * D.δy w u i j z := by
  simp only [WorkingCover.δy, Pi.smul_apply, smul_eq_mul]; ring

theorem δy_sub (w w' : Fin D.m → ℂ → ℂ) (u u' : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ)
    (z : ℂ) : D.δy (w - w') (u - u') i j z = D.δy w u i j z - D.δy w' u' i j z := by
  simp only [WorkingCover.δy, Pi.sub_apply]; ring

/-! ## Admissible fields -/

theorem adm_add {v v' v'' : BaseModel g n} {w w' : Fin D.m → ℂ → ℂ}
    {u u' uy uy' : Fin D.δ → ℂ → ℂ} (h : D.Adm ⟨v, w, u, uy⟩) (h' : D.Adm ⟨v', w', u', uy'⟩) :
    D.Adm ⟨v'', w + w', u + u', uy + uy'⟩ := by
  refine ⟨⟨fun i => (h.1.1 i).add (h'.1.1 i), fun i hi => ?_⟩,
    fun j => ⟨(h.2.1 j).1.add (h'.2.1 j).1, ?_⟩, fun j => ⟨(h.2.2 j).1.add (h'.2.2 j).1, ?_⟩⟩
  · have a : w i 0 = 0 := h.1.2 i hi
    have a' : w' i 0 = 0 := h'.1.2 i hi
    show w i 0 + w' i 0 = 0
    rw [a, a', add_zero]
  · have a : u j 0 = 0 := (h.2.1 j).2
    have a' : u' j 0 = 0 := (h'.2.1 j).2
    show u j 0 + u' j 0 = 0
    rw [a, a', add_zero]
  · have a : uy j 0 = 0 := (h.2.2 j).2
    have a' : uy' j 0 = 0 := (h'.2.2 j).2
    show uy j 0 + uy' j 0 = 0
    rw [a, a', add_zero]

theorem adm_sub {v v' v'' : BaseModel g n} {w w' : Fin D.m → ℂ → ℂ}
    {u u' uy uy' : Fin D.δ → ℂ → ℂ} (h : D.Adm ⟨v, w, u, uy⟩) (h' : D.Adm ⟨v', w', u', uy'⟩) :
    D.Adm ⟨v'', w - w', u - u', uy - uy'⟩ := by
  refine ⟨⟨fun i => (h.1.1 i).sub (h'.1.1 i), fun i hi => ?_⟩,
    fun j => ⟨(h.2.1 j).1.sub (h'.2.1 j).1, ?_⟩, fun j => ⟨(h.2.2 j).1.sub (h'.2.2 j).1, ?_⟩⟩
  · have a : w i 0 = 0 := h.1.2 i hi
    have a' : w' i 0 = 0 := h'.1.2 i hi
    show w i 0 - w' i 0 = 0
    rw [a, a', sub_zero]
  · have a : u j 0 = 0 := (h.2.1 j).2
    have a' : u' j 0 = 0 := (h'.2.1 j).2
    show u j 0 - u' j 0 = 0
    rw [a, a', sub_zero]
  · have a : uy j 0 = 0 := (h.2.2 j).2
    have a' : uy' j 0 = 0 := (h'.2.2 j).2
    show uy j 0 - uy' j 0 = 0
    rw [a, a', sub_zero]

theorem adm_smul (c : ℂ) {v v' : BaseModel g n} {w : Fin D.m → ℂ → ℂ}
    {u uy : Fin D.δ → ℂ → ℂ} (h : D.Adm ⟨v, w, u, uy⟩) :
    D.Adm ⟨v', c • w, c • u, c • uy⟩ := by
  refine ⟨⟨fun i => (h.1.1 i).const_smul c, fun i hi => ?_⟩,
    fun j => ⟨(h.2.1 j).1.const_smul c, ?_⟩, fun j => ⟨(h.2.2 j).1.const_smul c, ?_⟩⟩
  · have a : w i 0 = 0 := h.1.2 i hi
    show c * w i 0 = 0
    rw [a, mul_zero]
  · have a : u j 0 = 0 := (h.2.1 j).2
    show c * u j 0 = 0
    rw [a, mul_zero]
  · have a : uy j 0 = 0 := (h.2.2 j).2
    show c * uy j 0 = 0
    rw [a, mul_zero]

theorem adm_zero (v : BaseModel g n) : D.Adm ⟨v, 0, 0, 0⟩ :=
  ⟨⟨fun _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩,
    fun _ => ⟨differentiableOn_const (0 : ℂ), rfl⟩,
    fun _ => ⟨differentiableOn_const (0 : ℂ), rfl⟩⟩

theorem adm_congr {x : Sol D} (h : D.Adm x) {v' : BaseModel g n} {w' : Fin D.m → ℂ → ℂ}
    {u' uy' : Fin D.δ → ℂ → ℂ} (hw : ∀ i, EqOn (w' i) (x.w i) (ball (0 : ℂ) D.r))
    (hu : ∀ j, EqOn (u' j) (x.u j) (ball (0 : ℂ) D.δr))
    (huy : ∀ j, EqOn (uy' j) (x.uy j) (ball (0 : ℂ) D.δr)) :
    D.Adm ⟨v', w', u', uy'⟩ := by
  have hr : (0 : ℂ) ∈ ball (0 : ℂ) D.r := mem_ball_self (by have := D.r_lo; linarith)
  have hd : (0 : ℂ) ∈ ball (0 : ℂ) D.δr := mem_ball_self D.hδr
  refine ⟨⟨fun i => (h.1.1 i).congr (hw i), fun i hi => ?_⟩,
    fun j => ⟨(h.2.1 j).1.congr (hu j), ?_⟩, fun j => ⟨(h.2.2 j).1.congr (huy j), ?_⟩⟩
  · show w' i 0 = 0
    rw [hw i hr]; exact h.1.2 i hi
  · show u' j 0 = 0
    rw [hu j hd]; exact (h.2.1 j).2
  · show uy' j 0 = 0
    rw [huy j hd]; exact (h.2.2 j).2

/-! ## Solutions -/

theorem solves_add {x x' : Sol D} {z z' : Dat D} (h : D.Solves x z) (h' : D.Solves x' z') :
    D.Solves ⟨x.v + x'.v, x.w + x'.w, x.u + x'.u, x.uy + x'.uy⟩
      ⟨z.θ + z'.θ, z.θx + z'.θx, z.θy + z'.θy, z.s + z'.s⟩ := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_, fun j => ?_⟩
  · show z.θ i j t + z'.θ i j t = D.KS i j (x.v + x'.v) t + D.δw (x.w + x'.w) i j t
    rw [h.1 i j t ht, h'.1 i j t ht, KS_add, δw_add]; ring
  · show z.θx i j t + z'.θx i j t =
      D.KSx i j (x.v + x'.v) t + D.δx (x.w + x'.w) (x.u + x'.u) i j t
    rw [h.2.1 i j t ht, h'.2.1 i j t ht, KSx_add, δx_add]; ring
  · show z.θy i j t + z'.θy i j t =
      D.KSy i j (x.v + x'.v) t + D.δy (x.w + x'.w) (x.uy + x'.uy) i j t
    rw [h.2.2.1 i j t ht, h'.2.2.1 i j t ht, KSy_add, δy_add]; ring
  · show D.dτ (x.v + x'.v) j = z.s j + z'.s j
    rw [dτ_add, h.2.2.2 j, h'.2.2.2 j]

theorem solves_smul (c : ℂ) {x : Sol D} {z : Dat D} (h : D.Solves x z) :
    D.Solves ⟨c • x.v, c • x.w, c • x.u, c • x.uy⟩ ⟨c • z.θ, c • z.θx, c • z.θy, c • z.s⟩ := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_, fun j => ?_⟩
  · show c * z.θ i j t = D.KS i j (c • x.v) t + D.δw (c • x.w) i j t
    rw [h.1 i j t ht, KS_smul, δw_smul]; ring
  · show c * z.θx i j t = D.KSx i j (c • x.v) t + D.δx (c • x.w) (c • x.u) i j t
    rw [h.2.1 i j t ht, KSx_smul, δx_smul]; ring
  · show c * z.θy i j t = D.KSy i j (c • x.v) t + D.δy (c • x.w) (c • x.uy) i j t
    rw [h.2.2.1 i j t ht, KSy_smul, δy_smul]; ring
  · show D.dτ (c • x.v) j = c * z.s j
    rw [dτ_smul, h.2.2.2 j]

/-- Two solutions of the same datum differ by a homogeneous solution. -/
theorem hom_of_sub {x x' : Sol D} {z : Dat D} (h : D.Solves x z) (h' : D.Solves x' z) :
    D.Hom ⟨x.v - x'.v, x.w - x'.w, x.u - x'.u, x.uy - x'.uy⟩ := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_, fun j => ?_⟩
  · show D.KS i j (x.v - x'.v) t + D.δw (x.w - x'.w) i j t = 0
    rw [KS_sub, δw_sub]
    linear_combination (h'.1 i j t ht) - (h.1 i j t ht)
  · show D.KSx i j (x.v - x'.v) t + D.δx (x.w - x'.w) (x.u - x'.u) i j t = 0
    rw [KSx_sub, δx_sub]
    linear_combination (h'.2.1 i j t ht) - (h.2.1 i j t ht)
  · show D.KSy i j (x.v - x'.v) t + D.δy (x.w - x'.w) (x.uy - x'.uy) i j t = 0
    rw [KSy_sub, δy_sub]
    linear_combination (h'.2.2.1 i j t ht) - (h.2.2.1 i j t ht)
  · show D.dτ (x.v - x'.v) j = 0
    rw [dτ_sub, h.2.2.2 j, h'.2.2.2 j, sub_self]

/-- Solving only depends on the values on the domains. -/
theorem solves_congr {x x' : Sol D} {z z' : Dat D} (h : D.Solves x z) (hv : x'.v = x.v)
    (hw : ∀ i, EqOn (x'.w i) (x.w i) (ball (0 : ℂ) D.r))
    (hu : ∀ j, EqOn (x'.u j) (x.u j) (ball (0 : ℂ) D.δr))
    (huy : ∀ j, EqOn (x'.uy j) (x.uy j) (ball (0 : ℂ) D.δr))
    (h1 : ∀ i j, EqOn (z'.θ i j) (z.θ i j) (D.Ov i j))
    (h2 : ∀ i j, EqOn (z'.θx i j) (z.θx i j) (D.Ax i j))
    (h3 : ∀ i j, EqOn (z'.θy i j) (z.θy i j) (D.Ay i j)) (hs : z'.s = z.s) :
    D.Solves x' z' := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_,
    fun j => by rw [hv, hs]; exact h.2.2.2 j⟩
  · rw [h1 i j ht, h.1 i j t ht, hv]
    unfold WorkingCover.δw
    rw [hw j (mem_ball_zero_iff.2 (mem_ball_zero_iff.1 (D.Ov_spec ht).2.1)), hw i ht.1]
  · have hX : D.Xb i j t ∈ ball (0 : ℂ) D.δr := mem_ball_zero_iff.2 (D.work_bound ht.2.1).1
    rw [h2 i j ht, h.2.1 i j t ht, hv]
    unfold WorkingCover.δx
    rw [hu j hX, hw i ht.1]
  · have hY : D.Yb i j t ∈ ball (0 : ℂ) D.δr := mem_ball_zero_iff.2 (D.work_bound ht.2.1).2
    rw [h3 i j ht, h.2.2.1 i j t ht, hv]
    unfold WorkingCover.δy
    rw [huy j hY, hw i ht.1]

/-! ## Transport between the discs -/

theorem Ov_trans {i j k : Fin D.m} {z : ℂ} (h1 : z ∈ D.Ov i j) (h2 : z ∈ D.Ov i k) :
    D.G i j z ∈ D.Ov j k := by
  obtain ⟨-, z', hz', e⟩ := h2
  exact ⟨(D.Ov_spec h1).2.1, z', hz', e.trans (D.Ov_spec h1).2.2.1.symm⟩

theorem Dom_trans {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j) (h2 : z ∈ D.Dom i k) :
    D.G i j z ∈ D.Dom j k :=
  ⟨(D.Ov_spec h1).2.1, by rw [(D.Ov_spec h1).2.2.1]; exact h2.2⟩

theorem Ax_trans {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j) (h2 : z ∈ D.Ax i k) :
    D.G i j z ∈ D.Ax j k :=
  ⟨(D.Ov_spec h1).2.1, by rw [(D.Ov_spec h1).2.2.1]; exact h2.2.1,
    by rw [(D.Ov_spec h1).2.2.1]; exact h2.2.2⟩

theorem Ay_trans {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j) (h2 : z ∈ D.Ay i k) :
    D.G i j z ∈ D.Ay j k :=
  ⟨(D.Ov_spec h1).2.1, by rw [(D.Ov_spec h1).2.2.1]; exact h2.2.1,
    by rw [(D.Ov_spec h1).2.2.1]; exact h2.2.2⟩

theorem G_G {i j : Fin D.m} {z : ℂ} (h1 : z ∈ D.Ov i j) (k : Fin D.m) :
    D.G j k (D.G i j z) = D.G i k z := (D.G_cocycle k h1).symm

theorem Xb_G {i j : Fin D.m} {z : ℂ} (h1 : z ∈ D.Ov i j) (k : Fin D.δ) :
    D.Xb j k (D.G i j z) = D.Xb i k z := by
  unfold WorkingCover.Xb; rw [(D.Ov_spec h1).2.2.1]

theorem Yb_G {i j : Fin D.m} {z : ℂ} (h1 : z ∈ D.Ov i j) (k : Fin D.δ) :
    D.Yb j k (D.G i j z) = D.Yb i k z := by
  unfold WorkingCover.Yb; rw [(D.Ov_spec h1).2.2.1]

theorem deriv_G_cocycle {i j k : Fin D.m} {z : ℂ} (h1 : z ∈ D.Ov i j) (h2 : z ∈ D.Ov i k) :
    deriv (D.G i k) z = deriv (D.G j k) (D.G i j z) * deriv (D.G i j) z := by
  have e : D.G i k =ᶠ[𝓝 z] D.G j k ∘ D.G i j := by
    filter_upwards [(D.isOpen_Ov i j).mem_nhds h1] with y hy
    exact D.G_cocycle k hy
  rw [e.deriv_eq]
  exact deriv.comp z ((D.G_differentiableOn j k).differentiableAt
      ((D.isOpen_Ov j k).mem_nhds (Ov_trans D h1 h2)))
    ((D.G_differentiableOn i j).differentiableAt ((D.isOpen_Ov i j).mem_nhds h1))

theorem deriv_Xb_cocycle {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j)
    (h2 : z ∈ D.Dom i k) :
    deriv (D.Xb i k) z = deriv (D.Xb j k) (D.G i j z) * deriv (D.G i j) z := by
  have e : D.Xb i k =ᶠ[𝓝 z] D.Xb j k ∘ D.G i j := by
    filter_upwards [(D.isOpen_Ov i j).mem_nhds h1] with y hy
    exact (Xb_G D hy k).symm
  rw [e.deriv_eq]
  exact deriv.comp z ((D.Xb_differentiableOn j k).differentiableAt
      ((D.isOpen_Dom j k).mem_nhds (Dom_trans D h1 h2)))
    ((D.G_differentiableOn i j).differentiableAt ((D.isOpen_Ov i j).mem_nhds h1))

theorem deriv_Yb_cocycle {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j)
    (h2 : z ∈ D.Dom i k) :
    deriv (D.Yb i k) z = deriv (D.Yb j k) (D.G i j z) * deriv (D.G i j) z := by
  have e : D.Yb i k =ᶠ[𝓝 z] D.Yb j k ∘ D.G i j := by
    filter_upwards [(D.isOpen_Ov i j).mem_nhds h1] with y hy
    exact (Yb_G D hy k).symm
  rw [e.deriv_eq]
  exact deriv.comp z ((D.Yb_differentiableOn j k).differentiableAt
      ((D.isOpen_Dom j k).mem_nhds (Dom_trans D h1 h2)))
    ((D.G_differentiableOn i j).differentiableAt ((D.isOpen_Ov i j).mem_nhds h1))

/-! ## The base directions give compatible data -/

theorem diff_KS (v : BaseModel g n) (i j : Fin D.m) :
    DifferentiableOn ℂ (fun z => D.KS i j v z) (D.Ov i j) := by
  intro z hz
  have hnum : DifferentiableAt ℂ (fun z => fderiv ℂ (D.Φ i j) (z, D.s0) (0, v)) z := by
    have h1 := (D.Φ_analytic hz).fderiv.differentiableAt
    have h2 : DifferentiableAt ℂ (fun z => fderiv ℂ (D.Φ i j) (z, D.s0)) z :=
      h1.comp z (differentiableAt_id.prod (differentiableAt_const _))
    exact h2.clm_apply (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (deriv (D.G i j)) z :=
    (analyticAt_deriv' ((D.G_differentiableOn i j).analyticAt
      ((D.isOpen_Ov i j).mem_nhds hz))).differentiableAt
  refine ((hnum.div hden (D.G_deriv_ne hz)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(D.isOpen_Ov i j).mem_nhds hz] with y hy
  exact D.KS_eq hy v

/-- The first node coordinate in two variables. -/
def Ξx (i : Fin D.m) (j : Fin D.δ) (p : ℂ × BaseModel g n) : ℂ := D.X j (D.Ψ i p)

/-- The second node coordinate in two variables. -/
def Ξy (i : Fin D.m) (j : Fin D.δ) (p : ℂ × BaseModel g n) : ℂ := D.Y j (D.Ψ i p)

theorem Ξx_analytic {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) :
    AnalyticAt ℂ (Ξx D i j) (z, D.s0) :=
  D.analytic_comp (D.hO j) ((D.hX j).mono (D.O_subset j)) i (D.ball_sub hz.1) hz.2

theorem Ξy_analytic {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) :
    AnalyticAt ℂ (Ξy D i j) (z, D.s0) :=
  D.analytic_comp (D.hO j) ((D.hY j).mono (D.O_subset j)) i (D.ball_sub hz.1) hz.2

theorem Ξx_s0 (i : Fin D.m) (j : Fin D.δ) (z : ℂ) : Ξx D i j (z, D.s0) = D.Xb i j z := by
  show D.X j (D.Ψ i (z, D.s0)) = _
  rw [D.Ψ_s0]; rfl

theorem Ξy_s0 (i : Fin D.m) (j : Fin D.δ) (z : ℂ) : Ξy D i j (z, D.s0) = D.Yb i j z := by
  show D.Y j (D.Ψ i (z, D.s0)) = _
  rw [D.Ψ_s0]; rfl

theorem KSx_eq {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) (v : BaseModel g n) :
    D.KSx i j v z = fderiv ℂ (Ξx D i j) (z, D.s0) (0, v) / deriv (D.Xb i j) z := by
  unfold WorkingCover.KSx
  have h : (fun s => D.X j (D.ψ i z s)) =ᶠ[𝓝 b]
      fun s => Ξx D i j (z, chartAt (BaseModel g n) b s) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.X j (D.ψ i z s) =
      D.X j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  rw [D.mf_slice (Ξx_analytic D hz).differentiableAt h v]

theorem KSy_eq {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) (v : BaseModel g n) :
    D.KSy i j v z = fderiv ℂ (Ξy D i j) (z, D.s0) (0, v) / deriv (D.Yb i j) z := by
  unfold WorkingCover.KSy
  have h : (fun s => D.Y j (D.ψ i z s)) =ᶠ[𝓝 b]
      fun s => Ξy D i j (z, chartAt (BaseModel g n) b s) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.Y j (D.ψ i z s) =
      D.Y j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  rw [D.mf_slice (Ξy_analytic D hz).differentiableAt h v]

theorem diff_KSx (v : BaseModel g n) (i : Fin D.m) (j : Fin D.δ) :
    DifferentiableOn ℂ (fun z => D.KSx i j v z) (D.Ax i j) := by
  intro z hz
  have hd := D.Ax_sub i j hz
  have hnum : DifferentiableAt ℂ (fun z => fderiv ℂ (Ξx D i j) (z, D.s0) (0, v)) z := by
    have h1 := (Ξx_analytic D hd).fderiv.differentiableAt
    have h2 : DifferentiableAt ℂ (fun z => fderiv ℂ (Ξx D i j) (z, D.s0)) z :=
      h1.comp z (differentiableAt_id.prod (differentiableAt_const _))
    exact h2.clm_apply (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (deriv (D.Xb i j)) z :=
    (analyticAt_deriv' ((D.Xb_differentiableOn i j).analyticAt
      ((D.isOpen_Dom i j).mem_nhds hd))).differentiableAt
  refine ((hnum.div hden (D.deriv_Xb_ne hz)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(D.isOpen_Dom i j).mem_nhds hd] with y hy
  exact KSx_eq D hy v

theorem diff_KSy (v : BaseModel g n) (i : Fin D.m) (j : Fin D.δ) :
    DifferentiableOn ℂ (fun z => D.KSy i j v z) (D.Ay i j) := by
  intro z hz
  have hd := D.Ay_sub i j hz
  have hnum : DifferentiableAt ℂ (fun z => fderiv ℂ (Ξy D i j) (z, D.s0) (0, v)) z := by
    have h1 := (Ξy_analytic D hd).fderiv.differentiableAt
    have h2 : DifferentiableAt ℂ (fun z => fderiv ℂ (Ξy D i j) (z, D.s0)) z :=
      h1.comp z (differentiableAt_id.prod (differentiableAt_const _))
    exact h2.clm_apply (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (deriv (D.Yb i j)) z :=
    (analyticAt_deriv' ((D.Yb_differentiableOn i j).analyticAt
      ((D.isOpen_Dom i j).mem_nhds hd))).differentiableAt
  refine ((hnum.div hden (D.deriv_Yb_ne hz)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(D.isOpen_Dom i j).mem_nhds hd] with y hy
  exact KSy_eq D hy v

/-- Chain rule for the change of disc, in a base direction. -/
theorem chain {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) {f h : ℂ × BaseModel g n → ℂ}
    (hf : f =ᶠ[𝓝 (z, D.s0)] fun p => h (D.Φ i j p, p.2))
    (hh : DifferentiableAt ℂ h (D.G i j z, D.s0)) (v : BaseModel g n) :
    fderiv ℂ f (z, D.s0) (0, v) = fderiv ℂ h (D.G i j z, D.s0) (1, 0) *
      (deriv (D.G i j) z * D.KS i j v z) + fderiv ℂ h (D.G i j z, D.s0) (0, v) := by
  have hΦ : HasFDerivAt (fun p => (D.Φ i j p, p.2))
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).prod (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n)))
      (z, D.s0) :=
    ((D.Φ_analytic hz).differentiableAt.hasFDerivAt).prod hasFDerivAt_snd
  have hbase : (D.Φ i j (z, D.s0), D.s0) = (D.G i j z, D.s0) := by rw [D.Φ_s0]
  have hh' : DifferentiableAt ℂ h (D.Φ i j (z, D.s0), D.s0) := by rw [hbase]; exact hh
  have hc := (hh'.hasFDerivAt).comp (z, D.s0) hΦ
  have h1 := DFunLike.congr_fun (hc.congr_of_eventuallyEq hf).fderiv (0, v)
  have h2 : fderiv ℂ f (z, D.s0) (0, v) =
      fderiv ℂ h (D.Φ i j (z, D.s0), D.s0) (fderiv ℂ (D.Φ i j) (z, D.s0) (0, v), v) := h1
  rw [h2, D.Φ_s0, D.fderiv_Φ hz 0 v, zero_add]
  have e : ((deriv (D.G i j) z * D.KS i j v z, v) : ℂ × BaseModel g n) =
      (deriv (D.G i j) z * D.KS i j v z) • ((1 : ℂ), (0 : BaseModel g n)) + ((0 : ℂ), v) := by
    simp
  rw [e, map_add, map_smul, smul_eq_mul, mul_comm]

/-- The disc derivative of a function in two variables. -/
theorem slice_deriv {h : ℂ × BaseModel g n → ℂ} {w : ℂ} (hh : DifferentiableAt ℂ h (w, D.s0))
    {k : ℂ → ℂ} (hk : ∀ w', h (w', D.s0) = k w') :
    fderiv ℂ h (w, D.s0) (1, 0) = deriv k w := by
  have h1 : HasDerivAt (fun w' : ℂ => (w', D.s0)) ((1 : ℂ), (0 : BaseModel g n)) w :=
    (hasDerivAt_id w).prod (hasDerivAt_const w D.s0)
  have h2 := hh.hasFDerivAt.comp_hasDerivAt w h1
  have h3 : HasDerivAt k (fderiv ℂ h (w, D.s0) (1, 0)) w :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun w' => (hk w').symm)
  exact h3.deriv.symm

theorem KS_cocycle (v : BaseModel g n) {i j k : Fin D.m} {z : ℂ} (h1 : z ∈ D.Ov i j)
    (h2 : z ∈ D.Ov i k) :
    D.KS i k v z = D.KS i j v z + D.KS j k v (D.G i j z) / deriv (D.G i j) z := by
  have h3 := Ov_trans D h1 h2
  have hf : D.Φ i k =ᶠ[𝓝 (z, D.s0)] fun p => D.Φ j k (D.Φ i j p, p.2) := by
    filter_upwards [D.Ψ_overlap h1] with p hp
    show D.φ k (D.Ψ i p) = D.φ k (D.Ψ j (D.Φ i j p, p.2))
    rw [hp]
  have hd : DifferentiableAt ℂ (D.Φ j k) (D.G i j z, D.s0) := (D.Φ_analytic h3).differentiableAt
  have e := chain D h1 hf hd v
  rw [slice_deriv D hd (fun w => D.Φ_s0 j k w)] at e
  have ek : fderiv ℂ (D.Φ i k) (z, D.s0) (0, v) = deriv (D.G i k) z * D.KS i k v z := by
    rw [D.KS_eq h2, mul_div_cancel₀ _ (D.G_deriv_ne h2)]
  have ej : fderiv ℂ (D.Φ j k) (D.G i j z, D.s0) (0, v) =
      deriv (D.G j k) (D.G i j z) * D.KS j k v (D.G i j z) := by
    rw [D.KS_eq h3, mul_div_cancel₀ _ (D.G_deriv_ne h3)]
  rw [ek, ej, deriv_G_cocycle D h1 h2] at e
  have ha := D.G_deriv_ne h1
  have hc := D.G_deriv_ne h3
  have key : D.KS i k v z * deriv (D.G i j) z =
      D.KS i j v z * deriv (D.G i j) z + D.KS j k v (D.G i j z) :=
    mul_left_cancel₀ hc (by linear_combination e)
  calc D.KS i k v z = D.KS i k v z * deriv (D.G i j) z / deriv (D.G i j) z :=
        (mul_div_cancel_right₀ _ ha).symm
    _ = _ := by rw [key, add_div, mul_div_cancel_right₀ _ ha]

theorem KSx_cocycle (v : BaseModel g n) {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j)
    (h2 : z ∈ D.Ax i k) :
    D.KS i j v z = D.KSx i k v z - D.KSx j k v (D.G i j z) / deriv (D.G i j) z := by
  have h3 := Ax_trans D h1 h2
  have hf : Ξx D i k =ᶠ[𝓝 (z, D.s0)] fun p => Ξx D j k (D.Φ i j p, p.2) := by
    filter_upwards [D.Ψ_overlap h1] with p hp
    show D.X k (D.Ψ i p) = D.X k (D.Ψ j (D.Φ i j p, p.2))
    rw [hp]
  have hd := (Ξx_analytic D (D.Ax_sub j k h3)).differentiableAt
  have e := chain D h1 hf hd v
  rw [slice_deriv D hd (fun w => Ξx_s0 D j k w)] at e
  have ek : fderiv ℂ (Ξx D i k) (z, D.s0) (0, v) = deriv (D.Xb i k) z * D.KSx i k v z := by
    rw [KSx_eq D (D.Ax_sub i k h2), mul_div_cancel₀ _ (D.deriv_Xb_ne h2)]
  have ej : fderiv ℂ (Ξx D j k) (D.G i j z, D.s0) (0, v) =
      deriv (D.Xb j k) (D.G i j z) * D.KSx j k v (D.G i j z) := by
    rw [KSx_eq D (D.Ax_sub j k h3), mul_div_cancel₀ _ (D.deriv_Xb_ne h3)]
  rw [ek, ej, deriv_Xb_cocycle D h1 (D.Ax_sub i k h2)] at e
  have ha := D.G_deriv_ne h1
  have hc := D.deriv_Xb_ne h3
  have key : D.KSx i k v z * deriv (D.G i j) z =
      D.KS i j v z * deriv (D.G i j) z + D.KSx j k v (D.G i j z) :=
    mul_left_cancel₀ hc (by linear_combination e)
  rw [eq_sub_iff_add_eq]
  calc D.KS i j v z + D.KSx j k v (D.G i j z) / deriv (D.G i j) z
      = (D.KS i j v z * deriv (D.G i j) z + D.KSx j k v (D.G i j z)) / deriv (D.G i j) z := by
        rw [add_div, mul_div_cancel_right₀ _ ha]
    _ = D.KSx i k v z := by rw [← key, mul_div_cancel_right₀ _ ha]

theorem KSy_cocycle (v : BaseModel g n) {i j : Fin D.m} {k : Fin D.δ} {z : ℂ} (h1 : z ∈ D.Ov i j)
    (h2 : z ∈ D.Ay i k) :
    D.KS i j v z = D.KSy i k v z - D.KSy j k v (D.G i j z) / deriv (D.G i j) z := by
  have h3 := Ay_trans D h1 h2
  have hf : Ξy D i k =ᶠ[𝓝 (z, D.s0)] fun p => Ξy D j k (D.Φ i j p, p.2) := by
    filter_upwards [D.Ψ_overlap h1] with p hp
    show D.Y k (D.Ψ i p) = D.Y k (D.Ψ j (D.Φ i j p, p.2))
    rw [hp]
  have hd := (Ξy_analytic D (D.Ay_sub j k h3)).differentiableAt
  have e := chain D h1 hf hd v
  rw [slice_deriv D hd (fun w => Ξy_s0 D j k w)] at e
  have ek : fderiv ℂ (Ξy D i k) (z, D.s0) (0, v) = deriv (D.Yb i k) z * D.KSy i k v z := by
    rw [KSy_eq D (D.Ay_sub i k h2), mul_div_cancel₀ _ (D.deriv_Yb_ne h2)]
  have ej : fderiv ℂ (Ξy D j k) (D.G i j z, D.s0) (0, v) =
      deriv (D.Yb j k) (D.G i j z) * D.KSy j k v (D.G i j z) := by
    rw [KSy_eq D (D.Ay_sub j k h3), mul_div_cancel₀ _ (D.deriv_Yb_ne h3)]
  rw [ek, ej, deriv_Yb_cocycle D h1 (D.Ay_sub i k h2)] at e
  have ha := D.G_deriv_ne h1
  have hc := D.deriv_Yb_ne h3
  have key : D.KSy i k v z * deriv (D.G i j) z =
      D.KS i j v z * deriv (D.G i j) z + D.KSy j k v (D.G i j z) :=
    mul_left_cancel₀ hc (by linear_combination e)
  rw [eq_sub_iff_add_eq]
  calc D.KS i j v z + D.KSy j k v (D.G i j z) / deriv (D.G i j) z
      = (D.KS i j v z * deriv (D.G i j) z + D.KSy j k v (D.G i j z)) / deriv (D.G i j) z := by
        rw [add_div, mul_div_cancel_right₀ _ ha]
    _ = D.KSy i k v z := by rw [← key, mul_div_cancel_right₀ _ ha]

theorem datOk_KS (v : BaseModel g n) :
    D.DatOk ⟨fun i j z => D.KS i j v z, fun i j z => D.KSx i j v z,
      fun i j z => D.KSy i j v z, D.dτ v⟩ :=
  ⟨fun i j => diff_KS D v i j, fun _ _ _ _ h1 h2 => KS_cocycle D v h1 h2,
    fun i j => ⟨diff_KSx D v i j, diff_KSy D v i j⟩,
    fun _ _ _ _ h1 h2 => KSx_cocycle D v h1 h2, fun _ _ _ _ h1 h2 => KSy_cocycle D v h1 h2⟩

/-! ## Compatible data -/

theorem datOk_add {z z' : Dat D} (h : D.DatOk z) (h' : D.DatOk z') :
    D.DatOk ⟨z.θ + z'.θ, z.θx + z'.θx, z.θy + z'.θy, z.s + z'.s⟩ := by
  obtain ⟨d1, c1, d2, c2, c3⟩ := h
  obtain ⟨d1', c1', d2', c2', c3'⟩ := h'
  refine ⟨fun i j => (d1 i j).add (d1' i j), fun i j k t h1 h2 => ?_,
    fun i j => ⟨(d2 i j).1.add (d2' i j).1, (d2 i j).2.add (d2' i j).2⟩,
    fun i j k t h1 h2 => ?_, fun i j k t h1 h2 => ?_⟩
  · show z.θ i k t + z'.θ i k t = (z.θ i j t + z'.θ i j t) +
      (z.θ j k (D.G i j t) + z'.θ j k (D.G i j t)) / deriv (D.G i j) t
    rw [c1 i j k t h1 h2, c1' i j k t h1 h2]; ring
  · show z.θ i j t + z'.θ i j t = (z.θx i k t + z'.θx i k t) -
      (z.θx j k (D.G i j t) + z'.θx j k (D.G i j t)) / deriv (D.G i j) t
    rw [c2 i j k t h1 h2, c2' i j k t h1 h2]; ring
  · show z.θ i j t + z'.θ i j t = (z.θy i k t + z'.θy i k t) -
      (z.θy j k (D.G i j t) + z'.θy j k (D.G i j t)) / deriv (D.G i j) t
    rw [c3 i j k t h1 h2, c3' i j k t h1 h2]; ring

theorem datOk_smul (c : ℂ) {z : Dat D} (h : D.DatOk z) :
    D.DatOk ⟨c • z.θ, c • z.θx, c • z.θy, c • z.s⟩ := by
  obtain ⟨d1, c1, d2, c2, c3⟩ := h
  refine ⟨fun i j => (d1 i j).const_smul c, fun i j k t h1 h2 => ?_,
    fun i j => ⟨(d2 i j).1.const_smul c, (d2 i j).2.const_smul c⟩,
    fun i j k t h1 h2 => ?_, fun i j k t h1 h2 => ?_⟩
  · show c * z.θ i k t = c * z.θ i j t + c * z.θ j k (D.G i j t) / deriv (D.G i j) t
    rw [c1 i j k t h1 h2]; ring
  · show c * z.θ i j t = c * z.θx i k t - c * z.θx j k (D.G i j t) / deriv (D.G i j) t
    rw [c2 i j k t h1 h2]; ring
  · show c * z.θ i j t = c * z.θy i k t - c * z.θy j k (D.G i j t) / deriv (D.G i j) t
    rw [c3 i j k t h1 h2]; ring

/-- Data with no cochain part are compatible. -/
theorem datOk_s (s : Fin D.δ → ℂ) : D.DatOk ⟨0, 0, 0, s⟩ := by
  refine ⟨fun _ _ => differentiableOn_const (0 : ℂ), fun i j k t _ _ => ?_,
    fun _ _ => ⟨differentiableOn_const (0 : ℂ), differentiableOn_const (0 : ℂ)⟩,
    fun i j k t _ _ => ?_, fun i j k t _ _ => ?_⟩
  · show (0 : ℂ) = 0 + 0 / deriv (D.G i j) t
    rw [zero_div, add_zero]
  · show (0 : ℂ) = 0 - 0 / deriv (D.G i j) t
    rw [zero_div, sub_zero]
  · show (0 : ℂ) = 0 - 0 / deriv (D.G i j) t
    rw [zero_div, sub_zero]

theorem datOk_congr {z z' : Dat D} (h : D.DatOk z)
    (h1 : ∀ i j, EqOn (z'.θ i j) (z.θ i j) (D.Ov i j))
    (h2 : ∀ i j, EqOn (z'.θx i j) (z.θx i j) (D.Ax i j))
    (h3 : ∀ i j, EqOn (z'.θy i j) (z.θy i j) (D.Ay i j)) : D.DatOk z' := by
  obtain ⟨d1, c1, d2, c2, c3⟩ := h
  refine ⟨fun i j => (d1 i j).congr (h1 i j), fun i j k t ht ht' => ?_,
    fun i j => ⟨(d2 i j).1.congr (h2 i j), (d2 i j).2.congr (h3 i j)⟩,
    fun i j k t ht ht' => ?_, fun i j k t ht ht' => ?_⟩
  · rw [h1 i k ht', h1 i j ht, h1 j k (Ov_trans D ht ht')]; exact c1 i j k t ht ht'
  · rw [h1 i j ht, h2 i k ht', h2 j k (Ax_trans D ht ht')]; exact c2 i j k t ht ht'
  · rw [h1 i j ht, h3 i k ht', h3 j k (Ay_trans D ht ht')]; exact c3 i j k t ht ht'

/-! ## A larger working cover -/

/-- The same charts with slightly larger working radii, still inside the buffer. -/
def enlarge (D : WorkingCover F b) : WorkingCover F b :=
  { D with
    r := (D.r + 1) / 2
    r_lo := by have := D.r_lo; linarith
    r_hi := by have := D.r_hi; linarith
    δr := (D.δr + D.δrPlus) / 2
    hδr := by have := D.hδr; have := D.hδr_lt; linarith
    hδr_lt := by have := D.hδr_lt; linarith
    O := fun j => {z | z ∈ D.Oplus j ∧ ‖D.X j z‖ < (D.δr + D.δrPlus) / 2 ∧
      ‖D.Y j z‖ < (D.δr + D.δrPlus) / 2}
    hO := fun j => by
      have h : {z | z ∈ D.Oplus j ∧ ‖D.X j z‖ < (D.δr + D.δrPlus) / 2 ∧
          ‖D.Y j z‖ < (D.δr + D.δrPlus) / 2} =
          D.Oplus j ∩ (fun z => (D.X j z, D.Y j z)) ⁻¹'
            (ball 0 ((D.δr + D.δrPlus) / 2) ×ˢ ball 0 ((D.δr + D.δrPlus) / 2)) := by
        ext z
        simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_prod, mem_ball_zero_iff]
      dsimp only
      rw [h]
      exact ((D.hX j).continuousOn.prod (D.hY j).continuousOn).isOpen_inter_preimage
        (D.hOplus j) (isOpen_ball.prod isOpen_ball)
    hO_eq := fun _ => rfl
    hpO := fun j => by
      have h1 := D.O_subset j (D.hpO j)
      have h2 := D.work_bound (D.hpO j)
      have h3 := D.hδr_lt
      exact ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩
    hcov := fun y hy => by
      rcases D.hcov y hy with h | ⟨j, hj, hX, hY⟩
      · exact Or.inl h
      · have h3 := D.hδr_lt
        have h4 := D.work_bound hj
        exact Or.inr ⟨j, ⟨D.O_subset j hj, by linarith [h4.1], by linarith [h4.2]⟩,
          by linarith, by linarith⟩ }

/-- A node does not lie on the central discs. -/
theorem not_node {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzO : D.ψ i z b ∈ D.Oplus j) : ¬ (D.X j (D.ψ i z b) = 0 ∧ D.Y j (D.ψ i z b) = 0) :=
  fun h => (D.hns j _ hzO).2 h (D.smooth_psi i hz)

theorem mem_overlap {i k : Fin D.m} {t : ℂ}
    (ht : t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
      ((fun z => D.ψ k z b) '' closedBall (0 : ℂ) (1/2))) :
    t ∈ (enlarge D).Ov i k ∧ D.G i k t ∈ closedBall (0 : ℂ) (1/2) := by
  obtain ⟨htc, t', ht', he⟩ := ht
  have he' : D.ψ k t' b = D.ψ i t b := he
  have hr := D.r_lo
  have hr' := D.r_hi
  have ht'n := mem_closedBall_zero_iff.1 ht'
  have ht'1 : t' ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hG : D.G i k t = t' := by
    show D.φ k (D.ψ i t b) = t'
    rw [← he', (D.psi_mem k ht'1).2.2]
  refine ⟨⟨?_, t', ?_, he'⟩, by rw [hG]; exact ht'⟩
  · show t ∈ ball (0 : ℂ) ((D.r + 1) / 2)
    exact closedBall_subset_ball (by linarith) htc
  · show t' ∈ ball (0 : ℂ) ((D.r + 1) / 2)
    exact mem_ball_zero_iff.2 (by linarith)

theorem mem_branch_x {i : Fin D.m} {j : Fin D.δ} {z ζ : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.r)
    (hζ : ‖ζ‖ ≤ D.δr) (he : D.Z j b ζ 0 = D.ψ i z b) :
    z ∈ (enlarge D).Ax i j ∧ D.Xb i j z = ζ := by
  have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball D.r_hi hz
  have hlt : ‖ζ‖ < D.δrPlus := lt_of_le_of_lt hζ D.hδr_lt
  have h0 : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
  obtain ⟨hO, -, hX, hY⟩ := D.hinverse j b D.hbVn ζ 0 hlt h0 (by rw [mul_zero, D.hτb])
  rw [he] at hO hX hY
  have hζ0 : ζ ≠ 0 := fun h => not_node D hz1 hO ⟨hX.trans h, hY⟩
  have hzr : z ∈ ball (0 : ℂ) ((D.r + 1) / 2) :=
    closedBall_subset_ball (by have := D.r_hi; linarith) hz
  have h3 := D.hδr_lt
  have h4 := D.hδr
  have bX : ‖D.X j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 := by rw [hX]; linarith
  have bY : ‖D.Y j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 := by rw [hY, norm_zero]; linarith
  have nX : D.X j (D.ψ i z b) ≠ 0 := by rw [hX]; exact hζ0
  exact ⟨⟨hzr, ⟨hO, bX, bY⟩, nX⟩, hX⟩

theorem mem_branch_y {i : Fin D.m} {j : Fin D.δ} {z ζ : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.r)
    (hζ : ‖ζ‖ ≤ D.δr) (he : D.Z j b 0 ζ = D.ψ i z b) :
    z ∈ (enlarge D).Ay i j ∧ D.Yb i j z = ζ := by
  have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball D.r_hi hz
  have hlt : ‖ζ‖ < D.δrPlus := lt_of_le_of_lt hζ D.hδr_lt
  have h0 : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
  obtain ⟨hO, -, hX, hY⟩ := D.hinverse j b D.hbVn 0 ζ h0 hlt (by rw [zero_mul, D.hτb])
  rw [he] at hO hX hY
  have hζ0 : ζ ≠ 0 := fun h => not_node D hz1 hO ⟨hX, hY.trans h⟩
  have hzr : z ∈ ball (0 : ℂ) ((D.r + 1) / 2) :=
    closedBall_subset_ball (by have := D.r_hi; linarith) hz
  have h3 := D.hδr_lt
  have h4 := D.hδr
  have bX : ‖D.X j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 := by rw [hX, norm_zero]; linarith
  have bY : ‖D.Y j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 := by rw [hY]; linarith
  have nY : D.Y j (D.ψ i z b) ≠ 0 := by rw [hY]; exact hζ0
  exact ⟨⟨hzr, ⟨hO, bX, bY⟩, nY⟩, hY⟩

theorem compact_pre (i : Fin D.m) {T : Set F.T} (hT : IsCompact T) :
    IsCompact (closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' T) := by
  letI := F.geom.total_hausdorff
  have hcl : closedBall (0 : ℂ) D.r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball D.r_hi
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (((D.psi_cont i).mono hcl).preimage_isClosed_of_isClosed isClosed_ball hT.isClosed)
    inter_subset_left

/-! ## Solutions of bounded data are bounded -/

set_option maxHeartbeats 1600000 in
theorem bounded_solution {x : Sol D} {z : Dat D} (hadm : D.Adm x) (hsol : D.Solves x z) {M : ℝ}
    (h1 : ∀ i j, ∀ t ∈ D.Ov i j, ‖z.θ i j t‖ ≤ M)
    (h2 : ∀ i j, ∀ t ∈ D.Ax i j, ‖z.θx i j t‖ ≤ M)
    (h3 : ∀ i j, ∀ t ∈ D.Ay i j, ‖z.θy i j t‖ ≤ M) :
    (∀ i, ∃ C, ∀ t ∈ ball (0 : ℂ) D.r, ‖x.w i t‖ ≤ C) ∧
    (∀ j, ∃ C, ∀ ζ ∈ ball (0 : ℂ) D.δr, ‖x.u j ζ‖ ≤ C) ∧
    (∀ j, ∃ C, ∀ ζ ∈ ball (0 : ℂ) D.δr, ‖x.uy j ζ‖ ≤ C) := by
  letI := F.geom.total_hausdorff
  have hr := D.r_lo
  have hr' := D.r_hi
  have hd := D.hδr
  have hd' := D.hδr_lt
  have hG : ∀ i k, ∀ t ∈ (enlarge D).Ov i k, ContinuousAt (D.G i k) t ∧
      ContinuousAt (deriv (D.G i k)) t ∧ deriv (D.G i k) t ≠ 0 ∧
      ContinuousAt (fun s => D.KS i k x.v s) t := by
    intro i k t ht
    have ho := (enlarge D).isOpen_Ov i k
    have hn := ho.mem_nhds ht
    exact ⟨((enlarge D).G_differentiableOn i k).continuousOn.continuousAt hn,
      (analyticAt_deriv' (((enlarge D).G_differentiableOn i k).analyticAt hn)).continuousAt,
      (enlarge D).G_deriv_ne ht,
      (diff_KS (enlarge D) x.v i k).continuousOn.continuousAt hn⟩
  have hXx : ∀ i j, ∀ t ∈ (enlarge D).Ax i j, ContinuousAt (D.Xb i j) t ∧
      ContinuousAt (deriv (D.Xb i j)) t ∧ deriv (D.Xb i j) t ≠ 0 ∧
      ContinuousAt (fun s => D.KSx i j x.v s) t := by
    intro i j t ht
    have hdom := (enlarge D).Ax_sub i j ht
    have ho := (enlarge D).isOpen_Dom i j
    have hn := ho.mem_nhds hdom
    exact ⟨((enlarge D).Xb_differentiableOn i j).continuousOn.continuousAt hn,
      (analyticAt_deriv' (((enlarge D).Xb_differentiableOn i j).analyticAt hn)).continuousAt,
      (enlarge D).deriv_Xb_ne ht,
      (diff_KSx (enlarge D) x.v i j).continuousOn.continuousAt
        (((enlarge D).isOpen_Ax i j).mem_nhds ht)⟩
  have hYy : ∀ i j, ∀ t ∈ (enlarge D).Ay i j, ContinuousAt (D.Yb i j) t ∧
      ContinuousAt (deriv (D.Yb i j)) t ∧ deriv (D.Yb i j) t ≠ 0 ∧
      ContinuousAt (fun s => D.KSy i j x.v s) t := by
    intro i j t ht
    have hdom := (enlarge D).Ay_sub i j ht
    have ho := (enlarge D).isOpen_Dom i j
    have hn := ho.mem_nhds hdom
    exact ⟨((enlarge D).Yb_differentiableOn i j).continuousOn.continuousAt hn,
      (analyticAt_deriv' (((enlarge D).Yb_differentiableOn i j).analyticAt hn)).continuousAt,
      (enlarge D).deriv_Yb_ne ht,
      (diff_KSy (enlarge D) x.v i j).continuousOn.continuousAt
        (((enlarge D).isOpen_Ay i j).mem_nhds ht)⟩
  have hT1 : ∀ k : Fin D.m, IsCompact ((fun z => D.ψ k z b) '' closedBall (0 : ℂ) (1/2)) :=
    fun k => (isCompact_closedBall _ _).image_of_continuousOn
      ((D.psi_cont k).mono (closedBall_subset_ball (by norm_num)))
  have hZx : ∀ j, ContinuousOn (fun ζ => D.Z j b ζ 0) (closedBall (0 : ℂ) D.δr) :=
    fun j => (D.branch_smooth_x j).continuousOn.mono (closedBall_subset_ball hd')
  have hZy : ∀ j, ContinuousOn (fun ζ => D.Z j b 0 ζ) (closedBall (0 : ℂ) D.δr) :=
    fun j => (D.branch_smooth_y j).continuousOn.mono (closedBall_subset_ball hd')
  have hhalf : closedBall (0 : ℂ) (D.δr / 2) ⊆ closedBall (0 : ℂ) D.δr :=
    closedBall_subset_closedBall (by linarith)
  have hw : ∀ i, ∃ C, ∀ t ∈ ball (0 : ℂ) D.r, ‖x.w i t‖ ≤ C := by
    intro i
    have hK1 : ∀ k, ∃ C, ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
        ((fun z => D.ψ k z b) '' closedBall (0 : ℂ) (1/2)),
        ‖D.KS i k x.v t + x.w k (D.G i k t) / deriv (D.G i k) t‖ ≤ C := by
      intro k
      refine (compact_pre D i (hT1 k)).exists_bound_of_continuousOn
        fun t ht => ContinuousAt.continuousWithinAt ?_
      obtain ⟨htO, htG⟩ := mem_overlap D ht
      obtain ⟨cG, cG', nG, cK⟩ := hG i k t htO
      refine cK.add (ContinuousAt.div ?_ cG' nG)
      have htG' := mem_closedBall_zero_iff.1 htG
      have : ContinuousAt (x.w k) (D.G i k t) :=
        (hadm.1.1 k).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
      exact ContinuousAt.comp (g := x.w k) this cG
    have hK2 : ∀ j, ∃ C, ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
        ((fun ζ => D.Z j b ζ 0) '' closedBall (0 : ℂ) (D.δr / 2)),
        ‖D.KSx i j x.v t + x.u j (D.Xb i j t) / deriv (D.Xb i j) t‖ ≤ C := by
      intro j
      refine (compact_pre D i ((isCompact_closedBall _ _).image_of_continuousOn
        ((hZx j).mono hhalf))).exists_bound_of_continuousOn
        fun t ht => ContinuousAt.continuousWithinAt ?_
      obtain ⟨htc, ζ, hζ, he⟩ := ht
      have hζn := mem_closedBall_zero_iff.1 hζ
      obtain ⟨htA, hXb⟩ := mem_branch_x D htc (by linarith) he
      obtain ⟨cX, cX', nX, cK⟩ := hXx i j t htA
      refine cK.add (ContinuousAt.div ?_ cX' nX)
      have : ContinuousAt (x.u j) (D.Xb i j t) :=
        (hadm.2.1 j).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by rw [hXb]; linarith)))
      exact ContinuousAt.comp (g := x.u j) this cX
    have hK3 : ∀ j, ∃ C, ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
        ((fun ζ => D.Z j b 0 ζ) '' closedBall (0 : ℂ) (D.δr / 2)),
        ‖D.KSy i j x.v t + x.uy j (D.Yb i j t) / deriv (D.Yb i j) t‖ ≤ C := by
      intro j
      refine (compact_pre D i ((isCompact_closedBall _ _).image_of_continuousOn
        ((hZy j).mono hhalf))).exists_bound_of_continuousOn
        fun t ht => ContinuousAt.continuousWithinAt ?_
      obtain ⟨htc, ζ, hζ, he⟩ := ht
      have hζn := mem_closedBall_zero_iff.1 hζ
      obtain ⟨htA, hYb⟩ := mem_branch_y D htc (by linarith) he
      obtain ⟨cY, cY', nY, cK⟩ := hYy i j t htA
      refine cK.add (ContinuousAt.div ?_ cY' nY)
      have : ContinuousAt (x.uy j) (D.Yb i j t) :=
        (hadm.2.2 j).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by rw [hYb]; linarith)))
      exact ContinuousAt.comp (g := x.uy j) this cY
    choose C1 hC1 using hK1
    choose C2 hC2 using hK2
    choose C3 hC3 using hK3
    refine ⟨(∑ k, |C1 k|) + (∑ j, |C2 j|) + (∑ j, |C3 j|) + |M|, fun t ht => ?_⟩
    have s1 : 0 ≤ ∑ k, |C1 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s2 : 0 ≤ ∑ j, |C2 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s3 : 0 ≤ ∑ j, |C3 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM : M ≤ |M| := le_abs_self M
    have htc : t ∈ closedBall (0 : ℂ) D.r := ball_subset_closedBall ht
    rcases D.hcov _ (D.psi_mem i (D.ball_sub ht)).2.1 with ⟨k, t', ht', he⟩ | ⟨j, hO, hX, hY⟩
    · have ht'n := mem_ball_zero_iff.1 ht'
      have htOv : t ∈ D.Ov i k := ⟨ht, t', mem_ball_zero_iff.2 (by linarith), he⟩
      have htK : t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
          ((fun z => D.ψ k z b) '' closedBall (0 : ℂ) (1/2)) :=
        ⟨htc, t', ball_subset_closedBall ht', he⟩
      have e := hsol.1 i k t htOv
      unfold WorkingCover.δw at e
      have e' : x.w i t = (D.KS i k x.v t + x.w k (D.G i k t) / deriv (D.G i k) t) -
          z.θ i k t := by linear_combination e
      have hk : |C1 k| ≤ ∑ k, |C1 k| :=
        Finset.single_le_sum (f := fun k => |C1 k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      rw [e']
      refine (norm_sub_le _ _).trans ?_
      linarith [(hC1 k t htK).trans (le_abs_self _), h1 i k t htOv]
    · have hne := not_node D (D.ball_sub ht) (D.O_subset j hO)
      by_cases hX0 : D.X j (D.ψ i t b) = 0
      · have hA : t ∈ D.Ay i j := ⟨ht, hO, fun h => hne ⟨hX0, h⟩⟩
        have htK : t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
            ((fun ζ => D.Z j b 0 ζ) '' closedBall (0 : ℂ) (D.δr / 2)) :=
          ⟨htc, D.Yb i j t, mem_closedBall_zero_iff.2 (le_of_lt hY), (D.left_inverse_y hA).2⟩
        have e := hsol.2.2.1 i j t hA
        unfold WorkingCover.δy at e
        have e' : x.w i t = (D.KSy i j x.v t + x.uy j (D.Yb i j t) / deriv (D.Yb i j) t) -
            z.θy i j t := by linear_combination e
        have hj : |C3 j| ≤ ∑ j, |C3 j| :=
          Finset.single_le_sum (f := fun j => |C3 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        rw [e']
        refine (norm_sub_le _ _).trans ?_
        linarith [(hC3 j t htK).trans (le_abs_self _), h3 i j t hA]
      · have hA : t ∈ D.Ax i j := ⟨ht, hO, hX0⟩
        have htK : t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
            ((fun ζ => D.Z j b ζ 0) '' closedBall (0 : ℂ) (D.δr / 2)) :=
          ⟨htc, D.Xb i j t, mem_closedBall_zero_iff.2 (le_of_lt hX), (D.left_inverse_x hA).2⟩
        have e := hsol.2.1 i j t hA
        unfold WorkingCover.δx at e
        have e' : x.w i t = (D.KSx i j x.v t + x.u j (D.Xb i j t) / deriv (D.Xb i j) t) -
            z.θx i j t := by linear_combination e
        have hj : |C2 j| ≤ ∑ j, |C2 j| :=
          Finset.single_le_sum (f := fun j => |C2 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        rw [e']
        refine (norm_sub_le _ _).trans ?_
        linarith [(hC2 j t htK).trans (le_abs_self _), h2 i j t hA]
  refine ⟨hw, ?_, ?_⟩
  · intro j
    obtain ⟨B0, hB0⟩ : ∃ C, ∀ ζ ∈ closedBall (0 : ℂ) (D.δr / 2), ‖x.u j ζ‖ ≤ C :=
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((hadm.2.1 j).1.continuousOn.mono (closedBall_subset_ball (by linarith)))
    have hK : ∀ i, ∃ C4 C5 : ℝ, ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
        ((fun ζ => D.Z j b ζ 0) '' (closedBall (0 : ℂ) D.δr \ ball 0 (D.δr / 2))),
        ‖D.KSx i j x.v t‖ ≤ C4 ∧ ‖deriv (D.Xb i j) t‖ ≤ C5 := by
      intro i
      have hT := ((isCompact_closedBall (0 : ℂ) D.δr).diff
        (isOpen_ball (x := (0 : ℂ)) (ε := D.δr / 2))).image_of_continuousOn
        ((hZx j).mono diff_subset)
      have hmem : ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
          ((fun ζ => D.Z j b ζ 0) '' (closedBall (0 : ℂ) D.δr \ ball 0 (D.δr / 2))),
          t ∈ (enlarge D).Ax i j := by
        rintro t ⟨htc, ζ, ⟨hζ, -⟩, he⟩
        exact (mem_branch_x D htc (mem_closedBall_zero_iff.1 hζ) he).1
      obtain ⟨C4, hC4⟩ := (compact_pre D i hT).exists_bound_of_continuousOn
        (f := fun t => D.KSx i j x.v t)
        (fun t ht => (hXx i j t (hmem t ht)).2.2.2.continuousWithinAt)
      obtain ⟨C5, hC5⟩ := (compact_pre D i hT).exists_bound_of_continuousOn
        (f := deriv (D.Xb i j))
        (fun t ht => (hXx i j t (hmem t ht)).2.1.continuousWithinAt)
      exact ⟨C4, C5, fun t ht => ⟨hC4 t ht, hC5 t ht⟩⟩
    choose C4 C5 hC using hK
    choose Cw hCw using hw
    have hsum : 0 ≤ ∑ i, (|M| + |C4 i| + |Cw i|) * |C5 i| :=
      Finset.sum_nonneg fun _ _ => by positivity
    refine ⟨|B0| + ∑ i, (|M| + |C4 i| + |Cw i|) * |C5 i|, fun ζ hζ => ?_⟩
    by_cases h : ‖ζ‖ ≤ D.δr / 2
    · exact (hB0 ζ (mem_closedBall_zero_iff.2 h)).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right hsum))
    · have hlt := mem_ball_zero_iff.1 hζ
      obtain ⟨i, t, hA, hXb, he⟩ := D.exists_branch_x j ζ (le_of_lt (not_le.1 h)) hlt
      have htK : t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
          ((fun ζ => D.Z j b ζ 0) '' (closedBall (0 : ℂ) D.δr \ ball 0 (D.δr / 2))) :=
        ⟨ball_subset_closedBall hA.1, ζ, ⟨mem_closedBall_zero_iff.2 hlt.le,
          fun hb => h (le_of_lt (mem_ball_zero_iff.1 hb))⟩, he.symm⟩
      have e := hsol.2.1 i j t hA
      unfold WorkingCover.δx at e
      rw [hXb] at e
      have hne := D.deriv_Xb_ne hA
      have e' : x.u j ζ / deriv (D.Xb i j) t = z.θx i j t - D.KSx i j x.v t + x.w i t := by
        linear_combination -e
      have e'' : x.u j ζ = (z.θx i j t - D.KSx i j x.v t + x.w i t) * deriv (D.Xb i j) t := by
        rw [← e', div_mul_cancel₀ _ hne]
      have hi : (|M| + |C4 i| + |Cw i|) * |C5 i| ≤ ∑ i, (|M| + |C4 i| + |Cw i|) * |C5 i| :=
        Finset.single_le_sum (f := fun i => (|M| + |C4 i| + |Cw i|) * |C5 i|)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hn : ‖z.θx i j t - D.KSx i j x.v t + x.w i t‖ ≤ |M| + |C4 i| + |Cw i| := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact (h2 i j t hA).trans (le_abs_self _)
        · exact (hC i t htK).1.trans (le_abs_self _)
        · exact (hCw i t hA.1).trans (le_abs_self _)
      rw [e'', norm_mul]
      refine (mul_le_mul hn ((hC i t htK).2.trans (le_abs_self _)) (norm_nonneg _)
        (by positivity)).trans (hi.trans (le_add_of_nonneg_left (abs_nonneg _)))
  · intro j
    obtain ⟨B0, hB0⟩ : ∃ C, ∀ ζ ∈ closedBall (0 : ℂ) (D.δr / 2), ‖x.uy j ζ‖ ≤ C :=
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((hadm.2.2 j).1.continuousOn.mono (closedBall_subset_ball (by linarith)))
    have hK : ∀ i, ∃ C4 C5 : ℝ, ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
        ((fun ζ => D.Z j b 0 ζ) '' (closedBall (0 : ℂ) D.δr \ ball 0 (D.δr / 2))),
        ‖D.KSy i j x.v t‖ ≤ C4 ∧ ‖deriv (D.Yb i j) t‖ ≤ C5 := by
      intro i
      have hT := ((isCompact_closedBall (0 : ℂ) D.δr).diff
        (isOpen_ball (x := (0 : ℂ)) (ε := D.δr / 2))).image_of_continuousOn
        ((hZy j).mono diff_subset)
      have hmem : ∀ t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
          ((fun ζ => D.Z j b 0 ζ) '' (closedBall (0 : ℂ) D.δr \ ball 0 (D.δr / 2))),
          t ∈ (enlarge D).Ay i j := by
        rintro t ⟨htc, ζ, ⟨hζ, -⟩, he⟩
        exact (mem_branch_y D htc (mem_closedBall_zero_iff.1 hζ) he).1
      obtain ⟨C4, hC4⟩ := (compact_pre D i hT).exists_bound_of_continuousOn
        (f := fun t => D.KSy i j x.v t)
        (fun t ht => (hYy i j t (hmem t ht)).2.2.2.continuousWithinAt)
      obtain ⟨C5, hC5⟩ := (compact_pre D i hT).exists_bound_of_continuousOn
        (f := deriv (D.Yb i j))
        (fun t ht => (hYy i j t (hmem t ht)).2.1.continuousWithinAt)
      exact ⟨C4, C5, fun t ht => ⟨hC4 t ht, hC5 t ht⟩⟩
    choose C4 C5 hC using hK
    choose Cw hCw using hw
    have hsum : 0 ≤ ∑ i, (|M| + |C4 i| + |Cw i|) * |C5 i| :=
      Finset.sum_nonneg fun _ _ => by positivity
    refine ⟨|B0| + ∑ i, (|M| + |C4 i| + |Cw i|) * |C5 i|, fun ζ hζ => ?_⟩
    by_cases h : ‖ζ‖ ≤ D.δr / 2
    · exact (hB0 ζ (mem_closedBall_zero_iff.2 h)).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right hsum))
    · have hlt := mem_ball_zero_iff.1 hζ
      obtain ⟨i, t, hA, hYb, he⟩ := D.exists_branch_y j ζ (le_of_lt (not_le.1 h)) hlt
      have htK : t ∈ closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹'
          ((fun ζ => D.Z j b 0 ζ) '' (closedBall (0 : ℂ) D.δr \ ball 0 (D.δr / 2))) :=
        ⟨ball_subset_closedBall hA.1, ζ, ⟨mem_closedBall_zero_iff.2 hlt.le,
          fun hb => h (le_of_lt (mem_ball_zero_iff.1 hb))⟩, he.symm⟩
      have e := hsol.2.2.1 i j t hA
      unfold WorkingCover.δy at e
      rw [hYb] at e
      have hne := D.deriv_Yb_ne hA
      have e' : x.uy j ζ / deriv (D.Yb i j) t = z.θy i j t - D.KSy i j x.v t + x.w i t := by
        linear_combination -e
      have e'' : x.uy j ζ = (z.θy i j t - D.KSy i j x.v t + x.w i t) * deriv (D.Yb i j) t := by
        rw [← e', div_mul_cancel₀ _ hne]
      have hi : (|M| + |C4 i| + |Cw i|) * |C5 i| ≤ ∑ i, (|M| + |C4 i| + |Cw i|) * |C5 i| :=
        Finset.single_le_sum (f := fun i => (|M| + |C4 i| + |Cw i|) * |C5 i|)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hn : ‖z.θy i j t - D.KSy i j x.v t + x.w i t‖ ≤ |M| + |C4 i| + |Cw i| := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact (h3 i j t hA).trans (le_abs_self _)
        · exact (hC i t htK).1.trans (le_abs_self _)
        · exact (hCw i t hA.1).trans (le_abs_self _)
      rw [e'', norm_mul]
      refine (mul_le_mul hn ((hC i t htK).2.trans (le_abs_self _)) (norm_nonneg _)
        (by positivity)).trans (hi.trans (le_add_of_nonneg_left (abs_nonneg _)))

/-! ## The Banach spaces -/

/-- Extension by zero of a function on a set. -/
def ext0 {s : Set ℂ} (f : BoundedContinuousFunction s ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ s then f ⟨z, h⟩ else 0

theorem ext0_of_mem {s : Set ℂ} (f : BoundedContinuousFunction s ℂ) {z : ℂ} (h : z ∈ s) :
    ext0 f z = f ⟨z, h⟩ := by
  unfold ext0
  rw [dif_pos h]

theorem ext0_add {s : Set ℂ} (f f' : BoundedContinuousFunction s ℂ) :
    ext0 (f + f') = ext0 f + ext0 f' := by
  funext z
  simp only [ext0, Pi.add_apply]
  split_ifs <;> simp

theorem ext0_smul {s : Set ℂ} (c : ℂ) (f : BoundedContinuousFunction s ℂ) :
    ext0 (c • f) = c • ext0 f := by
  funext z
  simp only [ext0, Pi.smul_apply]
  split_ifs <;> simp

theorem ext0_tendsto {s : Set ℂ} {f : ℕ → BoundedContinuousFunction s ℂ}
    {f0 : BoundedContinuousFunction s ℂ} (h : Tendsto f atTop (𝓝 f0)) (z : ℂ) :
    Tendsto (fun k => ext0 (f k) z) atTop (𝓝 (ext0 f0 z)) := by
  unfold ext0
  split_ifs with hz
  · exact ((BoundedContinuousFunction.continuous_eval_const (x := (⟨z, hz⟩ : s))).tendsto f0).comp h
  · exact tendsto_const_nhds

theorem ext0_differentiable {s : Set ℂ} (hs : IsOpen s) {f : ℕ → BoundedContinuousFunction s ℂ}
    {f0 : BoundedContinuousFunction s ℂ} (h : Tendsto f atTop (𝓝 f0))
    (hf : ∀ k, DifferentiableOn ℂ (ext0 (f k)) s) : DifferentiableOn ℂ (ext0 f0) s := by
  have hu : TendstoUniformlyOn (fun k => ext0 (f k)) (ext0 f0) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with k hk z hz
    rw [ext0_of_mem _ hz, ext0_of_mem _ hz, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk
  exact hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hf) hs

/-- Bounded unknowns. -/
abbrev XSp : Type :=
  BaseModel g n × (Fin D.m → BoundedContinuousFunction (ball (0 : ℂ) D.r) ℂ) ×
    (Fin D.δ → BoundedContinuousFunction (ball (0 : ℂ) D.δr) ℂ) ×
    (Fin D.δ → BoundedContinuousFunction (ball (0 : ℂ) D.δr) ℂ)

/-- Bounded data. -/
abbrev YSp : Type :=
  ((i j : Fin D.m) → BoundedContinuousFunction (D.Ov i j) ℂ) ×
    ((i : Fin D.m) → (j : Fin D.δ) → BoundedContinuousFunction (D.Ax i j) ℂ) ×
    ((i : Fin D.m) → (j : Fin D.δ) → BoundedContinuousFunction (D.Ay i j) ℂ) × (Fin D.δ → ℂ)

/-- The unknowns represented by bounded functions. -/
def toSol (x : XSp D) : Sol D :=
  ⟨x.1, fun i => ext0 (x.2.1 i), fun j => ext0 (x.2.2.1 j), fun j => ext0 (x.2.2.2 j)⟩

/-- The data represented by bounded functions. -/
def toDatY (θ : YSp D) : Dat D :=
  ⟨fun i j => ext0 (θ.1 i j), fun i j => ext0 (θ.2.1 i j), fun i j => ext0 (θ.2.2.1 i j), θ.2.2.2⟩

theorem toSol_add (x y : XSp D) : toSol D (x + y) =
    ⟨(toSol D x).v + (toSol D y).v, (toSol D x).w + (toSol D y).w,
      (toSol D x).u + (toSol D y).u, (toSol D x).uy + (toSol D y).uy⟩ := by
  have h1 : (fun i => ext0 ((x + y).2.1 i)) =
      (fun i => ext0 (x.2.1 i)) + fun i => ext0 (y.2.1 i) := funext fun i => ext0_add _ _
  have h2 : (fun i => ext0 ((x + y).2.2.1 i)) =
      (fun i => ext0 (x.2.2.1 i)) + fun i => ext0 (y.2.2.1 i) := funext fun i => ext0_add _ _
  have h3 : (fun i => ext0 ((x + y).2.2.2 i)) =
      (fun i => ext0 (x.2.2.2 i)) + fun i => ext0 (y.2.2.2 i) := funext fun i => ext0_add _ _
  unfold toSol
  rw [h1, h2, h3]
  rfl

theorem toSol_smul (c : ℂ) (x : XSp D) : toSol D (c • x) =
    ⟨c • (toSol D x).v, c • (toSol D x).w, c • (toSol D x).u, c • (toSol D x).uy⟩ := by
  have h1 : (fun i => ext0 ((c • x).2.1 i)) = c • fun i => ext0 (x.2.1 i) :=
    funext fun i => ext0_smul _ _
  have h2 : (fun i => ext0 ((c • x).2.2.1 i)) = c • fun i => ext0 (x.2.2.1 i) :=
    funext fun i => ext0_smul _ _
  have h3 : (fun i => ext0 ((c • x).2.2.2 i)) = c • fun i => ext0 (x.2.2.2 i) :=
    funext fun i => ext0_smul _ _
  unfold toSol
  rw [h1, h2, h3]
  rfl

theorem toDatY_add (x y : YSp D) : toDatY D (x + y) =
    ⟨(toDatY D x).θ + (toDatY D y).θ, (toDatY D x).θx + (toDatY D y).θx,
      (toDatY D x).θy + (toDatY D y).θy, (toDatY D x).s + (toDatY D y).s⟩ := by
  have h1 : (fun i j => ext0 ((x + y).1 i j)) =
      (fun i j => ext0 (x.1 i j)) + fun i j => ext0 (y.1 i j) :=
    funext fun i => funext fun j => ext0_add _ _
  have h2 : (fun i j => ext0 ((x + y).2.1 i j)) =
      (fun i j => ext0 (x.2.1 i j)) + fun i j => ext0 (y.2.1 i j) :=
    funext fun i => funext fun j => ext0_add _ _
  have h3 : (fun i j => ext0 ((x + y).2.2.1 i j)) =
      (fun i j => ext0 (x.2.2.1 i j)) + fun i j => ext0 (y.2.2.1 i j) :=
    funext fun i => funext fun j => ext0_add _ _
  unfold toDatY
  rw [h1, h2, h3]
  rfl

theorem toDatY_smul (c : ℂ) (x : YSp D) : toDatY D (c • x) =
    ⟨c • (toDatY D x).θ, c • (toDatY D x).θx, c • (toDatY D x).θy, c • (toDatY D x).s⟩ := by
  have h1 : (fun i j => ext0 ((c • x).1 i j)) = c • fun i j => ext0 (x.1 i j) :=
    funext fun i => funext fun j => ext0_smul _ _
  have h2 : (fun i j => ext0 ((c • x).2.1 i j)) = c • fun i j => ext0 (x.2.1 i j) :=
    funext fun i => funext fun j => ext0_smul _ _
  have h3 : (fun i j => ext0 ((c • x).2.2.1 i j)) = c • fun i j => ext0 (x.2.2.1 i j) :=
    funext fun i => funext fun j => ext0_smul _ _
  unfold toDatY
  rw [h1, h2, h3]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- Admissible bounded unknowns. -/
def XS : Submodule ℂ (XSp D) where
  carrier := {x | D.Adm (toSol D x)}
  add_mem' := fun {x y} hx hy => by
    show D.Adm (toSol D (x + y))
    rw [toSol_add]
    exact adm_add D hx hy
  zero_mem' := by
    refine adm_congr D (adm_zero D 0) (fun i t ht => ?_) (fun j t ht => ?_) (fun j t ht => ?_)
    · show ext0 0 t = (0 : ℂ)
      rw [ext0_of_mem _ ht]; rfl
    · show ext0 0 t = (0 : ℂ)
      rw [ext0_of_mem _ ht]; rfl
    · show ext0 0 t = (0 : ℂ)
      rw [ext0_of_mem _ ht]; rfl
  smul_mem' := fun c x hx => by
    show D.Adm (toSol D (c • x))
    rw [toSol_smul]
    exact adm_smul D c hx

set_option synthInstance.maxHeartbeats 400000 in
/-- Compatible bounded data. -/
def YS : Submodule ℂ (YSp D) where
  carrier := {θ | D.DatOk (toDatY D θ)}
  add_mem' := fun {x y} hx hy => by
    show D.DatOk (toDatY D (x + y))
    rw [toDatY_add]
    exact datOk_add D hx hy
  zero_mem' := by
    refine datOk_congr D (datOk_s D 0) (fun i j t ht => ?_) (fun i j t ht => ?_)
      (fun i j t ht => ?_)
    · show ext0 0 t = (0 : ℂ)
      rw [ext0_of_mem _ ht]; rfl
    · show ext0 0 t = (0 : ℂ)
      rw [ext0_of_mem _ ht]; rfl
    · show ext0 0 t = (0 : ℂ)
      rw [ext0_of_mem _ ht]; rfl
  smul_mem' := fun c x hx => by
    show D.DatOk (toDatY D (c • x))
    rw [toDatY_smul]
    exact datOk_smul D c hx

set_option synthInstance.maxHeartbeats 400000 in
theorem XS_closed : IsClosed (XS D : Set (XSp D)) := by
  refine IsSeqClosed.isClosed fun x x0 hx h => ?_
  have h1 : ∀ i, Tendsto (fun k => (x k).2.1 i) atTop (𝓝 (x0.2.1 i)) := fun i =>
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp h
  have h2 : ∀ j, Tendsto (fun k => (x k).2.2.1 j) atTop (𝓝 (x0.2.2.1 j)) := fun j =>
    ((continuous_apply j).comp (continuous_fst.comp
      (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp h
  have h3 : ∀ j, Tendsto (fun k => (x k).2.2.2 j) atTop (𝓝 (x0.2.2.2 j)) := fun j =>
    ((continuous_apply j).comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp h
  have zero : ∀ {s : Set ℂ} (f : ℕ → BoundedContinuousFunction s ℂ)
      (f0 : BoundedContinuousFunction s ℂ), Tendsto f atTop (𝓝 f0) →
      (∀ k, ext0 (f k) 0 = 0) → ext0 f0 0 = 0 := by
    intro s f f0 hf h0
    refine tendsto_nhds_unique (ext0_tendsto hf 0) ?_
    rw [show (fun k => ext0 (f k) 0) = fun _ => (0 : ℂ) from funext h0]
    exact tendsto_const_nhds
  refine ⟨⟨fun i => ext0_differentiable isOpen_ball (h1 i) fun k => (hx k).1.1 i,
      fun i hi => zero _ _ (h1 i) fun k => (hx k).1.2 i hi⟩,
    fun j => ⟨ext0_differentiable isOpen_ball (h2 j) fun k => ((hx k).2.1 j).1,
      zero _ _ (h2 j) fun k => ((hx k).2.1 j).2⟩,
    fun j => ⟨ext0_differentiable isOpen_ball (h3 j) fun k => ((hx k).2.2 j).1,
      zero _ _ (h3 j) fun k => ((hx k).2.2 j).2⟩⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem YS_closed : IsClosed (YS D : Set (YSp D)) := by
  refine IsSeqClosed.isClosed fun x x0 hx h => ?_
  have p1 : Tendsto (fun k => (x k).1) atTop (𝓝 x0.1) := (continuous_fst.tendsto x0).comp h
  have p2 : Tendsto (fun k => (x k).2) atTop (𝓝 x0.2) := (continuous_snd.tendsto x0).comp h
  have p21 : Tendsto (fun k => (x k).2.1) atTop (𝓝 x0.2.1) := (continuous_fst.tendsto x0.2).comp p2
  have p22 : Tendsto (fun k => (x k).2.2) atTop (𝓝 x0.2.2) := (continuous_snd.tendsto x0.2).comp p2
  have p221 : Tendsto (fun k => (x k).2.2.1) atTop (𝓝 x0.2.2.1) :=
    (continuous_fst.tendsto x0.2.2).comp p22
  have h1 : ∀ i j, Tendsto (fun k => (x k).1 i j) atTop (𝓝 (x0.1 i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p1 i) j
  have h2 : ∀ i j, Tendsto (fun k => (x k).2.1 i j) atTop (𝓝 (x0.2.1 i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p21 i) j
  have h3 : ∀ i j, Tendsto (fun k => (x k).2.2.1 i j) atTop (𝓝 (x0.2.2.1 i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p221 i) j
  refine ⟨fun i j => ext0_differentiable (D.isOpen_Ov i j) (h1 i j) fun k => (hx k).1 i j,
    fun i j k t ht ht' => ?_,
    fun i j => ⟨ext0_differentiable (D.isOpen_Ax i j) (h2 i j) fun k => ((hx k).2.2.1 i j).1,
      ext0_differentiable (D.isOpen_Ay i j) (h3 i j) fun k => ((hx k).2.2.1 i j).2⟩,
    fun i j k t ht ht' => ?_, fun i j k t ht ht' => ?_⟩
  · refine tendsto_nhds_unique (ext0_tendsto (h1 i k) t) ?_
    have : (fun l => ext0 ((x l).1 i k) t) = fun l =>
        ext0 ((x l).1 i j) t + ext0 ((x l).1 j k) (D.G i j t) / deriv (D.G i j) t :=
      funext fun l => (hx l).2.1 i j k t ht ht'
    rw [this]
    exact (ext0_tendsto (h1 i j) t).add ((ext0_tendsto (h1 j k) _).div_const _)
  · refine tendsto_nhds_unique (ext0_tendsto (h1 i j) t) ?_
    have : (fun l => ext0 ((x l).1 i j) t) = fun l =>
        ext0 ((x l).2.1 i k) t - ext0 ((x l).2.1 j k) (D.G i j t) / deriv (D.G i j) t :=
      funext fun l => (hx l).2.2.2.1 i j k t ht ht'
    rw [this]
    exact (ext0_tendsto (h2 i k) t).sub ((ext0_tendsto (h2 j k) _).div_const _)
  · refine tendsto_nhds_unique (ext0_tendsto (h1 i j) t) ?_
    have : (fun l => ext0 ((x l).1 i j) t) = fun l =>
        ext0 ((x l).2.2.1 i k) t - ext0 ((x l).2.2.1 j k) (D.G i j t) / deriv (D.G i j) t :=
      funext fun l => (hx l).2.2.2.2 i j k t ht ht'
    rw [this]
    exact (ext0_tendsto (h3 i k) t).sub ((ext0_tendsto (h3 j k) _).div_const _)

/-- Unprojected data as a product space. -/
abbrev Raw : Type :=
  (Fin D.m → Fin D.m → ℂ → ℂ) × (Fin D.m → Fin D.δ → ℂ → ℂ) ×
    (Fin D.m → Fin D.δ → ℂ → ℂ) × (Fin D.δ → ℂ)

/-- A point of the product space as a datum. -/
def toDat (r : Raw D) : Dat D := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.SolveAux

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.NodalLinear

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.SolveAux

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- If the homogeneous problem is trivial and the data with `v = 0` are spanned modulo
coboundaries by `3g - 3 + n - δ` classes, every compatible datum is solvable. -/
theorem solve (D : BufferedCover F b)
    (hinj : ∀ x : BufferedSol D, D.Adm x → D.Hom x → D.ZeroSol x)
    (hdec : ∃ K : Fin (3 * g + n - 3 - D.δ) → BufferedDat D, (∀ a, D.DatOk (K a)) ∧
      ∀ z : BufferedDat D, D.DatOk z →
        ∃ (t : Fin (3 * g + n - 3 - D.δ) → ℂ) (x : BufferedSol D),
          x.v = 0 ∧ D.Adm x ∧
          (∀ i j, ∀ z' ∈ D.Ov i j,
            z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ax i j,
            z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ay i j,
            z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z'))
    (z : BufferedDat D) (hz : D.DatOk z) :
    ∃ x : BufferedSol D, D.Adm x ∧ D.Solves x z := by
  obtain ⟨K, hK, hdec⟩ := hdec
  let Z : Submodule ℂ (Raw D) :=
    { carrier := {r | D.DatOk (toDat D r)}
      add_mem' := fun hx hy => datOk_add D hx hy
      zero_mem' := datOk_s D 0
      smul_mem' := fun c _ hx => datOk_smul D c hx }
  let B : Submodule ℂ Z :=
    { carrier := {θ | ∃ w u uy, D.Adm ⟨0, w, u, uy⟩ ∧
        (∀ i j, ∀ t ∈ D.Ov i j, θ.1.1 i j t = D.δw w i j t) ∧
        (∀ i j, ∀ t ∈ D.Ax i j, θ.1.2.1 i j t = D.δx w u i j t) ∧
        (∀ i j, ∀ t ∈ D.Ay i j, θ.1.2.2.1 i j t = D.δy w uy i j t) ∧ θ.1.2.2.2 = 0}
      add_mem' := fun {x y} hx hy => by
        obtain ⟨w, u, uy, ha, e1, e2, e3, e4⟩ := hx
        obtain ⟨w', u', uy', ha', e1', e2', e3', e4'⟩ := hy
        refine ⟨w + w', u + u', uy + uy', adm_add D ha ha', fun i j t ht => ?_,
          fun i j t ht => ?_, fun i j t ht => ?_, ?_⟩
        · show x.1.1 i j t + y.1.1 i j t = _
          rw [e1 i j t ht, e1' i j t ht, δw_add]
        · show x.1.2.1 i j t + y.1.2.1 i j t = _
          rw [e2 i j t ht, e2' i j t ht, δx_add]
        · show x.1.2.2.1 i j t + y.1.2.2.1 i j t = _
          rw [e3 i j t ht, e3' i j t ht, δy_add]
        · show x.1.2.2.2 + y.1.2.2.2 = 0
          rw [e4, e4', add_zero]
      zero_mem' := by
        refine ⟨0, 0, 0, adm_zero D 0, fun i j t _ => ?_, fun i j t _ => ?_,
          fun i j t _ => ?_, rfl⟩
        · show (0 : ℂ) = _
          simp [WorkingCover.δw]
        · show (0 : ℂ) = _
          simp [WorkingCover.δx]
        · show (0 : ℂ) = _
          simp [WorkingCover.δy]
      smul_mem' := fun c x hx => by
        obtain ⟨w, u, uy, ha, e1, e2, e3, e4⟩ := hx
        refine ⟨c • w, c • u, c • uy, adm_smul D c ha, fun i j t ht => ?_,
          fun i j t ht => ?_, fun i j t ht => ?_, ?_⟩
        · show c * x.1.1 i j t = _
          rw [e1 i j t ht, δw_smul]
        · show c * x.1.2.1 i j t = _
          rw [e2 i j t ht, δx_smul]
        · show c * x.1.2.2.1 i j t = _
          rw [e3 i j t ht, δy_smul]
        · show c • x.1.2.2.2 = 0
          rw [e4, smul_zero] }
  let KSZ : BaseModel g n →ₗ[ℂ] Z :=
    { toFun := fun v => ⟨(fun i j t => D.KS i j v t, fun i j t => D.KSx i j v t,
        fun i j t => D.KSy i j v t, D.dτ v), datOk_KS D v⟩
      map_add' := fun v v' => Subtype.ext (Prod.ext
        (funext fun i => funext fun j => funext fun t => KS_add D i j v v' t)
        (Prod.ext (funext fun i => funext fun j => funext fun t => KSx_add D i j v v' t)
          (Prod.ext (funext fun i => funext fun j => funext fun t => KSy_add D i j v v' t)
            (funext fun j => dτ_add D v v' j))))
      map_smul' := fun c v => Subtype.ext (Prod.ext
        (funext fun i => funext fun j => funext fun t => KS_smul D i j c v t)
        (Prod.ext (funext fun i => funext fun j => funext fun t => KSx_smul D i j c v t)
          (Prod.ext (funext fun i => funext fun j => funext fun t => KSy_smul D i j c v t)
            (funext fun j => dτ_smul D c v j)))) }
  let L : BaseModel g n →ₗ[ℂ] (Z ⧸ B) := B.mkQ.comp KSZ
  let K' : Fin (3 * g + n - 3 - D.δ) → Z := fun a =>
    ⟨((K a).θ, (K a).θx, (K a).θy, (K a).s), hK a⟩
  let E : Fin D.δ → Z := fun j => ⟨(0, 0, 0, Pi.single j 1), datOk_s D _⟩
  let f : Fin (3 * g + n - 3 - D.δ) ⊕ Fin D.δ → Z ⧸ B :=
    Sum.elim (fun a => B.mkQ (K' a)) (fun j => B.mkQ (E j))
  have hspan : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨θ, rfl⟩ := B.mkQ_surjective q
    obtain ⟨t, x, -, hadm, e1, e2, e3⟩ := hdec (toDat D θ.1) θ.2
    let c : Fin D.δ → ℂ := fun j => θ.1.2.2.2 j - ∑ a, t a * (K a).s j
    set S : Z := ∑ a, t a • K' a + ∑ j, c j • E j with hS
    have hev : ∀ ev : Z →ₗ[ℂ] ℂ, ev S = ∑ a, t a * ev (K' a) + ∑ j, c j * ev (E j) := by
      intro ev
      simp only [hS, map_add, map_sum, map_smul, smul_eq_mul]
    have s1 : ∀ i j t', S.1.1 i j t' = ∑ a, t a * (K a).θ i j t' := by
      intro i j t'
      have h := hev ((LinearMap.proj t').comp ((LinearMap.proj j).comp ((LinearMap.proj i).comp
        ((LinearMap.fst ℂ _ _).comp Z.subtype))))
      have h0 : ∀ l, (E l).1.1 i j t' = 0 := fun l => rfl
      refine h.trans ?_
      have h0' : (∑ l, c l * (E l).1.1 i j t') = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [h0, mul_zero]
      show (∑ a, t a * (K a).θ i j t') + (∑ l, c l * (E l).1.1 i j t') = _
      rw [h0', add_zero]
    have s2 : ∀ i j t', S.1.2.1 i j t' = ∑ a, t a * (K a).θx i j t' := by
      intro i j t'
      have h := hev ((LinearMap.proj t').comp ((LinearMap.proj j).comp ((LinearMap.proj i).comp
        ((LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp Z.subtype)))))
      have h0 : ∀ l, (E l).1.2.1 i j t' = 0 := fun l => rfl
      refine h.trans ?_
      have h0' : (∑ l, c l * (E l).1.2.1 i j t') = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [h0, mul_zero]
      show (∑ a, t a * (K a).θx i j t') + (∑ l, c l * (E l).1.2.1 i j t') = _
      rw [h0', add_zero]
    have s3 : ∀ i j t', S.1.2.2.1 i j t' = ∑ a, t a * (K a).θy i j t' := by
      intro i j t'
      have h := hev ((LinearMap.proj t').comp ((LinearMap.proj j).comp ((LinearMap.proj i).comp
        ((LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp
          ((LinearMap.snd ℂ _ _).comp Z.subtype))))))
      have h0 : ∀ l, (E l).1.2.2.1 i j t' = 0 := fun l => rfl
      refine h.trans ?_
      have h0' : (∑ l, c l * (E l).1.2.2.1 i j t') = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [h0, mul_zero]
      show (∑ a, t a * (K a).θy i j t') + (∑ l, c l * (E l).1.2.2.1 i j t') = _
      rw [h0', add_zero]
    have s4 : ∀ k, S.1.2.2.2 k = θ.1.2.2.2 k := by
      intro k
      have h := hev ((LinearMap.proj k).comp ((LinearMap.snd ℂ _ _).comp
        ((LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp Z.subtype))))
      refine h.trans ?_
      have h0 : (∑ l, c l * (E l).1.2.2.2 k) = c k := by
        have h5 : ∀ l, c l * (E l).1.2.2.2 k = if l = k then c l else 0 := by
          intro l
          show c l * (Pi.single l 1 : Fin D.δ → ℂ) k = _
          rw [Pi.single_apply]
          by_cases hlk : l = k
          · subst hlk; simp
          · rw [if_neg (fun h => hlk h.symm), if_neg hlk, mul_zero]
        simp only [h5, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      show (∑ a, t a * (K a).s k) + (∑ l, c l * (E l).1.2.2.2 k) = _
      rw [h0]
      show (∑ a, t a * (K a).s k) + (θ.1.2.2.2 k - ∑ a, t a * (K a).s k) = _
      ring
    have he : B.mkQ θ = B.mkQ S := by
      refine (Submodule.Quotient.eq B).2 ⟨x.w, x.u, x.uy, hadm, fun i j t' ht => ?_,
        fun i j t' ht => ?_, fun i j t' ht => ?_, ?_⟩
      · show θ.1.1 i j t' - S.1.1 i j t' = _
        rw [s1]
        have := e1 i j t' ht
        change θ.1.1 i j t' = _ at this
        rw [this]; ring
      · show θ.1.2.1 i j t' - S.1.2.1 i j t' = _
        rw [s2]
        have := e2 i j t' ht
        change θ.1.2.1 i j t' = _ at this
        rw [this]; ring
      · show θ.1.2.2.1 i j t' - S.1.2.2.1 i j t' = _
        rw [s3]
        have := e3 i j t' ht
        change θ.1.2.2.1 i j t' = _ at this
        rw [this]; ring
      · funext k
        show θ.1.2.2.2 k - S.1.2.2.2 k = 0
        rw [s4, sub_self]
    rw [he, hS, map_add, map_sum, map_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_)
      (Submodule.sum_mem _ fun j _ => ?_)
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  haveI : FiniteDimensional ℂ (Z ⧸ B) := by
    refine ⟨?_⟩
    rw [← hspan]
    exact Submodule.fg_span (Set.finite_range _)
  have hle : Module.finrank ℂ (Z ⧸ B) ≤ 3 * g + n - 3 := by
    rw [← finrank_top ℂ (Z ⧸ B), ← hspan]
    refine (finrank_range_le_card (R := ℂ) f).trans ?_
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.sub_add_cancel D.hδle).le
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hmem : KSZ v ∈ B := (Submodule.Quotient.mk_eq_zero B).1 hv
    obtain ⟨w, u, uy, ha, e1, e2, e3, e4⟩ := hmem
    have ha' : D.Adm ⟨v, (-1 : ℂ) • w, (-1 : ℂ) • u, (-1 : ℂ) • uy⟩ := adm_smul D (-1) ha
    have hom : D.Hom ⟨v, (-1 : ℂ) • w, (-1 : ℂ) • u, (-1 : ℂ) • uy⟩ := by
      refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_, fun j => ?_⟩
      · show D.KS i j v t + D.δw ((-1 : ℂ) • w) i j t = 0
        have h : D.KS i j v t = D.δw w i j t := e1 i j t ht
        rw [δw_smul, h]; ring
      · show D.KSx i j v t + D.δx ((-1 : ℂ) • w) ((-1 : ℂ) • u) i j t = 0
        have h : D.KSx i j v t = D.δx w u i j t := e2 i j t ht
        rw [δx_smul, h]; ring
      · show D.KSy i j v t + D.δy ((-1 : ℂ) • w) ((-1 : ℂ) • uy) i j t = 0
        have h : D.KSy i j v t = D.δy w uy i j t := e3 i j t ht
        rw [δy_smul, h]; ring
      · exact congrFun e4 j
    exact (hinj _ ha' hom).1
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_of_inj hLinj
    have h2 : Module.finrank ℂ (BaseModel g n) = 3 * g + n - 3 := by
      simp [BaseModel]
    have h3 := Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨v, hv⟩ := hsurj (B.mkQ ⟨(z.θ, z.θx, z.θy, z.s), hz⟩)
  have hmem : (⟨(z.θ, z.θx, z.θy, z.s), hz⟩ : Z) - KSZ v ∈ B :=
    (Submodule.Quotient.eq B).1 hv.symm
  obtain ⟨w, u, uy, ha, e1, e2, e3, e4⟩ := hmem
  refine ⟨⟨v, w, u, uy⟩, ha, fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_,
    fun j => ?_⟩
  · have h : z.θ i j t - D.KS i j v t = D.δw w i j t := e1 i j t ht
    show z.θ i j t = D.KS i j v t + D.δw w i j t
    rw [← h]; ring
  · have h : z.θx i j t - D.KSx i j v t = D.δx w u i j t := e2 i j t ht
    show z.θx i j t = D.KSx i j v t + D.δx w u i j t
    rw [← h]; ring
  · have h : z.θy i j t - D.KSy i j v t = D.δy w uy i j t := e3 i j t ht
    show z.θy i j t = D.KSy i j v t + D.δy w uy i j t
    rw [← h]; ring
  · have h : z.s j - D.dτ v j = 0 := congrFun e4 j
    exact (sub_eq_zero.1 h).symm

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Solutions of the linear problem are bounded linearly in the data. -/
theorem solve_bounded (D : BufferedCover F b)
    (hinj : ∀ x : BufferedSol D, D.Adm x → D.Hom x → D.ZeroSol x)
    (hsolve : ∀ z : BufferedDat D, D.DatOk z → ∃ x : BufferedSol D, D.Adm x ∧ D.Solves x z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (z : BufferedDat D), D.DatOk z →
      (∀ i j, ∀ z' ∈ D.Ov i j, ‖z.θ i j z'‖ ≤ M) →
      (∀ i j, ∀ z' ∈ D.Ax i j, ‖z.θx i j z'‖ ≤ M) →
      (∀ i j, ∀ z' ∈ D.Ay i j, ‖z.θy i j z'‖ ≤ M) →
      (∀ j, ‖z.s j‖ ≤ M) →
      ∃ x : BufferedSol D, D.Adm x ∧ ‖x.v‖ ≤ C * M ∧
        (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, ‖x.w i z'‖ ≤ C * M) ∧
        (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, ‖x.u j ζ‖ ≤ C * M ∧ ‖x.uy j ζ‖ ≤ C * M) ∧
        D.Solves x z := by
  haveI : CompleteSpace (XS D) := (XS_closed D).completeSpace_coe
  haveI : CompleteSpace (YS D) := (YS_closed D).completeSpace_coe
  have huniq : ∀ (θ : YSp D) (x y : XS D), D.Solves (toSol D x.1) (toDatY D θ) →
      D.Solves (toSol D y.1) (toDatY D θ) → x = y := by
    intro θ x y hx hy
    have hom := hom_of_sub D hx hy
    have hadm : D.Adm ⟨(toSol D x.1).v - (toSol D y.1).v, (toSol D x.1).w - (toSol D y.1).w,
        (toSol D x.1).u - (toSol D y.1).u, (toSol D x.1).uy - (toSol D y.1).uy⟩ :=
      adm_sub D x.2 y.2
    obtain ⟨hv, hw, hu⟩ := hinj _ hadm hom
    apply Subtype.ext
    refine Prod.ext (sub_eq_zero.1 hv) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i
      ext ⟨t, ht⟩
      have h : ext0 (x.1.2.1 i) t - ext0 (y.1.2.1 i) t = 0 := hw i t ht
      rw [ext0_of_mem _ ht, ext0_of_mem _ ht, sub_eq_zero] at h
      exact h
    · funext j
      ext ⟨t, ht⟩
      have h : ext0 (x.1.2.2.1 j) t - ext0 (y.1.2.2.1 j) t = 0 := (hu j t ht).1
      rw [ext0_of_mem _ ht, ext0_of_mem _ ht, sub_eq_zero] at h
      exact h
    · funext j
      ext ⟨t, ht⟩
      have h : ext0 (x.1.2.2.2 j) t - ext0 (y.1.2.2.2 j) t = 0 := (hu j t ht).2
      rw [ext0_of_mem _ ht, ext0_of_mem _ ht, sub_eq_zero] at h
      exact h
  have hex : ∀ θ : YS D, ∃ x : XS D, D.Solves (toSol D x.1) (toDatY D θ.1) := by
    intro θ
    obtain ⟨x0, ha, hs⟩ := hsolve _ θ.2
    have b1 : ∀ i j, ∀ t ∈ D.Ov i j, ‖(toDatY D θ.1).θ i j t‖ ≤ ‖θ.1‖ := by
      intro i j t ht
      show ‖ext0 (θ.1.1 i j) t‖ ≤ _
      rw [ext0_of_mem _ ht]
      exact ((θ.1.1 i j).norm_coe_le_norm _).trans ((norm_le_pi_norm (θ.1.1 i) j).trans
        ((norm_le_pi_norm θ.1.1 i).trans (norm_fst_le θ.1)))
    have b2 : ∀ i j, ∀ t ∈ D.Ax i j, ‖(toDatY D θ.1).θx i j t‖ ≤ ‖θ.1‖ := by
      intro i j t ht
      show ‖ext0 (θ.1.2.1 i j) t‖ ≤ _
      rw [ext0_of_mem _ ht]
      exact ((θ.1.2.1 i j).norm_coe_le_norm _).trans ((norm_le_pi_norm (θ.1.2.1 i) j).trans
        ((norm_le_pi_norm θ.1.2.1 i).trans ((norm_fst_le θ.1.2).trans (norm_snd_le θ.1))))
    have b3 : ∀ i j, ∀ t ∈ D.Ay i j, ‖(toDatY D θ.1).θy i j t‖ ≤ ‖θ.1‖ := by
      intro i j t ht
      show ‖ext0 (θ.1.2.2.1 i j) t‖ ≤ _
      rw [ext0_of_mem _ ht]
      exact ((θ.1.2.2.1 i j).norm_coe_le_norm _).trans ((norm_le_pi_norm (θ.1.2.2.1 i) j).trans
        ((norm_le_pi_norm θ.1.2.2.1 i).trans ((norm_fst_le θ.1.2.2).trans
          ((norm_snd_le θ.1.2).trans (norm_snd_le θ.1)))))
    have hbd := bounded_solution D ha hs b1 b2 b3
    choose Cw hCw using hbd.1
    choose Cu hCu using hbd.2.1
    choose Cy hCy using hbd.2.2
    let fw : Fin D.m → BoundedContinuousFunction (ball (0 : ℂ) D.r) ℂ := fun i =>
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t => x0.w i t.1)
        ((ha.1.1 i).continuousOn.restrict) (Cw i) (fun t => hCw i t.1 t.2)
    let fu : Fin D.δ → BoundedContinuousFunction (ball (0 : ℂ) D.δr) ℂ := fun j =>
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t => x0.u j t.1)
        ((ha.2.1 j).1.continuousOn.restrict) (Cu j) (fun t => hCu j t.1 t.2)
    let fy : Fin D.δ → BoundedContinuousFunction (ball (0 : ℂ) D.δr) ℂ := fun j =>
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t => x0.uy j t.1)
        ((ha.2.2 j).1.continuousOn.restrict) (Cy j) (fun t => hCy j t.1 t.2)
    have hw : ∀ i, EqOn (ext0 (fw i)) (x0.w i) (ball (0 : ℂ) D.r) := fun i t ht => by
      rw [ext0_of_mem _ ht]; rfl
    have hu : ∀ j, EqOn (ext0 (fu j)) (x0.u j) (ball (0 : ℂ) D.δr) := fun j t ht => by
      rw [ext0_of_mem _ ht]; rfl
    have hy : ∀ j, EqOn (ext0 (fy j)) (x0.uy j) (ball (0 : ℂ) D.δr) := fun j t ht => by
      rw [ext0_of_mem _ ht]; rfl
    have hmem : D.Adm (toSol D (x0.v, fw, fu, fy)) := adm_congr D ha hw hu hy
    have hsol : D.Solves (toSol D (x0.v, fw, fu, fy)) (toDatY D θ.1) :=
      solves_congr D hs rfl hw hu hy (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) rfl
    exact ⟨⟨(x0.v, fw, fu, fy), hmem⟩, hsol⟩
  choose S hS using hex
  let Sl : YS D →ₗ[ℂ] XS D :=
    { toFun := S
      map_add' := fun θ θ' => by
        refine huniq (θ + θ').1 _ _ (hS _) ?_
        have h := solves_add D (hS θ) (hS θ')
        have e1 : toSol D (S θ + S θ').1 = toSol D ((S θ).1 + (S θ').1) := rfl
        have e2 : toDatY D (θ + θ').1 = toDatY D (θ.1 + θ'.1) := rfl
        rw [e1, e2, toSol_add, toDatY_add]
        exact h
      map_smul' := fun c θ => by
        refine huniq (c • θ).1 _ _ (hS _) ?_
        have h := solves_smul D c (hS θ)
        have e1 : toSol D (c • S θ).1 = toSol D (c • (S θ).1) := rfl
        have e2 : toDatY D (c • θ).1 = toDatY D (c • θ.1) := rfl
        simp only [RingHom.id_apply]
        rw [e1, e2, toSol_smul, toDatY_smul]
        exact h }
  have hcont : Continuous Sl := by
    refine Sl.continuous_of_seq_closed_graph fun u θ x hu hx => ?_
    refine huniq θ.1 x (S θ) ?_ (hS θ)
    have hθ : Tendsto (fun k => (u k).1) atTop (𝓝 θ.1) :=
      (continuous_subtype_val.tendsto θ).comp hu
    have p1 : Tendsto (fun k => (u k).1.1) atTop (𝓝 θ.1.1) := (continuous_fst.tendsto θ.1).comp hθ
    have p2 : Tendsto (fun k => (u k).1.2) atTop (𝓝 θ.1.2) := (continuous_snd.tendsto θ.1).comp hθ
    have p21 : Tendsto (fun k => (u k).1.2.1) atTop (𝓝 θ.1.2.1) :=
      (continuous_fst.tendsto θ.1.2).comp p2
    have p22 : Tendsto (fun k => (u k).1.2.2) atTop (𝓝 θ.1.2.2) :=
      (continuous_snd.tendsto θ.1.2).comp p2
    have p221 : Tendsto (fun k => (u k).1.2.2.1) atTop (𝓝 θ.1.2.2.1) :=
      (continuous_fst.tendsto θ.1.2.2).comp p22
    have t1 : ∀ i j, Tendsto (fun k => (u k).1.1 i j) atTop (𝓝 (θ.1.1 i j)) := fun i j =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p1 i) j
    have t2 : ∀ i j, Tendsto (fun k => (u k).1.2.1 i j) atTop (𝓝 (θ.1.2.1 i j)) := fun i j =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p21 i) j
    have t3 : ∀ i j, Tendsto (fun k => (u k).1.2.2.1 i j) atTop (𝓝 (θ.1.2.2.1 i j)) := fun i j =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p221 i) j
    have t4 : ∀ j, Tendsto (fun k => (u k).1.2.2.2 j) atTop (𝓝 (θ.1.2.2.2 j)) := fun j =>
      ((continuous_apply j).comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hθ
    have hx0 : Tendsto (fun k => (S (u k)).1) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    have xv : Tendsto (fun k => (S (u k)).1.1) atTop (𝓝 x.1.1) :=
      (continuous_fst.tendsto x.1).comp hx0
    have xw : ∀ i, Tendsto (fun k => (S (u k)).1.2.1 i) atTop (𝓝 (x.1.2.1 i)) := fun i =>
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hx0
    have xu : ∀ j, Tendsto (fun k => (S (u k)).1.2.2.1 j) atTop (𝓝 (x.1.2.2.1 j)) := fun j =>
      ((continuous_apply j).comp (continuous_fst.comp
        (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hx0
    have xy : ∀ j, Tendsto (fun k => (S (u k)).1.2.2.2 j) atTop (𝓝 (x.1.2.2.2 j)) := fun j =>
      ((continuous_apply j).comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hx0
    have lin : ∀ (f : BaseModel g n →L[ℂ] ℂ) (d : ℂ),
        Tendsto (fun k => f (S (u k)).1.1 / d) atTop (𝓝 (f x.1.1 / d)) := fun f d =>
      ((f.continuous.tendsto _).comp xv).div_const d
    refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, fun i j t ht => ?_, fun j => ?_⟩
    · have hR : Tendsto (fun k => D.KS i j (S (u k)).1.1 t +
          (ext0 ((S (u k)).1.2.1 j) (D.G i j t) / deriv (D.G i j) t -
            ext0 ((S (u k)).1.2.1 i) t)) atTop
          (𝓝 (D.KS i j x.1.1 t + (ext0 (x.1.2.1 j) (D.G i j t) / deriv (D.G i j) t -
            ext0 (x.1.2.1 i) t))) :=
        (lin (dB b (fun s => D.φ j (D.ψ i t s))) (deriv (D.G i j) t)).add
          (((ext0_tendsto (xw j) _).div_const _).sub (ext0_tendsto (xw i) _))
      exact tendsto_nhds_unique (ext0_tendsto (t1 i j) t)
        (hR.congr fun k => ((hS (u k)).1 i j t ht).symm)
    · have hR : Tendsto (fun k => D.KSx i j (S (u k)).1.1 t +
          (ext0 ((S (u k)).1.2.2.1 j) (D.Xb i j t) / deriv (D.Xb i j) t -
            ext0 ((S (u k)).1.2.1 i) t)) atTop
          (𝓝 (D.KSx i j x.1.1 t + (ext0 (x.1.2.2.1 j) (D.Xb i j t) / deriv (D.Xb i j) t -
            ext0 (x.1.2.1 i) t))) :=
        (lin (dB b (fun s => D.X j (D.ψ i t s))) (deriv (D.Xb i j) t)).add
          (((ext0_tendsto (xu j) _).div_const _).sub (ext0_tendsto (xw i) _))
      exact tendsto_nhds_unique (ext0_tendsto (t2 i j) t)
        (hR.congr fun k => ((hS (u k)).2.1 i j t ht).symm)
    · have hR : Tendsto (fun k => D.KSy i j (S (u k)).1.1 t +
          (ext0 ((S (u k)).1.2.2.2 j) (D.Yb i j t) / deriv (D.Yb i j) t -
            ext0 ((S (u k)).1.2.1 i) t)) atTop
          (𝓝 (D.KSy i j x.1.1 t + (ext0 (x.1.2.2.2 j) (D.Yb i j t) / deriv (D.Yb i j) t -
            ext0 (x.1.2.1 i) t))) :=
        (lin (dB b (fun s => D.Y j (D.ψ i t s))) (deriv (D.Yb i j) t)).add
          (((ext0_tendsto (xy j) _).div_const _).sub (ext0_tendsto (xw i) _))
      exact tendsto_nhds_unique (ext0_tendsto (t3 i j) t)
        (hR.congr fun k => ((hS (u k)).2.2.1 i j t ht).symm)
    · have hR : Tendsto (fun k => D.dτ (S (u k)).1.1 j) atTop (𝓝 (D.dτ x.1.1 j)) :=
        ((dB b (D.τ j)).continuous.tendsto _).comp xv
      exact tendsto_nhds_unique (hR.congr fun k => (hS (u k)).2.2.2 j) (t4 j)
  let T : YS D →L[ℂ] XS D := ⟨Sl, hcont⟩
  refine ⟨‖T‖ + 1, by positivity, fun M z hz h1 h2 h3 h4 => ?_⟩
  have hM0 : 0 ≤ M := by
    by_cases hδ : Nonempty (Fin D.δ)
    · obtain ⟨j⟩ := hδ
      exact (norm_nonneg _).trans (h4 j)
    · haveI := (F.obj b).val.curve.connected
      obtain ⟨c⟩ := (inferInstance : Nonempty (F.obj b).val.curve.C)
      rcases D.hcov (F.realise b c).val (F.realise b c).2 with ⟨i, -⟩ | ⟨j, -⟩
      · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.r := mem_ball_self (by have := D.r_lo; linarith)
        exact (norm_nonneg _).trans (h1 i i 0 ⟨h0, 0, h0, rfl⟩)
      · exact absurd ⟨j⟩ hδ
  let f1 : (i j : Fin D.m) → BoundedContinuousFunction (D.Ov i j) ℂ := fun i j =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : D.Ov i j => z.θ i j t.1)
      ((hz.1 i j).continuousOn.restrict) M (fun t => h1 i j t.1 t.2)
  let f2 : (i : Fin D.m) → (j : Fin D.δ) → BoundedContinuousFunction (D.Ax i j) ℂ := fun i j =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : D.Ax i j => z.θx i j t.1)
      ((hz.2.2.1 i j).1.continuousOn.restrict) M (fun t => h2 i j t.1 t.2)
  let f3 : (i : Fin D.m) → (j : Fin D.δ) → BoundedContinuousFunction (D.Ay i j) ℂ := fun i j =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : D.Ay i j => z.θy i j t.1)
      ((hz.2.2.1 i j).2.continuousOn.restrict) M (fun t => h3 i j t.1 t.2)
  let f : YSp D := (f1, f2, f3, z.s)
  have e1 : ∀ i j, EqOn (ext0 (f1 i j)) (z.θ i j) (D.Ov i j) := fun i j t ht => by
    rw [ext0_of_mem _ ht]; rfl
  have e2 : ∀ i j, EqOn (ext0 (f2 i j)) (z.θx i j) (D.Ax i j) := fun i j t ht => by
    rw [ext0_of_mem _ ht]; rfl
  have e3 : ∀ i j, EqOn (ext0 (f3 i j)) (z.θy i j) (D.Ay i j) := fun i j t ht => by
    rw [ext0_of_mem _ ht]; rfl
  have hfY : f ∈ YS D := datOk_congr D (z' := toDatY D f) hz e1 e2 e3
  have hfn : ‖f‖ ≤ M := by
    refine (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩)
    · refine (pi_norm_le_iff_of_nonneg hM0).2 fun i =>
        (pi_norm_le_iff_of_nonneg hM0).2 fun j => ?_
      exact (BoundedContinuousFunction.norm_le hM0).2 fun t => h1 i j t.1 t.2
    · refine (pi_norm_le_iff_of_nonneg hM0).2 fun i =>
        (pi_norm_le_iff_of_nonneg hM0).2 fun j => ?_
      exact (BoundedContinuousFunction.norm_le hM0).2 fun t => h2 i j t.1 t.2
    · refine (pi_norm_le_iff_of_nonneg hM0).2 fun i =>
        (pi_norm_le_iff_of_nonneg hM0).2 fun j => ?_
      exact (BoundedContinuousFunction.norm_le hM0).2 fun t => h3 i j t.1 t.2
    · exact (pi_norm_le_iff_of_nonneg hM0).2 h4
  set x : XS D := T ⟨f, hfY⟩ with hx
  have hxn : ‖x.1‖ ≤ (‖T‖ + 1) * M := by
    have a1 : ‖x‖ ≤ ‖T‖ * ‖(⟨f, hfY⟩ : YS D)‖ := T.le_opNorm _
    have a2 : ‖(⟨f, hfY⟩ : YS D)‖ ≤ M := hfn
    exact a1.trans ((mul_le_mul_of_nonneg_left a2 (norm_nonneg T)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM0))
  have hrel : D.Solves (toSol D x.1) (toDatY D f) := hS ⟨f, hfY⟩
  have hsol : D.Solves (toSol D x.1) z :=
    solves_congr D hrel rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i j => (e1 i j).symm) (fun i j => (e2 i j).symm) (fun i j => (e3 i j).symm) rfl
  have nv : ‖x.1.1‖ ≤ (‖T‖ + 1) * M := (norm_fst_le x.1).trans hxn
  have nw : ∀ i, ‖x.1.2.1 i‖ ≤ (‖T‖ + 1) * M := fun i =>
    (norm_le_pi_norm x.1.2.1 i).trans ((norm_fst_le x.1.2).trans ((norm_snd_le x.1).trans hxn))
  have nu : ∀ j, ‖x.1.2.2.1 j‖ ≤ (‖T‖ + 1) * M := fun j =>
    (norm_le_pi_norm x.1.2.2.1 j).trans ((norm_fst_le x.1.2.2).trans
      ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans hxn)))
  have ny : ∀ j, ‖x.1.2.2.2 j‖ ≤ (‖T‖ + 1) * M := fun j =>
    (norm_le_pi_norm x.1.2.2.2 j).trans ((norm_snd_le x.1.2.2).trans
      ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans hxn)))
  refine ⟨toSol D x.1, x.2, nv, fun i t ht => ?_, fun j t ht => ⟨?_, ?_⟩, hsol⟩
  · show ‖ext0 (x.1.2.1 i) t‖ ≤ _
    rw [ext0_of_mem _ ht]
    exact ((x.1.2.1 i).norm_coe_le_norm _).trans (nw i)
  · show ‖ext0 (x.1.2.2.1 j) t‖ ≤ _
    rw [ext0_of_mem _ ht]
    exact ((x.1.2.2.1 j).norm_coe_le_norm _).trans (nu j)
  · show ‖ext0 (x.1.2.2.2 j) t‖ ≤ _
    rw [ext0_of_mem _ ht]
    exact ((x.1.2.2.2 j).norm_coe_le_norm _).trans (ny j)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.NodalLinear

end
