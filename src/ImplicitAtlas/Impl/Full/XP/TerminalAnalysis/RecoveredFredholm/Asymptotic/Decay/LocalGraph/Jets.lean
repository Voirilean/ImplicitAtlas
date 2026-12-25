import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Model

/-!
# C.11.2: uniform finite jets of the conjugated graph model

The family `j t` of `GraphDiscModel` is jointly smooth on a neighbourhood of
`ℝ × closedBall 0 1` and has period one in `t`; the reference disc `u` is affine.
Hence every finite collection of derivatives has one bound, uniform in `t`.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- Translating the argument translates every iterated derivative. -/
private lemma jets_iteratedFDeriv_translate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a : E) (n : ℕ) :
    ∀ x, iteratedFDeriv ℝ n (fun y => f (a + y)) x = iteratedFDeriv ℝ n f (a + x) := by
  induction n with
  | zero =>
    intro x
    ext m
    simp
  | succ n ih =>
    intro x
    ext m
    have h : iteratedFDeriv ℝ n (fun y => f (a + y)) =
        fun y => iteratedFDeriv ℝ n f (a + y) := funext ih
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, h,
      fderiv_comp_add_left]

/-- The closed unit square is compact. -/
private lemma jets_localSquare_compact : IsCompact localSquare := by
  have h : localSquare = (fun p : ℝ × ℝ => (!₂[p.1, p.2] : PlaneCoord)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨(x 0, x 1), ⟨h0, h1⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, h1⟩
  rw [h]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  refine (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Uniform bounds, over all times, for the derivatives of one order. -/
private lemma jets_order {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (G : GraphDiscModel K R) (m : ℕ) : ∃ B : ℝ,
      (∀ t : ℝ, ∀ z ∈ Metric.ball (0 : BallModel G.n) 1,
        ‖iteratedFDeriv ℝ m (G.j t) z‖ ≤ B) ∧
      ∀ x ∈ localSquare, ‖iteratedFDeriv ℝ m G.u x‖ ≤ B := by
  set F : ℝ × BallModel G.n → BallModel G.n →L[ℝ] BallModel G.n :=
    fun q => G.j q.1 q.2 with hFdef
  set S : Set (ℝ × BallModel G.n) := {q | ‖q.2‖ < (3/2 : ℝ)} with hSdef
  have hS : IsOpen S := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hF : ContDiffOn ℝ ∞ F S := G.j_smooth
  have hcont : ContinuousOn (fun q => iteratedFDeriv ℝ m F q) S := by
    have h := hF.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
      hS.uniqueDiffOn
    exact h.congr (fun q hq => (iteratedFDerivWithin_of_isOpen m hS hq).symm)
  set Q : Set (ℝ × BallModel G.n) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : BallModel G.n) 1 with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQS : Q ⊆ S := by
    intro q hq
    have h1 : ‖q.2‖ ≤ 1 := by simpa using hq.2
    exact lt_of_le_of_lt h1 (by norm_num)
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (hcont.mono hQS)
  have hu : ContDiff ℝ ∞ G.u := by
    have h : G.u = fun q => G.L (q - localCentre, 0, 0) := funext G.u_eq
    rw [h]
    exact G.L.contDiff.comp ((contDiff_id.sub contDiff_const).prod contDiff_const)
  have hucont : Continuous (fun x => iteratedFDeriv ℝ m G.u x) :=
    hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨D, hD⟩ := jets_localSquare_compact.exists_bound_of_continuousOn hucont.continuousOn
  refine ⟨max C D, fun t z hz => ?_, fun x hx => le_trans (hD x hx) (le_max_right _ _)⟩
  have hper : Function.Periodic G.j 1 := fun t => funext (G.j_periodic t)
  obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ one_pos t
  have hz1 : ‖z‖ < 1 := by simpa using hz
  set a : ℝ × BallModel G.n := (s, 0) with hadef
  set g := ContinuousLinearMap.inr ℝ ℝ (BallModel G.n) with hgdef
  have hcomp : G.j t = (fun p => F (a + p)) ∘ g := by
    rw [hst]
    funext w
    simp [F, a, g]
  have hFs : ContDiffOn ℝ ∞ (fun p => F (a + p)) S := by
    refine hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun p hp => ?_)
    simpa [S, a] using hp
  have hT : IsOpen (g ⁻¹' S) := hS.preimage g.continuous
  have hzT : z ∈ g ⁻¹' S := by
    show ‖(g z).2‖ < (3/2 : ℝ)
    have : (g z).2 = z := rfl
    rw [this]
    exact lt_trans hz1 (by norm_num)
  have key := g.iteratedFDerivWithin_comp_right (f := fun p => F (a + p)) hFs
    hS.uniqueDiffOn hT.uniqueDiffOn (x := z) hzT (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hT hzT,
    iteratedFDerivWithin_of_isOpen m hS (show g z ∈ S from hzT),
    jets_iteratedFDeriv_translate] at key
  rw [hcomp, key]
  have hg : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
    simp [g, Prod.norm_def]
  have hmem : a + g z ∈ Q := by
    have h : a + g z = (s, z) := by simp [a, g]
    rw [h]
    refine ⟨⟨hs.1, hs.2.le⟩, ?_⟩
    simpa using hz1.le
  have hbound := hC _ hmem
  refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  refine le_trans ?_ (le_max_left C D)
  have hprod : ∏ _i : Fin m, ‖g‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hg)
  calc ‖iteratedFDeriv ℝ m F (a + g z)‖ * ∏ _i : Fin m, ‖g‖
      ≤ ‖iteratedFDeriv ℝ m F (a + g z)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hbound

/-- C.11.2: one positive constant bounds all derivatives of order at most `l` of the
complex structures `j t`, uniformly in `t`, and of the reference disc. -/
theorem uniformGraphJets {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (G : GraphDiscModel K R) (l : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, LocalDiscBounds (G.j t) G.u l B := by
  choose B hj hu using jets_order G
  have hle : ∀ m ≤ l, B m ≤ 1 + ∑ i ∈ Finset.range (l + 1), |B i| := by
    intro m hm
    have h := Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg (B i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    have := le_abs_self (B m)
    linarith
  refine ⟨1 + ∑ i ∈ Finset.range (l + 1), |B i|, ?_, fun t m hm => ⟨?_, ?_⟩⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (l + 1), |B i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  · exact fun z hz => le_trans (hj m t z hz) (hle m hm)
  · exact fun x hx => le_trans (hu m x hx) (hle m hm)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
