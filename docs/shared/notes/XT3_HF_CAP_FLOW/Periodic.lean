import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Suspension
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Uniqueness

/-!
# Periodic orbits and contractible fixed points

Pardon Def. 10.1.2 (arXiv:1309.2370v6, p. 101): establishes the correspondence between
`Periodic H x` and `flowLoop F`, and proves
`y ∈ fixedSet F ∧ Joined x y ↔ ∃! p : Periodic H x, p.val.loop (turn 0) = y`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

theorem equivIco_zero :
    (AddCircle.equivIco (1 : ℝ) 0 (0 : AN.FloerTime)).val = 0 := by
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
  have h := (AddCircle.equivIco (1 : ℝ) 0).apply_symm_apply ⟨0, h0mem⟩
  exact congrArg Subtype.val h

omit [FiniteDimensional ℝ E] in
theorem flowLoop_turn_zero {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (F : Flow H) (y : X) :
    flowLoop F y (turn 0) = y := by
  unfold flowLoop
  rw [turn.symm_apply_apply, equivIco_zero, F.initial]

theorem periodic_eq_on_Icc (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    (F : Flow H) (x : X) (p : Periodic H x) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      p.val.loop (turn (t : AN.FloerTime)) = F.evolution t (p.val.loop (turn 0)) := by
  have h0 : p.val.loop (turn ((0 : ℝ) : AN.FloerTime)) = F.evolution 0 (p.val.loop (turn 0)) := by
    rw [F.initial]
    rfl
  exact floerSolution_eq_on_Icc M H zero_le_one (fun t _ => p.property t)
    (F.solves (p.val.loop (turn 0))) h0

/-- Every periodic orbit `p : Periodic H x` coincides with `flowLoop F (p.val.loop (turn 0))`. -/
theorem periodic_eq_flowLoop (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    (F : Flow H) (x : X) (p : Periodic H x) :
    p.val.loop = flowLoop F (p.val.loop (turn 0)) := by
  funext z
  set r := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).val
  have hr_ico : r ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr_ico.1, by linarith [hr_ico.2]⟩
  have hrc : (r : AN.FloerTime) = turn.symm z :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (turn.symm z)
  have hz : turn (r : AN.FloerTime) = z := by
    rw [hrc, turn.apply_symm_apply]
  have heq := periodic_eq_on_Icc M H F x p r hr_icc
  rw [hz] at heq
  exact heq

omit [TopologicalSpace X] in
theorem periodic_add_int_of_step {Φ : ℝ → X → X} {y : X}
    (hstep : ∀ s : ℝ, Φ (s + 1) y = Φ s y) (n : ℤ) :
    ∀ s : ℝ, Φ (s + (n : ℝ)) y = Φ s y := by
  refine Int.induction_on (p := fun n : ℤ => ∀ s : ℝ, Φ (s + (n : ℝ)) y = Φ s y) n ?_ ?_ ?_
  · intro s
    simp
  · intro i ih s
    simp only [Int.cast_natCast] at ih
    push_cast
    rw [show s + ((i : ℝ) + 1) = (s + (i : ℝ)) + 1 by ring, hstep, ih s]
  · intro i ih s
    push_cast
    have h1 := hstep (s + (-(i : ℝ) - 1))
    rw [show s + (-(i : ℝ) - 1) + 1 = s + -(i : ℝ) by ring] at h1
    rw [← h1]
    simpa [Int.cast_neg, Int.cast_natCast] using ih s

theorem eq_add_int_of_addCircle_eq {s r : ℝ}
    (h : (r : AN.FloerTime) = (s : AN.FloerTime)) :
    ∃ n : ℤ, s = r + (n : ℝ) := by
  have hsub : ((s - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.mk_sub, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨n, hn⟩ := hsub
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hn
  linarith

/-- Characterization of contractible time-one fixed points in the path component of `x` as
starting points of unique periodic orbits `Periodic H x`. -/
theorem fixedSet_joined_iff_existsUnique_periodic (M : GW.ClosedSymplectic E X)
    (H : Hamiltonian M) (F : Flow H) (x y : X) :
    y ∈ fixedSet F ∧ Joined x y ↔ ∃! p : Periodic H x, p.val.loop (turn 0) = y := by
  letI := M.symp.manifold
  constructor
  · rintro ⟨⟨hfix, hcap⟩, hjoined⟩
    obtain ⟨Φ, hΦ0, hΦsmooth, hΦsolves, hΦper⟩ := exists_global_hamiltonian_flow M H
    have hagree : ∀ t ∈ Icc (0 : ℝ) 1, F.evolution t y = Φ t y :=
      floerSolution_eq_on_Icc M H zero_le_one (F.solves y) (fun t _ => hΦsolves y t)
        ((F.initial y).trans (hΦ0 y).symm)
    have hΦfix : Φ 1 y = y := by
      rw [← hagree 1 ⟨zero_le_one, le_rfl⟩]
      exact hfix
    have hΦint := periodic_add_int_of_step (hΦper y hΦfix)
    have hloop_eq : (fun s : ℝ => flowLoop F y (turn (s : AN.FloerTime))) = fun s : ℝ => Φ s y := by
      funext s
      set r := (AddCircle.equivIco (1 : ℝ) 0 (s : AN.FloerTime)).val
      have hr_ico : r ∈ Ico (0 : ℝ) (0 + 1) :=
        (AddCircle.equivIco (1 : ℝ) 0 (s : AN.FloerTime)).property
      have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr_ico.1, by linarith [hr_ico.2]⟩
      have hrc : (r : AN.FloerTime) = (s : AN.FloerTime) :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (s : AN.FloerTime)
      obtain ⟨n, hn⟩ := eq_add_int_of_addCircle_eq hrc
      change F.evolution (AddCircle.equivIco (1 : ℝ) 0 (turn.symm (turn (s : AN.FloerTime)))).val y =
        Φ s y
      rw [turn.symm_apply_apply]
      change F.evolution r y = Φ s y
      rw [hagree r hr_icc, hn, hΦint n r]
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun s : ℝ => flowLoop F y (turn (s : AN.FloerTime))) := by
      rw [hloop_eq]
      exact hΦsmooth.comp (contMDiff_id.prod_mk contMDiff_const)
    have hode : orbitODE H (flowLoop F y) := by
      intro t
      rw [hloop_eq]
      exact hΦsolves y t
    obtain ⟨u, hu⟩ := hcap
    let l : NullLoop M x :=
      { loop := flowLoop F y
        smooth := hsmooth
        bounds := ⟨⟨u, hu⟩⟩
        component := by rwa [flowLoop_turn_zero] }
    refine ⟨⟨l, hode⟩, flowLoop_turn_zero F y, ?_⟩
    intro q hq
    apply Subtype.ext
    have hloop : q.val.loop = l.loop := by
      have h1 := periodic_eq_flowLoop M H F x q
      rw [hq] at h1
      exact h1
    cases qval : q.val with
    | mk qloop qsmooth qbounds qcomp =>
      dsimp only [l] at hloop ⊢
      rw [qval] at hloop
      dsimp only at hloop
      subst hloop
      rfl
  · rintro ⟨p, hp0, _⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 := periodic_eq_on_Icc M H F x p 1 ⟨zero_le_one, le_rfl⟩
      rw [hp0] at h1
      have hper : ((1 : ℝ) : AN.FloerTime) = 0 := AddCircle.coe_period (1 : ℝ)
      rw [hper, hp0] at h1
      exact h1.symm
    · obtain ⟨⟨u, hu⟩⟩ := p.val.bounds
      refine ⟨u, fun z => ?_⟩
      have hloop := periodic_eq_flowLoop M H F x p
      rw [hp0] at hloop
      rw [hu z, hloop]
    · rw [← hp0]
      exact p.val.component

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
end
