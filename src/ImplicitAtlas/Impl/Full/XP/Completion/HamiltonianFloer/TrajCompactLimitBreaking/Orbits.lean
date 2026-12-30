import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Fit

/-! Half-line limits give candidate loops. Only the outer ends use previously capped orbits. -/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}

variable {A : DM.CurveCharts}

def Outside {k : ℕ} (j : Fin (k+1)) (l : Filter ℝ) (γ : AN.AngleCircle → X)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) : Prop :=
  (j = 0 ∧ l = atBot ∧ γ = γm.angleLoop) ∨
  (j = Fin.last k ∧ l = atTop ∧ γ = γp.angleLoop)

theorem cast_loop {v w : Fin (n+1)} (e : v = w) (γ : σ.Orbit v) :
    (cast (congrArg σ.Orbit e) γ).angleLoop = γ.angleLoop := by
  subst w
  rfl

theorem outer_piece {k l : ℕ} (P : Fin k → Fin l) (s : Fin k → ℝ) (R : ℝ)
    (a : FloerTrajectory σ γm γp l) {j : Fin (k+1)} {L : Filter ℝ}
    {γ : AN.AngleCircle → X} (h : Outside j L γ γm γp) (t : AN.AngleCircle) :
    ∃ p : Fin l, (∀ᶠ u in L, Deep P s j R p u) ∧
      Tendsto (fun u => mainVal a p (t,u)) L (𝓝 (γ t)) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · let p : Fin l := ⟨0, by have := a.tree.one_le; omega⟩
    refine ⟨p, ?_, ?_⟩
    · refine (Eventually.of_forall (fun _ i hi => (Nat.not_lt_zero i.val hi).elim)).and ?_
      apply eventually_all.mpr
      intro i
      filter_upwards [eventually_lt_atBot (s i - R)] with u hu _
      exact ⟨Nat.zero_le _, fun _ => by linarith⟩
    · have he := (cast_loop (σ := σ) a.line.first (a.building.orbit 0)).symm.trans
        (congrArg AN.FloerCappedOrbit.angleLoop a.building.orbit_first)
      rw [← he]
      exact loop_at (a.building.asymptotic_neg p) t
  · let p : Fin l := ⟨l-1, by have := a.tree.one_le; omega⟩
    refine ⟨p, ?_, ?_⟩
    · have h1 : ∀ᶠ u in atTop, ∀ i : Fin k, i.val < k →
          P i ≤ p ∧ (P i = p → R < u - s i) := by
        apply eventually_all.mpr
        intro i
        filter_upwards [eventually_gt_atTop (s i + R)] with u hu _
        exact ⟨show (P i).val ≤ l-1 by omega, fun _ => by linarith⟩
      exact h1.and (Eventually.of_forall fun _ i hi => (not_le_of_gt i.isLt hi).elim)
    · have he := (cast_loop (σ := σ) a.line.last (a.building.orbit (Fin.last l))).symm.trans
        (congrArg AN.FloerCappedOrbit.angleLoop a.building.orbit_last)
      have hp : p.succ = Fin.last l := Fin.ext (by
        change l - 1 + 1 = l; have := a.tree.one_le; omega)
      rw [← he, ← hp]
      exact loop_at (a.building.asymptotic_pos p) t

theorem fits_outer (I : FloerInteriorLimit S Dom ML)
    {j : Fin (Dom.k+1)} {L : Filter ℝ} [L.NeBot] {γ : AN.AngleCircle → X}
    (h : Outside j L γ γm γp)
    {a : X} {t : AN.AngleCircle} (ha : Fits I j t a) : a = γ t := by
  refine rho_eq D fun ε he => ?_
  obtain ⟨R,hr⟩ := ha id tendsto_id (fun _ => t) tendsto_const_nhds _ (half_pos he)
  obtain ⟨m,hm⟩ := hr.exists
  obtain ⟨p, hp, ht⟩ := outer_piece (Dom.pieceIdx (timeIdx I m)) (Dom.sShift (timeIdx I m))
    R (S.rep (I.seq m)).1.2 h t
  exact (dist_limit_left D tendsto_const_nhds ht
    (hp.mono fun s hs => (rho_symm D _ _).trans_lt (hm p s hs))).trans (half_lt_self he).le

theorem end_orbits (I : FloerInteriorLimit S Dom ML) (loc : FloerLocalFacts σ) (i : Fin Dom.k) :
    (∃ γ : UncappedOrbit σ (ML.line.vertex i.castSucc),
      AN.TendstoLoopUniformly (limitVal I i) γ.angleLoop atBot) ∧
    (∃ γ : UncappedOrbit σ (ML.line.vertex i.succ),
      AN.TendstoLoopUniformly (limitVal I i) γ.angleLoop atTop) := by
  have hf := I.finite_energy i
  have he := main_equation _ _ I.map I.map_smooth I.equation i
  constructor
  · obtain ⟨δ,W,_,_,_,_,_,hn⟩ := loc.breakingNeck (ML.line.vertex i.castSucc)
    refine hn 0 _ _ (rescaledPath _ _) (ML.line.leftLimit i) (he _) ?_
    exact lt_of_le_of_lt (lintegral_mono_set
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))) hf
  · obtain ⟨δ,W,_,_,_,_,hp,_⟩ := loc.breakingNeck (ML.line.vertex i.succ)
    refine hp 0 _ _ (rescaledPath _ _) (ML.line.rightLimit i) (he _) ?_
    exact lt_of_le_of_lt (lintegral_mono_set
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))) hf

theorem each_end (dm : Genus0DMData D.curves A)
    (nc : S.NoConcentration) (loc : FloerLocalFacts σ) (I : FloerInteriorLimit S Dom ML)
    (j : Fin (Dom.k+1)) :
    letI := D.curves.points 0 (2+S.r)
    ∃ γ : UncappedOrbit σ (ML.line.vertex j), ∀ t : AN.AngleCircle,
      Fits I j t (γ.angleLoop t) ∧
      ((γ.angleLoop t,t,AN.FloerSimplex.vertex (ML.line.vertex j)), atMark Dom j) ∈
        closure (rawLim I) := by
  letI := D.curves.points 0 (2+S.r)
  by_cases h : j.val < Dom.k
  · let i := (⟨j.val,h⟩ : Fin Dom.k)
    have hj : j = i.castSucc := Fin.ext rfl
    rw [hj]
    obtain ⟨γ,hγ⟩ := (end_orbits I loc i).1
    have e : Along i i.castSucc atBot := Or.inl ⟨rfl,rfl⟩
    exact ⟨γ, fun t => ⟨fits_along dm nc loc I e t _ (loop_at hγ t),
      atMark_closure dm I e t _ (loop_at hγ t)⟩⟩
  · let i : Fin Dom.k := ⟨Dom.k-1, by have := Dom.tree.one_le; omega⟩
    have hj : j = i.succ := Fin.ext (by
      change j.val = Dom.k-1+1; have := Dom.tree.one_le; omega)
    rw [hj]
    obtain ⟨γ,hγ⟩ := (end_orbits I loc i).2
    have e : Along i i.succ atTop := Or.inr ⟨rfl,rfl⟩
    exact ⟨γ, fun t => ⟨fits_along dm nc loc I e t _ (loop_at hγ t),
      atMark_closure dm I e t _ (loop_at hγ t)⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

