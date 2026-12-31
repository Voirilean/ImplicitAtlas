import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar

/-!
# Hamiltonian and `coordSum` Asymptotic Limits at Cylinder Ends

Proves that along either end `s → ±∞` of a Floer trajectory piece `i`, the loop-averaged
Hamiltonian `(1 / 2π) ∫_0^{2π} H(ℓ_i(s), u_i(t, s), t / 2π) dt` converges to the asymptotic
orbit Hamiltonian integral `hamOrbitInt`, and `coordSum (ℓ_i(s))` converges to the vertex value.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit

def hamOrbitInt {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) (γ : σ.Orbit v) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
    σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop (t : AN.AngleCircle))
      ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)

theorem tendsto_ham_along_end
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    {v : Fin (n + 1)} (γ : σ.Orbit v) {l : Filter ℝ}
    (hline : Tendsto (a.line.line i) l (𝓝 (AN.FloerSimplex.vertex v)))
    (hloop : AN.TendstoLoopUniformly (a.tree.mainCylinderMap a.building.map i) γ.angleLoop l)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l,
      |(1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) -
        hamOrbitInt σ v γ| ≤ ε := by
  haveI : CompactSpace X := M.compact
  haveI : T2Space X := M.hausdorff
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  obtain ⟨F, _, hF, hFeq, _, _⟩ := exists_hamiltonian_rep_and_bound (M := M) σ
  have hFcont : ContinuousOn F (AN.floerSimplex n ×ˢ Set.univ) := hF.continuousOn
  have hK : IsCompact ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  let pv : Fin n → ℝ := (AN.FloerSimplex.vertex v).val
  have htube : ∀ᶠ s in l, ∀ (x : X) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
      |F ((a.line.line i s).val, x, τ) - F (pv, x, τ)| < ε / 2 := by
    let U : Set (AN.FloerSimplex n × (X × ℝ)) :=
      {q | |F (q.1.val, q.2.1, q.2.2) - F (pv, q.2.1, q.2.2)| < ε / 2}
    have hcont_sub : Continuous (fun q : AN.FloerSimplex n × (X × ℝ) =>
        |F (q.1.val, q.2.1, q.2.2) - F (pv, q.2.1, q.2.2)|) := by
      have h1 : Continuous (fun q : AN.FloerSimplex n × (X × ℝ) => F (q.1.val, q.2.1, q.2.2)) :=
        hFcont.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prod_mk continuous_snd)
          fun q => ⟨q.1.property, trivial⟩
      have h2 : Continuous (fun q : AN.FloerSimplex n × (X × ℝ) => F (pv, q.2.1, q.2.2)) :=
        hFcont.comp_continuous (continuous_const.prod_mk continuous_snd)
          fun _ => ⟨(AN.FloerSimplex.vertex v).property, trivial⟩
      exact (h1.sub h2).abs
    have hUopen : IsOpen U := isOpen_lt hcont_sub continuous_const
    have hslice : {AN.FloerSimplex.vertex v} ×ˢ ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) ⊆ U := by
      rintro ⟨p, x, τ⟩ ⟨hp, _⟩
      simp only [Set.mem_singleton_iff] at hp
      subst hp; simp [U, pv, hε]
    obtain ⟨V, Wt, hVopen, _, hvV, hKW, hsub⟩ := generalized_tube_lemma isCompact_singleton hK hUopen hslice
    filter_upwards [hline.eventually (hVopen.mem_nhds (hvV rfl))] with s hs x τ hτ
    exact hsub (show (a.line.line i s, (x, τ)) ∈ V ×ˢ Wt from ⟨hs, hKW ⟨trivial, hτ⟩⟩)
  have hloop_ev : ∀ᶠ s in l, ∀ t : AN.AngleCircle,
      |σ.hamiltonian (AN.FloerSimplex.vertex v) (a.tree.mainCylinderMap a.building.map i (t, s))
          (AN.unitCircleToAngle.symm t) -
       σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop t) (AN.unitCircleToAngle.symm t)| < ε / 2 := by
    let W : Set (X × AN.AngleCircle) :=
      {q | |σ.hamiltonian (AN.FloerSimplex.vertex v) q.1 (AN.unitCircleToAngle.symm q.2) -
            σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop q.2) (AN.unitCircleToAngle.symm q.2)| < ε / 2}
    have hHcont : Continuous (fun q : X × AN.FloerTime =>
        σ.hamiltonian (AN.FloerSimplex.vertex v) q.1 q.2) := by
      have hqm : Topology.IsQuotientMap (Prod.map (id : X → X) (fun τ : ℝ => (τ : AN.FloerTime))) :=
        (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
          (continuous_id.prodMap QuotientAddGroup.continuous_mk)
          (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)
      refine hqm.continuous_iff.mpr ?_
      have heq : (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime)) =
          fun p => F (pv, p.1, p.2) := funext fun p => (hFeq _ p.1 p.2).symm
      change Continuous (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime))
      rw [heq]
      exact hFcont.comp_continuous (continuous_const.prod_mk continuous_id)
        fun _ => ⟨(AN.FloerSimplex.vertex v).property, trivial⟩
    have hγc : Continuous γ.angleLoop := orbit_angleLoop_continuous γ
    have hWopen : IsOpen W := isOpen_lt
      (((hHcont.comp (continuous_fst.prod_mk (continuous_unitCircleToAngle_symm.comp continuous_snd))).sub
        (hHcont.comp ((hγc.comp continuous_snd).prod_mk
          (continuous_unitCircleToAngle_symm.comp continuous_snd)))).abs) continuous_const
    exact hloop W hWopen (fun t => by simp [W, hε])
  filter_upwards [htube, hloop_ev] with s hs1 hs2
  have hc1 : Continuous (fun t : ℝ =>
      σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
    have heq : (fun t : ℝ =>
        σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) =
        fun t => F ((a.line.line i s).val, mainCylR a i (t, s), t / (2 * Real.pi)) :=
      funext fun t => (hFeq _ _ _).symm
    rw [heq]
    exact hFcont.comp_continuous (continuous_const.prod_mk
      (((mainCylR_smooth a i).continuous.comp (continuous_id.prod_mk continuous_const)).prod_mk
        (continuous_id.div_const _))) fun _ => ⟨(a.line.line i s).property, trivial⟩
  have hc2 : Continuous (fun t : ℝ =>
      σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop (t : AN.AngleCircle))
        ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
    have heq : (fun t : ℝ =>
        σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop (t : AN.AngleCircle))
          ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) =
        fun t : ℝ => F (pv, γ.angleLoop (t : AN.AngleCircle), t / (2 * Real.pi)) :=
      funext fun t => (hFeq _ _ _).symm
    rw [heq]
    exact hFcont.comp_continuous (continuous_const.prod_mk
      ((orbit_angleLoop_smooth γ).continuous.prod_mk (continuous_id.div_const _)))
      fun _ => ⟨(AN.FloerSimplex.vertex v).property, trivial⟩
  unfold hamOrbitInt
  rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc (1 / (2 * Real.pi)) * |∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop (t : AN.AngleCircle))
             ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))|
      ≤ (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          |σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop (t : AN.AngleCircle))
             ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)| := by
        gcongr; exact intervalIntegral.abs_integral_le_integral_abs (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ _t in (0 : ℝ)..(2 * Real.pi), ε := by
        gcongr
        refine intervalIntegral.integral_mono_on (by positivity)
          ((hc1.sub hc2).abs.intervalIntegrable _ _) intervalIntegrable_const fun t ht => ?_
        have hτ : t / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ht.1 (by positivity), (div_le_one (by positivity)).mpr ht.2⟩
        have ha := hs1 (mainCylR a i (t, s)) (t / (2 * Real.pi)) hτ
        rw [hFeq, hFeq] at ha
        have hb := hs2 (t : AN.AngleCircle)
        rw [unitCircleToAngle_symm_mk] at hb
        dsimp only [mainCylR] at ha ⊢
        have htri := abs_sub_le
          (σ.hamiltonian (a.line.line i s) (a.tree.mainCylinderMap a.building.map i ((t : AN.AngleCircle), s))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (σ.hamiltonian (AN.FloerSimplex.vertex v) (a.tree.mainCylinderMap a.building.map i ((t : AN.AngleCircle), s))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (σ.hamiltonian (AN.FloerSimplex.vertex v) (γ.angleLoop (t : AN.AngleCircle))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
        linarith
    _ = ε := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [Real.pi_ne_zero]

theorem tendsto_coordSum_along_end {n k : ℕ} (p : AN.FloerMorsePath n k) (i : Fin k)
    {v : Fin (n + 1)} {l : Filter ℝ}
    (hline : Tendsto (p.line i) l (𝓝 (AN.FloerSimplex.vertex v))) :
    Tendsto (fun s => coordSum (p.line i s)) l (𝓝 (coordSum (AN.FloerSimplex.vertex v))) := by
  have hcont : Continuous (fun q : AN.FloerSimplex n => coordSum q) :=
    continuous_finset_sum _ fun j _ => (continuous_apply j).comp continuous_subtype_val
  exact (hcont.tendsto _).comp hline

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit
end
