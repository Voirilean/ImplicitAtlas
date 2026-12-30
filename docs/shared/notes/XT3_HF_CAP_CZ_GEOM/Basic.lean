import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.Symplectomorphism
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.UnitaryFrame
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.SymplecticDeform
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.ChernWinding

/-!
# Geometric Conley–Zehnder grading and Chern recapping formula

Pardon, arXiv:1309.2370v6, Definition 10.2.3(ii) (p. 103) & §10.5 (p. 106).
Proves `ImplicitAtlas.Full.HF.CappedGeometrySplit.CZGeomStep`: on any closed symplectic manifold
`M`, under `ContinuationAll`, `SphereTriangleAll`, `FlowAll`, and `CZLinearAll`, every capped
periodic orbit `p : P_H D H x` of a regular Hamiltonian flow `(H, F)` has a unique
Conley–Zehnder index `conleyZehnder D F p k`, and recapping `Recaps D a p.val q.val` shifts the
Conley–Zehnder index by `j - i = 2 c₁(a)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.CappedGeometrySplit
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom

section Assembly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Along a periodic orbit `l` of `H`, the boundary of any cap `u : Cap l.loop` follows the
Hamiltonian evolution `F.evolution t` for all `t ∈ [0, 1]`, and the starting point is fixed by
`timeOne F`. -/
private theorem cap_boundary_eq_evolution (hFlow : FlowAll) (M : GW.ClosedSymplectic E X)
    {H : Hamiltonian M} (F : Flow H) {x : X} (l : NullLoop M x) (hl : orbitODE H l.loop)
    (u : Cap l.loop) :
    let a := boundaryPoint (turn 0)
    (timeOne F (u.val a) = u.val a) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u.val (boundaryPoint (turn (t : AN.FloerTime))) = F.evolution t (u.val a) := by
  have hflowM := (hFlow E X M H).2.2 F x
  set p₀ : Periodic H x := ⟨l, hl⟩
  set y₀ : X := l.loop (turn 0)
  have hloop : l.loop = flowLoop F y₀ := hflowM.1 p₀
  have huniq : ∃! q : Periodic H x, q.val.loop (turn 0) = y₀ := by
    refine ⟨p₀, rfl, fun q hq => ?_⟩
    have hq_loop : q.val.loop = l.loop := by
      rw [hflowM.1 q, hq, ← hloop]
    rcases q with ⟨⟨ql, qsm, qbd, qcp⟩, qode⟩
    dsimp only at hq_loop
    subst hq_loop
    rfl
  have hfix : y₀ ∈ fixedSet F := ((hflowM.2 y₀).mpr huniq).1
  have htime1 : timeOne F y₀ = y₀ := hfix.1
  have hua : u.val (boundaryPoint (turn 0)) = y₀ := u.property (turn 0)
  refine ⟨by rw [hua, htime1], fun t ht => ?_⟩
  rw [u.property (turn (t : AN.FloerTime)), hua]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have h10 : ((1 : ℝ) : AN.FloerTime) = ((0 : ℝ) : AN.FloerTime) := by simp [AN.FloerTime]
    rw [h10]
    exact htime1.symm
  · rw [hloop]
    unfold flowLoop
    rw [Homeomorph.symm_apply_apply]
    have hico : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using ⟨ht.1, hlt⟩
    have heq : (AddCircle.equivIco (1 : ℝ) 0 (t : AN.FloerTime)).val = t := by
      have h := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) (x := t) hico
      exact congrArg Subtype.val h
    rw [heq]

/-- Continuity of `frameInv J (W (g p)) (v p)` whenever `W` is a continuous `J`-frame and `v` is
a `VAt`-continuous vector field along `g`. -/
private theorem continuousAt_frameInv_apply (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    {P : Type} [TopologicalSpace P] {n : ℕ} {g : P → X}
    (W : ∀ p : P, J.Frame n (g p)) (v : P → E) (p₀ : P)
    (hW : letI := M.symp.manifold; ∀ a, VAt g (fun p => J.frameEval (W p) a) p₀)
    (hv : letI := M.symp.manifold; VAt g v p₀) :
    ContinuousAt (fun p => frameInv J (W p) (v p)) p₀ := by
  letI := M.symp.manifold
  set c := g p₀
  have hgc : ContinuousAt g p₀ := hv.continuousAt
  have hdom : ∀ᶠ p in 𝓝 p₀, g p ∈ Dom E c :=
    hgc.eventually ((dom_open c).mem_nhds (mem_dom c))
  let B : E ≃ₗ[ℝ] (Fin n → ℂ) := (toReal J (W p₀)).symm
  let N : P → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := fun p =>
    { toFun := fun w => B (chartTo c (g p) (J.frameEval (W p) w))
      map_add' := fun w₁ w₂ => by simp [frameEval_add, map_add]
      map_smul' := fun r w => by simp [frameEval_smul, map_smul] }.toContinuousLinearMap
  have hN_cont : ContinuousAt N p₀ := by
    refine continuousAt_clm_apply.mpr fun w => ?_
    exact B.toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp
      ((hW w).chart (mem_dom c))
  have hN_unit : ∀ᶠ p in 𝓝 p₀, IsUnit (N p) := by
    filter_upwards [hdom] with p hp
    refine ContinuousLinearMap.isUnit_iff_bijective.mpr ?_
    have h1 : Function.Bijective (toReal J (W p)) := (toReal J (W p)).bijective
    have h2 : Function.Bijective (chartTo c (g p)) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨chartFrom c (g p), chartFrom_chartTo hp, chartTo_chartFrom hp⟩
    exact B.bijective.comp (h2.comp h1)
  have hinv_cont : ContinuousAt (fun p => Ring.inverse (N p)) p₀ :=
    (NormedRing.continuousAt_ringInverse hN_unit.self_of_nhds).comp hN_cont
  have hrhs_cont : ContinuousAt (fun p => B (chartTo c (g p) (v p))) p₀ :=
    B.toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp (hv.chart (mem_dom c))
  have hprod : ContinuousAt (fun p => Ring.inverse (N p) (B (chartTo c (g p) (v p)))) p₀ :=
    hinv_cont.clm_apply hrhs_cont
  refine hprod.congr ?_
  filter_upwards [hN_unit] with p hpu
  have hNp : N p (frameInv J (W p) (v p)) = B (chartTo c (g p) (v p)) := by
    change B (chartTo c (g p) (J.frameEval (W p) (frameInv J (W p) (v p)))) = _
    rw [eval_frameInv]
  rw [← hNp]
  exact congrArg (fun T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => T (frameInv J (W p) (v p)))
    (Ring.inverse_mul_cancel (N p) hpu)

/-- The canonical symplectic path `A_u` induced by a continuous `J`-unitary frame `W_u` along a
cap `u` of a periodic orbit. -/
private def unitaryPath (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    {H : Hamiltonian M} (F : Flow H) {γ : LoopCircle → X} (u : Cap γ)
    {n : ℕ} (W : ∀ z : CappingDisk, J.Frame n (u.val z)) (t : ℝ) : CZ.Mat n :=
  letI := M.symp.manifold
  let a := boundaryPoint (turn 0)
  let b := boundaryPoint (turn (t : AN.FloerTime))
  (toReal J (W b)).symm.toLinearMap.comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val a)).toLinearMap.comp
      (toReal J (W a)).toLinearMap)

private theorem unitaryPath_spec (hFlow : FlowAll) (M : GW.ClosedSymplectic E X)
    {J : GW.TameJ M} {H : Hamiltonian M} (F : Flow H) (hreg : Regular F)
    {x : X} {l : NullLoop M x} (hl : orbitODE H l.loop) (u : Cap l.loop)
    {n : ℕ} (W : ∀ z : CappingDisk, J.Frame n (u.val z))
    (hW_symp : ∀ z a b, M.symp.omega (u.val z) (J.frameEval (W z) a) (J.frameEval (W z) b) = CZ.std a b)
    (hW_cont : letI := M.symp.manifold;
      ∀ a, Continuous (fun z => (⟨u.val z, J.frameEval (W z) a⟩ : TangentBundle 𝓘(ℝ, E) X))) :
    let A := unitaryPath M J F u W
    CZ.linearization F u A ∧
    (∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t)) ∧
    A 0 = LinearMap.id ∧
    ¬ CZ.crossing A 1 := by
  letI := M.symp.manifold
  obtain ⟨htime1, hbd⟩ := cap_boundary_eq_evolution hFlow M F l hl u
  let a := boundaryPoint (turn 0)
  let zpath : ℝ → CappingDisk := fun t => boundaryPoint (turn (t : AN.FloerTime))
  have hzpath_cont : Continuous zpath := by
    have hbd_c : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hbd_c.comp (turn.continuous.comp continuous_quot_mk)
  let A := unitaryPath M J F u W
  have hA_eval : ∀ (t : ℝ) (v : CZ.V n),
      J.frameEval (W (zpath t)) (A t v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val a) (J.frameEval (W a) v) := fun t v =>
    eval_frameInv J (W (zpath t)) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `CZ.linearization F u A`
    refine ⟨fun z => toReal J (W z), hW_symp, hW_cont, fun t ht v => ?_⟩
    have hpt : u.val (zpath t) = F.evolution t (u.val a) := hbd t ht
    have hvec : J.frameEval (W (zpath t)) (A t v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val a) (J.frameEval (W a) v) := hA_eval t v
    exact Sigma.ext hpt (by simp only [hvec, heq_eq_eq])
  · -- `ContinuousOn (fun t => A t v) (Set.Icc 0 1)`
    intro v t₀ ht₀
    -- Restrict to subtype `Icc 0 1` to use `continuousAt_frameInv_apply`
    let gI : Set.Icc (0 : ℝ) 1 → X := fun s => u.val (zpath s.val)
    let WI : ∀ s : Set.Icc (0 : ℝ) 1, J.Frame n (gI s) := fun s => W (zpath s.val)
    let vI : Set.Icc (0 : ℝ) 1 → E := fun s =>
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution s.val) (u.val a) (J.frameEval (W a) v)
    have hWI : ∀ w, VAt gI (fun s => J.frameEval (WI s) w) ⟨t₀, ht₀⟩ := fun w =>
      ((hW_cont w).comp (hzpath_cont.comp continuous_subtype_val)).continuousAt
    have hvI : VAt gI vI ⟨t₀, ht₀⟩ := by
      have h1 := flow_mfderiv_continuousOn M F (u.val a) (J.frameEval (W a) v)
      have h2 : Continuous (fun s : Set.Icc (0 : ℝ) 1 =>
          (⟨F.evolution s.val (u.val a), vI s⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
        continuousOn_iff_continuous_restrict.mp h1
      have heq : (fun s : Set.Icc (0 : ℝ) 1 =>
          (⟨gI s, vI s⟩ : TangentBundle 𝓘(ℝ, E) X)) =
          fun s : Set.Icc (0 : ℝ) 1 =>
            (⟨F.evolution s.val (u.val a), vI s⟩ : TangentBundle 𝓘(ℝ, E) X) := by
        funext s
        exact Sigma.ext (hbd s.val s.property) HEq.rfl
      unfold VAt
      rw [heq]
      exact h2.continuousAt
    have hcI : ContinuousAt (fun s : Set.Icc (0 : ℝ) 1 => frameInv J (WI s) (vI s)) ⟨t₀, ht₀⟩ :=
      continuousAt_frameInv_apply M J WI vI ⟨t₀, ht₀⟩ hWI hvI
    exact (continuousWithinAt_iff_continuousAt_restrict _ ht₀).mpr hcI
  · -- `CZ.symplectic (A t)` for `t ∈ [0, 1]`
    intro t ht v w
    rw [← hW_symp (zpath t) (A t v) (A t w), hA_eval t v, hA_eval t w, hbd t ht,
      flow_preserves_omega M F t ht (u.val a)]
    exact hW_symp a v w
  · -- `A 0 = LinearMap.id`
    ext v
    have hfeq : F.evolution 0 = id := funext F.initial
    have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution 0) (u.val a) (J.frameEval (W a) v) =
        J.frameEval (W a) v := by
      rw [hfeq, mfderiv_id]; rfl
    change frameInv J (W (zpath 0))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution 0) (u.val a) (J.frameEval (W a) v)) = v
    rw [hmf]
    exact frameInv_eval J (W a) v
  · -- `¬ CZ.crossing A 1`
    rintro ⟨v, hv, hfix⟩
    have h10 : ((1 : ℝ) : AN.FloerTime) = ((0 : ℝ) : AN.FloerTime) := by simp [AN.FloerTime]
    have hz1 : zpath 1 = a := by simp only [zpath, a, h10]
    have hw_fix : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (timeOne F) (u.val a) (J.frameEval (W a) v) =
        J.frameEval (W a) v := by
      have h := hA_eval 1 v
      rw [hz1, hfix] at h
      exact h.symm
    have hw0 : J.frameEval (W a) v = 0 := hreg (u.val a) htime1 (J.frameEval (W a) v) (by
      simpa only [eq_rec_constant] using hw_fix)
    exact hv ((toReal J (W a)).injective (hw0.trans (map_zero (toReal J (W a))).symm))

/-- Any symplectic linearization `CZ.linearization F u A'` on a cap `u` has the same `CZ.index`
as the canonical unitary linearization `unitaryPath M J F u W`. -/
private theorem index_eq_unitaryPath (hFlow : FlowAll) (hCZL : CZLinearAll)
    (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    {H : Hamiltonian M} (F : Flow H) (hreg : Regular F)
    {x : X} {l : NullLoop M x} (hl : orbitODE H l.loop) (u : Cap l.loop)
    {n : ℕ} (W : ∀ z : CappingDisk, J.Frame n (u.val z))
    (hW_symp : ∀ z a b, M.symp.omega (u.val z) (J.frameEval (W z) a) (J.frameEval (W z) b) = CZ.std a b)
    (hW_cont : letI := M.symp.manifold;
      ∀ a, Continuous (fun z => (⟨u.val z, J.frameEval (W z) a⟩ : TangentBundle 𝓘(ℝ, E) X)))
    {n' : ℕ} {A' : ℝ → CZ.Mat n'} (hlin' : CZ.linearization F u A')
    {i j : ℤ} (hi : CZ.index (unitaryPath M J F u W) i) (hj : CZ.index A' j) :
    i = j := by
  letI := M.symp.manifold
  obtain ⟨e, he_symp, he_cont, he_lin⟩ := hlin'
  -- First identify `n' = n` via `finrank` at `z = 0`
  have hn_eq : n' = n := by
    have h1 := (e ⟨0, by simp⟩).finrank_eq
    have h2 := (toReal J (W ⟨0, by simp⟩)).finrank_eq
    rw [Module.finrank_pi_fintype] at h1 h2
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1 h2
    omega
  subst hn_eq
  obtain ⟨_, hcont, hsymp, h0, hnd⟩ := unitaryPath_spec hFlow M F hreg hl u W hW_symp hW_cont
  obtain ⟨_, hbd⟩ := cap_boundary_eq_evolution hFlow M F l hl u
  let Mtr : CappingDisk → (CZ.V n ≃ₗ[ℝ] CZ.V n) := fun z =>
    (e z).trans (toReal J (W z)).symm
  have hM_cont : ∀ v, Continuous (fun z => Mtr z v) := fun v =>
    continuous_iff_continuousAt.mpr fun z₀ =>
      continuousAt_frameInv_apply M J W (fun z => e z v) z₀
        (fun a => (hW_cont a).continuousAt) (he_cont v).continuousAt
  have hM_symp : ∀ z, CZ.symplectic (Mtr z).toLinearMap := fun z v w => by
    rw [← hW_symp z (Mtr z v) (Mtr z w)]
    have hev : ∀ a, J.frameEval (W z) (Mtr z a) = e z a := fun a => eval_frameInv J (W z) (e z a)
    rw [hev v, hev w]
    exact he_symp z v w
  have hrel : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      A' t = ((Mtr (boundaryPoint (turn (t : AN.FloerTime)))).symm.toLinearMap.comp
        (unitaryPath M J F u W t)).comp (Mtr (boundaryPoint (turn 0))).toLinearMap := by
    intro t ht
    ext v
    apply (e (boundaryPoint (turn (t : AN.FloerTime)))).injective
    have h1 := he_lin t ht v
    have hvec : e (boundaryPoint (turn (t : AN.FloerTime))) (A' t v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val (boundaryPoint (turn 0)))
          (e (boundaryPoint (turn 0)) v) := by
      have h2 := congrArg Sigma.snd h1
      have hpt : u.val (boundaryPoint (turn (t : AN.FloerTime))) =
          F.evolution t (u.val (boundaryPoint (turn 0))) := hbd t ht
      exact eq_of_heq (by simpa only [hpt] using h2)
    rw [hvec]
    change _ = e (boundaryPoint (turn (t : AN.FloerTime)))
      ((e (boundaryPoint (turn (t : AN.FloerTime)))).symm
        (J.frameEval (W (boundaryPoint (turn (t : AN.FloerTime))))
          (unitaryPath M J F u W t (frameInv J (W (boundaryPoint (turn 0)))
            (e (boundaryPoint (turn 0)) v)))))
    rw [(e _).apply_symm_apply]
    change _ = J.frameEval (W (boundaryPoint (turn (t : AN.FloerTime))))
      (frameInv J (W (boundaryPoint (turn (t : AN.FloerTime))))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val (boundaryPoint (turn 0)))
          (J.frameEval (W (boundaryPoint (turn 0)))
            (frameInv J (W (boundaryPoint (turn 0))) (e (boundaryPoint (turn 0)) v)))))
    rw [eval_frameInv, eval_frameInv]
  exact cz_index_frame_independent hCZL A' (unitaryPath M J F u W) hcont hsymp h0 hnd
    Mtr hM_cont hM_symp hrel hi hj

/-- Comparison of Conley–Zehnder indices across two arbitrary caps `u, v` of the same periodic
orbit `l`: `j - i = 2 * φ (gluedClass D v u)`. -/
private theorem conleyZehnder_cap_shift (hFlow : FlowAll) (hCZL : CZLinearAll)
    (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (hcompat : M.symp.IsCompatibleWith J.ac)
    (φ : GW.H₂ X →ₗ[ℤ] ℤ) (hφ : GW.IsFirstChernPairing J φ)
    (D : DiskChain) {H : Hamiltonian M} (F : Flow H) (hreg : Regular F)
    {x : X} {l : NullLoop M x} (hl : orbitODE H l.loop) (u v : Cap l.loop)
    {n₁ n₂ : ℕ} {A₁ : ℝ → CZ.Mat n₁} {A₂ : ℝ → CZ.Mat n₂}
    (hlin₁ : CZ.linearization F u A₁) (hlin₂ : CZ.linearization F v A₂)
    {i j : ℤ} (hi : CZ.index A₁ i) (hj : CZ.index A₂ j) :
    j - i = 2 * φ (gluedClass D v u) := by
  letI := M.symp.manifold
  set n := Module.finrank ℝ E / 2
  obtain ⟨W_u, hWu_symp, hWu_cont⟩ := exists_unitary_frame_disk M hcompat u.val
  obtain ⟨W_v, hWv_symp, hWv_cont⟩ := exists_unitary_frame_disk M hcompat v.val
  obtain ⟨_, hAu_cont, hAu_symp, hAu_0, hAu_nd⟩ :=
    unitaryPath_spec hFlow M F hreg hl u W_u hWu_symp hWu_cont
  obtain ⟨_, hAv_cont, hAv_symp, hAv_0, hAv_nd⟩ :=
    unitaryPath_spec hFlow M F hreg hl v W_v hWv_symp hWv_cont
  obtain ⟨i', hi', _⟩ := (hCZL n).1 (unitaryPath M J F u W_u) hAu_cont hAu_symp hAu_0 hAu_nd
  obtain ⟨j', hj', _⟩ := (hCZL n).1 (unitaryPath M J F v W_v) hAv_cont hAv_symp hAv_0 hAv_nd
  have hii' : i' = i :=
    index_eq_unitaryPath hFlow hCZL M F hreg hl u W_u hWu_symp hWu_cont hlin₁ hi' hi
  have hjj' : j' = j :=
    index_eq_unitaryPath hFlow hCZL M F hreg hl v W_v hWv_symp hWv_cont hlin₂ hj' hj
  subst hii'; subst hjj'
  have hn_rank : Nonempty X → Module.finrank ℝ E = 2 * n := fun _ => by
    have h := (toReal J (W_u ⟨0, by simp⟩)).finrank_eq
    rw [Module.finrank_pi_fintype] at h
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    omega
  obtain ⟨θ, hU_cont, hU_symp, hU_10, hθ_cont, hθ_exp, hθ_wind⟩ :=
    exists_unitary_transition_phase M φ hφ D u v hn_rank W_u W_v hWu_symp hWv_symp hWu_cont hWv_cont
  let zpath : ℝ → CappingDisk := fun t => boundaryPoint (turn (t : AN.FloerTime))
  have hbd : ∀ t : ℝ, u.val (zpath t) = v.val (zpath t) := fun t =>
    (u.property _).trans (v.property _).symm
  let U : ℝ → (CZ.V n ≃ₗ[ℂ] CZ.V n) := fun t =>
    letI := J.fiberModule (v.val (zpath t))
    let Fu : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) (v.val (zpath t)) := hbd t ▸ W_u (zpath t)
    let Fv : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) (v.val (zpath t)) := W_v (zpath t)
    Fu.trans Fv.symm
  have hU_apply : ∀ (t : ℝ) (a : CZ.V n),
      J.frameEval (W_v (zpath t)) (U t a) = J.frameEval (W_u (zpath t)) a := by
    intro t a
    have hb := hbd t
    letI := J.fiberModule (v.val (zpath t))
    change (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) (v.val (zpath t)) from W_v (zpath t))
      ((W_v (zpath t)).symm ((hb ▸ W_u (zpath t)) a)) = _
    rw [(show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) (v.val (zpath t)) from W_v (zpath t)).apply_symm_apply]
    cases hb
    rfl
  have hU_symm_apply : ∀ (t : ℝ) (a : CZ.V n),
      J.frameEval (W_u (zpath t)) ((U t).symm a) = J.frameEval (W_v (zpath t)) a := by
    intro t a
    have h := hU_apply t ((U t).symm a)
    rw [(U t).apply_symm_apply] at h
    exact h.symm
  -- Identify `unitaryPath M J F v W_v` with `U t ∘ unitaryPath M J F u W_u t ∘ (U 0)⁻¹`
  have hpath_eq : unitaryPath M J F v W_v = fun t =>
      (((U t).toLinearMap.restrictScalars ℝ).comp (unitaryPath M J F u W_u t)).comp
        ((U 0).symm.toLinearMap.restrictScalars ℝ) := by
    funext t
    ext a
    apply (toReal J (W_v (zpath t))).injective
    change J.frameEval (W_v (zpath t)) (unitaryPath M J F v W_v t a) =
      J.frameEval (W_v (zpath t)) (U t (unitaryPath M J F u W_u t ((U 0).symm a)))
    rw [hU_apply t]
    change J.frameEval (W_v (zpath t))
        (frameInv J (W_v (zpath t))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (v.val (zpath 0))
            (J.frameEval (W_v (zpath 0)) a))) =
      J.frameEval (W_u (zpath t))
        (frameInv J (W_u (zpath t))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val (zpath 0))
            (J.frameEval (W_u (zpath 0)) ((U 0).symm a))))
    rw [eval_frameInv, eval_frameInv, hU_symm_apply 0 a, hbd 0]
  rw [hpath_eq] at hj'
  exact (hCZL n).2.2 (unitaryPath M J F u W_u) U θ (φ (gluedClass D v u))
    hAu_cont hAu_symp hAu_0 hAu_nd hU_cont hU_symp hU_10 hθ_cont hθ_exp hθ_wind i' j' hi' hj'

end Assembly

/-- Main theorem for `XT3_HF_CAP_CZ_GEOM`: geometric Conley–Zehnder grading existence/uniqueness
and Chern recapping shift `j - i = 2 c₁(a)` on closed symplectic manifolds
(Pardon Def. 10.2.3(ii) & §10.5). -/
theorem proved : CZGeomStep := by
  intro hCont _hSph hFlow hCZL E _ _ _ X _ _ M D x
  obtain ⟨J, hcompat⟩ := exists_compatible_tameJ hCont M
  obtain ⟨φ, hφ, _⟩ := (ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic.proved M).1 J
  refine ⟨?_, ?_⟩
  · -- Existence and uniqueness of `conleyZehnder D F p k`
    intro H F hreg p
    obtain ⟨u, hu⟩ := Quotient.exists_rep p.val.cap
    set n := Module.finrank ℝ E / 2
    obtain ⟨W_u, hWu_symp, hWu_cont⟩ := exists_unitary_frame_disk M hcompat u.val
    obtain ⟨hlin, hcont, hsymp, h0, hnd⟩ :=
      unitaryPath_spec hFlow M F hreg p.property u W_u hWu_symp hWu_cont
    obtain ⟨k, hk, _⟩ := (hCZL n).1 (unitaryPath M J F u W_u) hcont hsymp h0 hnd
    refine ⟨k, ⟨u, n, unitaryPath M J F u W_u, hu, hlin, hk⟩, ?_⟩
    intro k' hk'
    obtain ⟨v, n', A', hv, hlin', hk'_idx⟩ := hk'
    have hsame : gluedClass D v u = 0 := (sameCap_iff D v u).mp (hv.trans hu.symm)
    have hshift : k' - k = 2 * φ (gluedClass D v u) :=
      conleyZehnder_cap_shift hFlow hCZL M hcompat φ hφ D F hreg p.property u v hlin hlin' hk hk'_idx
    rw [hsame, map_zero, mul_zero] at hshift
    omega
  · -- Recapping shift `j - i = 2 * c a`
    intro c hc H F hreg a p q hrecap i j hi hj
    obtain ⟨J', φ', hφ', hc_eq⟩ := hc
    have hφ_eq : φ = φ' :=
      (ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic.proved M).2 J J' φ φ' hφ hφ'
    obtain ⟨l, u₀, v₀, hp_eq, hq_eq, hglued⟩ := hrecap
    rcases p with ⟨p_val, p_ode⟩
    rcases q with ⟨q_val, q_ode⟩
    dsimp only at hp_eq hq_eq
    subst hp_eq; subst hq_eq
    obtain ⟨u, n₁, A₁, hu, hlin₁, hi₁⟩ := hi
    obtain ⟨v, n₂, A₂, hv, hlin₂, hj₂⟩ := hj
    have hshift : j - i = 2 * φ (gluedClass D v u) :=
      conleyZehnder_cap_shift hFlow hCZL M hcompat φ hφ D F hreg p_ode u v hlin₁ hlin₂ hi₁ hj₂
    -- Relate `gluedClass D v u` to `gluedClass D v₀ u₀ = a.val`
    have hgu : gluedClass D u u₀ = 0 := (sameCap_iff D u u₀).mp hu
    have hgv : gluedClass D v v₀ = 0 := (sameCap_iff D v v₀).mp hv
    have hglued_vu : gluedClass D v u = a.val := by
      have hchain : diskChain D v - diskChain D u =
          (diskChain D v - diskChain D v₀) + (diskChain D v₀ - diskChain D u₀) -
            (diskChain D u - diskChain D u₀) := by abel
      have hadd : gluedClass D v u =
          gluedClass D v v₀ + gluedClass D v₀ u₀ - gluedClass D u u₀ := by
        unfold gluedClass AN.SingHom.relClass
        rw [← map_add, ← map_sub]
        congr 1
        exact Subtype.ext hchain
      rw [hadd, hgv, hgu, zero_add, sub_zero, hglued]
    rw [hshift, hglued_vu, hφ_eq, ← hc_eq a]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.Basic
end
