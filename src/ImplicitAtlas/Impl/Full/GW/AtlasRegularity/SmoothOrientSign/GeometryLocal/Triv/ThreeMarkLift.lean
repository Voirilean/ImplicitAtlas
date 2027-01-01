import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Marked
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.HolomorphicDrop
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.T2Chart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.FibreTriv

/-!
# Three-mark versal lift and local fibre trivialization for a smooth witness chart

Given a witness chart `(e, x)` satisfying `SmoothAt e x`, constructs a `ThreeMarkChartFamily e x`
by:
1. Choosing 3 distinct points on the smooth central fibre avoiding the `n` original marks;
2. Applying `Move.source` + `T2Chart.drop_locally_hol_smooth_t2` to obtain a Hausdorff versal
   `(n + 3)`-marked curve patch `Q` classifying the constant-marked family near `e x`;
3. Constructing `C¹` local sections `s : Par m × Q.T → A.P.T` near each point of the central
   fibre via `exists_disc`, `exists_localFibreTriv`, and the inverse function theorem, yielding
   `extends_on` on a shrunk base neighborhood `O_Q`;
4. Applying `FibreTriv.exists_fibre_triv` to obtain the `C¹` fibrewise-bijective retraction `π_N`,
   and picking a small open ball in `O_Q` to obtain a path-connected neighborhood `U` of `x`.
-/

noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

private lemma isManifold_real_of_complex_lift {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] :
    IsManifold 𝓘(ℝ, E) ∞ M := by
  haveI : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, E)) he he'
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using h.1
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using
        (h1.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
    · have h2 : ContDiffOn ℂ ω (e.symm.trans e').symm (e.symm.trans e').target := by
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using h.2
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using
        (h2.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  exact {}

private lemma contMDiffOn_real_of_hol_lift {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω f s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f s := by
  intro x hx
  have h1 := (contMDiffAt_iff.mp (hf.contMDiffAt (hs.mem_nhds hx)))
  have h2 : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x f) (extChartAt 𝓘(ℂ, E) x x) := by
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h1.2
  have h3 : ContDiffAt ℝ 1 (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f) (extChartAt 𝓘(ℝ, E) x x) :=
    (h2.restrict_scalars ℝ).of_le (by simp)
  refine (contMDiffAt_iff.mpr ⟨h1.1, ?_⟩).contMDiffWithinAt
  simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h3

private lemma smooth_of_no_nodes_lift {g k : ℕ} (Q : CurvePatch g k) (b₀ : Q.B)
    (hnodes : (Q.obj b₀).val.curve.nodes = ∅) (p : Q.T) (hp : Q.F.proj p = b₀) :
    p ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) := by
  by_contra hnot
  obtain ⟨z, w, hne, hzw⟩ := (Q.geom.norm b₀).two_lifts ⟨p, hp⟩ hnot
  let z' := (Q.norm b₀).symm z
  let w' := (Q.norm b₀).symm w
  have hne' : z' ≠ w' := fun h => hne ((Q.norm b₀).symm.injective h)
  have hνz : Q.realise b₀ ((Q.obj b₀).val.curve.ν z') = ⟨p, hp⟩ := by
    rw [Q.descent b₀ z', (Q.norm b₀).apply_symm_apply z]
    exact (hzw z).2 (Or.inl rfl)
  have hνw : Q.realise b₀ ((Q.obj b₀).val.curve.ν w') = ⟨p, hp⟩ := by
    rw [Q.descent b₀ w', (Q.norm b₀).apply_symm_apply w]
    exact (hzw w).2 (Or.inr rfl)
  have hνeq : (Q.obj b₀).val.curve.ν z' = (Q.obj b₀).val.curve.ν w' :=
    (Q.realise b₀).injective (hνz.trans hνw.symm)
  have hmem : (Q.obj b₀).val.curve.ν z' ∈ (Q.obj b₀).val.curve.nodes :=
    ⟨z', w', hne', rfl, hνeq.symm⟩
  rw [hnodes] at hmem
  exact hmem

private lemma iso_transport_base {g n ℓ r : ℕ} {P : CurvePatch g (n + ℓ)} {Q : CurvePatch g (n + r)}
    {b₁ b₂ : P.B} (hb : b₁ = b₂) {c : Q.B} {u₀ : P.T → Q.T}
    (j : MarkedCurve.Iso (dropAux (n := n) (P.obj b₁).val) (dropAux (n := n) (Q.obj c).val))
    (hj : ∀ c_pt : (P.obj b₁).val.curve.C, u₀ (P.realise b₁ c_pt).val = (Q.realise c (j.hom c_pt)).val) :
    ∃ j' : MarkedCurve.Iso (dropAux (n := n) (P.obj b₂).val) (dropAux (n := n) (Q.obj c).val),
      ∀ c_pt : (P.obj b₂).val.curve.C, u₀ (P.realise b₂ c_pt).val = (Q.realise c (j'.hom c_pt)).val := by
  subst hb
  exact ⟨j, hj⟩

/-- Pick 3 distinct points on a smooth fibre `P.obj a` avoiding the first `n` marks. -/
private lemma exists_three_valid_labels {g n ℓ : ℕ} (P : CurvePatch g (n + ℓ)) (a : P.B)
    (hnodes : (P.obj a).val.curve.nodes = ∅) :
    ∃ y : PatchLabels P 3, y.1 = a ∧ valid (n := n) (ℓ := ℓ) y := by
  classical
  let C := (P.obj a).val.curve.C
  let N := (P.obj a).val.curve.N
  have hν_inj : Function.Injective (P.obj a).val.curve.ν := fun x₁ x₂ h => by
    by_contra hne
    have hmem : (P.obj a).val.curve.ν x₁ ∈ (P.obj a).val.curve.nodes :=
      ⟨x₁, x₂, hne, rfl, h.symm⟩
    rw [hnodes] at hmem
    exact hmem
  obtain ⟨c₀⟩ := (P.obj a).val.curve.connected.toNonempty
  obtain ⟨z₀, _⟩ := (P.obj a).val.curve.ν_surjective c₀
  let φ := chartAt ℂ z₀
  obtain ⟨r, hr_pos, hball_sub⟩ :=
    Metric.isOpen_iff.mp φ.open_target (φ z₀) (mem_chart_target ℂ z₀)
  let z_seq : ℕ → ℂ := fun k => φ z₀ + ((r / (k + 2 : ℝ) : ℝ) : ℂ)
  have hz_mem : ∀ k : ℕ, z_seq k ∈ φ.target := fun k => by
    apply hball_sub
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z_seq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    rw [abs_of_pos (div_pos hr_pos hpos)]
    exact div_lt_self hr_pos (by linarith)
  have hz_inj : Function.Injective z_seq := fun k₁ k₂ h => by
    have h1 : ((r / (k₁ + 2 : ℝ) : ℝ) : ℂ) = ((r / (k₂ + 2 : ℝ) : ℝ) : ℂ) :=
      add_left_cancel h
    have h2 : r / (k₁ + 2 : ℝ) = r / (k₂ + 2 : ℝ) := Complex.ofReal_injective h1
    have hp1 : (k₁ : ℝ) + 2 ≠ 0 := by positivity
    have hp2 : (k₂ : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hp1, hp2] at h2
    exact (h2.resolve_right hr_pos.ne').symm
  let pt : ℕ → C := fun k => (P.obj a).val.curve.ν (φ.symm (z_seq k))
  have hpt_inj : Function.Injective pt := fun k₁ k₂ h =>
    hz_inj (φ.symm.injOn (hz_mem k₁) (hz_mem k₂) (hν_inj h))
  let S_marks : Set C := Set.range (fun i : Fin n => (P.obj a).val.mark (Fin.castAdd ℓ i))
  have hpre_fin : (pt ⁻¹' S_marks).Finite :=
    (Set.finite_range _).preimage hpt_inj.injOn
  let M : ℕ := hpre_fin.toFinset.sup id + 1
  let Y : Fin 3 → C := fun j => pt (M + j.val)
  have hY_inj : Function.Injective Y := fun j₁ j₂ h => by
    have := hpt_inj h
    exact Fin.ext (by omega)
  have hY_disj : ∀ (i : Fin n) (j : Fin 3), (P.obj a).val.mark (Fin.castAdd ℓ i) ≠ Y j := by
    intro i j heq
    have hmem : M + j.val ∈ hpre_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨i, heq⟩
    have hle : M + j.val ≤ hpre_fin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  refine ⟨⟨a, Y⟩, rfl, SliceTrivialAut.Chart.legal_new _ Y hY_inj hY_disj (fun _ => by simp [hnodes])⟩

/-- Local `C¹` section and map extension near a point `p_Q` of the smooth central fibre of `Q`. -/
private lemma local_extension_at_point {g n m ℓ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    (P : CurvePatch g (n + ℓ)) (hP : CurvePatchHolomorphic P)
    (Q : CurvePatch g (n + 3)) (hQ : CurvePatchHolomorphic Q)
    (x₀ : Par m) (O_A O₁ : Set (Par m))
    (b_A : Par m → P.B) (a_Q : Par m → Q.B)
    (u₀ : P.T → Q.T) (U_A : Par m × P.T → X) (U_Q : Par m × Q.T → X)
    (hO_A_open : IsOpen O_A) (hx₀_OA : x₀ ∈ O_A)
    (hb_on : ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + ℓ)) 1 b_A O_A)
    (hO₁_sub : O₁ ⊆ O_A)
    (hP_nodes : (P.obj (b_A x₀)).val.curve.nodes = ∅)
    (hQ_nodes : (Q.obj (a_Q x₀)).val.curve.nodes = ∅)
    (hu₀_c1 : ∀ p_A : P.T, P.F.proj p_A = b_A x₀ →
      ContMDiffAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + 3)) 1 u₀ p_A)
    (hu₀_fib : ∀ v ∈ O₁,
      ∃ j_v : MarkedCurve.Iso (dropAux (n := n) (P.obj (b_A v)).val)
          (dropAux (n := n) (Q.obj (a_Q v)).val),
        ∀ c_pt : (P.obj (b_A v)).val.curve.C,
          u₀ (P.realise (b_A v) c_pt).val = (Q.realise (a_Q v) (j_v.hom c_pt)).val)
    (j₀ : MarkedCurve.Iso (dropAux (n := n) (P.obj (b_A x₀)).val)
        (dropAux (n := n) (Q.obj (a_Q x₀)).val))
    (hj₀ : ∀ c_pt : (P.obj (b_A x₀)).val.curve.C,
      u₀ (P.realise (b_A x₀) c_pt).val = (Q.realise (a_Q x₀) (j₀.hom c_pt)).val)
    (hUQ_eq : ∀ v ∈ O₁, ∀ p_A : P.T, P.F.proj p_A = b_A v → U_Q (v, u₀ p_A) = U_A (v, p_A))
    (hA_ext : ∀ p : P.T, P.F.proj p = b_A x₀ →
      ∃ (N : Set (Par m × P.T)) (G : Par m × P.T → X),
        (x₀, p) ∈ N ∧ Extends (V := V) P O_A b_A U_A G N)
    (p_Q : Q.F.fibre (a_Q x₀)) :
    ∃ (V_p : Set (Par m)) (W_p : Set Q.T) (G_p : Par m × Q.T → X),
      IsOpen V_p ∧ x₀ ∈ V_p ∧ IsOpen W_p ∧ p_Q.val ∈ W_p ∧
      ContMDiffOn (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3))) 𝓘(ℝ, V) 1 G_p (V_p ×ˢ W_p) ∧
      ∀ v ∈ V_p ∩ O₁, ∀ q ∈ W_p, Q.F.proj q = a_Q v → G_p (v, q) = U_Q (v, q) := by
  classical
  let a := b_A x₀
  have hb_at : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + ℓ)) 1 b_A x₀ :=
    hb_on.contMDiffAt (hO_A_open.mem_nhds hx₀_OA)
  haveI : IsManifold 𝓘(ℝ, BaseModel g (n + ℓ)) ∞ P.B := isManifold_real_of_complex_lift
  haveI : IsManifold 𝓘(ℝ, TotalModel g (n + ℓ)) ∞ P.T := isManifold_real_of_complex_lift
  haveI : IsManifold 𝓘(ℝ, BaseModel g (n + 3)) ∞ Q.B := isManifold_real_of_complex_lift
  haveI : IsManifold 𝓘(ℝ, TotalModel g (n + 3)) ∞ Q.T := isManifold_real_of_complex_lift
  let c_Q := (Q.realise (a_Q x₀)).symm p_Q
  let c_A := j₀.hom.symm c_Q
  let p_A : P.T := (P.realise a c_A).val
  have hp_A : P.F.proj p_A = a := (P.realise a c_A).property
  have hu₀_pA : u₀ p_A = p_Q.val := by
    have h1 := hj₀ c_A
    simp only [c_A, Equiv.apply_symm_apply] at h1
    exact h1.trans (congrArg Subtype.val ((Q.realise (a_Q x₀)).apply_symm_apply p_Q))
  obtain ⟨N_A, G_A, hmem_NA, hNA_open, hGA_c1, hGA_eq⟩ := hA_ext p_A hp_A
  have hsm_A : p_A ∈ Sm (P.toData hP) := smooth_of_no_nodes_lift P a hP_nodes p_A hp_A
  obtain ⟨Φ_A, hpA_src, hΦA_val, hΦA_hol, hΦA_symm_hol, hΦA_over⟩ :=
    exists_disc (P.toData hP) a hp_A hsm_A
  let φB_A := chartAt (BaseModel g (n + ℓ)) a
  have hsm_Q : p_Q.val ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n + 3)) 𝓘(ℝ, TotalModel g (n + 3)) :=
    smooth_of_no_nodes_lift Q (a_Q x₀) hQ_nodes p_Q.val p_Q.property
  obtain ⟨triv_Q⟩ := exists_localFibreTriv Q (a_Q x₀) p_Q.val p_Q.property hsm_Q
  obtain ⟨ψ_Q, hψQ_val, hψQ_hol, _⟩ := triv_Q.lift_norm_hol hQ triv_Q.b₀_mem
  have hc0 : triv_Q.coord p_Q.val = 0 :=
    (congrArg triv_Q.coord triv_Q.Φ_center.symm).trans
      (triv_Q.coord_Φ (a_Q x₀) triv_Q.b₀_mem 0 (Metric.mem_ball_self triv_Q.R_pos))
  let lift_A : Par m × ℂ → P.T := fun vz => Φ_A.symm (φB_A (b_A vz.1), vz.2)
  let Θ : Par m × ℂ → Par m × ℂ := fun vz => (vz.1, triv_Q.coord (u₀ (lift_A vz)))
  have hliftA_0 : lift_A (x₀, 0) = p_A := by
    change Φ_A.symm (φB_A a, 0) = p_A
    rw [← hΦA_val, Φ_A.left_inv hpA_src]
  have hΘ_0 : Θ (x₀, 0) = (x₀, 0) := by
    change (x₀, triv_Q.coord (u₀ (lift_A (x₀, 0)))) = (x₀, 0)
    rw [hliftA_0, hu₀_pA, hc0]
  have hΦA_tgt0 : (φB_A a, (0 : ℂ)) ∈ Φ_A.target := by
    rw [← hΦA_val]; exact Φ_A.map_source hpA_src
  have hliftA_c1 : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g (n + ℓ)) 1
      lift_A (x₀, 0) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, BaseModel g (n + ℓ)) 1
        (fun vz : Par m × ℂ => φB_A (b_A vz.1)) (x₀, 0) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, BaseModel g (n + ℓ))) (x := a)).contMDiffAt
        (φB_A.open_source.mem_nhds (mem_chart_source _ a))).comp (x₀, 0)
        (hb_at.comp (x₀, 0) contMDiffAt_fst)
    have harg : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 1
        (fun vz : Par m × ℂ => (φB_A (b_A vz.1), vz.2)) (x₀, 0) :=
      h1.prod_mk_space contMDiffAt_snd
    have hsymm_at : ContMDiffAt 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 𝓘(ℝ, TotalModel g (n + ℓ)) 1
        Φ_A.symm (φB_A a, 0) :=
      (contMDiffOn_real_of_hol_lift Φ_A.open_target hΦA_symm_hol).contMDiffAt
        (Φ_A.open_target.mem_nhds hΦA_tgt0)
    exact hsymm_at.comp (x₀, 0) harg
  have hcoord_at : ContMDiffAt 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, ℂ) 1 triv_Q.coord p_Q.val :=
    (contMDiffOn_real_of_hol_lift triv_Q.W_T_open triv_Q.coord_hol).contMDiffAt
      (triv_Q.W_T_open.mem_nhds triv_Q.p_mem)
  have hu_lift_c1 : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g (n + 3)) 1
      (fun vz => u₀ (lift_A vz)) (x₀, 0) :=
    (show ContMDiffAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + 3)) 1 u₀ (lift_A (x₀, 0)) by
      rw [hliftA_0]; exact hu₀_c1 p_A hp_A).comp (x₀, 0) hliftA_c1
  have hΘ_c1 : ContDiffAt ℝ 1 Θ (x₀, 0) := by
    have h2 : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1
        (fun vz => triv_Q.coord (u₀ (lift_A vz))) (x₀, 0) :=
      (show ContMDiffAt 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, ℂ) 1 triv_Q.coord (u₀ (lift_A (x₀, 0))) by
        rw [hliftA_0, hu₀_pA]; exact hcoord_at).comp (x₀, 0) hu_lift_c1
    have h_id : ContMDiffAt 𝓘(ℝ, Par m × ℂ) (𝓘(ℝ, Par m).prod 𝓘(ℝ, ℂ)) 1
        (fun x : Par m × ℂ => (x.1, x.2)) (x₀, (0 : ℂ)) :=
      (contDiffAt_fst (𝕜 := ℝ) (E := Par m) (F := ℂ)).contMDiffAt.prod_mk
        (contDiffAt_snd (𝕜 := ℝ) (E := Par m) (F := ℂ)).contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_fst.prod_mk_space h2).comp (x₀, (0 : ℂ)) h_id)
  -- Central fibrewise map and its local left inverse.
  let h_fib : ℂ → ℂ := fun z => triv_Q.coord (u₀ (lift_A (x₀, z)))
  let h_fib_inv : ℂ → ℂ := fun w =>
    (Φ_A (((P.geom.norm a).ν (P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q w))))).val)).2
  have hfib_0 : h_fib 0 = 0 := congrArg Prod.snd hΘ_0
  have hfib_c1 : ContDiffAt ℝ 1 h_fib 0 :=
    (contDiffAt_snd.comp (x₀, 0) hΘ_c1).comp 0 (contDiffAt_const.prod contDiffAt_id)
  have hfib_inv_diff : DifferentiableAt ℝ h_fib_inv 0 := by
    have hψ_0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ_Q 0 :=
      (contMDiffOn_real_of_hol_lift isOpen_ball hψQ_hol).contMDiffAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self triv_Q.R_pos))
    have hQn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Q.norm (a_Q x₀)).symm (ψ_Q 0) :=
      (contMDiffOn_real_of_hol_lift isOpen_univ (Q.norm (a_Q x₀)).symm.contMDiff.contMDiffOn).contMDiffAt
        (isOpen_univ.mem_nhds (mem_univ _))
    have hj_lift : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q 0)) :=
      (contMDiffOn_real_of_hol_lift isOpen_univ j₀.lift.symm.contMDiff.contMDiffOn).contMDiffAt
        (isOpen_univ.mem_nhds (mem_univ _))
    have hPn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (P.norm a)
        (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q 0))) :=
      (contMDiffOn_real_of_hol_lift isOpen_univ (P.norm a).contMDiff.contMDiffOn).contMDiffAt
        (isOpen_univ.mem_nhds (mem_univ _))
    have hPν : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + ℓ)) 1
        (fun w => ((P.geom.norm a).ν w).val)
        (P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q 0)))) :=
      (contMDiffOn_real_of_hol_lift isOpen_univ (hP a).contMDiffOn).contMDiffAt
        (isOpen_univ.mem_nhds (mem_univ _))
    have hψQ_0_val : ((Q.geom.norm (a_Q x₀)).ν (ψ_Q 0)).val = p_Q.val :=
      (hψQ_val 0 (Metric.mem_ball_self triv_Q.R_pos)).trans triv_Q.Φ_center
    have hn_A_def : ((P.geom.norm a).ν (P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q 0))))).val = p_A := by
      let n_Q := (Q.norm (a_Q x₀)).symm (ψ_Q 0)
      have hν_nQ : Q.realise (a_Q x₀) ((Q.obj (a_Q x₀)).val.curve.ν n_Q) = p_Q := by
        rw [Q.descent (a_Q x₀) n_Q, (Q.norm (a_Q x₀)).apply_symm_apply]
        exact Subtype.ext hψQ_0_val
      have hν_nQ_cQ : (Q.obj (a_Q x₀)).val.curve.ν n_Q = c_Q :=
        (Q.realise (a_Q x₀)).injective (hν_nQ.trans ((Q.realise (a_Q x₀)).apply_symm_apply p_Q).symm)
      have hν_nA : (P.obj a).val.curve.ν (j₀.lift.symm n_Q) = c_A := by
        apply j₀.hom.injective
        change j₀.hom ((dropAux (n := n) (P.obj a).val).curve.ν (j₀.lift.symm n_Q)) = j₀.hom c_A
        rw [j₀.hom_ν]
        change (Q.obj (a_Q x₀)).val.curve.ν (j₀.lift (j₀.lift.symm n_Q)) = j₀.hom c_A
        rw [j₀.lift.apply_symm_apply, hν_nQ_cQ]
        exact (j₀.hom.apply_symm_apply c_Q).symm
      have hdesc := P.descent a (j₀.lift.symm n_Q)
      rw [hν_nA] at hdesc
      exact congrArg Subtype.val hdesc.symm
    have hΦA_at : ContMDiffAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 1
        Φ_A p_A :=
      (contMDiffOn_real_of_hol_lift Φ_A.open_source hΦA_hol).contMDiffAt
        (Φ_A.open_source.mem_nhds hpA_src)
    have hs1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
        (fun w => (Q.norm (a_Q x₀)).symm (ψ_Q w)) 0 := hQn.comp 0 hψ_0
    have hs2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
        (fun w => j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q w))) 0 := hj_lift.comp 0 hs1
    have hs3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
        (fun w => P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q w)))) 0 := hPn.comp 0 hs2
    have hstep1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + ℓ)) 1
        ((fun w => ((P.geom.norm a).ν w).val) ∘
          fun w => P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q w)))) 0 :=
      hPν.comp 0 hs3
    have hstep2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 1
        (fun w => Φ_A ((P.geom.norm a).ν (P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q w))))).val) 0 :=
      (show ContMDiffAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 1 Φ_A
        ((P.geom.norm a).ν (P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q 0))))).val by
        rw [hn_A_def]; exact hΦA_at).comp 0 hstep1
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h_fib_inv 0 :=
      contDiffAt_snd.contMDiffAt.comp 0 hstep2
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt le_rfl
  have hfib_left_inv : ∀ᶠ z in 𝓝 (0 : ℂ), h_fib_inv (h_fib z) = z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), (φB_A a, z) ∈ Φ_A.target :=
      (continuous_const.prod_mk continuous_id).continuousAt.eventually
        (Φ_A.open_target.mem_nhds hΦA_tgt0)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), u₀ (lift_A (x₀, z)) ∈ triv_Q.W_T := by
      have hcont : ContinuousAt (fun z : ℂ => u₀ (lift_A (x₀, z))) 0 :=
        hu_lift_c1.continuousAt.comp (continuous_const.prod_mk continuous_id).continuousAt
      exact hcont.eventually (triv_Q.W_T_open.mem_nhds
        (by dsimp only; rw [hliftA_0, hu₀_pA]; exact triv_Q.p_mem))
    filter_upwards [h1, h2] with z hz_tgt hz_WT
    have hp_proj : P.F.proj (lift_A (x₀, z)) = a :=
      disc_proj (P.toData hP) hΦA_over (mem_chart_source _ a) hz_tgt
    have hw_ball : h_fib z ∈ Metric.ball (0 : ℂ) triv_Q.R := triv_Q.W_T_coord _ hz_WT
    let cz := (P.realise a).symm ⟨lift_A (x₀, z), hp_proj⟩
    have hcz : (P.realise a cz).val = lift_A (x₀, z) :=
      congrArg Subtype.val ((P.realise a).apply_symm_apply _)
    have hq_proj : Q.F.proj (u₀ (lift_A (x₀, z))) = a_Q x₀ := by
      rw [← hcz, hj₀ cz]
      exact (Q.realise (a_Q x₀) (j₀.hom cz)).property
    have hψ_eq_u : ((Q.geom.norm (a_Q x₀)).ν (ψ_Q (h_fib z))).val = u₀ (lift_A (x₀, z)) := by
      have hΦc := triv_Q.Φ_coord (u₀ (lift_A (x₀, z))) hz_WT
      rw [hq_proj] at hΦc
      exact (hψQ_val (h_fib z) hw_ball).trans hΦc
    obtain ⟨nz, hnz⟩ := (P.obj a).val.curve.ν_surjective cz
    have hQ_lift_eq : (Q.geom.norm (a_Q x₀)).ν (ψ_Q (h_fib z)) =
        (Q.geom.norm (a_Q x₀)).ν (Q.norm (a_Q x₀) (j₀.lift nz)) := by
      apply Subtype.ext
      rw [hψ_eq_u, ← hcz, hj₀ cz, ← hnz]
      have hν_eq : j₀.hom ((P.obj a).val.curve.ν nz) = (Q.obj (a_Q x₀)).val.curve.ν (j₀.lift nz) :=
        j₀.hom_ν nz
      rw [hν_eq]
      exact congrArg Subtype.val (Q.descent (a_Q x₀) (j₀.lift nz))
    have hψ_eq_norm : ψ_Q (h_fib z) = Q.norm (a_Q x₀) (j₀.lift nz) :=
      (Q.geom.norm (a_Q x₀)).unique_lift _ _
        (hψ_eq_u.symm ▸ smooth_of_no_nodes_lift Q (a_Q x₀) hQ_nodes _ hq_proj) hQ_lift_eq
    have hP_val : ((P.geom.norm a).ν (P.norm a (j₀.lift.symm ((Q.norm (a_Q x₀)).symm (ψ_Q (h_fib z)))))).val =
        lift_A (x₀, z) := by
      rw [hψ_eq_norm, (Q.norm (a_Q x₀)).symm_apply_apply, j₀.lift.symm_apply_apply]
      have hdesc := congrArg Subtype.val (P.descent a nz)
      rw [hnz, hcz] at hdesc
      exact hdesc.symm
    change (Φ_A _).2 = z
    rw [hP_val]
    exact congrArg Prod.snd (Φ_A.right_inv hz_tgt)
  have hD_inj : Function.Injective (fderiv ℝ Θ (x₀, 0)) := by
    intro w₁ w₂ hw
    have hsub : fderiv ℝ Θ (x₀, 0) (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    have hfst : (fderiv ℝ Θ (x₀, 0) (w₁ - w₂)).1 = (w₁ - w₂).1 := by
      have hcomp := (hasFDerivAt_fst.comp (x₀, 0) (hΘ_c1.differentiableAt le_rfl).hasFDerivAt)
      have hid : (Prod.fst ∘ Θ) = Prod.fst := rfl
      rw [hid] at hcomp
      have heq := hcomp.unique hasFDerivAt_fst
      exact congrArg (fun L : (Par m × ℂ) →L[ℝ] Par m => L (w₁ - w₂)) heq
    have h1 : (w₁ - w₂).1 = 0 := hfst.symm.trans (congrArg Prod.fst hsub)
    have hfib_deriv_zero : fderiv ℝ h_fib 0 (w₁ - w₂).2 = 0 := by
      have hsnd_d : HasFDerivAt (fun p : Par m × ℂ => p.2)
          (ContinuousLinearMap.snd ℝ (Par m) ℂ) (Θ (x₀, 0)) := hasFDerivAt_snd
      have hcomp : HasFDerivAt h_fib
          (((ContinuousLinearMap.snd ℝ (Par m) ℂ).comp (fderiv ℝ Θ (x₀, 0))).comp
            (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℂ))) 0 :=
        (hsnd_d.comp (x₀, 0) (hΘ_c1.differentiableAt le_rfl).hasFDerivAt).comp 0
          ((hasFDerivAt_const x₀ 0).prod (hasFDerivAt_id 0))
      rw [hcomp.fderiv]
      change (fderiv ℝ Θ (x₀, 0) (0, (w₁ - w₂).2)).2 = 0
      have hw_eq : ((0 : Par m), (w₁ - w₂).2) = w₁ - w₂ := Prod.ext h1.symm rfl
      rw [hw_eq]
      exact congrArg Prod.snd hsub
    have h2 : (w₁ - w₂).2 = 0 := by
      have hinv_at : HasFDerivAt h_fib_inv (fderiv ℝ h_fib_inv (h_fib 0)) (h_fib 0) := by
        rw [hfib_0]; exact hfib_inv_diff.hasFDerivAt
      have hcomp := hinv_at.comp 0 (hfib_c1.differentiableAt le_rfl).hasFDerivAt
      have hid : HasFDerivAt (h_fib_inv ∘ h_fib) (ContinuousLinearMap.id ℝ ℂ) 0 :=
        (hasFDerivAt_id 0).congr_of_eventuallyEq hfib_left_inv
      have heq := hcomp.unique hid
      have happ := congrArg (fun L : ℂ →L[ℝ] ℂ => L (w₁ - w₂).2) heq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        hfib_deriv_zero, map_zero] at happ
      exact happ.symm
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  have hD_bij : Function.Bijective (fderiv ℝ Θ (x₀, 0)) :=
    ⟨hD_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hD_inj⟩
  let eΘ : (Par m × ℂ) ≃L[ℝ] (Par m × ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℝ Θ (x₀, 0) : (Par m × ℂ) →ₗ[ℝ] (Par m × ℂ))
      hD_bij).toContinuousLinearEquiv
  have hΘ_strict : HasStrictFDerivAt Θ (eΘ : (Par m × ℂ) →L[ℝ] (Par m × ℂ)) (x₀, 0) :=
    hΘ_c1.hasStrictFDerivAt le_rfl
  let hloc := hΘ_strict.toPartialHomeomorph Θ
  have h0_src : (x₀, (0 : ℂ)) ∈ hloc.source := hΘ_strict.mem_toPartialHomeomorph_source
  have h0_tgt : (x₀, (0 : ℂ)) ∈ hloc.target := hΘ_0 ▸ hloc.map_source h0_src
  have hsymm_0 : hloc.symm (x₀, (0 : ℂ)) = (x₀, 0) :=
    (congrArg hloc.symm hΘ_0.symm).trans (hloc.left_inv h0_src)
  have hsymm_c1 : ContDiffAt ℝ 1 hloc.symm (x₀, (0 : ℂ)) := by
    simpa [hloc, hΘ_0] using hΘ_c1.to_localInverse hΘ_strict.hasFDerivAt
  let s_loc : Par m × Q.T → P.T := fun vq =>
    lift_A (vq.1, (hloc.symm (vq.1, triv_Q.coord vq.2)).2)
  have hs_0 : s_loc (x₀, p_Q.val) = p_A := by
    simp only [s_loc, hc0, hsymm_0]
    exact hliftA_0
  have hs_c1_at : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3)))
      𝓘(ℝ, TotalModel g (n + ℓ)) 1 s_loc (x₀, p_Q.val) := by
    have harg1 : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3))) 𝓘(ℝ, Par m × ℂ) 1
        (fun vq : Par m × Q.T => (vq.1, triv_Q.coord vq.2)) (x₀, p_Q.val) :=
      contMDiffAt_fst.prod_mk_space (hcoord_at.comp (x₀, p_Q.val) contMDiffAt_snd)
    have hinv_at : ContMDiffAt 𝓘(ℝ, Par m × ℂ) 𝓘(ℝ, Par m × ℂ) 1 hloc.symm (x₀, triv_Q.coord p_Q.val) := by
      rw [hc0]; exact hsymm_c1.contMDiffAt
    have hinv2 : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3))) 𝓘(ℝ, ℂ) 1
        (fun vq : Par m × Q.T => (hloc.symm (vq.1, triv_Q.coord vq.2)).2) (x₀, p_Q.val) :=
      contDiffAt_snd.contMDiffAt.comp (x₀, p_Q.val) (hinv_at.comp (x₀, p_Q.val) harg1)
    have hφb : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3)))
        𝓘(ℝ, BaseModel g (n + ℓ)) 1 (fun vq : Par m × Q.T => φB_A (b_A vq.1)) (x₀, p_Q.val) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, BaseModel g (n + ℓ))) (x := a)).contMDiffAt
        (φB_A.open_source.mem_nhds (mem_chart_source _ a))).comp (x₀, p_Q.val)
        (hb_at.comp (x₀, p_Q.val) contMDiffAt_fst)
    have hΦsymm_0 : ContMDiffAt 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 𝓘(ℝ, TotalModel g (n + ℓ)) 1
        Φ_A.symm (φB_A (b_A x₀), (hloc.symm (x₀, triv_Q.coord p_Q.val)).2) := by
      rw [hc0, hsymm_0]
      exact (contMDiffOn_real_of_hol_lift Φ_A.open_target hΦA_symm_hol).contMDiffAt
        (Φ_A.open_target.mem_nhds hΦA_tgt0)
    exact hΦsymm_0.comp (x₀, p_Q.val) (hφb.prod_mk_space hinv2)
  let G_p : Par m × Q.T → X := fun vq => G_A (vq.1, s_loc vq)
  have hev_all : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val),
      vq.1 ∈ O_A ∧
      vq.2 ∈ triv_Q.W_T ∧
      b_A vq.1 ∈ φB_A.source ∧
      (vq.1, triv_Q.coord vq.2) ∈ hloc.target ∧
      ContDiffAt ℝ 1 hloc.symm (vq.1, triv_Q.coord vq.2) ∧
      (φB_A (b_A vq.1), (hloc.symm (vq.1, triv_Q.coord vq.2)).2) ∈ Φ_A.target ∧
      (vq.1, s_loc vq) ∈ N_A ∧
      u₀ (s_loc vq) ∈ triv_Q.W_T := by
    have h1 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val), vq.1 ∈ O_A :=
      continuous_fst.continuousAt.eventually (hO_A_open.mem_nhds hx₀_OA)
    have h2 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val), vq.2 ∈ triv_Q.W_T :=
      continuous_snd.continuousAt.eventually (triv_Q.W_T_open.mem_nhds triv_Q.p_mem)
    have h3 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val), b_A vq.1 ∈ φB_A.source :=
      (hb_at.continuousAt.comp continuous_fst.continuousAt).eventually
        (φB_A.open_source.mem_nhds (mem_chart_source _ a))
    have hcoord_cont : ContinuousAt (fun vq : Par m × Q.T => (vq.1, triv_Q.coord vq.2)) (x₀, p_Q.val) :=
      (contMDiffAt_fst.prod_mk_space (hcoord_at.comp (x₀, p_Q.val) contMDiffAt_snd)).continuousAt
    have h4 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val), (vq.1, triv_Q.coord vq.2) ∈ hloc.target :=
      hcoord_cont.eventually (hloc.open_target.mem_nhds (by dsimp only; rw [hc0]; exact h0_tgt))
    have h4b : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val),
        ContDiffAt ℝ 1 hloc.symm (vq.1, triv_Q.coord vq.2) := by
      have hev_symm : ∀ᶠ y in 𝓝 (x₀, triv_Q.coord p_Q.val), ContDiffAt ℝ 1 hloc.symm y := by
        rw [hc0]; exact hsymm_c1.eventually (by simp)
      exact hcoord_cont.eventually hev_symm
    have h5 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val),
        (φB_A (b_A vq.1), (hloc.symm (vq.1, triv_Q.coord vq.2)).2) ∈ Φ_A.target := by
      have hφb_cont : ContinuousAt (fun vq : Par m × Q.T => φB_A (b_A vq.1)) (x₀, p_Q.val) := by
        have h1 : ContinuousAt (fun v : Par m => φB_A (b_A v)) x₀ :=
          ContinuousAt.comp (g := φB_A)
            (φB_A.continuousOn.continuousAt (φB_A.open_source.mem_nhds (mem_chart_source _ a)))
            hb_at.continuousAt
        exact ContinuousAt.comp (g := fun v : Par m => φB_A (b_A v)) (f := Prod.fst)
          h1 continuous_fst.continuousAt
      have hinv_cont : ContinuousAt
          (fun vq : Par m × Q.T => (hloc.symm (vq.1, triv_Q.coord vq.2)).2) (x₀, p_Q.val) := by
        have hsymm_cont : ContinuousAt hloc.symm (x₀, triv_Q.coord p_Q.val) := by
          rw [hc0]; exact hsymm_c1.continuousAt
        have hcomp : ContinuousAt
            (fun vq : Par m × Q.T => hloc.symm (vq.1, triv_Q.coord vq.2)) (x₀, p_Q.val) :=
          ContinuousAt.comp (g := hloc.symm)
            (f := fun vq : Par m × Q.T => (vq.1, triv_Q.coord vq.2))
            hsymm_cont hcoord_cont
        exact ContinuousAt.comp (g := Prod.snd)
          (f := fun vq : Par m × Q.T => hloc.symm (vq.1, triv_Q.coord vq.2))
          continuous_snd.continuousAt hcomp
      exact (hφb_cont.prod hinv_cont).eventually (Φ_A.open_target.mem_nhds
        (by dsimp only; rw [hc0, hsymm_0]; exact hΦA_tgt0))
    have h6 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val), (vq.1, s_loc vq) ∈ N_A :=
      (continuous_fst.continuousAt.prod hs_c1_at.continuousAt).eventually
        (hNA_open.mem_nhds (by dsimp only; rw [hs_0]; exact hmem_NA))
    have h7 : ∀ᶠ vq : Par m × Q.T in 𝓝 (x₀, p_Q.val), u₀ (s_loc vq) ∈ triv_Q.W_T :=
      ((show ContinuousAt u₀ (s_loc (x₀, p_Q.val)) by
        rw [hs_0]; exact (hu₀_c1 p_A hp_A).continuousAt).comp hs_c1_at.continuousAt).eventually
        (triv_Q.W_T_open.mem_nhds
          (by dsimp only [Function.comp_apply]; rw [hs_0, hu₀_pA]; exact triv_Q.p_mem))
    filter_upwards [h1, h2, h3, h4, h4b, h5, h6, h7] with vq a1 a2 a3 a4 a4b a5 a6 a7
    exact ⟨a1, a2, a3, a4, a4b, a5, a6, a7⟩
  obtain ⟨M_p, hMp_sub, hMp_open, hMp_mem⟩ := _root_.mem_nhds_iff.mp hev_all
  obtain ⟨V_p, W_p, hVp_open, hWp_open, hx₀_Vp, hpQ_Wp, hprod_sub⟩ :=
    isOpen_prod_iff.mp hMp_open x₀ p_Q.val hMp_mem
  refine ⟨V_p, W_p, G_p, hVp_open, hx₀_Vp, hWp_open, hpQ_Wp, ?_, ?_⟩
  · intro vq hvq
    obtain ⟨h_OA, h_WT, h_src, _, h_symm_d, h_tgt, h_NA, _⟩ := hMp_sub (hprod_sub hvq)
    have hb_v : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + ℓ)) 1 b_A vq.1 :=
      hb_on.contMDiffAt (hO_A_open.mem_nhds h_OA)
    have hcoord_v : ContMDiffAt 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, ℂ) 1 triv_Q.coord vq.2 :=
      (contMDiffOn_real_of_hol_lift triv_Q.W_T_open triv_Q.coord_hol).contMDiffAt
        (triv_Q.W_T_open.mem_nhds h_WT)
    have harg1_v : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3))) 𝓘(ℝ, Par m × ℂ) 1
        (fun x : Par m × Q.T => (x.1, triv_Q.coord x.2)) vq :=
      contMDiffAt_fst.prod_mk_space (hcoord_v.comp vq contMDiffAt_snd)
    have hinv_v : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3))) 𝓘(ℝ, ℂ) 1
        (fun x : Par m × Q.T => (hloc.symm (x.1, triv_Q.coord x.2)).2) vq :=
      contDiffAt_snd.contMDiffAt.comp vq (h_symm_d.contMDiffAt.comp vq harg1_v)
    have hφb_v : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3)))
        𝓘(ℝ, BaseModel g (n + ℓ)) 1 (fun x : Par m × Q.T => φB_A (b_A x.1)) vq :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, BaseModel g (n + ℓ))) (x := a)).contMDiffAt
        (φB_A.open_source.mem_nhds h_src)).comp vq (hb_v.comp vq contMDiffAt_fst)
    have hΦsymm_v : ContMDiffAt 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) 𝓘(ℝ, TotalModel g (n + ℓ)) 1
        Φ_A.symm (φB_A (b_A vq.1), (hloc.symm (vq.1, triv_Q.coord vq.2)).2) :=
      (contMDiffOn_real_of_hol_lift Φ_A.open_target hΦA_symm_hol).contMDiffAt
        (Φ_A.open_target.mem_nhds h_tgt)
    have hs_v : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3)))
        𝓘(ℝ, TotalModel g (n + ℓ)) 1 s_loc vq :=
      hΦsymm_v.comp vq (hφb_v.prod_mk_space hinv_v)
    have hGA_v : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + ℓ))) 𝓘(ℝ, V) 1
        G_A (vq.1, s_loc vq) :=
      hGA_c1.contMDiffAt (hNA_open.mem_nhds h_NA)
    exact (hGA_v.comp vq (contMDiffAt_fst.prod_mk hs_v)).contMDiffWithinAt
  · intro v hv q hq hproj_q
    obtain ⟨_, h_WT, h_src, h_htgt, _, h_tgt, h_NA, h_uWT⟩ :=
      hMp_sub (hprod_sub (show (v, q) ∈ V_p ×ˢ W_p from ⟨hv.1, hq⟩))
    have hs_proj : P.F.proj (s_loc (v, q)) = b_A v :=
      disc_proj (P.toData hP) hΦA_over h_src h_tgt
    have hΘ_inv_eq : Θ (hloc.symm (v, triv_Q.coord q)) = (v, triv_Q.coord q) :=
      hloc.right_inv h_htgt
    have hfst_inv : (hloc.symm (v, triv_Q.coord q)).1 = v :=
      congrArg Prod.fst hΘ_inv_eq
    have hcoord_u : triv_Q.coord (u₀ (s_loc (v, q))) = triv_Q.coord q := by
      have hsnd := congrArg Prod.snd hΘ_inv_eq
      change triv_Q.coord (u₀ (lift_A ((hloc.symm (v, triv_Q.coord q)).1,
        (hloc.symm (v, triv_Q.coord q)).2))) = triv_Q.coord q at hsnd
      rwa [hfst_inv] at hsnd
    have hproj_u : Q.F.proj (u₀ (s_loc (v, q))) = a_Q v := by
      obtain ⟨j_v, hj_v⟩ := hu₀_fib v hv.2
      let c_s := (P.realise (b_A v)).symm ⟨s_loc (v, q), hs_proj⟩
      have hcs : (P.realise (b_A v) c_s).val = s_loc (v, q) :=
        congrArg Subtype.val ((P.realise (b_A v)).apply_symm_apply _)
      rw [← hcs, hj_v c_s]
      exact (Q.realise (a_Q v) (j_v.hom c_s)).property
    have hu_eq_q : u₀ (s_loc (v, q)) = q :=
      (triv_Q.Φ_coord (u₀ (s_loc (v, q))) h_uWT).symm.trans
        ((congrArg triv_Q.Φ (Prod.ext (hproj_u.trans hproj_q.symm) hcoord_u)).trans
          (triv_Q.Φ_coord q h_WT))
    have hGA_val : G_A (v, s_loc (v, q)) = U_A (v, s_loc (v, q)) :=
      hGA_eq (v, s_loc (v, q)) h_NA (hO₁_sub hv.2) hs_proj
    change G_A (v, s_loc (v, q)) = U_Q (v, q)
    rw [hGA_val, ← hUQ_eq v hv.2 (s_loc (v, q)) hs_proj, hu_eq_q]

set_option maxHeartbeats 4200000 in
/-- Construct a `ThreeMarkChartFamily e x` from `SmoothAt e x`. -/
theorem exists_threeMarkChartFamily {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    (e : ChartOf J β α m) (x : ↥(locus J β α)) (he : SmoothAt e x) :
    Nonempty (ThreeMarkChartFamily e x) := by
  classical
  obtain ⟨A⟩ := gauge_of_smooth he
  let P := A.P
  let x₀ := e x
  let a := A.b x₀
  haveI : IsManifold 𝓘(ℝ, BaseModel g (n + A.ℓ)) ∞ P.B := isManifold_real_of_complex_lift
  haveI : IsManifold 𝓘(ℝ, TotalModel g (n + A.ℓ)) ∞ P.T := isManifold_real_of_complex_lift
  have hb_at : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + A.ℓ)) 1 A.b x₀ :=
    A.base.contMDiffAt (A.op.mem_nhds A.mem)
  have hg' : stableRange g (n + A.ℓ) := stableRange_of_isStable _ (P.obj a).property
  have hg3 : stableRange g (n + 3) := by unfold stableRange; omega
  -- Step 1: Pick 3 valid new marks on the smooth central fibre.
  obtain ⟨y, hy1, hl⟩ := exists_three_valid_labels P a A.no_nodes
  -- Step 2: Apply Move.source and T2Chart.drop_locally_hol_smooth_t2.
  obtain ⟨L, U_c, β', φ_mv, ha, h0, hβ, hfol, hφ, hcompat⟩ :=
    Move.source (n := n) (ℓ := A.ℓ) (r := 3) P A.hol y hl
  have ha' : a ∈ L := hy1 ▸ ha
  let G := extended P A.hol hg' L U_c hcompat hfol
  let c₀ : G.B := center (P.toData A.hol) hg' L U_c y.1 ha h0
  have hd : decode P A.hol hg' L U_c hcompat c₀ = y :=
    read_tuple P A.hol hg' L U_c hcompat c₀ y rfl (fun j => at_zero (P.toData A.hol) (hφ j))
  have hs : IsStable (markedRelation g (n + 3)) (cut P A.hol hg' L U_c hcompat c₀) := by
    have hynodes : (P.obj y.1).val.curve.nodes = ∅ := hy1.symm ▸ A.no_nodes
    exact cut_stable P A.hol hg' L U_c hcompat hβ c₀ y hd hl (stable_smooth hg3 (marked y hl) hynodes)
  have hG_nodes : (G.obj c₀).val.curve.nodes = ∅ := by
    obtain ⟨_, hh⟩ := decoded P A.hol hg' L U_c hcompat hβ c₀
    have hcurve : (G.obj c₀).val.curve = (marked (decode P A.hol hg' L U_c hcompat c₀) _).curve :=
      congrArg MarkedCurve.curve hh.symm
    rw [hcurve]
    change (P.obj (decode P A.hol hg' L U_c hcompat c₀).1).val.curve.nodes = ∅
    rw [hd, hy1]
    exact A.no_nodes
  obtain ⟨Q, hQ, hT2Q, S, f, u, hSo, hc₀, hf, hu, hj⟩ :=
    drop_locally_hol_smooth_t2 (n := n + 3) (k := A.ℓ) (m := n + A.ℓ + 3)
      (Move.count n A.ℓ 3) hg3 G c₀ hG_nodes hs
  haveI : T2Space Q.T := hT2Q
  haveI : IsManifold 𝓘(ℝ, BaseModel g (n + 3)) ∞ Q.B := isManifold_real_of_complex_lift
  haveI : IsManifold 𝓘(ℝ, TotalModel g (n + 3)) ∞ Q.T := isManifold_real_of_complex_lift
  -- Step 3: Define the lifted base map a_Q and total-space map u₀.
  let b' : Par m → L := fun v => intoOpen L ⟨y.1, ha⟩ (A.b v)
  let c_map : Par m → G.B := fun v =>
    Pad.join (baseChange hg' 3) U_c
      (b' v : restrictBase (P.toData A.hol) (L : Set P.B) L.isOpen) ⟨0, h0⟩
  have hc_x₀ : c_map x₀ = c₀ := by
    simp only [c_map, b', intoOpen, c₀]
    rw [dif_pos ha']
    congr 1
    exact Subtype.ext hy1.symm
  have hc_x₀_S : c_map x₀ ∈ S := hc_x₀.symm ▸ hc₀
  let L' := restrictTotal (P.toData A.hol) (L : Set P.B) L.isOpen
  obtain ⟨p_init⟩ := (P.obj a).val.curve.connected.toNonempty
  let p' : L' := ⟨(P.realise a p_init).val, by
    change P.F.proj (P.realise a p_init).val ∈ (L : Set P.B)
    rw [(P.realise a p_init).property]; exact ha'⟩
  let q₀ : P.T → G.T := fun p =>
    Pad.join (totalChange hg' 3) U_c (intoOpen L' p' p) ⟨0, h0⟩
  let a_Q : Par m → Q.B := f ∘ c_map
  let u₀ : P.T → Q.T := u ∘ q₀
  let κ_Q : Par m → Coeff α := A.κ
  have hO₁_open : IsOpen (A.O ∩ A.b ⁻¹' (L : Set P.B)) :=
    A.base.continuousOn.isOpen_inter_preimage A.op L.isOpen
  have hx₀_O₁ : x₀ ∈ A.O ∩ A.b ⁻¹' (L : Set P.B) := ⟨A.mem, ha'⟩
  have hc_on : ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + A.ℓ + 3)) 1 c_map
      (A.O ∩ A.b ⁻¹' (L : Set P.B)) := by
    intro v hv
    have hbv : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + A.ℓ)) 1 A.b v :=
      A.base.contMDiffAt (A.op.mem_nhds hv.1)
    have hb'v := intoOpen_smooth L ⟨y.1, ha⟩ hbv hv.2
    have hconst : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, Coord 3) 1 (fun _ : Par m => (⟨0, h0⟩ : U_c)) v :=
      contMDiffAt_const
    exact (((join_smooth (M := restrictBase (P.toData A.hol) (L : Set P.B) L.isOpen)
      (baseChange hg' 3) U_c).contMDiffAt.of_le (by simp)).comp v (hb'v.prod_mk hconst)).contMDiffWithinAt
  let O₁ : Set (Par m) := (A.O ∩ A.b ⁻¹' (L : Set P.B)) ∩ c_map ⁻¹' S
  have hO₁_isOpen : IsOpen O₁ := hc_on.continuousOn.isOpen_inter_preimage hO₁_open hSo
  have hx₀_O₁' : x₀ ∈ O₁ := ⟨hx₀_O₁, hc_x₀_S⟩
  have haQ_on : ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + 3)) 1 a_Q O₁ :=
    (contMDiffOn_real_of_hol_lift hSo hf).comp (hc_on.mono inter_subset_left) inter_subset_right
  have hq₀ : ∀ v ∈ O₁, ∀ p : P.T, P.F.proj p = A.b v →
      G.F.proj (q₀ p) = c_map v ∧ forget (P.toData A.hol) hg' L U_c (q₀ p) = p := by
    intro v hv p hpp
    have hm : p ∈ L' := show P.F.proj p ∈ (L : Set P.B) by rw [hpp]; exact hv.1.2
    have hval := intoOpen_val L' p' hm
    refine ⟨?_, hval⟩
    apply congrArg (fun d => Pad.join (baseChange hg' 3) U_c d ⟨0, h0⟩)
    apply Subtype.ext
    change P.F.proj (intoOpen L' p' p).val = (intoOpen L ⟨y.1, ha⟩ (A.b v)).val
    rw [hval, hpp, intoOpen_val L _ hv.1.2]
  have hu₀_fib : ∀ v ∈ O₁,
      ∃ (j_v : MarkedCurve.Iso (dropAux (n := n) (P.obj (A.b v)).val)
          (dropAux (n := n) (Q.obj (a_Q v)).val)),
        ∀ c_pt : (P.obj (A.b v)).val.curve.C,
          u₀ (P.realise (A.b v) c_pt).val = (Q.realise (a_Q v) (j_v.hom c_pt)).val := by
    intro v hv
    obtain ⟨k, hk⟩ := hj (c_map v) hv.2
    let yv := decode P A.hol hg' L U_c hcompat (c_map v)
    have hyv1 : yv.1 = A.b v := intoOpen_val L ⟨y.1, ha⟩ hv.1.2
    have hqv : ∀ p : P.T, P.F.proj p = yv.1 →
        Pad.proj (res (P.toData A.hol) L) hg' U_c (q₀ p) = c_map v ∧
        forget (P.toData A.hol) hg' L U_c (q₀ p) = p := fun p hpp =>
      hq₀ v hv p (hpp.trans hyv1)
    obtain ⟨l, i_v, hi_v⟩ :=
      eval_descend P A.hol hg' L U_c hcompat hβ hfol (c_map v) yv rfl q₀ hqv Q (f (c_map v)) u k hk
    let j_v : MarkedCurve.Iso (dropAux (n := n) (P.obj yv.1).val)
        (dropAux (n := n) (Q.obj (a_Q v)).val) :=
      { hom := i_v.hom
        lift := i_v.lift
        hom_ν := i_v.hom_ν
        hom_mark := fun s => by
          have ho := remarkCurve_old (P.obj yv.1).val yv.2 l s
          have hm := i_v.hom_mark (finSumFinEquiv (.inl s))
          rw [finSumFinEquiv_apply_left] at ho hm
          exact (congrArg i_v.hom ho.symm).trans hm }
    exact iso_transport_base hyv1 j_v hi_v
  let U_Q : Par m × Q.T → X := fun vp =>
    if h : ∃ p_A : P.T, P.F.proj p_A = A.b vp.1 ∧ u₀ p_A = vp.2 then
      A.U (vp.1, Classical.choose h)
    else A.U (vp.1, p'.val)
  have hu₀_inj_fib : ∀ v ∈ O₁, ∀ p₁ p₂ : P.T,
      P.F.proj p₁ = A.b v → P.F.proj p₂ = A.b v → u₀ p₁ = u₀ p₂ → p₁ = p₂ := by
    intro v hv p₁ p₂ hp₁ hp₂ hu_eq
    obtain ⟨j_v, hj_v⟩ := hu₀_fib v hv
    let c₁ := (P.realise (A.b v)).symm ⟨p₁, hp₁⟩
    let c₂ := (P.realise (A.b v)).symm ⟨p₂, hp₂⟩
    have hc₁ : (P.realise (A.b v) c₁).val = p₁ :=
      congrArg Subtype.val ((P.realise (A.b v)).apply_symm_apply _)
    have hc₂ : (P.realise (A.b v) c₂).val = p₂ :=
      congrArg Subtype.val ((P.realise (A.b v)).apply_symm_apply _)
    have hq_eq : Q.realise (a_Q v) (j_v.hom c₁) = Q.realise (a_Q v) (j_v.hom c₂) :=
      Subtype.ext (by rw [← hj_v c₁, ← hj_v c₂, hc₁, hc₂, hu_eq])
    have hc_eq : c₁ = c₂ := j_v.hom.injective ((Q.realise (a_Q v)).injective hq_eq)
    rw [← hc₁, ← hc₂, hc_eq]
  have hUQ_eq : ∀ v ∈ O₁, ∀ p_A : P.T, P.F.proj p_A = A.b v →
      U_Q (v, u₀ p_A) = A.U (v, p_A) := by
    intro v hv p_A hp_A
    have hex : ∃ p' : P.T, P.F.proj p' = A.b v ∧ u₀ p' = u₀ p_A := ⟨p_A, hp_A, rfl⟩
    simp only [U_Q, dif_pos hex]
    have hch := Classical.choose_spec hex
    rw [hu₀_inj_fib v hv _ p_A hch.1 hp_A hch.2]
  have hu₀_c1 : ∀ p_A : P.T, P.F.proj p_A = a →
      ContMDiffAt 𝓘(ℝ, TotalModel g (n + A.ℓ)) 𝓘(ℝ, TotalModel g (n + 3)) 1 u₀ p_A := by
    intro p_A hp_A
    have hm : p_A ∈ L' := show P.F.proj p_A ∈ (L : Set P.B) by rw [hp_A]; exact ha'
    have hq_at : ContMDiffAt 𝓘(ℝ, TotalModel g (n + A.ℓ)) 𝓘(ℝ, TotalModel g (n + A.ℓ + 3)) 1 q₀ p_A := by
      have hid : ContMDiffAt 𝓘(ℝ, TotalModel g (n + A.ℓ)) 𝓘(ℝ, TotalModel g (n + A.ℓ)) 1 id p_A :=
        contMDiffAt_id
      have hconst : ContMDiffAt 𝓘(ℝ, TotalModel g (n + A.ℓ)) 𝓘(ℝ, Coord 3) 1
          (fun _ : P.T => (⟨0, h0⟩ : U_c)) p_A := contMDiffAt_const
      exact ((join_smooth (M := L') (totalChange hg' 3) U_c).contMDiffAt.of_le (by simp)).comp p_A
        ((intoOpen_smooth L' p' hid hm).prod_mk hconst)
    have hmem_S : q₀ p_A ∈ G.F.proj ⁻¹' S := by
      change G.F.proj (q₀ p_A) ∈ S
      rw [(hq₀ x₀ hx₀_O₁' p_A hp_A).1]
      exact hc_x₀_S
    exact ((contMDiffOn_real_of_hol_lift (hSo.preimage G.F.proj_continuous) hu).contMDiffAt
      ((hSo.preimage G.F.proj_continuous).mem_nhds hmem_S)).comp p_A hq_at
  obtain ⟨j₀, hj₀⟩ := hu₀_fib x₀ hx₀_O₁'
  have hQ_nodes : (Q.obj (a_Q x₀)).val.curve.nodes = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro q_pt
    obtain ⟨c_pt, rfl⟩ := j₀.hom.surjective q_pt
    have hnot : c_pt ∉ (dropAux (n := n) (P.obj (A.b x₀)).val).curve.nodes := by
      change c_pt ∉ (P.obj a).val.curve.nodes
      rw [A.no_nodes]
      exact not_mem_empty _
    exact (j₀.mem_nodes_iff c_pt).not.mpr hnot
  -- Step 4: Construct C¹ local extensions near each point of Q.F.fibre (a_Q x₀).
  have hloc_ext : ∀ p_Q : Q.F.fibre (a_Q x₀),
      ∃ (V_p : Set (Par m)) (W_p : Set Q.T) (G_p : Par m × Q.T → X),
        IsOpen V_p ∧ x₀ ∈ V_p ∧ IsOpen W_p ∧ p_Q.val ∈ W_p ∧
        ContMDiffOn (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + 3))) 𝓘(ℝ, V) 1 G_p (V_p ×ˢ W_p) ∧
        ∀ v ∈ V_p ∩ O₁, ∀ q ∈ W_p, Q.F.proj q = a_Q v → G_p (v, q) = U_Q (v, q) :=
    fun p_Q => local_extension_at_point P A.hol Q hQ.1 x₀ A.O O₁ A.b a_Q u₀ A.U U_Q
      A.op A.mem A.base (inter_subset_left.trans inter_subset_left) A.no_nodes hQ_nodes
      hu₀_c1 hu₀_fib j₀ hj₀ hUQ_eq A.ext p_Q
  choose V_p W_p G_p hVp_open hx₀_Vp hWp_open hpQ_Wp hGp_c1 hGp_eq using hloc_ext
  -- Step 5: Finite subcover of the compact central fibre Q.F.fibre (a_Q x₀).
  have hfibQ_comp : IsCompact (Q.F.fibre (a_Q x₀)) := Q.proper {a_Q x₀} isCompact_singleton
  obtain ⟨s_cov, hs_cov⟩ := hfibQ_comp.elim_finite_subcover W_p hWp_open
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hpQ_Wp ⟨q, hq⟩⟩)
  let W_cov : Set Q.T := ⋃ p ∈ s_cov, W_p p
  have hW_cov_open : IsOpen W_cov := isOpen_biUnion fun p _ => hWp_open p
  let φB_Q := chartAt (BaseModel g (n + 3)) (a_Q x₀)
  obtain ⟨r_ext, hr_ext_pos, hcb_ext_sub⟩ :=
    Metric.isOpen_iff.mp φB_Q.open_target (φB_Q (a_Q x₀)) (mem_chart_target _ (a_Q x₀))
  let K_B : Set Q.B := φB_Q.symm '' Metric.closedBall (φB_Q (a_Q x₀)) (r_ext / 2)
  have hcb_ext_tgt : Metric.closedBall (φB_Q (a_Q x₀)) (r_ext / 2) ⊆ φB_Q.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hcb_ext_sub
  have hKB_comp : IsCompact K_B :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (φB_Q.continuousOn_symm.mono hcb_ext_tgt)
  have hBad_comp : IsCompact ((Q.F.proj ⁻¹' K_B) \ W_cov) :=
    (Q.proper K_B hKB_comp).diff hW_cov_open
  have hBad_img_comp : IsCompact ((φB_Q ∘ Q.F.proj) '' ((Q.F.proj ⁻¹' K_B) \ W_cov)) := by
    refine hBad_comp.image_of_continuousOn ?_
    refine (φB_Q.continuousOn.comp Q.F.proj_continuous.continuousOn ?_).mono diff_subset
    rintro q ⟨z, hz, hzq⟩
    rw [← hzq]
    exact φB_Q.map_target (hcb_ext_tgt hz)
  have haQ_not_Bad : φB_Q (a_Q x₀) ∉ (φB_Q ∘ Q.F.proj) '' ((Q.F.proj ⁻¹' K_B) \ W_cov) := by
    rintro ⟨q, ⟨⟨z, hz, hzq⟩, hq_not⟩, hφ_eq⟩
    have hq_base : Q.F.proj q = a_Q x₀ := by
      have hsrc : Q.F.proj q ∈ φB_Q.source := hzq ▸ φB_Q.map_target (hcb_ext_tgt hz)
      exact φB_Q.injOn hsrc (mem_chart_source _ (a_Q x₀)) hφ_eq
    exact hq_not (hs_cov hq_base)
  obtain ⟨r_good, hr_good_pos, hr_good_disj⟩ :=
    Metric.isOpen_iff.mp hBad_img_comp.isClosed.isOpen_compl (φB_Q (a_Q x₀)) haQ_not_Bad
  let δ_ext : ℝ := min (r_ext / 2) r_good
  have hδ_ext_pos : 0 < δ_ext := lt_min (by linarith) hr_good_pos
  let U_ext : Set Q.B := φB_Q.symm '' Metric.ball (φB_Q (a_Q x₀)) δ_ext
  have hball_ext_tgt : Metric.ball (φB_Q (a_Q x₀)) δ_ext ⊆ φB_Q.target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hcb_ext_tgt
  have hU_ext_open : IsOpen U_ext :=
    φB_Q.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_ext_tgt
  have haQ_mem_Uext : a_Q x₀ ∈ U_ext :=
    ⟨φB_Q (a_Q x₀), Metric.mem_ball_self hδ_ext_pos, φB_Q.left_inv (mem_chart_source _ (a_Q x₀))⟩
  have hU_ext_fib : ∀ b ∈ U_ext, ∀ q : Q.T, Q.F.proj q = b → q ∈ W_cov := by
    rintro b ⟨z, hz, rfl⟩ q hq
    by_contra hnot
    have hq_KB : Q.F.proj q ∈ K_B := by
      rw [hq]
      exact ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hz), rfl⟩
    have hφ_q : φB_Q (Q.F.proj q) = z := by
      rw [hq, φB_Q.right_inv (hball_ext_tgt hz)]
    have hz_rgood : z ∈ Metric.ball (φB_Q (a_Q x₀)) r_good :=
      Metric.ball_subset_ball (min_le_right _ _) hz
    exact hr_good_disj hz_rgood ⟨q, ⟨hq_KB, hnot⟩, hφ_q⟩
  -- Step 6: Apply FibreTriv.exists_fibre_triv to Q at a_Q x₀.
  obtain ⟨U_triv, W_T, π_Q, hU_triv_open, haQ_mem_Utriv, hWT_open, hfib_WT,
      hπQ_c1, hπQ_central, hπQ_bij⟩ :=
    exists_fibre_triv Q hQ.1 (a_Q x₀) hQ_nodes
  -- Step 7: Assemble O_Q, r₀, iso₀, π_N, and U.
  let V_inter : Set (Par m) := ⋂ p ∈ s_cov, V_p p
  have hV_inter_open : IsOpen V_inter := isOpen_biInter_finset fun p _ => hVp_open p
  have hx₀_Vinter : x₀ ∈ V_inter := mem_iInter₂.mpr fun p _ => hx₀_Vp p
  let O_Q : Set (Par m) := O₁ ∩ V_inter ∩ a_Q ⁻¹' (U_ext ∩ U_triv)
  have hOQ_open : IsOpen O_Q := by
    have h1 : IsOpen (O₁ ∩ V_inter) := hO₁_isOpen.inter hV_inter_open
    have h2 : IsOpen (O₁ ∩ a_Q ⁻¹' (U_ext ∩ U_triv)) :=
      haQ_on.continuousOn.isOpen_inter_preimage hO₁_isOpen (hU_ext_open.inter hU_triv_open)
    have heq : O_Q = (O₁ ∩ V_inter) ∩ (O₁ ∩ a_Q ⁻¹' (U_ext ∩ U_triv)) := by
      ext v
      exact ⟨fun ⟨⟨hO, hV⟩, hU⟩ => ⟨⟨hO, hV⟩, ⟨hO, hU⟩⟩, fun ⟨⟨hO, hV⟩, ⟨_, hU⟩⟩ => ⟨⟨hO, hV⟩, hU⟩⟩
    rw [heq]
    exact h1.inter h2
  have hx₀_OQ : x₀ ∈ O_Q := ⟨⟨hx₀_O₁', hx₀_Vinter⟩, ⟨haQ_mem_Uext, haQ_mem_Utriv⟩⟩
  have hOQ_sub_O₁ : O_Q ⊆ O₁ := inter_subset_left.trans inter_subset_left
  have hOQ_sub_AO : O_Q ⊆ A.O := hOQ_sub_O₁.trans (inter_subset_left.trans inter_subset_left)
  have hOQ_sub_tgt : O_Q ⊆ e.target := hOQ_sub_AO.trans A.sub
  -- Central representative r₀ and iso₀.
  obtain ⟨r₀, h_r₀, hr₀_class, hr₀_smooth, _, hr₀_param, hr₀_u⟩ := A.rep x₀ A.mem
  have hr₀_class' : r₀.classOf = x.val := by
    rw [hr₀_class, e.left_inv A.source]
  let iso₀ : MarkedCurve.Iso r₀.val.domain (dropAux (n := n) (r := 3) (Q.obj (a_Q x₀)).val) :=
    h_r₀.trans j₀
  have hr₀_u_Q : ∀ c_pt, r₀.val.u c_pt = U_Q (x₀, (Q.realise (a_Q x₀) (iso₀.hom c_pt)).val) := by
    intro c_pt
    rw [hr₀_u c_pt]
    change A.U (x₀, (P.realise a (h_r₀.hom c_pt)).val) =
      U_Q (x₀, (Q.realise (a_Q x₀) (j₀.hom (h_r₀.hom c_pt))).val)
    rw [← hj₀ (h_r₀.hom c_pt), hUQ_eq x₀ hx₀_O₁' _ (P.realise a (h_r₀.hom c_pt)).property]
  -- Retraction π_N : Q.T → r₀.val.domain.curve.N.
  let π_N : Q.T → r₀.val.domain.curve.N := fun q => iso₀.lift.symm (π_Q q)
  have hπN_c1 : ContMDiffOn 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, ℂ) 1 π_N W_T :=
    (contMDiffOn_real_of_hol_lift isOpen_univ iso₀.lift.symm.contMDiff.contMDiffOn).comp
      hπQ_c1 (fun _ _ => mem_univ _)
  have hπN_central : ∀ c_pt : r₀.val.domain.curve.C,
      r₀.val.domain.curve.ν (π_N (Q.realise (a_Q x₀) (iso₀.hom c_pt)).val) = c_pt := by
    intro c_pt
    apply iso₀.hom.injective
    rw [iso₀.hom_ν]
    change (Q.obj (a_Q x₀)).val.curve.ν (iso₀.lift (iso₀.lift.symm (π_Q (Q.realise (a_Q x₀) (iso₀.hom c_pt)).val))) =
      iso₀.hom c_pt
    rw [iso₀.lift.apply_symm_apply, hπQ_central]
  have hπN_bij : ∀ v ∈ O_Q, Function.Bijective (fun q : Q.F.fibre (a_Q v) => π_N q.val) :=
    fun v hv => iso₀.lift.symm.bijective.comp (hπQ_bij (a_Q v) hv.2.2)
  -- Path-connected neighborhood U of x via an open ball in O_Q.
  obtain ⟨ε, hε_pos, hball_OQ⟩ := Metric.isOpen_iff.mp hOQ_open x₀ hx₀_OQ
  let B_x : Set (Par m) := Metric.ball x₀ ε
  let U : Set ↥(locus J β α) := e.symm '' B_x
  have hBx_sub_tgt : B_x ⊆ e.target := hball_OQ.trans hOQ_sub_tgt
  have hU_open : IsOpen U := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBx_sub_tgt
  have hx_U : x ∈ U := ⟨x₀, Metric.mem_ball_self hε_pos, e.left_inv A.source⟩
  have hU_path : IsPathConnected U :=
    ((convex_ball x₀ ε).isPathConnected (Metric.nonempty_ball.mpr hε_pos)).image'
      (e.continuousOn_symm.mono hBx_sub_tgt)
  have hU_sub : U ⊆ e.source := by
    rintro z ⟨v, hv, rfl⟩
    exact e.map_target (hBx_sub_tgt hv)
  have himg_sub : e '' U ⊆ O_Q := by
    rintro v ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    rw [e.right_inv (hBx_sub_tgt hw)]
    exact hball_OQ hw
  -- Assemble ThreeMarkChartFamily e x.
  refine ⟨{
    U := U
    U_nhds := hU_open.mem_nhds hx_U
    U_path := hU_path
    U_sub := hU_sub
    Q := Q
    hQ := hQ
    O_Q := O_Q
    isOpen_O_Q := hOQ_open
    mem_O_Q := hx₀_OQ
    O_Q_sub := hOQ_sub_tgt
    img_sub_O_Q := himg_sub
    a_Q := a_Q
    κ_Q := κ_Q
    U_Q := U_Q
    contMDiffOn_a_Q := haQ_on.mono hOQ_sub_O₁
    contDiffOn_κ_Q := fun φ => (A.coeff φ).mono hOQ_sub_AO
    rep_on := fun v hv => by
      obtain ⟨r, hr_iso, hr_class, hr_nodes, _, hr_param, hr_u⟩ := A.rep v (hOQ_sub_AO hv)
      obtain ⟨j_v, hj_v⟩ := hu₀_fib v (hOQ_sub_O₁ hv)
      refine ⟨r, hr_iso.trans j_v, hr_class, hr_nodes, hr_param, fun c_pt => ?_⟩
      rw [hr_u c_pt]
      change A.U (v, (P.realise (A.b v) (hr_iso.hom c_pt)).val) =
        U_Q (v, (Q.realise (a_Q v) (j_v.hom (hr_iso.hom c_pt))).val)
      rw [← hj_v (hr_iso.hom c_pt), hUQ_eq v (hOQ_sub_O₁ hv) _ (P.realise (A.b v) (hr_iso.hom c_pt)).property]
    extends_on := fun v hv p hp => by
      have hp_cov : p ∈ W_cov := hU_ext_fib (a_Q v) hv.2.1 p hp
      obtain ⟨p_0, hp0_s, hp_W⟩ := mem_iUnion₂.mp hp_cov
      have hv_V : v ∈ V_p p_0 := mem_iInter₂.mp hv.1.2 p_0 hp0_s
      refine ⟨V_p p_0 ×ˢ W_p p_0, G_p p_0, ⟨hv_V, hp_W⟩,
        (hVp_open p_0).prod (hWp_open p_0), hGp_c1 p_0, ?_⟩
      intro q hq hqO hqproj
      exact hGp_eq p_0 q.1 ⟨hq.1, hOQ_sub_O₁ hqO⟩ q.2 hq.2 hqproj
    r₀ := r₀
    r₀_class := hr₀_class'
    r₀_smooth := hr₀_smooth
    iso₀ := iso₀
    r₀_param := hr₀_param
    r₀_u := hr₀_u_Q
    W_T := W_T
    isOpen_W_T := hWT_open
    fibre_sub_W_T := fun v hv q hq => hfib_WT (a_Q v) hv.2.2 q hq
    π_N := π_N
    contMDiffOn_π_N := hπN_c1
    π_N_central := hπN_central
    π_N_bij := hπN_bij
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv
end
