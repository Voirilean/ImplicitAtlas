import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.VarySmoothOne
import ImplicitAtlas.Impl.Full.GW.LiftUniqueness.Main

/-!
Factored moving fibre identification for the linearized perturbation operator:
`exists_factored_single_lift` factors the moving lift `φ_d t z = Ψ_d z (w t)` where `Ψ_d`
is jointly `C^∞` in `(z, v) ∈ N × U_d` and `w : M.U → Coord d.r` is `C^1` with
`‖fderiv ℝ w 0 u‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open scoped ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

section FactoredLift

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

set_option maxHeartbeats 800000 in
/-- Factored moving fibre identification for a single thickening datum `d`:
`φ_d t z = Ψ_d z (w t)` where `Ψ_d` is jointly `C^∞` in `(z, v)` and `fderiv ℝ w 0 u`
is bounded by `C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))`. -/
theorem exists_factored_single_lift
    (hatlas : atlas.Holomorphic) (M : Model a k p) (c : Coordinates M)
    (d : ThickeningDatum g n atlas J) (hinc : d.incident a.domain a.u)
    (φ₀ : a.domain.curve.C → d.C) (hφ₀ : d.IsFibreIdentification a.domain a.u hinc φ₀)
    {R₁ : Set M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁)) :
    ∃ (R_d : Set M.U) (U_d : Set (Coord d.r)) (w : M.U → Coord d.r)
      (Ψ_d : a.domain.curve.C → Coord d.r → d.C) (C_w : ℝ),
      IsOpen R_d ∧ (0 : M.U) ∈ R_d ∧ R_d ⊆ R₁ ∧
      IsOpen U_d ∧ (0 : Coord d.r) ∈ U_d ∧
      w 0 = 0 ∧ (∀ t ∈ R_d, w t ∈ U_d) ∧ ContDiffOn ℝ (1 : ℕ) w R_d ∧
      0 ≤ C_w ∧ (∀ u : M.U, ‖fderiv ℝ w 0 u‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))) ∧
      (∀ z, Ψ_d z 0 = φ₀ z) ∧
      ContinuousOn (fun q : a.domain.curve.C × M.U => Ψ_d q.1 (w q.2)) (Set.univ ×ˢ R_d) ∧
      (∀ t ∈ R_d, movingIdentification d a.domain (vary c t) (fun z => Ψ_d z (w t))) ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Coord d.r)) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
        (fun q : a.domain.curve.N × Coord d.r => Ψ_d (a.domain.curve.ν q.1) q.2)
        (Set.univ ×ˢ U_d) := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨e₀, m₀, σ₀, ι₀, hφ₀_eq⟩ := hφ₀
  let z₀ : Fin d.r → a.domain.curve.N := fun j => branchAt a.domain (e₀.symm (σ₀ j)).val
  have hz₀_ν : ∀ j, a.domain.curve.ν (z₀ j) = (e₀.symm (σ₀ j)).val := fun j => branchAt_spec _ _
  have hz₀_mem : ∀ j, a.u (a.domain.curve.ν (z₀ j)) ∈ d.D.carrier := fun j => by
    rw [hz₀_ν]; exact (e₀.symm (σ₀ j)).property
  have hz₀_range : ∀ z : a.domain.curve.C, a.u z ∈ d.D.carrier →
      ∃ j, a.domain.curve.ν (z₀ j) = z := by
    intro z hz; refine ⟨σ₀⁻¹ (e₀ ⟨z, hz⟩), ?_⟩; rw [hz₀_ν]; simp
  obtain ⟨R₂, hR₂_open, h0R₂, hR₂_sub, x, hx0, hx_sm, hx_prop⟩ :=
    exists_moving_intersections (l := 1) M c d hinc z₀ hz₀_mem hz₀_range hR₁_open h0R₁ hvary
  have hstab : stableRange g (n + d.r) := markedRange_iff.mp d.range_ok
  let x_dm : StableClasses g (n + d.r) := DMcoarsePoint (markedRelation g (n + d.r)) (d.family.obj m₀)
  let P : CurvePatch g (n + d.r) := atlas.charts g (n + d.r) hstab x_dm
  have hP : WT.HolomorphicPatch P := hatlas g (n + d.r) hstab x_dm
  obtain ⟨b₀, hb₀_eq⟩ := atlas.covers g (n + d.r) hstab x_dm
  obtain ⟨e_mP⟩ : Nonempty (MarkedCurve.Iso (d.family.obj m₀).val (P.obj b₀).val) :=
    markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ (d.family.obj m₀) (P.obj b₀)).mp hb₀_eq.symm)
  let e_mP_aux : AuxiliaryIso (n := n) (d.family.obj m₀) (P.obj b₀) 1 :=
    { lift := e_mP.lift, hom := e_mP.hom, hom_ν := e_mP.hom_ν
      hom_mark := fun k => by simpa [reindex, auxIndex] using e_mP.hom_mark k }
  obtain ⟨f_loc, u_loc, hm₀_src, hf_loc0, hu_loc_src, hu_loc_tgt, _, _, _, hu_loc_symm_sm,
      hu_loc0, hu_loc_fib⟩ := (d.presentation x_dm).1 m₀ b₀ 1 e_mP_aux
  let ψ₀ : MarkedCurve.Iso (d.withIntersections hinc e₀) (reindex (n := n) (P.obj b₀).val σ₀) :=
    ι₀.trans { lift := e_mP.lift, hom := e_mP.hom, hom_ν := e_mP.hom_ν
               hom_mark := fun k => e_mP.hom_mark (auxIndex n σ₀ k) }
  obtain ⟨hψ₀_old, hψ₀_new⟩ := central_iso_marks d a.domain a.u hinc e₀ σ₀ z₀ hz₀_ν P b₀ ψ₀
  have hu_loc_φ₀ : ∀ z : a.domain.curve.C, u_loc (φ₀ z) = (P.realise b₀ (ψ₀.hom z)).val := fun z => by
    rw [hφ₀_eq z]; exact hu_loc0 (ι₀.hom z)
  have hP_real_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun z : a.domain.curve.N => (P.realise b₀ (ψ₀.hom (a.domain.curve.ν z))).val) :=
    realise_iso_smooth P hP b₀ ψ₀
  let y₀ : PatchLabels P d.r := ⟨b₀, fun j => ψ₀.hom (a.domain.curve.ν (z₀ j))⟩
  have hy₀_marks : newLabels (n := n) (ℓ := d.r) (P.obj b₀).val y₀.2 = (P.obj b₀).val.mark := by
    funext i
    obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective i
    cases k with
    | inl k => simp [newLabels, dropAux, finSumFinEquiv_apply_left]
    | inr j => simp [newLabels, finSumFinEquiv_apply_right, y₀, hψ₀_new]
  have hy₀_valid : valid (n := n) (ℓ := d.r) y₀ := by
    unfold valid; rw [hy₀_marks]; exact (P.obj b₀).val.legal
  have hmarked_y₀ : marked y₀ hy₀_valid = (P.obj b₀).val :=
    marked_self_eq y₀ hy₀_marks hy₀_valid
  obtain ⟨Vset, U, β_m, φ_disc, hb₀V, h0U, hβ_fix, hβ_fol, hφ_disc, hcompat⟩ :=
    Move.source (n := n) (ℓ := d.r) (r := d.r) P hP y₀ hy₀_valid
  let G := extended P hP hstab Vset U hcompat hβ_fol
  let c₀ : G.B := center (P.toData hP) hstab Vset U b₀ hb₀V h0U
  have hdec_c₀ : decode P hP hstab Vset U hcompat c₀ = y₀ :=
    read_tuple P hP hstab Vset U hcompat c₀ y₀ rfl (fun j => at_zero (P.toData hP) (hφ_disc j))
  have hcut_c₀ : cut P hP hstab Vset U hcompat c₀ = (P.obj b₀).val := by
    obtain ⟨hl, he⟩ := decoded P hP hstab Vset U hcompat hβ_fix c₀
    rw [← he]; simp only [hdec_c₀, hmarked_y₀]
  have hcut_stable : IsStable (markedRelation g (n + d.r)) (cut P hP hstab Vset U hcompat c₀) := by
    rw [hcut_c₀]; exact (P.obj b₀).property
  obtain ⟨R_patch, hR_versal, S_drop, f_drop, u_drop, hS_open, hc₀S, hf_drop_hol, hu_drop_hol,
      hdrop_fib⟩ := drop_locally_hol (n := n + d.r) (k := d.r) (m := n + d.r + d.r)
    (Move.count n d.r d.r) hstab G c₀ hcut_stable
  obtain ⟨i_c₀, hi_c₀⟩ := hdrop_fib c₀ hc₀S
  let i_RP : MarkedCurve.Iso (R_patch.obj (f_drop c₀)).val (P.obj b₀).val :=
    { lift := i_c₀.lift.symm, hom := i_c₀.hom.symm, hom_ν := i_c₀.symm.hom_ν
      hom_mark := fun k => (i_c₀.symm.hom_mark k).trans (eq_of_heq (by
        have h : ∀ {A B : MarkedCurve g (n + d.r)} (e : A = B), HEq (A.mark k) (B.mark k) := by
          rintro A _ rfl; rfl
        exact h hcut_c₀)) }
  obtain ⟨f_tr, u_tr, hfc₀_src, hf_tr0, hu_tr_src, hu_tr_tgt, hf_tr_hol, _, hu_tr_hol, _,
      hu_tr0, hu_tr_fib⟩ := hR_versal.2 P hP (f_drop c₀) b₀ i_RP
  let w : M.U → Coord d.r :=
    fun t j => (φ_disc j (P.realise b₀ (ψ₀.hom (a.domain.curve.ν (x t j)))).val).2
  have hw0 : w 0 = 0 := by
    funext j; simp only [w, hx0 j, Pi.zero_apply]; exact congrArg Prod.snd (hφ_disc j).2.1
  obtain ⟨R₃, hR₃_open, h0R₃, hR₃_sub, hw_sm⟩ :=
    moving_disc_coords (l := 1) P hP b₀ ψ₀.hom hP_real_sm z₀ φ_disc hφ_disc hR₂_open h0R₂ x hx0 hx_sm
  obtain ⟨C_w, hCw_nn, hw_deriv⟩ :=
    moving_disc_coords_deriv_bound M c d hinc hz₀_mem hR₁_open h0R₁ hvary hR₂_open h0R₂ hR₂_sub
      hx0 hx_sm (fun t ht j => ((hx_prop t ht).2.2 _).2 ⟨j, rfl⟩)
      P hP b₀ ψ₀.hom hP_real_sm φ_disc hφ_disc hR₃_open h0R₃ hw_sm
  let v_safe : Coord d.r → U := fun v => if h : v ∈ U then ⟨v, h⟩ else ⟨0, h0U⟩
  have hv_safe_eq : ∀ v ∈ (U : Set (Coord d.r)), (v_safe v : Coord d.r) = v := fun v hv => by
    have hv' : v ∈ U := hv
    simp [v_safe, hv']
  have hv_safe_sm : ContMDiffOn 𝓘(ℝ, Coord d.r) 𝓘(ℝ, Coord d.r) ∞ v_safe (U : Set (Coord d.r)) :=
    fun v hv => (contMDiffWithinAt_opens_iff U v_safe (U : Set (Coord d.r)) v).2
      (contMDiffWithinAt_id.congr (fun s hs => hv_safe_eq s hs) (hv_safe_eq v hv))
  let c_base_w : Coord d.r → G.B := fun v =>
    Pad.join (baseChange hstab d.r) U
      (⟨b₀, hb₀V⟩ : restrictBase (P.toData hP) (Vset : Set P.B) Vset.isOpen) (v_safe v)
  have hc_base_w0 : c_base_w 0 = c₀ := by simp only [c_base_w, v_safe, h0U, ↓reduceDIte]; rfl
  have hc_base_w_cont : ContinuousOn c_base_w (U : Set (Coord d.r)) :=
    (join_smooth (baseChange hstab d.r) U).continuous.comp_continuousOn
      (continuousOn_const.prod hv_safe_sm.continuousOn)
  have hUd_ev : ∀ᶠ v in 𝓝 (0 : Coord d.r), v ∈ (U : Set (Coord d.r)) ∧
      c_base_w v ∈ S_drop ∧ f_drop (c_base_w v) ∈ f_tr.source ∧
      f_tr (f_drop (c_base_w v)) ∈ f_loc.target := by
    have hc0 : ContinuousAt c_base_w 0 := hc_base_w_cont.continuousAt (U.isOpen.mem_nhds h0U)
    have h1 := hc0.eventually (hS_open.mem_nhds (hc_base_w0.symm ▸ hc₀S))
    have hfd0 : ContinuousAt (f_drop ∘ c_base_w) 0 :=
      (hf_drop_hol.continuousOn.continuousAt (hS_open.mem_nhds (hc_base_w0.symm ▸ hc₀S))).comp hc0
    have h2 := hfd0.eventually (f_tr.open_source.mem_nhds (by simpa [hc_base_w0] using hfc₀_src))
    have hft0 : ContinuousAt (f_tr ∘ f_drop ∘ c_base_w) 0 :=
      (f_tr.continuousAt (by simpa [hc_base_w0] using hfc₀_src)).comp hfd0
    have h0loc : f_tr (f_drop (c_base_w 0)) ∈ f_loc.target := by
      rw [hc_base_w0, hf_tr0, ← hf_loc0]; exact f_loc.map_source hm₀_src
    have h3 := hft0.eventually (f_loc.open_target.mem_nhds h0loc)
    filter_upwards [U.isOpen.mem_nhds h0U, h1, h2, h3] with v hv0 hv1 hv2 hv3
    exact ⟨hv0, hv1, hv2, hv3⟩
  obtain ⟨U_d, hUd_sub, hUd_open, h0Ud⟩ := _root_.mem_nhds_iff.1 hUd_ev
  let q_tot_w : Coord d.r → a.domain.curve.C → G.T := fun v z =>
    Pad.join (totalChange hstab d.r) U
      (⟨(P.realise b₀ (ψ₀.hom z)).val, by
        change P.F.proj (P.realise b₀ (ψ₀.hom z)).val ∈ (Vset : Set P.B)
        rw [(P.realise b₀ (ψ₀.hom z)).property]; exact hb₀V⟩ :
        restrictTotal (P.toData hP) (Vset : Set P.B) Vset.isOpen)
      (v_safe v)
  let Ψ_d : a.domain.curve.C → Coord d.r → d.C := fun z v =>
    u_loc.symm (u_tr (u_drop (q_tot_w v z)))
  have hq_real : ∀ v ∈ U_d, ∀ z : a.domain.curve.C,
      q_tot_w v z = (G.realise (c_base_w v) (ψ₀.hom z)).val := by
    intro v hv z
    apply determined P hP hstab Vset U
    · have hproj : Pad.proj (res (P.toData hP) Vset) hstab U (q_tot_w v z) = c_base_w v := by
        apply congrArg (fun b => Pad.join (baseChange hstab d.r) U b (v_safe v))
        exact Subtype.ext (P.realise b₀ (ψ₀.hom z)).property
      exact hproj.trans (G.realise (c_base_w v) (ψ₀.hom z)).property.symm
    · rfl
  have hq_proj : ∀ v ∈ U_d, ∀ z : a.domain.curve.C, G.F.proj (q_tot_w v z) = c_base_w v :=
    fun v hv z => by rw [hq_real v hv z]; exact (G.realise (c_base_w v) (ψ₀.hom z)).property
  have hudrop_src : ∀ v ∈ U_d, ∀ z : a.domain.curve.C, u_drop (q_tot_w v z) ∈ u_tr.source := by
    intro v hv z; rw [hu_tr_src, hq_real v hv z]
    obtain ⟨i_t, hi_t⟩ := hdrop_fib (c_base_w v) (hUd_sub hv).2.1
    rw [hi_t (ψ₀.hom z)]
    change R_patch.F.proj (R_patch.realise (f_drop (c_base_w v)) _).val ∈ f_tr.source
    rw [(R_patch.realise _ _).property]; exact (hUd_sub hv).2.2.1
  have hutr_tgt : ∀ v ∈ U_d, ∀ z : a.domain.curve.C, u_tr (u_drop (q_tot_w v z)) ∈ u_loc.target := by
    intro v hv z; rw [hu_loc_tgt, hq_real v hv z]
    obtain ⟨i_t, hi_t⟩ := hdrop_fib (c_base_w v) (hUd_sub hv).2.1
    obtain ⟨i_tr, hi_tr⟩ := hu_tr_fib (f_drop (c_base_w v)) (hUd_sub hv).2.2.1
    rw [hi_t (ψ₀.hom z), hi_tr (i_t.hom (ψ₀.hom z))]
    change P.F.proj (P.realise (f_tr (f_drop (c_base_w v))) _).val ∈ f_loc.target
    rw [(P.realise _ _).property]; exact (hUd_sub hv).2.2.2
  have hΨ_zero : ∀ z, Ψ_d z 0 = φ₀ z := by
    intro z; simp only [Ψ_d]
    have hq0 : q_tot_w 0 z = (G.realise c₀ (ψ₀.hom z)).val := by
      apply determined P hP hstab Vset U
      · exact (hq_proj 0 h0Ud z).trans (hc_base_w0.trans (G.realise c₀ (ψ₀.hom z)).property.symm)
      · rfl
    rw [hq0, hi_c₀ (ψ₀.hom z), hu_tr0 (i_c₀.hom (ψ₀.hom z))]
    have hinv : i_RP.hom (i_c₀.hom (ψ₀.hom z)) = ψ₀.hom z := i_c₀.hom.symm_apply_apply _
    rw [hinv, ← hu_loc_φ₀ z]; apply u_loc.left_inv; rw [hu_loc_src, hφ₀_eq z]
    change d.family.F.proj (d.family.realise m₀ (ι₀.hom z)).val ∈ f_loc.source
    rw [(d.family.realise m₀ _).property]; exact hm₀_src
  have hΨ_sm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Coord d.r)) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun q : a.domain.curve.N × Coord d.r => Ψ_d (a.domain.curve.ν q.1) q.2)
      (Set.univ ×ˢ U_d) := by
    have h1 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Coord d.r)) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
        (fun q : a.domain.curve.N × Coord d.r =>
          (⟨(P.realise b₀ (ψ₀.hom (a.domain.curve.ν q.1))).val, by
            change P.F.proj (P.realise b₀ (ψ₀.hom (a.domain.curve.ν q.1))).val ∈ (Vset : Set P.B)
            rw [(P.realise b₀ _).property]; exact hb₀V⟩ :
            restrictTotal (P.toData hP) (Vset : Set P.B) Vset.isOpen)) := fun q =>
      (contMDiffWithinAt_opens_iff (restrictTotal (P.toData hP) (Vset : Set P.B) Vset.isOpen) _ univ q).2
        (hP_real_sm.comp contMDiff_fst q)
    have h2 : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Coord d.r)) 𝓘(ℝ, Coord d.r) ∞
        (fun q : a.domain.curve.N × Coord d.r => v_safe q.2) (Set.univ ×ˢ U_d) :=
      (hv_safe_sm.mono fun v hv => (hUd_sub hv).1).comp contMDiff_snd.contMDiffOn (fun q hq => hq.2)
    have hq_sm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Coord d.r)) 𝓘(ℝ, TotalModel g (n + d.r + d.r)) ∞
        (fun q : a.domain.curve.N × Coord d.r => q_tot_w q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ U_d) :=
      ((join_smooth (totalChange hstab d.r) U).contMDiffOn (s := univ)).comp
        ((h1.contMDiffOn (s := Set.univ ×ˢ U_d)).prod_mk h2) (fun _ _ => mem_univ _)
    have hud_sm := (contMDiffOn_real_of_complex hu_drop_hol).comp hq_sm fun q hq => by
      change G.F.proj (q_tot_w q.2 (a.domain.curve.ν q.1)) ∈ S_drop
      rw [hq_proj q.2 hq.2 _]; exact (hUd_sub hq.2).2.1
    have hut_sm := (contMDiffOn_real_of_complex hu_tr_hol).comp hud_sm fun q hq =>
      hudrop_src q.2 hq.2 _
    exact hu_loc_symm_sm.comp hut_sm fun q hq => hutr_tgt q.2 hq.2 _
  let R_d : Set M.U := R₃ ∩ w ⁻¹' U_d
  have hRd_open : IsOpen R_d := hw_sm.continuousOn.isOpen_inter_preimage hR₃_open hUd_open
  have h0Rd : (0 : M.U) ∈ R_d := ⟨h0R₃, by change w 0 ∈ U_d; rw [hw0]; exact h0Ud⟩
  have hΨ_cont : ContinuousOn (fun q : a.domain.curve.C × M.U => Ψ_d q.1 (w q.2))
      (Set.univ ×ˢ R_d) := by
    have h1 : Continuous (fun z : a.domain.curve.C =>
        (⟨(P.realise b₀ (ψ₀.hom z)).val, by
          change P.F.proj (P.realise b₀ (ψ₀.hom z)).val ∈ (Vset : Set P.B)
          rw [(P.realise b₀ (ψ₀.hom z)).property]; exact hb₀V⟩ :
          restrictTotal (P.toData hP) (Vset : Set P.B) Vset.isOpen)) :=
      (continuous_subtype_val.comp
        ((P.realise b₀).continuous.comp (markedCurve_iso_continuous ψ₀))).subtype_mk _
    have h2 : ContinuousOn (fun t : M.U => v_safe (w t)) R_d :=
      hv_safe_sm.continuousOn.comp (hw_sm.continuousOn.mono inter_subset_left)
        fun t ht => (hUd_sub ht.2).1
    have hq_cont : ContinuousOn (fun q : a.domain.curve.C × M.U => q_tot_w (w q.2) q.1)
        (Set.univ ×ˢ R_d) :=
      (join_smooth (totalChange hstab d.r) U).continuous.comp_continuousOn
        ((h1.continuousOn.comp continuousOn_fst (mapsTo_univ _ _)).prod
          (h2.comp continuousOn_snd (fun q hq => hq.2)))
    have hud_c := hu_drop_hol.continuousOn.comp hq_cont fun q hq => by
      change G.F.proj (q_tot_w (w q.2) q.1) ∈ S_drop
      rw [hq_proj (w q.2) hq.2.2 _]; exact (hUd_sub hq.2.2).2.1
    have hut_c := hu_tr_hol.continuousOn.comp hud_c fun q hq => hudrop_src (w q.2) hq.2.2 _
    exact hu_loc_symm_sm.continuousOn.comp hut_c fun q hq => hutr_tgt (w q.2) hq.2.2 _
  refine ⟨R_d, U_d, w, Ψ_d, C_w, hRd_open, h0Rd,
    fun t ht => hR₂_sub (hR₃_sub t ht.1).1, hUd_open, h0Ud, hw0, fun t ht => ht.2,
    hw_sm.mono inter_subset_left, hCw_nn, hw_deriv, hΨ_zero, hΨ_cont, fun t ht => ?_, hΨ_sm⟩
  have ht2 : t ∈ R₂ := (hR₃_sub t ht.1).1
  obtain ⟨hbdry, htrans, hcar_iff⟩ := hx_prop t ht2
  refine ⟨hbdry, htrans, ?_⟩
  let m_t : d.M := f_loc.symm (f_tr (f_drop (c_base_w (w t))))
  have hm_src : m_t ∈ f_loc.source := f_loc.map_target (hUd_sub ht.2).2.2.2
  have hfm : f_loc m_t = f_tr (f_drop (c_base_w (w t))) :=
    f_loc.right_inv (hUd_sub ht.2).2.2.2
  obtain ⟨i_drop, hi_drop⟩ := hdrop_fib (c_base_w (w t)) (hUd_sub ht.2).2.1
  obtain ⟨i_tr, hi_tr⟩ := hu_tr_fib (f_drop (c_base_w (w t))) (hUd_sub ht.2).2.2.1
  obtain ⟨τ, i_loc, hi_loc⟩ := hu_loc_fib m_t hm_src
  let i_loc_P : MarkedCurve.Iso (d.family.obj m_t).val
      (reindex (n := n) (P.obj (f_tr (f_drop (c_base_w (w t))))).val τ) := hfm ▸ i_loc
  by_cases hC : Nonempty a.domain.curve.C
  swap
  · have hEmpty : IsEmpty a.domain.curve.C := not_nonempty_iff.mp hC
    have hEmptyN : IsEmpty a.domain.curve.N := Function.isEmpty a.domain.curve.ν
    have hEmptyD : IsEmpty (d.family.obj m_t).val.curve.C :=
      ⟨fun z => hC ⟨ψ₀.hom.symm (i_drop.hom.symm (i_tr.hom.symm (i_loc_P.hom z)))⟩⟩
    exact ⟨m_t,
      { lift := (ψ₀.lift.trans (i_drop.lift.trans i_tr.lift)).trans i_loc_P.lift.symm
        hom := (ψ₀.hom.trans (i_drop.hom.trans i_tr.hom)).trans i_loc_P.hom.symm
        hom_ν := fun z => hEmptyN.elim z
        hom_mark := fun k => hEmptyD.elim ((dropAux (d.family.obj m_t).val).mark k) },
      fun z => hEmpty.elim z, fun z => hEmpty.elim z⟩
  obtain ⟨z_any⟩ := hC
  let y_t : PatchLabels P d.r := ⟨b₀, fun j => ψ₀.hom (a.domain.curve.ν (x t j))⟩
  have hdec_t : decode P hP hstab Vset U hcompat (c_base_w (w t)) = y_t := by
    apply read_tuple P hP hstab Vset U hcompat (c_base_w (w t)) y_t rfl
    intro j
    have hsrc := (hR₃_sub t ht.1).2 j
    have hcoord : coord (P.toData hP) hstab Vset U (c_base_w (w t)) j = w t j := by
      change (v_safe (w t) : Coord d.r) j = w t j; rw [hv_safe_eq (w t) (hUd_sub ht.2).1]
    rw [hcoord]
    have hproj : (P.toData hP).F.proj (P.realise b₀ (ψ₀.hom (a.domain.curve.ν (x t j)))).val = b₀ :=
      (P.realise b₀ _).property
    have hat := at_source (P.toData hP) (hφ_disc j) hsrc; rw [hproj] at hat; exact hat
  let q_t : P.T → T (P.toData hP) hstab Vset U := fun p =>
    if hp : P.F.proj p ∈ (Vset : Set P.B) then
      Pad.join (totalChange hstab d.r) U
        (⟨p, hp⟩ : restrictTotal (P.toData hP) (Vset : Set P.B) Vset.isOpen) (v_safe (w t))
    else q_tot_w (w t) z_any
  obtain ⟨hl_t, j_drop, hj_drop⟩ :=
    eval_descend P hP hstab Vset U hcompat hβ_fix hβ_fol (c_base_w (w t)) y_t hdec_t q_t
      (fun p hp => by
        have hpV : P.F.proj p ∈ (Vset : Set P.B) := hp.symm ▸ hb₀V
        simp only [q_t, hpV, ↓reduceDIte]
        exact ⟨congrArg (fun b => Pad.join (baseChange hstab d.r) U b (v_safe (w t))) (Subtype.ext hp),
               rfl⟩)
      R_patch (f_drop (c_base_w (w t))) u_drop i_drop hi_drop
  obtain ⟨f_t, hf_eq, hf_car⟩ :=
    moving_lift_fiber_check d a.domain a.u (vary c t) hinc e₀ P b₀
      (f_tr (f_drop (c_base_w (w t)))) m_t ψ₀ hψ₀_old (x t) hcar_iff hl_t R_patch
      (f_drop (c_base_w (w t))) j_drop i_tr i_loc_P (fun z => Ψ_d z (w t)) (fun z => by
        have hq_eq : q_t (P.realise b₀ (ψ₀.hom z)).val = q_tot_w (w t) z := by
          have hpV : P.F.proj (P.realise b₀ (ψ₀.hom z)).val ∈ (Vset : Set P.B) := by
            rw [(P.realise b₀ _).property]; exact hb₀V
          simp only [q_t, hpV, ↓reduceDIte, q_tot_w]
        have hcomp : u_loc (d.family.realise m_t
            (i_loc_P.hom.symm (i_tr.hom (j_drop.hom (ψ₀.hom z))))).val =
            u_tr (u_drop (q_tot_w (w t) z)) := by
          rw [hi_loc _, ← hq_eq, hj_drop (ψ₀.hom z), hi_tr (j_drop.hom (ψ₀.hom z)),
              realise_cast_eq P hfm i_loc _, i_loc_P.hom.apply_symm_apply _]
        have hsrc_z : (d.family.realise m_t
            (i_loc_P.hom.symm (i_tr.hom (j_drop.hom (ψ₀.hom z))))).val ∈ u_loc.source := by
          rw [hu_loc_src]
          change d.family.F.proj (d.family.realise m_t _).val ∈ f_loc.source
          rw [(d.family.realise m_t _).property]; exact hm_src
        exact ((u_loc.left_inv hsrc_z).symm.trans (congrArg u_loc.symm hcomp)).symm)
  exact ⟨m_t, f_t, hf_eq, hf_car⟩

end FactoredLift

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
