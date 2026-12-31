import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.HolomorphicDrop
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Evaluation
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityHighOrder

/-!
# Helper lemmas for smooth curve remarking

Provides continuity of `MarkedCurve.Iso.hom`, self-remarking identity, transport of
`CurvePatch.realise` along base equalities, the `C^{max 1 l}` smoothness of moving disc
coordinates `w : M.U → Coord d.r`, and the fibre-wise `movingIdentification` verification.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open scoped ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

/-- The underlying map `ψ.hom` of a marked-curve isomorphism is continuous. -/
theorem markedCurve_iso_continuous {g m : ℕ} {A B : MarkedCurve g m} (ψ : MarkedCurve.Iso A B) :
    Continuous ψ.hom := by
  rw [A.curve.isQuotientMap.continuous_iff]
  have hcomp : ψ.hom ∘ A.curve.ν = B.curve.ν ∘ ψ.lift := by
    funext z; exact ψ.hom_ν z
  rw [hcomp]
  exact B.curve.isQuotientMap.continuous.comp ψ.lift.contMDiff.continuous

private theorem markedCurve_eq_of_mark {g m : ℕ} (C : MarkedCurve g m)
    (f : Fin m → C.curve.C) (hf : f = C.mark) (hl : _) :
    ({ curve := C.curve, mark := f, legal := hl, genus_eq := C.genus_eq } : MarkedCurve g m) = C := by
  subst hf; rfl

/-- If the new labels coincide with the original markings, `marked y₀` equals `(P.obj y₀.1).val`. -/
theorem marked_self_eq {g n ℓ : ℕ} {P : CurvePatch g (n + ℓ)}
    (y₀ : PatchLabels P ℓ)
    (hy₀_marks : newLabels (n := n) (ℓ := ℓ) (P.obj y₀.1).val y₀.2 = (P.obj y₀.1).val.mark)
    (hy₀_valid : valid (n := n) (ℓ := ℓ) y₀) :
    marked y₀ hy₀_valid = (P.obj y₀.1).val :=
  markedCurve_eq_of_mark (P.obj y₀.1).val _ hy₀_marks hy₀_valid

/-- Transport of `P.realise` along a base-point equality `a = b`. -/
theorem realise_cast_eq {g n r : ℕ} (P : CurvePatch g (n + r)) {a b : P.B} (h : a = b)
    {A : MarkedCurve g (n + r)} {τ : Equiv.Perm (Fin r)}
    (i : MarkedCurve.Iso A (reindex (n := n) (P.obj a).val τ)) (z : A.curve.C) :
    (P.realise a (i.hom z)).val =
      (P.realise b ((show MarkedCurve.Iso A (reindex (n := n) (P.obj b).val τ) from h ▸ i).hom z)).val := by
  cases h; rfl

/-- Smooth moving disc coordinates `w : U_param → Coord r` extracted from moving branches `x`. -/
theorem moving_disc_coords
    {g n r l : ℕ} {U_param : Type} [NormedAddCommGroup U_param] [NormedSpace ℝ U_param]
    {A : MarkedCurve g n}
    (P : CurvePatch g (n + r)) (hP : WT.HolomorphicPatch P)
    (b₀ : P.B) (ψ : A.curve.C → (P.obj b₀).val.curve.C)
    (hP_real_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) ∞
      (fun z : A.curve.N => (P.realise b₀ (ψ (A.curve.ν z))).val))
    (z₀ : Fin r → A.curve.N)
    (φ_disc : Fin r → PartialHomeomorph P.T (BaseModel g (n + r) × ℂ))
    (hφ_disc : ∀ j : Fin r,
      disc (P.toData hP) b₀ (P.realise b₀ (ψ (A.curve.ν (z₀ j)))).val (φ_disc j))
    {R₂ : Set U_param} (hR₂_open : IsOpen R₂) (h0R₂ : (0 : U_param) ∈ R₂)
    (x : U_param → Fin r → A.curve.N)
    (hx0 : ∀ j, x 0 j = z₀ j)
    (hx_sm : ∀ j, ContMDiffOn 𝓘(ℝ, U_param) 𝓘(ℝ, ℂ) (max 1 l : ℕ) (fun t => x t j) R₂) :
    ∃ R₃ : Set U_param,
      IsOpen R₃ ∧ (0 : U_param) ∈ R₃ ∧
      (∀ t ∈ R₃, t ∈ R₂ ∧
        ∀ j, (P.realise b₀ (ψ (A.curve.ν (x t j)))).val ∈ (φ_disc j).source) ∧
      ContDiffOn ℝ (max 1 l : ℕ)
        (fun t j => (φ_disc j (P.realise b₀ (ψ (A.curve.ν (x t j)))).val).2) R₃ := by
  have hR_disc_ev : ∀ᶠ t in 𝓝 (0 : U_param), t ∈ R₂ ∧
      ∀ j, (P.realise b₀ (ψ (A.curve.ν (x t j)))).val ∈ (φ_disc j).source := by
    have h_each : ∀ j : Fin r, ∀ᶠ t in 𝓝 (0 : U_param),
        (P.realise b₀ (ψ (A.curve.ν (x t j)))).val ∈ (φ_disc j).source := by
      intro j
      have hc : ContinuousAt (fun t : U_param =>
          (P.realise b₀ (ψ (A.curve.ν (x t j)))).val) 0 :=
        hP_real_sm.continuous.continuousAt.comp
          ((hx_sm j).continuousOn.continuousAt (hR₂_open.mem_nhds h0R₂))
      have h0mem : (P.realise b₀ (ψ (A.curve.ν (x 0 j)))).val ∈ (φ_disc j).source := by
        rw [hx0 j]; exact (hφ_disc j).1
      exact hc.eventually ((φ_disc j).open_source.mem_nhds h0mem)
    exact Filter.Eventually.and (hR₂_open.mem_nhds h0R₂) (eventually_all.2 h_each)
  obtain ⟨R₃, hR₃_sub, hR₃_open, h0R₃⟩ := eventually_nhds_iff.1 hR_disc_ev
  refine ⟨R₃, hR₃_open, h0R₃, hR₃_sub, ?_⟩
  rw [contDiffOn_pi]
  intro j
  have hcomp1 : ContMDiffOn 𝓘(ℝ, U_param) 𝓘(ℝ, TotalModel g (n + r)) (max 1 l : ℕ)
      (fun t : U_param => (P.realise b₀ (ψ (A.curve.ν (x t j)))).val) R₃ :=
    ((hP_real_sm.contMDiffOn (s := univ)).of_le (WithTop.coe_le_coe.2 le_top)).comp
      ((hx_sm j).mono fun t ht => (hR₃_sub t ht).1) (fun _ _ => mem_univ _)
  have hφ_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, BaseModel g (n + r) × ℂ) ∞
      (φ_disc j) (φ_disc j).source :=
    contMDiffOn_real_of_complex (hφ_disc j).2.2.1
  have hcomp2 : ContMDiffOn 𝓘(ℝ, U_param) 𝓘(ℝ, BaseModel g (n + r) × ℂ) (max 1 l : ℕ)
      (fun t : U_param => φ_disc j (P.realise b₀ (ψ (A.curve.ν (x t j)))).val) R₃ :=
    (hφ_sm.of_le (WithTop.coe_le_coe.2 le_top)).comp hcomp1 (fun t ht => (hR₃_sub t ht).2 j)
  exact contMDiffOn_iff_contDiffOn.1
    (((contDiff_snd.contMDiff.contMDiffOn (s := univ)).of_le (WithTop.coe_le_coe.2 le_top)).comp
      hcomp2 (fun _ _ => mem_univ _))

/-- Smoothness of `z ↦ (P.realise b₀ (ψ₀.hom (A_int.curve.ν z))).val` on the normalization. -/
lemma realise_iso_smooth
    {g n r : ℕ} (P : CurvePatch g (n + r)) (hP : WT.HolomorphicPatch P) (b₀ : P.B)
    {A_int : MarkedCurve g (n + r)} {σ₀ : Equiv.Perm (Fin r)}
    (ψ₀ : MarkedCurve.Iso A_int (reindex (n := n) (P.obj b₀).val σ₀)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) ∞
      (fun z : A_int.curve.N => (P.realise b₀ (ψ₀.hom (A_int.curve.ν z))).val) := by
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + r)) ω
      (fun z : A_int.curve.N => (P.realise b₀ (ψ₀.hom (A_int.curve.ν z))).val) := by
    have heq : (fun z : A_int.curve.N => (P.realise b₀ (ψ₀.hom (A_int.curve.ν z))).val) =
        fun z => ((P.geom.norm b₀).ν (P.norm b₀ (ψ₀.lift z))).val := by
      funext z
      rw [ψ₀.hom_ν z]
      exact congrArg Subtype.val (P.descent b₀ (ψ₀.lift z))
    rw [heq]; exact (hP b₀).comp ((P.norm b₀).contMDiff.comp ψ₀.lift.contMDiff)
  exact fun z => contMDiffOn_real_of_complex hhol.contMDiffOn z (mem_univ z)

/-- Old and new marking images under the central DM chart isomorphism `ψ₀`. -/
lemma central_iso_marks
    {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M_symp : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M_symp}
    (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n) (u : A.curve.C → X)
    (hinc : d.incident A u) (e₀ : {z : A.curve.C // u z ∈ d.D.carrier} ≃ Fin d.r)
    (σ₀ : Equiv.Perm (Fin d.r)) (z₀ : Fin d.r → A.curve.N)
    (hz₀_ν : ∀ j, A.curve.ν (z₀ j) = (e₀.symm (σ₀ j)).val)
    (P : CurvePatch g (n + d.r)) (b₀ : P.B)
    (ψ₀ : MarkedCurve.Iso (d.withIntersections hinc e₀) (reindex (n := n) (P.obj b₀).val σ₀)) :
    (∀ k : Fin n, ψ₀.hom (A.mark k) = (P.obj b₀).val.mark (Fin.castAdd d.r k)) ∧
    (∀ j : Fin d.r, ψ₀.hom (A.curve.ν (z₀ j)) = (P.obj b₀).val.mark (Fin.natAdd n j)) := by
  refine ⟨fun k => ?_, fun j => ?_⟩
  · have h := ψ₀.hom_mark (Fin.castAdd d.r k)
    have hl : (d.withIntersections hinc e₀).mark (Fin.castAdd d.r k) = A.mark k := by
      simp [ThickeningDatum.withIntersections]
    have hr : auxIndex n σ₀ (Fin.castAdd d.r k) = Fin.castAdd d.r k := by
      rw [← finSumFinEquiv_apply_left, auxIndex_apply]; rfl
    rw [hl] at h; simpa [reindex, hr] using h
  · have h := ψ₀.hom_mark (Fin.natAdd n (σ₀ j))
    have hl : (d.withIntersections hinc e₀).mark (Fin.natAdd n (σ₀ j)) = A.curve.ν (z₀ j) := by
      rw [hz₀_ν j]; simp [ThickeningDatum.withIntersections, ThickeningDatum.extra]; rfl
    have hr : auxIndex n σ₀ (Fin.natAdd n (σ₀ j)) = Fin.natAdd n j := by
      rw [← finSumFinEquiv_apply_right, auxIndex_apply]; simp
    rw [hl] at h; simpa [reindex, hr] using h

/-- Fibre-wise verification of the isomorphism and intersection matching for a moving lift. -/
theorem moving_lift_fiber_check
    {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M_symp : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M_symp}
    (d : ThickeningDatum g n atlas J)
    (A : MarkedCurve g n) (u₀ u : A.curve.C → X)
    (hinc : d.incident A u₀) (e₀ : {z : A.curve.C // u₀ z ∈ d.D.carrier} ≃ Fin d.r)
    (P : CurvePatch g (n + d.r)) (b₀ b_t : P.B) (m_t : d.M)
    {τ : Equiv.Perm (Fin d.r)} {σ₀ : Equiv.Perm (Fin d.r)}
    (ψ₀ : MarkedCurve.Iso (d.withIntersections hinc e₀) (reindex (n := n) (P.obj b₀).val σ₀))
    (hψ₀_old : ∀ k : Fin n, ψ₀.hom (A.mark k) = (P.obj b₀).val.mark (Fin.castAdd d.r k))
    (x_t : Fin d.r → A.curve.N)
    (hcar_iff : ∀ z : A.curve.C, u z ∈ d.D.carrier ↔ ∃ j, A.curve.ν (x_t j) = z)
    (hl_t : valid (n := n) (ℓ := d.r)
      (⟨b₀, fun j => ψ₀.hom (A.curve.ν (x_t j))⟩ : PatchLabels P d.r))
    (R_patch : CurvePatch g (n + d.r)) (r_t : R_patch.B)
    (j_drop : MarkedCurve.Iso
      (marked (⟨b₀, fun j => ψ₀.hom (A.curve.ν (x_t j))⟩ : PatchLabels P d.r) hl_t)
      (R_patch.obj r_t).val)
    (i_tr : MarkedCurve.Iso (R_patch.obj r_t).val (P.obj b_t).val)
    (i_loc_P : MarkedCurve.Iso (d.family.obj m_t).val (reindex (n := n) (P.obj b_t).val τ))
    (φ_t : A.curve.C → d.C)
    (hφ_eq : ∀ z : A.curve.C, φ_t z =
      (d.family.realise m_t (i_loc_P.hom.symm (i_tr.hom (j_drop.hom (ψ₀.hom z))))).val) :
    ∃ (f_t : MarkedCurve.Iso A (dropAux (n := n) (r := d.r) (d.family.obj m_t).val)),
      (∀ z : A.curve.C, φ_t z = (d.family.realise m_t (f_t.hom z)).val) ∧
      (∀ z : A.curve.C, u z ∈ d.D.carrier ↔
        ∃ j : Fin d.r, f_t.hom z = (d.family.obj m_t).val.mark (Fin.natAdd n j)) := by
  let f_t : MarkedCurve.Iso A (dropAux (n := n) (r := d.r) (d.family.obj m_t).val) :=
    { lift := (ψ₀.lift.trans (j_drop.lift.trans i_tr.lift)).trans i_loc_P.lift.symm
      hom := (ψ₀.hom.trans (j_drop.hom.trans i_tr.hom)).trans i_loc_P.hom.symm
      hom_ν := fun z => by
        dsimp only [Equiv.trans_apply]
        change i_loc_P.hom.symm (i_tr.hom (j_drop.hom (ψ₀.hom ((d.withIntersections hinc e₀).curve.ν z)))) = _
        rw [ψ₀.hom_ν]
        change i_loc_P.hom.symm (i_tr.hom (j_drop.hom ((marked _ hl_t).curve.ν (ψ₀.lift z)))) = _
        rw [j_drop.hom_ν, i_tr.hom_ν]
        exact i_loc_P.symm.hom_ν _
      hom_mark := fun k => by
        dsimp only [Equiv.trans_apply, dropAux]
        have h1 : ψ₀.hom (A.mark k) = (marked _ hl_t).mark (Fin.castAdd d.r k) := by
          simpa [marked, remarkCurve, newLabels, dropAux, finSumFinEquiv_apply_left] using hψ₀_old k
        change i_loc_P.hom.symm (i_tr.hom (j_drop.hom (ψ₀.hom (A.mark k)))) = _
        rw [h1, j_drop.hom_mark, i_tr.hom_mark]
        have h2 := i_loc_P.symm.hom_mark (Fin.castAdd d.r k)
        have haux : auxIndex n τ (Fin.castAdd d.r k) = Fin.castAdd d.r k := by
          rw [← finSumFinEquiv_apply_left, auxIndex_apply]; rfl
        simpa [reindex, haux] using h2 }
  refine ⟨f_t, hφ_eq, fun z => ?_⟩
  rw [hcar_iff z]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨τ j, ?_⟩
    have h1 : ψ₀.hom (A.curve.ν (x_t j)) = (marked _ hl_t).mark (Fin.natAdd n j) := by
      simp [marked, remarkCurve, newLabels, finSumFinEquiv_apply_right]
    change i_loc_P.hom.symm (i_tr.hom (j_drop.hom (ψ₀.hom (A.curve.ν (x_t j))))) = _
    rw [h1, j_drop.hom_mark, i_tr.hom_mark]
    have h2 := i_loc_P.hom_mark (Fin.natAdd n (τ j))
    have haux : auxIndex n τ (Fin.natAdd n (τ j)) = Fin.natAdd n j := by
      rw [← finSumFinEquiv_apply_right, auxIndex_apply]; simp
    simp only [reindex, Function.comp_apply, haux] at h2
    exact i_loc_P.hom.symm_apply_eq.2 h2.symm
  · rintro ⟨k, hk⟩
    refine ⟨τ⁻¹ k, ?_⟩
    apply ψ₀.hom.injective; apply j_drop.hom.injective; apply i_tr.hom.injective
    have h1 : ψ₀.hom (A.curve.ν (x_t (τ⁻¹ k))) = (marked _ hl_t).mark (Fin.natAdd n (τ⁻¹ k)) := by
      simp [marked, remarkCurve, newLabels, finSumFinEquiv_apply_right]
    rw [h1, j_drop.hom_mark, i_tr.hom_mark]
    have h2 := i_loc_P.hom_mark (Fin.natAdd n k)
    have haux : auxIndex n τ (Fin.natAdd n k) = Fin.natAdd n (τ⁻¹ k) := by
      rw [← finSumFinEquiv_apply_right, auxIndex_apply]; rfl
    simp only [reindex, Function.comp_apply, haux] at h2
    exact ((i_loc_P.hom.symm_apply_eq.1 hk).trans h2).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
