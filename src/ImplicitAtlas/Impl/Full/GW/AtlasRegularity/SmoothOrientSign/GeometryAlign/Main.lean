import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SameOrderConj

/-!
# Main Assembly for `XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_ALIGN`

Combines `SameOrderConj`, `ExactSeqAlign`, and `SplittingShear` to prove
`SmoothOrient.IndexFrame.GeometryStages.AlignStage`.
-/

noncomputable section

open scoped Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ExactSeqAlign
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SplittingShear
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivCLE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SameOrderConj

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.Main
set_option maxHeartbeats 1200000

theorem proved : AlignStage := by
  intro g n m V _ _ X _ _ W atlas J β ιIdx _ α _ hCO k coeffBasis H0 H1 _ _ _ _ z a₁ a₂ D₂ D₁ L hcompat
  let d := Module.finrank ℝ (Coeff α)
  rcases hcompat with ⟨iso, hq_agree, hker_compat⟩
  let M₁ := D₁.N
  let M₂ := D₂.N
  let M₁' := pullModel iso M₁
  letI : FiniteDimensional ℝ (Coeff α) := Module.Finite.equiv coeffBasis
  letI : FiniteDimensional ℝ M₁.E := Module.Finite.equiv M₁.coeff.symm
  letI : FiniteDimensional ℝ M₂.E := Module.Finite.equiv M₂.coeff.symm
  let P_U : M₂.U ≃L[ℝ] M₁.U := sourceEquiv M₂ M₁'
  let R_Y : M₂.Y ≃L[ℝ] M₁.Y := targetEquiv M₂ M₁'
  let P_E : M₂.E ≃L[ℝ] M₁.E := (M₂.coeff.trans M₁.coeff.symm).toContinuousLinearEquiv
  have hce : ∀ ev : M₂.E, M₂.coeff ev = M₁.coeff (P_E ev) := fun ev =>
    (M₁.coeff.apply_symm_apply (M₂.coeff ev)).symm
  have hP_U_ξ : ∀ (v : M₂.U) (c : D₂.r.val.domain.curve.C),
      M₁.ξ (P_U v) (iso.hom.hom c) = M₂.ξ v c := fun v c =>
    congrFun (sourceEquiv_ξ M₂ M₁' v) c
  have hR_Y_η : ∀ (y : M₂.Y), M₁'.η (R_Y y) = M₂.η y := fun y =>
    targetEquiv_η M₂ M₁' y
  have hfd : ∀ (v : M₂.U) (ev : M₂.E),
      R_Y (fderiv ℝ D₂.b.F D₂.b.center (v, ev)) =
        fderiv ℝ D₁.b.F D₁.b.center (P_U v, P_E ev) := fun v ev =>
    fderiv_conj_iso hCO iso M₂ M₁ D₂.b D₁.b v ev (P_E ev) (hce ev)
  let K2 := LinearMap.ker (fderiv ℝ D₂.b.F D₂.b.center).toLinearMap
  let K1 := LinearMap.ker (fderiv ℝ D₁.b.F D₁.b.center).toLinearMap
  let K_map : K2 →ₗ[ℝ] K1 :=
    { toFun := fun w => ⟨(P_U w.1.1, P_E w.1.2), by
        change fderiv ℝ D₁.b.F D₁.b.center (P_U w.1.1, P_E w.1.2) = 0
        rw [← hfd w.1.1 w.1.2,
          show fderiv ℝ D₂.b.F D₂.b.center (w.1.1, w.1.2) = 0 from w.2, map_zero]⟩
      map_add' := fun u v => Subtype.ext (Prod.ext (map_add P_U _ _) (map_add P_E _ _))
      map_smul' := fun r u => Subtype.ext (Prod.ext (map_smul P_U _ _) (map_smul P_E _ _)) }
  have hK_compat : ∀ w : K2,
      D₂.π w = L (D₁.π (K_map w)) ∧
      (D₁.π (K_map w) = 0 → ∃ h : H0, D₂.θ w = D₂.ι h ∧ D₁.θ (K_map w) = D₁.ι h) :=
    fun w => hker_compat w (K_map w) (hP_U_ξ w.1.1) (hce w.1.2).symm
  obtain ⟨A, G, B, hA_ι, hG_ψ, hG_q, hAB_K, hG_r⟩ :=
    exists_exact_seq_align D₂.ι D₁.ι D₂.hι D₁.hι D₂.ψ D₁.ψ D₂.h_exM D₁.h_exM
      D₂.q_map D₁.q_map D₂.hq D₁.hq D₂.h_exB D₁.h_exB
      (D₁.π.comp K_map) D₂.θ (D₁.θ.comp K_map)
      (fun w hw => (hK_compat w).2 hw)
      (D₂.r_base.comp L.toLinearMap) D₁.r_base
      (fun w => by
        change D₂.r_base (L (D₁.π (K_map w))) + D₂.ψ (D₂.θ w) = 0
        rw [← (hK_compat w).1]
        exact D₂.h_rel w)
      (fun w => D₁.h_rel (K_map w))
      hq_agree
  let G_cle : Base g n ≃L[ℝ] Base g n := (G.restrictScalars ℝ).toContinuousLinearEquiv
  let P_prod : (Base g n × M₂.U × M₂.E × M₂.E) ≃L[ℝ] (Base g n × M₁.U × M₁.E × M₁.E) :=
    G_cle.prod (P_U.prod (P_E.prod P_E))
  let P_tot : (a₂.change L).W ≃L[ℝ] a₁.W := (D₂.P.symm.trans P_prod).trans D₁.P
  let R_tot : (a₂.change L).Y ≃L[ℝ] a₁.Y := (D₂.R.symm.trans R_Y).trans D₁.R
  have hP_tot_apply : ∀ u v ev t,
      P_tot (D₂.P (u, v, ev, t)) = D₁.P (G u, P_U v, P_E ev, P_E t) := by
    intro u v ev t
    change D₁.P (P_prod (D₂.P.symm (D₂.P (u, v, ev, t)))) = _
    rw [D₂.P.symm_apply_apply]
    rfl
  have hR_tot_apply : ∀ y, R_tot (D₂.R y) = D₁.R (R_Y y) := by
    intro y
    change D₁.R (R_Y (D₂.R.symm (D₂.R y))) = _
    rw [D₂.R.symm_apply_apply]
  have hJ_tot : ∀ w : (a₂.change L).W, P_tot ((a₂.change L).J.J w) = a₁.J.J (P_tot w) := by
    intro w
    rcases D₂.P.surjective w with ⟨⟨u, v, ev, t⟩, rfl⟩
    obtain ⟨v₂', hv₂J, hv₂ξ⟩ := D₂.hJ u v ev t
    obtain ⟨v₁', hv₁J, hv₁ξ⟩ := D₁.hJ (G u) (P_U v) (P_E ev) (P_E t)
    have hv'_eq : P_U v₂' = v₁' := by
      apply ξ_injective M₁'
      funext c
      change M₁.ξ (P_U v₂') (iso.hom.hom c) = M₁.ξ v₁' (iso.hom.hom c)
      rw [hP_U_ξ v₂' c, hv₂ξ c, hv₁ξ (iso.hom.hom c), iso.u_eq c, hP_U_ξ v c]
    change P_tot (a₂.J.J (D₂.P (u, v, ev, t))) = a₁.J.J (P_tot (D₂.P (u, v, ev, t)))
    rw [hv₂J, hP_tot_apply, hP_tot_apply, hv₁J, hv'_eq, map_neg]
    congr 2
    exact G.map_smul Complex.I u
  have hK_tot : ∀ y : (a₂.change L).Y, R_tot ((a₂.change L).K.J y) = a₁.K.J (R_tot y) := by
    intro y
    rcases D₂.R.surjective y with ⟨y₀, rfl⟩
    change R_tot (a₂.K.J (D₂.R y₀)) = a₁.K.J (R_tot (D₂.R y₀))
    rw [hR_tot_apply y₀]
    apply D₁.R.symm.injective
    have hlhs : D₁.R.symm (R_tot (a₂.K.J (D₂.R y₀))) = R_Y (D₂.R.symm (a₂.K.J (D₂.R y₀))) := by
      change D₁.R.symm (D₁.R (R_Y (D₂.R.symm (a₂.K.J (D₂.R y₀))))) = _
      rw [D₁.R.symm_apply_apply]
    rw [hlhs]
    apply η_injective M₁'
    funext x w
    rw [hR_Y_η]
    change M₂.η (D₂.R.symm (a₂.K.J (D₂.R y₀))) x w =
      M₁.η (D₁.R.symm (a₁.K.J (D₁.R (R_Y y₀)))) (iso.hom.lift x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) iso.hom.lift x w)
    rw [D₂.hK y₀ x w, D₁.hK (R_Y y₀) (iso.hom.lift x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) iso.hom.lift x w)]
    have hu : D₁.r.val.u (D₁.r.val.domain.curve.ν (iso.hom.lift x)) =
        D₂.r.val.u (D₂.r.val.domain.curve.ν x) := by
      rw [← iso.hom.hom_ν, iso.u_eq]
    have hη_eq : M₁.η (R_Y y₀) (iso.hom.lift x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) iso.hom.lift x w) =
        M₂.η y₀ x w := congrFun (congrFun (hR_Y_η y₀) x) w
    rw [hu, hη_eq]
  have hD_tot : ∀ w : (a₂.change L).W, R_tot ((a₂.change L).M.D w) = a₁.M.D (P_tot w) := by
    intro w
    rcases D₂.P.surjective w with ⟨⟨u, v, ev, t⟩, rfl⟩
    change R_tot (a₂.M.D (D₂.P (u, v, ev, t))) = a₁.M.D (P_tot (D₂.P (u, v, ev, t)))
    rw [D₂.hD, hR_tot_apply, hP_tot_apply, D₁.hD, hfd]
  have hC_tot : ∀ w : (a₂.change L).W, R_tot ((a₂.change L).M.C w) = a₁.M.C (P_tot w) :=
    conj_C_of_canonical P_tot R_tot hJ_tot hK_tot hD_tot D₂.hC D₁.hC
  have hP_E_basis : ∀ t : Par d,
      P_E (M₂.coeff.symm (coeffBasis t)) = M₁.coeff.symm (coeffBasis t) := by
    intro t
    change M₁.coeff.symm (M₂.coeff (M₂.coeff.symm (coeffBasis t))) = _
    rw [M₂.coeff.apply_symm_apply]
  let πB : Q m d →ₗ[ℝ] Base g n :=
    D₁.r_base.comp (LinearMap.fst ℝ _ _) +
      (D₁.ψ.restrictScalars ℝ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hπB_apply : ∀ (x : Par m) (p : Marks) (t : Par d),
      πB (x, p, t) = D₁.r_base x + D₁.ψ p := fun _ _ _ => rfl
  have hD1_symm_frame : ∀ q : Q m d,
      (D₁.P.symm (a₁.M.frame q).val).1 = πB q := fun ⟨x, p, t⟩ => D₁.hFrameBase x p t
  have hG_r' : ∀ x : Par m, D₁.r_base x + D₁.ψ (B x) = G (D₂.r_base (L x)) := hG_r
  have hAB_K' : ∀ w : K2, A (D₂.θ w) + B (D₁.π (K_map w)) = D₁.θ (K_map w) := hAB_K
  refine aligned_of_splitting_diff P_tot R_tot hJ_tot hK_tot hD_tot hC_tot A B πB ?_ ?_ ?_ ?_
  · intro q
    let q' := (((a₂.change L).M.frame.trans (kerEquiv P_tot R_tot hD_tot)).trans a₁.M.frame.symm) q
    have hq'val : (a₁.M.frame q').val = P_tot ((a₂.change L).M.frame q).val := by
      change (a₁.M.frame (a₁.M.frame.symm (kerEquiv P_tot R_tot hD_tot ((a₂.change L).M.frame q)))).val = _
      rw [a₁.M.frame.apply_symm_apply]
      rfl
    have h4 : (D₁.P.symm (a₁.M.frame q').val).2.2.2 =
        P_E (D₂.P.symm (a₂.M.frame (first L d q)).val).2.2.2 := by
      rw [hq'val]
      change (D₁.P.symm (D₁.P (P_prod (D₂.P.symm (a₂.M.frame (first L d q)).val)))).2.2.2 = _
      rw [D₁.P.symm_apply_apply]
      rfl
    rw [D₁.hFrameExtra q', D₂.hFrameExtra (first L d q), hP_E_basis] at h4
    exact coeffBasis.injective (M₁.coeff.symm.injective h4)
  · intro t
    change P_tot (a₂.M.frame (first L d (0, 0, t))).val = (a₁.M.frame (0, 0, t)).val
    have h0 : first L d (0, 0, t) = (0, 0, t) := by
      change (L 0, 0, t) = (0, 0, t); rw [map_zero]
    rw [h0, D₂.hFrame00 t, hP_tot_apply, map_zero, map_zero, map_zero, hP_E_basis, D₁.hFrame00 t]
  · intro ⟨x, p, t⟩
    let q' := (((a₂.change L).M.frame.trans (kerEquiv P_tot R_tot hD_tot)).trans a₁.M.frame.symm) (x, p, t)
    have hq'val : (a₁.M.frame q').val = P_tot (a₂.M.frame (L x, p, t)).val := by
      change (a₁.M.frame (a₁.M.frame.symm (kerEquiv P_tot R_tot hD_tot ((a₂.change L).M.frame (x, p, t))))).val = _
      rw [a₁.M.frame.apply_symm_apply]
      rfl
    rw [← hD1_symm_frame q', hq'val]
    have h1 : (D₁.P.symm (P_tot (a₂.M.frame (L x, p, t)).val)).1 =
        G (D₂.P.symm (a₂.M.frame (L x, p, t)).val).1 := by
      change (D₁.P.symm (D₁.P (P_prod (D₂.P.symm (a₂.M.frame (L x, p, t)).val)))).1 = _
      rw [D₁.P.symm_apply_apply]
      rfl
    rw [h1, D₂.hFrameBase (L x) p t, map_add, ← hG_r' x, hG_ψ p]
    have hM : shear (markLift d B) (markLift_sq d B) 1 (adjust m d A (x, p, t)) =
        (x, A p + B x, t) := by
      change ((x, A p, t) : Q m d) + (1 : ℝ) • ((0, B x, 0) : Q m d) = (x, A p + B x, t)
      simp
    rw [hM, hπB_apply, map_add]
    abel
  · intro ⟨x, p, t⟩ hker
    have hM : shear (markLift d B) (markLift_sq d B) 1 (adjust m d A (x, p, t)) =
        (x, A p + B x, t) := by
      change ((x, A p, t) : Q m d) + (1 : ℝ) • ((0, B x, 0) : Q m d) = (x, A p + B x, t)
      simp
    rw [hM] at hker ⊢
    have hbase2 : D₂.r_base (L x) + D₂.ψ p = 0 := by
      apply G.injective
      rw [map_zero, map_add, ← hG_r' x, hG_ψ p]
      have hker' : D₁.r_base x + D₁.ψ (A p + B x) = 0 := hker
      rw [map_add] at hker'
      linear_combination hker'
    set tup := D₂.P.symm (a₂.M.frame (L x, p, t)).val
    have htup1 : tup.1 = 0 := (D₂.hFrameBase (L x) p t).trans hbase2
    have htup4 : tup.2.2.2 = M₂.coeff.symm (coeffBasis t) := D₂.hFrameExtra (L x, p, t)
    have hval2 : (a₂.M.frame (L x, p, t)).val = D₂.P (0, tup.2.1, tup.2.2.1, M₂.coeff.symm (coeffBasis t)) := by
      have h := (D₂.P.apply_symm_apply (a₂.M.frame (L x, p, t)).val).symm
      rw [show D₂.P.symm (a₂.M.frame (L x, p, t)).val = (0, tup.2.1, tup.2.2.1, M₂.coeff.symm (coeffBasis t)) from
        Prod.ext htup1 (Prod.ext rfl (Prod.ext rfl htup4))] at h
      exact h
    have hw2_mem : (tup.2.1, tup.2.2.1) ∈ K2 := by
      change fderiv ℝ D₂.b.F D₂.b.center (tup.2.1, tup.2.2.1) = 0
      apply D₂.R.injective
      rw [map_zero, ← D₂.hD 0 tup.2.1 tup.2.2.1 (M₂.coeff.symm (coeffBasis t)), ← hval2]
      exact (a₂.M.frame (L x, p, t)).2
    let w₂ : K2 := ⟨(tup.2.1, tup.2.2.1), hw2_mem⟩
    have hrec2 : (a₂.M.frame (D₂.π w₂, D₂.θ w₂, t)).val = (a₂.M.frame (L x, p, t)).val := by
      have hsum : ((D₂.π w₂, D₂.θ w₂, t) : Q m d) = (D₂.π w₂, D₂.θ w₂, 0) + (0, 0, t) := by
        ext <;> simp
      rw [hsum, map_add, Submodule.coe_add, D₂.hFrameKer w₂, D₂.hFrame00 t, ← map_add, hval2]
      congr 1
      ext <;> simp [w₂, M₂]
    have hq2_eq : (D₂.π w₂, D₂.θ w₂, t) = (L x, p, t) :=
      a₂.M.frame.injective (Subtype.ext hrec2)
    have hπ2_eq : D₂.π w₂ = L x := congrArg Prod.fst hq2_eq
    have hθ2_eq : D₂.θ w₂ = p := congrArg (fun q => q.2.1) hq2_eq
    have hπ1_eq : D₁.π (K_map w₂) = x := L.injective ((hK_compat w₂).1.symm.trans hπ2_eq)
    have hθ1_eq : D₁.θ (K_map w₂) = A p + B x := by
      rw [← hAB_K' w₂, hθ2_eq, hπ1_eq]
    change P_tot (a₂.M.frame (L x, p, t)).val = (a₁.M.frame (x, A p + B x, t)).val
    rw [hval2, hP_tot_apply, map_zero, hP_E_basis]
    have hsum1 : ((x, A p + B x, t) : Q m d) = (D₁.π (K_map w₂), D₁.θ (K_map w₂), 0) + (0, 0, t) := by
      rw [hπ1_eq, hθ1_eq]; ext <;> simp
    rw [hsum1, map_add, Submodule.coe_add, D₁.hFrameKer (K_map w₂), D₁.hFrame00 t, ← map_add]
    congr 1
    ext <;> simp [K_map, w₂, M₁]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.Main
