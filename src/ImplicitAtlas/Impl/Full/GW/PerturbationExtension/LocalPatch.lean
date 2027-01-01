import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.RawForm
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.PatchSmooth

/-!
# Construction of a local extension patch around `z₀` (Pardon Lemma 9.2.9)

Proves `exists_local_patch`: around any regular unmarked point `z₀ ∈ a.domain.curve.N`,
produces a `LocalPatchData fd η` with `fd.liftMap z₀ ∈ P.B_C`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- Existence of a local extension patch around any regular unmarked point `z₀`. -/
theorem exists_local_patch {a : StableMap J β g n} {D : IncidenceDivisor V X}
    {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
    (fd : FibreData a D F φ)
    (hmarked_closed : IsClosed F.markedLocus)
    {η : NormalizedSections J a.domain a.u}
    (hform : Vertical.Form (unthickened (atlas := atlas) a) η)
    (H : Vertical.Cover (unthickened (atlas := atlas) a))
    (hH : ∀ l i j, ContDiffOn ℝ ∞ (H.target η l i j) (H.core i))
    (z₀ : a.domain.curve.N)
    (hz₀_reg : fd.liftMap z₀ ∈ F.regular \ F.markedLocus) :
    ∃ P : LocalPatchData fd η, fd.liftMap z₀ ∈ P.B_C := by
  classical
  let IB := 𝓘(ℝ, BaseModel g (n + r))
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  let IX := 𝓘(ℝ, V)
  letI : IsManifold IC ∞ F.C := F.geom.total
  letI : IsManifold IX ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ (TotalModel g (n + r)) := F.geom.total_finite
  letI : T2Space F.C := F.geom.total_hausdorff
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI : T2Space X := W.hausdorff
  obtain ⟨i, hz₀_src, hz₀_core⟩ := H.covers z₀
  have hcore_sub : H.core i ⊆ (H.coord i).target := subset_closure.trans (H.compact i).2
  obtain ⟨W_C0, V_N0, r_loc, hW0_open, hc₀_W0, hV0_open, hz₀_V0, hr_sm, hr_core, hVN0⟩ :=
    exists_local_retraction fd (H.coord i) (H.smooth i) (H.inv i) (H.core i) (H.isOpen i)
      hcore_sub z₀ hz₀_src hz₀_core
  let c_X := chartAt V (H.center i)
  have hx₀_cX : a.u (a.domain.curve.ν z₀) ∈ c_X.source := by
    have hf := H.fits i (H.coord i z₀) (subset_closure hz₀_core)
    simpa [(H.coord i).left_inv hz₀_src] using hf
  obtain ⟨χ_X, hχX_sm, _, ⟨B_X, hBX_open, hx₀_BX, hBX_one⟩, _, hχX_supp⟩ :=
    exists_manifold_bump (E := V) (a.u (a.domain.curve.ν z₀)) c_X.open_source hx₀_cX
  let V_N : Set a.domain.curve.N := V_N0 ∩ (fun z => a.u (a.domain.curve.ν z)) ⁻¹' B_X
  have hVN_open : IsOpen V_N := hV0_open.inter (hBX_open.preimage a.hol.1.continuous)
  have hz₀_VN : z₀ ∈ V_N := ⟨hz₀_V0, hx₀_BX⟩
  have hImg_closed : IsClosed (fd.liftMap '' V_Nᶜ) :=
    (hVN_open.isClosed_compl.isCompact.image fd.liftMap_smooth.continuous).isClosed
  let W_C : Set F.C := W_C0 ∩ (F.regular \ F.markedLocus) ∩ (fd.liftMap '' V_Nᶜ)ᶜ
  have hW_open : IsOpen W_C :=
    (hW0_open.inter (F.geom.open_smooth.sdiff hmarked_closed)).inter hImg_closed.isOpen_compl
  have hW_sub : W_C ⊆ F.regular \ F.markedLocus := fun _ hc => hc.1.2
  have hc₀_W : fd.liftMap z₀ ∈ W_C :=
    ⟨⟨hc₀_W0, hz₀_reg⟩, fun ⟨z, hzV, hfz⟩ =>
      hzV ((fd.liftMap_injective_at_regular hz₀_reg.1 hfz) ▸ hz₀_VN)⟩
  have hpre_VN : ∀ z, fd.liftMap z ∈ W_C → z ∈ V_N := fun z hz => by
    by_contra hnot; exact hz.2 ⟨z, hnot, rfl⟩
  obtain ⟨χ_C, hχC_sm, hχC_nn, ⟨B_C, hBC_open, hc₀_BC, hBC_one⟩, hχC_comp, hχC_supp⟩ :=
    exists_manifold_bump (E := TotalModel g (n + r)) (fd.liftMap z₀) hW_open hc₀_W
  let ω_raw (c : F.C) (x : X) : TangentSpace IC c →ₗ[ℝ] TangentSpace IX x :=
    (mfderiv IX IX c_X.symm (c_X x)).toLinearMap.comp
      ((localFormVec H η i (r_loc c)).comp (mfderiv IC 𝓘(ℝ, EL.PlaneCoord) r_loc c).toLinearMap)
  let form : AN.VerticalForms F.F IB IC IX 0 X := fun p x =>
    ((1 / 2 : ℝ) * χ_X x) •
      ((ω_raw p.val.2 x).comp (F.vertical p.val.2).subtype +
        (J.ac.endo x).toLinearMap.comp
          (((ω_raw p.val.2 x).comp (F.vertical p.val.2).subtype).comp
            (F.geom.j p.val.2 p.property.1)))
  refine ⟨⟨W_C, hW_open, hW_sub, χ_C, hχC_sm, hχC_nn, B_C, hBC_open, hBC_one, hχC_comp, hχC_supp,
    form, ?_, ?_, ?_⟩, hc₀_BC⟩
  · intro p x v
    change ((1 / 2 : ℝ) * χ_X x) •
        (ω_raw p.val.2 x (F.geom.j p.val.2 p.property.1 v).val +
          J.ac.endo x (ω_raw p.val.2 x
            (F.geom.j p.val.2 p.property.1 (F.geom.j p.val.2 p.property.1 v)).val)) =
      -J.ac.endo x (((1 / 2 : ℝ) * χ_X x) •
        (ω_raw p.val.2 x v.val +
          J.ac.endo x (ω_raw p.val.2 x (F.geom.j p.val.2 p.property.1 v).val)))
    rw [F.geom.sq, Submodule.coe_neg, map_neg, map_neg, map_smul, map_add, J.ac.sq, ← smul_neg]
    congr 1; abel
  · exact isSmoothVerticalForm_projected_cutoff hW_open c_X.open_source
      (fun _ hc => hc.1.1) (fun _ hc => hc.1.2.1) hχC_sm hχX_sm hχC_supp hχX_supp ω_raw
      (contMDiffOn_omega_raw (atlas := atlas) H η hH i hW0_open hr_sm hr_core)
  · intro z hc v hz_W
    have hz_VN : z ∈ V_N := hpre_VN z hz_W
    obtain ⟨hz_src, hz_core, hz_W0, hr_eq⟩ := hVN0 z hz_VN.1
    have hχX1 : χ_X (a.u (a.domain.curve.ν z)) = 1 := hBX_one _ hz_VN.2
    have hx_cX : a.u (a.domain.curve.ν z) ∈ c_X.source := by
      have hf := H.fits i (H.coord i z) (subset_closure hz_core)
      simpa [(H.coord i).left_inv hz_src] using hf
    have hraw_eq : ∀ u : TangentSpace 𝓘(ℝ, ℂ) z,
        ω_raw (fd.liftMap z) (a.u (a.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z u) = η z u := by
      intro u
      have hcomp_r : mfderiv IC 𝓘(ℝ, EL.PlaneCoord) r_loc (fd.liftMap z)
          (mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z u) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) (H.coord i) z u := by
        have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) IC fd.liftMap z :=
          fd.liftMap_smooth.mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt IC 𝓘(ℝ, EL.PlaneCoord) r_loc (fd.liftMap z) :=
          (hr_sm.contMDiffAt (hW0_open.mem_nhds hz_W0)).mdifferentiableAt (by simp)
        have hcc := mfderiv_comp z hd2 hd1
        have hev : (r_loc ∘ fd.liftMap) =ᶠ[𝓝 z] H.coord i := by
          filter_upwards [hVN_open.mem_nhds hz_VN] with q hq
          exact (hVN0 q hq.1).2.2.2
        rw [hev.mfderiv_eq] at hcc
        exact (congrArg (fun L => L u) hcc).symm
      have hcomp_x : mfderiv IX IX c_X.symm (c_X (a.u (a.domain.curve.ν z)))
          (mfderiv IX IX c_X (a.u (a.domain.curve.ν z)) (η z u)) = η z u := by
        have hd1 : MDifferentiableAt IX IX c_X (a.u (a.domain.curve.ν z)) :=
          ((contMDiffOn_chart (n := ∞)).contMDiffAt (c_X.open_source.mem_nhds hx_cX)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt IX IX c_X.symm (c_X (a.u (a.domain.curve.ν z))) :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (c_X.open_target.mem_nhds (c_X.map_source hx_cX))).mdifferentiableAt (by simp)
        have hcc := mfderiv_comp (a.u (a.domain.curve.ν z)) hd2 hd1
        have hev : (c_X.symm ∘ c_X) =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id := by
          filter_upwards [c_X.open_source.mem_nhds hx_cX] with y hy
          exact c_X.left_inv hy
        rw [hev.mfderiv_eq, mfderiv_id] at hcc
        exact (congrArg (fun L => L (η z u)) hcc).symm
      change mfderiv IX IX c_X.symm (c_X (a.u (a.domain.curve.ν z)))
          (localFormVec H η i (r_loc (fd.liftMap z))
            (mfderiv IC 𝓘(ℝ, EL.PlaneCoord) r_loc (fd.liftMap z)
              (mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z u))) = η z u
      rw [hcomp_r, hr_eq, localFormVec_eval H hform i hz_src hz_core u, hcomp_x]
    change ((1 / 2 : ℝ) * χ_X (a.u (a.domain.curve.ν z))) •
      (ω_raw (fd.liftMap z) (a.u (a.domain.curve.ν z)) (mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z v) +
        J.ac.endo (a.u (a.domain.curve.ν z))
          (ω_raw (fd.liftMap z) (a.u (a.domain.curve.ν z))
            (F.geom.j (fd.liftMap z) hc ⟨mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z v,
              fd.liftMap_deriv_vertical z v⟩).val)) = η z v
    have hanti_z : η z (a.domain.curve.surface.j z v) =
        -J.ac.endo (a.u (a.domain.curve.ν z)) (η z v) := (hform z).2 v
    rw [hχX1, mul_one, fd.liftMap_j z hc v, hraw_eq v, hraw_eq (a.domain.curve.surface.j z v),
      hanti_z, map_neg, J.ac.sq, neg_neg, ← two_smul ℝ (η z v), smul_smul]
    norm_num

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
