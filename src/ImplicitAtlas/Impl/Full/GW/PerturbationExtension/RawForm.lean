import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.LocalForm

/-!
# Smoothness of the raw chart-pushed vertical form (Pardon Lemma 9.2.9)

Proves `contMDiffOn_omega_raw`: pushing a chart-reconstructed form `localFormVec` through a
smooth local retraction `r_loc` and a target chart inverse `c_X.symm` yields a smooth map into
the target tangent bundle.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- Smoothness of the raw chart-pushed form `(⟨c, w⟩, x) ↦ ⟨x, ω_raw c x w⟩` on `W_C × c_X.source`. -/
theorem contMDiffOn_omega_raw
    {a : StableMap J β g n} {F : ThickeningFamily g n r}
    (H : Vertical.Cover (unthickened (atlas := atlas) a))
    (η : NormalizedSections J a.domain a.u)
    (hH : ∀ l i j, ContDiffOn ℝ ∞ (H.target η l i j) (H.core i))
    (i : Fin H.count) {W_C : Set F.C} (hW_open : IsOpen W_C)
    {r_loc : F.C → EL.PlaneCoord}
    (hr_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, EL.PlaneCoord) ∞ r_loc W_C)
    (hr_core : ∀ c ∈ W_C, r_loc c ∈ H.core i) :
    let IC := 𝓘(ℝ, TotalModel g (n + r))
    let IX := 𝓘(ℝ, V)
    letI : IsManifold IC ∞ F.C := F.geom.total
    letI : IsManifold IX ∞ X := J.ac.manifold
    let c_X := chartAt V (H.center i)
    ContMDiffOn (IC.tangent.prod IX) IX.tangent ∞
      (fun q : TangentBundle IC F.C × X =>
        (⟨q.2, mfderiv IX IX c_X.symm (c_X q.2)
          (localFormVec H η i (r_loc q.1.1)
            (mfderiv IC 𝓘(ℝ, EL.PlaneCoord) r_loc q.1.1 q.1.2))⟩ : TangentBundle IX X))
      {q | q.1.1 ∈ W_C ∧ q.2 ∈ c_X.source} := by
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  let IX := 𝓘(ℝ, V)
  letI : IsManifold IC ∞ F.C := F.geom.total
  letI : IsManifold IX ∞ X := J.ac.manifold
  let c_X := chartAt V (H.center i)
  let S : Set (TangentBundle IC F.C × X) := {q | q.1.1 ∈ W_C ∧ q.2 ∈ c_X.source}
  have htm_r : ContMDiffOn IC.tangent 𝓘(ℝ, EL.PlaneCoord).tangent ∞
      (tangentMap IC 𝓘(ℝ, EL.PlaneCoord) r_loc) (Bundle.TotalSpace.proj ⁻¹' W_C) :=
    contMDiffOn_tangentMap_open hW_open hr_sm
  have hr_base : ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, EL.PlaneCoord) ∞
      (fun q : TangentBundle IC F.C × X => r_loc q.1.1) S :=
    hr_sm.comp ((Bundle.contMDiff_proj (TangentSpace IC)).comp contMDiff_fst).contMDiffOn
      fun q hq => hq.1
  let dr : TangentBundle IC F.C × X → EL.PlaneCoord :=
    fun q => mfderiv IC 𝓘(ℝ, EL.PlaneCoord) r_loc q.1.1 q.1.2
  have hr_deriv : ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, EL.PlaneCoord) ∞ dr S :=
    ((contMDiff_tangentBundle_self_snd (E := EL.PlaneCoord)).comp_contMDiffOn htm_r).comp
      contMDiff_fst.contMDiffOn fun q hq => hq.1
  have hterm : ∀ l : Fin 2, ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, V) ∞
      (fun q : TangentBundle IC F.C × X =>
        (dr q) l • H.frame.symm (fun j => H.target η l i j (r_loc q.1.1))) S := by
    intro l
    have hproj_l : ContDiff ℝ ∞ (fun y : EL.PlaneCoord => y l) :=
      ((ContinuousLinearMap.proj (R := ℝ) l).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).contDiff
    have hcoeff : ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, ℝ) ∞
        (fun q : TangentBundle IC F.C × X => (dr q) l) S :=
      hproj_l.contMDiff.comp_contMDiffOn hr_deriv
    have hvec_raw : ContDiffOn ℝ ∞
        (fun y : EL.PlaneCoord => H.frame.symm (fun j => H.target η l i j y)) (H.core i) :=
      H.frame.symm.contDiff.contDiffOn.comp (contDiffOn_pi.mpr fun j => hH l i j)
        fun _ _ => mem_univ _
    have hvec_on : ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, V) ∞
        (fun q : TangentBundle IC F.C × X =>
          H.frame.symm (fun j => H.target η l i j (r_loc q.1.1))) S :=
      hvec_raw.contMDiffOn.comp hr_base fun q hq => hr_core q.1.1 hq.1
    exact hcoeff.smul hvec_on
  have hvec : ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, V) ∞
      (fun q : TangentBundle IC F.C × X =>
        localFormVec H η i (r_loc q.1.1) (dr q)) S := by
    change ContMDiffOn (IC.tangent.prod IX) 𝓘(ℝ, V) ∞
      (fun q : TangentBundle IC F.C × X =>
        ∑ l : Fin 2, (dr q) l • H.frame.symm (fun j => H.target η l i j (r_loc q.1.1))) S
    simp_rw [Fin.sum_univ_two]
    exact (hterm 0).add (hterm 1)
  have hcx : ContMDiffOn (IC.tangent.prod IX) IX ∞
      (fun q : TangentBundle IC F.C × X => c_X q.2) S :=
    contMDiffOn_chart.comp contMDiff_snd.contMDiffOn fun q hq => hq.2
  have htb : ContMDiffOn (IC.tangent.prod IX) IX.tangent ∞
      (fun q : TangentBundle IC F.C × X =>
        (⟨c_X q.2, localFormVec H η i (r_loc q.1.1)
          (mfderiv IC 𝓘(ℝ, EL.PlaneCoord) r_loc q.1.1 q.1.2)⟩ : TangentBundle IX V)) S :=
    contMDiff_prod_to_tangentBundle_self.comp_contMDiffOn (hcx.prod_mk hvec)
  have htm_symm : ContMDiffOn IX.tangent IX.tangent ∞
      (tangentMap IX IX c_X.symm) (Bundle.TotalSpace.proj ⁻¹' c_X.target) :=
    contMDiffOn_tangentMap_open c_X.open_target contMDiffOn_chart_symm
  have hcomp := htm_symm.comp htb fun q hq => c_X.map_source hq.2
  refine hcomp.congr fun q hq => ?_
  simp only [Function.comp_apply, tangentMap]
  ext
  · exact (c_X.left_inv hq.2).symm
  · exact HEq.rfl

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
