import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.PointwiseSmooth

/-!
# Perturbation Pullback Basis Helpers

Small kernel-opaque lemmas for differentiability of a single perturbation basis term
and basis expansion of `NodalPerturbation.pullback`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN
open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

/-- Differentiability of a single basis perturbation term composed with parallel transport. -/
lemma differentiableAt_lam_basis {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} {ξ : (w.f p).X}
    {z : g.D.Riem p} (hq_reg : ((g.D.norm p).ν z).val ∈ g.D.reg) (v : ℂ)
    {U : Set (w.f p).X} (hU_open : IsOpen U) (hξU : ξ ∈ U)
    (hpts_reg : ∀ ξ' ∈ U, ∀ i : Fin I.r, (w.pts p ξ' i).val ∈ g.D.reg)
    (hpts_on : ContMDiffOn 𝓘(ℝ, (w.f p).X)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))) 1
      (fun ξ' i => (w.pts p ξ' i).val) U)
    (hx_on : ContMDiffOn 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, I.V) 1
      (fun ξ' => (w.tuple p ξ').map ((g.D.norm p).ν z)) U)
    (htgt_ξ : ((w.tuple p ξ).map ((g.D.norm p).ν z), g.u p ((g.D.norm p).ν z)) ∈ g.tube.target)
    (e : g.D.S.E) :
    DifferentiableAt ℝ
      (fun ξ' =>
        g.tube.pt ((w.tuple p ξ').map ((g.D.norm p).ν z)) (g.u p ((g.D.norm p).ν z))
          ((g.D.S.lam.smooth e).choose
            (fun i => (w.pts p ξ' i).val,
              ⟨((g.D.norm p).ν z).val, ((g.D.norm p).dν z v).val⟩,
              (w.tuple p ξ').map ((g.D.norm p).ν z))).2) ξ := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  let q := (g.D.norm p).ν z
  let x₀ := g.u p q
  let gk := (g.D.S.lam.smooth e).choose
  have hgk_spec := (g.D.S.lam.smooth e).choose_spec
  have hmaps : MapsTo (fun ξ' => (fun i => (w.pts p ξ' i).val,
      (⟨q.val, ((g.D.norm p).dν z v).val⟩ :
        TangentBundle 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T),
      (w.tuple p ξ').map q)) U
      {t | g.D.S.P.F.InFibreProduct
        𝓘(ℝ, DM.BaseModel I.g (I.n + g.D.S.stab.ℓ))
        𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) t.1 t.2.1.proj ∧
        t.2.1.snd ∈ g.D.S.P.F.vertical
          𝓘(ℝ, DM.BaseModel I.g (I.n + g.D.S.stab.ℓ))
          𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) t.2.1.proj} := fun ξ' hξ' =>
    ⟨⟨hq_reg, fun i => ⟨hpts_reg ξ' hξ' i, (w.pts p ξ' i).property.trans q.property.symm⟩⟩,
      ((g.D.norm p).dν z v).property⟩
  have harg_on : ContMDiffOn 𝓘(ℝ, (w.f p).X)
      ((ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))).prod
        ((𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))).tangent.prod 𝓘(ℝ, I.V))) 1
      (fun ξ' => (fun i => (w.pts p ξ' i).val,
        (⟨q.val, ((g.D.norm p).dν z v).val⟩ :
          TangentBundle 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T),
        (w.tuple p ξ').map q)) U :=
    hpts_on.prod_mk (contMDiffOn_const.prod_mk hx_on)
  have hgk_comp := (hgk_spec.1.of_le (by simp)).comp harg_on hmaps
  have hgk_md : MDifferentiableAt 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, I.V).tangent
      (fun ξ' => gk (fun i => (w.pts p ξ' i).val,
        ⟨q.val, ((g.D.norm p).dν z v).val⟩, (w.tuple p ξ').map q)) ξ :=
    (hgk_comp.contMDiffAt (hU_open.mem_nhds hξU)).mdifferentiableAt (by simp)
  have hgk_base : ∀ ξ' ∈ U, (gk (fun i => (w.pts p ξ' i).val,
      ⟨q.val, ((g.D.norm p).dν z v).val⟩, (w.tuple p ξ').map q)).1 = (w.tuple p ξ').map q :=
    fun ξ' hξ' => congrArg Bundle.TotalSpace.proj
      (hgk_spec.2 (fun i => (w.pts p ξ' i).val) q.val (hmaps hξ').1
        ((w.tuple p ξ').map q) ((g.D.norm p).dν z v))
  have hpt_d := differentiableAt_pt hg hgk_md (by rw [hgk_base ξ hξU]; exact htgt_ξ)
  have heq_pt : (fun ξ' => g.tube.pt (gk (fun i => (w.pts p ξ' i).val,
        ⟨q.val, ((g.D.norm p).dν z v).val⟩, (w.tuple p ξ').map q)).1 x₀
        (gk (fun i => (w.pts p ξ' i).val,
          ⟨q.val, ((g.D.norm p).dν z v).val⟩, (w.tuple p ξ').map q)).2)
      =ᶠ[𝓝 ξ]
      (fun ξ' => g.tube.pt ((w.tuple p ξ').map q) x₀
        (gk (fun i => (w.pts p ξ' i).val,
          ⟨q.val, ((g.D.norm p).dν z v).val⟩, (w.tuple p ξ').map q)).2) := by
    filter_upwards [hU_open.mem_nhds hξU] with ξ' hξ'
    rw [hgk_base ξ' hξ']
  exact hpt_d.congr_of_eventuallyEq heq_pt.symm

/-- Finite-basis expansion of parallel-transported perturbation pullback at a smooth point. -/
lemma lam_pullback_eq_sum {I : Context} {g : G I} {w : W g}
    {p : g.D.P} {ξ' : (w.f p).X}
    {z : g.D.Riem p} (hq_reg : ((g.D.norm p).ν z).val ∈ g.D.reg) (v : ℂ)
    (hx_reg : ∀ i : Fin I.r, (w.pts p ξ' i).val ∈ g.D.reg) :
    letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
    let b_E := Module.finBasis ℝ g.D.S.E
    let q := (g.D.norm p).ν z
    g.tube.pt ((w.tuple p ξ').map q) (g.u p q)
      (g.D.S.lam.pullback (w.tuple p ξ').param (g.D.base p)
        (fun i => (w.pts p ξ' i).val)
        (fun i => ⟨hx_reg i, (w.pts p ξ' i).property⟩)
        z ((w.tuple p ξ').map q) v) =
    ∑ k, (b_E.repr (g.D.S.center.param + w.coeff p ξ') k) •
      g.tube.pt ((w.tuple p ξ').map q) (g.u p q)
        ((g.D.S.lam.smooth (b_E k)).choose
          (fun i => (w.pts p ξ' i).val, ⟨q.val, ((g.D.norm p).dν z v).val⟩,
            (w.tuple p ξ').map q)).2 := by
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  let b_E := Module.finBasis ℝ g.D.S.E
  let q := (g.D.norm p).ν z
  simp only [NodalPerturbation.pullback, dif_pos hq_reg]
  have hfp : g.D.S.P.F.InFibreProduct
      𝓘(ℝ, DM.BaseModel I.g (I.n + g.D.S.stab.ℓ))
      𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) (fun i => (w.pts p ξ' i).val) q.val :=
    ⟨hq_reg, fun i => ⟨hx_reg i, (w.pts p ξ' i).property.trans q.property.symm⟩⟩
  let Φ : g.D.S.E →ₗ[ℝ] I.V :=
    { toFun := fun e =>
        g.tube.pt ((w.tuple p ξ').map q) (g.u p q)
          (g.D.S.lam.value e ⟨(fun i => (w.pts p ξ' i).val, q.val), hfp⟩
            ((w.tuple p ξ').map q) ((g.D.norm p).dν z v))
      map_add' := fun e₁ e₂ => by simp [map_add]
      map_smul' := fun c e => by simp [map_smul] }
  have hsum_e : (w.tuple p ξ').param = ∑ k, (b_E.repr (w.tuple p ξ').param k) • b_E k :=
    (b_E.sum_repr (w.tuple p ξ').param).symm
  change Φ (w.tuple p ξ').param = _
  rw [hsum_e, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  have hgk_spec := (g.D.S.lam.smooth (b_E k)).choose_spec
  have hval := hgk_spec.2 (fun i => (w.pts p ξ' i).val) q.val hfp
    ((w.tuple p ξ').map q) ((g.D.norm p).dν z v)
  have hsnd : ((g.D.S.lam.smooth (b_E k)).choose
      (fun i => (w.pts p ξ' i).val, ⟨q.val, ((g.D.norm p).dν z v).val⟩,
        (w.tuple p ξ').map q)).2 =
      g.D.S.lam.value (b_E k) ⟨(fun i => (w.pts p ξ' i).val, q.val), hfp⟩
        ((w.tuple p ξ').map q) ((g.D.norm p).dν z v) :=
    congrArg Bundle.TotalSpace.snd hval
  exact congrArg (fun u =>
    (b_E.repr (g.D.S.center.param + w.coeff p ξ') k) •
      g.tube.pt ((w.tuple p ξ').map q) (g.u p q) u) hsnd.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end
