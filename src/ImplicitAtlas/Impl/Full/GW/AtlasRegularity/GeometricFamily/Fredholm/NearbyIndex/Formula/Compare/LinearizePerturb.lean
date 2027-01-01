import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PerturbSmoothZ

/-!
# Directional derivative and pullback identity for `pertCoordChart`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- Directional derivative of `s ↦ pertCoordChart B idx a y (s • e) (fun j => ζ j (s • ξ)) (s • v)` at `s = 0`. -/
theorem hasDerivAt_pertCoordChart {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (B : BundleData I g p) (hS : SmoothFrame B)
    (idx : Fin I.r → Fin g.c.m) (a : B.A) {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    {ζ : Fin I.r → (w.f p).X → PlaneCoord}
    (hζ_d : ∀ j, DifferentiableAt ℝ (ζ j) 0)
    (ht₀ : ∀ j, ζ j 0 ∈ disk 2)
    (ξ : (w.f p).X) (e : g.D.S.E) (v : I.R) :
    let t₀ : Mark I.r := fun j => ζ j 0
    HasDerivAt (fun s : ℝ => pertCoordChart B idx a y (s • e) (fun j => ζ j (s • ξ)) (s • v))
      ((Z_pert B idx t₀ a y).mulVec v +
        ∑ k : Fin (Module.finrank ℝ g.D.S.E), ((perturbBasis g).repr e k) • β_E B idx t₀ k a y +
        ∑ j : Fin I.r, ∑ c : Fin 2, (fderiv ℝ (ζ j) 0 ξ c) • β_pt B idx t₀ j c a y) 0 := by
  intro t₀
  let Ψ : g.D.S.E × Mark I.r × I.R → I.R := fun q => pertCoordChart B idx a y q.1 q.2.1 q.2.2
  have hΨ_d : DifferentiableAt ℝ Ψ (0, t₀, 0) :=
    ((pertCoordChart_contDiffAt hg hp B hS idx a hy 0 ht₀).comp (0, t₀, 0)
      (contDiffAt_const.prod contDiffAt_id)).differentiableAt (by simp)
  have hζ_curve : HasDerivAt (fun s : ℝ => fun j => ζ j (s • ξ))
      (fun j => fderiv ℝ (ζ j) 0 ξ) 0 := by
    rw [hasDerivAt_pi]
    intro j
    have h1 : HasDerivAt (fun s : ℝ => s • ξ) ξ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
    have h0j : (0 : ℝ) • ξ = 0 := zero_smul ℝ ξ
    have hj := HasFDerivAt.comp_hasDerivAt 0 (h0j.symm ▸ (hζ_d j).hasFDerivAt) h1
    rw [h0j] at hj; exact hj
  have he_c : HasDerivAt (fun s : ℝ => s • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hv_c : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hcurve : HasDerivAt (fun s : ℝ => (s • e, (fun j => ζ j (s • ξ), s • v)))
      (e, (fun j => fderiv ℝ (ζ j) 0 ξ, v)) 0 :=
    he_c.prod (hζ_curve.prod hv_c)
  have hchain : HasDerivAt (fun s : ℝ => Ψ (s • e, fun j => ζ j (s • ξ), s • v))
      (fderiv ℝ Ψ (0, t₀, 0) (e, fun j => fderiv ℝ (ζ j) 0 ξ, v)) 0 := by
    have h0 : ((0 : ℝ) • e, (fun j => ζ j ((0 : ℝ) • ξ), (0 : ℝ) • v)) = (0, t₀, 0) := by
      simp [t₀]
    have h := HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ hΨ_d.hasFDerivAt) hcurve
    rw [h0] at h; exact h
  -- Split `(e, dt, v) = (0, 0, v) + (e, 0, 0) + (0, dt, 0)`.
  have hsplit : fderiv ℝ Ψ (0, t₀, 0) (e, fun j => fderiv ℝ (ζ j) 0 ξ, v) =
      fderiv ℝ Ψ (0, t₀, 0) (0, 0, v) +
      fderiv ℝ Ψ (0, t₀, 0) (e, 0, 0) +
      fderiv ℝ Ψ (0, t₀, 0) (0, fun j => fderiv ℝ (ζ j) 0 ξ, 0) := by
    rw [← map_add, ← map_add]; congr 1; ext <;> simp
  have hv_eq : fderiv ℝ Ψ (0, t₀, 0) (0, 0, v) = (Z_pert B idx t₀ a y).mulVec v := by
    let ιv : I.R →L[ℝ] g.D.S.E × Mark I.r × I.R :=
      (ContinuousLinearMap.inr ℝ g.D.S.E (Mark I.r × I.R)).comp (ContinuousLinearMap.inr ℝ (Mark I.r) I.R)
    have hιv : HasFDerivAt (fun u : I.R => ((0 : g.D.S.E), t₀, u)) ιv (0 : I.R) := by
      have h : HasFDerivAt (fun u : I.R => ((0 : g.D.S.E), (t₀, u)))
          ((0 : I.R →L[ℝ] g.D.S.E).prod
            ((0 : I.R →L[ℝ] Mark I.r).prod (ContinuousLinearMap.id ℝ I.R))) (0 : I.R) :=
        (hasFDerivAt_const (0 : g.D.S.E) (0 : I.R)).prod
          ((hasFDerivAt_const t₀ (0 : I.R)).prod (hasFDerivAt_id (0 : I.R)))
      have heq : ((0 : I.R →L[ℝ] g.D.S.E).prod
            ((0 : I.R →L[ℝ] Mark I.r).prod (ContinuousLinearMap.id ℝ I.R))) = ιv := by
        ext u; rfl; rfl; rfl
      exact heq ▸ h
    have h1 : HasFDerivAt (Ψ ∘ fun u : I.R => ((0 : g.D.S.E), t₀, u))
        ((fderiv ℝ Ψ (0, t₀, 0)).comp ιv) (0 : I.R) :=
      HasFDerivAt.comp (0 : I.R) hΨ_d.hasFDerivAt hιv
    rw [Z_pert_mulVec,
      show (fun u : I.R => pertCoordChart B idx a y 0 t₀ u) = (Ψ ∘ fun u : I.R => ((0 : g.D.S.E), t₀, u)) from rfl,
      h1.fderiv]; rfl
  have he_eq : fderiv ℝ Ψ (0, t₀, 0) (e, 0, 0) =
      ∑ k : Fin (Module.finrank ℝ g.D.S.E), ((perturbBasis g).repr e k) • β_E B idx t₀ k a y := by
    have h1_c : HasDerivAt (fun s : ℝ => (s • e, t₀, (0 : I.R))) (e, (0 : Mark I.r), (0 : I.R)) 0 :=
      he_c.prod ((hasDerivAt_const (0 : ℝ) t₀).prod (hasDerivAt_const (0 : ℝ) (0 : I.R)))
    have h0e : ((0 : ℝ) • e, t₀, (0 : I.R)) = (0, t₀, 0) := by simp
    have h1 : HasDerivAt (fun s : ℝ => Ψ (s • e, t₀, 0)) (fderiv ℝ Ψ (0, t₀, 0) (e, 0, 0)) 0 := by
      have h := HasFDerivAt.comp_hasDerivAt 0 (h0e.symm ▸ hΨ_d.hasFDerivAt) h1_c
      rw [h0e] at h; exact h
    have haff : ∀ s : ℝ, Ψ (s • e, t₀, 0) = Ψ (0, t₀, 0) +
        s • (∑ k, ((perturbBasis g).repr e k) • β_E B idx t₀ k a y) := by
      intro s
      simp only [Ψ, pertCoordChart, β_E, add_zero, map_add, map_smul, map_zero, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        add_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_const_zero, Finset.smul_sum,
        smul_smul]
    have h2 : HasDerivAt (fun s : ℝ => Ψ (s • e, t₀, 0))
        (∑ k, ((perturbBasis g).repr e k) • β_E B idx t₀ k a y) 0 := by
      rw [show (fun s : ℝ => Ψ (s • e, t₀, 0)) = fun s => Ψ (0, t₀, 0) +
          s • (∑ k, ((perturbBasis g).repr e k) • β_E B idx t₀ k a y) from funext haff]
      simpa using (hasDerivAt_const (0 : ℝ) (Ψ (0, t₀, 0))).add
        ((hasDerivAt_id (0 : ℝ)).smul_const _)
    exact h1.unique h2
  have ht_eq : fderiv ℝ Ψ (0, t₀, 0) (0, fun j => fderiv ℝ (ζ j) 0 ξ, 0) =
      ∑ j : Fin I.r, ∑ c : Fin 2, (fderiv ℝ (ζ j) 0 ξ c) • β_pt B idx t₀ j c a y := by
    let ιt : Mark I.r →L[ℝ] g.D.S.E × Mark I.r × I.R :=
      (ContinuousLinearMap.inr ℝ g.D.S.E (Mark I.r × I.R)).comp (ContinuousLinearMap.inl ℝ (Mark I.r) I.R)
    have hιt : HasFDerivAt (fun t : Mark I.r => ((0 : g.D.S.E), t, (0 : I.R))) ιt t₀ := by
      have h : HasFDerivAt (fun t : Mark I.r => ((0 : g.D.S.E), (t, (0 : I.R))))
          ((0 : Mark I.r →L[ℝ] g.D.S.E).prod
            ((ContinuousLinearMap.id ℝ (Mark I.r)).prod (0 : Mark I.r →L[ℝ] I.R))) t₀ :=
        (hasFDerivAt_const (0 : g.D.S.E) t₀).prod
          ((hasFDerivAt_id t₀).prod (hasFDerivAt_const (0 : I.R) t₀))
      have heq : ((0 : Mark I.r →L[ℝ] g.D.S.E).prod
            ((ContinuousLinearMap.id ℝ (Mark I.r)).prod (0 : Mark I.r →L[ℝ] I.R))) = ιt := by
        ext t; rfl; rfl; rfl
      exact heq ▸ h
    have h1 : HasFDerivAt (Ψ ∘ fun t : Mark I.r => ((0 : g.D.S.E), t, (0 : I.R)))
        ((fderiv ℝ Ψ (0, t₀, 0)).comp ιt) t₀ :=
      HasFDerivAt.comp t₀ hΨ_d.hasFDerivAt hιt
    have hdt_decomp : (fun j : Fin I.r => fderiv ℝ (ζ j) 0 ξ) =
        ∑ j : Fin I.r, ∑ c : Fin 2, (fderiv ℝ (ζ j) 0 ξ c) • (Pi.single j (planeDir c) : Mark I.r) := by
      funext j
      rw [Finset.sum_apply]
      have hsingle : ∀ j' : Fin I.r,
          (∑ c : Fin 2, (fderiv ℝ (ζ j') 0 ξ c) • (Pi.single j' (planeDir c) : Mark I.r)) j =
            if j = j' then fderiv ℝ (ζ j) 0 ξ else 0 := by
        intro j'
        rw [Finset.sum_apply]
        by_cases h : j = j'
        · subst h
          ext d; fin_cases d <;> simp [Fin.sum_univ_two, planeDir]
        · simp [Pi.single_eq_of_ne h, h]
      simp [hsingle]
    rw [show fderiv ℝ Ψ (0, t₀, 0) (0, fun j => fderiv ℝ (ζ j) 0 ξ, 0) =
        (fderiv ℝ (Ψ ∘ fun t : Mark I.r => ((0 : g.D.S.E), t, (0 : I.R))) t₀)
          (fun j => fderiv ℝ (ζ j) 0 ξ) from by rw [h1.fderiv]; rfl]
    rw [hdt_decomp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]; rfl
  rw [hsplit, hv_eq, he_eq, ht_eq] at hchain
  exact hchain

/-- Agreement of `pertCoordChart` with the pullback perturbation in `w.ResidueAt`. -/
lemma pertCoordChart_eq_pullback {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    (hreg : (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg)
    {ξ : (w.f p).X} {s : ℝ} {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2)
    (hpts : ∀ j, w.pts p (s • ξ) j = g.c.pos p (idx j) (t j))
    (hx : ∀ j, (w.pts p (s • ξ) j).val ∈ g.D.reg) :
    pertCoordChart B idx a y (s • w.coeff p ξ) t (s • localFld w B ξ a y) =
      (B.e a ((B.bundle.S.chart a).symm y)).symm
        (g.tube.pt ((w.tuple p (s • ξ)).map (point g p ((B.bundle.S.chart a).symm y)))
          (baseMap B a y)
          (g.D.S.lam.pullback (g.D.S.center.param + s • w.coeff p ξ) (g.D.base p)
            (fun j => (w.pts p (s • ξ) j).val)
            (fun j => ⟨hx j, (w.pts p (s • ξ) j).property⟩)
            (chartMap B a y)
            ((w.tuple p (s • ξ)).map (point g p ((B.bundle.S.chart a).symm y)))
            (chartDir B a y))) := by
  have hmap : (w.tuple p (s • ξ)).map (point g p ((B.bundle.S.chart a).symm y)) =
      expChart B a (y, s • localFld w B ξ a y) := by
    change g.tube.exp (g.u p (point g p ((B.bundle.S.chart a).symm y)))
        (w.fld p (s • ξ) (point g p ((B.bundle.S.chart a).symm y))) =
      g.tube.exp (baseMap B a y) (B.e a ((B.bundle.S.chart a).symm y) (s • localFld w B ξ a y))
    have hv_eq : w.fld p (s • ξ) (point g p ((B.bundle.S.chart a).symm y)) =
        B.e a ((B.bundle.S.chart a).symm y) (s • localFld w B ξ a y) := by
      rw [map_smul, Pi.smul_apply, map_smul]
      congr 1
      exact ((B.e a ((B.bundle.S.chart a).symm y)).apply_symm_apply _).symm
    exact congrArg (g.tube.exp (baseMap B a y)) hv_eq
  have hpts_val : (fun j => (w.pts p (s • ξ) j).val) = fun j => g.c.fromDisk (idx j) (p, t j) :=
    funext fun j => congrArg Subtype.val (hpts j)
  have hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg := by
    unfold chartMap
    rwa [← congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))]
  rw [hmap]
  have hpull : g.D.S.lam.pullback (g.D.S.center.param + s • w.coeff p ξ) (g.D.base p)
      (fun j => (w.pts p (s • ξ) j).val)
      (fun j => ⟨hx j, (w.pts p (s • ξ) j).property⟩)
      (chartMap B a y) (expChart B a (y, s • localFld w B ξ a y)) (chartDir B a y) =
      g.D.S.lam.value (g.D.S.center.param + s • w.coeff p ξ)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht⟩
        (expChart B a (y, s • localFld w B ξ a y))
        ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)) := by
    unfold NodalPerturbation.pullback
    rw [dif_pos hreg_r]
    have hval_congr : ∀ (f₁ f₂ : Fin I.r → g.D.S.P.T)
        (h1 : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) f₁ ((g.D.norm p).ν (chartMap B a y)).val)
        (h2 : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) f₂ ((g.D.norm p).ν (chartMap B a y)).val),
        f₁ = f₂ →
        g.D.S.lam.value (g.D.S.center.param + s • w.coeff p ξ) ⟨(f₁, ((g.D.norm p).ν (chartMap B a y)).val), h1⟩
          (expChart B a (y, s • localFld w B ξ a y)) ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)) =
        g.D.S.lam.value (g.D.S.center.param + s • w.coeff p ξ) ⟨(f₂, ((g.D.norm p).ν (chartMap B a y)).val), h2⟩
          (expChart B a (y, s • localFld w B ξ a y)) ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)) := by
      rintro f₁ _ h1 h2 rfl; rfl
    exact hval_congr _ _ _ _ hpts_val
  rw [hpull]
  unfold pertCoordChart
  simp_rw [pertTermChart_eq_value hg hp B idx a _ hy hreg_r ht (s • localFld w B ξ a y)]
  conv_rhs => rw [← (perturbBasis g).sum_repr (g.D.S.center.param + s • w.coeff p ξ)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
