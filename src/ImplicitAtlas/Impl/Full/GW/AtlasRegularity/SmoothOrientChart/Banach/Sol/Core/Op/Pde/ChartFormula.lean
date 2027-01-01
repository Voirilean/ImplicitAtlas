import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.RawOperator
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.LocalFormula

/-!
# Smooth Local Chart Formula for `M.H.target (rawOp fd mp b u e)`

For each chart `i : Fin setup.M.H.count`, an open `Ui ⊂⊂ coverFitSet setup.M.H i`, and any finite
regularity order `N : ℕ`, expresses `setup.M.H.target (rawOp fd mp b u e) l i j y` on `Ui` as
`A_dbar l j q + ∑ m j', B_dbar l j m j' q * fderiv (M.H.source (M.ξ u) i j') y (planeDir m)
  + ∑ a_idx, (bE.repr (e₀ + e) a_idx) * P_pert a_idx l j q`
where `q = (eB b, fun k => eNk k (mp.z_mov u k), y, fun j' => M.H.source (M.ξ u) i j' y)` and
`A_dbar`, `B_dbar`, `P_pert` are `ContDiffOn ℝ N` on an open Euclidean neighborhood `Ω_all` of
`{eB S.s} × {fun k => eNk k (z₀ k)} × closure Ui × {0}`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section ChartFormula

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Extract an open neighborhood `Ω_q` of `closure Ui × {0}` on which `expChart` is `C^{N+1}`,
`transChart · v` is `C^N`, and `exp` stays in `(chartAt V (M.H.center i)).source`. -/
lemma exists_open_exp_trans_contDiffOn (i : Fin setup.M.H.count)
    {Ui : Set PlaneCoord} (hUfit : IsChartRelCompact Ui (coverFitSet setup.M.H i)) (N : ℕ) :
    letI := J.ac.manifold
    ∃ (ρ : ℝ) (Ω_q : Set (PlaneCoord × (Fin setup.M.H.dim → ℝ))),
      0 < ρ ∧ IsOpen Ω_q ∧
      closure Ui ×ˢ closedBall (0 : Fin setup.M.H.dim → ℝ) ρ ⊆ Ω_q ∧
      (∀ q ∈ Ω_q, q.1 ∈ coverFitSet setup.M.H i ∧
        setup.ch.toCoordinates.exp (Coords.liftPoint setup.M i q).1
          (Coords.liftPoint setup.M i q).2 ∈ (chartAt V (setup.M.H.center i)).source) ∧
      ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (expChart setup.M setup.ch.toCoordinates i) Ω_q ∧
      (∀ v : V, ContDiffOn ℝ (N : WithTop ℕ∞)
        (fun q => transChart setup.M setup.ch.toCoordinates i q v) Ω_q) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let M := setup.M
  let c := setup.ch.toCoordinates
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hloc : ∀ y₀ ∈ closure Ui, ∃ W₀ : Set (PlaneCoord × (Fin M.H.dim → ℝ)),
      IsOpen W₀ ∧ (y₀, (0 : Fin M.H.dim → ℝ)) ∈ W₀ ∧
      (∀ q ∈ W₀, q.1 ∈ coverFitSet M.H i ∧
        c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2 ∈
          (chartAt V (M.H.center i)).source) ∧
      ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (expChart M c i) W₀ ∧
      (∀ b : Fin M.H.dim, ContDiffOn ℝ (N : WithTop ℕ∞) (fun q => transChart M c i q (eV b)) W₀) := by
    intro y₀ hy₀
    have hy₀_fit : y₀ ∈ coverFitSet M.H i := hUfit.2 hy₀
    set x₀ := setup.a.val.u (setup.a.val.domain.curve.ν ((M.H.coord i).symm y₀))
    have hl_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞
        (Coords.liftPoint M i) (y₀, 0) :=
      (contMDiffOn_liftPoint_fitSet M i).contMDiffAt
        (((isOpen_coverFitSet M.H i).prod isOpen_univ).mem_nhds ⟨hy₀_fit, mem_univ _⟩)
    have hl0 : Coords.liftPoint M i (y₀, 0) = ⟨x₀, 0⟩ := liftPoint_zero_fitSet M i hy₀_fit
    have hexp_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
        (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) (y₀, 0) :=
      (by rw [hl0]; exact c.smooth x₀ : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun r : TangentBundle 𝓘(ℝ, V) X => c.exp r.1 r.2) (Coords.liftPoint M i (y₀, 0))).comp
        (y₀, 0) hl_at
    have hexp0 : c.exp (Coords.liftPoint M i (y₀, 0)).1 (Coords.liftPoint M i (y₀, 0)).2 = x₀ := by
      rw [hl0]; exact c.based x₀
    have hch_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (M.H.center i))
        (c.exp (Coords.liftPoint M i (y₀, 0)).1 (Coords.liftPoint M i (y₀, 0)).2) := by
      rw [hexp0]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := M.H.center i) (n := ∞)).contMDiffAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hy₀_fit.2)
    have hΦ_at : ContDiffAt ℝ ∞ (expChart M c i) (y₀, 0) :=
      contMDiffAt_iff_contDiffAt.1 (hch_at.comp (y₀, 0) hexp_at)
    have hΦ_open : ∃ s_e ∈ 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)),
        ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (expChart M c i) s_e := by
      obtain ⟨u, hu, p, hp⟩ := hΦ_at (N + 1) (mod_cast le_top)
      rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hu
      obtain ⟨s, hsu, hs_open, hsmem⟩ := _root_.mem_nhds_iff.1 hu
      exact ⟨s, hs_open.mem_nhds hsmem, fun q hq m hm =>
        ⟨s, by rw [insert_eq_of_mem hq]; exact self_mem_nhdsWithin, p,
          (hp.mono hsu).of_le (by exact_mod_cast hm)⟩⟩
    obtain ⟨s_e, hs_e_nhds, hs_e_cd⟩ := hΦ_open
    have htr_cd : ∀ b : Fin M.H.dim, ∃ s ∈ 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)),
        ContDiffOn ℝ (N : WithTop ℕ∞) (fun q => transChart M c i q (eV b)) s := fun b => by
      obtain ⟨u, hu, p, hp⟩ := (contDiffAt_transChart_zero M c i hy₀_fit (eV b)) N (mod_cast le_top)
      rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hu
      obtain ⟨s, hsu, hs_open, hsmem⟩ := _root_.mem_nhds_iff.1 hu
      exact ⟨s, hs_open.mem_nhds hsmem, fun q hq m hm =>
        ⟨s, by rw [insert_eq_of_mem hq]; exact self_mem_nhdsWithin, p,
          (hp.mono hsu).of_le (by exact_mod_cast hm)⟩⟩
    choose s_tr hs_tr_nhds hs_tr_cd using htr_cd
    have hsrc_nhds : (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) ⁻¹'
        (chartAt V (M.H.center i)).source ∈ 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)) :=
      hexp_at.continuousAt.preimage_mem_nhds
        ((chartAt V (M.H.center i)).open_source.mem_nhds (by rw [hexp0]; exact hy₀_fit.2))
    have hfit_nhds : (coverFitSet M.H i ×ˢ (univ : Set (Fin M.H.dim → ℝ))) ∈
        𝓝 (y₀, (0 : Fin M.H.dim → ℝ)) :=
      ((isOpen_coverFitSet M.H i).prod isOpen_univ).mem_nhds ⟨hy₀_fit, mem_univ _⟩
    have hall : (coverFitSet M.H i ×ˢ univ) ∩
        ((fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) ⁻¹'
          (chartAt V (M.H.center i)).source) ∩ s_e ∩ (⋂ b, s_tr b) ∈
        𝓝 (y₀, (0 : Fin M.H.dim → ℝ)) :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hfit_nhds hsrc_nhds) hs_e_nhds)
        (Filter.iInter_mem.2 hs_tr_nhds)
    obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := _root_.mem_nhds_iff.1 hall
    refine ⟨W₀, hW₀_open, hW₀_mem, fun q hq => ⟨(hW₀_sub hq).1.1.1.1, (hW₀_sub hq).1.1.2⟩,
      hs_e_cd.mono fun q hq => (hW₀_sub hq).1.2,
      fun b => (hs_tr_cd b).mono fun q hq => mem_iInter.1 (hW₀_sub hq).2 b⟩
  let Ω_q : Set (PlaneCoord × (Fin M.H.dim → ℝ)) :=
    ⋃ y₀ : PlaneCoord, ⋃ hy₀ : y₀ ∈ closure Ui, (hloc y₀ hy₀).choose
  have hΩ_open : IsOpen Ω_q :=
    isOpen_iUnion fun y₀ => isOpen_iUnion fun hy₀ => (hloc y₀ hy₀).choose_spec.1
  have hK_sub : closure Ui ×ˢ ({0} : Set (Fin M.H.dim → ℝ)) ⊆ Ω_q := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    rw [mem_singleton_iff] at hw; subst hw
    exact mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hy, (hloc y hy).choose_spec.2.1⟩⟩
  obtain ⟨U₁, U₂, _, hU₂_open, hKU₁, h0U₂, hprod⟩ :=
    generalized_tube_lemma hUfit.1 isCompact_singleton hΩ_open hK_sub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU₂_open 0 (h0U₂ rfl)
  refine ⟨ρ / 2, Ω_q, half_pos hρ, hΩ_open,
    (prod_mono hKU₁ ((closedBall_subset_ball (half_lt_self hρ)).trans hball)).trans hprod,
    fun q hq => ?_, ?_, fun v => ?_⟩
  · obtain ⟨y₀, hy₀, hqW⟩ := mem_iUnion₂.1 hq
    exact (hloc y₀ hy₀).choose_spec.2.2.1 q hqW
  · intro q hq
    obtain ⟨y₀, hy₀, hqW⟩ := mem_iUnion₂.1 hq
    exact ((hloc y₀ hy₀).choose_spec.2.2.2.1.contDiffAt
      ((hloc y₀ hy₀).choose_spec.1.mem_nhds hqW)).contDiffWithinAt
  · -- Express arbitrary `v : V` in basis `eV`: `v = ∑ b, M.H.frame v b • eV b`.
    have hv_decomp : ∀ q, transChart M c i q v =
        ∑ b : Fin M.H.dim, M.H.frame v b • transChart M c i q (eV b) := fun q => by
      have hv_eq : v = ∑ b : Fin M.H.dim, M.H.frame v b • eV b := by
        apply M.H.frame.injective
        ext j
        simp only [eV, map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hv_eq]
      unfold transChart
      simp only [map_sum, map_smul]
    have hsum_cd : ContDiffOn ℝ (N : WithTop ℕ∞)
        (fun q => ∑ b : Fin M.H.dim, M.H.frame v b • transChart M c i q (eV b)) Ω_q := by
      refine ContDiffOn.sum fun b _ => contDiffOn_const.smul ?_
      intro q hq
      obtain ⟨y₀, hy₀, hqW⟩ := mem_iUnion₂.1 hq
      exact (((hloc y₀ hy₀).choose_spec.2.2.2.2 b).contDiffAt
        ((hloc y₀ hy₀).choose_spec.1.mem_nhds hqW)).contDiffWithinAt
    exact hsum_cd.congr fun q _ => hv_decomp q

/-- Helper: linearity of `transChart M c i q` in `v : V`. -/
private lemma transChart_add (i : Fin setup.M.H.count) (q : PlaneCoord × (Fin setup.M.H.dim → ℝ))
    (v₁ v₂ : V) :
    transChart setup.M setup.ch.toCoordinates i q (v₁ + v₂) =
      transChart setup.M setup.ch.toCoordinates i q v₁ +
      transChart setup.M setup.ch.toCoordinates i q v₂ := by
  unfold transChart; simp only [map_add]

private lemma transChart_smul (i : Fin setup.M.H.count) (q : PlaneCoord × (Fin setup.M.H.dim → ℝ))
    (r : ℝ) (v : V) :
    transChart setup.M setup.ch.toCoordinates i q (r • v) =
      r • transChart setup.M setup.ch.toCoordinates i q v := by
  unfold transChart; simp only [map_smul]

/-- Helper: `ContDiffOn ℝ N` of `q ↦ transChart M c i (proj q) (v q)` when `v : E → V` is `C^N`. -/
private lemma contDiffOn_transChart_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin setup.M.H.count) {Ω_q : Set (PlaneCoord × (Fin setup.M.H.dim → ℝ))} {N : ℕ}
    (htr : ∀ v : V, ContDiffOn ℝ (N : WithTop ℕ∞)
      (fun q => transChart setup.M setup.ch.toCoordinates i q v) Ω_q)
    {S : Set E} {proj : E → PlaneCoord × (Fin setup.M.H.dim → ℝ)} {v : E → V}
    (hproj : ContDiffOn ℝ (N : WithTop ℕ∞) proj S) (hmaps : MapsTo proj S Ω_q)
    (hv : ContDiffOn ℝ (N : WithTop ℕ∞) v S) :
    ContDiffOn ℝ (N : WithTop ℕ∞)
      (fun x => transChart setup.M setup.ch.toCoordinates i (proj x) (v x)) S := by
  let M := setup.M
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hsum : ContDiffOn ℝ (N : WithTop ℕ∞)
      (fun x => ∑ b : Fin M.H.dim, M.H.frame (v x) b •
        transChart M setup.ch.toCoordinates i (proj x) (eV b)) S :=
    ContDiffOn.sum fun b _ =>
      (((ContinuousLinearMap.proj (R := ℝ) b).comp M.H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hv).smul
        ((htr (eV b)).comp hproj hmaps)
  refine hsum.congr fun x _ => ?_
  have hv_eq : v x = ∑ b : Fin M.H.dim, M.H.frame (v x) b • eV b := by
    apply M.H.frame.injective
    ext j
    simp only [eV, map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv_eq]
  unfold transChart
  simp only [map_sum, map_smul]
  rfl

/-- Helper: `ContDiffOn ℝ N` of `x ↦ jEndoChart M i (y x) (v x)`. -/
private lemma contDiffOn_jEndoChart_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin setup.M.H.count) {N : ℕ} {S : Set E}
    {y : E → PlaneCoord} {v : E → V}
    (hy : ContDiffOn ℝ (N : WithTop ℕ∞) y S) (hmaps : MapsTo y S (coverFitSet setup.M.H i))
    (hv : ContDiffOn ℝ (N : WithTop ℕ∞) v S) :
    ContDiffOn ℝ (N : WithTop ℕ∞) (fun x => jEndoChart setup.M i (y x) (v x)) S := by
  let M := setup.M
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hsum : ContDiffOn ℝ (N : WithTop ℕ∞)
      (fun x => ∑ b : Fin M.H.dim, M.H.frame (v x) b • jEndoChart M i (y x) (eV b)) S :=
    ContDiffOn.sum fun b _ =>
      (((ContinuousLinearMap.proj (R := ℝ) b).comp M.H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hv).smul
        (((contDiffOn_jEndoChart M i (eV b)).of_le (WithTop.coe_le_coe.mpr le_top)).comp hy hmaps)
  refine hsum.congr fun x _ => ?_
  have hv_eq : v x = ∑ b : Fin M.H.dim, M.H.frame (v x) b • eV b := by
    apply M.H.frame.injective
    ext j
    simp only [eV, map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv_eq]
  unfold jEndoChart
  simp only [map_sum, map_smul]
  rfl

set_option maxHeartbeats 2400000 in
/-- Full smooth local chart formula for `setup.M.H.target (rawOp fd mp b u e) l i j y` on `Ui`. -/
theorem exists_local_rawOp_formula (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    (i : Fin setup.M.H.count) {Ui : Set PlaneCoord} (_hUi : IsOpen Ui)
    (hUfit : IsChartRelCompact Ui (coverFitSet setup.M.H i)) (N : ℕ) :
    let m := n + setup.S.stab.ℓ
    let EB := BaseModel g m
    let r_pts := ∑ k, (α k).r
    let dE := Module.finrank ℝ setup.M.E
    let bE := Module.finBasis ℝ setup.M.E
    let eB := chartAt EB setup.S.s
    let eNk : Fin r_pts → PartialHomeomorph setup.a.val.domain.curve.N ℂ :=
      fun k => chartAt ℂ (mp.z_mov 0 k)
    ∃ (rB rP ρ : ℝ) (Ω_q : Set (PlaneCoord × (Fin setup.M.H.dim → ℝ)))
      (A_dbar : Fin 2 → Fin setup.M.H.dim →
        (EB × (Fin r_pts → ℂ) × PlaneCoord × (Fin setup.M.H.dim → ℝ)) → ℝ)
      (B_dbar : Fin 2 → Fin setup.M.H.dim → Fin 2 → Fin setup.M.H.dim →
        (EB × (Fin r_pts → ℂ) × PlaneCoord × (Fin setup.M.H.dim → ℝ)) → ℝ)
      (P_pert : Fin dE → Fin 2 → Fin setup.M.H.dim →
        (EB × (Fin r_pts → ℂ) × PlaneCoord × (Fin setup.M.H.dim → ℝ)) → ℝ),
      0 < rB ∧ 0 < rP ∧ 0 < ρ ∧ IsOpen Ω_q ∧
      closure Ui ×ˢ closedBall (0 : Fin setup.M.H.dim → ℝ) ρ ⊆ Ω_q ∧
      (∀ xB ∈ ball (eB setup.S.s) rB, xB ∈ eB.target ∧ eB.symm xB ∈ mp.V_B_pts) ∧
      (∀ k (zC : ℂ), zC ∈ ball (eNk k (mp.z_mov 0 k)) rP → zC ∈ (eNk k).target) ∧
      let Ω_all := ball (eB setup.S.s) rB ×ˢ
        (Set.pi Set.univ fun k => ball (eNk k (mp.z_mov 0 k)) rP) ×ˢ Ω_q
      (∀ l j, ContDiffOn ℝ (N : WithTop ℕ∞) (A_dbar l j) Ω_all) ∧
      (∀ l j m' j', ContDiffOn ℝ (N : WithTop ℕ∞) (B_dbar l j m' j') Ω_all) ∧
      (∀ a_idx l j, ContDiffOn ℝ (N : WithTop ℕ∞) (P_pert a_idx l j) Ω_all) ∧
      ∀ (b : setup.S.P.B), b ∈ eB.source → eB b ∈ ball (eB setup.S.s) rB →
        ∀ (u : setup.M.U), u ∈ mp.U_pts →
        (∀ k, mp.z_mov u k ∈ (eNk k).source ∧
          eNk k (mp.z_mov u k) ∈ ball (eNk k (mp.z_mov 0 k)) rP) →
        (∀ y ∈ Ui, (y, fun j' => setup.M.H.source (setup.M.ξ u) i j' y) ∈ Ω_q) →
        ∀ (e : setup.M.E) (l : Fin 2) (j : Fin setup.M.H.dim) (y : PlaneCoord), y ∈ Ui →
        let q_all := (eB b, fun k => eNk k (mp.z_mov u k), y,
          fun j' => setup.M.H.source (setup.M.ξ u) i j' y)
        setup.M.H.target (rawOp fd mp b u e) l i j y =
          A_dbar l j q_all +
          ∑ m' : Fin 2, ∑ j' : Fin setup.M.H.dim,
            B_dbar l j m' j' q_all *
              fderiv ℝ (setup.M.H.source (setup.M.ξ u) i j') y (planeDir m') +
          ∑ a_idx : Fin dE,
            (bE.repr (setup.M.coeff.symm setup.a.val.param + e) a_idx) *
              P_pert a_idx l j q_all := by
  classical
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 setup.a.val.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let m := n + setup.S.stab.ℓ
  let EB := BaseModel g m
  let ET := TotalModel g m
  haveI : IsManifold 𝓘(ℝ, EB) ∞ setup.S.P.B := isManifold_real_of_complex
  haveI : IsManifold 𝓘(ℝ, ET) ∞ setup.S.P.T := isManifold_real_of_complex
  let M := setup.M
  let c := setup.ch.toCoordinates
  let r_pts := ∑ k, (α k).r
  let dE := Module.finrank ℝ M.E
  let bE := Module.finBasis ℝ M.E
  let eB := chartAt EB setup.S.s
  let eNk : Fin r_pts → PartialHomeomorph setup.a.val.domain.curve.N ℂ :=
    fun k => chartAt ℂ (mp.z_mov 0 k)
  obtain ⟨ρ, Ω_q, hρ, hΩ_q_open, hΩ_q_sub, hΩ_q_fit, hexp_cd, htr_cd⟩ :=
    exists_open_exp_trans_contDiffOn (setup := setup) i hUfit N
  -- Balls around `eB S.s` and `eNk k (mp.z_mov 0 k)`.
  have hB_open : IsOpen (eB.target ∩ eB.symm ⁻¹' mp.V_B_pts) :=
    eB.continuousOn_invFun.isOpen_inter_preimage eB.open_target mp.isOpen_V_B_pts
  have hB_mem : eB setup.S.s ∈ eB.target ∩ eB.symm ⁻¹' mp.V_B_pts :=
    ⟨mem_chart_target EB setup.S.s, by
      show eB.symm (eB setup.S.s) ∈ mp.V_B_pts
      rw [eB.left_inv (mem_chart_source EB setup.S.s)]; exact mp.s_mem_V_B_pts⟩
  obtain ⟨rB, hrB, hballB⟩ := Metric.isOpen_iff.1 hB_open _ hB_mem
  have hP_ex : ∃ rP : ℝ, 0 < rP ∧ ∀ k : Fin r_pts, ball (eNk k (mp.z_mov 0 k)) rP ⊆ (eNk k).target := by
    have h1 : ∀ k : Fin r_pts, ∃ rk : ℝ, 0 < rk ∧ ball (eNk k (mp.z_mov 0 k)) rk ⊆ (eNk k).target :=
      fun k => Metric.isOpen_iff.1 (eNk k).open_target _ (mem_chart_target ℂ (mp.z_mov 0 k))
    choose rk hrk hbk using h1
    by_cases hne : (Finset.univ : Finset (Fin r_pts)).Nonempty
    · refine ⟨Finset.univ.inf' hne rk, (Finset.lt_inf'_iff hne).2 fun k _ => hrk k, fun k => ?_⟩
      exact (Metric.ball_subset_ball (Finset.inf'_le rk (Finset.mem_univ k))).trans (hbk k)
    · exact ⟨1, one_pos, fun k => absurd (Finset.mem_univ k) (Finset.not_nonempty_iff_eq_empty.1 hne ▸ Finset.not_mem_empty k)⟩
  obtain ⟨rP, hrP, hballP⟩ := hP_ex
  let Dom := EB × (Fin r_pts → ℂ) × PlaneCoord × (Fin M.H.dim → ℝ)
  let Ω_all : Set Dom :=
    ball (eB setup.S.s) rB ×ˢ (Set.pi Set.univ fun k => ball (eNk k (mp.z_mov 0 k)) rP) ×ˢ Ω_q
  have hΩ_all_open : IsOpen Ω_all :=
    isOpen_ball.prod ((isOpen_set_pi finite_univ fun _ _ => isOpen_ball).prod hΩ_q_open)
  -- Local `dbar` vector building blocks on `Ω_q`
  let dbarT0 : Fin 2 → PlaneCoord × (Fin M.H.dim → ℝ) → V := fun m' q =>
    transChart M c i q (fderiv ℝ (expChart M c i) q (planeDir m', 0))
  let dbarT1 : Fin M.H.dim → PlaneCoord × (Fin M.H.dim → ℝ) → V := fun j' q =>
    transChart M c i q (fderiv ℝ (expChart M c i) q (0, Pi.single j' 1))
  have hdbarT0_cd : ∀ m', ContDiffOn ℝ (N : WithTop ℕ∞) (dbarT0 m') Ω_q := fun m' => by
    have hfd : ContDiffOn ℝ (N : WithTop ℕ∞)
        (fun q => fderiv ℝ (expChart M c i) q (planeDir m', 0)) Ω_q :=
      (hexp_cd.fderiv_of_isOpen hΩ_q_open (m := N) (by simp)).clm_apply contDiffOn_const
    exact contDiffOn_transChart_comp (setup := setup) i htr_cd contDiffOn_id (mapsTo_id _) hfd
  have hdbarT1_cd : ∀ j', ContDiffOn ℝ (N : WithTop ℕ∞) (dbarT1 j') Ω_q := fun j' => by
    have hfd : ContDiffOn ℝ (N : WithTop ℕ∞)
        (fun q => fderiv ℝ (expChart M c i) q (0, Pi.single j' 1)) Ω_q :=
      (hexp_cd.fderiv_of_isOpen hΩ_q_open (m := N) (by simp)).clm_apply contDiffOn_const
    exact contDiffOn_transChart_comp (setup := setup) i htr_cd contDiffOn_id (mapsTo_id _) hfd
  -- `pulledJMat` in `eB` coordinates
  let jBMat : Fin 2 → Dom → PlaneCoord := fun l q => pulledJMat fd i l (eB.symm q.1, q.2.2.1)
  have hjBMat_cd : ∀ l, ContDiffOn ℝ (N : WithTop ℕ∞) (jBMat l) Ω_all := fun l => by
    have hpair : ContMDiffOn 𝓘(ℝ, Dom) (𝓘(ℝ, EB).prod 𝓘(ℝ, PlaneCoord)) ∞
        (fun q : Dom => (eB.symm q.1, q.2.2.1)) Ω_all :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞)).comp
        contDiff_fst.contMDiff.contMDiffOn fun q hq => (hballB hq.1).1).prod_mk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contMDiff.contMDiffOn
    have hcomp : ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, PlaneCoord) ∞ (jBMat l) Ω_all :=
      (contMDiffOn_pulledJMat fd hπ_smooth i l).comp hpair fun q hq =>
        ⟨mp.V_B_pts_sub (hballB hq.1).2, (hΩ_q_fit q.2.2 hq.2.2).1.1⟩
    exact (contMDiffOn_iff_contDiffOn.1 hcomp).of_le (WithTop.coe_le_coe.mpr le_top)
  -- Unprojected `dbar` terms `uDbar0`, `uDbar1`
  let uDbar0 : Fin 2 → Dom → V := fun l q =>
    (1 / 2 : ℝ) • (dbarT0 l q.2.2 +
      ∑ m' : Fin 2, jBMat l q m' • jEndoChart M i q.2.2.1 (dbarT0 m' q.2.2))
  let uDbar1 : Fin 2 → Fin 2 → Fin M.H.dim → Dom → V := fun l m' j' q =>
    (1 / 2 : ℝ) • ((if m' = l then dbarT1 j' q.2.2 else 0) +
      jBMat l q m' • jEndoChart M i q.2.2.1 (dbarT1 j' q.2.2))
  have hproj_q : ContDiffOn ℝ (N : WithTop ℕ∞) (fun q : Dom => q.2.2) Ω_all :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hproj_y : ContDiffOn ℝ (N : WithTop ℕ∞) (fun q : Dom => q.2.2.1) Ω_all :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hy_fit : MapsTo (fun q : Dom => q.2.2.1) Ω_all (coverFitSet M.H i) :=
    fun q hq => (hΩ_q_fit q.2.2 hq.2.2).1
  have huDbar0_cd : ∀ l, ContDiffOn ℝ (N : WithTop ℕ∞) (uDbar0 l) Ω_all := fun l =>
    contDiffOn_const.smul
      (((hdbarT0_cd l).comp hproj_q fun _ h => h.2.2).add
        (ContDiffOn.sum fun m' _ =>
          (((EuclideanSpace.proj m' : PlaneCoord →L[ℝ] ℝ).contDiff).comp_contDiffOn (hjBMat_cd l)).smul
            (contDiffOn_jEndoChart_comp (setup := setup) i hproj_y hy_fit
              ((hdbarT0_cd m').comp hproj_q fun _ h => h.2.2))))
  have huDbar1_cd : ∀ l m' j', ContDiffOn ℝ (N : WithTop ℕ∞) (uDbar1 l m' j') Ω_all := fun l m' j' => by
    have hterm1 : ContDiffOn ℝ (N : WithTop ℕ∞)
        (fun q : Dom => if m' = l then dbarT1 j' q.2.2 else 0) Ω_all := by
      split_ifs
      · exact (hdbarT1_cd j').comp hproj_q fun _ h => h.2.2
      · exact contDiffOn_const
    exact contDiffOn_const.smul
      (hterm1.add
        ((((EuclideanSpace.proj m' : PlaneCoord →L[ℝ] ℝ).contDiff).comp_contDiffOn (hjBMat_cd l)).smul
          (contDiffOn_jEndoChart_comp (setup := setup) i hproj_y hy_fit
            ((hdbarT1_cd j').comp hproj_q fun _ h => h.2.2))))
  -- Projected `A_dbar`, `B_dbar`
  let A_dbar : Fin 2 → Fin M.H.dim → Dom → ℝ := fun l j q =>
    (1 / 2 : ℝ) * (M.H.frame (uDbar0 l q) j +
      ∑ m' : Fin 2, jDomChart M i l q.2.2.1 m' * M.H.frame (jEndoChart M i q.2.2.1 (uDbar0 m' q)) j)
  let B_dbar : Fin 2 → Fin M.H.dim → Fin 2 → Fin M.H.dim → Dom → ℝ := fun l j m0 j' q =>
    (1 / 2 : ℝ) * (M.H.frame (uDbar1 l m0 j' q) j +
      ∑ m' : Fin 2, jDomChart M i l q.2.2.1 m' * M.H.frame (jEndoChart M i q.2.2.1 (uDbar1 m' m0 j' q)) j)
  have hframe_cd : ∀ {f : Dom → V} (j : Fin M.H.dim),
      ContDiffOn ℝ (N : WithTop ℕ∞) f Ω_all →
      ContDiffOn ℝ (N : WithTop ℕ∞) (fun q => M.H.frame (f q) j) Ω_all := fun j hf =>
    ((ContinuousLinearMap.proj (R := ℝ) j).comp M.H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hf
  have hjDom_cd : ∀ l m', ContDiffOn ℝ (N : WithTop ℕ∞) (fun q : Dom => jDomChart M i l q.2.2.1 m') Ω_all :=
    fun l m' =>
      ((EuclideanSpace.proj m' : PlaneCoord →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (((contDiffOn_jDomChart M i l).of_le (WithTop.coe_le_coe.mpr le_top)).comp hproj_y
          fun q hq => (hy_fit hq).1))
  have hA_cd : ∀ l j, ContDiffOn ℝ (N : WithTop ℕ∞) (A_dbar l j) Ω_all := fun l j =>
    contDiffOn_const.mul ((hframe_cd j (huDbar0_cd l)).add
      (ContDiffOn.sum fun m' _ => (hjDom_cd l m').mul
        (hframe_cd j (contDiffOn_jEndoChart_comp (setup := setup) i hproj_y hy_fit (huDbar0_cd m')))))
  have hB_cd : ∀ l j m0 j', ContDiffOn ℝ (N : WithTop ℕ∞) (B_dbar l j m0 j') Ω_all := fun l j m0 j' =>
    contDiffOn_const.mul ((hframe_cd j (huDbar1_cd l m0 j')).add
      (ContDiffOn.sum fun m' _ => (hjDom_cd l m').mul
        (hframe_cd j (contDiffOn_jEndoChart_comp (setup := setup) i hproj_y hy_fit (huDbar1_cd m' m0 j')))))
  -- Perturbation term `uPert` and projected `P_pert` via `setup.S.lam.smooth`!
  let gPert : Fin dE → (Fin r_pts → setup.S.P.T) × TangentBundle 𝓘(ℝ, ET) setup.S.P.T × X →
      TangentBundle 𝓘(ℝ, V) X := fun a_idx =>
    Classical.choose (setup.S.lam.smooth (setup.S.coeff.symm (M.coeff (bE a_idx))))
  have hgPert_sm : ∀ a_idx, ContMDiffOn
      ((ModelWithCorners.pi fun _ : Fin r_pts => 𝓘(ℝ, ET)).prod (𝓘(ℝ, ET).tangent.prod 𝓘(ℝ, V)))
      𝓘(ℝ, V).tangent ∞ (gPert a_idx)
      {p | setup.S.P.F.InFibreProduct 𝓘(ℝ, EB) 𝓘(ℝ, ET) p.1 p.2.1.proj ∧
        p.2.1.snd ∈ setup.S.P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) p.2.1.proj} := fun a_idx =>
    (Classical.choose_spec (setup.S.lam.smooth (setup.S.coeff.symm (M.coeff (bE a_idx))))).1
  have hgPert_eq : ∀ a_idx t p h xpt v,
      gPert a_idx (t, ⟨p, v.val⟩, xpt) =
        ⟨xpt, setup.S.lam.value (setup.S.coeff.symm (M.coeff (bE a_idx))) ⟨(t, p), h⟩ xpt v⟩ := fun a_idx =>
    (Classical.choose_spec (setup.S.lam.smooth (setup.S.coeff.symm (M.coeff (bE a_idx))))).2
  -- Smooth map `F_chart (xB, y) = fd.ψ (eB.symm xB) ((M.H.coord i).symm y)` and its `tangentMap` along `planeDir l`.
  let F_ch : EB × PlaneCoord → setup.S.P.T := fun p => fd.ψ (eB.symm p.1) ((M.H.coord i).symm p.2)
  let U_ch : Set (EB × PlaneCoord) := ball (eB setup.S.s) rB ×ˢ (M.H.coord i).target
  have hF_ch_sm : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) ∞ F_ch U_ch := by
    have h1 : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : EB × PlaneCoord => (eB.symm p.1, (M.H.coord i).symm p.2)) U_ch :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EB)) (x := setup.S.s)).comp contDiff_fst.contMDiff.contMDiffOn
        fun _ h => (hballB h.1).1).prod_mk
        ((M.H.inv i).comp contDiff_snd.contMDiff.contMDiffOn fun _ h => h.2)
    exact fd.ψ_smooth.comp h1 fun _ h => ⟨mp.V_B_pts_sub (hballB h.1).2, mem_univ _⟩
  let secL : Fin 2 → EB × PlaneCoord → TangentBundle 𝓘(ℝ, EB × PlaneCoord) (EB × PlaneCoord) :=
    fun l p => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EB × PlaneCoord)).symm
      (p, ((0 : EB), planeDir l))
  let tanF : Fin 2 → Dom → TangentBundle 𝓘(ℝ, ET) setup.S.P.T := fun l q =>
    tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F_ch U_ch (secL l (q.1, q.2.2.1))
  have htanF_eq : ∀ l, ∀ q ∈ Ω_all,
      tanF l q = ⟨fd.ψ (eB.symm q.1) ((M.H.coord i).symm q.2.2.1),
        dψ fd (eB.symm q.1) ((M.H.coord i).symm q.2.2.1)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm q.2.2.1 (planeDir l))⟩ := by
    intro l q hq
    have hUch_open : IsOpen U_ch := isOpen_ball.prod (M.H.coord i).open_target
    have hq_Uch : (q.1, q.2.2.1) ∈ U_ch := ⟨hq.1, (hΩ_q_fit q.2.2 hq.2.2).1.1⟩
    have hF_md : MDifferentiableAt 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F_ch (q.1, q.2.2.1) :=
      (hF_ch_sm.contMDiffAt (hUch_open.mem_nhds hq_Uch)).mdifferentiableAt (by simp)
    dsimp only [tanF]
    rw [tangentMapWithin_eq_tangentMap (p := secL l (q.1, q.2.2.1))
      (hUch_open.uniqueMDiffOn _ hq_Uch) hF_md]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F_ch (q.1, q.2.2.1) ((0 : EB), planeDir l) = _
    let ιq : PlaneCoord → EB × PlaneCoord := fun y => (q.1, y)
    have hι_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EB × PlaneCoord) ιq q.2.2.1 :=
      (contDiffAt_const.prod contDiffAt_id).contMDiffAt.mdifferentiableAt le_top
    have hc1 := mfderiv_comp q.2.2.1 (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, EB × PlaneCoord))
      (I'' := 𝓘(ℝ, ET)) (f := ιq) (g := F_ch) hF_md hι_md
    have hdι : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EB × PlaneCoord) ιq q.2.2.1 (planeDir l) =
        ((0 : EB), planeDir l) := by
      rw [mfderiv_eq_fderiv]
      have hhas : HasFDerivAt ιq ((0 : PlaneCoord →L[ℝ] EB).prod (ContinuousLinearMap.id ℝ PlaneCoord))
          q.2.2.1 := (hasFDerivAt_const q.1 q.2.2.1).prod (hasFDerivAt_id q.2.2.1)
      rw [hhas.fderiv]; rfl
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fd.ψ (eB.symm q.1))
        ((M.H.coord i).symm q.2.2.1) :=
      (contMDiff_ψ_fibre fd (mp.V_B_pts_sub (hballB hq.1).2) _).mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm q.2.2.1 :=
      ((M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds (hΩ_q_fit q.2.2 hq.2.2).1.1)).mdifferentiableAt
        (by simp)
    have hc2 := mfderiv_comp q.2.2.1 (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ET))
      (f := (M.H.coord i).symm) (g := fd.ψ (eB.symm q.1)) hψ_md hc_md
    have h1 := congrArg (fun L => L (planeDir l)) hc1
    have h2 := congrArg (fun L => L (planeDir l)) hc2
    rw [← hdι]
    exact h1.symm.trans h2
  -- Trivialized `gPert` in `chartAt V (M.H.center i)` followed by `transChart`!
  let eTX := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
  let rawPertV : Fin dE → Fin 2 → Dom → V := fun a_idx l q =>
    (eTX (gPert a_idx (fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k)),
      tanF l q,
      (chartAt V (M.H.center i)).symm (expChart M c i q.2.2)))).2
  let uPert : Fin dE → Fin 2 → Dom → V := fun a_idx l q =>
    transChart M c i q.2.2 (rawPertV a_idx l q)
  have huPert_cd : ∀ a_idx l, ContDiffOn ℝ (N : WithTop ℕ∞) (uPert a_idx l) Ω_all := fun a_idx l => by
    have hpts_sm : ContMDiffOn 𝓘(ℝ, Dom) (ModelWithCorners.pi fun _ : Fin r_pts => 𝓘(ℝ, ET)) ∞
        (fun q : Dom => fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k))) Ω_all := by
      have hk_sm : ∀ k : Fin r_pts, ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, ℂ) ∞
          (fun q : Dom => q.2.1 k) Ω_all := fun k =>
        ((contDiff_apply ℝ ℂ k).comp (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
      have hk_psi : ∀ k : Fin r_pts, ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, ET) ∞
          (fun q : Dom => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k))) Ω_all := fun k => by
        have h1 : ContMDiffOn 𝓘(ℝ, Dom) (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) ∞
            (fun q : Dom => (eB.symm q.1, (eNk k).symm (q.2.1 k))) Ω_all :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞)).comp
            contDiff_fst.contMDiff.contMDiffOn fun q hq => (hballB hq.1).1).prod_mk
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := mp.z_mov 0 k) (n := ∞)).comp
              (hk_sm k) fun q hq => hballP k (hq.2.1 k (mem_univ k)))
        exact fd.ψ_smooth.comp h1 fun q hq => ⟨mp.V_B_pts_sub (hballB hq.1).2, mem_univ _⟩
      intro q hq
      rw [contMDiffWithinAt_iff]
      exact ⟨tendsto_pi_nhds.2 fun k => (hk_psi k q hq).continuousWithinAt,
        contDiffWithinAt_pi.2 fun k => (contMDiffWithinAt_iff.1 (hk_psi k q hq)).2⟩
    have htan_sm : ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, ET).tangent ∞ (tanF l) Ω_all := by
      have hsec : ContMDiff 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, EB × PlaneCoord).tangent ∞ (secL l) :=
        (contMDiff_tangentBundleModelSpaceHomeomorph_symm
          (E := EB × PlaneCoord) (I := 𝓘(ℝ, EB × PlaneCoord))).comp
          (contDiff_id.prod contDiff_const).contMDiff
      have hpair : ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, EB × PlaneCoord) ∞
          (fun q : Dom => (q.1, q.2.2.1)) Ω_all :=
        (contDiff_fst.prod (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contMDiff.contMDiffOn
      have hUch_open : IsOpen U_ch := isOpen_ball.prod (M.H.coord i).open_target
      exact ((hF_ch_sm.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        hUch_open.uniqueMDiffOn).comp hsec.contMDiffOn fun _ h => h).comp
        hpair fun q hq => ⟨hq.1, (hΩ_q_fit q.2.2 hq.2.2).1.1⟩
    have hexp_X : ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, V) (N : WithTop ℕ∞)
        (fun q : Dom => (chartAt V (M.H.center i)).symm (expChart M c i q.2.2)) Ω_all := by
      have h1 : ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, V) (N : WithTop ℕ∞)
          (fun q : Dom => expChart M c i q.2.2) Ω_all :=
        contMDiffOn_iff_contDiffOn.2
          ((hexp_cd.of_le (by exact_mod_cast Nat.le_succ N)).comp hproj_q fun _ h => h.2.2)
      exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := M.H.center i) (n := ∞)).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp
        h1 fun q hq => (chartAt V (M.H.center i)).map_source (hΩ_q_fit q.2.2 hq.2.2).2
    have harg_sm : ContMDiffOn 𝓘(ℝ, Dom)
        ((ModelWithCorners.pi fun _ : Fin r_pts => 𝓘(ℝ, ET)).prod (𝓘(ℝ, ET).tangent.prod 𝓘(ℝ, V)))
        (N : WithTop ℕ∞)
        (fun q : Dom => (fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k)),
          tanF l q, (chartAt V (M.H.center i)).symm (expChart M c i q.2.2))) Ω_all :=
      (hpts_sm.of_le (WithTop.coe_le_coe.mpr le_top)).prod_mk
        ((htan_sm.of_le (WithTop.coe_le_coe.mpr le_top)).prod_mk hexp_X)
    have hg_comp : ContMDiffOn 𝓘(ℝ, Dom) 𝓘(ℝ, V).tangent (N : WithTop ℕ∞)
        (fun q : Dom => gPert a_idx (fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k)),
          tanF l q, (chartAt V (M.H.center i)).symm (expChart M c i q.2.2))) Ω_all := by
      refine ((hgPert_sm a_idx).of_le (WithTop.coe_le_coe.mpr le_top)).comp harg_sm fun q hq => ?_
      change setup.S.P.F.InFibreProduct 𝓘(ℝ, EB) 𝓘(ℝ, ET)
          (fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k))) (tanF l q).proj ∧
        (tanF l q).snd ∈ setup.S.P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (tanF l q).proj
      rw [htanF_eq l q hq]
      have hb_fd : eB.symm q.1 ∈ fd.V_B := mp.V_B_pts_sub (hballB hq.1).2
      refine ⟨⟨(fd.fibre_smooth _ hb_fd _ (fd.proj_ψ _ hb_fd _)).1, fun k =>
        ⟨(fd.fibre_smooth _ hb_fd _ (fd.proj_ψ _ hb_fd _)).1, by rw [fd.proj_ψ _ hb_fd, fd.proj_ψ _ hb_fd]⟩⟩,
        dψ_mem_vertical fd hb_fd _ _⟩
    have hraw_sm : ContDiffOn ℝ (N : WithTop ℕ∞) (rawPertV a_idx l) Ω_all := by
      refine contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn
        (((eTX.contMDiffOn (n := ∞)).of_le (WithTop.coe_le_coe.mpr le_top)).comp hg_comp fun q hq => ?_))
      change (gPert a_idx (fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k)),
        tanF l q, (chartAt V (M.H.center i)).symm (expChart M c i q.2.2))).proj ∈ eTX.baseSet
      rw [htanF_eq l q hq]
      have hb_fd : eB.symm q.1 ∈ fd.V_B := mp.V_B_pts_sub (hballB hq.1).2
      have hInF : setup.S.P.F.InFibreProduct 𝓘(ℝ, EB) 𝓘(ℝ, ET)
          (fun k => fd.ψ (eB.symm q.1) ((eNk k).symm (q.2.1 k)))
          (fd.ψ (eB.symm q.1) ((M.H.coord i).symm q.2.2.1)) :=
        ⟨(fd.fibre_smooth _ hb_fd _ (fd.proj_ψ _ hb_fd _)).1, fun k =>
          ⟨(fd.fibre_smooth _ hb_fd _ (fd.proj_ψ _ hb_fd _)).1, by rw [fd.proj_ψ _ hb_fd, fd.proj_ψ _ hb_fd]⟩⟩
      rw [hgPert_eq a_idx _ _ hInF _
        ⟨dψ fd (eB.symm q.1) ((M.H.coord i).symm q.2.2.1)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm q.2.2.1 (planeDir l)),
          dψ_mem_vertical fd hb_fd _ _⟩]
      show (chartAt V (M.H.center i)).symm (HighOrder.Dbar.expChart M c i q.2.2) ∈ (chartAt V (M.H.center i)).source
      rw [HighOrder.Dbar.expChart, (chartAt V (M.H.center i)).left_inv (hΩ_q_fit q.2.2 hq.2.2).2]
      exact (hΩ_q_fit q.2.2 hq.2.2).2
    exact contDiffOn_transChart_comp (setup := setup) i htr_cd hproj_q (fun _ h => h.2.2) hraw_sm
  let P_pert : Fin dE → Fin 2 → Fin M.H.dim → Dom → ℝ := fun a_idx l j q =>
    (1 / 2 : ℝ) * (M.H.frame (uPert a_idx l q) j +
      ∑ m' : Fin 2, jDomChart M i l q.2.2.1 m' * M.H.frame (jEndoChart M i q.2.2.1 (uPert a_idx m' q)) j)
  have hP_cd : ∀ a_idx l j, ContDiffOn ℝ (N : WithTop ℕ∞) (P_pert a_idx l j) Ω_all := fun a_idx l j =>
    contDiffOn_const.mul ((hframe_cd j (huPert_cd a_idx l)).add
      (ContDiffOn.sum fun m' _ => (hjDom_cd l m').mul
        (hframe_cd j (contDiffOn_jEndoChart_comp (setup := setup) i hproj_y hy_fit (huPert_cd a_idx m')))))
  refine ⟨rB, rP, ρ, Ω_q, A_dbar, B_dbar, P_pert, hrB, hrP, hρ, hΩ_q_open, hΩ_q_sub,
    fun xB hxB => hballB hxB, fun k zC hzC => hballP k hzC, hA_cd, hB_cd, hP_cd, ?_⟩
  -- Pointwise identity on `Ui`!
  intro b hb_src hb_ball u hu hu_pts hu_Ω e l j y hy
  let q_all : Dom := (eB b, fun k => eNk k (mp.z_mov u k), y, fun j' => M.H.source (M.ξ u) i j' y)
  have hq_mem : q_all ∈ Ω_all := ⟨hb_ball, fun k _ => (hu_pts k).2, hu_Ω y hy⟩
  have hb_pts : b ∈ mp.V_B_pts := by
    have h : eB.symm (eB b) ∈ mp.V_B_pts := (hballB hb_ball).2
    rwa [eB.left_inv hb_src] at h
  have hb_fd : b ∈ fd.V_B := mp.V_B_pts_sub hb_pts
  set z := (M.H.coord i).symm y
  set x₀ := setup.a.val.u (setup.a.val.domain.curve.ν z)
  set ξz := M.ξ u (setup.a.val.domain.curve.ν z)
  have hy_fit' : y ∈ coverFitSet M.H i := (hΩ_q_fit _ (hu_Ω y hy)).1
  have hlift_eq : Coords.liftPoint M i q_all.2.2 = ⟨x₀, ξz⟩ :=
    liftPoint_eq_fitSet M i (fun z' => M.ξ u (setup.a.val.domain.curve.ν z')) hy_fit'
  -- Step 1: `mfderiv (chartAt V (M.H.center i)) x₀ (c.transport x₀ ξz (d(vary u ∘ ν) z (d(coord i).symm y (planeDir m'))))`
  -- equals `dbarT0 m' q_all.2.2 + ∑ j', fderiv (source (ξ u) i j') y (planeDir m') • dbarT1 j' q_all.2.2`.
  have hchain_dir : ∀ m' : Fin 2,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m')))) =
      dbarT0 m' q_all.2.2 + ∑ j' : Fin M.H.dim,
        fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') • dbarT1 j' q_all.2.2 := by
    intro m'
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z :=
      (c.continuousRep u (mp.U_pts_sub hu) z).mdifferentiableAt (by simp)
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y :=
      ((M.H.inv i).mdifferentiableOn (mod_cast le_top) y hy_fit'.1).mdifferentiableAt
        ((M.H.coord i).open_target.mem_nhds hy_fit'.1)
    have hw_cd : ContDiffAt ℝ 1 (fun y' => (y', fun j' => M.H.source (M.ξ u) i j' y')) y :=
      contDiffAt_id.prod (contDiffAt_pi.2 fun j' =>
        (contDiffOn_source_fitSet M u i j').contDiffAt
          ((isOpen_coverFitSet M.H i).mem_nhds hy_fit'))
    have hΦ_diff : DifferentiableAt ℝ (HighOrder.Dbar.expChart M c i) q_all.2.2 := by
      have hle1 : (1 : WithTop ℕ∞) ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact (hexp_cd.contDiffAt (hΩ_q_open.mem_nhds (hu_Ω y hy))).differentiableAt hle1
    have hvary_mem : vary c u (setup.a.val.domain.curve.ν z) ∈ (chartAt V (M.H.center i)).source := by
      have h := (hΩ_q_fit _ (hu_Ω y hy)).2
      rwa [hlift_eq] at h
    have hmd_ch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
        (vary c u (setup.a.val.domain.curve.ν z)) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 _ hvary_mem).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hvary_mem)
    have hmd_chs : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z))) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hvary_mem)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hvary_mem))
    have hcomp_ev : (fun y' => (chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν ((M.H.coord i).symm y')))) =ᶠ[𝓝 y]
        (fun y' => HighOrder.Dbar.expChart M c i (y', fun j' => M.H.source (M.ξ u) i j' y')) := by
      filter_upwards [(isOpen_coverFitSet M.H i).mem_nhds hy_fit'] with y' hy'
      unfold HighOrder.Dbar.expChart vary Cover.source
      rw [liftPoint_eq_fitSet M i (fun z' => M.ξ u (setup.a.val.domain.curve.ν z')) hy']
    have hmf_ch : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
        (vary c u (setup.a.val.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m'))) =
        fderiv ℝ (HighOrder.Dbar.expChart M c i) q_all.2.2 (planeDir m', 0) +
          ∑ j' : Fin M.H.dim, fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
            fderiv ℝ (HighOrder.Dbar.expChart M c i) q_all.2.2 (0, Pi.single j' 1) := by
      have hc1 := mfderiv_comp y (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, V))
        (f := (M.H.coord i).symm) (g := vary c u ∘ setup.a.val.domain.curve.ν) hmd_u hmd_inv
      have hc2 := mfderiv_comp y (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (f := (vary c u ∘ setup.a.val.domain.curve.ν) ∘ (M.H.coord i).symm)
        (g := chartAt V (M.H.center i)) hmd_ch (hmd_u.comp y hmd_inv)
      have hlhs : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
          (vary c u (setup.a.val.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m'))) =
          fderiv ℝ (fun y' => HighOrder.Dbar.expChart M c i (y', fun j' => M.H.source (M.ξ u) i j' y')) y (planeDir m') := by
        rw [← mfderiv_eq_fderiv, ← hcomp_ev.mfderiv_eq]
        have h2 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V)
            (chartAt V (M.H.center i) ∘ (vary c u ∘ setup.a.val.domain.curve.ν) ∘ (M.H.coord i).symm) y (planeDir m') =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z))
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V)
                ((vary c u ∘ setup.a.val.domain.curve.ν) ∘ (M.H.coord i).symm) y (planeDir m')) := by
          rw [hc2]; rfl
        have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V)
            ((vary c u ∘ setup.a.val.domain.curve.ν) ∘ (M.H.coord i).symm) y (planeDir m') =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m')) := by
          rw [hc1]; rfl
        exact (h2.trans (congrArg _ h1)).symm
      rw [hlhs]
      change fderiv ℝ (HighOrder.Dbar.expChart M c i ∘
        fun y' => (y', fun j' => M.H.source (M.ξ u) i j' y')) y (planeDir m') = _
      rw [fderiv_comp y hΦ_diff (hw_cd.differentiableAt le_rfl)]
      simp only [ContinuousLinearMap.comp_apply]
      have hdw : fderiv ℝ (fun y' => (y', fun j' => M.H.source (M.ξ u) i j' y')) y (planeDir m') =
          (planeDir m', 0) + ∑ j' : Fin M.H.dim,
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') • (0, Pi.single j' (1 : ℝ)) := by
        have h1 : HasFDerivAt (fun y' => (y', fun j' => M.H.source (M.ξ u) i j' y'))
            ((ContinuousLinearMap.id ℝ PlaneCoord).prod
              (ContinuousLinearMap.pi fun j' => fderiv ℝ (M.H.source (M.ξ u) i j') y)) y :=
          (hasFDerivAt_id y).prod (hasFDerivAt_pi.2 fun j' =>
            ((contDiffOn_source_fitSet M u i j').contDiffAt
              ((isOpen_coverFitSet M.H i).mem_nhds hy_fit')).differentiableAt le_rfl |>.hasFDerivAt)
        rw [h1.fderiv]
        have hsum_fst : (∑ j' : Fin M.H.dim,
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
              ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ))).1 = 0 := by
          change LinearMap.fst ℝ PlaneCoord (Fin M.H.dim → ℝ) (∑ j' : Fin M.H.dim,
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
              ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ))) = 0
          rw [map_sum]
          simp
        have hsum_snd : (∑ j' : Fin M.H.dim,
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
              ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ))).2 =
            fun j' => fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') := by
          change LinearMap.snd ℝ PlaneCoord (Fin M.H.dim → ℝ) (∑ j' : Fin M.H.dim,
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
              ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ))) = _
          rw [map_sum]
          ext j'
          simp [Finset.sum_apply, Pi.single_apply]
        refine Prod.ext ?_ ?_
        · change planeDir m' = (planeDir m', (0 : Fin M.H.dim → ℝ)).1 +
            (∑ j' : Fin M.H.dim, fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
              ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ))).1
          rw [hsum_fst, add_zero]
        · change (fun j' => fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m')) =
            (planeDir m', (0 : Fin M.H.dim → ℝ)).2 +
            (∑ j' : Fin M.H.dim, fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m') •
              ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ))).2
          rw [hsum_snd, zero_add]
      rw [hdw, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j' _ => map_smul _ _ _
    have hch_left : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
          (vary c u (setup.a.val.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m')))) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m')) := by
      have hev : (chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i) =ᶠ[𝓝 (vary c u (setup.a.val.domain.curve.ν z))] id := by
        filter_upwards [(chartAt V (M.H.center i)).open_source.mem_nhds hvary_mem] with p hp
        exact (chartAt V (M.H.center i)).left_inv hp
      have hc := mfderiv_comp (vary c u (setup.a.val.domain.curve.ν z)) hmd_chs hmd_ch
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      exact congrArg (fun L : V →L[ℝ] V => L
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m')))) hc.symm
    rw [← hch_left, hmf_ch]
    have htr_eq : ∀ w : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
          ((chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z))) w)) =
        transChart M c i q_all.2.2 w := fun w => by
      unfold transChart vary; rw [hlift_eq]
    rw [htr_eq, transChart_add]
    congr 1
    have htr_sum : ∀ (s : Finset (Fin M.H.dim)) (f : Fin M.H.dim → V),
        transChart M c i q_all.2.2 (∑ j' ∈ s, f j') = ∑ j' ∈ s, transChart M c i q_all.2.2 (f j') := by
      intro s f; unfold transChart; simp only [map_sum]
    rw [htr_sum]
    exact Finset.sum_congr rfl fun j' _ => transChart_smul i q_all.2.2 _ _
  -- Step 2: `mfderiv (chartAt V (M.H.center i)) x₀ (c.transport x₀ ξz (unprojRes fd mp b u e z (d(coord i).symm y (planeDir m'))))`
  -- equals `uDbar0 m' q_all + ∑ m0 j', fderiv ... • uDbar1 m' m0 j' q_all + ∑ a_idx, bE.repr ... • uPert a_idx m' q_all`.
  have hJ_pull : ∀ w : TangentSpace 𝓘(ℝ, V) x₀,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀ (J.ac.endo x₀ w) =
      jEndoChart M i y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀ w) := fun w => by
    have hmd_ch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀ :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x₀ hy_fit'.2).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hy_fit'.2)
    have hmd_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x₀) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hy_fit'.2)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hy_fit'.2))
    have hev : (chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i) =ᶠ[𝓝 x₀] id := by
      filter_upwards [(chartAt V (M.H.center i)).open_source.mem_nhds hy_fit'.2] with p hp
      exact (chartAt V (M.H.center i)).left_inv hp
    have hc := mfderiv_comp x₀ hmd_s hmd_ch
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x₀)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀ w) = w :=
      congrArg (fun L => L w) hc.symm
    change _ = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
      (J.ac.endo x₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x₀) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀ w)))
    rw [h1]
  have hcoord_back : ∀ w : ℂ,
      w = ∑ m' : Fin 2, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z w m') •
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m') := fun w => by
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y :=
      ((M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_fit'.1)).mdifferentiableAt (by simp)
    have hmd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z :=
      ((M.H.smooth i).contMDiffAt ((M.H.coord i).open_source.mem_nhds
        ((M.H.coord i).map_target hy_fit'.1))).mdifferentiableAt (by simp)
    have hev : (M.H.coord i).symm ∘ M.H.coord i =ᶠ[𝓝 z] id := by
      filter_upwards [(M.H.coord i).open_source.mem_nhds ((M.H.coord i).map_target hy_fit'.1)] with p hp
      exact (M.H.coord i).left_inv hp
    have hc := mfderiv_comp z (by rwa [(M.H.coord i).right_inv hy_fit'.1]) hmd_c
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm ((M.H.coord i) z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z w) = w :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc.symm
    have hcz : (M.H.coord i) z = y := (M.H.coord i).right_inv hy_fit'.1
    rw [hcz] at h1
    let u : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z w
    have hdec : u = ∑ m' : Fin 2, u m' • planeDir m' := by
      ext a; simp [planeDir, Fin.sum_univ_two]; fin_cases a <;> simp
    calc w = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y u := h1.symm
      _ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (∑ m' : Fin 2, u m' • planeDir m') := by
          rw [← hdec]
      _ = ∑ m' : Fin 2, u m' • mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m') := by
          rw [map_sum]; exact Finset.sum_congr rfl fun m' _ => map_smul _ _ _
  have hjE_add : ∀ (v₁ v₂ : V), jEndoChart M i y (v₁ + v₂) = jEndoChart M i y v₁ + jEndoChart M i y v₂ :=
    fun v₁ v₂ => by unfold jEndoChart; simp only [map_add]
  have hjE_smul : ∀ (r : ℝ) (v : V), jEndoChart M i y (r • v) = r • jEndoChart M i y v :=
    fun r v => by unfold jEndoChart; simp only [map_smul]
  have hjE_sum : ∀ {κ : Type} (s : Finset κ) (f : κ → V),
      jEndoChart M i y (∑ a ∈ s, f a) = ∑ a ∈ s, jEndoChart M i y (f a) :=
    fun s f => by unfold jEndoChart; simp only [map_sum]
  have hunproj_eq : ∀ l' : Fin 2,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz (unprojRes fd mp b u e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')))) =
      uDbar0 l' q_all +
        (∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
          fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) • uDbar1 l' m0 j' q_all) +
        ∑ a_idx : Fin dE,
          bE.repr (M.coeff.symm setup.a.val.param + e) a_idx • uPert a_idx l' q_all := by
    intro l'
    unfold unprojRes
    rw [map_add, map_add]
    have hdbar_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz (dbarTerm fd b u z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')))) =
        uDbar0 l' q_all + ∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
          fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) • uDbar1 l' m0 j' q_all := by
      unfold dbarTerm AN.antilinearPart
      rw [map_smul, map_add]
      have hcl : c.transport x₀ ξz
          (J.ac.endo (vary c u (setup.a.val.domain.curve.ν z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => vary c u (setup.a.val.domain.curve.ν q)) z
              (pulledJ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))))) =
          J.ac.endo x₀ (c.transport x₀ ξz
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => vary c u (setup.a.val.domain.curve.ν q)) z
              (pulledJ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))))) := by
        unfold vary; exact c.complexLinear x₀ ξz _
      rw [hcl, map_smul, map_add, hJ_pull]
      have hj_dec := hcoord_back (pulledJ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')))
      have hjb_eq : ∀ m0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z
          (pulledJ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))) m0 =
          jBMat l' q_all m0 := fun m0 => by
        simp only [jBMat, q_all, eB.left_inv hb_src, pulledJMat, z]; rfl
      have hJ_dbar : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
          (c.transport x₀ ξz
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
              (pulledJ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))))) =
          ∑ m0 : Fin 2, jBMat l' q_all m0 •
            (dbarT0 m0 q_all.2.2 + ∑ j' : Fin M.H.dim,
              fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) • dbarT1 j' q_all.2.2) := by
        conv_lhs => rw [hj_dec]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m0 _ => ?_
        rw [map_smul, map_smul, map_smul, hjb_eq m0, hchain_dir m0]
      let t_lhs1 : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))))
      let t_lhs2 : V := jEndoChart M i y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c u ∘ setup.a.val.domain.curve.ν) z
            (pulledJ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))))))
      change (1 / 2 : ℝ) • (t_lhs1 + t_lhs2) = _
      have ht1 : t_lhs1 = dbarT0 l' q_all.2.2 + ∑ j' : Fin M.H.dim,
          fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir l') • dbarT1 j' q_all.2.2 := hchain_dir l'
      have ht2 : t_lhs2 = jEndoChart M i y (∑ m0 : Fin 2, jBMat l' q_all m0 •
          (dbarT0 m0 q_all.2.2 + ∑ j' : Fin M.H.dim,
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) • dbarT1 j' q_all.2.2)) :=
        congrArg (jEndoChart M i y) hJ_dbar
      rw [ht1, ht2]
      simp only [uDbar0, uDbar1, hjE_sum, hjE_add, hjE_smul,
        map_add, map_sum, map_smul, smul_add, Finset.smul_sum]
      simp only [Finset.sum_add_distrib, hjE_add, hjE_sum, hjE_smul, smul_add, Finset.smul_sum, smul_smul]
      have hcomm : (∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
          (fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) * (1 / 2 : ℝ)) •
            (if m0 = l' then dbarT1 j' q_all.2.2 else 0)) =
          ∑ j' : Fin M.H.dim,
            ((1 / 2 : ℝ) * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir l')) • dbarT1 j' q_all.2.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_eq_single l']
        · simp only [↓reduceIte]
          congr 1
          ring
        · intro m0 _ hm0
          simp only [hm0, ↓reduceIte, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ l') h
      rw [hcomm]
      have hcomm2 : (∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
          (fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) * ((1 / 2 : ℝ) * jBMat l' q_all m0)) •
            jEndoChart M i y (dbarT1 j' q_all.2.2)) =
          ∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
            ((1 / 2 : ℝ) * (jBMat l' q_all m0 * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0))) •
              jEndoChart M i y (dbarT1 j' q_all.2.2) :=
        Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun j' _ => by congr 1; ring
      rw [hcomm2]
      exact add_add_add_comm (G := V) _ _ _ _
    have hpert_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz (pertTerm fd mp b u e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')))) =
        ∑ a_idx : Fin dE,
          bE.repr (M.coeff.symm setup.a.val.param + e) a_idx • uPert a_idx l' q_all := by
      let p_lam : {p : (Fin r_pts → setup.S.P.T) × setup.S.P.T //
          setup.S.P.F.InFibreProduct 𝓘(ℝ, EB) 𝓘(ℝ, ET) p.1 p.2} :=
        ⟨(movedPts fd mp b u, fd.ψ b z), movedPts_inFibreProduct fd mp hb_fd u z⟩
      let x_lam : X := vary c u (setup.a.val.domain.curve.ν z)
      let w_lam : setup.S.P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) p_lam.val.2 :=
        ⟨dψ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')),
          dψ_mem_vertical fd hb_fd z _⟩
      have hpert_unfold : pertTerm fd mp b u e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')) =
          setup.S.lam.value (setup.S.coeff.symm (M.coeff (M.coeff.symm setup.a.val.param + e)))
            p_lam x_lam w_lam := by
        unfold pertTerm
        exact dif_pos hb_fd
      rw [hpert_unfold]
      have he_sum : setup.S.coeff.symm (M.coeff (M.coeff.symm setup.a.val.param + e)) =
          ∑ a_idx : Fin dE, bE.repr (M.coeff.symm setup.a.val.param + e) a_idx •
            setup.S.coeff.symm (M.coeff (bE a_idx)) := by
        conv_lhs => rw [← bE.sum_repr (M.coeff.symm setup.a.val.param + e)]
        simp only [map_sum, map_smul]
        rfl
      have hlam_sum : ∀ (s : Finset (Fin dE)) (f : Fin dE → setup.S.E)
          (p : {p : (Fin r_pts → setup.S.P.T) × setup.S.P.T // setup.S.P.F.InFibreProduct _ _ p.1 p.2})
          (xpt : X) (w : setup.S.P.F.vertical _ _ p.val.2),
          setup.S.lam.value (∑ a ∈ s, f a) p xpt w = ∑ a ∈ s, setup.S.lam.value (f a) p xpt w := by
        intro s f p xpt w
        induction s using Finset.induction_on with
        | empty => simp [setup.S.lam.value.map_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, setup.S.lam.value.map_add]
          exact congrArg (setup.S.lam.value (f a) p xpt w + ·) ih
      have hlam_val : setup.S.lam.value (setup.S.coeff.symm (M.coeff (M.coeff.symm setup.a.val.param + e)))
          p_lam x_lam w_lam =
          ∑ a_idx : Fin dE, bE.repr (M.coeff.symm setup.a.val.param + e) a_idx •
            setup.S.lam.value (setup.S.coeff.symm (M.coeff (bE a_idx))) p_lam x_lam w_lam := by
        calc setup.S.lam.value (setup.S.coeff.symm (M.coeff (M.coeff.symm setup.a.val.param + e))) p_lam x_lam w_lam
            = setup.S.lam.value (∑ a_idx : Fin dE, bE.repr (M.coeff.symm setup.a.val.param + e) a_idx •
                setup.S.coeff.symm (M.coeff (bE a_idx))) p_lam x_lam w_lam :=
              congrArg (fun v => setup.S.lam.value v p_lam x_lam w_lam) he_sum
          _ = ∑ a_idx : Fin dE, setup.S.lam.value (bE.repr (M.coeff.symm setup.a.val.param + e) a_idx •
                setup.S.coeff.symm (M.coeff (bE a_idx))) p_lam x_lam w_lam :=
              hlam_sum Finset.univ _ p_lam x_lam w_lam
          _ = ∑ a_idx : Fin dE, bE.repr (M.coeff.symm setup.a.val.param + e) a_idx •
                setup.S.lam.value (setup.S.coeff.symm (M.coeff (bE a_idx))) p_lam x_lam w_lam :=
              Finset.sum_congr rfl fun a_idx _ =>
                congrArg (fun f => f p_lam x_lam w_lam) (setup.S.lam.value.map_smul _ _)
      rw [hlam_val, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a_idx _ => ?_
      rw [map_smul, map_smul]
      congr 1
      -- Show `mfderiv (chartAt V (M.H.center i)) x₀ (c.transport x₀ ξz (S.lam.value ...)) = uPert a_idx l' q_all`
      have hpts_q : (fun k => fd.ψ (eB.symm q_all.1) ((eNk k).symm (q_all.2.1 k))) = movedPts fd mp b u := by
        funext k
        simp only [q_all, movedPts, eB.left_inv hb_src, (eNk k).left_inv (hu_pts k).1]
      have hexp_q : (chartAt V (M.H.center i)).symm (HighOrder.Dbar.expChart M c i q_all.2.2) =
          vary c u (setup.a.val.domain.curve.ν z) := by
        unfold HighOrder.Dbar.expChart vary
        rw [hlift_eq, (chartAt V (M.H.center i)).left_inv (by
          have h := (hΩ_q_fit _ (hu_Ω y hy)).2; rwa [hlift_eq] at h)]
      have hvary_mem : vary c u (setup.a.val.domain.curve.ν z) ∈ (chartAt V (M.H.center i)).source := by
        have h := (hΩ_q_fit _ (hu_Ω y hy)).2; rwa [hlift_eq] at h
      let lam_v := setup.S.lam.value (setup.S.coeff.symm (M.coeff (bE a_idx)))
        ⟨(movedPts fd mp b u, fd.ψ b z), movedPts_inFibreProduct fd mp hb_fd u z⟩
        (vary c u (setup.a.val.domain.curve.ν z))
        ⟨dψ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')),
          dψ_mem_vertical fd hb_fd z _⟩
      have htan_q : tanF l' q_all = ⟨fd.ψ b z,
          dψ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l'))⟩ := by
        rw [htanF_eq l' q_all hq_mem]
        exact Bundle.TotalSpace.ext (by simp only [q_all, eB.left_inv hb_src, z])
          (by simp only [q_all, eB.left_inv hb_src, z]; exact HEq.rfl)
      have hraw_val : rawPertV a_idx l' q_all =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z))
            lam_v := by
        unfold rawPertV
        rw [htan_q, hpts_q, hexp_q]
        rw [hgPert_eq a_idx (movedPts fd mp b u) (fd.ψ b z)
          (movedPts_inFibreProduct fd mp hb_fd u z) (vary c u (setup.a.val.domain.curve.ν z))
          ⟨dψ fd b z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l')),
            dψ_mem_vertical fd hb_fd z _⟩]
        have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
            (vary c u (setup.a.val.domain.curve.ν z)) =
            eTX.continuousLinearMapAt ℝ (vary c u (setup.a.val.domain.curve.ν z)) := by
          rw [mfderiv_chartAt_eq_tangentCoordChange hvary_mem]
          exact (TangentBundle.trivializationAt_continuousLinearMapAt hvary_mem).symm
        rw [hmf]
        exact (congrFun (eTX.coe_linearMapAt_of_mem (R := ℝ) hvary_mem) lam_v).symm
      have hmd_ch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
          (vary c u (setup.a.val.domain.curve.ν z)) :=
        ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 _ hvary_mem).mdifferentiableAt
          ((chartAt V (M.H.center i)).open_source.mem_nhds hvary_mem)
      have hmd_chs : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
          ((chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z))) :=
        ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
          ((chartAt V (M.H.center i)).map_source hvary_mem)).mdifferentiableAt
          ((chartAt V (M.H.center i)).open_target.mem_nhds
            ((chartAt V (M.H.center i)).map_source hvary_mem))
      have hev : (chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i) =ᶠ[𝓝 (vary c u (setup.a.val.domain.curve.ν z))] id := by
        filter_upwards [(chartAt V (M.H.center i)).open_source.mem_nhds hvary_mem] with p hp
        exact (chartAt V (M.H.center i)).left_inv hp
      have hc := mfderiv_comp (vary c u (setup.a.val.domain.curve.ν z)) hmd_chs hmd_ch
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      unfold uPert transChart
      rw [hlift_eq, hraw_val]
      have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
          ((chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
            (vary c u (setup.a.val.domain.curve.ν z)) lam_v) = lam_v :=
        congrArg (fun L : V →L[ℝ] V => L lam_v) hc.symm
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀ (c.transport x₀ ξz lam_v) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
          (c.transport x₀ ξz (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
            ((chartAt V (M.H.center i)) (vary c u (setup.a.val.domain.curve.ν z)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
              (vary c u (setup.a.val.domain.curve.ν z)) lam_v)))
      rw [h1]
    rw [hdbar_eq, hpert_eq]
  -- Step 3: Expand `M.H.target (rawOp fd mp b u e) l i j y` via `proj01`, `c.complexLinear`, `jDomChart`, and `hunproj_eq`!
  unfold Cover.target Cover.components rawOp proj01
  dsimp only [z, x₀, ξz]
  have hcl_proj : c.transport x₀ ξz
      (J.ac.endo (vary c u (setup.a.val.domain.curve.ν z))
        (unprojRes fd mp b u e z (setup.a.val.domain.curve.surface.j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l))))) =
      J.ac.endo x₀ (c.transport x₀ ξz
        (unprojRes fd mp b u e z (setup.a.val.domain.curve.surface.j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l))))) := by
    unfold vary; exact c.complexLinear x₀ ξz _
  rw [map_smul, map_add, hcl_proj, map_smul, map_add, hJ_pull, map_smul, map_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hj0_dec := hcoord_back (setup.a.val.domain.curve.surface.j z
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)))
  have hunproj_j0 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
      (c.transport x₀ ξz (unprojRes fd mp b u e z (setup.a.val.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l))))) =
      ∑ m' : Fin 2, jDomChart M i l y m' •
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
          (c.transport x₀ ξz (unprojRes fd mp b u e z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m')))) := by
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz (unprojResLin fd mp b u e z (setup.a.val.domain.curve.surface.j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l))))) = _
    conv_lhs => rw [hj0_dec]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [map_smul, map_smul, map_smul]
    rfl
  change (1 / 2 : ℝ) * (M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
      (c.transport x₀ ξz (unprojRes fd mp b u e z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l))))) j +
    M.H.frame (jEndoChart M i y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
      (c.transport x₀ ξz (unprojRes fd mp b u e z (setup.a.val.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l))))))) j) = _
  rw [hunproj_j0]
  have hjEndo_sum : jEndoChart M i y (∑ m' : Fin 2, jDomChart M i l y m' •
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
        (c.transport x₀ ξz (unprojRes fd mp b u e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m'))))) =
      ∑ m' : Fin 2, jDomChart M i l y m' • jEndoChart M i y
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x₀
          (c.transport x₀ ξz (unprojRes fd mp b u e z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m'))))) := by
    unfold jEndoChart; simp only [map_sum, map_smul]
  rw [hjEndo_sum, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hunproj_eq]
  simp only [hjE_add, hjE_sum, hjE_smul,
    map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    A_dbar, B_dbar, P_pert]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  -- Reorder finite sums to match `A_dbar + ∑ m0, ∑ j', B_dbar * fderiv + ∑ a_idx, repr * P_pert`
  have hs1 : (∑ m' : Fin 2, ∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
      (1 / 2 : ℝ) * (jDomChart M i l y m' *
        (fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) *
          M.H.frame (jEndoChart M i y (uDbar1 m' m0 j' q_all)) j))) =
      ∑ m0 : Fin 2, ∑ j' : Fin M.H.dim, ∑ m' : Fin 2,
        (1 / 2 : ℝ) * (jDomChart M i l y m' *
          M.H.frame (jEndoChart M i y (uDbar1 m' m0 j' q_all)) j) *
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun m' _ => by ring
  have hs2 : (∑ m' : Fin 2, ∑ a_idx : Fin dE,
      (1 / 2 : ℝ) * (jDomChart M i l y m' *
        ((bE.repr (M.coeff.symm setup.a.val.param) + bE.repr e) a_idx *
          M.H.frame (jEndoChart M i y (uPert a_idx m' q_all)) j))) =
      ∑ a_idx : Fin dE, ∑ m' : Fin 2,
        (bE.repr (M.coeff.symm setup.a.val.param) + bE.repr e) a_idx *
          ((1 / 2 : ℝ) * (jDomChart M i l y m' *
            M.H.frame (jEndoChart M i y (uPert a_idx m' q_all)) j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a_idx _ => Finset.sum_congr rfl fun m' _ => by ring
  have hs3 : (∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
      (1 / 2 : ℝ) * (fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) *
        M.H.frame (uDbar1 l m0 j' q_all) j)) =
      ∑ m0 : Fin 2, ∑ j' : Fin M.H.dim,
        (1 / 2 : ℝ) * M.H.frame (uDbar1 l m0 j' q_all) j *
          fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m0) :=
    Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun j' _ => by ring
  have hs4 : (∑ a_idx : Fin dE,
      (1 / 2 : ℝ) * ((bE.repr (M.coeff.symm setup.a.val.param) + bE.repr e) a_idx *
        M.H.frame (uPert a_idx l q_all) j)) =
      ∑ a_idx : Fin dE,
        (bE.repr (M.coeff.symm setup.a.val.param) + bE.repr e) a_idx *
          ((1 / 2 : ℝ) * M.H.frame (uPert a_idx l q_all) j) :=
    Finset.sum_congr rfl fun a_idx _ => by ring
  rw [hs1, hs2, hs3, hs4]
  dsimp only [q_all, M, dE, bE, eB, eNk]
  have h6 : ∀ a1 b1 c1 a2 b2 c2 : ℝ,
      (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
    intros; ring
  exact h6 _ _ _ _ _ _

end ChartFormula

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
