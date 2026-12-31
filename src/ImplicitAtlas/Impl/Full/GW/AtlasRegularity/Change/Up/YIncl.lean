import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-! Target Sobolev inclusion `M₀.Y ↪ M.Y` for `XT3_GW_REG_CHANGE_UP`. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem contDiffOn_target_change (H H₀ : Cover a) (i : Fin H.count) (i' : Fin H₀.count)
    {s : NormalizedSections J a.domain a.u} (hform : Form a s)
    {m : ℕ} (hs : ∀ l' j', ContDiffOn ℝ m (H₀.target s l' i' j') (H₀.core i'))
    (l : Fin 2) (j : Fin H.dim) :
    let O : Set PlaneCoord :=
      (H.coord i).target ∩
      (H.coord i).symm ⁻¹' ((H₀.coord i').source ∩ (H₀.coord i') ⁻¹' H₀.core i' ∩
        (a.u ∘ a.domain.curve.ν) ⁻¹'
          ((chartAt V (H.center i)).source ∩ (chartAt V (H₀.center i')).source))
    ContDiffOn ℝ m (H.target s l i j) O := by
  intro O
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  have hO_open : IsOpen O :=
    (H.coord i).continuousOn_symm.isOpen_inter_preimage (H.coord i).open_target
      (((H₀.coord i').isOpen_inter_preimage (H₀.isOpen i')).inter
        (((chartAt V (H.center i)).open_source.inter
          (chartAt V (H₀.center i')).open_source).preimage hu.continuous))
  let Φ : PlaneCoord → PlaneCoord := fun x => H₀.coord i' ((H.coord i).symm x)
  have hΦ_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ O :=
    (H₀.smooth i').comp ((H.inv i).mono Set.inter_subset_left) (fun x hx => hx.2.1.1)
  have hΦ : ContDiffOn ℝ ∞ Φ O := contMDiffOn_iff_contDiffOn.mp hΦ_md
  let ψ : PlaneCoord → V := fun x =>
    chartAt V (H₀.center i') (a.u (a.domain.curve.ν ((H.coord i).symm x)))
  have hψ : ContDiffOn ℝ ∞ ψ O :=
    contMDiffOn_iff_contDiffOn.mp <| contMDiffOn_chart.comp
      (hu.comp_contMDiffOn ((H.inv i).mono Set.inter_subset_left)) (fun x hx => hx.2.2.2)
  let transX : V → V := (chartAt V (H₀.center i')).symm.trans (chartAt V (H.center i))
  let domX : Set V := ((chartAt V (H₀.center i')).symm.trans (chartAt V (H.center i))).source
  have hdomX_open : IsOpen domX :=
    ((chartAt V (H₀.center i')).symm.trans (chartAt V (H.center i))).open_source
  have htransX : ContDiffOn ℝ ∞ transX domX :=
    contMDiffOn_iff_contDiffOn.mp <|
      contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono Set.inter_subset_left) (fun _ hv => hv.2)
  have hψ_maps : MapsTo ψ O domX := by
    intro x hx
    have hx2 : a.u (a.domain.curve.ν ((H.coord i).symm x)) ∈ (chartAt V (H₀.center i')).source :=
      hx.2.2.2
    refine ⟨(chartAt V (H₀.center i')).map_source hx2, ?_⟩
    dsimp only [ψ]
    simp only [PartialHomeomorph.symm_symm, Set.mem_preimage]
    rw [(chartAt V (H₀.center i')).left_inv hx2]
    exact hx.2.2.1
  have hDΦ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x (planeDir l)) O :=
    (hΦ.fderiv_of_isOpen hO_open (by simp)).clm_apply contDiffOn_const
  have hDtrans : ContDiffOn ℝ ∞ (fun x => fderiv ℝ transX (ψ x)) O :=
    (htransX.fderiv_of_isOpen hdomX_open (by simp)).comp hψ hψ_maps
  have hsum : ContDiffOn ℝ m
      (fun x => ∑ l' : Fin 2, ∑ j' : Fin H₀.dim,
        (fderiv ℝ Φ x (planeDir l) l') *
        (H.frame (fderiv ℝ transX (ψ x) (H₀.frame.symm (Pi.single j' 1))) j) *
        H₀.target s l' i' j' (Φ x)) O := by
    refine ContDiffOn.sum fun l' _ => ContDiffOn.sum fun j' _ => ?_
    have hc1 : ContDiffOn ℝ m (fun x => fderiv ℝ Φ x (planeDir l) l') O :=
      ((EuclideanSpace.proj l').contDiff.comp_contDiffOn hDΦ).of_le (mod_cast le_top)
    have hc2 : ContDiffOn ℝ m
        (fun x => H.frame (fderiv ℝ transX (ψ x) (H₀.frame.symm (Pi.single j' 1))) j) O :=
      (((ContinuousLinearMap.proj (R := ℝ) j).comp H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hDtrans.clm_apply contDiffOn_const)).of_le (mod_cast le_top)
    have hc3 : ContDiffOn ℝ m (fun x => H₀.target s l' i' j' (Φ x)) O :=
      (hs l' j').comp (hΦ.of_le (mod_cast le_top)) (fun x hx => hx.2.1.2)
    exact (hc1.mul hc2).mul hc3
  refine hsum.congr fun x hx => ?_
  set z := (H.coord i).symm x
  set x' := Φ x
  have hz_eq : (H₀.coord i').symm x' = z := (H₀.coord i').left_inv hx.2.1.1
  have hmd_coord : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm x (planeDir l) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₀.coord i').symm x' (fderiv ℝ Φ x (planeDir l)) := by
    have hev : (H.coord i).symm =ᶠ[𝓝 x] (H₀.coord i').symm ∘ Φ :=
      Filter.eventually_of_mem (hO_open.mem_nhds hx) fun y hy => ((H₀.coord i').left_inv hy.2.1.1).symm
    have hd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₀.coord i').symm x' :=
      ((H₀.inv i').mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
        ((H₀.coord i').open_target.mem_nhds ((H₀.compact i').2 (subset_closure hx.2.1.2)))
    have hd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ x :=
      (hΦ_md.mdifferentiableOn (mod_cast le_top)).mdifferentiableAt (hO_open.mem_nhds hx)
    rw [hev.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)), mfderiv_comp x hd1 hd2]
    dsimp only [ContinuousLinearMap.comp_apply, x']
    rw [mfderiv_eq_fderiv]; rfl
  obtain ⟨L, hL⟩ := (hform z).1
  have hdecomp : fderiv ℝ Φ x (planeDir l) =
      ∑ l' : Fin 2, (fderiv ℝ Φ x (planeDir l) l') • planeDir l' := by
    ext k; fin_cases k <;> simp [planeDir, Fin.sum_univ_two, EuclideanSpace.single_apply]
  have hs_decomp : s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm x (planeDir l)) =
      ∑ l' : Fin 2, (fderiv ℝ Φ x (planeDir l) l') •
        s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₀.coord i').symm x' (planeDir l')) := by
    conv_lhs => rw [hmd_coord, hdecomp]
    rw [map_sum, hL, map_sum]
    exact Finset.sum_congr rfl fun l' _ => by rw [_root_.map_smul, _root_.map_smul]
  set p_x := a.u (a.domain.curve.ν z)
  have hchart_comp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) p_x =
      (fderiv ℝ transX (ψ x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i')) p_x) := by
    have hev : chartAt V (H.center i) =ᶠ[𝓝 p_x] transX ∘ chartAt V (H₀.center i') :=
      Filter.eventually_of_mem ((chartAt V (H₀.center i')).open_source.mem_nhds hx.2.2.2)
        fun q hq => by
          change chartAt V (H.center i) q =
            chartAt V (H.center i) ((chartAt V (H₀.center i')).symm (chartAt V (H₀.center i') q))
          rw [(chartAt V (H₀.center i')).left_inv hq]
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) transX (ψ x) :=
      ((contMDiffOn_iff_contDiffOn.mpr htransX).mdifferentiableOn
        (mod_cast le_top)).mdifferentiableAt (hdomX_open.mem_nhds (hψ_maps hx))
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i')) p_x :=
      (mdifferentiable_chart (I := 𝓘(ℝ, V)) (H₀.center i')).1.mdifferentiableAt
        ((chartAt V (H₀.center i')).open_source.mem_nhds hx.2.2.2)
    rw [hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)),
      mfderiv_comp (f := chartAt V (H₀.center i')) (g := transX) p_x hd1 hd2, mfderiv_eq_fderiv]
  have hvec_expand : ∀ v : V,
      H.frame (fderiv ℝ transX (ψ x) v) j =
        ∑ j' : Fin H₀.dim,
          H.frame (fderiv ℝ transX (ψ x) (H₀.frame.symm (Pi.single j' 1))) j * H₀.frame v j' := by
    intro v
    have h1 : H₀.frame v = ∑ j' : Fin H₀.dim, H₀.frame v j' • (Pi.single j' (1 : ℝ) : Fin H₀.dim → ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j' : Fin H₀.dim, H₀.frame v j' • H₀.frame.symm (Pi.single j' 1) := by
      calc v = H₀.frame.symm (H₀.frame v) := (H₀.frame.symm_apply_apply v).symm
        _ = H₀.frame.symm (∑ j' : Fin H₀.dim, H₀.frame v j' • (Pi.single j' (1 : ℝ) : Fin H₀.dim → ℝ)) := by
              conv_lhs => rw [h1]
        _ = ∑ j' : Fin H₀.dim, H₀.frame v j' • H₀.frame.symm (Pi.single j' 1) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j' _ => _root_.map_smul _ _ _
    conv_lhs => rw [hv]
    rw [map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j' _ => by
      rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  unfold Cover.target Cover.components
  dsimp only
  rw [hs_decomp, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, hchart_comp]
  erw [ContinuousLinearMap.comp_apply]
  rw [hvec_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [mul_assoc]; congr 1; congr 1
  dsimp only [p_x]; rw [hz_eq]; rfl

/-- Target Sobolev inclusion: for `max (k + 2) 6 ≤ k₀`, every element of `M₀.Y` lies in `M.Y`. -/
theorem target_inclusion {k : ℕ} {p : ℝ} {k₀ : ℕ} (hk : max (k + 2) 6 ≤ k₀)
    (M : Model a k p) (M₀ : Model a k₀ 2) (y₀ : M₀.Y) :
    ∃ y : M.Y, M.η y = M₀.η y₀ := by
  have hmem := (M₀.target (M₀.η y₀)).mp ⟨y₀, rfl⟩
  rw [← Set.mem_range, M.target]
  refine ⟨hmem.1, fun l i j => ?_⟩
  have hcond : ChartSobolevPointwiseCondition (k₀ - 1) (k - 1) (ENNReal.ofReal 2) := by
    unfold ChartSobolevPointwiseCondition
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    have hk1 : k + 2 ≤ k₀ := le_trans (le_max_left _ _) hk
    have hk2 : 6 ≤ k₀ := le_trans (le_max_right _ _) hk
    have hle : k - 1 ≤ k₀ - 1 := by omega
    have h2 : 2 ≤ (k₀ - 1) - (k - 1) := by omega
    have hdiff : (2 : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hle]; exact_mod_cast h2
    linarith
  have hp2 : IsSobolevExponent (ENNReal.ofReal 2) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num),
      ENNReal.ofReal_lt_top⟩
  have hM₀_cd : ∀ l' i' j', ContDiffOn ℝ (k - 1 : ℕ) (M₀.H.target (M₀.η y₀) l' i' j')
      (M₀.H.core i') := by
    intro l' i' j'
    obtain ⟨F, hFcd, hae⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
        (M₀.H.core i') (M₀.H.isOpen i') (k₀ - 1) (k - 1) (ENNReal.ofReal 2) hp2 hcond
        (M₀.H.target (M₀.η y₀) l' i' j') (hmem.2 l' i' j').1
    exact hFcd.congr (eqOn_of_ae_eq_open (M₀.H.isOpen i') (hmem.2 l' i' j').2 hFcd.continuousOn hae)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  have hloc : ∀ y ∈ closure (M.H.core i),
      ∃ O : Set PlaneCoord, IsOpen O ∧ y ∈ O ∧
        ContDiffOn ℝ (k - 1 : ℕ) (M.H.target (M₀.η y₀) l i j) O := by
    intro y hy
    obtain ⟨i', hsrc, hcore⟩ := M₀.H.covers ((M.H.coord i).symm y)
    let O : Set PlaneCoord :=
      (M.H.coord i).target ∩
      (M.H.coord i).symm ⁻¹' ((M₀.H.coord i').source ∩ (M₀.H.coord i') ⁻¹' M₀.H.core i' ∩
        (a.u ∘ a.domain.curve.ν) ⁻¹'
          ((chartAt V (M.H.center i)).source ∩ (chartAt V (M₀.H.center i')).source))
    have hO_open : IsOpen O :=
      (M.H.coord i).continuousOn_symm.isOpen_inter_preimage (M.H.coord i).open_target
        (((M₀.H.coord i').isOpen_inter_preimage (M₀.H.isOpen i')).inter
          (((chartAt V (M.H.center i)).open_source.inter
            (chartAt V (M₀.H.center i')).open_source).preimage hu.continuous))
    have hyO : y ∈ O := by
      refine ⟨(M.H.compact i).2 hy, ⟨⟨hsrc, hcore⟩, M.H.fits i y hy, ?_⟩⟩
      have hfit0 := M₀.H.fits i' (M₀.H.coord i' ((M.H.coord i).symm y)) (subset_closure hcore)
      rwa [(M₀.H.coord i').left_inv hsrc] at hfit0
    exact ⟨O, hO_open, hyO, contDiffOn_target_change M.H M₀.H i i' hmem.1
      (fun l' j' => hM₀_cd l' i' j') l j⟩
  choose O hO_open hyO hO_cd using hloc
  let U_big : Set PlaneCoord := ⋃ y, ⋃ (hy : y ∈ closure (M.H.core i)), O y hy
  have hU_big_open : IsOpen U_big := isOpen_iUnion fun y => isOpen_iUnion fun hy => hO_open y hy
  have hU_big_sub : closure (M.H.core i) ⊆ U_big := fun y hy =>
    mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hyO y hy⟩⟩
  have hcd_big : ContDiffOn ℝ (k - 1 : ℕ) (M.H.target (M₀.η y₀) l i j) U_big := fun x hx => by
    obtain ⟨y, hy, hxO⟩ := mem_iUnion₂.mp hx
    exact ((hO_cd y hy).contDiffAt ((hO_open y hy).mem_nhds hxO)).contDiffWithinAt
  exact ⟨isChartSobolev_of_contDiffOn (M.H.isOpen i) hU_big_open (M.H.compact i).1 hU_big_sub hcd_big,
    hcd_big.continuousOn.mono (subset_closure.trans hU_big_sub)⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
