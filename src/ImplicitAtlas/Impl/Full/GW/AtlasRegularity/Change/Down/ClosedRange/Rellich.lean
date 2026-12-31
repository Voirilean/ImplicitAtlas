import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.RellichChart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order

/-!
Proof of `SourceCompactness` (`W^{k, p} → W^{k - 1, p}` Rellich compactness on the model cover
`M.H`) for arbitrary `M : Model a.val k p`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff
open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

set_option maxHeartbeats 800000

/-- Proof of `SourceCompactness` for all `Model a.val k p`. -/
theorem sourceCompactness : SourceCompactness := by
  intro E X _ _ _ _ M_symp atlas J β D_met g n _ _ Idx _ data A a k p M u ⟨R, hR⟩
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  let H := M.H
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have h1p : 1 < p := M.order.1
  have hp0 : 0 < p := zero_lt_one.trans h1p
  have hp : IsSobolevExponent p' := by
    refine ⟨?_, ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 h1p
  have hk : 1 ≤ k := by
    have h2 : 2 < ((k : ℝ) - 1) * p := by simpa using M.order.2
    have hpos : (0 : ℝ) < (k : ℝ) - 1 := by nlinarith
    have h1k : (1 : ℝ) < k := by linarith
    exact_mod_cast h1k.le
  have hsob : ∀ (r : ℕ) (m : Fin H.count) (j : Fin H.dim),
      IsChartSobolev (H.core m) k p' (H.source (M.ξ (u r)) m j) := fun r m j =>
    ((M.source (M.ξ (u r))).mp ⟨u r, rfl⟩ m j).1
  have hbd : ∀ (m : Fin H.count) (j : Fin H.dim) (r : ℕ),
      chartSobolevNorm (H.core m) k p' (H.source (M.ξ (u r)) m j) ≤ R := by
    intro m j r
    have h1 : chartSobolevNorm (H.core m) k p' (H.source (M.ξ (u r)) m j) ≤
        ∑ j' : Fin H.dim, chartSobolevNorm (H.core m) k p' (H.source (M.ξ (u r)) m j') :=
      Finset.single_le_sum (f := fun j' =>
        chartSobolevNorm (H.core m) k p' (H.source (M.ξ (u r)) m j'))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin H.dim, chartSobolevNorm (H.core m) k p' (H.source (M.ξ (u r)) m j') ≤
        ∑ m' : Fin H.count, ∑ j' : Fin H.dim,
          chartSobolevNorm (H.core m') k p' (H.source (M.ξ (u r)) m' j') :=
      Finset.single_le_sum (f := fun m' => ∑ j' : Fin H.dim,
        chartSobolevNorm (H.core m') k p' (H.source (M.ξ (u r)) m' j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m)
    exact (h1.trans h2).trans ((M.snorm (u r)).symm.trans_le (hR r))
  have hcover_i : ∀ i : Fin H.count, ∃ (κ : Type) (_ : Fintype κ) (C : ℝ), 0 < C ∧
      ∃ (m : κ → Fin H.count) (V' : κ → Set PlaneCoord),
        (∀ l, IsOpen (V' l) ∧ IsChartRelCompact (V' l) (H.core (m l))) ∧
        ∀ v : M.U,
          chartSobolevNormVec (H.core i) (k - 1) p' (fun x j => H.source (M.ξ v) i j x) ≤
            C * ∑ l : κ, chartSobolevNormVec (V' l) (k - 1) p'
              (fun x j => H.source (M.ξ v) (m l) j x) := by
    intro i
    have hpt : ∀ x ∈ closure (H.core i),
        ∃ (m : Fin H.count) (Ω B V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ),
          IsOpen Ω ∧ IsOpen B ∧ x ∈ B ∧ IsChartRelCompact B Ω ∧
          IsOpen V' ∧ IsChartRelCompact V' (H.core m) ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω V' ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω) ∧
          ∀ (v : M.U) (j : Fin H.dim),
            (fun y => H.source (M.ξ v) i j y) =ᵐ[volume.restrict B]
              (fun y => (Mat y).mulVec (fun j' => H.source (M.ξ v) m j' (Φ y)) j) := by
      intro x hx
      have hx_t : x ∈ (H.coord i).target := (H.compact i).2 hx
      set z := (H.coord i).symm x
      obtain ⟨m, hzm_s, hzm_c⟩ := H.covers z
      let e := (H.coord i).symm.trans (H.coord m)
      have hxe : x ∈ e.source := ⟨hx_t, hzm_s⟩
      have hex : e x ∈ H.core m := hzm_c
      obtain ⟨V', hV'o, hV'mem, hV'sub, hV'c⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen m)
          (singleton_subset_iff.2 hex)
      let uν : a.val.domain.curve.N → X := a.val.u ∘ a.val.domain.curve.ν
      have huν_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uν := a.val.smooth
      let S_u : Set a.val.domain.curve.N :=
        uν ⁻¹' ((chartAt E (H.center i)).source ∩ (chartAt E (H.center m)).source)
      have hSu_o : IsOpen S_u :=
        ((chartAt E (H.center i)).open_source.inter (chartAt E (H.center m)).open_source).preimage
          huν_sm.continuous
      have hz_Su : z ∈ S_u := by
        refine ⟨H.fits i x hx, ?_⟩
        have h1 := H.fits m (H.coord m z) (subset_closure hzm_c)
        rwa [(H.coord m).left_inv hzm_s] at h1
      let Ω : Set PlaneCoord :=
        (e.source ∩ e ⁻¹' V') ∩ ((H.coord i).target ∩ (H.coord i).symm ⁻¹' S_u)
      have hΩo : IsOpen Ω := by
        refine (e.continuousOn.isOpen_inter_preimage e.open_source hV'o).inter ?_
        exact (H.coord i).symm.continuousOn.isOpen_inter_preimage (H.coord i).open_target hSu_o
      have hxΩ : x ∈ Ω := ⟨⟨hxe, hV'mem rfl⟩, ⟨hx_t, hz_Su⟩⟩
      obtain ⟨B, hBo, hBx, hBΩ, hBc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo
          (singleton_subset_iff.2 hxΩ)
      have hΩ_e : Ω ⊆ e.source := fun y hy => hy.1.1
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H.coord i) (H.coord m)
        (H.inv i) (H.smooth m) (H.inv m) (H.smooth i) hΩo hΩ_e
      let τ : E → E := (chartAt E (H.center i)) ∘ (chartAt E (H.center m)).symm
      let g_m : PlaneCoord → E := fun y => (chartAt E (H.center m)) (uν ((H.coord i).symm y))
      let basis : Fin H.dim → E := fun j' =>
        H.frame.symm (Pi.single j' (1 : ℝ) : Fin H.dim → ℝ)
      let Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ :=
        fun y j j' => H.frame (fderiv ℝ τ (g_m y) (basis j')) j
      have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω := by
        have hgm_sm : ContDiffOn ℝ ∞ g_m Ω := by
          have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm Ω :=
            (H.inv i).mono (fun y hy => hy.2.1)
          have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, E) ∞ (uν ∘ (H.coord i).symm) Ω :=
            huν_sm.comp_contMDiffOn h1
          have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E (H.center m))
              (chartAt E (H.center m)).source := contMDiffOn_chart
          have h4 : MapsTo (uν ∘ (H.coord i).symm) Ω (chartAt E (H.center m)).source :=
            fun y hy => hy.2.2.2
          exact contMDiffOn_iff_contDiffOn.1 (h3.comp h2 h4)
        let Dτ := ((chartAt E (H.center m)).symm.trans (chartAt E (H.center i))).source
        have hDτ_o : IsOpen Dτ :=
          ((chartAt E (H.center m)).symm.trans (chartAt E (H.center i))).open_source
        have hτ_sm : ContDiffOn ℝ ∞ τ Dτ := by
          have hsm := (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible
            (chart_mem_atlas E (H.center m)) (chart_mem_atlas E (H.center i))
          simpa [contDiffPregroupoid, τ, Dτ, Function.comp_def] using hsm.1
        have hgm_maps : MapsTo g_m Ω Dτ := by
          intro y hy
          refine ⟨(chartAt E (H.center m)).map_source hy.2.2.2, ?_⟩
          simpa [g_m, (chartAt E (H.center m)).left_inv hy.2.2.2] using hy.2.2.1
        have hfd_sm : ContDiffOn ℝ ∞ (fun y => fderiv ℝ τ (g_m y)) Ω := fun y hy => by
          have h1 : ContDiffAt ℝ ∞ (fderiv ℝ τ) (g_m y) :=
            (hτ_sm.contDiffAt (hDτ_o.mem_nhds (hgm_maps hy))).fderiv_right (by simp)
          exact h1.comp_contDiffWithinAt y (hgm_sm y hy)
        intro r
        rw [contDiffOn_pi]
        intro j
        rw [contDiffOn_pi]
        intro j'
        have hclm : ContDiffOn ℝ ∞ (fun y => Mat y j j') Ω := by
          have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ τ (g_m y) (basis j')) Ω :=
            hfd_sm.clm_apply contDiffOn_const
          have h2 : ContDiffOn ℝ ∞ (fun y => H.frame (fderiv ℝ τ (g_m y) (basis j'))) Ω :=
            H.frame.toContinuousLinearMap.contDiff.comp_contDiffOn h1
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H.dim => ℝ) j).contDiff.comp_contDiffOn h2
        exact hclm.of_le (WithTop.coe_le_coe.mpr le_top)
      refine ⟨m, Ω, B, V', e, Mat, hΩo, hBo, hBx rfl, ⟨hBc, hBΩ⟩, hV'o, ⟨hV'c, hV'sub⟩,
        hΦsm, hΦinv, fun y hy => hy.1.2, hMat_sm, fun v j => ?_⟩
      filter_upwards [ae_restrict_mem hBo.measurableSet] with y hyB
      have hyΩ : y ∈ Ω := hBΩ (subset_closure hyB)
      have hzm_sy : (H.coord i).symm y ∈ (H.coord m).source := hyΩ.1.1.2
      have heq_z : (H.coord m).symm (e y) = (H.coord i).symm y := (H.coord m).left_inv hzm_sy
      set q := uν ((H.coord i).symm y)
      set w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (H.center m)) q
        (M.ξ v (a.val.domain.curve.ν ((H.coord i).symm y)))
      have hchain : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (H.center i)) q
          (M.ξ v (a.val.domain.curve.ν ((H.coord i).symm y))) = fderiv ℝ τ (g_m y) w :=
        mfderiv_chartAt_comp (H.center i) (H.center m) q hyΩ.2.2.1 hyΩ.2.2.2 _
      have hw_expand : w = ∑ j' : Fin H.dim, (H.frame w j') • basis j' := by
        have h1 : H.frame w =
            ∑ j' : Fin H.dim, (H.frame w j') • (Pi.single j' (1 : ℝ) : Fin H.dim → ℝ) := by
          ext j''
          simp [Finset.sum_apply, Pi.single_apply]
        have h2 := congrArg H.frame.symm h1
        simpa [basis, map_sum, _root_.map_smul] using h2
      have hcomp_m : ∀ j', H.source (M.ξ v) m j' (e y) = H.frame w j' := by
        intro j'
        simp only [Cover.source, Cover.components]
        rw [heq_z]
        rfl
      calc H.source (M.ξ v) i j y
          = H.frame (fderiv ℝ τ (g_m y) w) j := by
              simp only [Cover.source, Cover.components, ← hchain, q, uν, Function.comp_apply]
        _ = ∑ j' : Fin H.dim, H.frame w j' *
              H.frame (fderiv ℝ τ (g_m y) (basis j')) j := by
              conv_lhs => rw [hw_expand]
              simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = (Mat y).mulVec (fun j' => H.source (M.ξ v) m j' (e y)) j := by
              simp only [Matrix.mulVec, dotProduct, Mat, hcomp_m, mul_comm]
    choose m Ω B V' Φ Mat hΩo hBo hBx hBΩ hV'o hV'c hΦsm hΦinv hmaps hMat hag using
      fun x : closure (H.core i) => hpt x.1 x.2
    have hcov_cl : closure (H.core i) ⊆ ⋃ x : closure (H.core i), B x := fun y hy =>
      mem_iUnion.2 ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩
    obtain ⟨t, ht⟩ := (H.compact i).1.elim_finite_subcover (fun x : closure (H.core i) => B x)
      hBo hcov_cl
    have hcov_core : H.core i ⊆ ⋃ l : t, B l.1 := by
      intro y hy
      have h1 := ht (subset_closure hy)
      simp only [mem_iUnion] at h1 ⊢
      obtain ⟨x, hx, hyB⟩ := h1
      exact ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C, hC, hloc⟩ := localPieces_uniform (κ := t) (ι := Fin H.dim) (k - 1) p' hp
      (H.core i) (H.isOpen i) (fun l => Ω l.1) (fun l => hΩo l.1)
      (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l => V' l.1) (fun l => hV'o l.1) (fun l => hmaps l.1)
      (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩)
      (fun l => Mat l.1) (fun l => hMat l.1) hcov_core
    refine ⟨t, inferInstance, C, hC, fun l => m l.1, fun l => V' l.1,
      fun l => ⟨hV'o l.1, hV'c l.1⟩, fun v => ?_⟩
    have hfV : ∀ l : t, IsChartSobolevVec (V' l.1) (k - 1) p'
        (fun x j => H.source (M.ξ v) (m l.1) j x) := by
      intro l j
      have h1 : IsChartSobolev (H.core (m l.1)) k p' (H.source (M.ξ v) (m l.1) j) :=
        ((M.source (M.ξ v)).mp ⟨v, rfl⟩ (m l.1) j).1
      have h2 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.isChartSobolev_mono_order
        (Nat.sub_le k 1) h1
      obtain ⟨G, hG⟩ := h2
      exact ⟨G, jet_restrict (hV'o l.1) (H.isOpen (m l.1)) (subset_closure.trans (hV'c l.1).2) hG⟩
    exact hloc (fun l x j => H.source (M.ξ v) (m l.1) j x) hfV
      (fun x j => H.source (M.ξ v) i j x) (fun l j => hag l.1 v j)
  choose κ hκ C hC m V' hV' hbound using hcover_i
  letI : ∀ i, Fintype (κ i) := hκ
  let IdxP := Σ i : Fin H.count, κ i × Fin H.dim
  letI : Fintype IdxP := inferInstance
  let P : IdxP → (ℕ → ℕ) → Prop := fun idx φ =>
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → N ≤ s →
      chartSobolevNorm (V' idx.1 idx.2.1) (k - 1) p'
        (fun x => H.source (M.ξ (u (φ r))) (m idx.1 idx.2.1) idx.2.2 x -
          H.source (M.ξ (u (φ s))) (m idx.1 idx.2.1) idx.2.2 x) < η
  have hP : ∀ idx : IdxP, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ v : ℕ → ℕ, StrictMono v ∧ P idx (φ ∘ v) := by
    intro ⟨i, l, j⟩ φ _
    exact chart_rellich_relCompact (H.isOpen (m i l)) (hV' i l).1 (hV' i l).2 hk hp
      (fun n => H.source (M.ξ (u (φ n))) (m i l) j)
      (fun n => hsob (φ n) (m i l) j)
      ⟨R, fun n => hbd (m i l) j (φ n)⟩
  have hmono : ∀ idx φ v, P idx φ → StrictMono v → P idx (φ ∘ v) := by
    intro idx φ v hφ hv η hη
    obtain ⟨N, hN⟩ := hφ η hη
    exact ⟨N, fun r s hr hs => hN (v r) (v s) (hr.trans (hv.id_le r)) (hs.trans (hv.id_le s))⟩
  obtain ⟨v, hv, hPv⟩ := exists_common_subseq P hP hmono Finset.univ
  refine ⟨v, hv, fun δ hδ => ?_⟩
  set S_C : ℝ := ∑ i : Fin H.count, C i * ((Fintype.card (κ i) * H.dim : ℕ) : ℝ)
  have hSC0 : 0 ≤ S_C := Finset.sum_nonneg fun i _ => mul_nonneg (hC i).le (Nat.cast_nonneg _)
  set η : ℝ := δ / (S_C + 1)
  have hη : 0 < η := by positivity
  have hNall : ∀ idx : IdxP, ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → N ≤ s →
      chartSobolevNorm (V' idx.1 idx.2.1) (k - 1) p'
        (fun x => H.source (M.ξ (u (v r))) (m idx.1 idx.2.1) idx.2.2 x -
          H.source (M.ξ (u (v s))) (m idx.1 idx.2.1) idx.2.2 x) < η :=
    fun idx => hPv idx (Finset.mem_univ idx) η hη
  choose N hN using hNall
  let N₀ : ℕ := Finset.univ.sup N
  refine ⟨N₀, fun r s hr hs => ?_⟩
  have hterm_i : ∀ i : Fin H.count,
      ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p'
        (H.source (M.ξ (u (v r) - u (v s))) i j) ≤
      C i * ((Fintype.card (κ i) * H.dim : ℕ) : ℝ) * η := by
    intro i
    have h1 := hbound i (u (v r) - u (v s))
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hC i).le
    calc ∑ l : κ i, chartSobolevNormVec (V' i l) (k - 1) p'
            (fun x j => H.source (M.ξ (u (v r) - u (v s))) (m i l) j x)
        ≤ ∑ _l : κ i, ∑ _j : Fin H.dim, η := by
            refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
            have heq : (fun x => H.source (M.ξ (u (v r) - u (v s))) (m i l) j x) =
                (fun x => H.source (M.ξ (u (v r))) (m i l) j x -
                  H.source (M.ξ (u (v s))) (m i l) j x) := by
              funext x
              exact cover_source_sub M (u (v r)) (u (v s)) (m i l) j x
            rw [heq]
            have hNr : N ⟨i, l, j⟩ ≤ r := (Finset.le_sup (f := N) (Finset.mem_univ _)).trans hr
            have hNs : N ⟨i, l, j⟩ ≤ s := (Finset.le_sup (f := N) (Finset.mem_univ _)).trans hs
            exact (hN ⟨i, l, j⟩ r s hNr hNs).le
      _ = ((Fintype.card (κ i) * H.dim : ℕ) : ℝ) * η := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hsum_le : M.H.norm (k - 1) p (M.H.source (M.ξ (u (v r) - u (v s)))) ≤ S_C * η := by
    calc M.H.norm (k - 1) p (M.H.source (M.ξ (u (v r) - u (v s))))
        = ∑ i : Fin H.count, ∑ j : Fin H.dim,
            chartSobolevNorm (H.core i) (k - 1) p' (H.source (M.ξ (u (v r) - u (v s))) i j) := rfl
      _ ≤ ∑ i : Fin H.count, C i * ((Fintype.card (κ i) * H.dim : ℕ) : ℝ) * η :=
            Finset.sum_le_sum fun i _ => hterm_i i
      _ = S_C * η := by rw [← Finset.sum_mul]
  refine hsum_le.trans_lt ?_
  have hSC1 : (0 : ℝ) < S_C + 1 := by linarith
  show S_C * (δ / (S_C + 1)) < δ
  rw [mul_div_assoc', div_lt_iff₀ hSC1]
  nlinarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
