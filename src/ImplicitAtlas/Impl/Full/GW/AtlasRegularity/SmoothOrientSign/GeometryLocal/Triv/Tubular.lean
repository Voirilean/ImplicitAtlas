import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Implicit

/-! Smooth Euclidean embedding and `C¹` tubular retraction for a compact Riemann surface. -/

noncomputable section
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Topology
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

section Tubular
variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]

omit [T2Space N] [CompactSpace N] in
lemma isManifold_real_of_complex : IsManifold 𝓘(ℝ, ℂ) ∞ N := by
  haveI : HasGroupoid N (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ℂ)) he he'
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using h.1
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using
        (h1.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
    · have h2 : ContDiffOn ℂ ω (e.symm.trans e').symm (e.symm.trans e').target := by
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using h.2
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, range_id] using
        (h2.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  exact {}

private def bumpCoord (p : N) (f : SmoothBumpFunction 𝓘(ℝ, ℂ) p) (z : N) : ℝ × ℂ :=
  (f z, f z • chartAt ℂ p z)

omit [CompactSpace N] in
private lemma contMDiff_bumpCoord (p : N) (f : SmoothBumpFunction 𝓘(ℝ, ℂ) p) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (bumpCoord p f) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ N := isManifold_real_of_complex
  refine f.contMDiff.prod_mk_space (fun q => ?_)
  by_cases h : q ∈ tsupport f
  · have hs : q ∈ (chartAt ℂ p).source := f.tsupport_subset_chartAt_source h
    exact f.contMDiff.contMDiffAt.smul
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt
        ((chartAt ℂ p).open_source.mem_nhds hs))
  · have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun _ : N => (0 : ℂ)) q := contMDiffAt_const
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    rw [image_eq_zero_of_nmem_tsupport hy, zero_smul]

private def pairToEuc (k : ℕ) : (Fin k → ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 * k)) where
  toFun v := (WithLp.equiv 2 (Fin (3 * k) → ℝ)).symm fun j =>
    let i : Fin k := ⟨j.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    match j.val % 3 with
    | 0 => (v i).1
    | 1 => (v i).2.re
    | _ => (v i).2.im
  map_add' u v := by
    ext j
    change (match j.val % 3 with
      | 0 => ((u + v) ⟨j.val / 3, _⟩).1
      | 1 => ((u + v) ⟨j.val / 3, _⟩).2.re
      | _ => ((u + v) ⟨j.val / 3, _⟩).2.im) =
      (match j.val % 3 with
        | 0 => (u ⟨j.val / 3, _⟩).1
        | 1 => (u ⟨j.val / 3, _⟩).2.re
        | _ => (u ⟨j.val / 3, _⟩).2.im) +
      (match j.val % 3 with
        | 0 => (v ⟨j.val / 3, _⟩).1
        | 1 => (v ⟨j.val / 3, _⟩).2.re
        | _ => (v ⟨j.val / 3, _⟩).2.im)
    rcases Nat.mod_lt j.val (by decide : 0 < 3) with h
    interval_cases (j.val % 3) <;> simp
  map_smul' r v := by
    ext j
    change (match j.val % 3 with
      | 0 => ((r • v) ⟨j.val / 3, _⟩).1
      | 1 => ((r • v) ⟨j.val / 3, _⟩).2.re
      | _ => ((r • v) ⟨j.val / 3, _⟩).2.im) =
      r * (match j.val % 3 with
        | 0 => (v ⟨j.val / 3, _⟩).1
        | 1 => (v ⟨j.val / 3, _⟩).2.re
        | _ => (v ⟨j.val / 3, _⟩).2.im)
    rcases Nat.mod_lt j.val (by decide : 0 < 3) with h
    interval_cases (j.val % 3) <;> simp [Complex.real_smul]

private lemma pairToEuc_injective (k : ℕ) : Function.Injective (pairToEuc k) := by
  intro u v h
  funext i
  have h0 : (pairToEuc k u) ⟨3 * i.val, by omega⟩ = (pairToEuc k v) ⟨3 * i.val, by omega⟩ :=
    congrArg (fun w => w ⟨3 * i.val, by omega⟩) h
  have h1 : (pairToEuc k u) ⟨3 * i.val + 1, by omega⟩ =
      (pairToEuc k v) ⟨3 * i.val + 1, by omega⟩ :=
    congrArg (fun w => w ⟨3 * i.val + 1, by omega⟩) h
  have h2 : (pairToEuc k u) ⟨3 * i.val + 2, by omega⟩ =
      (pairToEuc k v) ⟨3 * i.val + 2, by omega⟩ :=
    congrArg (fun w => w ⟨3 * i.val + 2, by omega⟩) h
  have h0' : (u i).1 = (v i).1 := by
    change (match (3 * i.val) % 3 with
      | 0 => (u ⟨(3 * i.val) / 3, _⟩).1
      | 1 => (u ⟨(3 * i.val) / 3, _⟩).2.re
      | _ => (u ⟨(3 * i.val) / 3, _⟩).2.im) =
      (match (3 * i.val) % 3 with
      | 0 => (v ⟨(3 * i.val) / 3, _⟩).1
      | 1 => (v ⟨(3 * i.val) / 3, _⟩).2.re
      | _ => (v ⟨(3 * i.val) / 3, _⟩).2.im) at h0
    have hm : (3 * i.val) % 3 = 0 := by omega
    have hd : (3 * i.val) / 3 = i.val := by omega
    simpa [hm, hd, Fin.eta] using h0
  have h1' : (u i).2.re = (v i).2.re := by
    change (match (3 * i.val + 1) % 3 with
      | 0 => (u ⟨(3 * i.val + 1) / 3, _⟩).1
      | 1 => (u ⟨(3 * i.val + 1) / 3, _⟩).2.re
      | _ => (u ⟨(3 * i.val + 1) / 3, _⟩).2.im) =
      (match (3 * i.val + 1) % 3 with
      | 0 => (v ⟨(3 * i.val + 1) / 3, _⟩).1
      | 1 => (v ⟨(3 * i.val + 1) / 3, _⟩).2.re
      | _ => (v ⟨(3 * i.val + 1) / 3, _⟩).2.im) at h1
    have hm : (3 * i.val + 1) % 3 = 1 := by omega
    have hd : (3 * i.val + 1) / 3 = i.val := by omega
    simpa [hm, hd, Fin.eta] using h1
  have h2' : (u i).2.im = (v i).2.im := by
    change (match (3 * i.val + 2) % 3 with
      | 0 => (u ⟨(3 * i.val + 2) / 3, _⟩).1
      | 1 => (u ⟨(3 * i.val + 2) / 3, _⟩).2.re
      | _ => (u ⟨(3 * i.val + 2) / 3, _⟩).2.im) =
      (match (3 * i.val + 2) % 3 with
      | 0 => (v ⟨(3 * i.val + 2) / 3, _⟩).1
      | 1 => (v ⟨(3 * i.val + 2) / 3, _⟩).2.re
      | _ => (v ⟨(3 * i.val + 2) / 3, _⟩).2.im) at h2
    have hm : (3 * i.val + 2) % 3 = 2 := by omega
    have hd : (3 * i.val + 2) / 3 = i.val := by omega
    simpa [hm, hd, Fin.eta] using h2
  exact Prod.ext h0' (Complex.ext h1' h2')

/-- Smooth injective immersion of a compact Riemann surface into Euclidean space. -/
lemma exists_smooth_embedding :
    ∃ (K : ℕ) (ι : N → EuclideanSpace ℝ (Fin K)),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) ∞ ι ∧
      Function.Injective ι ∧
      ∀ z : N, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) ι z) := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ N := isManifold_real_of_complex
  let bump : ∀ p : N, SmoothBumpFunction 𝓘(ℝ, ℂ) p := fun p => Classical.arbitrary _
  let U : N → Set N := fun p => interior {z : N | bump p z = 1}
  have hU_open : ∀ p, IsOpen (U p) := fun _ => isOpen_interior
  have hU_mem : ∀ p, p ∈ U p := fun p => mem_interior_iff_mem_nhds.2 (bump p).eventuallyEq_one
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun z _ => mem_iUnion.2 ⟨z, hU_mem z⟩)
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let pts : Fin k → N := fun i => (e i).val
  let L : (Fin k → ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (3 * k)) :=
    (pairToEuc k).toContinuousLinearMap
  let raw : N → (Fin k → ℝ × ℂ) := fun z i => bumpCoord (pts i) (bump (pts i)) z
  let ι : N → EuclideanSpace ℝ (Fin (3 * k)) := fun z => L (raw z)
  have hraw_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin k → ℝ × ℂ) ∞ raw :=
    contMDiff_pi_space.2 fun i => contMDiff_bumpCoord (pts i) (bump (pts i))
  have hι_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * k))) ∞ ι :=
    L.contDiff.contMDiff.comp hraw_smooth
  have hcover : ∀ z : N, ∃ i : Fin k, z ∈ U (pts i) := by
    intro z
    have hz := hs (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    exact ⟨e.symm ⟨p, hp⟩, by simpa [pts] using hzp⟩
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ h
    have hraw : raw z₁ = raw z₂ := pairToEuc_injective k h
    obtain ⟨i, hi⟩ := hcover z₁
    have h1 : bump (pts i) z₁ = 1 := interior_subset (s := {z : N | bump (pts i) z = 1}) hi
    have h2 : bump (pts i) z₂ = 1 := by
      have := congrArg (fun f : Fin k → ℝ × ℂ => (f i).1) hraw
      simpa [raw, bumpCoord, h1] using this.symm
    have h3 : chartAt ℂ (pts i) z₁ = chartAt ℂ (pts i) z₂ := by
      have := congrArg (fun f : Fin k → ℝ × ℂ => (f i).2) hraw
      simpa [raw, bumpCoord, h1, h2] using this
    have hs1 : z₁ ∈ (chartAt ℂ (pts i)).source :=
      (bump (pts i)).tsupport_subset_chartAt_source
        (subset_tsupport _ (by simp [Function.mem_support, h1]))
    have hs2 : z₂ ∈ (chartAt ℂ (pts i)).source :=
      (bump (pts i)).tsupport_subset_chartAt_source
        (subset_tsupport _ (by simp [Function.mem_support, h2]))
    exact (chartAt ℂ (pts i)).injOn hs1 hs2 h3
  have hι_imm : ∀ z : N,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * k))) ι z) := by
    intro z v₁ v₂ hv
    obtain ⟨i, hi⟩ := hcover z
    have hL_diff : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ × ℂ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * k))) L (raw z) :=
      L.contDiff.contMDiff.mdifferentiable le_top (raw z)
    have hraw_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin k → ℝ × ℂ) raw z :=
      hraw_smooth.mdifferentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) z
    have hcomp := mfderiv_comp z hL_diff hraw_diff
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * k))) (L ∘ raw) z v₁ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * k))) (L ∘ raw) z v₂ at hv
    rw [hcomp] at hv
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, L.fderiv] at hv
    have hraw_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin k → ℝ × ℂ) raw z v₁ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin k → ℝ × ℂ) raw z v₂ :=
      pairToEuc_injective k hv
    let proj_i : (Fin k → ℝ × ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.proj i)
    have hproj_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (proj_i ∘ raw) z v₁ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (proj_i ∘ raw) z v₂ := by
      have hp_diff : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ × ℂ) 𝓘(ℝ, ℂ) proj_i (raw z) :=
        proj_i.contDiff.contMDiff.mdifferentiable le_top (raw z)
      rw [mfderiv_comp z hp_diff hraw_diff]
      exact congrArg (mfderiv 𝓘(ℝ, Fin k → ℝ × ℂ) 𝓘(ℝ, ℂ) proj_i (raw z)) hraw_eq
    have hev : (proj_i ∘ raw) =ᶠ[𝓝 z] chartAt ℂ (pts i) := by
      filter_upwards [(hU_open (pts i)).mem_nhds hi] with y hy
      have hb : bump (pts i) y = 1 := interior_subset (s := {z : N | bump (pts i) z = 1}) hy
      change (bumpCoord (pts i) (bump (pts i)) y).2 = chartAt ℂ (pts i) y
      dsimp only [bumpCoord]
      rw [hb, one_smul]
    rw [hev.mfderiv_eq] at hproj_eq
    have hzs : z ∈ (chartAt ℂ (pts i)).source := by
      have hb1 : bump (pts i) z = 1 := interior_subset (s := {z : N | bump (pts i) z = 1}) hi
      exact (bump (pts i)).tsupport_subset_chartAt_source
        (subset_tsupport _ (by simp [Function.mem_support, hb1]))
    have hchart_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (pts i)) z :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := pts i)).mdifferentiableOn
        (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) z hzs).mdifferentiableAt
        ((chartAt ℂ (pts i)).open_source.mem_nhds hzs)
    have hsymm_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (pts i)).symm
        (chartAt ℂ (pts i) z) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := pts i)).mdifferentiableOn
        (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
        (chartAt ℂ (pts i) z) ((chartAt ℂ (pts i)).map_source hzs)).mdifferentiableAt
        ((chartAt ℂ (pts i)).open_target.mem_nhds ((chartAt ℂ (pts i)).map_source hzs))
    have hid : ((chartAt ℂ (pts i)).symm ∘ chartAt ℂ (pts i)) =ᶠ[𝓝 z] id := by
      filter_upwards [(chartAt ℂ (pts i)).open_source.mem_nhds hzs] with y hy
      exact (chartAt ℂ (pts i)).left_inv hy
    have hleft : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((chartAt ℂ (pts i)).symm ∘ chartAt ℂ (pts i)) z =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
      rw [hid.mfderiv_eq, mfderiv_id]
    have h1 := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (pts i)).symm (chartAt ℂ (pts i) z))
      hproj_eq
    have h2 : ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (pts i)).symm (chartAt ℂ (pts i) z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (pts i)) z v) = v := fun v => by
      have := congrArg (fun f => f v) (mfderiv_comp z hsymm_diff hchart_diff)
      rw [hleft] at this
      exact this.symm
    exact (h2 v₁).symm.trans (h1.trans (h2 v₂))
  exact ⟨3 * k, ι, hι_smooth, hι_inj, hι_imm⟩

/-- `C¹` tubular retraction onto a compact Riemann surface embedded in Euclidean space. -/
theorem exists_tubular_retraction [Nonempty N] :
    ∃ (K : ℕ) (ι : N → EuclideanSpace ℝ (Fin K))
      (V : Set (EuclideanSpace ℝ (Fin K))) (R : EuclideanSpace ℝ (Fin K) → N),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) ∞ ι ∧
      IsOpen V ∧
      (∀ z : N, ι z ∈ V) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) 𝓘(ℝ, ℂ) 1 R V ∧
      (∀ z : N, R (ι z) = z) := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ N := isManifold_real_of_complex
  obtain ⟨K, ι, hι_smooth, hι_inj, hι_imm⟩ := exists_smooth_embedding (N := N)
  let E := EuclideanSpace ℝ (Fin K)
  have hι_cont : Continuous ι := hι_smooth.continuous
  have hmin : ∀ y : E, ∃ z : N, ∀ w : N, ‖y - ι z‖ ≤ ‖y - ι w‖ := fun y => by
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_const.sub hι_cont).norm.continuousOn
    exact ⟨z, fun w => hz (mem_univ w)⟩
  choose R hR using hmin
  have hR_idem : ∀ z : N, R (ι z) = z := fun z => by
    have hle := hR (ι z) z
    rw [sub_self, norm_zero] at hle
    have h0 : ‖ι z - ι (R (ι z))‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact (hι_inj (sub_eq_zero.mp (norm_eq_zero.mp h0))).symm
  have hR_tendsto : ∀ z₀ : N, Tendsto R (𝓝 (ι z₀)) (𝓝 z₀) := by
    intro z₀
    rw [tendsto_nhds]
    intro U hUo hz₀U
    have hKc : IsCompact (ι '' Uᶜ) := hUo.isClosed_compl.isCompact.image hι_cont
    have hnot : ι z₀ ∉ ι '' Uᶜ := by
      rintro ⟨w, hw, hweq⟩
      exact hw (hι_inj hweq ▸ hz₀U)
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ w ∉ U, δ ≤ ‖ι z₀ - ι w‖ := by
      by_cases hUc : (ι '' Uᶜ).Nonempty
      · obtain ⟨q, hq, hqmin⟩ := hKc.exists_isMinOn hUc
          (continuous_const.sub continuous_id).norm.continuousOn
        have hpos : 0 < ‖ι z₀ - q‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hnot (h ▸ hq)))
        exact ⟨‖ι z₀ - q‖, hpos, fun w hw => hqmin ⟨w, hw, rfl⟩⟩
      · exact ⟨1, zero_lt_one, fun w hw => (hUc ⟨ι w, ⟨w, hw, rfl⟩⟩).elim⟩
    filter_upwards [Metric.ball_mem_nhds (ι z₀) (half_pos hδpos)] with y hy
    by_contra hnotU
    have h1 : ‖y - ι (R y)‖ ≤ ‖y - ι z₀‖ := hR y z₀
    have h2 : ‖y - ι z₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h3 : ‖ι z₀ - ι (R y)‖ < δ := by
      calc ‖ι z₀ - ι (R y)‖ = ‖(ι z₀ - y) + (y - ι (R y))‖ := by abel_nf
        _ ≤ ‖ι z₀ - y‖ + ‖y - ι (R y)‖ := norm_add_le _ _
        _ = ‖y - ι z₀‖ + ‖y - ι (R y)‖ := by rw [norm_sub_rev]
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := add_halves δ
    exact not_lt.mpr (hδ (R y) hnotU) h3
  have hR_local : ∀ z₀ : N, ∃ W : Set E, IsOpen W ∧ ι z₀ ∈ W ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 R W := by
    intro z₀
    let φ := chartAt ℂ z₀
    let w₀ : ℂ := φ z₀
    have hw₀ : w₀ ∈ φ.target := φ.map_source (mem_chart_source ℂ z₀)
    let ψ : ℂ → E := fun w => ι (φ.symm w)
    have hψ_smooth : ContDiffAt ℝ ∞ ψ w₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w₀ :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
          (φ.open_target.mem_nhds hw₀)
      exact contMDiffAt_iff_contDiffAt.mp ((hι_smooth (φ.symm w₀)).comp w₀ h1)
    have hψ_w₀ : ψ w₀ = ι z₀ := congrArg ι (φ.left_inv (mem_chart_source ℂ z₀))
    have hψ_inj : Function.Injective (fderiv ℝ ψ w₀) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w₀ :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
          (φ.open_target.mem_nhds hw₀)
      have h1' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀ :=
        h1.mdifferentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι (φ.symm w₀) :=
        hι_smooth.mdifferentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) (φ.symm w₀)
      have hcomp : fderiv ℝ ψ w₀ =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι (φ.symm w₀)).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀) := by
        rw [← mfderiv_eq_fderiv]
        exact mfderiv_comp w₀ h2 h1'
      have hsymm_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀) := by
        have hφ_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm w₀) := by
          have hs : φ.symm w₀ ∈ φ.source := φ.map_target hw₀
          exact ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := z₀)).mdifferentiableOn
            (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
            (φ.symm w₀) hs).mdifferentiableAt (φ.open_source.mem_nhds hs)
        have hid : (φ ∘ φ.symm) =ᶠ[𝓝 w₀] id := by
          filter_upwards [φ.open_target.mem_nhds hw₀] with y hy
          exact φ.right_inv hy
        have hleft : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ φ.symm) w₀ =
            ContinuousLinearMap.id ℝ ℂ := by
          rw [hid.mfderiv_eq, mfderiv_id]
          rfl
        intro a b hab
        have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm w₀)) hab
        have hc : ∀ v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm w₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀ v) = v := fun v => by
          have h' := congrArg (fun f => f v) (mfderiv_comp w₀ hφ_diff h1')
          rw [hleft] at h'
          exact h'.symm
        simpa [hc] using this
      rw [hcomp]
      exact (hι_imm (φ.symm w₀)).comp hsymm_inj
    let e₁ : ℂ := 1
    let e₂ : ℂ := Complex.I
    let v₁ : ℂ → E := fun w => fderiv ℝ ψ w e₁
    let v₂ : ℂ → E := fun w => fderiv ℝ ψ w e₂
    have hv_smooth : ContDiffAt ℝ ∞ (fderiv ℝ ψ) w₀ :=
      hψ_smooth.fderiv_right (m := ∞) (by simp)
    have hv₁_smooth : ContDiffAt ℝ ∞ v₁ w₀ :=
      (ContinuousLinearMap.apply ℝ E e₁).contDiff.contDiffAt.comp w₀ hv_smooth
    have hv₂_smooth : ContDiffAt ℝ ∞ v₂ w₀ :=
      (ContinuousLinearMap.apply ℝ E e₂).contDiff.contDiffAt.comp w₀ hv_smooth
    let toC : ℝ × ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (1 : ℂ)) +
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I)
    let G : E × ℂ → ℂ := fun p =>
      toC (@inner ℝ E _ (p.1 - ψ p.2) (v₁ p.2), @inner ℝ E _ (p.1 - ψ p.2) (v₂ p.2))
    have hG0 : G (ι z₀, w₀) = 0 := by
      simp [G, hψ_w₀, sub_self, inner_zero_left]
    have hG_smooth : ContDiffAt ℝ 1 G (ι z₀, w₀) := by
      have hdiff : ContDiffAt ℝ ∞ (fun p : E × ℂ => p.1 - ψ p.2) (ι z₀, w₀) :=
        contDiffAt_fst.sub (hψ_smooth.comp (ι z₀, w₀) (f := Prod.snd) contDiffAt_snd)
      have h1 : ContDiffAt ℝ ∞ (fun p : E × ℂ => @inner ℝ E _ (p.1 - ψ p.2) (v₁ p.2)) (ι z₀, w₀) :=
        hdiff.inner ℝ (hv₁_smooth.comp (ι z₀, w₀) (f := Prod.snd) contDiffAt_snd)
      have h2 : ContDiffAt ℝ ∞ (fun p : E × ℂ => @inner ℝ E _ (p.1 - ψ p.2) (v₂ p.2)) (ι z₀, w₀) :=
        hdiff.inner ℝ (hv₂_smooth.comp (ι z₀, w₀) (f := Prod.snd) contDiffAt_snd)
      exact ((toC.contDiff.contDiffAt.comp (ι z₀, w₀) (h1.prod h2)).of_le
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
    have hG_bij : Function.Bijective (fderiv ℝ (fun w => G (ι z₀, w)) w₀) := by
      have hdψ : HasFDerivAt (fun w => ι z₀ - ψ w) (-(fderiv ℝ ψ w₀)) w₀ := by
        simpa using (hasFDerivAt_const (ι z₀) w₀).sub
          (hψ_smooth.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hd1 : HasFDerivAt v₁ (fderiv ℝ v₁ w₀) w₀ :=
        (hv₁_smooth.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hd2 : HasFDerivAt v₂ (fderiv ℝ v₂ w₀) w₀ :=
        (hv₂_smooth.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hi1 : HasFDerivAt (fun w => @inner ℝ E _ (ι z₀ - ψ w) (v₁ w))
          (innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))) w₀ := by
        have h := hdψ.inner ℝ hd1
        convert h using 1
        ext u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply, fderivInnerCLM_apply, hψ_w₀, sub_self, inner_zero_left, zero_add]
        rw [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, real_inner_comm]
      have hi2 : HasFDerivAt (fun w => @inner ℝ E _ (ι z₀ - ψ w) (v₂ w))
          (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))) w₀ := by
        have h := hdψ.inner ℝ hd2
        convert h using 1
        ext u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply, fderivInnerCLM_apply, hψ_w₀, sub_self, inner_zero_left, zero_add]
        rw [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, real_inner_comm]
      have hG_fd : HasFDerivAt (fun w => G (ι z₀, w))
          (toC.comp ((innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))).prod
            (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))))) w₀ :=
        toC.hasFDerivAt.comp w₀ (hi1.prod hi2)
      have hinj : Function.Injective (fderiv ℝ (fun w => G (ι z₀, w)) w₀) := by
        rw [hG_fd.fderiv]
        intro a b hab
        have hsub : (toC.comp ((innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))).prod
            (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))))) (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        let d : ℂ := a - b
        change (toC.comp ((innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))).prod
            (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))))) d = 0 at hsub
        have hre' : @inner ℝ E _ (fderiv ℝ ψ w₀ e₁) (fderiv ℝ ψ w₀ d) = 0 := by
          have := congrArg Complex.re hsub
          simpa [toC, v₁, Complex.real_smul, inner_neg_right, neg_eq_zero] using this
        have him' : @inner ℝ E _ (fderiv ℝ ψ w₀ e₂) (fderiv ℝ ψ w₀ d) = 0 := by
          have := congrArg Complex.im hsub
          simpa [toC, v₂, Complex.real_smul, inner_neg_right, neg_eq_zero] using this
        have hdecomp : d = d.re • e₁ + d.im • e₂ := by
          apply Complex.ext <;> simp [e₁, e₂]
        have hnorm : @inner ℝ E _ (fderiv ℝ ψ w₀ d) (fderiv ℝ ψ w₀ d) = 0 := by
          conv_lhs => arg 1; rw [hdecomp]
          rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
            hre', him']
          simp
        have hzero : fderiv ℝ ψ w₀ d = 0 := inner_self_eq_zero.mp hnorm
        exact sub_eq_zero.mp (hψ_inj (hzero.trans (map_zero _).symm))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (rfl : Module.finrank ℝ ℂ = Module.finrank ℝ ℂ)).mp hinj⟩
    obtain ⟨t, ht0, ht_smooth, -, ht_uniq⟩ := implicit_disc G (ι z₀) w₀ hG0 hG_smooth hG_bij
    have hψ_evt : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ ψ w :=
      ((hψ_smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).eventually (by simp)).mono
        fun w hw => hw.differentiableAt le_rfl
    have hR_eq : ∀ᶠ y in 𝓝 (ι z₀), R y = φ.symm (t y) := by
      have hφR : Tendsto (fun y => φ (R y)) (𝓝 (ι z₀)) (𝓝 w₀) :=
        ((φ.continuousAt (mem_chart_source ℂ z₀)).tendsto).comp (hR_tendsto z₀)
      have hpair : Tendsto (fun y => (y, φ (R y))) (𝓝 (ι z₀)) (𝓝 (ι z₀, w₀)) :=
        tendsto_id.prod_mk_nhds hφR
      filter_upwards [(hR_tendsto z₀) (φ.open_source.mem_nhds (mem_chart_source ℂ z₀)),
        hφR (φ.open_target.mem_nhds hw₀), hφR hψ_evt, hpair ht_uniq] with y hyS hyT hyD hyU
      have hmin_w : IsLocalMin (fun w : ℂ => ‖y - ψ w‖ ^ 2) (φ (R y)) := by
        filter_upwards [φ.open_target.mem_nhds hyT] with w hw
        have hle : ‖y - ι (R y)‖ ≤ ‖y - ι (φ.symm w)‖ := hR y (φ.symm w)
        have hl : ψ (φ (R y)) = ι (R y) := congrArg ι (φ.left_inv hyS)
        rw [hl]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hd_sq : HasFDerivAt (fun w : ℂ => ‖y - ψ w‖ ^ 2)
          ((2 : ℝ) • ((innerSL ℝ (y - ψ (φ (R y)))).comp (-(fderiv ℝ ψ (φ (R y))))))
          (φ (R y)) := by
        have hsub : HasFDerivAt (fun w : ℂ => y - ψ w) (-(fderiv ℝ ψ (φ (R y)))) (φ (R y)) := by
          simpa using (hasFDerivAt_const y (φ (R y))).sub hyD.hasFDerivAt
        have hnorm : HasFDerivAt (fun w : ℂ => @inner ℝ E _ (y - ψ w) (y - ψ w))
            ((2 : ℝ) • ((innerSL ℝ (y - ψ (φ (R y)))).comp (-(fderiv ℝ ψ (φ (R y))))))
            (φ (R y)) := by
          have := hsub.inner ℝ hsub
          convert this using 1
          ext u
          simp [inner_sub_left, real_inner_comm, two_smul]
        simpa [real_inner_self_eq_norm_sq] using hnorm
      have hfd0 : fderiv ℝ (fun w : ℂ => ‖y - ψ w‖ ^ 2) (φ (R y)) = 0 := hmin_w.fderiv_eq_zero
      rw [hd_sq.fderiv] at hfd0
      have hinner0 : ∀ u : ℂ, @inner ℝ E _ (y - ψ (φ (R y))) (fderiv ℝ ψ (φ (R y)) u) = 0 := fun u => by
        have hu := congrArg (fun L : ℂ →L[ℝ] ℝ => L u) hfd0
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.neg_apply, innerSL_apply, ContinuousLinearMap.zero_apply,
          smul_eq_mul, inner_neg_right, mul_neg, neg_eq_zero] at hu
        exact (mul_eq_zero.mp hu).resolve_left (by norm_num)
      have hGy : G (y, φ (R y)) = 0 := by
        simp [G, v₁, v₂, hinner0 e₁, hinner0 e₂]
      have htw : φ (R y) = t y := hyU hGy
      rw [← htw, φ.left_inv hyS]
    have hR_at : ∀ᶠ y in 𝓝 (ι z₀), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 R y := by
      have h1 : ∀ᶠ y in 𝓝 (ι z₀), ContDiffAt ℝ 1 t y := ht_smooth.eventually (by simp)
      have h2 : ∀ᶠ y in 𝓝 (ι z₀), t y ∈ φ.target :=
        ht_smooth.continuousAt.eventually (φ.open_target.mem_nhds (ht0 ▸ hw₀))
      have h3 : ∀ᶠ y in 𝓝 (ι z₀), R =ᶠ[𝓝 y] (fun y' => φ.symm (t y')) :=
        hR_eq.eventually_nhds
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      have hφ_symm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.symm (t y) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
          (φ.open_target.mem_nhds hy2)).of_le
            (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      exact (hφ_symm.comp y hy1.contMDiffAt).congr_of_eventuallyEq hy3
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp hR_at
    exact ⟨W, hW_open, hW_mem, fun y hy => (hW_sub hy).contMDiffWithinAt⟩
  choose W hW_open hW_mem hW_smooth using hR_local
  refine ⟨K, ι, ⋃ z : N, W z, R, hι_smooth, isOpen_iUnion hW_open,
    fun z => mem_iUnion.2 ⟨z, hW_mem z⟩, ?_, hR_idem⟩
  intro y hy
  obtain ⟨z, hz⟩ := mem_iUnion.1 hy
  exact ((hW_smooth z y hz).contMDiffAt ((hW_open z).mem_nhds hz)).contMDiffWithinAt

end Tubular
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv
