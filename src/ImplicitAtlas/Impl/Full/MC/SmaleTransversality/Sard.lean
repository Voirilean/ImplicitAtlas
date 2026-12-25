import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Transport
import VirtualFundamentalClass.Impl.Transversality.ParametricSard

/-!
# Choosing a parameter by the parametric Sard theorem
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle MeasureTheory

set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.MC.SmaleTransversality

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
  [T2Space X] {M : GW.ClosedSymplectic E X}

namespace Band

variable (D : Band M)

/-- Some parameter in any open set of submersive parameters makes the perturbed unstable
leaf of `p` transverse to every stable leaf. -/
theorem exists_good_param {p : X} {kp : ℕ}
    (hp : LeafChartStatement D.F (unstable D.F p) atBot kp)
    (hq : ∀ q ∈ criticalLocus E D.f, ∃ k, LeafChartStatement D.F (stable D.F q) atTop k)
    (hfin : (criticalLocus E D.f).Finite) (B : Set D.P) (hB : IsOpen B) (hne : B.Nonempty)
    (hsub : ∀ t ∈ B, ∀ z, D.f z ∈ Ioo (D.c + 5 * D.ε / 2) (D.c + 7 * D.ε / 2) → ∀ v : E,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t z) v) = (0 : ℝ) →
      ∃ τ : D.P, (show E from mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Ψ t z) t τ) = v) :
    ∃ t ∈ B, ∀ q ∈ criticalLocus E D.f, ∀ x ∈ unstable D.F p,
      D.f x ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) → D.Ψ t x ∈ stable D.F q →
      Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) x).toLinearMap
          (decSub M D.J D.f D.F atBot x) ⊔
        decSub M D.J D.f D.F atTop (D.Ψ t x) = ⊤ := by
  classical
  have hε := D.hε
  obtain ⟨ιp, hιp, -, hιpr, hιpd⟩ := hp
  choose kq ιq hιq hιqinj hιqr hιqd using fun q : criticalLocus E D.f => hq q.1 q.2
  let A : E ≃L[ℝ] VFC.Rn (Module.finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover (fun s : X => (chartAt E s).source)
    (fun s _ => (chartAt E s).open_source.mem_nhds (mem_chart_source E s))
  haveI : Finite (criticalLocus E D.f) := hfin.to_subtype
  let U : ∀ (_ : X) (q : criticalLocus E D.f),
      Set (((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) := fun s q =>
    {z | z.2 ∈ B ∧ D.f (ιp z.1.1) ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) ∧
      D.Ψ z.2 (ιp z.1.1) ∈ (chartAt E s).source ∧ ιq q z.1.2 ∈ (chartAt E s).source}
  let Φ : ∀ (_ : X) (q : criticalLocus E D.f),
      ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P → VFC.Rn (Module.finrank ℝ E) := fun s q z =>
    A (chartAt E s (D.Ψ z.2 (ιp z.1.1)) - chartAt E s (ιq q z.1.2))
  let bad : ∀ (_ : X) (_ : criticalLocus E D.f), Set D.P := fun s q =>
    {t | ∃ w : (Fin kp → ℝ) × (Fin (kq q) → ℝ), (w, t) ∈ U s q ∧ Φ s q (w, t) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun u => Φ s q (u, t)) w)}
  have hbad : ∀ s q, volume (bad s q) = 0 := by
    intro s q
    have h_t : ContMDiff 𝓘(ℝ, ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) 𝓘(ℝ, D.P) ∞
        (fun z : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P => z.2) :=
      (ContinuousLinearMap.snd ℝ ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) D.P).contMDiff
    have h_a : ContMDiff 𝓘(ℝ, ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) 𝓘(ℝ, Fin kp → ℝ) ∞
        (fun z : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P => z.1.1) :=
      ((ContinuousLinearMap.fst ℝ (Fin kp → ℝ) (Fin (kq q) → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) D.P)).contMDiff
    have h_b : ContMDiff 𝓘(ℝ, ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) 𝓘(ℝ, Fin (kq q) → ℝ) ∞
        (fun z : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P => z.1.2) :=
      ((ContinuousLinearMap.snd ℝ (Fin kp → ℝ) (Fin (kq q) → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) D.P)).contMDiff
    have hG1 : ContMDiff 𝓘(ℝ, ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) 𝓘(ℝ, E) ∞
        (fun z : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P => D.Ψ z.2 (ιp z.1.1)) :=
      D.smooth_Ψ.comp (h_t.prod_mk (hιp.comp h_a))
    have hG2 : ContMDiff 𝓘(ℝ, ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) 𝓘(ℝ, E) ∞
        (fun z : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P => ιq q z.1.2) := (hιq q).comp h_b
    have hUo : IsOpen (U s q) :=
      (hB.preimage continuous_snd).inter
        ((isOpen_Ioo.preimage (D.hf.continuous.comp (hιp.continuous.comp h_a.continuous))).inter
          (((chartAt E s).open_source.preimage hG1.continuous).inter
            ((chartAt E s).open_source.preimage hG2.continuous)))
    have hchart : ∀ G : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P → X,
        ContMDiff 𝓘(ℝ, ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) 𝓘(ℝ, E) ∞ G →
        (∀ z ∈ U s q, G z ∈ (chartAt E s).source) →
        ContDiffOn ℝ ∞ (fun z => chartAt E s (G z)) (U s q) := by
      intro G hG hm
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := s)).comp hG.contMDiffOn hm
    have hΦ : ContDiffOn ℝ ∞ (Φ s q) (U s q) :=
      A.toContinuousLinearMap.contDiff.comp_contDiffOn
        ((hchart _ hG1 fun z hz => hz.2.2.1).sub (hchart _ hG2 fun z hz => hz.2.2.2))
    refine VFC.volume_bad_section_parameters_eq_zero (U s q) (Φ s q) hUo hΦ ?_
    rintro ⟨⟨a, b⟩, t⟩ hz hz0 u
    have htB : t ∈ B := hz.1
    have hfa : D.f (ιp a) ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) := hz.2.1
    have hs1 : D.Ψ t (ιp a) ∈ (chartAt E s).source := hz.2.2.1
    have hs2 : ιq q b ∈ (chartAt E s).source := hz.2.2.2
    have heq : D.Ψ t (ιp a) = ιq q b := by
      have h1 : chartAt E s (D.Ψ t (ιp a)) = chartAt E s (ιq q b) :=
        sub_eq_zero.mp (A.map_eq_zero_iff.mp hz0)
      exact (chartAt E s).injOn hs1 hs2 h1
    set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E s) (D.Ψ t (ιp a)) with hL
    have hLs : Function.Surjective L :=
      (mdifferentiable_chart (I := 𝓘(ℝ, E)) s).mfderiv_surjective hs1
    have hch : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E s) (D.Ψ t (ιp a)) L :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, E)) s).mdifferentiableAt hs1).hasMFDerivAt
    have hch' : ∀ w : X, w = D.Ψ t (ιp a) → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E s) w L := by
      intro w hw
      subst hw
      exact hch
    set Ψt : D.P →L[ℝ] E := mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t' => D.Ψ t' (ιp a)) t with hΨt
    set dq : (Fin (kq q) → ℝ) →L[ℝ] E :=
      mfderiv 𝓘(ℝ, Fin (kq q) → ℝ) 𝓘(ℝ, E) (ιq q) b with hdq
    have hpt : HasFDerivAt (fun t' : D.P => Φ s q ((a, b), t'))
        (A.toContinuousLinearMap.comp (L.comp Ψt)) t := by
      have hc : ContMDiff 𝓘(ℝ, D.P) 𝓘(ℝ, E) ∞ (fun t' => D.Ψ t' (ιp a)) :=
        D.smooth_Ψ.comp (contMDiff_id.prod_mk (contMDiff_const (c := ιp a)))
      have h1 : HasMFDerivAt 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t' => D.Ψ t' (ιp a)) t Ψt :=
        ((hc t).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
      have h2 := hasMFDerivAt_iff_hasFDerivAt.mp (hch.comp t h1)
      exact A.toContinuousLinearMap.hasFDerivAt.comp t (h2.sub_const (chartAt E s (ιq q b)))
    have hpb : HasFDerivAt (fun b' : Fin (kq q) → ℝ => Φ s q ((a, b'), t))
        (A.toContinuousLinearMap.comp (-(L.comp dq))) b := by
      have h1 : HasMFDerivAt 𝓘(ℝ, Fin (kq q) → ℝ) 𝓘(ℝ, E) (ιq q) b dq :=
        (((hιq q) b).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
      have h2 := hasMFDerivAt_iff_hasFDerivAt.mp ((hch' _ heq.symm).comp b h1)
      exact A.toContinuousLinearMap.hasFDerivAt.comp b
        (h2.const_sub (chartAt E s (D.Ψ t (ιp a))))
    have hΦd : HasFDerivAt (Φ s q) (fderiv ℝ (Φ s q) ((a, b), t)) ((a, b), t) :=
      (((hΦ.differentiableOn (by exact_mod_cast le_top)) _ hz).differentiableAt
        (hUo.mem_nhds hz)).hasFDerivAt
    set dΦ := fderiv ℝ (Φ s q) ((a, b), t) with hdΦ
    have e_t : ∀ τ : D.P, dΦ (0, τ) = A (L (Ψt τ)) := by
      intro τ
      have h1 := hΦd.comp t (hasFDerivAt_prod_mk_right (𝕜 := ℝ)
        ((a, b) : (Fin kp → ℝ) × (Fin (kq q) → ℝ)) t)
      exact DFunLike.congr_fun (h1.unique hpt) τ
    have e_b : ∀ vb : Fin (kq q) → ℝ, dΦ ((0, vb), 0) = A (-(L (dq vb))) := by
      intro vb
      have h1 := hΦd.comp b ((hasFDerivAt_prod_mk_right (𝕜 := ℝ) a b).prod
        (hasFDerivAt_const t b))
      exact DFunLike.congr_fun (h1.unique hpb) vb
    obtain ⟨v, hv⟩ := hLs (A.symm u)
    have hxw : D.f (ιp a) ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) :=
      ⟨by linarith [hfa.1], by linarith [hfa.2]⟩
    have hfy : D.f (D.Ψ t (ιp a)) = D.f (ιp a) := D.f_Ψ t hxw
    set κ : ℝ := (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t (ιp a)) v) with hκ
    have hu1 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t (ιp a))
        (D.unit (D.Ψ t (ιp a)))) = 1 := by
      rw [D.df_unit, hfy]
      exact rho_one _ _ hε hxw
    have hker : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t (ιp a))
        (v - κ • (show E from D.unit (D.Ψ t (ιp a))))) = 0 := by
      have h1 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t (ιp a))
            (v - κ • (show E from D.unit (D.Ψ t (ιp a))))) =
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t (ιp a)) v) -
            κ * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t (ιp a))
              (D.unit (D.Ψ t (ιp a)))) := by
        refine (map_sub _ _ _).trans ?_
        exact congrArg₂ (fun a b : ℝ => a - b) rfl (_root_.map_smul _ _ _)
      rw [h1, hu1, mul_one]
      exact sub_self κ
    obtain ⟨τ, hτ⟩ := hsub t htB (ιp a) ⟨by linarith [hfa.1], by linarith [hfa.2]⟩ _ hker
    have hyq : D.Ψ t (ιp a) ∈ stable D.F q.1 := by
      rw [heq, ← hιqr q]
      exact mem_range_self b
    have hunit : (show TangentSpace 𝓘(ℝ, E) (D.Ψ t (ιp a)) from
        -(κ • (show E from D.unit (D.Ψ t (ιp a))))) ∈
        decSub M D.J D.f D.F atTop (D.Ψ t (ιp a)) :=
      Submodule.neg_mem _ (Submodule.smul_mem _ κ (Submodule.smul_mem _ _
        (gradient_decaying M D.J D.f D.F D.hf q.2 hyq)))
    obtain ⟨-, -, hrange⟩ := hιqd q b
    have key : ∀ w : X, w = D.Ψ t (ιp a) → ∀ z : E,
        (show TangentSpace 𝓘(ℝ, E) (D.Ψ t (ιp a)) from z) ∈
          decaying D.F atTop (D.Ψ t (ιp a)) →
        (show TangentSpace 𝓘(ℝ, E) w from z) ∈ decaying D.F atTop w := by
      intro w hw z h
      subst hw
      exact h
    have hmem := key _ heq.symm _ hunit
    rw [← hrange] at hmem
    obtain ⟨vb, hvb⟩ := hmem
    have hvb' : dq vb = -(κ • (show E from D.unit (D.Ψ t (ιp a)))) := hvb
    have hτ' : Ψt τ = v - κ • (show E from D.unit (D.Ψ t (ιp a))) := hτ
    refine ⟨((0, vb), τ), ?_⟩
    have hsplit : ((((0 : Fin kp → ℝ), vb), τ) : ((Fin kp → ℝ) × (Fin (kq q) → ℝ)) × D.P) =
        ((0, vb), 0) + (0, τ) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
    have hlast : L (Ψt τ) + -(L (dq vb)) = A.symm u := by
      rw [← sub_eq_add_neg, ← map_sub, hτ', hvb', sub_neg_eq_add, sub_add_cancel]
      exact hv
    calc dΦ ((0, vb), τ) = dΦ ((0, vb), 0) + dΦ (0, τ) := by rw [hsplit, map_add]
      _ = A (-(L (dq vb))) + A (L (Ψt τ)) := by rw [e_b, e_t]
      _ = A (L (Ψt τ) + -(L (dq vb))) := by rw [add_comm, ← map_add]
      _ = u := by rw [hlast, A.apply_symm_apply]
  have hnull : volume (⋃ s ∈ S, ⋃ q : criticalLocus E D.f, bad s q) = 0 :=
    (measure_biUnion_null_iff S.countable_toSet).2 fun s _ =>
      measure_iUnion_null fun q => hbad s q
  have hnot : ¬ B ⊆ ⋃ s ∈ S, ⋃ q : criticalLocus E D.f, bad s q := fun h =>
    (hB.measure_pos volume hne).ne' (measure_mono_null h hnull)
  obtain ⟨t, htB, htn⟩ := Set.not_subset.mp hnot
  refine ⟨t, htB, fun q hqc x hx hfx hy => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, ιp a = x := by
    rw [← hιpr] at hx
    exact hx
  subst ha
  obtain ⟨b, hb⟩ : ∃ b, ιq ⟨q, hqc⟩ b = D.Ψ t (ιp a) := by
    rw [← hιqr ⟨q, hqc⟩] at hy
    exact hy
  obtain ⟨s, hsS, hys⟩ : ∃ s ∈ S, D.Ψ t (ιp a) ∈ (chartAt E s).source := by
    simpa using hS (mem_univ (D.Ψ t (ιp a)))
  have hys' : ιq ⟨q, hqc⟩ b ∈ (chartAt E s).source := by rw [hb]; exact hys
  have hsurj : Function.Surjective
      (fderiv ℝ (fun u => Φ s ⟨q, hqc⟩ (u, t)) (a, b)) := by
    by_contra h
    apply htn
    refine mem_iUnion₂.mpr ⟨s, hsS, mem_iUnion.mpr ⟨⟨q, hqc⟩, (a, b), ⟨htB, hfx, hys, hys'⟩, ?_, h⟩⟩
    show A (chartAt E s (D.Ψ t (ιp a)) - chartAt E s (ιq ⟨q, hqc⟩ b)) = 0
    rw [hb, sub_self, map_zero]
  set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E s) (D.Ψ t (ιp a)) with hL
  have hLi : Function.Injective L :=
    (mdifferentiable_chart (I := 𝓘(ℝ, E)) s).mfderiv_injective hys
  have hch : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E s) (D.Ψ t (ιp a)) L :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, E)) s).mdifferentiableAt hys).hasMFDerivAt
  have hch' : ∀ w : X, w = D.Ψ t (ιp a) → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E s) w L := by
    intro w hw
    subst hw
    exact hch
  set dΨ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) (ιp a) with hdΨ
  set dp : (Fin kp → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, E) ιp a with hdp
  set dq : (Fin (kq ⟨q, hqc⟩) → ℝ) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Fin (kq ⟨q, hqc⟩) → ℝ) 𝓘(ℝ, E) (ιq ⟨q, hqc⟩) b with hdq
  have hΨm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) (ιp a) dΨ := by
    have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.Ψ t) :=
      D.smooth_Ψ.comp ((contMDiff_const (c := t)).prod_mk contMDiff_id)
    exact ((hc (ιp a)).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
  have hpm : HasMFDerivAt 𝓘(ℝ, Fin kp → ℝ) 𝓘(ℝ, E) ιp a dp :=
    ((hιp a).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
  have hqm : HasMFDerivAt 𝓘(ℝ, Fin (kq ⟨q, hqc⟩) → ℝ) 𝓘(ℝ, E) (ιq ⟨q, hqc⟩) b dq :=
    (((hιq ⟨q, hqc⟩) b).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
  have hfst : HasMFDerivAt 𝓘(ℝ, (Fin kp → ℝ) × (Fin (kq ⟨q, hqc⟩) → ℝ)) 𝓘(ℝ, Fin kp → ℝ)
      (ContinuousLinearMap.fst ℝ (Fin kp → ℝ) (Fin (kq ⟨q, hqc⟩) → ℝ)) (a, b)
      (ContinuousLinearMap.fst ℝ (Fin kp → ℝ) (Fin (kq ⟨q, hqc⟩) → ℝ)) :=
    (ContinuousLinearMap.fst ℝ (Fin kp → ℝ) (Fin (kq ⟨q, hqc⟩) → ℝ)).hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℝ, (Fin kp → ℝ) × (Fin (kq ⟨q, hqc⟩) → ℝ))
      𝓘(ℝ, Fin (kq ⟨q, hqc⟩) → ℝ)
      (ContinuousLinearMap.snd ℝ (Fin kp → ℝ) (Fin (kq ⟨q, hqc⟩) → ℝ)) (a, b)
      (ContinuousLinearMap.snd ℝ (Fin kp → ℝ) (Fin (kq ⟨q, hqc⟩) → ℝ)) :=
    (ContinuousLinearMap.snd ℝ (Fin kp → ℝ) (Fin (kq ⟨q, hqc⟩) → ℝ)).hasMFDerivAt
  have h1 := hasMFDerivAt_iff_hasFDerivAt.mp
    (hch.comp (a, b) (hΨm.comp (a, b) (hpm.comp (a, b) hfst)))
  have h2 := hasMFDerivAt_iff_hasFDerivAt.mp
    ((hch' _ hb).comp (a, b) (hqm.comp (a, b) hsnd))
  have h12 : HasFDerivAt (fun u => Φ s ⟨q, hqc⟩ (u, t)) _ (a, b) :=
    A.toContinuousLinearMap.hasFDerivAt.comp (a, b) (h1.sub h2)
  refine eq_top_iff.mpr fun w' _ => ?_
  obtain ⟨vv, hvv⟩ := hsurj (A (L (show E from w')))
  rw [h12.fderiv] at hvv
  have hvv' : L (dΨ (dp vv.1)) - L (dq vv.2) = L (show E from w') := A.injective hvv
  have hw' : (show E from w') = dΨ (dp vv.1) + -(dq vv.2) := by
    apply hLi
    rw [← sub_eq_add_neg, map_sub]
    exact hvv'.symm
  obtain ⟨-, -, hpr⟩ := hιpd a
  obtain ⟨-, -, hqr⟩ := hιqd ⟨q, hqc⟩ b
  have hm1 : (show TangentSpace 𝓘(ℝ, E) (ιp a) from dp vv.1) ∈
      decSub M D.J D.f D.F atBot (ιp a) := by
    show _ ∈ decaying D.F atBot (ιp a)
    rw [← hpr]
    exact ⟨vv.1, rfl⟩
  have hm2 : (show TangentSpace 𝓘(ℝ, E) (ιq ⟨q, hqc⟩ b) from dq vv.2) ∈
      decaying D.F atTop (ιq ⟨q, hqc⟩ b) := by
    rw [← hqr]
    exact ⟨vv.2, rfl⟩
  have key : ∀ w : X, w = D.Ψ t (ιp a) → ∀ z : E,
      (show TangentSpace 𝓘(ℝ, E) w from z) ∈ decaying D.F atTop w →
      (show TangentSpace 𝓘(ℝ, E) (D.Ψ t (ιp a)) from z) ∈
        decaying D.F atTop (D.Ψ t (ιp a)) := by
    intro w hw z h
    subst hw
    exact h
  have hm2' : (show TangentSpace 𝓘(ℝ, E) (D.Ψ t (ιp a)) from dq vv.2) ∈
      decSub M D.J D.f D.F atTop (D.Ψ t (ιp a)) := key _ hb _ hm2
  have hm1' := Submodule.mem_map_of_mem
    (f := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) (ιp a)).toLinearMap) hm1
  have h3 := Submodule.add_mem_sup hm1' (Submodule.neg_mem _ hm2')
  exact Eq.mp (congrArg (fun z : E => (show TangentSpace 𝓘(ℝ, E) (D.Ψ t (ιp a)) from z) ∈
    Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) (ιp a)).toLinearMap
        (decSub M D.J D.f D.F atBot (ιp a)) ⊔
      decSub M D.J D.f D.F atTop (D.Ψ t (ιp a))) hw'.symm) h3

end Band

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality
