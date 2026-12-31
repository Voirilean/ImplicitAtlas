import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueSplit
import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueContSplit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Limits
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Smooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz.Basic

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Basic

theorem proved : CrossRatioContinuityStep := by
  have hIso : IsothermalFibreChartsStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal.Basic.proved
  have hSmooth : SmoothLocusLimitStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Smooth.Basic.proved
  have hNode : NodeExtensionStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.Basic.proved
  have hHurwitz : HurwitzUniqueMedianStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz.Basic.proved
  intro hEU n hn P t
  haveI : FirstCountableTopology (DM.TotalModel 0 n) :=
    UniformSpace.firstCountableTopology (α := Fin (3 * 0 + n - 3 + 1) → ℂ)
  haveI : FirstCountableTopology P.T :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.firstCountable_of_charts (DM.TotalModel 0 n)
  let G : P.T → AN.RiemannSphere := fun z => canonicalCrossRatioPt hEU n hn t (P.total z)
  change Continuous G
  refine SeqContinuous.continuous fun z z₀ hz => ?_
  by_contra hnot
  rw [Filter.tendsto_iff_forall_eventually_mem] at hnot
  push_neg at hnot
  obtain ⟨U, hU, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ x in atTop, (G ∘ z) x ∉ U := Filter.not_eventually.mp hfreq
  obtain ⟨ψ, hψ_mono, hψ_not⟩ := Filter.extraction_of_frequently_atTop hfreq'
  let z' : ℕ → P.T := z ∘ ψ
  have hz' : Tendsto z' atTop (𝓝 z₀) := hz.comp hψ_mono.tendsto_atTop
  let b₀ : P.B := P.F.proj z₀
  let b' : ℕ → P.B := fun k => P.F.proj (z' k)
  have hb' : Tendsto b' atTop (𝓝 b₀) := P.F.proj_continuous.continuousAt.tendsto.comp hz'
  obtain ⟨φ, f_sm, hφ_mono, hLim⟩ := hSmooth hIso hEU n hn P t b₀ b' hb'
  have hbφ : Tendsto (b' ∘ φ) atTop (𝓝 b₀) := hb'.comp hφ_mono.tendsto_atTop
  obtain ⟨f, hf_cont, hf_hol, hf_eq, hf_tendsto⟩ := hNode hIso hEU n hn P t b₀ (b' ∘ φ) hbφ f_sm hLim
  have hmark : ∀ i : Fin n,
      f ((P.obj b₀).val.mark i) = f_sm ⟨P.F.mark i b₀, P.F.mark_section i b₀⟩ := by
    intro i
    have hms : (P.realise b₀ ((P.obj b₀).val.mark i)).val ∈
        P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
      rw [P.mark b₀ i]
      exact P.geom.marked_smooth i b₀
    have hsub : P.realise b₀ ((P.obj b₀).val.mark i) = ⟨P.F.mark i b₀, P.F.mark_section i b₀⟩ :=
      Subtype.ext (P.mark b₀ i)
    rw [hf_eq _ hms, hsub]
  have hf0 : f ((P.obj b₀).val.mark t.1.1) = OnePoint.some 0 := (hmark t.1.1).trans hLim.2.2.1
  have hf1 : f ((P.obj b₀).val.mark t.1.2.1) = OnePoint.some 1 := (hmark t.1.2.1).trans hLim.2.2.2.1
  have hfinf : f ((P.obj b₀).val.mark t.1.2.2) = OnePoint.infty := (hmark t.1.2.2).trans hLim.2.2.2.2
  have hf_lim : SmoothLocusLimit hEU n hn P t b₀ (b' ∘ φ) (fun y => f ((P.realise b₀).symm y)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w w₀ hw₀ _hw₀_sm hw_proj hw_tend
      exact hf_tendsto w w₀ hw₀ hw_proj hw_tend
    · have hfun : (fun x => f ((P.realise b₀).symm (P.realise b₀ ((P.obj b₀).val.curve.ν x)))) =
          f ∘ (P.obj b₀).val.curve.ν := by
        funext x
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [hfun]
      exact hf_hol.contMDiffOn
    · dsimp only
      have hsub : (P.realise b₀).symm ⟨P.F.mark t.1.1 b₀, P.F.mark_section t.1.1 b₀⟩ =
          (P.obj b₀).val.mark t.1.1 := by
        apply (P.realise b₀).injective
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext (P.mark b₀ t.1.1).symm
      rw [hsub]
      exact hf0
    · dsimp only
      have hsub : (P.realise b₀).symm ⟨P.F.mark t.1.2.1 b₀, P.F.mark_section t.1.2.1 b₀⟩ =
          (P.obj b₀).val.mark t.1.2.1 := by
        apply (P.realise b₀).injective
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext (P.mark b₀ t.1.2.1).symm
      rw [hsub]
      exact hf1
    · dsimp only
      have hsub : (P.realise b₀).symm ⟨P.F.mark t.1.2.2 b₀, P.F.mark_section t.1.2.2 b₀⟩ =
          (P.obj b₀).val.mark t.1.2.2 := by
        apply (P.realise b₀).injective
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext (P.mark b₀ t.1.2.2).symm
      rw [hsub]
      exact hfinf
  have hf_uniq := hHurwitz hIso hEU n hn P t b₀ (b' ∘ φ) hbφ f hf_cont hf_hol hf0 hf1 hfinf hf_lim
  have hf_is : IsThreeMarkMap (P.obj b₀).val t f :=
    ⟨hf_cont, hf_hol, hf0, hf1, hfinf, hf_uniq⟩
  have hf_canon : f = canonicalThreeMarkMap hEU hn (P.obj b₀) t :=
    canonicalThreeMarkMap_eq_of_is hEU hn (P.obj b₀) t hf_is
  have htend : Tendsto (fun k => G (z' (φ k))) atTop (𝓝 (G z₀)) := by
    have h1 := hf_tendsto (z' ∘ φ) z₀ rfl (fun _ => rfl) (hz'.comp hφ_mono.tendsto_atTop)
    have hval : f ((P.realise b₀).symm ⟨z₀, rfl⟩) = G z₀ := by
      rw [hf_canon]
      rfl
    rwa [hval] at h1
  have hev := (Filter.tendsto_iff_forall_eventually_mem.mp htend U hU)
  obtain ⟨k, hk⟩ := hev.exists
  exact hψ_not (φ k) hk

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Basic
