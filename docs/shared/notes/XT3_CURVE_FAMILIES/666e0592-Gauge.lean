import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Uniqueness.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-! A diagnostic for the nodal gluing problem. A change of trivialization
by a holomorphic unit preserves the smoothing parameter. The uniquely
determined classifying map cannot be forced to preserve both local
coordinates under all such changes. -/
noncomputable section
open scoped Manifold Topology ContDiff
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
open Node.Universality.Existence.BufferedCousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Gauge

variable {g n : ℕ} (F : CurveFamilyData g n) (b : F.B)

def canonical : LocalClassification F F b b (MarkedCurve.Iso.refl _) where
  U := univ
  isOpen := isOpen_univ
  mem := mem_univ b
  f := id
  u := id
  base_eq := rfl
  holBase := contMDiffOn_id
  holTotal := contMDiffOn_id
  over := fun _ _ => rfl
  fibre := fun _ _ => ⟨MarkedCurve.Iso.refl _, fun _ => rfl⟩
  central := fun _ => rfl

theorem nonconstant (i : Fin (3*g+n-3)) :
    ∃ h : F.B → ℂ, h b = 1 ∧ ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω h b ∧
      (∀ᶠ t in 𝓝 b, h t ≠ 0) ∧ ¬ (∀ᶠ t in 𝓝 b, h t = 1) := by
  let e := chartAt (BaseModel g n) b
  let h : F.B → ℂ := fun t => 1 + (e t i - e b i)
  have hb : h b = 1 := by simp [h]
  have he : b ∈ e.source := mem_chart_source _ _
  have he' : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω e b :=
    (contMDiffOn_chart (x := b)).contMDiffAt (e.open_source.mem_nhds he)
  have hp : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (fun t => e t i) b :=
    (ContinuousLinearMap.proj i : BaseModel g n →L[ℂ] ℂ).contMDiff.contMDiffAt.comp b he'
  have hh : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω h b :=
    contMDiffAt_const.add (hp.sub contMDiffAt_const)
  refine ⟨h, hb, hh, hh.continuousAt.eventually_ne (by rw [hb]; exact one_ne_zero), ?_⟩
  intro hc
  have hk : ∀ᶠ y in 𝓝 (e b), y i = e b i := by
    rw [← e.map_nhds_eq he]
    change ∀ᶠ t in 𝓝 b, e t i = e b i
    filter_upwards [hc] with t ht
    exact sub_eq_zero.mp (add_left_cancel (ht.trans (add_zero _).symm))
  have ht : Tendsto (fun z : ℂ => fun k : Fin (3*g+n-3) => e b k + z)
      (𝓝[≠] 0) (𝓝 (e b)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa using ((tendsto_const_nhds (x := e b j)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℂ)ᶜ) (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0))))
  obtain ⟨z,hz,hne⟩ := ((ht.eventually hk).and self_mem_nhdsWithin).exists
  exact hne (add_left_cancel (hz.trans (add_zero _).symm))

theorem branch (D : WorkingCover F b) (j : Fin D.δ) :
    ∀ᶠ t in 𝓝 b, ∃ z ∈ D.O j, F.F.proj z = t ∧ D.X j z ≠ 0 := by
  have hx' : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ Metric.ball 0 D.δr :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) D.hδr)
  obtain ⟨x,hx,hne⟩ := (hx'.and self_mem_nhdsWithin).exists
  obtain ⟨hz,hp,hX,-⟩ := D.work_inverse j b D.hbVn x 0 (mem_ball_zero_iff.mp hx)
    (by simpa using D.hδr) (by rw [mul_zero, D.hτb])
  have hc := (D.hX j).continuousOn.continuousAt
    ((D.hOplus j).mem_nhds (D.O_subset j hz))
  have hu := (D.hO j).mem_nhds hz
  have hv := hc.eventually_ne (show D.X j (D.Z j b x 0) ≠ 0 by rw [hX]; exact hne)
  have ht := (Compat.ProjOpen.Basic.proj_isOpenMap g n F).image_mem_nhds
    (inter_mem hu hv)
  rw [hp] at ht
  filter_upwards [ht] with t h
  obtain ⟨z,⟨h1,h2⟩,h3⟩ := h
  exact ⟨z,h1,h3,h2⟩

theorem obstruction (hs : stableRange g n) (hk : KSInjective F b)
    (D : WorkingCover F b) (j : Fin D.δ) :
    ∃ h : F.B → ℂ, h b = 1 ∧ ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω h b ∧
      (∀ᶠ t in 𝓝 b, ∀ z ∈ D.O j, F.F.proj z = t →
        (h t * D.X j z) * (D.Y j z / h t) = D.τ j t) ∧
      ¬ ∃ L : LocalClassification F F b b (MarkedCurve.Iso.refl _),
        ∀ᶠ t in 𝓝 b, ∀ z ∈ D.O j, F.F.proj z = t → D.X j (L.u z) = h t * D.X j z := by
  obtain ⟨h,hb,ha,hn,hg⟩ := nonconstant F b ⟨j.val,j.isLt.trans_le D.hδle⟩
  refine ⟨h,hb,ha,?_,?_⟩
  · filter_upwards [hn] with t ht
    intro z hz he
    rw [← he, ← D.hprod j z (D.O_subset j hz), he]
    field_simp
    ring
  rintro ⟨L,hL⟩
  obtain ⟨V,hV,hbV,-,-,hu⟩ :=
    Node.Universality.Uniqueness.classification_germ_unique_nodal g n hs F b
      ⟨_, D.hq_nodes j⟩ hk F b (MarkedCurve.Iso.refl _) L (canonical F b)
  apply hg
  filter_upwards [hV.mem_nhds hbV,hL,branch F b D j] with t ht hlt hz
  obtain ⟨z,hz,hp,hx⟩ := hz
  have he : L.u z = z := hu (show z ∈ F.F.proj ⁻¹' V from show F.F.proj z ∈ V from hp.symm ▸ ht)
  have hh := hlt z hz hp
  rw [he] at hh
  exact mul_right_cancel₀ hx (hh.symm.trans (one_mul _).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Gauge

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Gauge.obstruction
