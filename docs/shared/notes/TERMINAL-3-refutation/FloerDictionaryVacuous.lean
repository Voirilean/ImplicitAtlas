import ImplicitAtlas.Specs.Full.EL.FloerSectionModels

/-!
Specification obstruction for card `XT3_FA_FLOER_SEC`: for an admissible `D` the structure
`FloerEL04Dictionary X D` is empty, so the conjunct `FloerEL04Bridge` is vacuous.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerSections

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped ContDiff

/-- No admissible EL04 datum admits a dictionary: `collar_lift` asks for a single valued smooth
lift of the period-one collar annulus. -/
theorem dictionary_false {ι : Type} [Fintype ι] [DecidableEq ι] {X : FloerCylinderInput}
    {D : CylindricalEllipticData ι} (dict : FloerEL04Dictionary X D) {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) : False := by
  obtain ⟨w, ε, hw, hε, -, h⟩ := (hD.ends (dict.endIdx true)).collar_gluing
  dsimp only at h
  obtain ⟨hcollar, htarget, hsmooth, -, hinj, -, -, -, -, -, -, hexc, -⟩ := h
  have hdir := dict.positive_end
  set e := D.endData (dict.endIdx true) with he
  have hreg : e.region = CylinderRegion.positive e.start := by
    unfold CylindricalEnd.region
    rw [hdir]
    rfl
  set a := e.chartIdx with ha
  let y : ℝ → PlaneCoord := fun t =>
    (e.start + w / 2) • planeDir 1 + t • planeDir 0
  have hy0 : ∀ t, y t 0 = t := by
    intro t
    simp [y, planeDir]
  have hy1 : ∀ t, y t 1 = e.start + w / 2 := by
    intro t
    simp [y, planeDir]
  have hdist : ∀ t, e.region.distance (y t) = w / 2 := by
    intro t
    rw [hreg]
    simp [CylinderRegion.distance, hy1]
  have hcol : ∀ t, y t ∈ e.collar := by
    intro t
    rw [hcollar]
    refine ⟨?_, ?_⟩ <;> rw [hdist] <;> linarith
  have hext : ∀ t, y t ∈ e.region.extCollarStrip w ε := by
    intro t
    refine ⟨?_, ?_⟩ <;> rw [hdist] <;> linarith
  have hpunct : ∀ t, e.change (y t) ∈ D.puncturedTarget a := by
    intro t
    refine ⟨htarget _ (hext t), ?_⟩
    intro hmem
    obtain ⟨e', he'⟩ := Set.mem_iUnion.1 hmem
    have hfill : (D.S.chart a).symm (e.change (y t)) ∈ e.filledDiscSurf :=
      ⟨e.change (y t), Or.inr ⟨y t, hcol t, rfl⟩, rfl⟩
    by_cases hee : e' = dict.endIdx true
    · subst hee
      obtain ⟨z, hz, hzeq⟩ := he'
      have hz' : z = e.change (y t) :=
        (D.S.chart a).symm.injOn (e.excised_sub hz) (htarget _ (hext t)) hzeq
      rw [hz'] at hz
      have := (hexc _ (hext t)).1 hz
      rw [hdist] at this
      linarith
    · have h1 : (D.S.chart a).symm (e.change (y t)) ∈ (D.endData e').filledDiscSurf := by
        obtain ⟨z, hz, hzeq⟩ := he'
        exact ⟨z, Or.inl hz, hzeq⟩
      exact Set.disjoint_left.1 (hD.ends_disjoint (Ne.symm hee)) hfill h1
  have hycont : Continuous y := by
    fun_prop
  have hchange : Continuous fun t => e.change (y t) :=
    ((hsmooth 0).continuousOn).comp_continuous hycont hext
  have hg : Continuous fun t => dict.lift a (e.change (y t)) :=
    ((dict.smooth_lift a).continuousOn).comp_continuous hchange hpunct
  let f : ℝ → ℝ := fun t => dict.lift a (e.change (y t)) 0 - t
  have hf : Continuous f :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hg)).sub continuous_id
  have hint : ∀ t, ∃ m : ℤ, f t = m := by
    intro t
    obtain ⟨m, hm⟩ := dict.collar_lift true (y t) (hcol t)
    refine ⟨m, ?_⟩
    change dict.lift a (e.change (y t)) 0 - t = (m : ℝ)
    change dict.lift a (e.change (y t)) = _ at hm
    rw [hm]
    have : (y t + (m : ℝ) • planeDir 0) 0 = t + m := by
      rw [PiLp.add_apply, hy0]
      simp [planeDir]
    rw [this]
    ring
  have hper : e.change (y 1) = e.change (y 0) := by
    refine (hinj _ (hext 1) _ (hext 0)).2 ⟨1, ?_⟩
    simp [y]
  have h10 : f 1 = f 0 - 1 := by
    change dict.lift a (e.change (y 1)) 0 - 1 = dict.lift a (e.change (y 0)) 0 - 0 - 1
    rw [hper]
    ring
  have hmid : f 0 - 1 / 2 ∈ Set.Icc (f 1) (f 0) := by
    rw [h10]
    constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one) hf.continuousOn hmid
  obtain ⟨m, hm⟩ := hint t
  obtain ⟨n, hn⟩ := hint 0
  rw [hm, hn] at ht
  have h2 : ((2 * m : ℤ) : ℝ) = ((2 * n - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : (2 * m : ℤ) = 2 * n - 1 := by exact_mod_cast h2
  omega

/-- Consequently the EL04 bridge conjunct of `FloerSectionAnalysis` is vacuously true. -/
theorem bridge_vacuous : FloerEL04Bridge := by
  intro x ι _ _ D dict δb hD
  exact (dictionary_false dict hD).elim

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerSections
end
