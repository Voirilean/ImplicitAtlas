import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.EndGap

/-!
# Step 2: Contracting `(γ s).path` to `m.stage.path` at a uniform admissible weight `δ'`
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology Real
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff unitInterval

variable {T : FloerTarget}

private theorem contDiffOn_hCoord' {p q : FloerEnd T} (P : FloerCylinderPath T p q) (x : T.M) :
    ContDiffOn ℝ ∞ (P.hCoord x) (univ ×ˢ (extChartAt T.I x).target) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set φ := extChartAt T.I x
  intro z₀ hz₀
  have hψ : ContMDiffAt 𝓘(ℝ, T.E) T.I ∞ φ.symm z₀.2 :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz₀.2)
  have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × T.E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : (ℝ × ℝ) × T.E => z.1) z₀ :=
    (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prod_mk
      (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × T.E) T.I ∞ (fun z : (ℝ × ℝ) × T.E => φ.symm z.2) z₀ :=
    hψ.comp z₀ contDiff_snd.contMDiff.contMDiffAt
  exact ((P.smoothH _).comp z₀ (h1.prod_mk h2)).contDiffAt.contDiffWithinAt

private theorem continuousOn_iteratedFDeriv_hCoord_loop {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (x₀ : T.M) (j : ℕ) :
    ContinuousOn
      (fun z : unitInterval × ((ℝ × ℝ) × T.E) =>
        iteratedFDeriv ℝ j ((γ z.1).path.hCoord x₀) z.2)
      (univ ×ˢ (univ ×ˢ (extChartAt T.I x₀).target)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  set U : Set ((ℝ × ℝ) × T.E) := univ ×ˢ (extChartAt T.I x₀).target
  have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x₀)
  refine continuousOn_of_compact_unif hUo
    (fun s y => iteratedFDeriv ℝ j ((γ s).path.hCoord x₀) y)
    (fun s y hy => ((contDiffOn_hCoord' (γ s).path x₀).contDiffAt (hUo.mem_nhds hy)).iteratedFDeriv_right
      (m := 0) (i := j) (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤)) |>.continuousAt.continuousWithinAt)
    (fun s₀ K hKc hKU ε hε => ?_)
  have hbas : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
      {z | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (z.1.hCoord x₀) y - iteratedFDeriv ℝ j ((γ s₀).path.hCoord x₀) y‖ < ε} :=
    FloerBasic.h (γ s₀).path x₀ j K hKc (fun z hz => (hKU hz).2) ε hε
  have hopen : IsOpen (γ ⁻¹' (FloerStage.view ⁻¹'
      {z | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (z.1.hCoord x₀) y - iteratedFDeriv ℝ j ((γ s₀).path.hCoord x₀) y‖ < ε})) :=
    (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 hγ)
  exact hopen.mem_nhds fun y _ => by simpa [FloerStage.view] using hε

private theorem iteratedFDeriv_const_smul_of_contDiffOn {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set F} (hU : IsOpen U) {f : F → E} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) (j : ℕ)
    {x : F} (hx : x ∈ U) :
    iteratedFDeriv ℝ j (fun y => c • f y) x = c • iteratedFDeriv ℝ j f x := by
  induction j generalizing x with
  | zero =>
    ext m; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    rw [← map_smul]
    congr 1
    have hev : iteratedFDeriv ℝ j (fun y => c • f y) =ᶠ[𝓝 x] fun y => c • iteratedFDeriv ℝ j f y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    rw [hev.fderiv_eq]
    have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := j)
        (by exact_mod_cast (le_top : (1 : ℕ∞) + j ≤ ⊤))).differentiableAt le_rfl
    exact fderiv_const_smul hdf c

private theorem fderiv_slice_snd_contOn {Λ F : Type*}
    [TopologicalSpace Λ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set F} (hU : IsOpen U) (s₀ : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Λ → ℝ × F → E)
    (hG_sm : ∀ a : Λ, ContDiffOn ℝ ∞ (G a) (univ ×ˢ U))
    (hG_d1 : ContinuousOn (fun z : Λ × (ℝ × F) => iteratedFDeriv ℝ 1 (G z.1) z.2)
      (univ ×ˢ (univ ×ˢ U))) :
    ContinuousOn (fun z : Λ × F => fderiv ℝ (fun y : F => G z.1 (s₀, y)) z.2) (univ ×ˢ U) := by
  have hfd_full : ContinuousOn (fun z : Λ × (ℝ × F) => fderiv ℝ (G z.1) z.2)
      (univ ×ˢ (univ ×ˢ U)) := by
    have h0 := (continuousOn_iteratedFDeriv_fderiv_iff G 0).2 hG_d1
    have heq : (fun z : Λ × (ℝ × F) => fderiv ℝ (G z.1) z.2) =
        (continuousMultilinearCurryFin0 ℝ (ℝ × F) ((ℝ × F) →L[ℝ] E)) ∘
          (fun z : Λ × (ℝ × F) => iteratedFDeriv ℝ 0 (fderiv ℝ (G z.1)) z.2) := by
      funext z; simp [continuousMultilinearCurryFin0, iteratedFDeriv_zero_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × F) ((ℝ × F) →L[ℝ] E)).continuous.comp_continuousOn h0
  let Rcomp : ((ℝ × F) →L[ℝ] E) →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ F (ℝ × F) E).flip (ContinuousLinearMap.inr ℝ ℝ F)
  have hcomp : ContinuousOn (fun z : Λ × F => Rcomp (fderiv ℝ (G z.1) (s₀, z.2))) (univ ×ˢ U) :=
    Rcomp.continuous.comp_continuousOn
      (hfd_full.comp (continuousOn_fst.prod (continuousOn_const.prod continuousOn_snd))
        fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩)
  refine hcomp.congr fun z hz => ?_
  have h1 : HasFDerivAt (G z.1) (fderiv ℝ (G z.1) (s₀, z.2)) (s₀, z.2) :=
    (((hG_sm z.1).contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz.2⟩)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : F => (s₀, y)) (ContinuousLinearMap.inr ℝ ℝ F) z.2 :=
    (hasFDerivAt_const s₀ z.2).prod (hasFDerivAt_id z.2)
  exact (h1.comp z.2 h2).fderiv

/-- Step 2: Contract `(γ s).path` to `m.stage.path` at a uniform admissible weight `0 < δ' ≤ δ₀`
and cutoff `R' = max R m.R`, preserving `(γ s).map` at every `s` and fixing `m.stage.path`
wherever `(γ s).path = m.stage.path`. -/
theorem contractPath_homotopy {p q : FloerEnd T} {k : ℕ} {δ δ₀ : ℝ} {R : ℕ}
    (m : FloerModelledDatum T p q k δ)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δ)
    (γ : unitInterval → FloerStage T p q k δ₀ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ₀ R) inferInstance
      (FloerStage.standard T p q k δ₀ R) γ) :
    ∃ (δ' : ℝ) (_ : 0 < δ') (_ : δ' ≤ δ₀) (R' : ℕ) (_ : R ≤ R') (_ : m.R ≤ R')
      (Γ : unitInterval × unitInterval → FloerStage T p q k δ' R'),
      @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ' R') inferInstance
        (FloerStage.standard T p q k δ' R') Γ ∧
      (∀ s : unitInterval, (Γ (0, s)).path = (γ s).path ∧ (Γ (0, s)).map = (γ s).map) ∧
      (∀ s : unitInterval, (Γ (1, s)).path = m.stage.path ∧ (Γ (1, s)).map = (γ s).map) ∧
      (∀ r s : unitInterval, (γ s).path = m.stage.path →
        (Γ (r, s)).path = m.stage.path ∧ (Γ (r, s)).map = (γ s).map) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set R' : ℕ := max R m.R
  have hRR' : R ≤ R' := le_max_left R m.R
  have hmRR' : m.R ≤ R' := le_max_right R m.R
  let P : unitInterval × unitInterval → FloerCylinderPath T p q :=
    fun rs => interpPath2 (γ rs.2).path m.stage.path rs.1.1
  have hP_left : ∀ rs, ∀ s : ℝ, s ≤ -(R' : ℝ) → (P rs).H s = q.H ∧ (P rs).J s = (P rs).minus :=
    fun rs => interpPath2_left (γ rs.2).path m.stage.path
      (fun s hs => (γ rs.2).left s (hs.trans (neg_le_neg (Nat.cast_le.mpr hRR'))))
      (fun s hs => m.stage.left s (hs.trans (neg_le_neg (Nat.cast_le.mpr hmRR')))) rs.1.1
  have hP_right : ∀ rs, ∀ s : ℝ, (R' : ℝ) ≤ s → (P rs).H s = p.H ∧ (P rs).J s = (P rs).plus :=
    fun rs => interpPath2_right (γ rs.2).path m.stage.path
      (fun s hs => (γ rs.2).right s ((Nat.cast_le.mpr hRR').trans hs))
      (fun s hs => m.stage.right s ((Nat.cast_le.mpr hmRR').trans hs)) rs.1.1
  have hP_min_eq : ∀ rs, (P rs).minus = (P rs).J (-(R' : ℝ)) := fun rs => (hP_left rs _ le_rfl).2.symm
  have hP_pls_eq : ∀ rs, (P rs).plus = (P rs).J (R' : ℝ) := fun rs => (hP_right rs _ le_rfl).2.symm
  -- Joint `C^1` spatial continuity for `(P rs).minus` and `(P rs).plus`:
  have hmin_cont0 : ∀ x₀ : T.M, ContinuousOn
      (fun z : (unitInterval × unitInterval) × T.E =>
        acChartCLM2 (T := T) (fun _ : ℝ => (P z.1).minus) x₀ (0, z.2))
      (univ ×ˢ (extChartAt T.I x₀).target) := by
    intro x₀
    have h0 := continuousOn_iteratedFDeriv_interpPath2 γ hγ m.stage.path x₀ 0
    have hraw : ContinuousOn
        (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
          acChartCLM2 (T := T) (P z.1).J x₀ z.2)
        (univ ×ˢ (univ ×ˢ (extChartAt T.I x₀).target)) := by
      have heq : (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
          acChartCLM2 (T := T) (P z.1).J x₀ z.2) =
          (continuousMultilinearCurryFin0 ℝ (ℝ × T.E) (T.E →L[ℝ] T.E)) ∘
            (fun z => iteratedFDeriv ℝ 0 (acChartCLM2 (T := T) (P z.1).J x₀) z.2) := by
        funext z; simp [continuousMultilinearCurryFin0, iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × T.E) (T.E →L[ℝ] T.E)).continuous.comp_continuousOn h0
    refine (hraw.comp (continuousOn_fst.prod ((continuousOn_const (c := -(R' : ℝ))).prod continuousOn_snd))
      fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩).congr fun z _ => ?_
    simp only [acChartCLM2, Function.comp_apply, hP_min_eq]
  have hmin_cont1 : ∀ x₀ : T.M, ContinuousOn
      (fun z : (unitInterval × unitInterval) × T.E =>
        fderiv ℝ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => (P z.1).minus) x₀ (0, y)) z.2)
      (univ ×ˢ (extChartAt T.I x₀).target) := by
    intro x₀
    have h1 := fderiv_slice_snd_contOn (isOpen_extChartAt_target x₀) (-(R' : ℝ))
      (fun rs => acChartCLM2 (T := T) (P rs).J x₀)
      (fun rs => contDiffOn_acChartCLM2_of_path (P rs) x₀)
      (continuousOn_iteratedFDeriv_interpPath2 γ hγ m.stage.path x₀ 1)
    refine h1.congr fun z _ => ?_
    congr 1; funext y; simp only [acChartCLM2, hP_min_eq]
  have hpls_cont0 : ∀ x₀ : T.M, ContinuousOn
      (fun z : (unitInterval × unitInterval) × T.E =>
        acChartCLM2 (T := T) (fun _ : ℝ => (P z.1).plus) x₀ (0, z.2))
      (univ ×ˢ (extChartAt T.I x₀).target) := by
    intro x₀
    have h0 := continuousOn_iteratedFDeriv_interpPath2 γ hγ m.stage.path x₀ 0
    have hraw : ContinuousOn
        (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
          acChartCLM2 (T := T) (P z.1).J x₀ z.2)
        (univ ×ˢ (univ ×ˢ (extChartAt T.I x₀).target)) := by
      have heq : (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
          acChartCLM2 (T := T) (P z.1).J x₀ z.2) =
          (continuousMultilinearCurryFin0 ℝ (ℝ × T.E) (T.E →L[ℝ] T.E)) ∘
            (fun z => iteratedFDeriv ℝ 0 (acChartCLM2 (T := T) (P z.1).J x₀) z.2) := by
        funext z; simp [continuousMultilinearCurryFin0, iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × T.E) (T.E →L[ℝ] T.E)).continuous.comp_continuousOn h0
    refine (hraw.comp (continuousOn_fst.prod ((continuousOn_const (c := (R' : ℝ))).prod continuousOn_snd))
      fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩).congr fun z _ => ?_
    simp only [acChartCLM2, Function.comp_apply, hP_pls_eq]
  have hpls_cont1 : ∀ x₀ : T.M, ContinuousOn
      (fun z : (unitInterval × unitInterval) × T.E =>
        fderiv ℝ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => (P z.1).plus) x₀ (0, y)) z.2)
      (univ ×ˢ (extChartAt T.I x₀).target) := by
    intro x₀
    have h1 := fderiv_slice_snd_contOn (isOpen_extChartAt_target x₀) (R' : ℝ)
      (fun rs => acChartCLM2 (T := T) (P rs).J x₀)
      (fun rs => contDiffOn_acChartCLM2_of_path (P rs) x₀)
      (continuousOn_iteratedFDeriv_interpPath2 γ hγ m.stage.path x₀ 1)
    refine h1.congr fun z _ => ?_
    congr 1; funext y; simp only [acChartCLM2, hP_pls_eq]
  obtain ⟨δq, hδq_pos, _, hδq_av⟩ := exists_uniform_end_gap_compact q
    (fun rs : unitInterval × unitInterval => (P rs).minus)
    (fun rs => by dsimp only; rw [hP_min_eq rs]; exact (P rs).compatible (-(R' : ℝ)))
    (fun rs x₀ => contDiffOn_acChartCLM2_const_slice (P rs) (hP_min_eq rs).symm x₀)
    hmin_cont0 hmin_cont1
  obtain ⟨δp, hδp_pos, _, hδp_av⟩ := exists_uniform_end_gap_compact p
    (fun rs : unitInterval × unitInterval => (P rs).plus)
    (fun rs => by dsimp only; rw [hP_pls_eq rs]; exact (P rs).compatible (R' : ℝ))
    (fun rs x₀ => contDiffOn_acChartCLM2_const_slice (P rs) (hP_pls_eq rs).symm x₀)
    hpls_cont0 hpls_cont1
  set δ' : ℝ := min δ₀ (min δq δp)
  have hδ'_pos : 0 < δ' := lt_min hδ₀_pos (lt_min hδq_pos hδp_pos)
  have hδ'_le : δ' ≤ δ₀ := min_le_left _ _
  have hP_adm : ∀ rs, (P rs).admissible k δ' := fun rs =>
    ⟨m.stage.small.1, hδ'_pos, hδ'_le.trans_lt (hδ₀_le.trans_lt m.stage.small.2.2.1),
      fun n G u a hu hgr => ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (hδq_av rs n G u a hu hgr),
      fun n G u a hu hgr => ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (hδp_av rs n G u a hu hgr)⟩
  let Γ : unitInterval × unitInterval → FloerStage T p q k δ' R' := fun rs =>
    ⟨P rs, hP_adm rs, (γ rs.2).map, floerCylinderMap_weighted_of_le hδ'_le (γ rs.2).weighted,
      hP_left rs, hP_right rs⟩
  have hlow_loop : @Continuous unitInterval (FloerStage T p q k δ' R') inferInstance
      (FloerStage.standard T p q k δ' R') (fun s => shrinkEnlargeStage hδ'_pos hδ'_le hRR' (γ s)) :=
    continuous_shrinkEnlarge_loop hδ'_pos hδ'_le hRR' γ hγ
  have hΓ_cont : @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ' R')
      inferInstance (FloerStage.standard T p q k δ' R') Γ := by
    rw [FloerStage.standard, FloerStage.topology, continuous_induced_rng, continuous_generateFrom_iff]
    rintro _ hb
    cases hb with
    | h a x j K hKc hKv ε hε =>
      set U : Set ((ℝ × ℝ) × T.E) := univ ×ˢ (extChartAt T.I x).target
      have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x)
      have hKU : K ⊆ U := fun z hz => ⟨mem_univ _, hKv z hz⟩
      have h0c := continuousOn_iteratedFDeriv_hCoord_loop γ hγ x j
      have h1c : ContinuousOn (iteratedFDeriv ℝ j (m.stage.path.hCoord x)) U := fun y hy =>
        ((contDiffOn_hCoord' m.stage.path x).contDiffAt (hUo.mem_nhds hy)).iteratedFDeriv_right
          (m := 0) (i := j) (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤)) |>.continuousAt.continuousWithinAt
      have hχc : ContinuousOn (fun z : (unitInterval × unitInterval) × ((ℝ × ℝ) × T.E) =>
          Real.smoothTransition z.1.1.1) (univ ×ˢ U) :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).continuousOn
      have hHc : ContinuousOn (fun z : (unitInterval × unitInterval) × ((ℝ × ℝ) × T.E) =>
          iteratedFDeriv ℝ j ((P z.1).hCoord x) z.2) (univ ×ˢ U) := by
        have hlin : ContinuousOn (fun z : (unitInterval × unitInterval) × ((ℝ × ℝ) × T.E) =>
            (1 - Real.smoothTransition z.1.1.1) • iteratedFDeriv ℝ j ((γ z.1.2).path.hCoord x) z.2 +
            Real.smoothTransition z.1.1.1 • iteratedFDeriv ℝ j (m.stage.path.hCoord x) z.2)
            (univ ×ˢ U) :=
          ((continuousOn_const.sub hχc).smul
            (h0c.comp (f := fun z : (unitInterval × unitInterval) × ((ℝ × ℝ) × T.E) => (z.1.2, z.2))
              ((continuous_snd.comp continuous_fst).prod_mk continuous_snd).continuousOn
              fun _ hz => ⟨mem_univ _, hz.2⟩)).add
            (hχc.smul (h1c.comp continuousOn_snd fun _ hz => hz.2))
        refine hlin.congr fun z hz => ?_
        have hfun : (P z.1).hCoord x = fun y =>
            (1 - Real.smoothTransition z.1.1.1) • (γ z.1.2).path.hCoord x y +
            Real.smoothTransition z.1.1.1 • m.stage.path.hCoord x y := by
          funext y; rfl
        rw [hfun, iteratedFDeriv_add_of_contDiffOn hUo
          (contDiffOn_const.smul (contDiffOn_hCoord' (γ z.1.2).path x))
          (contDiffOn_const.smul (contDiffOn_hCoord' m.stage.path x)) j hz.2,
          iteratedFDeriv_const_smul_of_contDiffOn hUo (contDiffOn_hCoord' (γ z.1.2).path x) _ j hz.2,
          iteratedFDeriv_const_smul_of_contDiffOn hUo (contDiffOn_hCoord' m.stage.path x) _ j hz.2]
      have hGc : ContinuousOn (iteratedFDeriv ℝ j (a.hCoord x)) U := fun y hy =>
        ((contDiffOn_hCoord' a x).contDiffAt (hUo.mem_nhds hy)).iteratedFDeriv_right
          (m := 0) (i := j) (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤)) |>.continuousAt.continuousWithinAt
      exact isOpen_compact_norm_sub_lt hUo hKc hKU hHc hGc ε
    | j a x v j K hKc hKv ε hε =>
      set U : Set (ℝ × T.E) := univ ×ˢ (extChartAt T.I x).target
      have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x)
      have hKU : K ⊆ U := fun z hz => ⟨mem_univ _, hKv z hz⟩
      have hA := continuousOn_iteratedFDeriv_interpPath2 γ hγ m.stage.path x j
      let evV : (T.E →L[ℝ] T.E) →L[ℝ] T.E := ContinuousLinearMap.apply ℝ T.E v
      have hHc : ContinuousOn (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
          iteratedFDeriv ℝ j ((P z.1).jCoord x v) z.2) (univ ×ˢ U) := by
        have h1 := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => ℝ × T.E)
          (T.E →L[ℝ] T.E) T.E evV).continuous.comp_continuousOn hA
        refine h1.congr fun z hz => ?_
        have hsm : ContDiffAt ℝ j (acChartCLM2 (T := T) (P z.1).J x) z.2 :=
          ((contDiffOn_acChartCLM2_of_path (P z.1) x).contDiffAt (hUo.mem_nhds hz.2)).of_le
            (by exact_mod_cast le_top)
        have heq := evV.iteratedFDeriv_comp_left hsm (i := j) le_rfl
        have hfun : (evV ∘ acChartCLM2 (T := T) (P z.1).J x) = (P z.1).jCoord x v := by
          funext y; rfl
        rw [hfun] at heq
        exact heq
      have hGc : ContinuousOn (iteratedFDeriv ℝ j (a.jCoord x v)) U := fun y hy =>
        ((contDiffOn_jCoord' a x v).contDiffAt (hUo.mem_nhds hy)).iteratedFDeriv_right
          (m := 0) (i := j) (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤)) |>.continuousAt.continuousWithinAt
      exact isOpen_compact_norm_sub_lt hUo hKc hKU hHc hGc ε
    | core a ha x V ho hc h n e ε hε =>
      letI : TopologicalSpace (FloerPair T p q) :=
        TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ' (fun _ => Set.univ) 0 s}
      letI : TopologicalSpace (FloerStage T p q k δ' R') := FloerStage.standard T p q k δ' R'
      have hbas : FloerBasic (T := T) (p := p) (q := q) k δ' (fun _ => Set.univ) 0
          {z | z.2.inPatch x V ∧ ∀ i, chartSobolevENorm V k 2
            (fun y => z.2.coord x e y i - a.coord x e y i) < ENNReal.ofReal ε} :=
        FloerBasic.core a ha x V ho hc h n e ε hε
      have hopen : IsOpen ((fun s => shrinkEnlargeStage hδ'_pos hδ'_le hRR' (γ s)) ⁻¹'
          (FloerStage.view ⁻¹' {z | z.2.inPatch x V ∧ ∀ i, chartSobolevENorm V k 2
            (fun y => z.2.coord x e y i - a.coord x e y i) < ENNReal.ofReal ε})) :=
        (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 hlow_loop)
      exact hopen.preimage continuous_snd
    | tail a ha b A hA N hn h ε hε =>
      letI : TopologicalSpace (FloerPair T p q) :=
        TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ' (fun _ => Set.univ) 0 s}
      letI : TopologicalSpace (FloerStage T p q k δ' R') := FloerStage.standard T p q k δ' R'
      have hbas : FloerBasic (T := T) (p := p) (q := q) k δ' (fun _ => Set.univ) 0
          {z | z.2.inTube b A N ∧
            FloerTailBound k δ' N (fun y => z.2.logAt b A y - a.logAt b A y) (ENNReal.ofReal (ε ^ 2))} :=
        FloerBasic.tail a ha b A hA N hn h ε hε
      have hopen : IsOpen ((fun s => shrinkEnlargeStage hδ'_pos hδ'_le hRR' (γ s)) ⁻¹'
          (FloerStage.view ⁻¹' {z | z.2.inTube b A N ∧
            FloerTailBound k δ' N (fun y => z.2.logAt b A y - a.logAt b A y) (ENNReal.ofReal (ε ^ 2))})) :=
        (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 hlow_loop)
      exact hopen.preimage continuous_snd
  refine ⟨δ', hδ'_pos, hδ'_le, R', hRR', hmRR', Γ, hΓ_cont, fun s => ?_, fun s => ?_, fun r s hs => ?_⟩
  · exact ⟨interpPath2_zero _ _, rfl⟩
  · exact ⟨interpPath2_one _ _, rfl⟩
  · exact ⟨by change interpPath2 (γ s).path m.stage.path r.1 = m.stage.path; rw [hs, interpPath2_self], rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
