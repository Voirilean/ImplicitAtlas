import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Endpoint
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc
variable {L : ℝ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
      (fun s => (t₃.path s).1))

variable (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)
    {P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s}
    {G : unitInterval → ((Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W)}


theorem detected_bijection (s : unitInterval)
    (hP : IsNarrow g F₃ L P)
    (hG : ∀ a, stabilized t₃ H.L₃ s (G s a) = 0) (ho : OrthogonalAt g U₁ U₂ F₃ H P G s)
    (hdet : DetectedAt g U₁ U₂ s L)
    (hd : d₀.IsPregluing g.A L) (hw : F₃.weight s = g.F₁.weight s)
    (hm : (F₃.stage s).map = d₀.glued.stage.map)
    (hp : ∀ y : ℝ, 0 ≤ y →
      (F₃.stage s).path.H y = (g.F₁.stage s).path.H (y - L) ∧
      (F₃.stage s).path.J y = (g.F₁.stage s).path.J (y - L))
    (hq : ∀ y : ℝ, y ≤ 0 →
      (F₃.stage s).path.H y = (g.F₂.stage s).path.H (y + L) ∧
      (F₃.stage s).path.J y = (g.F₂.stage s).path.J (y + L))
    (he : Module.finrank ℝ (stabilizedKernel (g.t₁.path s).1 U₁.L.toLinearMap ×
       stabilizedKernel (g.t₂.path s).1 U₂.L.toLinearMap) =
       Module.finrank ℝ (stabilizedKernel (t₃.path s).1 (H.L₃ s).toLinearMap)) :
    Function.Bijective (fun z :
      stabilizedKernel (g.t₁.path s).1 U₁.L.toLinearMap ×
      stabilizedKernel (g.t₂.path s).1 U₂.L.toLinearMap =>
      (⟨G s (z.1.1,z.2.1),hG _⟩ :
        stabilizedKernel (t₃.path s).1 (H.L₃ s).toLinearMap)) := by
  let f : (stabilizedKernel (g.t₁.path s).1 U₁.L.toLinearMap ×
      stabilizedKernel (g.t₂.path s).1 U₂.L.toLinearMap) →ₗ[ℝ]
       stabilizedKernel (t₃.path s).1 (H.L₃ s).toLinearMap :=
    { toFun := fun z => ⟨G s (z.1.1,z.2.1),hG _⟩
      map_add' := fun z z' => Subtype.ext (map_add (G s) (z.1.1,z.2.1) (z'.1.1,z'.2.1))
      map_smul' := fun r z => Subtype.ext (_root_.map_smul (G s) r (z.1.1,z.2.1)) }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,z⟩ h
    by_contra hn
    obtain ⟨ξ,hξ⟩ := (g.F₁.src s).isRealization.exists_rep (g.F₁.Φ s x.1.2)
    obtain ⟨ζ,hζ⟩ := (g.F₂.src s).isRealization.exists_rep (g.F₂.Φ s z.1.2)
    obtain ⟨u,hu,hd'⟩ := hdet F₃ hd hw hm hp hq H x z ξ ζ hξ hζ
    obtain ⟨b,v,hv,hpos⟩ := hd' hn
    have hz : G s (x.1,z.1) = 0 := congrArg Subtype.val h
    have hx := ho x.1 z.1 x.2 z.2 (b,v) hv
    rw [hz,sub_zero,actualForm_eq,rawGlue_eq] at hx
    have heq := (F₃.src s).rel_injective (hP s _ _ _ _ hξ hζ) hu
    simp only [ContinuousLinearEquiv.apply_symm_apply,heq] at hx
    exact hpos.ne' hx
  haveI := stabilized_finite (g.t₁.path s).1 U₁.L.toLinearMap (g.t₁.path s).2
  haveI := stabilized_finite (g.t₂.path s).1 U₂.L.toLinearMap (g.t₂.path s).2
  haveI := stabilized_finite (t₃.path s).1 (H.L₃ s).toLinearMap (t₃.path s).2
  exact (show Function.Bijective f from
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj⟩)

open scoped ContDiff

/-- Pathwise projected pregluing for all sufficiently long necks.
The bound is chosen after both input stabilizations, uniformly for every
admissible glued stabilization and for the full prescribed transport. -/
theorem proved : FloerPathDeformKersStep := by
  intro hpre _ T p q r k δ m₁ m₁' m₂ m₂' _ _ _ _ hs hs' h₁ h₂ g U₁ U₂
  obtain ⟨N,hN,hdet⟩ := uniform_detection g U₁ U₂ hpre hs hs' h₁ h₂
  obtain ⟨S,hS⟩ := h₁
  obtain ⟨S',hS'⟩ := h₂
  obtain ⟨R,hR⟩ := exists_nat_gt (max S S')
  have hsm : IsSmoothEndConstantAt m₁ R :=
    ⟨hs,fun y hy => hS _ ((le_max_left _ _).trans (hR.le.trans hy))⟩
  have hsm' : IsSmoothEndConstantAt m₂ R :=
    ⟨hs',fun y hy => hS' _ ((le_max_right _ _).trans (hR.le.trans hy))⟩
  refine ⟨max N ((R:ℝ)+2+4),hN.trans (le_max_left _ _),?_⟩
  intro L hL
  have hl := (le_max_right _ _).trans hL
  have hdetect := hdet L ((le_max_left _ _).trans hL)
  generalize g.gluedData L _ = data
  rcases data with ⟨d₀,d₁,t₃,F₃,hd₀,_,hd₁,_,hw,hm,hp,hq⟩
  intro S₀ κ₀ S₁ κ₁ hS₀ hκ₀ hS₁ hκ₁ H
  obtain ⟨P,hP⟩ := exists_narrow g F₃ R hsm hsm' hl hd₀ hw hm
  obtain ⟨G,hG,hGk,ho,hX,hZ,hV⟩ :=
    family_continuous g U₁ U₂ F₃ H hpre R hsm hsm' hl hd₀ hm hP
  let hx₀ := hS₀.1.trans U₁.hn₀
  let hz₀ := hS₀.2.1.trans U₂.hn₀
  let hx₁ := hS₁.1.trans U₁.hn₁
  let hz₁ := hS₁.2.1.trans U₂.hn₁
  have b₁₀ := match_aux hS₀.1 U₁.hn₀ hS₀.2.2.1 U₁.hL₀
  have b₂₀ := match_aux hS₀.2.1 U₂.hn₀ hS₀.2.2.2.1 U₂.hL₀
  have b₁₁ := match_aux hS₁.1 U₁.hn₁ hS₁.2.2.1 U₁.hL₁
  have b₂₁ := match_aux hS₁.2.1 U₂.hn₁ hS₁.2.2.2.1 U₂.hL₁
  refine ⟨⟨U₁.n,U₂.n,hx₀,hz₀,hx₁,hz₁,fun _ => U₁.L,fun _ => U₂.L,H.L₃,
    continuous_const,continuous_const,H.continuous_L₃,U₁.surj,U₂.surj,H.surj₃,
    b₁₀,b₂₀,H.match_zero S₀ hS₀,b₁₁,b₂₁,H.match_one S₁ hS₁,
    G,hG,fun s x z => hGk s (x.1,z.1),?_,?_,?_⟩⟩
  · intro s
    apply detected_bijection g U₁ U₂ F₃ H s hP (hGk s) (ho s) (hdetect s)
      hd₀ (hw s) (hm s) (hp s) (hq s)
    let X := entryEquiv m₁ S₀.L₁ g.t₁.entry g.t₁.exit (g.t₁.path 0).1 U₁.L hx₀
      (congrArg Subtype.val g.t₁.path.source) b₁₀
    let Z := entryEquiv m₂ S₀.L₂ g.t₂.entry g.t₂.exit (g.t₂.path 0).1 U₂.L hz₀
      (congrArg Subtype.val g.t₂.path.source) b₂₀
    let V := entryEquiv d₀.glued S₀.L₃ t₃.entry t₃.exit (t₃.path 0).1 (H.L₃ 0)
      (congrArg₂ (· + ·) hx₀ hz₀) (congrArg Subtype.val t₃.path.source) (H.match_zero S₀ hS₀)
    have rank := (((X.prod Z).symm.trans κ₀).trans V).finrank_eq
    haveI := stabilized_finite (g.t₁.path s).1 U₁.L.toLinearMap (g.t₁.path s).2
    haveI := stabilized_finite (g.t₂.path s).1 U₂.L.toLinearMap (g.t₂.path s).2
    haveI := stabilized_finite (g.t₁.path 0).1 U₁.L.toLinearMap (g.t₁.path 0).2
    haveI := stabilized_finite (g.t₂.path 0).1 U₂.L.toLinearMap (g.t₂.path 0).2
    rw [Module.finrank_prod] at rank ⊢
    exact (congrArg₂ (· + ·) (hX s) (hZ s)).trans (rank.trans (hV s).symm)
  · exact endpoint_identification g U₁ U₂ F₃ H 0 hP (hGk 0) (ho 0) hd₀ hκ₀ hx₀ hz₀
      (hS₀.2.2.2.2.trans (stdAuxInnerProduct_heq (congrArg₂ (· + ·) U₁.hn₀ U₂.hn₀)))
      g.t₁.entry g.t₂.entry t₃.entry g.t₁.exit g.t₂.exit t₃.exit
      (congrArg Subtype.val g.t₁.path.source) (congrArg Subtype.val g.t₂.path.source)
      (congrArg Subtype.val t₃.path.source) b₁₀ b₂₀ (H.match_zero S₀ hS₀)
      g.F₁.entry_rep g.F₂.entry_rep F₃.entry_rep F₃.map_zero F₃.path_zero
  · exact endpoint_identification g U₁ U₂ F₃ H 1 hP (hGk 1) (ho 1) hd₁ hκ₁ hx₁ hz₁
      (hS₁.2.2.2.2.trans (stdAuxInnerProduct_heq (congrArg₂ (· + ·) U₁.hn₁ U₂.hn₁)))
      g.t₁.entry' g.t₂.entry' t₃.entry' g.t₁.exit' g.t₂.exit' t₃.exit'
      (congrArg Subtype.val g.t₁.path.target) (congrArg Subtype.val g.t₂.path.target)
      (congrArg Subtype.val t₃.path.target) b₁₁ b₂₁ (H.match_one S₁ hS₁)
      g.F₁.entry_rep' g.F₂.entry_rep' F₃.entry_rep' F₃.map_one F₃.path_one

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
