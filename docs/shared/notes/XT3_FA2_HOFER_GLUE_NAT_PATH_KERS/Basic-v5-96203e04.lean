import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Continuity


/-! ## Family -/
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

theorem narrow_clm_eq {r : FloerEnd T} {d d' : ℝ}
    (D : FloerModelledDatum T p q k δ) (Z : FloerModelledDatum T q r k d)
    (G : FloerModelledDatum T p r k d') (hd : d' = δ) (hd' : d' = d)
    (R : ℕ) (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt Z R)
    (c L : ℝ) (hc : 2 ≤ c) (hL : 0 ≤ L)
    (hm : ShiftMap D.stage.map G.stage.map true c L)
    (hm' : ShiftMap Z.stage.map G.stage.map false c L) :
    ∃ P : D.W × Z.W →L[ℝ] G.W,
      ∀ (u : D.W) (w : Z.W) (ξ ζ : PlaneCoord → T.E), D.src.rel u ξ → Z.src.rel w ζ →
        G.src.rel (P (u,w)) (narrow true L ξ + narrow false L ζ) := by
  subst δ d
  exact narrow_clm D Z G R hs hs' c L hc hL hm hm'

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

def IsNarrow (L : ℝ) (P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s) : Prop :=
  ∀ s u w (ξ ζ : PlaneCoord → T.E), (g.F₁.src s).rel u ξ → (g.F₂.src s).rel w ζ →
    (F₃.src s).rel (P s (u,w)) (narrow true L ξ + narrow false L ζ)

theorem exists_narrow (R : ℕ) (hs : IsSmoothEndConstantAt m₁ R)
    (hs' : IsSmoothEndConstantAt m₂ R) (hl : (R:ℝ) + 2 + 4 ≤ L)
    (hd : d₀.IsPregluing g.A L) (hwt : ∀ s, F₃.weight s = g.F₁.weight s)
    (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map) :
    ∃ P, IsNarrow g F₃ L P := by
  obtain ⟨h₁,h₂⟩ := map_agree g.A le_rfl hl hs hs' (splice_pregluing hd)
  have hp (s : unitInterval) := narrow_clm_eq (datum g.t₁ g.F₁ s) (datum g.t₂ g.F₂ s)
    (datum t₃ F₃ s) (hwt s) ((hwt s).trans (g.weight_eq s)) R
    (by
      unfold IsSmoothEndConstantAt
      simp only [datum,g.map₁_const];exact hs)
    (by
      unfold IsSmoothEndConstantAt
      simp only [datum,g.map₂_const];exact hs')
    2 L le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) R])
    (by change ShiftMap (g.F₁.stage s).map (F₃.stage s).map true 2 L
        rw [g.map₁_const,hm];exact h₁)
    (by change ShiftMap (g.F₂.stage s).map (F₃.stage s).map false 2 L
        rw [g.map₂_const,hm];exact h₂)
  choose P hP using hp
  exact ⟨P,hP⟩

theorem actual_cross_cont (hpre : FloerGluingPreglue)
    (R : ℕ) (hs : IsSmoothEndConstantAt m₁ R)
    (hs' : IsSmoothEndConstantAt m₂ R) (hl : (R:ℝ) + 2 + 4 ≤ L)
    (hd : d₀.IsPregluing g.A L) (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map)
    {P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s} (hP : IsNarrow g F₃ L P)
    (x : unitInterval → g.t₁.W) (z : unitInterval → g.t₂.W) (w : unitInterval → t₃.W)
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w)
    (hbx : HasBand g.F₁ x) (hbz : HasBand g.F₂ z) (hbw : HasBand F₃ w) :
    Continuous (fun s => l2InnerVal (datum t₃ F₃ s)
      (P s (g.F₁.Φ s (x s),g.F₂.Φ s (z s))) (F₃.Φ s (w s))) := by
  rw [continuous_iff_continuousAt]
  intro a
  let d := min (min g.F₁.minWeight g.F₂.minWeight) F₃.minWeight
  have hd' : 0 < d := lt_min (lt_min g.F₁.minWeight_pos g.F₂.minWeight_pos) F₃.minWeight_pos
  have hdc : d ≤ min g.F₁.minWeight g.F₂.minWeight := min_le_left _ _
  obtain ⟨D,u,hu,_,hu',huc⟩ := trace_cont hpre
    (fun s => (g.map₁_const s).trans (g.map₁_const 0).symm) x hx hbx hd'
    (hdc.trans (min_le_left _ _)) a
  obtain ⟨Z,v,hv,_,hv',hvc⟩ := trace_cont hpre
    (fun s => (g.map₂_const s).trans (g.map₂_const 0).symm) z hz hbz hd'
    (hdc.trans (min_le_right _ _)) a
  obtain ⟨G,r,hr,hp,hr',hrc⟩ := trace_cont hpre
    (fun s => (hm s).trans (hm 0).symm) w hw hbw hd' (min_le_right _ _) a
  have hu₀ := hu.trans (g.map₁_const 0)
  have hv₀ := hv.trans (g.map₂_const 0)
  have hr₀ := hr.trans (hm 0)
  obtain ⟨h₁,h₂⟩ := map_agree g.A le_rfl hl hs hs' (splice_pregluing hd)
  obtain ⟨B,hB⟩ := narrow_clm D Z G R
    (by unfold IsSmoothEndConstantAt;rw [hu₀];exact hs)
    (by unfold IsSmoothEndConstantAt;rw [hv₀];exact hs')
    2 L le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) R])
    (by rw [hu₀,hr₀];exact h₁) (by rw [hv₀,hr₀];exact h₂)
  exact pairing_cont_at G a (fun s => hr₀.trans (hm s).symm) hp (fun s => B (u s,v s)) r
    _ _ (B.continuous.continuousAt.comp (huc.prod hvc)) hrc
    (fun s => ⟨_,hB _ _ _ _ (hu' s) (hv' s),hP s _ _ _ _ (physical_rel _ _) (physical_rel _ _)⟩)
    (fun s => ⟨_,hr' s,physical_rel _ _⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Gram -/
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

/-- Continuous projection along a moving kernel. The form need only be
continuous on continuous kernel sections. The vector to be projected
need not depend continuously in ambient space. Adapted from the local
Gram computation in Local.OrthoFamily. -/
theorem projection_section
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : unitInterval → E →L[ℝ] Y) (hA_cont : Continuous A)
    (hfin : ∀ τ, FiniteDimensional ℝ (operatorKernel (A τ)))
    (hsplit : ∀ τ : unitInterval, ∃ Q : Y →L[ℝ] E, SplitBy (A τ) Q)
    (inn : unitInterval → E →L[ℝ] E →L[ℝ] ℝ)
    (hinn_symm : ∀ τ u v, inn τ u v = inn τ v u)
    (hinn_pos : ∀ τ u, inn τ u u = 0 ↔ u = 0)
    (Q : unitInterval → E →L[ℝ] E) (hQ : Continuous Q)
    (hQker : ∀ s u, A s (Q s u) = 0)
    (hQid : ∀ s u, A s u = 0 → Q s u = u)
    (P : unitInterval → E →L[ℝ] E)
    (hP_mem : ∀ s u, A s (P s u) = 0)
    (hP_ortho : ∀ s u v, A s v = 0 → inn s (u - P s u) v = 0)
    (hinner : ∀ u v : unitInterval → E, Continuous u → Continuous v →
      (∀ s, A s (u s) = 0) → (∀ s, A s (v s) = 0) →
      Continuous fun s => inn s (u s) (v s))
    (g : unitInterval → E)
    (hg : ∀ v : unitInterval → E, Continuous v → (∀ s, A s (v s) = 0) →
      Continuous fun s => inn s (g s) (v s)) :
    Continuous fun s => P s (g s) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ => ?_
  have hc : ContinuousAt (fun s => P s (g s)) τ₀ := by
    obtain ⟨Q₀, hQ₀⟩ := hsplit τ₀
    haveI : FiniteDimensional ℝ (operatorKernel (A τ₀)) := hfin τ₀
    haveI : Module.Free ℝ (operatorKernel (A τ₀)) := Module.Free.of_divisionRing ℝ _
    have hcan₀ : CanCorrect (A τ₀) Q₀ := hQ₀.canCorrect
    let U : Set unitInterval := {τ : unitInterval | CanCorrect (A τ) Q₀}
    have hU_open : IsOpen U :=
      (isOpen_canCorrect (W := E) (Y := Y)).preimage (hA_cont.prod_mk continuous_const)
    have hτ₀U : τ₀ ∈ U := hcan₀
    let d : ℕ := Module.finrank ℝ (operatorKernel (A τ₀))
    let b₀ : Basis (Fin d) ℝ (operatorKernel (A τ₀)) := Module.finBasis ℝ (operatorKernel (A τ₀))
    let v : Fin d → unitInterval → E := fun i τ => project (A τ) (correct (A τ) Q₀) (b₀ i).val
    have hv_cont : ∀ i : Fin d, ContinuousOn (v i) U := fun i =>
      ((continuousOn_project (W := E) (Y := Y)).comp
        (hA_cont.prod_mk continuous_const).continuousOn (fun _ hτ => hτ)).clm_apply continuousOn_const
    let G : unitInterval → Matrix (Fin d) (Fin d) ℝ := fun τ =>
      Matrix.of fun i j => inn τ (v i τ) (v j τ)
    have hv_ker : ∀ τ ∈ U, ∀ i : Fin d, A τ (v i τ) = 0 := fun τ hτ i =>
      hτ.split.project_mem (b₀ i).val

    have extend (a : unitInterval) (ha : a ∈ U) (i : Fin d) :
        ∃ u : unitInterval → E, Continuous u ∧ (∀ s, A s (u s) = 0) ∧ u =ᶠ[𝓝 a] v i := by
      obtain ⟨γ,hγ,_,_,hγU,ρ,hρ,hid⟩ := localize a (hU_open.mem_nhds ha)
      have hvc := (hv_cont i).comp_continuous hγ hγU
      refine ⟨fun s => Q s (v i (γ (ρ s))),hQ.clm_apply (hvc.comp hρ),
        fun s => hQker _ _,?_⟩
      filter_upwards [hid,hU_open.mem_nhds ha] with s hs hsu
      rw [hs,hQid s _ (hv_ker s hsu i)]
    have hG_entry_cont : ∀ i j : Fin d, ContinuousOn (fun τ => G τ i j) U := by
      intro i j a ha
      obtain ⟨u,huc,hu,hue⟩ := extend a ha i
      obtain ⟨w,hwc,hw,hwe⟩ := extend a ha j
      refine ContinuousAt.continuousWithinAt ((hinner u w huc hwc hu hw).continuousAt.congr ?_)
      filter_upwards [hue,hwe] with s hs ht
      simp only [G,Matrix.of_apply,hs,ht]
    have hcross : ∀ j : Fin d, ContinuousOn (fun τ => inn τ (g τ) (v j τ)) U := by
      intro j a ha
      obtain ⟨w,hwc,hw,hwe⟩ := extend a ha j
      refine ContinuousAt.continuousWithinAt ((hg w hwc hw).continuousAt.congr ?_)
      filter_upwards [hwe] with s hs
      rw [hs]
    have hv_basis : ∀ τ (hτ : τ ∈ U),
        LinearIndependent ℝ (fun i => v i τ) ∧
        ∀ z : E, A τ z = 0 → ∃ c : Fin d → ℝ, z = ∑ i, c i • v i τ := fun τ hτ => by
      let e : operatorKernel (A τ₀) ≃ₗ[ℝ] operatorKernel (A τ) := kernelChange hcan₀ hτ
      let hbτ : Basis (Fin d) ℝ (operatorKernel (A τ)) := b₀.map e
      have hv_eq : ∀ i, (hbτ i).val = v i τ := fun i => rfl
      refine ⟨?_, fun z hz => ?_⟩
      · have hli := LinearIndependent.map' hbτ.linearIndependent (Submodule.subtype _)
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        have hfun : ((Submodule.subtype (LinearMap.ker (A τ).toLinearMap)) ∘ hbτ) = fun i => v i τ :=
          funext hv_eq
        rwa [hfun] at hli
      · let z' : operatorKernel (A τ) := ⟨z, hz⟩
        refine ⟨fun i => hbτ.repr z' i, ?_⟩
        have hval := congrArg Subtype.val (hbτ.sum_repr z')
        simp only [Submodule.coe_sum, SetLike.val_smul, hv_eq] at hval
        exact hval.symm
    have hG_det_ne : ∀ τ ∈ U, (G τ).det ≠ 0 := fun τ hτ hdet => by
      obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let u : E := ∑ j : Fin d, c j • v j τ
      have hu_zero : inn τ u u = 0 := by
        have h1 : ∀ i : Fin d, inn τ (v i τ) u = 0 := fun i => by
          simp only [u, map_sum, _root_.map_smul, smul_eq_mul]
          have hi := congrFun hc_zero i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply] at hi
          calc ∑ j : Fin d, c j * inn τ (v i τ) (v j τ)
              = ∑ j : Fin d, inn τ (v i τ) (v j τ) * c j :=
                Finset.sum_congr rfl fun j _ => mul_comm _ _
            _ = 0 := hi
        have h2 : inn τ u u = ∑ i : Fin d, c i * inn τ (v i τ) u := by
          change inn τ (∑ i : Fin d, c i • v i τ) u = _
          simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [h2]; exact Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
      have hu : ∑ j : Fin d, c j • v j τ = 0 := (hinn_pos τ u).mp hu_zero
      exact hc_ne (funext (Fintype.linearIndependent_iff.mp (hv_basis τ hτ).1 c hu))
    have hG_inv_entry_cont : ∀ i j : Fin d, ContinuousOn (fun τ => (G τ)⁻¹ i j) U := fun i j => by
      have hdet_cont : ContinuousOn (fun τ => (G τ).det) U := by
        have hdet_eq : (fun τ => (G τ).det) = fun τ =>
            ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℝ) * ∏ a : Fin d, G τ (π a) a := by
          funext τ; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ => by rw [Units.smul_def, zsmul_eq_mul]
        rw [hdet_eq]
        exact continuousOn_finset_sum _ fun π _ =>
          continuousOn_const.mul (continuousOn_finset_prod _ fun a _ => hG_entry_cont (π a) a)
      have hadj_cont : ContinuousOn (fun τ => (G τ).adjugate i j) U := by
        have hadj_eq : (fun τ => (G τ).adjugate i j) = fun τ =>
            ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℝ) *
              ∏ b : Fin d, if π b = j then (if b = i then 1 else 0) else G τ (π b) b := by
          funext τ; rw [Matrix.adjugate_apply, Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]; congr 1
          refine Finset.prod_congr rfl fun b _ => ?_
          by_cases hbj : π b = j
          · simp only [hbj, ↓reduceIte, Matrix.updateRow_self, Pi.single_apply]
          · simp only [hbj, ↓reduceIte, Matrix.updateRow_ne hbj]
        rw [hadj_eq]
        refine continuousOn_finset_sum _ fun π _ =>
          continuousOn_const.mul (continuousOn_finset_prod _ fun b _ => ?_)
        by_cases hbj : π b = j
        · simp only [hbj, ↓reduceIte]; exact continuousOn_const
        · simp only [hbj, ↓reduceIte]; exact hG_entry_cont (π b) b
      refine ((hdet_cont.inv₀ hG_det_ne).mul hadj_cont).congr fun τ _ => ?_
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

    let Ψloc : unitInterval → E := fun τ =>
      ∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ (g τ) (v j τ)) • v i τ
    have hΨloc_cont : ContinuousOn Ψloc U :=
      continuousOn_finset_sum _ fun i _ =>
        (continuousOn_finset_sum _ fun j _ =>
          (hG_inv_entry_cont i j).mul (hcross j)).smul (hv_cont i)
    have heq : ∀ τ ∈ U, P τ (g τ) = Ψloc τ := fun τ hτ => by
      have hdet : IsUnit (G τ).det := isUnit_iff_ne_zero.mpr (hG_det_ne τ hτ)
      let w := g τ
      let q := Ψloc τ
      have hq_eq : q = ∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ w (v j τ)) • v i τ := rfl
      have hq_mem : A τ q = 0 := by
        rw [hq_eq, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [_root_.map_smul, hv_ker τ hτ i, smul_zero]
      have hq_ortho : ∀ z : E, A τ z = 0 → inn τ (w - q) z = 0 := by
        have hq_basis : ∀ l : Fin d, inn τ (w - q) (v l τ) = 0 := fun l => by
          rw [map_sub, ContinuousLinearMap.sub_apply]
          have hql : inn τ q (v l τ) = inn τ w (v l τ) := by
            rw [hq_eq]
            simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
              ContinuousLinearMap.smul_apply, smul_eq_mul]
            have hswap :
                (∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ w (v j τ)) * inn τ (v i τ) (v l τ)) =
                ∑ j : Fin d, (∑ i : Fin d, inn τ (v l τ) (v i τ) * (G τ)⁻¹ i j) * inn τ w (v j τ) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hinn_symm τ (v l τ) (v i τ)]; ring
            rw [hswap]
            have hmul : ∀ j : Fin d, (∑ i : Fin d, inn τ (v l τ) (v i τ) * (G τ)⁻¹ i j) =
                if l = j then 1 else 0 := fun j => by
              have hGinv : (G τ * (G τ)⁻¹) l j = (1 : Matrix (Fin d) (Fin d) ℝ) l j := by
                rw [Matrix.mul_nonsing_inv (G τ) hdet]
              simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.one_apply] using hGinv
            simp only [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hql, sub_self]
        intro z hz
        obtain ⟨c, rfl⟩ := (hv_basis τ hτ).2 z hz
        simp only [map_sum, _root_.map_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun l _ => by rw [hq_basis l, mul_zero]
      have hdiff_ker : A τ (P τ w - q) = 0 := by rw [map_sub, hP_mem τ w, hq_mem, sub_self]
      have hdiff_zero : inn τ (P τ w - q) (P τ w - q) = 0 := by
        have hsub : (w - q) - (w - P τ w) = P τ w - q := by abel
        calc inn τ (P τ w - q) (P τ w - q)
            = inn τ ((w - q) - (w - P τ w)) (P τ w - q) := by rw [hsub]
          _ = inn τ (w - q) (P τ w - q) - inn τ (w - P τ w) (P τ w - q) := by
              rw [map_sub (inn τ), ContinuousLinearMap.sub_apply]
          _ = 0 := by rw [hq_ortho _ hdiff_ker, hP_ortho τ w _ hdiff_ker, sub_self]
      exact sub_eq_zero.mp ((hinn_pos τ (P τ w - q)).mp hdiff_zero)

    refine (hΨloc_cont.continuousAt (hU_open.mem_nhds hτ₀U)).congr ?_
    filter_upwards [hU_open.mem_nhds hτ₀U] with τ hτ
    exact (heq τ hτ).symm
  exact hc

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Projection -/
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
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

private def pr_t2 (α : Type*) [MetricSpace α] : T2Space α := inferInstance

def auxForm (e : ℕ) : Aux e →L[ℝ] Aux e →L[ℝ] ℝ :=
  letI : T2Space (Aux e) := pr_t2 _
  let I := ImplicitAtlas.Full.EL.stdAuxInnerProduct e
  LinearMap.toContinuousLinearMap
    { toFun := fun a => LinearMap.toContinuousLinearMap (I.inner a)
      map_add' := fun a b => by ext c; simp [map_add]
      map_smul' := fun r a => by ext c; simp [_root_.map_smul] }

def actualForm (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (e : ℕ) (s : unitInterval) :
    (Aux e × t.W) →L[ℝ] (Aux e × t.W) →L[ℝ] ℝ :=
  let f := ContinuousLinearMap.fst ℝ (Aux e) t.W
  let j := (F.Φ s).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Aux e) t.W)
  let D := datum t F s
  let B := Classical.choose (bounded_form D)
  let cf := (ContinuousLinearMap.compL ℝ (Aux e × t.W) (Aux e) ℝ).flip f
  let cj := (ContinuousLinearMap.compL ℝ (Aux e × t.W) D.W ℝ).flip j
  cf.comp ((auxForm e).comp f) + cj.comp (B.comp j)

variable (F) (e : ℕ)

theorem actualForm_eq (s : unitInterval) (u v : Aux e × t.W) :
    actualForm F e s u v = (ImplicitAtlas.Full.EL.stdAuxInnerProduct e).inner u.1 v.1 +
      l2InnerVal (datum t F s) (F.Φ s u.2) (F.Φ s v.2) :=
  congrArg (fun r => (ImplicitAtlas.Full.EL.stdAuxInnerProduct e).inner u.1 v.1 + r)
    (Classical.choose_spec (bounded_form (datum t F s)) (F.Φ s u.2) (F.Φ s v.2))

theorem actualForm_symm (s : unitInterval) (u v : Aux e × t.W) :
    actualForm F e s u v = actualForm F e s v u := by
  rw [actualForm_eq,actualForm_eq,(ImplicitAtlas.Full.EL.stdAuxInnerProduct e).symm]
  exact congrArg (_ + ·) (l2Inner_symm (datum t F s)
    ⟨F.Φ s u.2,Submodule.mem_top⟩ ⟨F.Φ s v.2,Submodule.mem_top⟩)

theorem actualForm_nonneg (s : unitInterval) (u : Aux e × t.W) :
    0 ≤ actualForm F e s u u := by
  rw [actualForm_eq]
  exact add_nonneg ((ImplicitAtlas.Full.EL.stdAuxInnerProduct e).nonneg _)
    (energy_nonneg (datum t F s) _)

theorem actualForm_pos (s : unitInterval) (u : Aux e × t.W) :
    actualForm F e s u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [actualForm_eq] at h
    obtain ⟨ha,hv⟩ := (add_eq_zero_iff_of_nonneg
      ((ImplicitAtlas.Full.EL.stdAuxInnerProduct e).nonneg u.1)
      (energy_nonneg (datum t F s) (F.Φ s u.2))).mp h
    exact Prod.ext (((ImplicitAtlas.Full.EL.stdAuxInnerProduct e).pos u.1).mp ha)
      ((F.Φ s).injective (((energy_zero_iff _ _).mp hv).trans (map_zero _).symm))
  · rintro rfl; simp

def stabilized (t : FloerTransport m n) {e : ℕ} (L : unitInterval → Aux e →L[ℝ] t.Y)
    (s : unitInterval) : Aux e × t.W →L[ℝ] t.Y :=
  (L s).comp (ContinuousLinearMap.fst ℝ _ _) + (t.path s).1.comp (ContinuousLinearMap.snd ℝ _ _)

variable {e} (L : unitInterval → Aux e →L[ℝ] t.Y)

theorem stabilized_cont (hL : Continuous L) : Continuous (stabilized t L) := by
  have h : Continuous (fun s => (t.path s).1) := continuous_subtype_val.comp t.path.continuous
  exact (hL.clm_comp continuous_const).add (h.clm_comp continuous_const)

theorem stabilized_fd (s) : FiniteDimensional ℝ (operatorKernel (stabilized t L s)) :=
  stabilized_finite (t.path s).1 (L s).toLinearMap (t.path s).2

include F in
theorem continuous_projection (hL : Continuous L)
    (hs : ∀ s, Function.Surjective (stabilizedValue (t.path s).1 (L s).toLinearMap)) :
    ∃ Q : unitInterval → Aux e × t.W →L[ℝ] Aux e × t.W,
      Continuous Q ∧ (∀ s u, stabilized t L s (Q s u) = 0) ∧
      (∀ s u, stabilized t L s u = 0 → Q s u = u) ∧
      (∀ s, Module.finrank ℝ (operatorKernel (stabilized t L s)) =
        Module.finrank ℝ (operatorKernel (stabilized t L 0))) := by
  obtain ⟨Q,hQ,hQ',hc,hd,_⟩ := Local.exists_orthoProj_and_continuous
    (stabilized t L) (stabilized_cont (t := t) L hL) hs (stabilized_fd (t := t) L)
    (fun _ => actualForm F e 0) continuous_const
    (fun _ => actualForm_symm F e 0) (fun _ => actualForm_nonneg F e 0)
    (fun _ => actualForm_pos F e 0) (fun _ => ContinuousLinearMap.id ℝ _) continuous_const
  refine ⟨Q,by simpa using hc,hQ,?_,hd⟩
  intro s u hu
  have hh := hQ' s u (u - Q s u) (by rw [map_sub,hu,hQ,sub_self])
  exact (sub_eq_zero.mp ((actualForm_pos F e 0 _).mp hh)).symm

theorem actual_projection
    (hs : ∀ s, Function.Surjective (stabilizedValue (t.path s).1 (L s).toLinearMap)) :
    ∃ P : unitInterval → Aux e × t.W →L[ℝ] Aux e × t.W,
      (∀ s u, stabilized t L s (P s u) = 0) ∧
      ∀ s u v, stabilized t L s v = 0 → actualForm F e s (u - P s u) v = 0 := by
  have h (s : unitInterval) : ∃ P : Aux e × t.W →L[ℝ] Aux e × t.W,
      (∀ u, stabilized t L s (P u) = 0) ∧
      ∀ u v, stabilized t L s v = 0 → actualForm F e s (u-P u) v = 0 := by
    obtain ⟨P,hP,hP',_⟩ := Local.exists_orthoProj_and_continuous
      (fun _ => stabilized t L s) continuous_const (fun _ => hs s) (fun _ => stabilized_fd (t := t) L s)
      (fun _ => actualForm F e s) continuous_const (fun _ => actualForm_symm F e s)
      (fun _ => actualForm_nonneg F e s) (fun _ => actualForm_pos F e s)
      (fun _ => ContinuousLinearMap.id ℝ _) continuous_const
    exact ⟨P 0,hP 0,hP' 0⟩
  choose P hP hP' using h
  exact ⟨P,hP,hP'⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Setup -/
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

open Local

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


def rawGlue (P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s) (s : unitInterval) :
    (Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W :=
  letI : T2Space (Aux U₁.n × Aux U₂.n) := t2Space_of_normed
  let a := ContinuousLinearMap.fst ℝ (Aux U₁.n × g.t₁.W) (Aux U₂.n × g.t₂.W)
  let b := ContinuousLinearMap.snd ℝ (Aux U₁.n × g.t₁.W) (Aux U₂.n × g.t₂.W)
  let x := (ContinuousLinearMap.fst ℝ _ _).comp a
  let z := (ContinuousLinearMap.fst ℝ _ _).comp b
  let u := (g.F₁.Φ s).toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ _ _).comp a)
  let w := (g.F₂.Φ s).toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ _ _).comp b)
  let e := (auxJoinEquiv U₁.n U₂.n).toLinearMap.toContinuousLinearMap
  (e.comp (x.prod z)).prod ((F₃.Φ s).symm.toContinuousLinearMap.comp ((P s).comp (u.prod w)))

theorem rawGlue_eq (P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s) (s : unitInterval)
    (x : Aux U₁.n × g.t₁.W) (z : Aux U₂.n × g.t₂.W) :
    rawGlue g U₁ U₂ F₃ P s (x,z) = (Fin.append x.1 z.1,
      (F₃.Φ s).symm (P s (g.F₁.Φ s x.2,g.F₂.Φ s z.2))) := rfl

variable (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)

theorem glued_form_cont (hpre : FloerGluingPreglue)
    (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map)
    (u v : unitInterval → Aux (U₁.n+U₂.n) × t₃.W)
    (hu : Continuous u) (hv : Continuous v)
    (hku : ∀ s, stabilized t₃ H.L₃ s (u s) = 0)
    (hkv : ∀ s, stabilized t₃ H.L₃ s (v s) = 0) :
    Continuous fun s => actualForm F₃ (U₁.n+U₂.n) s (u s) (v s) := by
  have h₁ := (((auxForm (U₁.n+U₂.n)).continuous.comp hu.fst).clm_apply hv.fst)
  have h₂ := actual_metric_cont hpre (fun s => (hm s).trans (hm 0).symm)
    _ _ hu.snd hv.snd (glued_band g U₁ U₂ H u hku) (glued_band g U₁ U₂ H v hkv)
  simp_rw [actualForm_eq]
  exact h₁.add h₂

theorem mixed_form_cont (hpre : FloerGluingPreglue)
    (R : ℕ) (hs : IsSmoothEndConstantAt m₁ R)
    (hs' : IsSmoothEndConstantAt m₂ R) (hl : (R:ℝ) + 2 + 4 ≤ L)
    (hd : d₀.IsPregluing g.A L) (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map)
    {P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s} (hP : IsNarrow g F₃ L P)
    (x : unitInterval → Aux U₁.n × g.t₁.W) (z : unitInterval → Aux U₂.n × g.t₂.W)
    (v : unitInterval → Aux (U₁.n+U₂.n) × t₃.W)
    (hx : Continuous x) (hz : Continuous z) (hv : Continuous v)
    (hkx : ∀ s, stabilized g.t₁ (fun _ => U₁.L) s (x s) = 0)
    (hkz : ∀ s, stabilized g.t₂ (fun _ => U₂.L) s (z s) = 0)
    (hkv : ∀ s, stabilized t₃ H.L₃ s (v s) = 0) :
    Continuous fun s => actualForm F₃ (U₁.n+U₂.n) s (rawGlue g U₁ U₂ F₃ P s (x s,z s)) (v s) := by
  letI : T2Space (Aux U₁.n × Aux U₂.n) := t2Space_of_normed
  let e := (auxJoinEquiv U₁.n U₂.n).toLinearMap.toContinuousLinearMap
  have haux := e.continuous.comp (hx.fst.prod_mk hz.fst)
  have h₁ := (((auxForm (U₁.n+U₂.n)).continuous.comp haux).clm_apply hv.fst)
  have h₂ := actual_cross_cont g F₃ hpre R hs hs' hl hd hm hP _ _ _
    hx.snd hz.snd hv.snd (broken_band U₁ x hkx) (broken_band U₂ z hkz)
    (glued_band g U₁ U₂ H v hkv)
  simp only [actualForm_eq,rawGlue_eq,ContinuousLinearEquiv.apply_symm_apply]
  exact h₁.add h₂

theorem prod_cont {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : unitInterval → E →L[ℝ] E) (Z : unitInterval → F →L[ℝ] F)
    (hx : Continuous X) (hz : Continuous Z) :
    Continuous (fun s => (X s).prodMap (Z s)) := by
  let i := ContinuousLinearMap.inl ℝ E F
  let j := ContinuousLinearMap.inr ℝ E F
  let a := ContinuousLinearMap.fst ℝ E F
  let b := ContinuousLinearMap.snd ℝ E F
  have hu := (continuous_const (y := i)).clm_comp (hx.clm_comp (continuous_const (y := a)))
  have hv := (continuous_const (y := j)).clm_comp (hz.clm_comp (continuous_const (y := b)))
  refine (hu.add hv).congr fun s => ?_
  apply ContinuousLinearMap.ext
  intro x
  change (X s x.1, (0 : F)) + ((0 : E), Z s x.2) = (X s x.1,Z s x.2)
  simp

theorem prod_finite {E F Y Y' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (X : E →L[ℝ] E) (Z : F →L[ℝ] F)
    (A : E →L[ℝ] Y) (B : F →L[ℝ] Y')
    (ha : FiniteDimensional ℝ (operatorKernel A)) (hb : FiniteDimensional ℝ (operatorKernel B))
    (hx : ∀ x, A (X x) = 0) (hz : ∀ z, B (Z z) = 0) :
    FiniteDimensional ℝ (LinearMap.range (X.prodMap Z).toLinearMap) := by
  let R := LinearMap.range (X.prodMap Z).toLinearMap
  have ha' (u : R) : A u.1.1 = 0 := by
    rcases u with ⟨_,x,rfl⟩
    exact hx x.1
  have hb' (u : R) : B u.1.2 = 0 := by
    rcases u with ⟨_,x,rfl⟩
    exact hz x.2
  let f : R →ₗ[ℝ] operatorKernel A × operatorKernel B :=
    { toFun := fun u => (⟨u.1.1,ha' u⟩,⟨u.1.2,hb' u⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℝ (operatorKernel A) := ha
  haveI : FiniteDimensional ℝ (operatorKernel B) := hb
  exact FiniteDimensional.of_injective f fun u v h => Subtype.ext (Prod.ext
    (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h))

theorem family_continuous (hpre : FloerGluingPreglue)
    (R : ℕ) (hs : IsSmoothEndConstantAt m₁ R)
    (hs' : IsSmoothEndConstantAt m₂ R) (hl : (R:ℝ) + 2 + 4 ≤ L)
    (hd : d₀.IsPregluing g.A L) (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map)
    {P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s} (hP : IsNarrow g F₃ L P) :
    ∃ G : unitInterval → ((Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W),
    Continuous G ∧
    (∀ s a, stabilized t₃ H.L₃ s (G s a) = 0) ∧
    (∀ s x z, stabilized g.t₁ (fun _ => U₁.L) s x = 0 →
      stabilized g.t₂ (fun _ => U₂.L) s z = 0 →
      ∀ v, stabilized t₃ H.L₃ s v = 0 →
      actualForm F₃ (U₁.n+U₂.n) s (rawGlue g U₁ U₂ F₃ P s (x,z) - G s (x,z)) v = 0) ∧
    (∀ s, Module.finrank ℝ (operatorKernel (stabilized g.t₁ (fun _ => U₁.L) s)) =
      Module.finrank ℝ (operatorKernel (stabilized g.t₁ (fun _ => U₁.L) 0))) ∧
    (∀ s, Module.finrank ℝ (operatorKernel (stabilized g.t₂ (fun _ => U₂.L) s)) =
      Module.finrank ℝ (operatorKernel (stabilized g.t₂ (fun _ => U₂.L) 0))) ∧
    (∀ s, Module.finrank ℝ (operatorKernel (stabilized t₃ H.L₃ s)) =
      Module.finrank ℝ (operatorKernel (stabilized t₃ H.L₃ 0))) := by
  obtain ⟨X,hX,hXk,hXi,hXd⟩ := continuous_projection g.F₁ (fun _ => U₁.L) continuous_const U₁.surj
  obtain ⟨Z,hZ,hZk,hZi,hZd⟩ := continuous_projection g.F₂ (fun _ => U₂.L) continuous_const U₂.surj
  obtain ⟨Q,hQ,hQk,hQi,hQd⟩ := continuous_projection F₃ H.L₃ H.continuous_L₃ H.surj₃
  obtain ⟨B,hBk,hBo⟩ := actual_projection F₃ H.L₃ H.surj₃
  let M := fun s => (X s).prodMap (Z s)
  let G := fun s => (B s).comp ((rawGlue g U₁ U₂ F₃ P s).comp (M s))
  refine ⟨G,?_,fun s a => hBk s _,?_,hXd,hZd,hQd⟩
  · have hM : Continuous M := prod_cont X Z hX hZ
    apply continuous_of_projected M G hM
    · intro s
      apply ContinuousLinearMap.ext
      intro a
      change B s (rawGlue g U₁ U₂ F₃ P s (X s (X s a.1),Z s (Z s a.2))) =
        B s (rawGlue g U₁ U₂ F₃ P s (X s a.1,Z s a.2))
      rw [hXi s _ (hXk s _),hZi s _ (hZk s _)]
    · exact fun s => prod_finite (X s) (Z s) (stabilized g.t₁ (fun _ => U₁.L) s)
        (stabilized g.t₂ (fun _ => U₂.L) s) (stabilized_fd (t := g.t₁) (fun _ => U₁.L) s)
          (stabilized_fd (t := g.t₂) (fun _ => U₂.L) s) (hXk s) (hZk s)
    · rintro ⟨x,z⟩
      haveI := t₃.completeW
      haveI := t₃.completeY
      exact projection_section (stabilized t₃ H.L₃) (stabilized_cont (t := t₃) H.L₃ H.continuous_L₃)
        (stabilized_fd (t := t₃) H.L₃) (fun s => exists_right_inverse (t₃.path s).1 (t₃.path s).2
          (H.L₃ s).toLinearMap (H.surj₃ s))
        (actualForm F₃ _) (actualForm_symm F₃ _) (actualForm_pos F₃ _) Q hQ hQk hQi B hBk hBo
        (glued_form_cont g U₁ U₂ F₃ H hpre hm)
        (fun s => rawGlue g U₁ U₂ F₃ P s (X s x,Z s z))
        (fun v hv hvk => mixed_form_cont g U₁ U₂ F₃ H hpre R hs hs' hl hd hm hP _ _ v
          (hX.clm_apply continuous_const) (hZ.clm_apply continuous_const) hv
          (fun s => hXk s x) (fun s => hZk s z) hvk)
  · intro s x z hx hz v hv
    change actualForm F₃ _ s (_ - B s (rawGlue g U₁ U₂ F₃ P s (X s x,Z s z))) v = 0
    rw [hXi s x hx,hZi s z hz]
    exact hBo _ _ _ hv

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Endpoint -/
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
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)

open Local

private theorem apply_auxCast_heq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n m : ℕ}
    (h : n = m) {f : Aux n →ₗ[ℝ] Y} {f' : Aux m →ₗ[ℝ] Y} (hf : HEq f f') (a : Aux n) :
    f a = f' (auxCast h a) := by
  subst m; cases eq_of_heq hf; rfl

private theorem apply_auxInner_heq {n m : ℕ} (h : n = m)
    {I₁ : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ} {I₂ : Aux m →ₗ[ℝ] Aux m →ₗ[ℝ] ℝ}
    (hI : HEq I₁ I₂) (a b : Aux n) :
    I₁ a b = I₂ (auxCast h a) (auxCast h b) := by
  subst m; cases eq_of_heq hI; rfl

private theorem auxCast_join {n₁ n₂ m₁ m₂ : ℕ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂)
    (e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he : ∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    auxCast (congrArg₂ (· + ·) h₁ h₂) (e (a₁, a₂)) =
      auxJoinEquiv m₁ m₂ (auxCast h₁ a₁, auxCast h₂ a₂) := by
  subst h₁; subst h₂
  ext i
  exact he a₁ a₂ i
private theorem auxCast_trans {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (a : Aux n₁) :
    auxCast h₂ (auxCast h₁ a) = auxCast (h₁.trans h₂) a := by
  subst h₁; subst h₂; rfl

theorem stdAuxInnerProduct_heq {n m : ℕ} (h : n = m) :
    HEq (ImplicitAtlas.Full.EL.stdAuxInnerProduct n).inner (ImplicitAtlas.Full.EL.stdAuxInnerProduct m).inner := by
  subst h; exact HEq.rfl

theorem match_aux {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a b e : ℕ}
    {A : Aux a →ₗ[ℝ] Y} {B : Aux b →ₗ[ℝ] Y} {V : Aux e →L[ℝ] Z} {E : Y ≃L[ℝ] Z}
    (h : a = b) (h' : b = e) (hAB : HEq A B)
    (hV : ∀ x : Aux b, V (auxCast h' x) = E (B x)) (x : Aux a) :
    V (auxCast (h.trans h') x) = E (A x) := by
  rw [← auxCast_trans h h',hV,apply_auxCast_heq h hAB]

section
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a e : ℕ}

def entryEquiv (D : FloerModelledDatum T p q k δ) (M : Aux a →ₗ[ℝ] D.Y)
    (ent : D.W ≃L[ℝ] W) (ex : D.Y ≃L[ℝ] Y)
    (A : W →L[ℝ] Y) (B : Aux e →L[ℝ] Y) (h : a = e)
    (hA : A = conjugated D.op ent ex)
    (hB : ∀ x, B (auxCast h x) = ex (M x)) :
    stabilizedKernel D.op M ≃ₗ[ℝ] stabilizedKernel A B.toLinearMap := by
  let E := (auxCast h).prod ent.toLinearEquiv
  have he (x : Aux a × D.W) :
      stabilizedValue A B.toLinearMap (E x) = ex (stabilizedValue D.op M x) := by
    rw [hA]
    change B (auxCast h x.1) + ex (D.op (ent.symm (ent x.2))) = ex (M x.1 + D.op x.2)
    rw [hB,ent.symm_apply_apply,map_add]
  let f : stabilizedKernel D.op M →ₗ[ℝ] stabilizedKernel A B.toLinearMap :=
    { toFun := fun x => ⟨E x.1,by
        change stabilizedValue A B.toLinearMap (E x.1) = 0
        rw [he,show stabilizedValue D.op M x.1 = 0 from x.2,map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add E x.1 y.1)
      map_smul' := fun r x => Subtype.ext (_root_.map_smul E r x.1) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    exact Subtype.ext (E.injective (congrArg Subtype.val hxy))
  · intro y
    refine ⟨⟨E.symm y.1,?_⟩,Subtype.ext (E.apply_symm_apply y.1)⟩
    change stabilizedValue D.op M (E.symm y.1) = 0
    apply ex.injective
    rw [← he,E.apply_symm_apply,map_zero]
    exact y.2

end

theorem endpoint_pair {M : FloerModelledDatum T p q k δ}
    {s : unitInterval}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (ent : M.W ≃L[ℝ] t.W)
    (hr : ∀ w ξ, M.src.rel w ξ → (F.src s).rel (F.Φ s (ent w)) ξ)
    (hm : (F.stage s).map = M.stage.map)
    (hp : (F.stage s).path = M.stage.path)
    (u v : M.W) (ξ ζ : PlaneCoord → T.E) (hu : M.src.rel u ξ) (hv : M.src.rel v ζ) :
    l2InnerVal (datum t F s) (F.Φ s (ent u)) (F.Φ s (ent v)) =
      ∫ y in fundStrip, M.stage.includeData.1.raw.floerMetric (y 1) (floerPoint M.stage.map y)
        (ξ y) (ζ y) := by
  rw [l2InnerVal_eq _ _ _ _ _ (hr _ _ hu) (hr _ _ hv)]
  refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
  change T.σ.omega (floerPoint (F.stage s).map y) (ξ y)
    (((F.stage s).path.J (y 1)).endo (floerPoint (F.stage s).map y) (ζ y)) =
    T.σ.omega (floerPoint M.stage.map y) (ξ y)
    ((M.stage.path.J (y 1)).endo (floerPoint M.stage.map y) (ζ y))
  rw [hm,hp]

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
variable {L : ℝ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
      (fun s => (t₃.path s).1))

 
variable (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)
    {P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s}
    {G : unitInterval → ((Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W)}

def OrthogonalAt (P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s)
    (G : unitInterval → ((Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W))
    (s : unitInterval) : Prop :=
    ∀ x z, stabilized g.t₁ (fun _ => U₁.L) s x = 0 →
      stabilized g.t₂ (fun _ => U₂.L) s z = 0 →
      ∀ v, stabilized t₃ H.L₃ s v = 0 →
      actualForm F₃ (U₁.n+U₂.n) s (rawGlue g U₁ U₂ F₃ P s (x,z) - G s (x,z)) v = 0

theorem endpoint_identification (s : unitInterval) (hP : IsNarrow g F₃ L P)
    (hG : ∀ a, stabilized t₃ H.L₃ s (G s a) = 0) (ho : OrthogonalAt g U₁ U₂ F₃ H P G s)
    {M : FloerModelledDatum T p q k δ} {N : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram M N} {S : FloerStabilization d}
    {κ : (stabilizedKernel M.op S.L₁ × stabilizedKernel N.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃}
    (hd : d.IsPregluing g.A L) (hκ : S.Glued κ)
    (hx : S.n₁ = U₁.n) (hz : S.n₂ = U₂.n)
    (hI : HEq S.innerF (ImplicitAtlas.Full.EL.stdAuxInnerProduct (U₁.n+U₂.n)).inner)
    (e₁ : M.W ≃L[ℝ] g.t₁.W) (e₂ : N.W ≃L[ℝ] g.t₂.W) (e₃ : d.glued.W ≃L[ℝ] t₃.W)
    (f₁ : M.Y ≃L[ℝ] g.t₁.Y) (f₂ : N.Y ≃L[ℝ] g.t₂.Y) (f₃ : d.glued.Y ≃L[ℝ] t₃.Y)
    (a₁ : (g.t₁.path s).1 = conjugated M.op e₁ f₁)
    (a₂ : (g.t₂.path s).1 = conjugated N.op e₂ f₂)
    (a₃ : (t₃.path s).1 = conjugated d.glued.op e₃ f₃)
    (b₁ : ∀ x, U₁.L (auxCast hx x) = f₁ (S.L₁ x))
    (b₂ : ∀ x, U₂.L (auxCast hz x) = f₂ (S.L₂ x))
    (b₃ : ∀ x, H.L₃ s (auxCast (congrArg₂ (· + ·) hx hz) x) = f₃ (S.L₃ x))
    (r₁ : ∀ w ξ, M.src.rel w ξ → (g.F₁.src s).rel (g.F₁.Φ s (e₁ w)) ξ)
    (r₂ : ∀ w ξ, N.src.rel w ξ → (g.F₂.src s).rel (g.F₂.Φ s (e₂ w)) ξ)
    (r₃ : ∀ w ξ, d.glued.src.rel w ξ → (F₃.src s).rel (F₃.Φ s (e₃ w)) ξ)
    (hm : (F₃.stage s).map = d.glued.stage.map)
    (hp : (F₃.stage s).path = d.glued.stage.path)
    (x : stabilizedKernel M.op S.L₁) (z : stabilizedKernel N.op S.L₂) :
    G s ((auxCast hx x.1.1,e₁ x.1.2),(auxCast hz z.1.1,e₂ z.1.2)) =
      (auxCast (congrArg₂ (· + ·) hx hz) (κ (x,z)).1.1,e₃ (κ (x,z)).1.2) := by
  let E₁ := entryEquiv M S.L₁ e₁ f₁ (g.t₁.path s).1 U₁.L hx a₁ b₁
  let E₂ := entryEquiv N S.L₂ e₂ f₂ (g.t₂.path s).1 U₂.L hz a₂ b₂
  let h := congrArg₂ (· + ·) hx hz
  let E₃ := entryEquiv d.glued S.L₃ e₃ f₃ (t₃.path s).1 (H.L₃ s) h a₃ b₃
  let E := (auxCast h).prod e₃.toLinearEquiv
  let y := ((E₁ x).1,(E₂ z).1)
  let u := d.preglueKernel S.e S.L₁ S.L₂ (x,z)
  let w := (κ (x,z)).1
  have hraw : rawGlue g U₁ U₂ F₃ P s y = E u := by
    refine Prod.ext (auxCast_join hx hz S.e S.e_apply x.1.1 z.1.1).symm ?_
    obtain ⟨ξ,hξ⟩ := M.src.isRealization.exists_rep x.1.2
    obtain ⟨ζ,hζ⟩ := N.src.isRealization.exists_rep z.1.2
    obtain ⟨σ,hσ,hσ'⟩ := d.preglue_rep _ _ _ _ hξ hζ
    change (F₃.Φ s).symm (P s (g.F₁.Φ s (e₁ x.1.2),g.F₂.Φ s (e₂ z.1.2))) =
      e₃ (d.preglue (x.1.2,z.1.2))
    apply (F₃.Φ s).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply (F₃.src s).rel_injective (hP s _ _ _ _ (r₁ _ _ hξ) (r₂ _ _ hζ))
    apply sourceModel_rel_of_ae _ (r₃ _ _ hσ)
    let ξ₁ : PlaneCoord → T.E := ξ
    let ζ₂ : PlaneCoord → T.E := ζ
    change AEEqOnPlane σ (narrow true L ξ₁ + narrow false L ζ₂)
    have heq : (fun y : PlaneCoord => floerCut (y 1) • ξ₁ (y + d.shift) +
        floerCut (-(y 1)) • ζ₂ (y - d.shift)) = narrow true L ξ₁ + narrow false L ζ₂ := by
      funext y
      have he : y + d.shift = y - axial true L := by
        rw [hd.1]; ext i; fin_cases i <;> simp [axial,orient,sub_eq_add_neg]
      rw [he,hd.1]
      rfl
    rw [← heq]
    exact hσ'
  have hinner (v : stabilizedKernel d.glued.op S.L₃) :
      actualForm F₃ _ s (E u - E w) (E v.1) = 0 := by
    have hw : w = S.proj u := hκ (x,z)
    rw [← map_sub,actualForm_eq]
    change (ImplicitAtlas.Full.EL.stdAuxInnerProduct (U₁.n+U₂.n)).inner (auxCast h (u.1-w.1))
      (auxCast h v.1.1) + l2InnerVal (datum t₃ F₃ s) (F₃.Φ s (e₃ (u.2-w.2)))
        (F₃.Φ s (e₃ v.1.2)) = 0
    rw [← apply_auxInner_heq h hI,hw]
    obtain ⟨ξ,hξ⟩ := d.glued.src.isRealization.exists_rep (u.2 - (S.proj u).2)
    obtain ⟨ζ,hζ⟩ := d.glued.src.isRealization.exists_rep v.1.2
    have hu : u.2 - (S.proj u).2 ∈ d.L2Sub :=
      d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_,rfl⟩))
        (S.kernel_le _ (S.proj_mem (x,z)))
    have hp' := (endpoint_pair F₃ e₃ r₃ hm hp _ _ _ _ hξ hζ).trans
      (d.inner_l2 _ _ _ _ hu (S.kernel_le _ v.2) hξ hζ).2.symm
    rw [hp']
    exact S.proj_ortho (x,z) v
  change G s y = E w
  have hk : stabilized t₃ H.L₃ s (G s y - E w) = 0 := by
    rw [map_sub,hG,show stabilized t₃ H.L₃ s (E w) = 0 from (E₃ (κ (x,z))).2,sub_self]
  obtain ⟨v,hv⟩ := E₃.surjective ⟨G s y - E w,hk⟩
  have hv' : E v.1 = G s y - E w := congrArg Subtype.val hv
  have h₁ := hinner v
  rw [hv'] at h₁
  have h₂ : actualForm F₃ _ s (rawGlue g U₁ U₂ F₃ P s y - G s y) (G s y - E w) = 0 :=
    ho _ _ (E₁ x).2 (E₂ z).2 _ hk
  rw [hraw] at h₂
  apply sub_eq_zero.mp
  apply (actualForm_pos F₃ _ s _).mp
  have he : G s y - E w = (E u - E w) - (E u - G s y) := by abel
  have eqz := congrArg (fun v => actualForm F₃ _ s v (G s y - E w)) he
  refine eqz.trans ?_
  dsimp only
  rw [map_sub (actualForm F₃ (U₁.n+U₂.n) s), ContinuousLinearMap.sub_apply,h₁,h₂,sub_self]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Basic -/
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
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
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
  have b₁₀ := match_aux (A := S₀.L₁) (B := U₁.C₀.L) (V := U₁.L) (E := g.t₁.exit)
    hS₀.1 U₁.hn₀ hS₀.2.2.1 U₁.hL₀
  have b₂₀ := match_aux (A := S₀.L₂) (B := U₂.C₀.L) (V := U₂.L) (E := g.t₂.exit)
    hS₀.2.1 U₂.hn₀ hS₀.2.2.2.1 U₂.hL₀
  have b₁₁ := match_aux (A := S₁.L₁) (B := U₁.C₁.L) (V := U₁.L) (E := g.t₁.exit')
    hS₁.1 U₁.hn₁ hS₁.2.2.1 U₁.hL₁
  have b₂₁ := match_aux (A := S₁.L₂) (B := U₂.C₁.L) (V := U₂.L) (E := g.t₂.exit')
    hS₁.2.1 U₂.hn₁ hS₁.2.2.2.1 U₂.hL₁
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
    haveI : Module.Free ℝ (stabilizedKernel (g.t₁.path 0).1 U₁.L.toLinearMap) := Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel (g.t₁.path s).1 U₁.L.toLinearMap) := Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel (g.t₂.path 0).1 U₂.L.toLinearMap) := Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel (g.t₂.path s).1 U₂.L.toLinearMap) := Module.Free.of_divisionRing ℝ _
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
