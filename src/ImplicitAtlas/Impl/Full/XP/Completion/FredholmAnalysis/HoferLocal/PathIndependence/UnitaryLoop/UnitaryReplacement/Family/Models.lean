import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryBuild
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic

/-!
# Piecewise unitary transport models and weighted Sobolev isomorphisms

Given a `FloerPiecewiseUnitaryTransport m endCut u` along a smooth end-fixed loop of cylinder
maps `u`, constructs the constant-weight family of Floer stages, complete Banach models
`(Ws s, Ys s)`, linearized Fredholm operators `op s`, and weighted Sobolev isomorphisms
`Φ s : m.W ≃L[ℝ] Ws s` and `Ψ s : m.Y ≃L[ℝ] Ys s` induced by `F.σ s` via repeated application of
`FloerCoefficientMembership` and the closed graph theorem (`Trivialization.exists_iso`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family

open Filter Topology MeasureTheory Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff

/-! ### Subdivision covering `[0, 1]` -/
/-- Every point `s ∈ [0, 1]` lies in some subinterval `[pts i.castSucc, pts i.succ]` of a
monotone subdivision with `pts 0 = 0` and `pts (Fin.last N) = 1`. -/
theorem exists_subinterval {N : ℕ} (hN : 0 < N) (pts : Fin (N + 1) → unitInterval)
    (h0 : pts 0 = 0) (h1 : pts (Fin.last N) = 1) (hmono : Monotone pts) (s : unitInterval) :
    ∃ i : Fin N, pts i.castSucc ≤ s ∧ s ≤ pts i.succ := by
  have hmem : ∀ n : ℕ, (hn : n ≤ N) → s ≤ pts ⟨n, Nat.lt_succ_of_le hn⟩ →
      ∃ i : Fin N, pts i.castSucc ≤ s ∧ s ≤ pts i.succ := by
    intro n
    induction n with
    | zero =>
      intro _ hs
      have hs0 : s = 0 := le_antisymm (h0 ▸ hs) s.2.1
      refine ⟨⟨0, hN⟩, ?_, ?_⟩
      · rw [hs0, Fin.castSucc_mk, show (⟨0, Nat.lt_succ_of_le hN.le⟩ : Fin (N + 1)) = 0 from rfl, h0]
      · rw [hs0]
        exact (pts ⟨1, Nat.succ_lt_succ hN⟩).2.1
    | succ k ih =>
      intro hk hs
      by_cases hle : s ≤ pts ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      · exact ih (Nat.le_of_succ_le hk) hle
      · refine ⟨⟨k, hk⟩, le_of_not_ge hle, hs⟩
  exact hmem N le_rfl (by
    have : pts ⟨N, Nat.lt_succ_self N⟩ = 1 := h1
    rw [this]
    exact s.2.2)

/-! ### Stage equality and cast helpers -/

theorem includeData_eq_of_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}
    (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T p q k δ R₂)
    (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁; cases s₂
  dsimp only at hpath hmap
  subst hpath; subst hmap
  rfl

theorem isFloerLinearizationOn_cast {x₁ x₂ : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ms : FloerSourceModel x₁ W} {mt : FloerTargetModel x₁ Y} {D : W →L[ℝ] Y}
    (h : x₁ = x₂) (hlin : IsFloerLinearizationOn ms mt D) :
    IsFloerLinearizationOn (h ▸ ms) (h ▸ mt) D := by
  subst h; exact hlin

theorem source_rel_cast {x₁ x₂ : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ms : FloerSourceModel x₁ W} (h : x₁ = x₂) {w : W}
    {ξ₁ : FloerAlong x₁.raw} {ξ₂ : FloerAlong x₂.raw}
    (hξ : HEq ξ₁ ξ₂) (hrel : ms.rel w ξ₁) :
    (h ▸ ms).rel w ξ₂ := by
  subst h; cases hξ; exact hrel

theorem target_rel_cast {x₁ x₂ : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {mt : FloerTargetModel x₁ Y} (h : x₁ = x₂) {w : Y}
    {η₁ : FloerForms x₁.raw} {η₂ : FloerForms x₂.raw}
    (hη : HEq η₁ η₂) (hrel : mt.rel w η₁) :
    (h ▸ mt).rel w η₂ := by
  subst h; cases hη; exact hrel

/-! ### Canonical `Conjugation` witness -/

def mkConjugation {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (hD : fredholmCondition D) :
    Conjugation D e f where
  ker :=
    { toFun := fun a => ⟨e a.1, by
        have ha : D a.1 = 0 := a.2
        change f (D (e.symm (e a.1))) = 0
        rw [e.symm_apply_apply, ha, map_zero]⟩
      invFun := fun b => ⟨e.symm b.1, by
        have hb : f (D (e.symm b.1)) = 0 := b.2
        exact f.injective (hb.trans (map_zero f).symm)⟩
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul e r a.1)
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }
  ker_apply := fun _ => rfl
  coker :=
    let toF : operatorCokernel D →ₗ[ℝ] operatorCokernel (conjugated D e f) :=
      Submodule.liftQ (LinearMap.range D.toLinearMap)
        ((LinearMap.range (conjugated D e f).toLinearMap).mkQ.comp f.toLinearMap)
        (by
          rintro _ ⟨w, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine ⟨e w, ?_⟩
          change f (D (e.symm (e w))) = f (D w)
          rw [e.symm_apply_apply])
    let invF : operatorCokernel (conjugated D e f) →ₗ[ℝ] operatorCokernel D :=
      Submodule.liftQ (LinearMap.range (conjugated D e f).toLinearMap)
        ((LinearMap.range D.toLinearMap).mkQ.comp f.symm.toLinearMap)
        (by
          rintro _ ⟨w, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine ⟨e.symm w, ?_⟩
          change D (e.symm w) = f.symm (f (D (e.symm w)))
          rw [f.symm_apply_apply])
    LinearEquiv.ofLinear toF invF
      (LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (f (f.symm y)) = Submodule.Quotient.mk y
        rw [f.apply_symm_apply])
      (LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (f.symm (f y)) = Submodule.Quotient.mk y
        rw [f.symm_apply_apply])
  coker_apply := fun _ => rfl
  fredholm := FloerLinearization.Continuity.fredholmCondition_conj e.symm f.symm D hD

/-! ### Smoothness of each stage map along `u` -/

theorem map_smooth_of_loop {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (hm : FloerMapSmoothEndConstant m.stage.map)
    {endCut : ℝ} {u : unitInterval → FloerCylinderMap T p q}
    (hu : FloerSmoothEndFixedMapLoop m endCut u) (s : unitInterval) :
    FloerMapSmoothEndConstant (u s) := by
  letI := T.σ.manifold
  obtain ⟨-, -, -, ⟨U, hUsmooth, hUeq⟩, hfixed⟩ := hu
  obtain ⟨-, S, hS⟩ := hm
  constructor
  · have heq : (u s).outward true = fun y : PlaneCoord => U (s.1, y) := by
      funext y
      exact (hUeq s y).symm
    rw [heq]
    exact hUsmooth.comp (contMDiff_const.prod_mk contMDiff_id)
  · refine ⟨max endCut S, fun y hy => ?_⟩
    have hy1 : endCut ≤ |y 1| := le_trans (le_max_left _ _) hy
    have hy2 : S ≤ |y 1| := le_trans (le_max_right _ _) hy
    have h1 : (u s).outward true y = m.stage.map.outward true y := hfixed s y hy1
    rw [h1]
    exact hS y hy2

/-! ### Piecewise unitary transport preserves weighted section spaces -/

section Preservation

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (m : FloerModelledDatum T p q k δ) (endCut : ℝ)
  (u : unitInterval → FloerCylinderMap T p q)
  (hw : ∀ s : unitInterval, (u s).weighted k δ)
  (F : FloerPiecewiseUnitaryTransport m endCut u)

private theorem local_step_forward (i : Fin F.N) (s : unitInterval)
    (hlo : F.pts i.castSucc ≤ s) (hhi : s ≤ F.pts i.succ)
    (c₁ : FloerNormChoice (floerDatum m.stage.path m.stage.small (u (F.pts i.castSucc))
      (hw (F.pts i.castSucc))).raw)
    (c₂ : FloerNormChoice (floerDatum m.stage.path m.stage.small (u s) (hw s)).raw)
    (ord : ℕ) (h4 : 4 ≤ ord) (hok : ord ≤ k)
    (f : PlaneCoord → T.E)
    (hf : f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small
      (u (F.pts i.castSucc)) (hw (F.pts i.castSucc))) c₁ ord h4 hok).sub) :
    (fun y => F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y) (floerPoint (u s) y) (f y)) ∈
      (alongCarrier (x := floerDatum m.stage.path m.stage.small (u s) (hw s)) c₂ ord h4 hok).sub := by
  exact Coefficient.proved T p q k δ m.stage.path m.stage.path m.stage.small m.stage.small
    (u (F.pts i.castSucc)) (u s) (hw (F.pts i.castSucc)) (hw s)
    F.U.dom F.U.isOpen_dom F.U.diag_mem F.U.map F.U.smooth_in_charts F.U.end_const
    (F.inDom i s hlo hhi) c₁ c₂ ord h4 hok f hf.1 hf.2.1 hf.2.2

private theorem local_step_backward (i : Fin F.N) (s : unitInterval)
    (hlo : F.pts i.castSucc ≤ s) (hhi : s ≤ F.pts i.succ)
    (c₁ : FloerNormChoice (floerDatum m.stage.path m.stage.small (u (F.pts i.castSucc))
      (hw (F.pts i.castSucc))).raw)
    (c₂ : FloerNormChoice (floerDatum m.stage.path m.stage.small (u s) (hw s)).raw)
    (ord : ℕ) (h4 : 4 ≤ ord) (hok : ord ≤ k)
    (f : PlaneCoord → T.E)
    (hf : f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small (u s) (hw s))
      c₂ ord h4 hok).sub) :
    (fun y => Ring.inverse (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y)
      (floerPoint (u s) y)) (f y)) ∈
      (alongCarrier (x := floerDatum m.stage.path m.stage.small
        (u (F.pts i.castSucc)) (hw (F.pts i.castSucc))) c₁ ord h4 hok).sub := by
  let X : FloerCylinderInput := ⟨T, p, q, m.stage.path, m.stage.map, k, δ, m.stage.small⟩
  have hsm : SmoothCoeff X F.U.dom F.U.map := F.U.smooth_in_charts
  have hopen : IsOpen (invDom X F.U.dom F.U.map) := isOpen_invDom X F.U.isOpen_dom hsm
  have hdiag : ∀ r z, (r, z, z) ∈ invDom X F.U.dom F.U.map := fun r z => by
    refine ⟨F.U.diag_mem r z, ?_⟩
    show IsUnit (F.U.map r z z)
    rw [F.U.map_diag r z]
    exact isUnit_one
  have hsm_inv : SmoothCoeff X (invDom X F.U.dom F.U.map) (invCoeff X F.U.map) :=
    smooth_invCoeff X F.U.isOpen_dom hsm
  have hend : ∃ R : ℝ,
      (∀ r, R ≤ r → invCoeff X F.U.map r = invCoeff X F.U.map R) ∧
      (∀ r, r ≤ -R → invCoeff X F.U.map r = invCoeff X F.U.map (-R)) := by
    obtain ⟨R, hR1, hR2⟩ := F.U.end_const
    refine ⟨R, fun r hr => ?_, fun r hr => ?_⟩
    · funext z₁ z₂; simp only [invCoeff, hR1 r hr]
    · funext z₁ z₂; simp only [invCoeff, hR2 r hr]
  have hin : ∀ y : PlaneCoord,
      (y 1, (u s).outward true y, (u (F.pts i.castSucc)).outward true y) ∈
        invDom X F.U.dom F.U.map := fun y =>
    ⟨F.inDom i s hlo hhi y, F.U.map_unit _ _ _ (F.inDom i s hlo hhi y)⟩
  exact Coefficient.proved T p q k δ m.stage.path m.stage.path m.stage.small m.stage.small
    (u s) (u (F.pts i.castSucc)) (hw s) (hw (F.pts i.castSucc))
    (invDom X F.U.dom F.U.map) hopen hdiag (invCoeff X F.U.map) hsm_inv hend hin
    c₂ c₁ ord h4 hok f hf.1 hf.2.1 hf.2.2

private theorem σ_symm_step (i : Fin F.N) (s : unitInterval)
    (hlo : F.pts i.castSucc ≤ s) (hhi : s ≤ F.pts i.succ)
    (y : PlaneCoord) (v : T.E) :
    (F.σ s y).symm v =
      (F.σ (F.pts i.castSucc) y).symm
        (Ring.inverse (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y)
          (floerPoint (u s) y)) v) := by
  have hu : IsUnit (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y) (floerPoint (u s) y)) :=
    F.U.map_unit _ _ _ (F.inDom i s hlo hhi y)
  apply (F.σ s y).injective
  rw [(F.σ s y).apply_symm_apply, F.σ_step i s hlo hhi y,
    (F.σ (F.pts i.castSucc) y).apply_symm_apply]
  have hmul : (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y) (floerPoint (u s) y)) *
      Ring.inverse (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y) (floerPoint (u s) y)) = 1 :=
    Ring.mul_inverse_cancel _ hu
  exact (congrArg (fun L : T.E →L[ℝ] T.E => L v) hmul).symm

/-- Multiplication by `F.σ s` and `(F.σ s).symm` preserves weighted Sobolev sections of order
`4 ≤ ord ≤ k` along the loop `u`. -/
theorem sigma_preserves_along (hu0 : u 0 = m.stage.map)
    (c₀ : FloerNormChoice (floerDatum m.stage.path m.stage.small (u 0) (hw 0)).raw)
    (s : unitInterval)
    (cs : FloerNormChoice (floerDatum m.stage.path m.stage.small (u s) (hw s)).raw)
    (ord : ℕ) (h4 : 4 ≤ ord) (hok : ord ≤ k) :
    (∀ f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small (u 0) (hw 0))
        c₀ ord h4 hok).sub,
      (fun y => F.σ s y (f y)) ∈
        (alongCarrier (x := floerDatum m.stage.path m.stage.small (u s) (hw s))
          cs ord h4 hok).sub) ∧
    (∀ f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small (u s) (hw s))
        cs ord h4 hok).sub,
      (fun y => (F.σ s y).symm (f y)) ∈
        (alongCarrier (x := floerDatum m.stage.path m.stage.small (u 0) (hw 0))
          c₀ ord h4 hok).sub) := by
  have _ := hu0
  -- First prove for every grid point F.pts ⟨n, _⟩ by induction on n ≤ F.N
  have hgrid : ∀ (n : ℕ) (hn : n ≤ F.N)
      (cn : FloerNormChoice (floerDatum m.stage.path m.stage.small
        (u (F.pts ⟨n, Nat.lt_succ_of_le hn⟩)) (hw (F.pts ⟨n, Nat.lt_succ_of_le hn⟩))).raw),
      (∀ f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small (u 0) (hw 0))
          c₀ ord h4 hok).sub,
        (fun y => F.σ (F.pts ⟨n, Nat.lt_succ_of_le hn⟩) y (f y)) ∈
          (alongCarrier (x := floerDatum m.stage.path m.stage.small
            (u (F.pts ⟨n, Nat.lt_succ_of_le hn⟩)) (hw (F.pts ⟨n, Nat.lt_succ_of_le hn⟩)))
            cn ord h4 hok).sub) ∧
      (∀ f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small
          (u (F.pts ⟨n, Nat.lt_succ_of_le hn⟩)) (hw (F.pts ⟨n, Nat.lt_succ_of_le hn⟩)))
          cn ord h4 hok).sub,
        (fun y => (F.σ (F.pts ⟨n, Nat.lt_succ_of_le hn⟩) y).symm (f y)) ∈
          (alongCarrier (x := floerDatum m.stage.path m.stage.small (u 0) (hw 0))
            c₀ ord h4 hok).sub) := by
    intro n
    induction n with
    | zero =>
      intro hn cn
      have hp0 : F.pts ⟨0, Nat.lt_succ_of_le hn⟩ = 0 := F.pts_zero
      constructor
      · intro f hf
        have hf' : f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small
            (u (F.pts ⟨0, Nat.lt_succ_of_le hn⟩)) (hw (F.pts ⟨0, Nat.lt_succ_of_le hn⟩)))
            cn ord h4 hok).sub := by
          generalize hq : F.pts ⟨0, Nat.lt_succ_of_le hn⟩ = q0 at cn ⊢
          have hq0 : q0 = 0 := hq.symm.trans hp0
          subst hq0
          exact alongSet_change c₀ cn ord h4 hok hf
        have heq : (fun y => F.σ (F.pts ⟨0, Nat.lt_succ_of_le hn⟩) y (f y)) = f := by
          funext y; rw [hp0, F.σ_zero y]; rfl
        rwa [heq]
      · intro f hf
        have hf' : f ∈ (alongCarrier (x := floerDatum m.stage.path m.stage.small (u 0) (hw 0))
            c₀ ord h4 hok).sub := by
          generalize hq : F.pts ⟨0, Nat.lt_succ_of_le hn⟩ = q0 at cn hf
          have hq0 : q0 = 0 := hq.symm.trans hp0
          subst hq0
          exact alongSet_change cn c₀ ord h4 hok hf
        have heq : (fun y => (F.σ (F.pts ⟨0, Nat.lt_succ_of_le hn⟩) y).symm (f y)) = f := by
          funext y; rw [hp0, F.σ_zero y]; rfl
        rwa [heq]
    | succ j ih =>
      intro hj cn
      let i : Fin F.N := ⟨j, hj⟩
      obtain ⟨cj⟩ := Norm.floerNormChoice_nonempty
        (floerDatum m.stage.path m.stage.small (u (F.pts i.castSucc)) (hw (F.pts i.castSucc))).raw
      obtain ⟨ih_fwd, ih_bwd⟩ := ih (Nat.le_of_succ_le hj) cj
      have hlo : F.pts i.castSucc ≤ F.pts i.succ := F.pts_mono (Fin.castSucc_le_succ i)
      constructor
      · intro f hf
        have h1 := ih_fwd f hf
        have h2 := local_step_forward m endCut u hw F i (F.pts i.succ) hlo le_rfl cj cn ord h4 hok _ h1
        have heq : (fun y => F.σ (F.pts i.succ) y (f y)) =
            (fun y => F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y)
              (floerPoint (u (F.pts i.succ)) y) (F.σ (F.pts i.castSucc) y (f y))) :=
          funext fun y => F.σ_step i (F.pts i.succ) hlo le_rfl y (f y)
        change (fun y => F.σ (F.pts i.succ) y (f y)) ∈ _
        rw [heq]
        exact h2
      · intro f hf
        have h1 := local_step_backward m endCut u hw F i (F.pts i.succ) hlo le_rfl cj cn ord h4 hok f hf
        have h2 := ih_bwd _ h1
        have heq : (fun y => (F.σ (F.pts i.succ) y).symm (f y)) =
            (fun y => (F.σ (F.pts i.castSucc) y).symm
              (Ring.inverse (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y)
                (floerPoint (u (F.pts i.succ)) y)) (f y))) :=
          funext fun y => σ_symm_step m endCut u F i (F.pts i.succ) hlo le_rfl y (f y)
        change (fun y => (F.σ (F.pts i.succ) y).symm (f y)) ∈ _
        rw [heq]
        exact h2
  obtain ⟨i, hlo, hhi⟩ := exists_subinterval F.hN F.pts F.pts_zero F.pts_last F.pts_mono s
  obtain ⟨ci⟩ := Norm.floerNormChoice_nonempty
    (floerDatum m.stage.path m.stage.small (u (F.pts i.castSucc)) (hw (F.pts i.castSucc))).raw
  obtain ⟨hg_fwd, hg_bwd⟩ := hgrid i.1 (Nat.le_of_lt i.2) ci
  constructor
  · intro f hf
    have h1 := hg_fwd f hf
    have h2 := local_step_forward m endCut u hw F i s hlo hhi ci cs ord h4 hok _ h1
    have heq : (fun y => F.σ s y (f y)) =
        (fun y => F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y)
          (floerPoint (u s) y) (F.σ (F.pts i.castSucc) y (f y))) :=
      funext fun y => F.σ_step i s hlo hhi y (f y)
    rwa [heq]
  · intro f hf
    have h1 := local_step_backward m endCut u hw F i s hlo hhi ci cs ord h4 hok f hf
    have h2 := hg_bwd _ h1
    have heq : (fun y => (F.σ s y).symm (f y)) =
        (fun y => (F.σ (F.pts i.castSucc) y).symm
          (Ring.inverse (F.U.map (y 1) (floerPoint (u (F.pts i.castSucc)) y)
            (floerPoint (u s) y)) (f y))) :=
      funext fun y => σ_symm_step m endCut u F i s hlo hhi y (f y)
    rwa [heq]

end Preservation

/-! ### Assembling models, operators, and weighted Sobolev isomorphisms along the loop -/

/-- Bundled constant-weight stages, Banach models, linearized operators, weighted Sobolev
isomorphisms `Φ, Ψ`, and endpoint monodromy gauges `gaugeW, gaugeY` induced by a
`FloerPiecewiseUnitaryTransport`. -/
structure UnitaryLoopModels {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) {endCut : ℝ}
    {u : unitInterval → FloerCylinderMap T p q}
    (F : FloerPiecewiseUnitaryTransport m endCut u) : Type 1 where
  hw : ∀ s : unitInterval, (u s).weighted k δ
  stage : unitInterval → FloerStage T p q k δ m.R
  stage_eq : ∀ s, stage s = FloerStage.mk m.stage.path m.stage.small (u s) (hw s)
    m.stage.left m.stage.right
  cont_stage : @Continuous unitInterval (FloerStage T p q k δ m.R) inferInstance
    (FloerStage.standard T p q k δ m.R) stage
  Ws : unitInterval → Type
  normedWs : ∀ s, NormedAddCommGroup (Ws s)
  spaceWs : ∀ s, NormedSpace ℝ (Ws s)
  Ys : unitInterval → Type
  normedYs : ∀ s, NormedAddCommGroup (Ys s)
  spaceYs : ∀ s, NormedSpace ℝ (Ys s)
  src : ∀ s, FloerSourceModel (stage s).includeData.1 (Ws s)
  tgt : ∀ s, FloerTargetModel (stage s).includeData.1 (Ys s)
  op : ∀ s, Ws s →L[ℝ] Ys s
  models : ∀ s, IsFloerLinearizationOn (src s) (tgt s) (op s)
  fred : ∀ s, fredholmCondition (op s)
  Φ : ∀ s, m.W ≃L[ℝ] Ws s
  Ψ : ∀ s, m.Y ≃L[ℝ] Ys s
  src_rep : ∀ s (w : m.W) (ξ : PlaneCoord → T.E),
    m.src.rel w ξ → (src s).rel (Φ s w) (fun y => F.σ s y (ξ y))
  tgt_rep : ∀ s (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    m.tgt.rel w η → (tgt s).rel (Ψ s w) (fun y => (F.σ s y : T.E →L[ℝ] T.E).comp (η y))
  gaugeW : m.W ≃L[ℝ] m.W
  gaugeY : m.Y ≃L[ℝ] m.Y
  entry_rep' : ∀ (w : m.W) (ξ : PlaneCoord → T.E),
    m.src.rel w ξ → (src 1).rel (Φ 1 (gaugeW w)) ξ
  exit_rep' : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    m.tgt.rel w η → (tgt 1).rel (Ψ 1 (gaugeY w)) η
  op_zero : conjugated (op 0) (Φ 0).symm (Ψ 0).symm =
    conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y)
  op_one : conjugated (op 1) (Φ 1).symm (Ψ 1).symm =
    conjugated m.op gaugeW gaugeY

attribute [instance] UnitaryLoopModels.normedWs UnitaryLoopModels.spaceWs
  UnitaryLoopModels.normedYs UnitaryLoopModels.spaceYs

/-- A bundled choice of source/target Banach models and linearized Fredholm operator at a single
`FloerOperatorDatum`. Bundling avoids nested `Classical.choose` chains. -/
private structure StageModel (x : FloerOperatorDatum) : Type 1 where
  W : Type
  normedW : NormedAddCommGroup W
  spaceW : NormedSpace ℝ W
  Y : Type
  normedY : NormedAddCommGroup Y
  spaceY : NormedSpace ℝ Y
  src : FloerSourceModel x W
  tgt : FloerTargetModel x Y
  op : W →L[ℝ] Y
  models : IsFloerLinearizationOn src tgt op
  fred : fredholmCondition op

attribute [instance] StageModel.normedW StageModel.spaceW StageModel.normedY StageModel.spaceY

private lemma stageModel_nonempty (x : FloerOperatorDatum) : Nonempty (StageModel x) := by
  obtain ⟨c⟩ := Norm.floerNormChoice_nonempty x.raw
  obtain ⟨W, _, _, _, ms, _⟩ := exists_sourceModel (x := x) c
  obtain ⟨Y, _, _, _, mt, _⟩ := exists_targetModel (x := x) c
  obtain ⟨_, _, op, hop, hfred⟩ := FloerDerivative.onModels x W Y ms mt
  exact ⟨⟨W, inferInstance, inferInstance, Y, inferInstance, inferInstance, ms, mt, op, hop, hfred⟩⟩

private def chooseStageModel (x : FloerOperatorDatum) : StageModel x :=
  Classical.choice (stageModel_nonempty x)

private lemma source_rel_cast_inv {x₁ x₂ : FloerOperatorDatum} (h : x₁ = x₂)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ms : FloerSourceModel x₂ W} {w : W} {ξ₁ : FloerAlong x₁.raw} {ξ₂ : FloerAlong x₂.raw}
    (hξ : HEq ξ₁ ξ₂) (hrel : (h.symm ▸ ms).rel w ξ₁) : ms.rel w ξ₂ := by
  subst h; cases hξ; exact hrel

private lemma target_rel_cast_inv {x₁ x₂ : FloerOperatorDatum} (h : x₁ = x₂)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {mt : FloerTargetModel x₂ Y} {w : Y} {η₁ : FloerForms x₁.raw} {η₂ : FloerForms x₂.raw}
    (hη : HEq η₁ η₂) (hrel : (h.symm ▸ mt).rel w η₁) : mt.rel w η₂ := by
  subst h; cases hη; exact hrel

/-- Construct `UnitaryLoopModels m F` from a `FloerSmoothEndFixedMapLoop` and a
`FloerPiecewiseUnitaryTransport`. -/
def buildUnitaryLoopModels {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) {endCut : ℝ}
    {u : unitInterval → FloerCylinderMap T p q}
    (hu : FloerSmoothEndFixedMapLoop m endCut u)
    (F : FloerPiecewiseUnitaryTransport m endCut u) :
    UnitaryLoopModels m F := by
  classical
  have hu0 : u 0 = m.stage.map := hu.1
  have hu1 : u 1 = m.stage.map := hu.2.1
  let hw : ∀ s : unitInterval, (u s).weighted k δ := hu.2.2.1.choose
  have hcont_st : @Continuous unitInterval (FloerStage T p q k δ m.R) inferInstance
      (FloerStage.standard T p q k δ m.R)
      (fun s => FloerStage.mk m.stage.path m.stage.small (u s) (hw s) m.stage.left m.stage.right) :=
    hu.2.2.1.choose_spec
  let st : unitInterval → FloerStage T p q k δ m.R :=
    fun s => FloerStage.mk m.stage.path m.stage.small (u s) (hw s) m.stage.left m.stage.right
  have hdata0 : (st 0).includeData.1 = m.stage.includeData.1 :=
    includeData_eq_of_eq (st 0) m.stage rfl hu0
  have hdata1 : (st 1).includeData.1 = m.stage.includeData.1 :=
    includeData_eq_of_eq (st 1) m.stage rfl hu1
  have hst_eq : ∀ s : unitInterval,
      (st s).includeData.1 = floerDatum m.stage.path m.stage.small (u s) (hw s) := fun _ => rfl
  let M : ∀ s : unitInterval, StageModel (st s).includeData.1 :=
    fun s => chooseStageModel (st s).includeData.1
  let Ws : unitInterval → Type := fun s => (M s).W
  letI normedWs : ∀ s, NormedAddCommGroup (Ws s) := fun s => (M s).normedW
  letI spaceWs : ∀ s, NormedSpace ℝ (Ws s) := fun s => (M s).spaceW
  let Ys : unitInterval → Type := fun s => (M s).Y
  letI normedYs : ∀ s, NormedAddCommGroup (Ys s) := fun s => (M s).normedY
  letI spaceYs : ∀ s, NormedSpace ℝ (Ys s) := fun s => (M s).spaceY
  let src : ∀ s, FloerSourceModel (st s).includeData.1 (Ws s) := fun s => (M s).src
  let tgt : ∀ s, FloerTargetModel (st s).includeData.1 (Ys s) := fun s => (M s).tgt
  let op : ∀ s, Ws s →L[ℝ] Ys s := fun s => (M s).op
  have hmodels : ∀ s, IsFloerLinearizationOn (src s) (tgt s) (op s) := fun s => (M s).models
  have hfred : ∀ s, fredholmCondition (op s) := fun s => (M s).fred
  -- Cast m.src and m.tgt to (st 0).includeData.1
  let ms0 : FloerSourceModel (st 0).includeData.1 m.W := hdata0.symm ▸ m.src
  let mt0 : FloerTargetModel (st 0).includeData.1 m.Y := hdata0.symm ▸ m.tgt
  have hlin0 : IsFloerLinearizationOn ms0 mt0 m.op :=
    isFloerLinearizationOn_cast hdata0.symm m.models
  -- Build Φ s and Ψ s via Trivialization.exists_iso
  have hΦex : ∀ s : unitInterval,
      ∃ e : m.W ≃L[ℝ] Ws s, ∀ (w : m.W) (ξ : PlaneCoord → T.E),
        m.src.rel w ξ → (src s).rel (e w) (fun y => F.σ s y (ξ y)) := by
    intro s
    have h4k : 4 ≤ k := le_trans (by norm_num) m.stage.small.1
    obtain ⟨hfwd, hbwd⟩ := sigma_preserves_along m endCut u hw F hu0
      ms0.choice s (src s).choice k h4k le_rfl
    obtain ⟨e, he⟩ := exists_iso (source_controlled (x := (st 0).includeData.1) ms0.choice)
      (source_controlled (x := (st s).includeData.1) (src s).choice)
      (F.σ s) hfwd hbwd ms0.isRealization (src s).isRealization
    refine ⟨e, fun w ξ hξ => he w ξ (source_rel_cast hdata0.symm HEq.rfl hξ)⟩
  let Φ : ∀ s, m.W ≃L[ℝ] Ws s := fun s => (hΦex s).choose
  have hΦrep : ∀ s (w : m.W) (ξ : PlaneCoord → T.E),
      m.src.rel w ξ → (src s).rel (Φ s w) (fun y => F.σ s y (ξ y)) :=
    fun s => (hΦex s).choose_spec
  have hΨex : ∀ s : unitInterval,
      ∃ e : m.Y ≃L[ℝ] Ys s, ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        m.tgt.rel w η → (tgt s).rel (e w) (fun y => (F.σ s y : T.E →L[ℝ] T.E).comp (η y)) := by
    intro s
    have h4k' : 4 ≤ k - 1 := by have h := m.stage.small.1; omega
    obtain ⟨hfwd, hbwd⟩ := sigma_preserves_along m endCut u hw F hu0
      mt0.choice s (tgt s).choice (k - 1) h4k' (Nat.sub_le _ _)
    let A : PlaneCoord → ((PlaneCoord →L[ℝ] T.E) ≃L[ℝ] (PlaneCoord →L[ℝ] T.E)) :=
      fun y => (ContinuousLinearEquiv.refl ℝ PlaneCoord).arrowCongr (F.σ s y)
    have hA_apply : ∀ y L v, A y L v = F.σ s y (L v) := fun _ _ _ => rfl
    have hA_symm : ∀ y L v, (A y).symm L v = (F.σ s y).symm (L v) := fun _ _ _ => rfl
    have hf01 : ∀ η ∈ (targetSpace (x := (st 0).includeData.1) mt0.choice).sub,
        (fun y => A y (η y)) ∈ (targetSpace (x := (st s).includeData.1) (tgt s).choice).sub := by
      intro η hη
      obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := (st 0).includeData.1)).1 hη
      refine (mem_targetCarrier_iff (x := (st s).includeData.1)).2 ⟨?_, ?_, fun d => hfwd _ (hcomp d)⟩
      · filter_upwards [hper] with y hy
        refine ContinuousLinearMap.ext fun v => ?_
        rw [hA_apply, hA_apply, hy, F.σ_periodic]
      · filter_upwards [hanti] with y hy v
        have h' : η y (planeRot v) =
            -((m.stage.path.J (y 1)).endo (floerPoint (u 0) y) (η y v)) := hy v
        change F.σ s y (η y (planeRot v)) =
          -((m.stage.path.J (y 1)).endo (floerPoint (u s) y) (F.σ s y (η y v)))
        rw [h', map_neg, hu0]
        exact congrArg Neg.neg (F.σ_complex s y (η y v))
    have hf10 : ∀ η ∈ (targetSpace (x := (st s).includeData.1) (tgt s).choice).sub,
        (fun y => (A y).symm (η y)) ∈ (targetSpace (x := (st 0).includeData.1) mt0.choice).sub := by
      intro η hη
      obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := (st s).includeData.1)).1 hη
      refine (mem_targetCarrier_iff (x := (st 0).includeData.1)).2 ⟨?_, ?_, fun d => hbwd _ (hcomp d)⟩
      · filter_upwards [hper] with y hy
        refine ContinuousLinearMap.ext fun v => ?_
        rw [hA_symm, hA_symm, hy]
        refine (F.σ s y).injective ?_
        rw [(F.σ s y).apply_symm_apply, ← F.σ_periodic s y,
          (F.σ s (y + planeDir 0)).apply_symm_apply]
      · filter_upwards [hanti] with y hy v
        have h' : η y (planeRot v) =
            -((m.stage.path.J (y 1)).endo (floerPoint (u s) y) (η y v)) := hy v
        change (F.σ s y).symm (η y (planeRot v)) =
          -((m.stage.path.J (y 1)).endo (floerPoint (u 0) y) ((F.σ s y).symm (η y v)))
        refine (F.σ s y).injective ?_
        rw [(F.σ s y).apply_symm_apply, h', map_neg]
        refine congrArg Neg.neg ?_
        rw [hu0]
        have hc := F.σ_complex s y ((F.σ s y).symm (η y v))
        rw [(F.σ s y).apply_symm_apply] at hc
        exact hc.symm
    obtain ⟨e, he⟩ := exists_iso (target_controlled (x := (st 0).includeData.1) mt0.choice)
      (target_controlled (x := (st s).includeData.1) (tgt s).choice)
      A hf01 hf10 mt0.isRealization (tgt s).isRealization
    refine ⟨e, fun w η hη => ?_⟩
    have h := he w η (target_rel_cast hdata0.symm HEq.rfl hη)
    have heq : (fun y => A y (η y)) = fun y => (F.σ s y : T.E →L[ℝ] T.E).comp (η y) :=
      funext fun y => ContinuousLinearMap.ext fun v => rfl
    convert h using 1
  let Ψ : ∀ s, m.Y ≃L[ℝ] Ys s := fun s => (hΨex s).choose
  have hΨrep : ∀ s (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      m.tgt.rel w η → (tgt s).rel (Ψ s w) (fun y => (F.σ s y : T.E →L[ℝ] T.E).comp (η y)) :=
    fun s => (hΨex s).choose_spec
  -- Compare at s = 0 to get op_zero
  have hcmp0 :=
    FloerDerivative.comparison (st 0).includeData.1 m.W m.Y (Ws 0) (Ys 0)
      ms0 mt0 (src 0) (tgt 0) m.op (op 0) hlin0 (hmodels 0)
  let e₀ := hcmp0.choose
  let f₀ := hcmp0.choose_spec.choose
  have he₀ : ms0.Compares (src 0) e₀ := hcmp0.choose_spec.choose_spec.1
  have hf₀ : mt0.Compares (tgt 0) f₀ := hcmp0.choose_spec.choose_spec.2.1
  have hc₀ : ∀ x, op 0 (e₀ x) = f₀ (m.op x) := fun x => (hcmp0.choose_spec.choose_spec.2.2 x).symm
  have hΦ0_eq : Φ 0 = e₀ := by
    have hcmpΦ : ms0.Compares (src 0) (Φ 0) := fun w ξ hξ => by
      have h1 := hΦrep 0 w ξ (source_rel_cast_inv hdata0 HEq.rfl hξ)
      have h2 : (fun y => F.σ 0 y (ξ y)) = ξ := funext fun y => by rw [F.σ_zero y]; rfl
      rwa [h2] at h1
    obtain ⟨_, _, huniq⟩ := FloerModels.proved.2.2.1 (st 0).includeData.1 m.W (Ws 0) ms0 (src 0)
    exact (huniq (Φ 0) hcmpΦ).trans (huniq e₀ he₀).symm
  have hΨ0_eq : Ψ 0 = f₀ := by
    have hcmpΨ : mt0.Compares (tgt 0) (Ψ 0) := fun w η hη => by
      have h1 := hΨrep 0 w η (target_rel_cast_inv hdata0 HEq.rfl hη)
      have h2 : (fun y => (F.σ 0 y : T.E →L[ℝ] T.E).comp (η y)) = η :=
        funext fun y => ContinuousLinearMap.ext fun v => by rw [F.σ_zero y]; rfl
      rwa [h2] at h1
    obtain ⟨_, _, huniq⟩ := FloerModels.proved.2.2.2 (st 0).includeData.1 m.Y (Ys 0) mt0 (tgt 0)
    exact (huniq (Ψ 0) hcmpΨ).trans (huniq f₀ hf₀).symm
  have hop0 : conjugated (op 0) (Φ 0).symm (Ψ 0).symm =
      conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y) := by
    ext w
    change (Ψ 0).symm (op 0 (Φ 0 w)) = m.op w
    rw [hΦ0_eq, hΨ0_eq, hc₀, f₀.symm_apply_apply]
  -- Compare at s = 1 to build gaugeW, gaugeY and op_one
  let ms1 : FloerSourceModel (st 1).includeData.1 m.W := hdata1.symm ▸ m.src
  let mt1 : FloerTargetModel (st 1).includeData.1 m.Y := hdata1.symm ▸ m.tgt
  have hlin1 : IsFloerLinearizationOn ms1 mt1 m.op :=
    isFloerLinearizationOn_cast hdata1.symm m.models
  have hcmp1 :=
    FloerDerivative.comparison (st 1).includeData.1 m.W m.Y (Ws 1) (Ys 1)
      ms1 mt1 (src 1) (tgt 1) m.op (op 1) hlin1 (hmodels 1)
  let e₁ := hcmp1.choose
  let f₁ := hcmp1.choose_spec.choose
  have he₁ : ms1.Compares (src 1) e₁ := hcmp1.choose_spec.choose_spec.1
  have hf₁ : mt1.Compares (tgt 1) f₁ := hcmp1.choose_spec.choose_spec.2.1
  have hc₁ : ∀ x, op 1 (e₁ x) = f₁ (m.op x) := fun x => (hcmp1.choose_spec.choose_spec.2.2 x).symm
  let gaugeW : m.W ≃L[ℝ] m.W := e₁.trans (Φ 1).symm
  let gaugeY : m.Y ≃L[ℝ] m.Y := f₁.trans (Ψ 1).symm
  have hop1 : conjugated (op 1) (Φ 1).symm (Ψ 1).symm = conjugated m.op gaugeW gaugeY := by
    ext w
    change (Ψ 1).symm (op 1 (Φ 1 w)) = (Ψ 1).symm (f₁ (m.op (e₁.symm (Φ 1 w))))
    rw [← hc₁, e₁.apply_symm_apply]
  exact
    { hw := hw
      stage := st
      stage_eq := fun _ => rfl
      cont_stage := hcont_st
      Ws := Ws
      normedWs := normedWs
      spaceWs := spaceWs
      Ys := Ys
      normedYs := normedYs
      spaceYs := spaceYs
      src := src
      tgt := tgt
      op := op
      models := hmodels
      fred := hfred
      Φ := Φ
      Ψ := Ψ
      src_rep := hΦrep
      tgt_rep := hΨrep
      gaugeW := gaugeW
      gaugeY := gaugeY
      entry_rep' := fun w ξ hξ => by
        have h : Φ 1 (gaugeW w) = e₁ w := (Φ 1).apply_symm_apply (e₁ w)
        rw [h]
        exact he₁ w ξ (source_rel_cast hdata1.symm HEq.rfl hξ)
      exit_rep' := fun w η hη => by
        have h : Ψ 1 (gaugeY w) = f₁ w := (Ψ 1).apply_symm_apply (f₁ w)
        rw [h]
        exact hf₁ w η (target_rel_cast hdata1.symm HEq.rfl hη)
      op_zero := hop0
      op_one := hop1 }

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family

end
