import ImplicitAtlas.Specs.Full.EL.FloerTrivializationPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Transport.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
# Existence of a geometric local trivialization (C.13)

Pardon, arXiv:1309.2370v6, §C.13.2 and the proof of C.11.1.  The real transport near the diagonal
is the one of the complex pull-back transport at `s = 0`; the target transport is its complex
linear part.  The trivialization domain is open (sub-card) and multiplication by the transport
coefficients preserves the weighted section spaces (sub-card).  The isomorphisms of the Banach
models then follow from the closed graph theorem, applied through the comparison of two complete
seminorms on the same space of representatives.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Topology Manifold ContDiff

/-! ### Pointwise linear isomorphisms of two complete seminorms -/

section Push

variable {T₁ T₂ : Type} [AddCommGroup T₁] [Module ℝ T₁] [AddCommGroup T₂] [Module ℝ T₂]

/-- A complete seminormed space transported along a linear equivalence. -/
noncomputable def pushCarrier (S : Carrier T₁) (Φ : T₁ ≃ₗ[ℝ] T₂) : Carrier T₂ where
  sub := S.sub.comap (Φ.symm : T₂ →ₗ[ℝ] T₁)
  nrm t := S.nrm (Φ.symm t)
  nrm_add a ha b hb := by
    show S.nrm (Φ.symm (a + b)) ≤ S.nrm (Φ.symm a) + S.nrm (Φ.symm b)
    rw [_root_.map_add]
    exact S.nrm_add _ ha _ hb
  nrm_smul r a ha := by
    show S.nrm (Φ.symm (r • a)) = |r| * S.nrm (Φ.symm a)
    rw [_root_.map_smul]
    exact S.nrm_smul r _ ha
  complete f hf hn := by
    obtain ⟨g, hg, h⟩ := S.complete (fun n => Φ.symm (f n)) hf hn
    refine ⟨Φ g, ?_, h.congr fun N => ?_⟩
    · show Φ.symm (Φ g) ∈ S.sub
      rwa [Φ.symm_apply_apply]
    · show _ = S.nrm (Φ.symm (Φ g - ∑ i ∈ Finset.range N, f i))
      rw [_root_.map_sub, _root_.map_sum, Φ.symm_apply_apply]

theorem push_realization {S : Carrier T₁} (Φ : T₁ ≃ₗ[ℝ] T₂) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {rel : W → T₁ → Prop}
    (r : IsClassRealization W rel (S.sub : Set T₁) S.nrm) :
    IsClassRealization W (fun w t => rel w (Φ.symm t)) ((pushCarrier S Φ).sub : Set T₂)
      (pushCarrier S Φ).nrm where
  exists_rep w := by
    obtain ⟨s, hs⟩ := r.exists_rep w
    exact ⟨Φ s, by rwa [Φ.symm_apply_apply]⟩
  rep_mem w t h := r.rep_mem w _ h
  norm_rep w t h := r.norm_rep w _ h
  rel_add u v s t hu hv := by
    show rel (u + v) (Φ.symm (s + t))
    rw [_root_.map_add]
    exact r.rel_add _ _ _ _ hu hv
  rel_smul c w t h := by
    show rel (c • w) (Φ.symm (c • t))
    rw [_root_.map_smul]
    exact r.rel_smul c _ _ h
  surj t ht := r.surj _ ht
  unique u v t hu hv := r.unique _ _ _ hu hv

end Push

/-- The two properties of a complete seminorm of functions which give a closed comparison graph. -/
structure AEControlled {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Carrier (PlaneCoord → F)) : Prop where
  limit : ∀ f : ℕ → PlaneCoord → F, (∀ n, f n ∈ S.sub) → (∀ n, S.nrm (f n) ≤ (1 / 2 : ℝ) ^ n) →
    ∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0)
  null : ∀ f : PlaneCoord → F, (∀ᵐ y : PlaneCoord, f y = 0) → S.nrm f = 0

/-- Pointwise application of a field of linear isomorphisms. -/
noncomputable def mulEquiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : PlaneCoord → (F ≃L[ℝ] F)) :
    (PlaneCoord → F) ≃ₗ[ℝ] (PlaneCoord → F) where
  toFun f y := A y (f y)
  invFun f y := (A y).symm (f y)
  map_add' f g := funext fun y => map_add (A y) (f y) (g y)
  map_smul' c f := funext fun y => map_smul (A y) c (f y)
  left_inv f := funext fun y => (A y).symm_apply_apply (f y)
  right_inv f := funext fun y => (A y).apply_symm_apply (f y)

/-- A field of linear isomorphisms which carries one complete seminormed space of functions into
the other and back induces an isomorphism of their realizations. -/
theorem exists_iso {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S₁ S₂ : Carrier (PlaneCoord → F)} (c₁ : AEControlled S₁) (c₂ : AEControlled S₂)
    (A : PlaneCoord → (F ≃L[ℝ] F))
    (h12 : ∀ f ∈ S₁.sub, (fun y => A y (f y)) ∈ S₂.sub)
    (h21 : ∀ f ∈ S₂.sub, (fun y => (A y).symm (f y)) ∈ S₁.sub)
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂]
    [NormedSpace ℝ W₂] {rel₁ : W₁ → (PlaneCoord → F) → Prop}
    {rel₂ : W₂ → (PlaneCoord → F) → Prop}
    (r₁ : IsClassRealization W₁ rel₁ (S₁.sub : Set (PlaneCoord → F)) S₁.nrm)
    (r₂ : IsClassRealization W₂ rel₂ (S₂.sub : Set (PlaneCoord → F)) S₂.nrm) :
    ∃ e : W₁ ≃L[ℝ] W₂, ∀ w t, rel₁ w t → rel₂ (e w) (fun y => A y (t y)) := by
  set Φ := mulEquiv A with hΦ
  have hs : (pushCarrier S₁ Φ).sub = S₂.sub := by
    ext g
    constructor
    · intro hg
      have h := h12 _ (show Φ.symm g ∈ S₁.sub from hg)
      have e : (fun y => A y (Φ.symm g y)) = g := Φ.apply_symm_apply g
      rwa [e] at h
    · exact fun hg => h21 g hg
  have g1 : ∀ (f : ℕ → PlaneCoord → F) (z : PlaneCoord → F),
      (∀ n, f n ∈ (pushCarrier S₁ Φ).sub) → z ∈ (pushCarrier S₁ Φ).sub →
      (∀ n, (pushCarrier S₁ Φ).nrm (f n) ≤ (1 / 2 : ℝ) ^ n) →
      (∀ n, S₂.nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) → S₂.nrm z = 0 := by
    intro f z hf hz hn1 hn2
    refine c₂.null z ?_
    have a := c₁.limit (fun n => Φ.symm (f n)) hf hn1
    have hfz : ∀ n, f n - z ∈ S₂.sub := fun n => by
      rw [← hs]
      exact sub_mem (hf n) hz
    have b := c₂.limit (fun n => f n - z) hfz hn2
    filter_upwards [a, b] with y ha hb
    have ha' : Tendsto (fun n => f n y) atTop (𝓝 0) := by
      have h := ((A y).continuous.tendsto 0).comp ha
      rw [map_zero] at h
      exact h.congr fun n => (A y).apply_symm_apply (f n y)
    have h := ha'.sub hb
    simp only [Pi.sub_apply, sub_sub_cancel, sub_zero] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have g2 : ∀ (f : ℕ → PlaneCoord → F) (z : PlaneCoord → F),
      (∀ n, f n ∈ S₂.sub) → z ∈ S₂.sub → (∀ n, S₂.nrm (f n) ≤ (1 / 2 : ℝ) ^ n) →
      (∀ n, (pushCarrier S₁ Φ).nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) →
      (pushCarrier S₁ Φ).nrm z = 0 := by
    intro f z hf hz hn1 hn2
    refine c₁.null (Φ.symm z) ?_
    have a := c₂.limit f hf hn1
    have hfz : ∀ n, Φ.symm (f n - z) ∈ S₁.sub := fun n => by
      have h : f n - z ∈ (pushCarrier S₁ Φ).sub := by
        rw [hs]
        exact sub_mem (hf n) hz
      exact h
    have b := c₁.limit (fun n => Φ.symm (f n - z)) hfz hn2
    filter_upwards [a, b] with y ha hb
    have ha' : Tendsto (fun n => (A y).symm (f n y)) atTop (𝓝 0) := by
      have h := ((A y).symm.continuous.tendsto 0).comp ha
      rwa [map_zero] at h
    have h := ha'.sub hb
    have e : ∀ n, (A y).symm (f n y) - Φ.symm (f n - z) y = Φ.symm z y := by
      intro n
      show (A y).symm (f n y) - (A y).symm (f n y - z y) = (A y).symm (z y)
      rw [map_sub, sub_sub_cancel]
    simp only [e, sub_zero] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  obtain ⟨e, he, -⟩ := Carrier.existsUnique_compare (S₁ := pushCarrier S₁ Φ) (S₂ := S₂) hs g1 g2
    (push_realization Φ r₁) r₂
  refine ⟨e, fun w t ht => ?_⟩
  refine he w (Φ t) ?_
  rwa [Φ.symm_apply_apply]

/-! ### The source and target seminorms -/

variable {x : FloerOperatorDatum}

theorem source_controlled (c : FloerNormChoice x.raw) : AEControlled (sourceSpace c) where
  limit f hf hn := (Model.Seminorm.alongSeminorm x c x.raw.k).2.2.2 f hf hn
  null _ h := alongNorm_eq_zero h

theorem target_controlled (c : FloerNormChoice x.raw) : AEControlled (targetSpace c) where
  limit f hf hn := by
    have h : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
        Tendsto (fun n => component x d (f n) y) atTop (𝓝 0) := fun d =>
      (Model.Seminorm.alongSeminorm x c (x.raw.k - 1)).2.2.2 (fun n => component x d (f n))
        (fun n => (mem_targetCarrier_iff.1 (hf n)).2.2 d)
        (fun n => (targetNorm_component c (f n) d).trans (hn n))
    filter_upwards [ae_all_iff.2 h] with y hy
    refine squeeze_zero_norm (fun n => norm_le_components (f n y)) ?_
    have h' := tendsto_finset_sum (Finset.univ : Finset (Fin 2)) fun d _ =>
      (show Tendsto (fun n => ‖f n y (planeDir d)‖) atTop (𝓝 0) from by
        have := (hy d).norm
        rwa [norm_zero] at this)
    rwa [Finset.sum_const_zero] at h'
  null f h := by
    show c.targetNorm f = 0
    unfold FloerNormChoice.targetNorm
    refine Finset.sum_eq_zero fun d _ => alongNorm_eq_zero ?_
    filter_upwards [h] with y hy
    rw [hy]
    rfl

/-! ### Invertible endomorphisms -/

section Units

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The isomorphism given by an invertible endomorphism. -/
noncomputable def unitEquiv (L : V →L[ℝ] V) (h : IsUnit L) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.unitsEquiv ℝ V h.unit

theorem unitEquiv_apply (L : V →L[ℝ] V) (h : IsUnit L) (v : V) : unitEquiv L h v = L v := by
  show (h.unit : V →L[ℝ] V) v = L v
  rw [h.unit_spec]

theorem unitEquiv_symm_apply (L : V →L[ℝ] V) (h : IsUnit L) (v : V) :
    (unitEquiv L h).symm v = Ring.inverse L v := by
  show ((h.unit⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) v = Ring.inverse L v
  conv_rhs => rw [← h.unit_spec, Ring.inverse_unit]

theorem isUnit_coe (e : V ≃L[ℝ] V) : IsUnit (e : V →L[ℝ] V) :=
  ⟨(ContinuousLinearEquiv.unitsEquiv ℝ V).symm e, rfl⟩

theorem inverse_coe (e : V ≃L[ℝ] V) :
    Ring.inverse (e : V →L[ℝ] V) = (e.symm : V →L[ℝ] V) := by
  have h := Ring.inverse_unit ((ContinuousLinearEquiv.unitsEquiv ℝ V).symm e)
  exact h

theorem isUnit_of_injective [FiniteDimensional ℝ V] (L : V →L[ℝ] V) (h : Function.Injective L) :
    IsUnit L := by
  set e := (LinearEquiv.ofInjectiveEndo (L : V →ₗ[ℝ] V) h).toContinuousLinearEquiv
  have he : (e : V →L[ℝ] V) = L := by
    ext v
    rfl
  rw [← he]
  exact isUnit_coe e

end Units

/-! ### Coefficients in the charts of the target -/

section Chart

variable (F : FloerCylinderInput)

/-- The coordinate frame of the chart at `a` at a point of its source. -/
noncomputable def chartFrame (a : F.target.M) {m : F.target.M} (hm : m ∈ (extChartAt F.target.I a).source) :
    F.target.E ≃L[ℝ] F.target.E := by
  letI := F.target.σ.manifold
  refine ContinuousLinearEquiv.equivOfInverse (F.target.toCoords a m) (F.target.fromCoords a m)
    (fun u => ?_) fun v => ?_
  · exact Connection.fromCoords_toCoords F a
      (show m ∈ (chartAt F.target.B a).source by simpa using hm) u
  · have h := Connection.toCoords_fromCoords F a
      (show extChartAt F.target.I a m ∈ (F.localChart a).target from
        (extChartAt F.target.I a).map_source hm) v
    rw [(F.localChart a).left_inv hm] at h
    exact h

/-- The expression of a coefficient in the charts at `a` (source) and `b` (target). -/
noncomputable def chartCoeff (B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E))
    (a b : F.target.M) (z : ℝ × F.target.E × F.target.E) : F.target.E →L[ℝ] F.target.E :=
  let m₁ := (extChartAt F.target.I a).symm z.2.1
  let m₂ := (extChartAt F.target.I b).symm z.2.2
  (F.target.toCoords b m₂).comp ((B z.1 m₁ m₂).comp (F.target.fromCoords a m₁))

/-- The domain of the chart expression. -/
noncomputable def chartDom (O : Set (ℝ × F.target.M × F.target.M)) (a b : F.target.M) :
    Set (ℝ × F.target.E × F.target.E) :=
  {z | z.2.1 ∈ (extChartAt F.target.I a).target ∧ z.2.2 ∈ (extChartAt F.target.I b).target ∧
    (z.1, (extChartAt F.target.I a).symm z.2.1, (extChartAt F.target.I b).symm z.2.2) ∈ O}

/-- A coefficient which is smooth in all charts over `O`. -/
noncomputable def SmoothCoeff (O : Set (ℝ × F.target.M × F.target.M))
    (B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E)) : Prop :=
  ∀ a b : F.target.M, ContDiffOn ℝ ∞ (chartCoeff F B a b) (chartDom F O a b)

theorem isOpen_chartDom {O : Set (ℝ × F.target.M × F.target.M)} (hO : IsOpen O)
    (a b : F.target.M) : IsOpen (chartDom F O a b) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  set S : Set (ℝ × F.target.E × F.target.E) :=
    {z | z.2.1 ∈ (extChartAt F.target.I a).target ∧ z.2.2 ∈ (extChartAt F.target.I b).target}
    with hS
  have hSo : IsOpen S :=
    ((isOpen_extChartAt_target (I := F.target.I) a).preimage
      (continuous_fst.comp continuous_snd)).inter
    ((isOpen_extChartAt_target (I := F.target.I) b).preimage
      (continuous_snd.comp continuous_snd))
  have hg : ContinuousOn (fun z : ℝ × F.target.E × F.target.E =>
      (z.1, (extChartAt F.target.I a).symm z.2.1, (extChartAt F.target.I b).symm z.2.2)) S := by
    refine continuous_fst.continuousOn.prod (ContinuousOn.prod ?_ ?_)
    · exact (continuousOn_extChartAt_symm (I := F.target.I) a).comp
        (continuous_fst.comp continuous_snd).continuousOn fun z hz => hz.1
    · exact (continuousOn_extChartAt_symm (I := F.target.I) b).comp
        (continuous_snd.comp continuous_snd).continuousOn fun z hz => hz.2
  have e : chartDom F O a b = S ∩ (fun z : ℝ × F.target.E × F.target.E =>
      (z.1, (extChartAt F.target.I a).symm z.2.1, (extChartAt F.target.I b).symm z.2.2)) ⁻¹' O := by
    ext z
    simp only [chartDom, hS, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact hg.isOpen_inter_preimage hSo hO

/-- The chart expression is the conjugate of the coefficient by the coordinate frames. -/
theorem chartCoeff_eq (B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E))
    (a b : F.target.M) (s : ℝ) {m₁ m₂ : F.target.M}
    (h₁ : m₁ ∈ (extChartAt F.target.I a).source) (h₂ : m₂ ∈ (extChartAt F.target.I b).source) :
    chartCoeff F B a b (s, extChartAt F.target.I a m₁, extChartAt F.target.I b m₂) =
      (chartFrame F b h₂ : F.target.E →L[ℝ] F.target.E).comp
        ((B s m₁ m₂).comp ((chartFrame F a h₁).symm : F.target.E →L[ℝ] F.target.E)) := by
  have e₁ := (extChartAt F.target.I a).left_inv h₁
  have e₂ := (extChartAt F.target.I b).left_inv h₂
  have key : ∀ n₁ n₂ : F.target.M, n₁ = m₁ → n₂ = m₂ →
      (F.target.toCoords b n₂).comp ((B s n₁ n₂).comp (F.target.fromCoords a n₁)) =
        (F.target.toCoords b m₂).comp ((B s m₁ m₂).comp (F.target.fromCoords a m₁)) := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ e₁ e₂

/-- Invertibility of the coefficient is read in any pair of charts. -/
theorem isUnit_chartCoeff (B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E))
    (a b : F.target.M) (s : ℝ) {m₁ m₂ : F.target.M}
    (h₁ : m₁ ∈ (extChartAt F.target.I a).source) (h₂ : m₂ ∈ (extChartAt F.target.I b).source) :
    IsUnit (chartCoeff F B a b (s, extChartAt F.target.I a m₁, extChartAt F.target.I b m₂)) ↔
      IsUnit (B s m₁ m₂) := by
  rw [chartCoeff_eq F B a b s h₁ h₂]
  set e₁ := chartFrame F a h₁
  set e₂ := chartFrame F b h₂
  constructor
  · intro h
    have e : B s m₁ m₂ = (e₂.symm : F.target.E →L[ℝ] F.target.E) *
        (e₂ : F.target.E →L[ℝ] F.target.E).comp
          ((B s m₁ m₂).comp (e₁.symm : F.target.E →L[ℝ] F.target.E)) *
        (e₁ : F.target.E →L[ℝ] F.target.E) := by
      ext v
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [e]
    exact ((isUnit_coe e₂.symm).mul h).mul (isUnit_coe e₁)
  · intro h
    exact (isUnit_coe e₂).mul (h.mul (isUnit_coe e₁.symm))

/-- The inverse of a smooth coefficient with the two points exchanged. -/
noncomputable def invCoeff (B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E)) :
    ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E) :=
  fun s m₁ m₂ => Ring.inverse (B s m₂ m₁)

/-- The domain of the inverse coefficient. -/
noncomputable def invDom (O : Set (ℝ × F.target.M × F.target.M))
    (B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E)) :
    Set (ℝ × F.target.M × F.target.M) :=
  {t | (t.1, t.2.2, t.2.1) ∈ O ∧ IsUnit (B t.1 t.2.2 t.2.1)}

theorem isOpen_invDom {O : Set (ℝ × F.target.M × F.target.M)}
    {B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E)} (hO : IsOpen O)
    (hB : SmoothCoeff F O B) : IsOpen (invDom F O B) := by
  haveI := F.target.σ.finite
  haveI : CompleteSpace F.target.E := FiniteDimensional.complete ℝ _
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  refine isOpen_iff_forall_mem_open.2 fun t₀ ht₀ => ?_
  set a := t₀.2.1
  set b := t₀.2.2
  set W : Set (ℝ × F.target.M × F.target.M) :=
    {t | t.2.1 ∈ (extChartAt F.target.I a).source ∧ t.2.2 ∈ (extChartAt F.target.I b).source}
    with hW
  have hWo : IsOpen W :=
    ((isOpen_extChartAt_source (I := F.target.I) a).preimage
      (continuous_fst.comp continuous_snd)).inter
    ((isOpen_extChartAt_source (I := F.target.I) b).preimage
      (continuous_snd.comp continuous_snd))
  set g : ℝ × F.target.M × F.target.M → ℝ × F.target.E × F.target.E :=
    fun t => (t.1, extChartAt F.target.I b t.2.2, extChartAt F.target.I a t.2.1) with hg
  have hgc : ContinuousOn g W := by
    refine continuous_fst.continuousOn.prod (ContinuousOn.prod ?_ ?_)
    · exact (continuousOn_extChartAt (I := F.target.I) b).comp
        (continuous_snd.comp continuous_snd).continuousOn fun t ht => ht.2
    · exact (continuousOn_extChartAt (I := F.target.I) a).comp
        (continuous_fst.comp continuous_snd).continuousOn fun t ht => ht.1
  set V : Set (ℝ × F.target.E × F.target.E) :=
    chartDom F O b a ∩ chartCoeff F B b a ⁻¹' {L | IsUnit L} with hV
  have hVo : IsOpen V :=
    (hB b a).continuousOn.isOpen_inter_preimage (isOpen_chartDom F hO b a) Units.isOpen
  have key : ∀ t ∈ W, t ∈ invDom F O B ↔ g t ∈ V := by
    intro t ht
    have h1 := (extChartAt F.target.I a).left_inv ht.1
    have h2 := (extChartAt F.target.I b).left_inv ht.2
    have hd : g t ∈ chartDom F O b a ↔ (t.1, t.2.2, t.2.1) ∈ O := by
      constructor
      · intro h
        have h3 := h.2.2
        simp only [hg] at h3
        rwa [h1, h2] at h3
      · intro h
        refine ⟨(extChartAt F.target.I b).map_source ht.2,
          (extChartAt F.target.I a).map_source ht.1, ?_⟩
        simp only [hg]
        rwa [h1, h2]
    have hu := isUnit_chartCoeff F B b a t.1 ht.2 ht.1
    exact (and_congr hd hu).symm
  refine ⟨W ∩ g ⁻¹' V, fun t ht => (key t ht.1).2 ht.2, hgc.isOpen_inter_preimage hWo hVo,
    ?_⟩
  have h0 : t₀ ∈ W := ⟨mem_extChartAt_source _, mem_extChartAt_source _⟩
  exact ⟨h0, (key t₀ h0).1 ht₀⟩

theorem smooth_invCoeff {O : Set (ℝ × F.target.M × F.target.M)}
    {B : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E)} (hO : IsOpen O)
    (hB : SmoothCoeff F O B) : SmoothCoeff F (invDom F O B) (invCoeff F B) := by
  haveI := F.target.σ.finite
  haveI : CompleteSpace F.target.E := FiniteDimensional.complete ℝ _
  intro a b
  set sw : ℝ × F.target.E × F.target.E → ℝ × F.target.E × F.target.E :=
    fun z => (z.1, z.2.2, z.2.1) with hsw
  have hswS : ContDiff ℝ ∞ sw :=
    contDiff_fst.prod ((contDiff_snd.comp contDiff_snd).prod (contDiff_fst.comp contDiff_snd))
  have main : ∀ z ∈ chartDom F (invDom F O B) a b,
      sw z ∈ chartDom F O b a ∧ IsUnit (chartCoeff F B b a (sw z)) ∧
        chartCoeff F (invCoeff F B) a b z = Ring.inverse (chartCoeff F B b a (sw z)) := by
    rintro ⟨s, y₁, y₂⟩ ⟨hy₁, hy₂, hO', hu⟩
    set m₁ := (extChartAt F.target.I a).symm y₁ with hm₁
    set m₂ := (extChartAt F.target.I b).symm y₂ with hm₂
    have h₁ : m₁ ∈ (extChartAt F.target.I a).source := (extChartAt F.target.I a).map_target hy₁
    have h₂ : m₂ ∈ (extChartAt F.target.I b).source := (extChartAt F.target.I b).map_target hy₂
    have e₁ : extChartAt F.target.I a m₁ = y₁ := (extChartAt F.target.I a).right_inv hy₁
    have e₂ : extChartAt F.target.I b m₂ = y₂ := (extChartAt F.target.I b).right_inv hy₂
    have c := chartCoeff_eq F B b a s h₂ h₁
    have c' := chartCoeff_eq F (invCoeff F B) a b s h₁ h₂
    have cu := (isUnit_chartCoeff F B b a s h₂ h₁).2 hu
    rw [e₁, e₂] at c c' cu
    refine ⟨⟨hy₂, hy₁, hO'⟩, cu, ?_⟩
    show chartCoeff F (invCoeff F B) a b (s, y₁, y₂) =
      Ring.inverse (chartCoeff F B b a (s, y₂, y₁))
    set e₁' := chartFrame F a h₁
    set e₂' := chartFrame F b h₂
    set L := unitEquiv (B s m₂ m₁) hu with hL
    have hLc : (L : F.target.E →L[ℝ] F.target.E) = B s m₂ m₁ := by
      ext v
      exact unitEquiv_apply _ _ v
    set E := (e₂'.symm.trans (L.trans e₁')) with hE
    have hEc : chartCoeff F B b a (s, y₂, y₁) = (E : F.target.E →L[ℝ] F.target.E) := by
      rw [c, ← hLc]
      ext v
      rfl
    rw [c', hEc, inverse_coe]
    ext v
    show e₂' (Ring.inverse (B s m₂ m₁) (e₁'.symm v)) = e₂' (L.symm (e₁'.symm v))
    rw [hL, unitEquiv_symm_apply]
  have h : ContDiffOn ℝ ∞ (fun z => Ring.inverse (chartCoeff F B b a (sw z)))
      (chartDom F (invDom F O B) a b) := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := main z hz
    have hc : ContDiffAt ℝ ∞ (chartCoeff F B b a) (sw z) :=
      (hB b a).contDiffAt ((isOpen_chartDom F hO b a).mem_nhds h1)
    have hi := contDiffAt_ring_inverse ℝ (n := ∞) h2.unit
    rw [h2.unit_spec] at hi
    exact (hi.comp z (hc.comp z hswS.contDiffAt)).contDiffWithinAt
  exact h.congr fun z hz => (main z hz).2.2

end Chart

/-! ### The transport coefficients -/

section Transport

variable (F : FloerCylinderInput) (τ : FloerPullbackTransport F)

/-- The real transport at `s = 0`. -/
noncomputable def realCoeff : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E) :=
  fun _ m₁ m₂ => τ.map 0 m₁ m₂

/-- The set over which the transport is defined. -/
noncomputable def domSet : Set (ℝ × F.target.M × F.target.M) := {t | (t.2.1, t.2.2) ∈ τ.dom}

theorem isOpen_domSet : IsOpen (domSet F τ) := τ.isOpen_dom.preimage continuous_snd

theorem smooth_realCoeff : SmoothCoeff F (domSet F τ) (realCoeff F τ) := by
  intro a b
  have h := τ.smooth_map a b
  have hg : ContDiff ℝ ∞ (fun z : ℝ × F.target.E × F.target.E => ((0 : ℝ), z.2.1, z.2.2)) :=
    contDiff_const.prod
      ((contDiff_fst.comp contDiff_snd).prod (contDiff_snd.comp contDiff_snd))
  refine (h.comp hg.contDiffOn fun z hz => ⟨hz.1, hz.2.1, hz.2.2⟩).congr fun z hz => ?_
  have e := (extChartAt F.target.I a).right_inv hz.1
  have key : ∀ y : F.target.E, y = z.2.1 →
      F.target.fromCoords a ((extChartAt F.target.I a).symm z.2.1) =
        mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I a).symm y := by
    rintro _ rfl
    show mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I a).symm
      (extChartAt F.target.I a ((extChartAt F.target.I a).symm z.2.1)) = _
    rw [e]
  have k := key _ rfl
  unfold chartCoeff
  dsimp only
  rw [k]
  rfl

/-- The real transport of the geometric trivialization. -/
theorem transport_smooth :
    ∀ (z₁ z₂ : F.target.M), (z₁, z₂) ∈ τ.dom →
      ∀ (b₁ b₂ : F.target.M), z₁ ∈ (extChartAt F.target.I b₁).source →
        z₂ ∈ (extChartAt F.target.I b₂).source →
        ∃ (V₁ V₂ : Set F.target.E), IsOpen V₁ ∧ IsOpen V₂ ∧
          extChartAt F.target.I b₁ z₁ ∈ V₁ ∧ extChartAt F.target.I b₂ z₂ ∈ V₂ ∧
          ContDiffOn ℝ ∞
            (fun p : F.target.E × F.target.E =>
              let w₁ := (extChartAt F.target.I b₁).symm p.1
              let w₂ := (extChartAt F.target.I b₂).symm p.2
              (F.target.toCoords b₂ w₂).comp ((τ.map 0 w₁ w₂).comp (F.target.fromCoords b₁ w₁)))
            (V₁ ×ˢ V₂) := by
  intro z₁ z₂ hz b₁ b₂ h₁ h₂
  have hg : Continuous (fun p : F.target.E × F.target.E => ((0 : ℝ), p.1, p.2)) :=
    continuous_const.prod_mk (continuous_fst.prod_mk continuous_snd)
  have ho : IsOpen {p : F.target.E × F.target.E |
      ((0 : ℝ), p.1, p.2) ∈ chartDom F (domSet F τ) b₁ b₂} :=
    (isOpen_chartDom F (isOpen_domSet F τ) b₁ b₂).preimage hg
  have hmem : (extChartAt F.target.I b₁ z₁, extChartAt F.target.I b₂ z₂) ∈
      {p : F.target.E × F.target.E | ((0 : ℝ), p.1, p.2) ∈ chartDom F (domSet F τ) b₁ b₂} := by
    refine ⟨(extChartAt F.target.I b₁).map_source h₁, (extChartAt F.target.I b₂).map_source h₂,
      ?_⟩
    show ((extChartAt F.target.I b₁).symm (extChartAt F.target.I b₁ z₁),
      (extChartAt F.target.I b₂).symm (extChartAt F.target.I b₂ z₂)) ∈ τ.dom
    rw [(extChartAt F.target.I b₁).left_inv h₁, (extChartAt F.target.I b₂).left_inv h₂]
    exact hz
  obtain ⟨V₁, V₂, hV₁, hV₂, m₁, m₂, hsub⟩ := isOpen_prod_iff.1 ho _ _ hmem
  refine ⟨V₁, V₂, hV₁, hV₂, m₁, m₂, ?_⟩
  have hg' : ContDiff ℝ ∞ (fun p : F.target.E × F.target.E => ((0 : ℝ), p.1, p.2)) :=
    contDiff_const.prod (contDiff_fst.prod contDiff_snd)
  exact (smooth_realCoeff F τ b₁ b₂).comp hg'.contDiffOn fun p hp => hsub hp

/-- The diagonal transport. -/
theorem realCoeff_diag (s : ℝ) (m : F.target.M) :
    realCoeff F τ s m m = ContinuousLinearMap.id ℝ F.target.E :=
  τ.map_self 0 m

end Transport

/-! ### The complex linear part -/

section Complex

variable {T : FloerTarget} (J₀ J₁ : AlmostComplexStructure T.I T.M)
  (P : FloerRealTransport T)

theorem complexMap_apply (z₁ z₂ : T.M) (v : T.E) :
    P.complexMap J₀ J₁ z₁ z₂ v = (1 / 2 : ℝ) •
      (P.map z₁ z₂ v - (show T.E from J₁.endo z₂ (P.map z₁ z₂ (J₀.endo z₁ v)))) := rfl

/-- The complex linear part intertwines the complex structures. -/
theorem complexMap_J (z₁ z₂ : T.M) (v : T.E) :
    P.complexMap J₀ J₁ z₁ z₂ (J₀.endo z₁ v) =
      J₁.endo z₂ (P.complexMap J₀ J₁ z₁ z₂ v) := by
  set A : T.E →L[ℝ] T.E := J₀.endo z₁ with hA
  set B : T.E →L[ℝ] T.E := J₁.endo z₂ with hB
  set M : T.E →L[ℝ] T.E := P.map z₁ z₂
  have hAA : ∀ w, A (A w) = -w := J₀.sq z₁
  have hBB : ∀ w, B (B w) = -w := J₁.sq z₂
  show (1 / 2 : ℝ) • (M (A v) - B (M (A (A v)))) = B ((1 / 2 : ℝ) • (M v - B (M (A v))))
  rw [hAA, map_neg, map_neg, sub_neg_eq_add, _root_.map_smul, map_sub, hBB, sub_neg_eq_add,
    add_comm]

/-- On the diagonal the complex linear part of the identity is invertible for two compatible
complex structures. -/
theorem isUnit_complexMap_diag (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁)
    (z : T.M) : IsUnit (P.complexMap J₀ J₁ z z) := by
  haveI := T.σ.finite
  refine isUnit_of_injective _ fun v w h => ?_
  rw [← sub_eq_zero]
  have h0 : P.complexMap J₀ J₁ z z (v - w) = 0 := by rw [map_sub, h, sub_self]
  set u := v - w
  set A : T.E →L[ℝ] T.E := J₀.endo z with hA
  set B : T.E →L[ℝ] T.E := J₁.endo z with hB
  have hBB : ∀ w, B (B w) = -w := J₁.sq z
  have h2 : u - B (A u) = 0 := by
    have e : P.complexMap J₀ J₁ z z u = (1 / 2 : ℝ) • (u - B (A u)) := by
      show (1 / 2 : ℝ) • (P.map z z u - B (P.map z z (A u))) = _
      rw [P.map_diag]
      rfl
    rw [e] at h0
    exact (smul_eq_zero.1 h0).resolve_left (by norm_num)
  have h3 : B u = -(A u) := by
    conv_lhs => rw [sub_eq_zero.1 h2]
    exact hBB _
  by_contra hu
  have p0 : 0 < T.σ.omega z u (J₀.endo z u) := h₀.1 z u hu
  have p1 : 0 < T.σ.omega z u (J₁.endo z u) := h₁.1 z u hu
  have e : J₁.endo z u = -(J₀.endo z u) := h3
  rw [e, map_neg] at p1
  linarith

/-- The path of almost complex structures is constant far out. -/
theorem path_stationary {p q : FloerEnd T} (Q : FloerCylinderPath T p q) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ R', R ≤ R' →
      (∀ s, R' ≤ s → Q.J s = Q.J R') ∧ ∀ s, s ≤ -R' → Q.J s = Q.J (-R') := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 Q.atPlus
  obtain ⟨b, hb⟩ := eventually_atBot.1 Q.atMinus
  refine ⟨max 0 (max a (-b)), le_max_left _ _, fun R' hR => ?_⟩
  have h1 : a ≤ R' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have h2 : -b ≤ R' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have h3 : -R' ≤ b := by linarith
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [(ha s (le_trans h1 hs)).2, (ha R' h1).2]
  · rw [(hb s (le_trans hs h3)).2, (hb (-R') h3).2]

end Complex

/-! ### The complex coefficients in charts -/

section ComplexChart

variable (F : FloerCylinderInput) (τ : FloerPullbackTransport F)
  (P : FloerRealTransport F.target)
  (P₀ P₁ : FloerCylinderPath F.target F.p F.q)

/-- The complex linear transport from the path `P₀` to the path `P₁`. -/
noncomputable def complexCoeff : ℝ → F.target.M → F.target.M → (F.target.E →L[ℝ] F.target.E) :=
  fun s m₁ m₂ => P.complexMap (P₀.J s) (P₁.J s) m₁ m₂

private theorem smooth_complexAt (Q : FloerCylinderPath F.target F.p F.q)
    (hQ : Q.admissible F.k F.δ) (a : F.target.M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E =>
      (⟨F.target, F.p, F.q, Q, F.map, F.k, F.δ, hQ⟩ : FloerCylinderInput).complexAt p.1 a p.2)
      (univ ×ˢ (extChartAt F.target.I a).target) := by
  haveI := F.target.σ.finite
  exact contDiffOn_clm_apply.2 fun w =>
    Connection.contDiffOn_complexAt_apply ⟨F.target, F.p, F.q, Q, F.map, F.k, F.δ, hQ⟩ a w

theorem smooth_complexCoeff (hP : ∀ m₁ m₂, P.map m₁ m₂ = τ.map 0 m₁ m₂)
    (h₀ : P₀.admissible F.k F.δ) (h₁ : P₁.admissible F.k F.δ) :
    SmoothCoeff F (domSet F τ) (complexCoeff F P P₀ P₁) := by
  intro a b
  have hK := smooth_realCoeff F τ a b
  have hJ₀ := smooth_complexAt F P₀ h₀ a
  have hJ₁ := smooth_complexAt F P₁ h₁ b
  have m₀ : ContDiffOn ℝ ∞ (fun z : ℝ × F.target.E × F.target.E =>
      (⟨F.target, F.p, F.q, P₀, F.map, F.k, F.δ, h₀⟩ : FloerCylinderInput).complexAt z.1 a z.2.1)
      (chartDom F (domSet F τ) a b) :=
    hJ₀.comp (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
      fun z hz => ⟨mem_univ _, hz.1⟩
  have m₁ : ContDiffOn ℝ ∞ (fun z : ℝ × F.target.E × F.target.E =>
      (⟨F.target, F.p, F.q, P₁, F.map, F.k, F.δ, h₁⟩ : FloerCylinderInput).complexAt z.1 b z.2.2)
      (chartDom F (domSet F τ) a b) :=
    hJ₁.comp (contDiff_fst.prod (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun z hz => ⟨mem_univ _, hz.2.1⟩
  refine ((hK.sub (m₁.clm_comp (hK.clm_comp m₀))).const_smul (1 / 2 : ℝ)).congr fun z hz => ?_
  obtain ⟨s, y₁, y₂⟩ := z
  obtain ⟨hy₁, hy₂, -⟩ := hz
  set n₁ := (extChartAt F.target.I a).symm y₁ with hn₁
  set n₂ := (extChartAt F.target.I b).symm y₂ with hn₂
  have s₁ : n₁ ∈ (extChartAt F.target.I a).source := (extChartAt F.target.I a).map_target hy₁
  have s₂ : n₂ ∈ (extChartAt F.target.I b).source := (extChartAt F.target.I b).map_target hy₂
  have e₁ : extChartAt F.target.I a n₁ = y₁ := (extChartAt F.target.I a).right_inv hy₁
  have e₂ : extChartAt F.target.I b n₂ = y₂ := (extChartAt F.target.I b).right_inv hy₂
  have c := chartCoeff_eq F (complexCoeff F P P₀ P₁) a b s s₁ s₂
  have c' := chartCoeff_eq F (realCoeff F τ) a b s s₁ s₂
  rw [e₁, e₂] at c c'
  set f₁ := chartFrame F a s₁ with hf₁
  set f₂ := chartFrame F b s₂ with hf₂
  have j₀ : (⟨F.target, F.p, F.q, P₀, F.map, F.k, F.δ, h₀⟩ : FloerCylinderInput).complexAt s a y₁
      = (f₁ : F.target.E →L[ℝ] F.target.E).comp
        (((P₀.J s).endo n₁ : F.target.E →L[ℝ] F.target.E).comp
          (f₁.symm : F.target.E →L[ℝ] F.target.E)) := by
    have key : ∀ y : F.target.E, y = y₁ →
        (f₁.symm : F.target.E →L[ℝ] F.target.E) =
          mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I a).symm y := by
      rintro _ rfl
      show mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I a).symm
        (extChartAt F.target.I a n₁) = _
      rw [e₁]
    have k := key _ rfl
    rw [k]
    rfl
  have j₁ : (⟨F.target, F.p, F.q, P₁, F.map, F.k, F.δ, h₁⟩ : FloerCylinderInput).complexAt s b y₂
      = (f₂ : F.target.E →L[ℝ] F.target.E).comp
        (((P₁.J s).endo n₂ : F.target.E →L[ℝ] F.target.E).comp
          (f₂.symm : F.target.E →L[ℝ] F.target.E)) := by
    have key : ∀ y : F.target.E, y = y₂ →
        (f₂.symm : F.target.E →L[ℝ] F.target.E) =
          mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I b).symm y := by
      rintro _ rfl
      show mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I b).symm
        (extChartAt F.target.I b n₂) = _
      rw [e₂]
    have k := key _ rfl
    rw [k]
    rfl
  dsimp only [Pi.smul_apply, Pi.sub_apply]
  rw [c, c', j₀, j₁]
  refine ContinuousLinearMap.ext fun v => ?_
  set K₀ : F.target.E →L[ℝ] F.target.E := (P₀.J s).endo n₁
  set K₁ : F.target.E →L[ℝ] F.target.E := (P₁.J s).endo n₂
  show f₂ (complexCoeff F P P₀ P₁ s n₁ n₂ (f₁.symm v)) = (1 / 2 : ℝ) •
    (f₂ (τ.map 0 n₁ n₂ (f₁.symm v)) -
      f₂ (K₁ (f₂.symm (f₂ (τ.map 0 n₁ n₂ (f₁.symm (f₁ (K₀ (f₁.symm v)))))))))
  rw [f₂.symm_apply_apply, f₁.symm_apply_apply]
  show f₂ ((1 / 2 : ℝ) • (P.map n₁ n₂ (f₁.symm v) - K₁ (P.map n₁ n₂ (K₀ (f₁.symm v))))) = _
  rw [_root_.map_smul, _root_.map_sub]
  simp only [hP]
  rfl

end ComplexChart

/-! ### The trivialization -/

section Slice

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The data of the trivialization at one parameter. -/
structure Slice (P : FloerRealTransport T) (x₀ x : FloerParameterFiber T p q k δ) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m₀ : FloerSourceModel x₀.1 W) (n₀ : FloerTargetModel x₀.1 Y) : Type 1 where
  (V : Type)
  [nV : NormedAddCommGroup V]
  [sV : NormedSpace ℝ V]
  (Z : Type)
  [nZ : NormedAddCommGroup Z]
  [sZ : NormedSpace ℝ Z]
  ms : FloerSourceModel x.1 V
  mt : FloerTargetModel x.1 Z
  σs : PlaneCoord → (x₀.1.raw.target.E ≃L[ℝ] x.1.raw.target.E)
  σt : PlaneCoord → (x₀.1.raw.target.E ≃L[ℝ] x.1.raw.target.E)
  es : W ≃L[ℝ] V
  et : Y ≃L[ℝ] Z
  src_rep : ∀ (w : W) (ξ : FloerAlong x₀.1.raw), m₀.rel w ξ →
    ms.rel (es w) (floerTransportSection σs ξ)
  tgt_rep : ∀ (w : Y) (η : FloerForms x₀.1.raw), n₀.rel w η →
    mt.rel (et w) (floerTransportForm σt η)
  src_eq : ∀ (y : PlaneCoord) (v : x₀.1.raw.target.E),
    x.targetEquiv (σs y v) =
      P.map (x₀.castMap.outward true y) (x.castMap.outward true y) (x₀.targetEquiv v)
  tgt_eq : ∀ (y : PlaneCoord) (v : x₀.1.raw.target.E),
    x.targetEquiv (σt y v) =
      P.complexMap (x₀.castPath.J (y 1)) (x.castPath.J (y 1))
        (x₀.castMap.outward true y) (x.castMap.outward true y) (x₀.targetEquiv v)
  hs : SameNormChoiceData x₀ x m₀.choice ms.choice
  ht : SameNormChoiceData x₀ x n₀.choice mt.choice

end Slice

private theorem outward_shift {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (y : PlaneCoord) : u.outward true (y + planeDir 0) = u.outward true y :=
  FloerEndMap.Tube.outward_periodic u true y

private theorem shift_one (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by
  show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
  simp [planeDir]

theorem proved : FloerGeometricTrivializationExists := by
  intro T p q k δ x₀
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  obtain ⟨⟨⟨T', p', q', P₀, u₀, k', δ', small₀⟩, w₀⟩, hT, hp, hq, hk, hδ⟩ := x₀
  dsimp only at hT hp hq hk hδ
  subst T
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  subst k
  subst δ
  set F : FloerCylinderInput := ⟨T', p', q', P₀, u₀, k', δ', small₀⟩ with hF
  haveI := T'.σ.finite
  obtain ⟨τ⟩ := FloerOperatorFredholm.Approximation.Perturbation.Transport.proved F
  obtain ⟨c₀⟩ := Norm.floerNormChoice_nonempty F
  let P : FloerRealTransport T' :=
    { diagNbhd := τ.dom
      isOpen_diagNbhd := τ.isOpen_dom
      diag_mem := τ.diag_mem
      map := fun m₁ m₂ => τ.map 0 m₁ m₂
      map_diag := fun m => τ.map_self 0 m
      smooth_in_charts := transport_smooth F τ }
  set x₀ : FloerParameterFiber T' p' q' k' δ' :=
    ⟨⟨F, w₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ with hx₀
  set U : Set (FloerParameterFiber T' p' q' k' δ') := floerTrivializationDomain x₀ P c₀ with hU
  have hUo : IsOpen U := Open.proved T' p' q' k' δ' x₀ P c₀
  have hmem₀ : x₀ ∈ U := by
    refine ⟨fun y => ⟨τ.diag_mem _, ?_, ?_⟩, fun j => (c₀.patch j).inPatch, fun b => c₀.inTube b⟩
    · have e : P.map (u₀.outward true y) (u₀.outward true y) =
          ContinuousLinearMap.id ℝ T'.E := P.map_diag _
      show IsUnit (P.map (u₀.outward true y) (u₀.outward true y))
      rw [e]
      exact isUnit_one
    · exact isUnit_complexMap_diag (P₀.J (y 1)) (P₀.J (y 1)) P (P₀.compatible _)
        (P₀.compatible _) _
  obtain ⟨W, iW₁, iW₂, iW₃, m₀, hm₀⟩ := exists_sourceModel (x := x₀.1) c₀
  obtain ⟨Y, iY₁, iY₂, iY₃, n₀, hn₀⟩ := exists_targetModel (x := x₀.1) c₀
  have hslice : ∀ x : U, Nonempty (Slice P x₀ x.1 m₀ n₀) := by
    rintro ⟨⟨⟨⟨T₁, p₁, q₁, P₁, u₁, k₁, δ₁, small₁⟩, w₁⟩, hT₁, hp₁, hq₁, hk₁, hδ₁⟩, hx⟩
    dsimp only at hT₁ hp₁ hq₁ hk₁ hδ₁
    subst T₁
    have ep : p₁ = p' := eq_of_heq hp₁
    have eq' : q₁ = q' := eq_of_heq hq₁
    subst p₁
    subst q₁
    subst k₁
    subst δ₁
    obtain ⟨hdom, hpatch, htube⟩ := hx
    set F₁ : FloerCylinderInput := ⟨T', p', q', P₁, u₁, k', δ', small₁⟩ with hF₁
    let c₁ : FloerNormChoice F₁ :=
      { cut := c₀.cut
        zero_le_cut := c₀.zero_le_cut
        tube := c₀.tube
        inTube := htube
        m := c₀.m
        patch := fun j =>
          { base := (c₀.patch j).base
            dim := (c₀.patch j).dim
            frame := (c₀.patch j).frame
            region := (c₀.patch j).region
            isOpen_region := (c₀.patch j).isOpen_region
            isCompact_closure := (c₀.patch j).isCompact_closure
            inPatch := hpatch j }
        covers := c₀.covers }
    set d₁ : FloerOperatorDatum := ⟨F₁, w₁⟩ with hd₁
    obtain ⟨V, iV₁, iV₂, -, ms, hms⟩ := exists_sourceModel (x := d₁) c₁
    obtain ⟨Z, iZ₁, iZ₂, -, mt, hmt⟩ := exists_targetModel (x := d₁) c₁
    -- the transports at this parameter
    have hu : ∀ y : PlaneCoord, IsUnit (P.map (u₀.outward true y) (u₁.outward true y)) :=
      fun y => (hdom y).2.1
    have hv : ∀ y : PlaneCoord, IsUnit (P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y)) := fun y => (hdom y).2.2
    set σs : PlaneCoord → (T'.E ≃L[ℝ] T'.E) := fun y => unitEquiv _ (hu y) with hσs
    set σt : PlaneCoord → (T'.E ≃L[ℝ] T'.E) := fun y => unitEquiv _ (hv y) with hσt
    have σs_apply : ∀ y v, σs y v = P.map (u₀.outward true y) (u₁.outward true y) v :=
      fun y v => unitEquiv_apply _ _ v
    have σs_symm : ∀ y v, (σs y).symm v =
        Ring.inverse (P.map (u₀.outward true y) (u₁.outward true y)) v :=
      fun y v => unitEquiv_symm_apply _ _ v
    have σt_apply : ∀ y v, σt y v = P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y) v := fun y v => unitEquiv_apply _ _ v
    have σt_symm : ∀ y v, (σt y).symm v = Ring.inverse (P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y)) v := fun y v => unitEquiv_symm_apply _ _ v
    -- periodicity
    have σs_per : ∀ y v, σs (y + planeDir 0) v = σs y v := by
      intro y v
      rw [σs_apply, σs_apply, outward_shift, outward_shift]
    have σt_per : ∀ y v, σt (y + planeDir 0) v = σt y v := by
      intro y v
      rw [σt_apply, σt_apply, outward_shift, outward_shift, shift_one]
    -- the coefficients
    have hsm := smooth_realCoeff F τ
    have hsmQ : SmoothCoeff F (domSet F τ) (complexCoeff F P P₀ P₁) :=
      smooth_complexCoeff F τ P P₀ P₁ (fun _ _ => rfl) small₀ small₁
    have hdiag : ∀ s z, (s, z, z) ∈ domSet F τ := fun _ z => τ.diag_mem z
    have hdiagR : ∀ s z, (s, z, z) ∈ invDom F (domSet F τ) (realCoeff F τ) := by
      intro s z
      refine ⟨τ.diag_mem z, ?_⟩
      show IsUnit (realCoeff F τ s z z)
      rw [realCoeff_diag]
      exact isUnit_one
    have hdiagQ : ∀ s z, (s, z, z) ∈ invDom F (domSet F τ) (complexCoeff F P P₀ P₁) := by
      intro s z
      exact ⟨τ.diag_mem z, isUnit_complexMap_diag (P₀.J s) (P₁.J s) P (P₀.compatible _)
        (P₁.compatible _) z⟩
    obtain ⟨R₀, -, hR₀⟩ := path_stationary P₀
    obtain ⟨R₁, -, hR₁⟩ := path_stationary P₁
    set R := max R₀ R₁ with hR
    have J₀st := hR₀ R (le_max_left _ _)
    have J₁st := hR₁ R (le_max_right _ _)
    have stQ : (∀ s, R ≤ s → complexCoeff F P P₀ P₁ s = complexCoeff F P P₀ P₁ R) ∧
        ∀ s, s ≤ -R → complexCoeff F P P₀ P₁ s = complexCoeff F P P₀ P₁ (-R) := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · funext m₁ m₂
        simp only [complexCoeff]
        rw [J₀st.1 s hs, J₁st.1 s hs]
      · funext m₁ m₂
        simp only [complexCoeff]
        rw [J₀st.2 s hs, J₁st.2 s hs]
    have h4k : 4 ≤ k' := le_trans (by norm_num) small₀.1
    have h4k' : 4 ≤ k' - 1 := by
      have h : 6 ≤ k' := small₀.1
      omega
    -- membership in the four directions
    have s01 : ∀ f ∈ (sourceSpace (x := x₀.1) c₀).sub,
        (fun y => σs y (f y)) ∈ (sourceSpace (x := d₁) c₁).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₀ P₁ small₀ small₁ u₀ u₁ w₀ w₁
        (domSet F τ) (isOpen_domSet F τ) hdiag (realCoeff F τ) hsm
        ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun y => (hdom y).1) c₀ c₁ k' h4k le_rfl f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => σs y (f y)) = fun y : PlaneCoord =>
          realCoeff F τ (y 1) (u₀.outward true y) (u₁.outward true y) (f y) :=
        funext fun y => σs_apply y (f y)
      rw [e]
      exact h
    have s10 : ∀ f ∈ (sourceSpace (x := d₁) c₁).sub,
        (fun y => (σs y).symm (f y)) ∈ (sourceSpace (x := x₀.1) c₀).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₁ P₀ small₁ small₀ u₁ u₀ w₁ w₀
        (invDom F (domSet F τ) (realCoeff F τ)) (isOpen_invDom F (isOpen_domSet F τ) hsm) hdiagR
        (invCoeff F (realCoeff F τ)) (smooth_invCoeff F (isOpen_domSet F τ) hsm)
        ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun y => ⟨(hdom y).1, hu y⟩) c₁ c₀ k' h4k le_rfl
        f hf.1 hf.2.1 hf.2.2
      have e : (fun y => (σs y).symm (f y)) = fun y : PlaneCoord =>
          invCoeff F (realCoeff F τ) (y 1) (u₁.outward true y) (u₀.outward true y) (f y) :=
        funext fun y => σs_symm y (f y)
      rw [e]
      exact h
    have t01 : ∀ f ∈ (componentSpace (x := x₀.1) c₀).sub,
        (fun y => σt y (f y)) ∈ (componentSpace (x := d₁) c₁).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₀ P₁ small₀ small₁ u₀ u₁ w₀ w₁
        (domSet F τ) (isOpen_domSet F τ) hdiag (complexCoeff F P P₀ P₁) hsmQ
        ⟨R, stQ.1, stQ.2⟩ (fun y => (hdom y).1) c₀ c₁ (k' - 1) h4k' (Nat.sub_le _ _) f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => σt y (f y)) = fun y : PlaneCoord =>
          complexCoeff F P P₀ P₁ (y 1) (u₀.outward true y) (u₁.outward true y) (f y) :=
        funext fun y => σt_apply y (f y)
      rw [e]
      exact h
    have t10 : ∀ f ∈ (componentSpace (x := d₁) c₁).sub,
        (fun y => (σt y).symm (f y)) ∈ (componentSpace (x := x₀.1) c₀).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₁ P₀ small₁ small₀ u₁ u₀ w₁ w₀
        (invDom F (domSet F τ) (complexCoeff F P P₀ P₁))
        (isOpen_invDom F (isOpen_domSet F τ) hsmQ) hdiagQ
        (invCoeff F (complexCoeff F P P₀ P₁)) (smooth_invCoeff F (isOpen_domSet F τ) hsmQ)
        ⟨R, fun s hs => by unfold invCoeff; rw [stQ.1 s hs],
          fun s hs => by unfold invCoeff; rw [stQ.2 s hs]⟩
        (fun y => ⟨(hdom y).1, hv y⟩) c₁ c₀ (k' - 1) h4k' (Nat.sub_le _ _) f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => (σt y).symm (f y)) = fun y : PlaneCoord =>
          invCoeff F (complexCoeff F P P₀ P₁) (y 1) (u₁.outward true y) (u₀.outward true y)
            (f y) :=
        funext fun y => σt_symm y (f y)
      rw [e]
      exact h
    -- the source isomorphism
    have r₀ : IsClassRealization W m₀.rel
        ((sourceSpace (x := x₀.1) c₀).sub : Set (PlaneCoord → T'.E))
        (sourceSpace (x := x₀.1) c₀).nrm := by
      have h := m₀.isRealization
      rw [hm₀] at h
      exact h
    have r₁ : IsClassRealization V ms.rel
        ((sourceSpace (x := d₁) c₁).sub : Set (PlaneCoord → T'.E))
        (sourceSpace (x := d₁) c₁).nrm := by
      have h := ms.isRealization
      rw [hms] at h
      exact h
    obtain ⟨es, hes⟩ := exists_iso (source_controlled (x := x₀.1) c₀)
      (source_controlled (x := d₁) c₁) σs s01 s10 r₀ r₁
    -- the target isomorphism
    have q₀ : IsClassRealization Y n₀.rel
        ((targetSpace (x := x₀.1) c₀).sub : Set (PlaneCoord → (PlaneCoord →L[ℝ] T'.E)))
        (targetSpace (x := x₀.1) c₀).nrm := by
      have h := n₀.isRealization
      rw [hn₀] at h
      exact h
    have q₁ : IsClassRealization Z mt.rel
        ((targetSpace (x := d₁) c₁).sub : Set (PlaneCoord → (PlaneCoord →L[ℝ] T'.E)))
        (targetSpace (x := d₁) c₁).nrm := by
      have h := mt.isRealization
      rw [hmt] at h
      exact h
    set A : PlaneCoord → ((PlaneCoord →L[ℝ] T'.E) ≃L[ℝ] (PlaneCoord →L[ℝ] T'.E)) :=
      fun y => (ContinuousLinearEquiv.refl ℝ PlaneCoord).arrowCongr (σt y) with hA
    have A_apply : ∀ y L v, A y L v = σt y (L v) := fun _ _ _ => rfl
    have A_symm : ∀ y L v, (A y).symm L v = (σt y).symm (L v) := fun _ _ _ => rfl
    have f01 : ∀ η ∈ (targetSpace (x := x₀.1) c₀).sub,
        (fun y => A y (η y)) ∈ (targetSpace (x := d₁) c₁).sub := by
      intro η hη
      obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := x₀.1)).1 hη
      refine (mem_targetCarrier_iff (x := d₁)).2 ⟨?_, ?_, fun d => t01 _ (hcomp d)⟩
      · filter_upwards [hper] with y hy
        refine ContinuousLinearMap.ext fun v => ?_
        rw [A_apply, A_apply, hy, σt_per]
      · filter_upwards [hanti] with y hy v
        have h := hy v
        show σt y (η y (planeRot v)) =
          -((show T'.E →L[ℝ] T'.E from (P₁.J (y 1)).endo (u₁.outward true y))
            (σt y (η y v)))
        have h' : η y (planeRot v) =
            -((show T'.E →L[ℝ] T'.E from (P₀.J (y 1)).endo (u₀.outward true y)) (η y v)) := h
        rw [h', map_neg, σt_apply, σt_apply]
        exact congrArg Neg.neg (complexMap_J (P₀.J (y 1)) (P₁.J (y 1)) P _ _ _)
    have f10 : ∀ η ∈ (targetSpace (x := d₁) c₁).sub,
        (fun y => (A y).symm (η y)) ∈ (targetSpace (x := x₀.1) c₀).sub := by
      intro η hη
      obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := d₁)).1 hη
      refine (mem_targetCarrier_iff (x := x₀.1)).2 ⟨?_, ?_, fun d => t10 _ (hcomp d)⟩
      · filter_upwards [hper] with y hy
        refine ContinuousLinearMap.ext fun v => ?_
        rw [A_symm, A_symm, hy]
        refine (σt y).injective ?_
        rw [(σt y).apply_symm_apply, ← σt_per, (σt (y + planeDir 0)).apply_symm_apply]
      · filter_upwards [hanti] with y hy v
        show (σt y).symm (η y (planeRot v)) =
          -((show T'.E →L[ℝ] T'.E from (P₀.J (y 1)).endo (u₀.outward true y))
            ((σt y).symm (η y v)))
        have h' : η y (planeRot v) =
            -((show T'.E →L[ℝ] T'.E from (P₁.J (y 1)).endo (u₁.outward true y)) (η y v)) := hy v
        refine (σt y).injective ?_
        rw [(σt y).apply_symm_apply, h', map_neg]
        refine congrArg Neg.neg ?_
        have j := complexMap_J (P₀.J (y 1)) (P₁.J (y 1)) P (u₀.outward true y)
          (u₁.outward true y) ((σt y).symm (η y v))
        rw [← σt_apply, ← σt_apply, (σt y).apply_symm_apply] at j
        exact j.symm
    obtain ⟨et, het⟩ := exists_iso (target_controlled (x := x₀.1) c₀)
      (target_controlled (x := d₁) c₁) A f01 f10 q₀ q₁
    have same : SameNormChoiceData x₀
        (⟨d₁, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ : FloerParameterFiber T' p' q' k' δ') c₀ c₁ :=
      ⟨rfl, fun _ => rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
    refine ⟨{
      V := V
      Z := Z
      ms := ms
      mt := mt
      σs := σs
      σt := σt
      es := es
      et := et
      src_rep := fun w ξ h => hes w ξ h
      tgt_rep := fun w η h => ?_
      src_eq := fun y v => σs_apply y v
      tgt_eq := fun y v => σt_apply y v
      hs := ?_
      ht := ?_ }⟩
    · have e : floerTransportForm (x₀ := x₀.1) (x := d₁) σt η = fun y => A y (η y) :=
        funext fun _ => ContinuousLinearMap.ext fun _ => rfl
      exact e ▸ het w η h
    · rw [hm₀, hms]
      exact same
    · rw [hn₀, hmt]
      exact same
  have f : ∀ x : U, Slice P x₀ x.1 m₀ n₀ := fun x => Classical.choice (hslice x)
  refine ⟨U, hUo, hmem₀, ⟨?_⟩⟩
  exact
    { W := W
      Y := Y
      toTrivialization :=
        { srcRef := m₀
          tgtRef := n₀
          Ws := fun x => (f x).V
          normedWs := fun x => (f x).nV
          spaceWs := fun x => (f x).sV
          Ys := fun x => (f x).Z
          normedYs := fun x => (f x).nZ
          spaceYs := fun x => (f x).sZ
          srcModel := fun x => (f x).ms
          tgtModel := fun x => (f x).mt
          srcTransport := fun x => (f x).σs
          tgtTransport := fun x => (f x).σt
          srcIso := fun x => (f x).es
          tgtIso := fun x => (f x).et
          src_rep := fun x => (f x).src_rep
          tgt_rep := fun x => (f x).tgt_rep }
      transport := P
      inDiagNbhd := fun x y => (x.2.1 y).1
      srcTransport_eq := fun x => (f x).src_eq
      tgtTransport_eq := fun x => (f x).tgt_eq
      same_src_choice := fun x => (f x).hs
      same_tgt_choice := fun x => (f x).ht }

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization

end
