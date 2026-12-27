import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Regularity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Closed.Basic

/-!
Pardon, arXiv:1309.2370v6, (C.13.4) and the proof of C.11.1: on every pair of Floer models the
weak equation of the derivative defines a bounded linear operator.

Existence of a solution and its membership in the target carrier are the sibling results.  Here the
solution is shown to be unique almost everywhere and the equation to be linear and independent of
the connection data; boundedness then follows from the closed graph theorem and the closedness of
the equation.
-/

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (weak_congr weak_unique)
open scoped Topology ContDiff Manifold

variable {x : FloerOperatorDatum}

/-! ### The connection data do not matter -/

theorem uCoord_mem_target (P : FloerPatch x.raw) {y : PlaneCoord} (hy : y ∈ P.region) :
    x.raw.localMap P.base (floerTS y) ∈ (x.raw.localChart P.base).target :=
  (extChartAt x.raw.target.I P.base).map_source (P.inPatch (subset_closure hy))

theorem principalValue_congr (C C' : FloerConnectionData x.raw) (a : x.raw.target.M) (z : ℝ × ℝ)
    (hy : x.raw.localMap a z ∈ (x.raw.localChart a).target) (ξ : x.raw.target.E)
    (du dξ : (ℝ × ℝ) →L[ℝ] x.raw.target.E) :
    floerPrincipalValue C .trajectory a z ξ du dξ =
      floerPrincipalValue C' .trajectory a z ξ du dξ := by
  have h : C.lc z.2 a (x.raw.localMap a z) = C'.lc z.2 a (x.raw.localMap a z) :=
    (Connection.leviCivita_exists_unique x.raw).2 C C' _ _ _ hy
  simp only [floerPrincipalValue, floerPrincipalTensor, FloerConnectionData.torsion,
    FloerConnectionData.corrected, h]

theorem weak_congr_connection (C C' : FloerConnectionData x.raw) {ξ : FloerAlong x.raw}
    {η : FloerForms x.raw} (h : FloerWeakEquation C .trajectory ξ η) :
    FloerWeakEquation C' .trajectory ξ η := by
  intro P
  refine ⟨(h P).1, fun U V hj => ?_⟩
  filter_upwards [(h P).2 U V hj, ae_restrict_mem P.isOpen_region.measurableSet] with y hy hyP v
  rw [hy v]
  exact DFunLike.congr_fun (principalValue_congr C C' P.base (floerTS y)
    (uCoord_mem_target P hyP) _ _ _) _

/-! ### Almost everywhere representatives -/

theorem weak_congr_ae (C : FloerConnectionData x.raw) {ξ ξ' : FloerAlong x.raw}
    {η η' : FloerForms x.raw} (hξ : ∀ᵐ y : PlaneCoord, ξ y = ξ' y)
    (hη : ∀ᵐ y : PlaneCoord, η y = η' y) (h : FloerWeakEquation C .trajectory ξ η) :
    FloerWeakEquation C .trajectory ξ' η' := by
  have hv : ∀ P : FloerPatch x.raw, ∀ᵐ y ∂(volume.restrict P.region),
      P.vCoord ξ y = P.vCoord ξ' y := by
    intro P
    filter_upwards [ae_restrict_of_ae hξ] with y hy
    unfold FloerPatch.vCoord
    rw [hy]
  have hjet : ∀ (P : FloerPatch x.raw) (U V : FloerColumns x.raw) (ζ ζ' : FloerAlong x.raw),
      (∀ᵐ y ∂(volume.restrict P.region), P.vCoord ζ y = P.vCoord ζ' y) →
      P.IsFirstJet ζ U V → P.IsFirstJet ζ' U V := by
    intro P U V ζ ζ' e hj
    refine ⟨hj.1, fun d i => ?_⟩
    refine weak_congr P.isOpen_region (hj.2 d i) ?_ EventuallyEq.rfl
    filter_upwards [e] with y hy
    rw [hy]
  intro P
  obtain ⟨U, V, hj⟩ := (h P).1
  refine ⟨⟨U, V, hjet P U V ξ ξ' (hv P) hj⟩, fun U V hj' => ?_⟩
  have hv' : ∀ᵐ y ∂(volume.restrict P.region), P.vCoord ξ' y = P.vCoord ξ y := by
    filter_upwards [hv P] with y hy
    exact hy.symm
  filter_upwards [(h P).2 U V (hjet P U V ξ' ξ hv' hj'), hv P, ae_restrict_of_ae hη]
    with y hy hvy hηy v
  rw [← hηy, ← hvy]
  exact hy v

/-! ### Uniqueness of the solution -/

theorem weak_unique_ae (C : FloerConnectionData x.raw) {ξ : FloerAlong x.raw}
    {η η' : FloerForms x.raw} (h : FloerWeakEquation C .trajectory ξ η)
    (h' : FloerWeakEquation C .trajectory ξ η') : ∀ᵐ y : PlaneCoord, η y = η' y := by
  have key : ∀ P : FloerPatch x.raw, ∀ᵐ y : PlaneCoord, y ∈ P.region → η y = η' y := by
    intro P
    obtain ⟨U, V, hj⟩ := (h P).1
    refine (ae_restrict_iff' P.isOpen_region.measurableSet).1 ?_
    filter_upwards [(h P).2 U V hj, (h' P).2 U V hj,
      ae_restrict_mem P.isOpen_region.measurableSet] with y hy hy' hyP
    refine ContinuousLinearMap.ext fun v => ?_
    have e := (hy v).trans (hy' v).symm
    have hm : x.raw.liftMap y ∈ (chartAt x.raw.target.B P.base).source := by
      have h1 : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
        P.inPatch (subset_closure hyP)
      rwa [extChartAt_source] at h1
    have inj := Connection.fromCoords_toCoords x.raw P.base hm
    have e2 := congrArg (x.raw.fromCoords P.base
      (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) e
    exact (inj (η y v)).symm.trans (e2.trans (inj (η' y v)))
  choose Q hQ _ using FloerBridge.exists_patch x.raw
  haveI : ProperSpace PlaneCoord := FiniteDimensional.proper ℝ PlaneCoord
  haveI : SecondCountableTopology PlaneCoord := secondCountable_of_proper
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y => (Q y).region)
    (fun y => (Q y).isOpen_region)
  have h2 : ∀ᵐ z : PlaneCoord, ∀ y ∈ t, z ∈ (Q y).region → η z = η' z :=
    (ae_ball_iff ht).2 fun y _ => key (Q y)
  filter_upwards [h2] with z hz
  have hm : z ∈ ⋃ y ∈ t, (Q y).region := by
    rw [htu]
    exact mem_iUnion.2 ⟨z, hQ z⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hm
  exact hz y hy hzy

/-! ### Linearity -/

theorem jet_unique {P : FloerPatch x.raw} {f : PlaneCoord → x.raw.target.E}
    {G G' : FloerColumns x.raw} (h : P.WeakColumns f G) (h' : P.WeakColumns f G') (d : Fin 2) :
    ∀ᵐ y ∂(volume.restrict P.region), G d y = G' d y := by
  have H : ∀ i, ∀ᵐ y ∂(volume.restrict P.region), P.frame (G d y) i = P.frame (G' d y) i :=
    fun i => weak_unique P.isOpen_region (h d i) (h' d i)
  filter_upwards [ae_all_iff.2 H] with y hy
  exact P.frame.injective (funext hy)

theorem atPoint_congr {V V' : FloerColumns x.raw} {y : PlaneCoord}
    (h : ∀ d : Fin 2, V d y = V' d y) :
    FloerColumns.atPoint (F := x.raw) V y = FloerColumns.atPoint (F := x.raw) V' y := by
  unfold FloerColumns.atPoint
  rw [h 0, h 1]

theorem atPoint_add (V V' : FloerColumns x.raw) (y : PlaneCoord) :
    FloerColumns.atPoint (F := x.raw) (V + V') y =
      FloerColumns.atPoint (F := x.raw) V y + FloerColumns.atPoint (F := x.raw) V' y := by
  refine ContinuousLinearMap.ext fun v => ?_
  show v.1 • (V 0 y + V' 0 y) + v.2 • (V 1 y + V' 1 y) =
    (v.1 • V 0 y + v.2 • V 1 y) + (v.1 • V' 0 y + v.2 • V' 1 y)
  rw [smul_add, smul_add]
  abel

theorem atPoint_smul (c : ℝ) (V : FloerColumns x.raw) (y : PlaneCoord) :
    FloerColumns.atPoint (F := x.raw) (c • V) y = c • FloerColumns.atPoint (F := x.raw) V y := by
  refine ContinuousLinearMap.ext fun v => ?_
  show v.1 • (c • V 0 y) + v.2 • (c • V 1 y) = c • (v.1 • V 0 y + v.2 • V 1 y)
  rw [smul_add, smul_comm v.1, smul_comm v.2]

theorem principalValue_add (C : FloerConnectionData x.raw) (a : x.raw.target.M) (z : ℝ × ℝ)
    (ξ₁ ξ₂ : x.raw.target.E) (du D₁ D₂ : (ℝ × ℝ) →L[ℝ] x.raw.target.E) :
    floerPrincipalValue C .trajectory a z (ξ₁ + ξ₂) du (D₁ + D₂) =
      floerPrincipalValue C .trajectory a z ξ₁ du D₁ +
        floerPrincipalValue C .trajectory a z ξ₂ du D₂ := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [floerPrincipalValue, cylinderProject, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, floerPrincipalTensor_apply,
    map_add, smul_add]
  abel

theorem principalValue_smul (C : FloerConnectionData x.raw) (a : x.raw.target.M) (z : ℝ × ℝ)
    (c : ℝ) (ξ : x.raw.target.E) (du D : (ℝ × ℝ) →L[ℝ] x.raw.target.E) :
    floerPrincipalValue C .trajectory a z (c • ξ) du (c • D) =
      c • floerPrincipalValue C .trajectory a z ξ du D := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [floerPrincipalValue, cylinderProject, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, floerPrincipalTensor_apply,
    map_add, _root_.map_smul, smul_add]
  module

theorem weak_add (C : FloerConnectionData x.raw) {ξ₁ ξ₂ : FloerAlong x.raw}
    {η₁ η₂ : FloerForms x.raw} (h₁ : FloerWeakEquation C .trajectory ξ₁ η₁)
    (h₂ : FloerWeakEquation C .trajectory ξ₂ η₂) :
    FloerWeakEquation C .trajectory (ξ₁ + ξ₂) (η₁ + η₂) := by
  intro P
  obtain ⟨U, V₁, hj₁⟩ := (h₁ P).1
  obtain ⟨U₂, V₂, hj₂⟩ := (h₂ P).1
  have hj₂' : P.IsFirstJet ξ₂ U V₂ := ⟨hj₁.1, hj₂.2⟩
  have hv : ∀ y, P.vCoord (ξ₁ + ξ₂) y = P.vCoord ξ₁ y + P.vCoord ξ₂ y := fun y =>
    (x.raw.toCoords P.base (x.raw.liftMap y)).map_add (ξ₁ y) (ξ₂ y)
  have hsum : P.WeakColumns (P.vCoord (ξ₁ + ξ₂)) (V₁ + V₂) := by
    intro d i
    have h := Model.Seminorm.weakDeriv_add P.isOpen_region (hj₁.2 d i) (hj₂'.2 d i)
    have e1 : (fun y => P.frame (P.vCoord (ξ₁ + ξ₂) y) i) =
        fun y => P.frame (P.vCoord ξ₁ y) i + P.frame (P.vCoord ξ₂ y) i := by
      funext y
      rw [hv, map_add]
      rfl
    have e2 : (fun y => P.frame ((V₁ + V₂) d y) i) =
        fun y => P.frame (V₁ d y) i + P.frame (V₂ d y) i := by
      funext y
      rw [Pi.add_apply, Pi.add_apply, map_add]
      rfl
    rw [e1, e2]
    exact h
  refine ⟨⟨U, V₁ + V₂, hj₁.1, hsum⟩, fun U' V' hj' => ?_⟩
  filter_upwards [(h₁ P).2 U V₁ hj₁, (h₂ P).2 U V₂ hj₂',
    ae_all_iff.2 (fun d => jet_unique hj'.1 hj₁.1 d),
    ae_all_iff.2 (fun d => jet_unique hj'.2 hsum d)] with y hy₁ hy₂ hUy hVy v
  rw [atPoint_congr hUy, (atPoint_congr hVy).trans (atPoint_add V₁ V₂ y), hv,
    principalValue_add]
  exact ((x.raw.toCoords P.base (x.raw.liftMap y)).map_add (η₁ y v) (η₂ y v)).trans
    (congrArg₂ (· + ·) (hy₁ v) (hy₂ v))

theorem weak_smul (C : FloerConnectionData x.raw) (c : ℝ) {ξ : FloerAlong x.raw}
    {η : FloerForms x.raw} (h : FloerWeakEquation C .trajectory ξ η) :
    FloerWeakEquation C .trajectory (c • ξ) (c • η) := by
  intro P
  obtain ⟨U, V, hj⟩ := (h P).1
  have hv : ∀ y, P.vCoord (c • ξ) y = c • P.vCoord ξ y := fun y =>
    (x.raw.toCoords P.base (x.raw.liftMap y)).map_smul c (ξ y)
  have hs : P.WeakColumns (P.vCoord (c • ξ)) (c • V) := by
    intro d i
    have h := Model.Seminorm.weakDeriv_smul c (hj.2 d i)
    have e1 : (fun y => P.frame (P.vCoord (c • ξ) y) i) =
        fun y => c * P.frame (P.vCoord ξ y) i := by
      funext y
      rw [hv, _root_.map_smul]
      rfl
    have e2 : (fun y => P.frame ((c • V) d y) i) = fun y => c * P.frame (V d y) i := by
      funext y
      rw [Pi.smul_apply, Pi.smul_apply, _root_.map_smul]
      rfl
    rw [e1, e2]
    exact h
  refine ⟨⟨U, c • V, hj.1, hs⟩, fun U' V' hj' => ?_⟩
  filter_upwards [(h P).2 U V hj, ae_all_iff.2 (fun d => jet_unique hj'.1 hj.1 d),
    ae_all_iff.2 (fun d => jet_unique hj'.2 hs d)] with y hy hUy hVy v
  rw [atPoint_congr hUy, (atPoint_congr hVy).trans (atPoint_smul c V y), hv,
    principalValue_smul]
  exact ((x.raw.toCoords P.base (x.raw.liftMap y)).map_smul c (η y v)).trans
    (congrArg (c • ·) (hy v))

/-! ### Representatives in the models -/

theorem ae_zero_of_alongNorm (c : FloerNormChoice x.raw) (m : ℕ) {f : FloerAlong x.raw}
    (hf : IsPeriodicAE f) (hs : x.raw.IsLocalSobolev m f)
    (ht : ∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f))
    (h0 : c.alongNorm m x.raw.δ f = 0) : ∀ᵐ y : PlaneCoord, f y = 0 := by
  have hsemi := Model.Seminorm.alongSeminorm x c m
  have hb : ∀ n : ℕ, c.alongNorm m x.raw.δ f ≤ (1 / 2 : ℝ) ^ n := fun n =>
    h0.trans_le (pow_nonneg (by norm_num) n)
  have h : ∀ᵐ y : PlaneCoord, Tendsto (fun _ : ℕ => f y) atTop (𝓝 0) :=
    hsemi.2.2.2 (fun _ => f) (fun _ => ⟨hf, hs, ht⟩) hb
  filter_upwards [h] with y hy
  have h1 : ‖f y‖ = ‖(0 : x.raw.target.E)‖ := tendsto_nhds_unique tendsto_const_nhds hy.norm
  rw [norm_zero] at h1
  exact norm_eq_zero.1 h1

section Models

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ms : FloerSourceModel x W)
  (mt : FloerTargetModel x Y)

theorem source_sub {w w' : W} {ξ ξ' : FloerAlong x.raw} (h : ms.rel w ξ) (h' : ms.rel w' ξ') :
    ms.rel (w - w') (ξ - ξ') := by
  have H := ms.isRealization.rel_add _ _ _ _ h (ms.isRealization.rel_smul (-1) _ _ h')
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at H

theorem target_sub {w w' : Y} {η η' : FloerForms x.raw} (h : mt.rel w η) (h' : mt.rel w' η') :
    mt.rel (w - w') (η - η') := by
  have H := mt.isRealization.rel_add _ _ _ _ h (mt.isRealization.rel_smul (-1) _ _ h')
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at H

theorem source_rep_ae {w : W} {ξ ξ' : FloerAlong x.raw} (h : ms.rel w ξ) (h' : ms.rel w ξ') :
    ∀ᵐ y : PlaneCoord, ξ y = ξ' y := by
  have h0 := source_sub ms h h'
  rw [sub_self] at h0
  have hn := ms.isRealization.norm_rep _ _ h0
  rw [norm_zero] at hn
  have hm := ms.isRealization.rep_mem _ _ h0
  filter_upwards [ae_zero_of_alongNorm ms.choice x.raw.k hm.1 hm.2.1 hm.2.2 hn.symm] with y hy
  exact sub_eq_zero.1 hy

theorem target_rep_ae {w : Y} {η η' : FloerForms x.raw} (h : mt.rel w η) (h' : mt.rel w η') :
    ∀ᵐ y : PlaneCoord, η y = η' y := by
  have h0 := target_sub mt h h'
  rw [sub_self] at h0
  have hn := mt.isRealization.norm_rep _ _ h0
  rw [norm_zero] at hn
  have hm := mt.isRealization.rep_mem _ _ h0
  have hd : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (η - η') y (planeDir d) = 0 := by
    intro d
    have hz : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => (η - η') y (planeDir d)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun d _ => Closed.alongNorm_nonneg' mt.choice (x.raw.k - 1) x.raw.δ
          (fun y => (η - η') y (planeDir d)))).1 hn.symm d (Finset.mem_univ d)
    refine ae_zero_of_alongNorm mt.choice (x.raw.k - 1) ?_ (hm.2.2 d).1 (hm.2.2 d).2 hz
    filter_upwards [hm.1] with y hy
    rw [hy]
  filter_upwards [hd 0, hd 1] with y h0' h1'
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  show (η - η') y v = 0
  rw [hv, map_add, _root_.map_smul, _root_.map_smul, h0', h1', smul_zero, smul_zero, add_zero]

end Models

/-! ### The operator -/

/-- **(C.13.4).** The derivative is a bounded linear operator on every pair of models. -/
theorem proved :
    ∀ (x : FloerOperatorDatum) (W Y : Type)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y),
      ∃ A : W →L[ℝ] Y, RealizesFloerDerivativeOn ms mt A := by
  intro x W Y _ _ _ _ _ _ ms mt
  obtain ⟨C⟩ := (Connection.leviCivita_exists_unique x.raw).1
  have sol : ∀ w : W, ∃ y : Y, ∃ ξ η, ms.rel w ξ ∧ mt.rel y η ∧
      FloerWeakEquation C .trajectory ξ η := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    have hm := ms.isRealization.rep_mem _ _ hξ
    obtain ⟨η, hp, ha, he⟩ := Solve.exists_solution x C ms.choice ξ hm
    have ht := Regularity.mem_targetCarrier x C ms.choice mt.choice ξ hm η hp ha he
    obtain ⟨y, hy⟩ := mt.isRealization.surj η ht
    exact ⟨y, ξ, η, hξ, hy, he⟩
  choose A hA using sol
  have char : ∀ w ξ, ms.rel w ξ → ∀ η ∈ mt.choice.targetCarrier,
      FloerWeakEquation C .trajectory ξ η → mt.rel (A w) η := by
    intro w ξ hξ η hη he
    obtain ⟨ξ₀, η₀, hξ₀, hη₀, he₀⟩ := hA w
    have he' := weak_congr_ae C (source_rep_ae ms hξ hξ₀)
      (Eventually.of_forall fun _ => rfl) he
    exact mt.ae_rep (A w) η₀ η hη₀ (weak_unique_ae C he₀ he') hη
  let L : W →ₗ[ℝ] Y :=
    { toFun := A
      map_add' := fun w w' => by
        obtain ⟨ξ, η, hξ, hη, he⟩ := hA w
        obtain ⟨ξ', η', hξ', hη', he'⟩ := hA w'
        have hs := mt.isRealization.rel_add _ _ _ _ hη hη'
        exact mt.isRealization.unique _ _ _
          (char (w + w') (ξ + ξ') (ms.isRealization.rel_add _ _ _ _ hξ hξ') (η + η')
            (mt.isRealization.rep_mem _ _ hs) (weak_add C he he')) hs
      map_smul' := fun c w => by
        obtain ⟨ξ, η, hξ, hη, he⟩ := hA w
        have hs := mt.isRealization.rel_smul c _ _ hη
        exact mt.isRealization.unique _ _ _
          (char (c • w) (c • ξ) (ms.isRealization.rel_smul c _ _ hξ) (c • η)
            (mt.isRealization.rep_mem _ _ hs) (weak_smul C c he)) hs }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    choose ξs ηs hξs hηs hes using fun n => hA (u n)
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep y
    have hsrc : Tendsto (fun n => ms.choice.sourceNorm (ξs n - ξ)) atTop (𝓝 0) := by
      have e : (fun n => ms.choice.sourceNorm (ξs n - ξ)) = fun n => ‖u n - w‖ := by
        funext n
        exact (ms.isRealization.norm_rep _ _ (source_sub ms (hξs n) hξ)).symm
      rw [e]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hu
    have htgt : Tendsto (fun n => mt.choice.targetNorm (ηs n - η)) atTop (𝓝 0) := by
      have e : (fun n => mt.choice.targetNorm (ηs n - η)) = fun n => ‖A (u n) - y‖ := by
        funext n
        exact (mt.isRealization.norm_rep _ _ (target_sub mt (hηs n) hη)).symm
      rw [e]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hy
    have he := Closed.weakEquation_of_tendsto x C ms.choice mt.choice ξs ηs ξ η
      (fun n => ms.isRealization.rep_mem _ _ (hξs n))
      (fun n => mt.isRealization.rep_mem _ _ (hηs n))
      (ms.isRealization.rep_mem _ _ hξ) (mt.isRealization.rep_mem _ _ hη) hsrc htgt hes
    exact mt.isRealization.unique _ _ _ hη
      (char w ξ hξ η (mt.isRealization.rep_mem _ _ hη) he)
  refine ⟨⟨L, hcont⟩, ⟨C⟩, fun C' w ξ hξ η hη => ?_⟩
  show mt.rel (A w) η ↔ FloerWeakEquation C' .trajectory ξ η
  constructor
  · intro h
    obtain ⟨ξ₀, η₀, hξ₀, hη₀, he₀⟩ := hA w
    exact weak_congr_connection C C' (weak_congr_ae C (source_rep_ae ms hξ₀ hξ)
      (target_rep_ae mt hη₀ h) he₀)
  · intro h
    exact char w ξ hξ η hη (weak_congr_connection C' C h)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound

end
