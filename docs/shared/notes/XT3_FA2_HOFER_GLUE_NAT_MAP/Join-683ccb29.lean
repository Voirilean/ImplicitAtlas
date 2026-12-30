import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Short

/-!
# Long and short cylinders coupled on one fixed collar

The length threshold is uniform over the original unit interval. The
moving short stage can be put in any neighborhood of the constant stage.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal
variable {T : FloerTarget} {p q r : FloerEnd T} {k R₁ R₂ : ℕ} {δ L : ℝ}
private theorem model_same_radius {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (a : FloerStage T p r k δ R) :
    ∃ m : FloerModelledDatum T p r k δ, m.R = R ∧ m.stage.path = a.path ∧ m.stage.map = a.map := by
  obtain ⟨W, Y, hW₁, hW₂, hY₁, hY₂, _, _, _, ms, mt, _⟩ := FloerDerivative.existence a.includeData.1
  letI : NormedAddCommGroup W := hW₁
  letI : NormedSpace ℝ W := hW₂
  letI : NormedAddCommGroup Y := hY₁
  letI : NormedSpace ℝ Y := hY₂
  obtain ⟨cW, cY, D, hmod, hfred⟩ := FloerDerivative.onModels a.includeData.1 W Y ms mt
  exact ⟨{
    R := R
    stage := a
    W := W
    Y := Y
    completeW := cW
    completeY := cY
    op := D
    src := ms
    tgt := mt
    models := hmod
    fredholm := hfred }, rfl, rfl, rfl⟩

structure PreMap (A : FloerTube q) (L : ℝ) (u : FloerCylinderMap T p q)
    (v : FloerCylinderMap T q r) (w : FloerCylinderMap T p r) : Prop where
  pos : ∀ t s, 1 ≤ s → w.u (t,s) = u.u (t,s-L)
  neg : ∀ t s, s ≤ -1 → w.u (t,s) = v.u (t,s+L)
  seam : ∀ t s, |s| ≤ 3/2 → w.u (t,s) =
    A.exp t (floerStep s • A.log t (u.u (t,s-L)) + (1-floerStep s) • A.log t (v.u (t,s+L)))

theorem pre_map_exists (a : FloerStage T p q k δ R₁) (b : FloerStage T q r k δ R₂)
    (A : FloerTube q) {ρ : ℝ} (hρ : 0 < ρ) (hdom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A.dom t)
    (hL : 0 ≤ L - 3) (hR : max (R₁ : ℝ) R₂ + 1 ≤ L)
    (ha : a.map.onEnd false A k δ (L-3)) (hb : b.map.onEnd true A k δ (L-3))
    (h₁ : ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖a.map.logAt false A y‖ ≤ ρ/2)
    (h₂ : ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖b.map.logAt true A y‖ ≤ ρ/2) :
    ∃ w : FloerCylinderMap T p r, w.weighted k δ ∧ PreMap A L a.map b.map w := by
  obtain ⟨m,hm,-,em⟩ := model_same_radius a
  obtain ⟨n,hn,-,en⟩ := model_same_radius b
  let P : PreglueThreshold m n A :=
    { ρ := ρ
      hρ_pos := hρ
      hρ_dom := hdom
      N := L - 3
      hN_nonneg := hL
      h₁_small := by
        intro t s hs
        obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
        rw [em]
        exact ⟨ha.1 !₂[x,s] hs,h₁ !₂[x,s] hs⟩
      h₂_small := by
        intro t s hs
        obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
        rw [en]
        exact ⟨hb.1 !₂[x,s] hs,h₂ !₂[x,s] hs⟩
      h₁_onEnd := em.symm ▸ ha
      h₂_onEnd := en.symm ▸ hb }
  have hP : P.L₀ ≤ L := by
    apply max_le
    · rwa [hm,hn]
    · change L-3+3 ≤ L
      linarith
  rw [← em,← en]
  exact ⟨_,preglueMap_weighted P hP,preglueMap_pos P hP,preglueMap_neg P hP,
    fun t _ hs => preglueMapFun_eq_neck P hP t (by linarith)⟩

theorem PreMap.eq_short {A : FloerTube q} {u : FloerCylinderMap T p q}
    {v : FloerCylinderMap T q r} {w : FloerCylinderMap T p r} (h : PreMap A L u v w)
    (y : PlaneCoord) (hy : |y 1| ≤ 3/2) :
    w.outward true y = A.exp (y 0 : FloerTime)
      (blend L (u.logAt false A) (v.logAt true A) y) := by
  change w.u ((y 0 : FloerTime),y 1) = _
  rw [h.seam _ _ hy]
  unfold blend
  rw [neckBump_eq_one hy,one_mul,one_mul]
  change _ = A.exp (y 0 : FloerTime)
    (floerStep (y 1) • A.log (y 0 : FloerTime) (u.u ((y 0 : FloerTime),-(L-y 1))) +
     (1-floerStep (y 1)) • A.log (y 0 : FloerTime) (v.u ((y 0 : FloerTime),y 1+L)))
  rw [neg_sub]

variable {γ₁ : unitInterval → FloerStage T p q k δ R₁}
  {γ₂ : unitInterval → FloerStage T q r k δ R₂}

private theorem slice_cont {n : ℕ} (f : unitInterval → PlaneCoord → Fin n → ℝ)
    (h : Continuous (fun z : unitInterval × PlaneCoord => f z.1 z.2)) (t : unitInterval) :
    Continuous (f t) := by
  have hc : Continuous (fun y : PlaneCoord => (t,y)) := continuous_const.prod_mk continuous_id
  exact h.comp hc

set_option maxHeartbeats 1000000
private def buildShort (A : FloerTube q) {L ρ ε : ℝ}
    (hερ : ε ≤ ρ/2) (hε : 0 < ε)
    (h₁b : ∀ t, ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖(γ₁ t).map.logAt false A y‖ ≤ ε)
    (h₂b : ∀ t, ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖(γ₂ t).map.logAt true A y‖ ≤ ε)
    (hsb : ∀ t, ∀ j, IsChartSobolev neckBox k 2 (fun y => shortLog γ₁ γ₂ A L t y j))
    (hj : Continuous (fun z : unitInterval × PlaneCoord => shortLog γ₁ γ₂ A L z.1 z.2)) :
    unitInterval → NeckLogVec A k ρ :=
  fun t =>
    { val := shortLog γ₁ γ₂ A L t
      cont := slice_cont (shortLog γ₁ γ₂ A L) hj t
      periodic := fun y => by
        have hc0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
        have hc1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        have hq : ((y 0 + 1 : ℝ) : FloerTime) = (y 0 : FloerTime) := by
          rw [QuotientAddGroup.eq]
          exact ⟨-1, by simp⟩
        have hv0 : ∀ a b : ℝ, (!₂[a, b] : PlaneCoord) 0 = a := fun _ _ => rfl
        have hv1 : ∀ a b : ℝ, (!₂[a, b] : PlaneCoord) 1 = b := fun _ _ => rfl
        simp only [shortLog, blend, hc0, hc1, FloerCylinderMap.logAt,
          FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte, hv0, hv1, hq]
      supp := fun y hy => blend_zero (L := L) ((γ₁ t).map.logAt false A) ((γ₂ t).map.logAt true A) y hy
      norm_le := fun y => (blend_norm hε.le (h₁b t) (h₂b t) y).trans hερ
      sobolev := fun j => hsb t j }

private theorem join_at
    (h₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (h₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (m : FloerModelledDatum T p q k δ) (A : FloerTube q) (V : Set (FloerStage T q q k δ 0))
    (ρ : ℝ) (hρ : 0 < ρ) (hd : ∀ t u, ‖u‖ ≤ ρ → u ∈ A.dom t)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ/2)
    (hv : ∀ v : NeckLogVec A k ρ, (∀ y, ‖v.val y‖ ≤ ε) →
      (∀ j, chartSobolevENorm neckBox k 2 (fun y => v.val y j) ≤ ENNReal.ofReal ε) →
      mkNeckStage m A ρ hρ hd v ∈ V)
    (hL : 0 ≤ L-3) (hR : max (R₁ : ℝ) R₂ + 1 ≤ L)
    (h₁t : ∀ t, (γ₁ t).map.onEnd false A k δ (L-3))
    (h₂t : ∀ t, (γ₂ t).map.onEnd true A k δ (L-3))
    (h₁b : ∀ t, ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖(γ₁ t).map.logAt false A y‖ ≤ ε)
    (h₂b : ∀ t, ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖(γ₂ t).map.logAt true A y‖ ≤ ε)
    (hsb : ∀ t, ∀ j, IsChartSobolev neckBox k 2 (fun y => shortLog γ₁ γ₂ A L t y j) ∧
      chartSobolevENorm neckBox k 2 (fun y => shortLog γ₁ γ₂ A L t y j) ≤ ENNReal.ofReal ε) :
    ∃ (w : unitInterval → FloerCylinderMap T p r)
      (z : unitInterval → FloerStage T q q k δ 0),
      @Continuous unitInterval _ inferInstance (FloerStage.standard T q q k δ 0) z ∧
      ∀ t, (w t).weighted k δ ∧ PreMap A L (γ₁ t).map (γ₂ t).map (w t) ∧
        z t ∈ V ∧ (z t).path = (constOrbitStage m A).path ∧
        ∀ y : PlaneCoord, |y 1| ≤ 3/2 → (z t).map.outward true y = (w t).outward true y := by
  choose w hw hp using fun t : unitInterval => pre_map_exists (γ₁ t) (γ₂ t) A hρ hd hL hR
    (h₁t t) (h₂t t) (fun y hy => (h₁b t y hy).trans hερ)
      (fun y hy => (h₂b t y hy).trans hερ)
  have hj := continuous_shortLog h₁ h₂ A (L := L) (fun t => (h₁t t).1) (fun t => (h₂t t).1)
  let f := buildShort A hερ hε h₁b h₂b (fun t j => (hsb t j).1) hj
  refine ⟨w,(fun t => mkNeckStage m A ρ hρ hd (f t)),continuous_neck m A ρ hρ hd f hj
    (tendsto_shortLog h₁ h₂ A hL h₁t h₂t),
    fun t => ⟨hw t,hp t,hv (f t) (blend_norm hε.le (h₁b t) (h₂b t))
      (fun j => (hsb t j).2),rfl,fun y hy => ?_⟩⟩
  exact (mkNeckMap_outward_true A ρ hρ hd (f t) y).trans ((hp t).eq_short y hy).symm

theorem join_maps
    (h₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (h₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (m : FloerModelledDatum T p q k δ) (A : FloerTube q) (V : Set (FloerStage T q q k δ 0))
    (hV : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m A)) :
    ∀ᶠ L : ℝ in atTop, ∃ (w : unitInterval → FloerCylinderMap T p r)
      (z : unitInterval → FloerStage T q q k δ 0),
      @Continuous unitInterval _ inferInstance (FloerStage.standard T q q k δ 0) z ∧
      ∀ t, (w t).weighted k δ ∧ PreMap A L (γ₁ t).map (γ₂ t).map (w t) ∧
        z t ∈ V ∧ (z t).path = (constOrbitStage m A).path ∧
        ∀ y : PlaneCoord, |y 1| ≤ 3/2 → (z t).map.outward true y = (w t).outward true y := by
  obtain ⟨ρ,hρ,hd⟩ := exists_tube_ball A
  obtain ⟨ε,hε,hερ,hv⟩ := mkNeckStage_mem_nhds m A ρ hρ hd hV
  obtain ⟨η,hη,hb⟩ := blend_bound k A.n m.stage.small.2.1 ε hε
  have ht : Tendsto (fun L : ℝ => L-3) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-3 : ℝ) tendsto_id
  filter_upwards [ht.eventually (uniform_tails h₁ false A _ (lt_min hε hη)),
    ht.eventually (uniform_tails h₂ true A _ (lt_min hε hη)),
    ht.eventually (eventually_ge_atTop 0),
    eventually_ge_atTop (max (R₁ : ℝ) R₂ + 1)] with L h₁t h₂t hL hR
  have h₁b : ∀ t, ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖(γ₁ t).map.logAt false A y‖ ≤ ε :=
    fun t y hy => ((h₁t t).2.2 y hy).trans (min_le_left _ _)
  have h₂b : ∀ t, ∀ y : PlaneCoord, L-3 ≤ y 1 → ‖(γ₂ t).map.logAt true A y‖ ≤ ε :=
    fun t y hy => ((h₂t t).2.2 y hy).trans (min_le_left _ _)
  have hsb := fun t : unitInterval => hb L hL ((γ₁ t).map.logAt false A) ((γ₂ t).map.logAt true A) ((isFloerTail_iff_bound _ _ _ _).mpr (h₁t t).1.2)
    ((isFloerTail_iff_bound _ _ _ _).mpr (h₂t t).1.2)
    ((h₁t t).2.1.trans (min_le_right _ _)) ((h₂t t).2.1.trans (min_le_right _ _))
  exact join_at h₁ h₂ m A V ρ hρ hd ε hε hερ hv hL hR
    (fun t => (h₁t t).1) (fun t => (h₂t t).1) h₁b h₂b hsb

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
