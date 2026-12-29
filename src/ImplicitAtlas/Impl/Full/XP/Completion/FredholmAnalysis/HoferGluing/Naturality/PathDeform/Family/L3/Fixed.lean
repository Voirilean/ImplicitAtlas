import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Point
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic

/-! Pardon (C.13.21), pointwise Fredholm gluing.
The comparison of models uses only equality of the three geometric stages. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Filter Topology Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

def Splice (A : FloerTube q) (L : ℝ)
    (u : FloerCylinderMap T p q) (v : FloerCylinderMap T q r) (w : FloerCylinderMap T p r) : Prop :=
  (∀ (t : FloerTime) (x : ℝ), 1 ≤ x → w.u (t,x) = u.u (t,x-L)) ∧
  (∀ (t : FloerTime) (x : ℝ), x ≤ -1 → w.u (t,x) = v.u (t,x+L)) ∧
  ∀ (t : FloerTime) (x : ℝ), |x| ≤ 1 →
    w.u (t,x) = A.exp t (floerStep x • A.log t (u.u (t,x-L)) +
        (1 - floerStep x) • A.log t (v.u (t,x+L)))

theorem splice_eq {A : FloerTube q} {L : ℝ}
    {u : FloerCylinderMap T p q} {v : FloerCylinderMap T q r} {w z : FloerCylinderMap T p r}
    (h : Splice A L u v w) (h' : Splice A L u v z) : w = z := by
  have hu : w.u = z.u := by
    ext ⟨t,x⟩
    by_cases hx : 1 ≤ x
    · exact (h.1 t x hx).trans (h'.1 t x hx).symm
    by_cases hm : x ≤ -1
    · exact (h.2.1 t x hm).trans (h'.2.1 t x hm).symm
    have he : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (h.2.2 t x he).trans (h'.2.2 t x he).symm
  cases w; cases z; simp only at hu; subst hu; rfl

theorem splice_pregluing {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {d : FloerGluingDiagram m₁ m₂}
    {A : FloerTube q} {L : ℝ} (hp : d.IsPregluing A L) :
    Splice A L m₁.stage.map m₂.stage.map d.glued.stage.map :=
  ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, fun t x hx => (hp.2.2.2.2.2.2.2 t x hx).2.2⟩

theorem path_eq {P Q : FloerCylinderPath T p r}
    (h : ∀ x : ℝ, P.H x = Q.H x ∧ P.J x = Q.J x) : P = Q := by
  have hH := funext fun x => (h x).1
  have hJ := funext fun x => (h x).2
  have hm : P.minus = Q.minus := by
    obtain ⟨x, h₁, h₂⟩ := (P.atMinus.and Q.atMinus).exists
    exact h₁.2.symm.trans ((h x).2.trans h₂.2)
  have hp : P.plus = Q.plus := by
    obtain ⟨x, h₁, h₂⟩ := (P.atPlus.and Q.atPlus).exists
    exact h₁.2.symm.trans ((h x).2.trans h₂.2)
  cases P; cases Q
  simp only at hH hJ hm hp
  subst hH hJ hm hp
  rfl

-- Model transport as in ChoiceIndep.Diagram, here for a single glued stage.
private theorem includeData_eq_of_stage_eq
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁
  cases s₂
  dsimp only at hpath hmap
  subst hpath
  subst hmap
  rfl

private theorem isFloerLinearizationOn_cast {x y : FloerOperatorDatum} (h : x = y)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel x W} {tgt : FloerTargetModel x Y} {op : W →L[ℝ] Y}
    (hmod : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h
  exact hmod

private theorem src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h
  cases hξ
  rfl

private theorem tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h
  cases hη
  rfl

private theorem modelComparison_of_stage_eq
    (g₁ g₂ : FloerModelledDatum T p r k δ)
    (hpath : g₁.stage.path = g₂.stage.path) (hmap : g₁.stage.map = g₂.stage.map) :
    ∃ (eW : g₁.W ≃L[ℝ] g₂.W) (eY : g₁.Y ≃L[ℝ] g₂.Y),
      (∀ (w : g₁.W) (ξ : PlaneCoord → T.E), g₁.src.rel w ξ → g₂.src.rel (eW w) ξ) ∧
      (∀ (y : g₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        g₁.tgt.rel y η → g₂.tgt.rel (eY y) η) ∧
      (∀ w : g₁.W, eY (g₁.op w) = g₂.op (eW w)) := by
  have hdata : g₁.stage.includeData.1 = g₂.stage.includeData.1 :=
    includeData_eq_of_stage_eq hpath hmap
  let ms : FloerSourceModel g₂.stage.includeData.1 g₁.W := hdata ▸ g₁.src
  let mt : FloerTargetModel g₂.stage.includeData.1 g₁.Y := hdata ▸ g₁.tgt
  have hmod : IsFloerLinearizationOn ms mt g₁.op :=
    isFloerLinearizationOn_cast hdata g₁.models
  obtain ⟨eW, eY, heW, heY, hcomm⟩ :=
    FloerDerivative.comparison g₂.stage.includeData.1 g₁.W g₁.Y g₂.W g₂.Y
      ms mt g₂.src g₂.tgt g₁.op g₂.op hmod g₂.models
  refine ⟨eW, eY, ?_, ?_, hcomm⟩
  · intro w ξ hξ
    exact heW w ξ ((src_rel_cast hdata HEq.rfl).mpr hξ)
  · intro y η hη
    exact heY y η ((tgt_rel_cast hdata HEq.rfl).mpr hη)


theorem fixed_threshold (hp : FloerGluingPreglue) (hl : FloerGluingLinear)
    {δ' : ℝ} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ') (hw : δ = δ')
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁)
    (C₂ : FloerCompactStabilization m₂) :
    ∃ N : ℝ, ∀ L : ℝ, N ≤ L → ∀ {ε : ℝ} (m₃ : FloerModelledDatum T p r k ε), ε = δ →
      Splice A L m₁.stage.map m₂.stage.map m₃.stage.map →
      (∀ x : ℝ, 0 ≤ x → m₃.stage.path.H x = m₁.stage.path.H (x - L) ∧
        m₃.stage.path.J x = m₁.stage.path.J (x - L)) →
      (∀ x : ℝ, x ≤ 0 → m₃.stage.path.H x = m₂.stage.path.H (x + L) ∧
        m₃.stage.path.J x = m₂.stage.path.J (x + L)) →
      ∀ B : Aux (C₁.n + C₂.n) →L[ℝ] m₃.Y,
      (∀ a b α β, m₁.tgt.rel (C₁.L a) α → m₂.tgt.rel (C₂.L b) β →
        m₃.tgt.rel (B (Fin.append a b)) (cutSum (T := T) L α β)) →
      Function.Surjective (stabilizedValue m₃.op B.toLinearMap) := by
  subst δ'
  obtain ⟨N, hN⟩ := hp.1 m₁ m₂ hm A
  obtain ⟨M, hM⟩ := hl m₁ m₂ hm A C₁ C₂ (stdAuxInnerProduct _)
  refine ⟨max N M, fun L hL ε m₃ he hu h₁ h₂ B hB => ?_⟩
  subst ε
  obtain ⟨d, hpre, hfull⟩ := hN L ((max_le_iff.mp hL).1)
  obtain ⟨S, _, hS, _⟩ := hM L d hpre hfull ((max_le_iff.mp hL).2)
  have hpath : d.glued.stage.path = m₃.stage.path := by
    apply path_eq
    intro x
    rcases le_total 0 x with hx | hx
    · have h := hpre.2.2.2.1 x hx
      exact ⟨h.1.trans (h₁ x hx).1.symm, h.2.trans (h₁ x hx).2.symm⟩
    · have h := hpre.2.2.2.2.1 x hx
      exact ⟨h.1.trans (h₂ x hx).1.symm, h.2.trans (h₂ x hx).2.symm⟩
  obtain ⟨e, f, _, hf, hc⟩ :=
    modelComparison_of_stage_eq d.glued m₃ hpath (splice_eq (splice_pregluing hpre) hu)
  have hmatch := match_of_rep L C₁ C₂ rfl rfl S hS B f hpre.1 (by
    intro a b α β ha hb z hz
    exact m₃.tgt.rel_injective (hB a b α β ha hb) (hf _ _ hz))
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨⟨a,w⟩, hw⟩ := S.surj₃ x
  refine ⟨(auxCast (congrArg₂ (· + ·) hS.1 hS.2.1) a, e w), ?_⟩
  change B (auxCast (congrArg₂ (· + ·) hS.1 hS.2.1) a) + m₃.op (e w) = f x
  rw [hmatch, ← hc, ← map_add]
  exact congrArg f hw

variable {m m' : FloerModelledDatum T p q k δ}
  {t : FloerTransport m m'}
  {F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

def compactAt (U : UniformCompactStab t F) (s : unitInterval) :
    FloerCompactStabilization (datum t F s) where
  n := U.n
  L := (F.Ψ s).toLinearEquiv.toLinearMap.comp U.L.toLinearMap
  surj := by
    intro y
    obtain ⟨x, rfl⟩ := (F.Ψ s).surjective y
    obtain ⟨⟨a,w⟩, h⟩ := U.surj s x
    refine ⟨(a, F.Φ s w), ?_⟩
    change U.L a + (t.path s).1 w = x at h
    change F.Ψ s (U.L a) + F.op s (F.Φ s w) = F.Ψ s x
    rw [F.path_eq s, conjugated_apply, ContinuousLinearEquiv.symm_symm] at h
    rw [← h, map_add, ContinuousLinearEquiv.apply_symm_apply]
  away := by
    intro a
    obtain ⟨η,hη,hs⟩ := supported_rep U s a
    exact ⟨η,hη,U.R_supp,hs⟩

theorem pointwise (hp : FloerGluingPreglue) (hl : FloerGluingLinear)
    {m₁ m₁' : FloerModelledDatum T p q k δ} {m₂ m₂' : FloerModelledDatum T q r k δ}
    (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
    (U₁ : UniformCompactStab g.t₁ g.F₁) (U₂ : UniformCompactStab g.t₂ g.F₂)
    (s : unitInterval) :
    ∃ N : ℝ, ∀ L : ℝ, N ≤ L →
      ∀ {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
        {t₃ : FloerTransport d₀.glued d₁.glued}
        (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
          (fun s => (t₃.path s).1)),
      d₀.IsPregluing g.A L → F₃.weight s = g.F₁.weight s →
      (F₃.stage s).map = d₀.glued.stage.map →
      (∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.H x = (g.F₁.stage s).path.H (x - L) ∧
        (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L)) →
      (∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.H x = (g.F₂.stage s).path.H (x + L) ∧
        (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L)) →
      ∀ B, Represents g U₁ U₂ L F₃ s B →
        Function.Surjective (stabilizedValue (t₃.path s).1 B.toLinearMap) := by
  obtain ⟨N, hN⟩ := fixed_threshold hp hl (datum g.t₁ g.F₁ s) (datum g.t₂ g.F₂ s)
    (g.weight_eq s) (g.path_matches s) g.A (compactAt U₁ s) (compactAt U₂ s)
  refine ⟨N, fun L hL d₀ d₁ t₃ F₃ hd hw hm h₁ h₂ B hB => ?_⟩
  have hu : Splice g.A L (g.F₁.stage s).map (g.F₂.stage s).map (F₃.stage s).map := by
    rw [g.map₁_const, g.map₂_const, hm]
    exact splice_pregluing hd
  have hs := hN L hL (datum t₃ F₃ s) hw hu h₁ h₂
    ((F₃.Ψ s).toContinuousLinearMap.comp B) hB
  intro y
  obtain ⟨⟨a,w⟩, hw'⟩ := hs (F₃.Ψ s y)
  refine ⟨(a,(F₃.Φ s).symm w), ?_⟩
  change F₃.Ψ s (B a) + F₃.op s w = F₃.Ψ s y at hw'
  change B a + (t₃.path s).1 ((F₃.Φ s).symm w) = y
  apply (F₃.Ψ s).injective
  rw [F₃.path_eq s, conjugated_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.apply_symm_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  exact hw'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
