import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Diagram.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Inner.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabAlg.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Basic

/-!
# Choice independence of Floer–Hofer kernel gluing ([FH93, Thm. 10]; Pardon §C.13.5)

Parent reduction for `XT3_FA2_HOFER_GLUE_INDEP`, assembling `FloerGluingChoiceIndepStep` from its
six flat subcards (`Diagram`, `Neck`, `Inner`, `StabAlg`, `StabHom`, `Tube`) together with
`HoferLocal` (transport coherence & path independence) and `FloerEndMap.floerTubeAnalysis`.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

private theorem compat_symm (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    {Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation}
    {Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation}
    (h12 : FloerGluingCompat h d₁ d₂ Φ₁ Φ₂) :
    FloerGluingCompat h d₂ d₁ Φ₂ Φ₁ := by
  intro t
  obtain ⟨t', ht'⟩ := HoferLocal.Coherence.proved.2 h T p r k δ d₂.glued d₁.glued t
  have hEq := h12 t'
  rw [ht'] at hEq
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun hEq x
  simp only [LinearEquiv.trans_apply] at hx ⊢
  rw [← hx, LinearEquiv.apply_symm_apply]

private theorem compat_trans (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ d₃ : FloerGluingDiagram m₁ m₂}
    {Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation}
    {Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation}
    {Φ₃ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₃.glued.orientation}
    (h12 : FloerGluingCompat h d₁ d₂ Φ₁ Φ₂)
    (h23 : FloerGluingCompat h d₂ d₃ Φ₂ Φ₃) :
    FloerGluingCompat h d₁ d₃ Φ₁ Φ₃ := by
  intro t13
  have hc12 : floerRelativeClass d₁.glued.stage.map = floerRelativeClass d₂.glued.stage.map :=
    d₁.gluedClass.trans d₂.gluedClass.symm
  have hc23 : floerRelativeClass d₂.glued.stage.map = floerRelativeClass d₃.glued.stage.map :=
    d₂.gluedClass.trans d₃.gluedClass.symm
  obtain ⟨_, ⟨t12, _⟩, _⟩ := HoferLocal.proved.1 h T p r k δ d₂.glued d₁.glued hc12
  obtain ⟨_, ⟨t23, _⟩, _⟩ := HoferLocal.proved.1 h T p r k δ d₃.glued d₂.glued hc23
  obtain ⟨t13', ht13'⟩ := HoferLocal.Coherence.proved.1 h T p r k δ d₁.glued d₂.glued d₃.glued t12 t23
  have hEq : t13.orientation h = t13'.orientation h :=
    HoferLocal.PathIndependence.proved h T p r k δ d₁.glued d₃.glued t13 t13'
  rw [hEq, ht13']
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply]
  have hx1 := LinearEquiv.congr_fun (h12 t12) x
  have hx2 := LinearEquiv.congr_fun (h23 t23) x
  simp only [LinearEquiv.trans_apply] at hx1 hx2
  rw [hx1, hx2]

section ChoiceThreshold

variable (hFormula : FloerGluingFormulaUnique)
  (hPreglue : FloerGluingPreglue)
  (hLinear : FloerGluingLinear)
  (hNeck : FloerGluingNeckIndep)
  (h : PathLifting)
  {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
  (hm : m₁.stage.path.matches m₂.stage.path)

private noncomputable def Lpreglue (A : FloerTube q) : ℝ :=
  Classical.choose (hPreglue.1 m₁ m₂ hm A)

private noncomputable def Llinear (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) : ℝ :=
  Classical.choose (hLinear m₁ m₂ hm A C₁ C₂ I)

private noncomputable def Lneck (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) : ℝ :=
  Classical.choose (hNeck hFormula hPreglue hLinear h m₁ m₂ hm A C₁ C₂ I)

private noncomputable def Lthresh (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) : ℝ :=
  max (Lpreglue hPreglue m₁ m₂ hm A)
    (max (Llinear hLinear m₁ m₂ hm A C₁ C₂ I)
      (Lneck hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I))

private theorem exists_realization
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) (L : ℝ)
    (hL : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I ≤ L) :
    ∃ (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
      (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S.L₃)
      (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation),
      d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧ S.Matches C₁ C₂ I ∧ S.Glued κ ∧
      FloerGluingFormula d S κ Φ := by
  have hLp : Lpreglue hPreglue m₁ m₂ hm A ≤ L := (le_max_left _ _).trans hL
  have hLl : Llinear hLinear m₁ m₂ hm A C₁ C₂ I ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨d, hdP, hdL2⟩ := Classical.choose_spec (hPreglue.1 m₁ m₂ hm A) L hLp
  obtain ⟨S, κ, hM, hG⟩ := Classical.choose_spec (hLinear m₁ m₂ hm A C₁ C₂ I) L d hdP hdL2 hLl
  obtain ⟨Φ, hΦ, _⟩ := hFormula d S κ
  exact ⟨d, S, κ, Φ, hdP, hdL2, hM, hG, hΦ⟩

private theorem sameChoice_compat
    (hDiagram : FloerGluingDiagramIndep)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₂.glued.op S₂.L₃)
    (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
    (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation)
    (hP1 : d₁.IsPregluing A L₁)
    (hL1 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I ≤ L₁)
    (hM1 : S₁.Matches C₁ C₂ I) (hG1 : S₁.Glued κ₁) (hF1 : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (hP2 : d₂.IsPregluing A L₂)
    (hL2 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I ≤ L₂)
    (hM2 : S₂.Matches C₁ C₂ I) (hG2 : S₂.Glued κ₂) (hF2 : FloerGluingFormula d₂ S₂ κ₂ Φ₂) :
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂ := by
  obtain ⟨d₁', S₁', κ₁', Φ₁', hP1', hL21', hM1', hG1', hF1'⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I L₁ hL1
  obtain ⟨d₂', S₂', κ₂', Φ₂', hP2', hL22', hM2', hG2', hF2'⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I L₂ hL2
  have c1 : FloerGluingCompat h d₁ d₁' Φ₁ Φ₁' :=
    hDiagram hFormula h m₁ m₂ A L₁ C₁ C₂ I d₁ d₁' S₁ S₁' κ₁ κ₁' Φ₁ Φ₁'
      hP1 hM1 hG1 hF1 hP1' hM1' hG1' hF1'
  have hLn1 : Lneck hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I ≤ L₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL1
  have hLn2 : Lneck hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I ≤ L₂ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL2
  have c2 : FloerGluingCompat h d₁' d₂' Φ₁' Φ₂' :=
    Classical.choose_spec (hNeck hFormula hPreglue hLinear h m₁ m₂ hm A C₁ C₂ I)
      L₁ L₂ d₁' d₂' S₁' S₂' κ₁' κ₂' Φ₁' Φ₂'
      hP1' hL21' hLn1 hM1' hG1' hF1' hP2' hL22' hLn2 hM2' hG2' hF2'
  have c3 : FloerGluingCompat h d₂' d₂ Φ₂' Φ₂ :=
    hDiagram hFormula h m₁ m₂ A L₂ C₁ C₂ I d₂' d₂ S₂' S₂ κ₂' κ₂ Φ₂' Φ₂
      hP2' hM2' hG2' hF2' hP2 hM2 hG2 hF2
  exact compat_trans h c1 (compat_trans h c2 c3)

private theorem inner_compat
    (hDiagram : FloerGluingDiagramIndep) (hInner : FloerGluingInnerIndep)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I₁ I₂ : AuxInnerProduct (C₁.n + C₂.n))
    (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂) κ₁ κ₂ Φ₁ Φ₂
    (hP1 : d₁.IsPregluing A L₁)
    (hL1 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I₁ ≤ L₁)
    (hM1 : S₁.Matches C₁ C₂ I₁) (hG1 : S₁.Glued κ₁) (hF1 : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (hP2 : d₂.IsPregluing A L₂)
    (hL2 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I₂ ≤ L₂)
    (hM2 : S₂.Matches C₁ C₂ I₂) (hG2 : S₂.Glued κ₂) (hF2 : FloerGluingFormula d₂ S₂ κ₂ Φ₂) :
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂ := by
  let M := max (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I₁)
    (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I₂)
  obtain ⟨L, d, Sa, Sb, κa, κb, Φa, Φb, hLM, hP, _, hMa, hGa, hFa, hMb, hGb, hFb, hEq⟩ :=
    hInner hFormula hPreglue hLinear m₁ m₂ hm A C₁ C₂ I₁ I₂ M
  have c1 : FloerGluingCompat h d₁ d Φ₁ Φa :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A C₁ C₂ I₁
      L₁ L d₁ d S₁ Sa κ₁ κa Φ₁ Φa hP1 hL1 hM1 hG1 hF1 hP ((le_max_left _ _).trans hLM) hMa hGa hFa
  have c2 : FloerGluingCompat h d d₂ Φb Φ₂ :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A C₁ C₂ I₂
      L L₂ d d₂ Sb S₂ κb κ₂ Φb Φ₂ hP ((le_max_right _ _).trans hLM) hMb hGb hFb hP2 hL2 hM2 hG2 hF2
  rw [hEq] at c1
  exact compat_trans h c1 c2

private theorem addZero_compat
    (hDiagram : FloerGluingDiagramIndep) (hStabAlg : FloerGluingStabAlgIndep)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (n₁' n₂' : ℕ)
    (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂) κ₁ κ₂ Φ₁ Φ₂
    (hP1 : d₁.IsPregluing A L₁)
    (hL1 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂
      (stdAuxInnerProduct (C₁.n + C₂.n)) ≤ L₁)
    (hM1 : S₁.Matches C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n)))
    (hG1 : S₁.Glued κ₁) (hF1 : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (hP2 : d₂.IsPregluing A L₂)
    (hL2 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.addZero n₁') (C₂.addZero n₂')
      (stdAuxInnerProduct ((C₁.addZero n₁').n + (C₂.addZero n₂').n)) ≤ L₂)
    (hM2 : S₂.Matches (C₁.addZero n₁') (C₂.addZero n₂')
      (stdAuxInnerProduct ((C₁.addZero n₁').n + (C₂.addZero n₂').n)))
    (hG2 : S₂.Glued κ₂) (hF2 : FloerGluingFormula d₂ S₂ κ₂ Φ₂) :
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂ := by
  let I₁ := stdAuxInnerProduct (C₁.n + C₂.n)
  let I₂ := stdAuxInnerProduct ((C₁.addZero n₁').n + (C₂.addZero n₂').n)
  let L := max (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I₁)
    (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.addZero n₁') (C₂.addZero n₂') I₂)
  have hLp : Lpreglue hPreglue m₁ m₂ hm A ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨d, hP, hL2d⟩ := Classical.choose_spec (hPreglue.1 m₁ m₂ hm A) L hLp
  have hLl1 : Llinear hLinear m₁ m₂ hm A C₁ C₂ I₁ ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hLl2 : Llinear hLinear m₁ m₂ hm A (C₁.addZero n₁') (C₂.addZero n₂') I₂ ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨Sa, κa, hMa, hGa⟩ := Classical.choose_spec (hLinear m₁ m₂ hm A C₁ C₂ I₁) L d hP hL2d hLl1
  obtain ⟨Φa, hFa, _⟩ := hFormula d Sa κa
  obtain ⟨Sb, κb, hMb, hGb⟩ :=
    Classical.choose_spec (hLinear m₁ m₂ hm A (C₁.addZero n₁') (C₂.addZero n₂') I₂) L d hP hL2d hLl2
  obtain ⟨Φb, hFb, _⟩ := hFormula d Sb κb
  have hEq : Φa = Φb :=
    (hStabAlg hFormula).1 d C₁ C₂ n₁' n₂' Sa Sb κa κb Φa Φb hMa hGa hFa hMb hGb hFb
  have c1 : FloerGluingCompat h d₁ d Φ₁ Φa :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A C₁ C₂ I₁
      L₁ L d₁ d S₁ Sa κ₁ κa Φ₁ Φa hP1 hL1 hM1 hG1 hF1 hP (le_max_left _ _) hMa hGa hFa
  have c2 : FloerGluingCompat h d d₂ Φb Φ₂ :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A
      (C₁.addZero n₁') (C₂.addZero n₂') I₂
      L L₂ d d₂ Sb S₂ κb κ₂ Φb Φ₂ hP (le_max_right _ _) hMb hGb hFb hP2 hL2 hM2 hG2 hF2
  rw [hEq] at c1
  exact compat_trans h c1 c2

private theorem stabHom_compat
    (hDiagram : FloerGluingDiagramIndep) (hStabHom : FloerGluingStabHomIndep)
    (A : FloerTube q)
    (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
    (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂) κ₁ κ₂ Φ₁ Φ₂
    (hP1 : d₁.IsPregluing A L₁)
    (hL1 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.addZero C₁'.n) (C₂.addZero C₂'.n)
      (stdAuxInnerProduct ((C₁.addZero C₁'.n).n + (C₂.addZero C₂'.n).n)) ≤ L₁)
    (hM1 : S₁.Matches (C₁.addZero C₁'.n) (C₂.addZero C₂'.n)
      (stdAuxInnerProduct ((C₁.addZero C₁'.n).n + (C₂.addZero C₂'.n).n)))
    (hG1 : S₁.Glued κ₁) (hF1 : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (hP2 : d₂.IsPregluing A L₂)
    (hL2 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂')
      (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)) ≤ L₂)
    (hM2 : S₂.Matches (C₁.append C₁') (C₂.append C₂')
      (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)))
    (hG2 : S₂.Glued κ₂) (hF2 : FloerGluingFormula d₂ S₂ κ₂ Φ₂) :
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂ := by
  let I₁ := stdAuxInnerProduct ((C₁.addZero C₁'.n).n + (C₂.addZero C₂'.n).n)
  let I₂ := stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)
  let M := max (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.addZero C₁'.n) (C₂.addZero C₂'.n) I₁)
    (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') I₂)
  obtain ⟨L, d, Sa, Sb, κa, κb, Φa, Φb, hLM, hP, _, hMa, hGa, hFa, hMb, hGb, hFb, hEq⟩ :=
    hStabHom hFormula hPreglue hLinear m₁ m₂ hm A C₁ C₁' C₂ C₂' M
  have c1 : FloerGluingCompat h d₁ d Φ₁ Φa :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A
      (C₁.addZero C₁'.n) (C₂.addZero C₂'.n) I₁
      L₁ L d₁ d S₁ Sa κ₁ κa Φ₁ Φa hP1 hL1 hM1 hG1 hF1 hP ((le_max_left _ _).trans hLM) hMa hGa hFa
  have c2 : FloerGluingCompat h d d₂ Φb Φ₂ :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A
      (C₁.append C₁') (C₂.append C₂') I₂
      L L₂ d d₂ Sb S₂ κb κ₂ Φb Φ₂ hP ((le_max_right _ _).trans hLM) hMb hGb hFb hP2 hL2 hM2 hG2 hF2
  rw [hEq] at c1
  exact compat_trans h c1 c2

private theorem swap_compat
    (hDiagram : FloerGluingDiagramIndep) (hStabAlg : FloerGluingStabAlgIndep)
    (A : FloerTube q)
    (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
    (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂) κ₁ κ₂ Φ₁ Φ₂
    (hP1 : d₁.IsPregluing A L₁)
    (hL1 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂')
      (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)) ≤ L₁)
    (hM1 : S₁.Matches (C₁.append C₁') (C₂.append C₂')
      (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)))
    (hG1 : S₁.Glued κ₁) (hF1 : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (hP2 : d₂.IsPregluing A L₂)
    (hL2 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁'.append C₁) (C₂'.append C₂)
      (stdAuxInnerProduct ((C₁'.append C₁).n + (C₂'.append C₂).n)) ≤ L₂)
    (hM2 : S₂.Matches (C₁'.append C₁) (C₂'.append C₂)
      (stdAuxInnerProduct ((C₁'.append C₁).n + (C₂'.append C₂).n)))
    (hG2 : S₂.Glued κ₂) (hF2 : FloerGluingFormula d₂ S₂ κ₂ Φ₂) :
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂ := by
  let I₁ := stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)
  let I₂ := stdAuxInnerProduct ((C₁'.append C₁).n + (C₂'.append C₂).n)
  let L := max (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') I₁)
    (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A (C₁'.append C₁) (C₂'.append C₂) I₂)
  have hLp : Lpreglue hPreglue m₁ m₂ hm A ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨d, hP, hL2d⟩ := Classical.choose_spec (hPreglue.1 m₁ m₂ hm A) L hLp
  have hLl1 : Llinear hLinear m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') I₁ ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hLl2 : Llinear hLinear m₁ m₂ hm A (C₁'.append C₁) (C₂'.append C₂) I₂ ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨Sa, κa, hMa, hGa⟩ :=
    Classical.choose_spec (hLinear m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') I₁) L d hP hL2d hLl1
  obtain ⟨Φa, hFa, _⟩ := hFormula d Sa κa
  obtain ⟨Sb, κb, hMb, hGb⟩ :=
    Classical.choose_spec (hLinear m₁ m₂ hm A (C₁'.append C₁) (C₂'.append C₂) I₂) L d hP hL2d hLl2
  obtain ⟨Φb, hFb, _⟩ := hFormula d Sb κb
  have hEq : Φa = Φb :=
    (hStabAlg hFormula).2 d C₁ C₁' C₂ C₂' Sa Sb κa κb Φa Φb hMa hGa hFa hMb hGb hFb
  have c1 : FloerGluingCompat h d₁ d Φ₁ Φa :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A
      (C₁.append C₁') (C₂.append C₂') I₁
      L₁ L d₁ d S₁ Sa κ₁ κa Φ₁ Φa hP1 hL1 hM1 hG1 hF1 hP (le_max_left _ _) hMa hGa hFa
  have c2 : FloerGluingCompat h d d₂ Φb Φ₂ :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A
      (C₁'.append C₁) (C₂'.append C₂) I₂
      L L₂ d d₂ Sb S₂ κb κ₂ Φb Φ₂ hP (le_max_right _ _) hMb hGb hFb hP2 hL2 hM2 hG2 hF2
  rw [hEq] at c1
  exact compat_trans h c1 c2

private theorem tube_compat
    (hDiagram : FloerGluingDiagramIndep) (hTube : FloerGluingTubeIndep)
    (A₁ A₂ : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂) κ₁ κ₂ Φ₁ Φ₂
    (hP1 : d₁.IsPregluing A₁ L₁)
    (hL1 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A₁ C₁ C₂ I ≤ L₁)
    (hM1 : S₁.Matches C₁ C₂ I) (hG1 : S₁.Glued κ₁) (hF1 : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (hP2 : d₂.IsPregluing A₂ L₂)
    (hL2 : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A₂ C₁ C₂ I ≤ L₂)
    (hM2 : S₂.Matches C₁ C₂ I) (hG2 : S₂.Glued κ₂) (hF2 : FloerGluingFormula d₂ S₂ κ₂ Φ₂) :
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂ := by
  let M := max (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A₁ C₁ C₂ I)
    (Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A₂ C₁ C₂ I)
  obtain ⟨L, da, db, Sa, Sb, κa, κb, Φa, Φb, hLM,
      hPa, _, hMa, hGa, hFa, hPb, _, hMb, hGb, hFb, hCab⟩ :=
    hTube hFormula hPreglue hLinear h m₁ m₂ hm A₁ A₂ C₁ C₂ I M
  have c1 : FloerGluingCompat h d₁ da Φ₁ Φa :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A₁ C₁ C₂ I
      L₁ L d₁ da S₁ Sa κ₁ κa Φ₁ Φa hP1 hL1 hM1 hG1 hF1 hPa ((le_max_left _ _).trans hLM) hMa hGa hFa
  have c2 : FloerGluingCompat h db d₂ Φb Φ₂ :=
    sameChoice_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram A₂ C₁ C₂ I
      L L₂ db d₂ Sb S₂ κb κ₂ Φb Φ₂ hPb ((le_max_right _ _).trans hLM) hMb hGb hFb hP2 hL2 hM2 hG2 hF2
  exact compat_trans h c1 (compat_trans h hCab c2)

private theorem toRef_compat
    (hDiagram : FloerGluingDiagramIndep)
    (hInner : FloerGluingInnerIndep)
    (hStabAlg : FloerGluingStabAlgIndep)
    (hStabHom : FloerGluingStabHomIndep)
    (hTube : FloerGluingTubeIndep)
    (A Astar : FloerTube q)
    (C₁ C1star : FloerCompactStabilization m₁) (C₂ C2star : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (L Lstar : ℝ) (d dstar : FloerGluingDiagram m₁ m₂)
    (S : FloerStabilization d) (Sstar : FloerStabilization dstar) κ κstar Φ Φstar
    (hP : d.IsPregluing A L)
    (hL : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I ≤ L)
    (hM : S.Matches C₁ C₂ I) (hG : S.Glued κ) (hF : FloerGluingFormula d S κ Φ)
    (hPstar : dstar.IsPregluing Astar Lstar)
    (hLstar : Lthresh hFormula hPreglue hLinear hNeck h m₁ m₂ hm Astar C1star C2star
      (stdAuxInnerProduct (C1star.n + C2star.n)) ≤ Lstar)
    (hMstar : Sstar.Matches C1star C2star (stdAuxInnerProduct (C1star.n + C2star.n)))
    (hGstar : Sstar.Glued κstar) (hFstar : FloerGluingFormula dstar Sstar κstar Φstar) :
    FloerGluingCompat h d dstar Φ Φstar := by
  let I0 := stdAuxInnerProduct (C₁.n + C₂.n)
  let I1 := stdAuxInnerProduct ((C₁.addZero C1star.n).n + (C₂.addZero C2star.n).n)
  let I2 := stdAuxInnerProduct ((C₁.append C1star).n + (C₂.append C2star).n)
  let I3 := stdAuxInnerProduct ((C1star.append C₁).n + (C2star.append C₂).n)
  let I4 := stdAuxInnerProduct ((C1star.addZero C₁.n).n + (C2star.addZero C₂.n).n)
  let I5 := stdAuxInnerProduct (C1star.n + C2star.n)
  obtain ⟨d0, S0, κ0, Φ0, hP0, _, hM0, hG0, hF0⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C₁ C₂ I0 _ le_rfl
  obtain ⟨d1, S1, κ1, Φ1, hP1, _, hM1, hG1, hF1⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A
      (C₁.addZero C1star.n) (C₂.addZero C2star.n) I1 _ le_rfl
  obtain ⟨d2, S2, κ2, Φ2, hP2, _, hM2, hG2, hF2⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A
      (C₁.append C1star) (C₂.append C2star) I2 _ le_rfl
  obtain ⟨d3, S3, κ3, Φ3, hP3, _, hM3, hG3, hF3⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A
      (C1star.append C₁) (C2star.append C₂) I3 _ le_rfl
  obtain ⟨d4, S4, κ4, Φ4, hP4, _, hM4, hG4, hF4⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A
      (C1star.addZero C₁.n) (C2star.addZero C₂.n) I4 _ le_rfl
  obtain ⟨d5, S5, κ5, Φ5, hP5, _, hM5, hG5, hF5⟩ :=
    exists_realization hFormula hPreglue hLinear hNeck h m₁ m₂ hm A C1star C2star I5 _ le_rfl
  have c0 : FloerGluingCompat h d d0 Φ Φ0 :=
    inner_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hInner A C₁ C₂ I I0
      L _ d d0 S S0 κ κ0 Φ Φ0 hP hL hM hG hF hP0 le_rfl hM0 hG0 hF0
  have c1 : FloerGluingCompat h d0 d1 Φ0 Φ1 :=
    addZero_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hStabAlg A C₁ C₂
      C1star.n C2star.n _ _ d0 d1 S0 S1 κ0 κ1 Φ0 Φ1 hP0 le_rfl hM0 hG0 hF0 hP1 le_rfl hM1 hG1 hF1
  have c2 : FloerGluingCompat h d1 d2 Φ1 Φ2 :=
    stabHom_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hStabHom A
      C₁ C1star C₂ C2star _ _ d1 d2 S1 S2 κ1 κ2 Φ1 Φ2 hP1 le_rfl hM1 hG1 hF1 hP2 le_rfl hM2 hG2 hF2
  have c3 : FloerGluingCompat h d2 d3 Φ2 Φ3 :=
    swap_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hStabAlg A
      C₁ C1star C₂ C2star _ _ d2 d3 S2 S3 κ2 κ3 Φ2 Φ3 hP2 le_rfl hM2 hG2 hF2 hP3 le_rfl hM3 hG3 hF3
  have c4 : FloerGluingCompat h d3 d4 Φ3 Φ4 :=
    compat_symm h (stabHom_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hStabHom A
      C1star C₁ C2star C₂ _ _ d4 d3 S4 S3 κ4 κ3 Φ4 Φ3 hP4 le_rfl hM4 hG4 hF4 hP3 le_rfl hM3 hG3 hF3)
  have c5 : FloerGluingCompat h d4 d5 Φ4 Φ5 :=
    compat_symm h (addZero_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hStabAlg A
      C1star C2star C₁.n C₂.n _ _ d5 d4 S5 S4 κ5 κ4 Φ5 Φ4 hP5 le_rfl hM5 hG5 hF5 hP4 le_rfl hM4 hG4 hF4)
  have c6 : FloerGluingCompat h d5 dstar Φ5 Φstar :=
    tube_compat hFormula hPreglue hLinear hNeck h m₁ m₂ hm hDiagram hTube A Astar C1star C2star I5
      _ Lstar d5 dstar S5 Sstar κ5 κstar Φ5 Φstar hP5 le_rfl hM5 hG5 hF5 hPstar hLstar hMstar hGstar hFstar
  exact compat_trans h c0 (compat_trans h c1 (compat_trans h c2
    (compat_trans h c3 (compat_trans h c4 (compat_trans h c5 c6)))))

end ChoiceThreshold

/-- Target theorem for `XT3_FA2_HOFER_GLUE_INDEP`: choice independence of kernel gluing
assembled from the six flat subcards. -/
theorem proved : FloerGluingChoiceIndepStep := by
  intro hFormula hPreglue hLinear h
  intro T p q r k δ m₁ m₂ hm
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let R₀ : FloerTube q → (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
      (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ :=
    fun A n₁ n₂ L₁ L₂ innerF =>
      if hP :
        Function.Surjective (stabilizedValue m₁.op L₁) ∧
        (∀ a : Aux n₁, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₁.tgt.rel (L₁ a) η ∧
          ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
        Function.Surjective (stabilizedValue m₂.op L₂) ∧
        (∀ a : Aux n₂, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₂.tgt.rel (L₂ a) η ∧
          ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
        (∀ a b, innerF a b = innerF b a) ∧
        (∀ a, 0 ≤ innerF a a) ∧
        (∀ a, innerF a a = 0 ↔ a = 0)
      then
        Lthresh hFormula hPreglue hLinear Neck.proved h m₁ m₂ hm A
          ⟨n₁, L₁, hP.1, hP.2.1⟩
          ⟨n₂, L₂, hP.2.2.1, hP.2.2.2.1⟩
          ⟨innerF, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩
      else 0
  refine ⟨R₀, ?_⟩
  intro A₁ A₂ L₁ L₂ d₁ d₂ S₁ S₂ κ₁ κ₂ Φ₁ Φ₂ t hP1 hR1 hG1 hF1 hP2 hR2 hG2 hF2
  let Astar : FloerTube q := Classical.choice (floerTubeAnalysis.1 T q)
  let C1star : FloerCompactStabilization m₁ := Classical.choice (hPreglue.2 m₁)
  let C2star : FloerCompactStabilization m₂ := Classical.choice (hPreglue.2 m₂)
  obtain ⟨dstar, Sstar, κstar, Φstar, hPstar, _, hMstar, hGstar, hFstar⟩ :=
    exists_realization hFormula hPreglue hLinear Neck.proved h m₁ m₂ hm Astar C1star C2star
      (stdAuxInnerProduct (C1star.n + C2star.n)) _ le_rfl
  have hP₁_prop :
      Function.Surjective (stabilizedValue m₁.op S₁.L₁) ∧
      (∀ a : Aux S₁.n₁, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₁.tgt.rel (S₁.L₁ a) η ∧
        ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
      Function.Surjective (stabilizedValue m₂.op S₁.L₂) ∧
      (∀ a : Aux S₁.n₂, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₂.tgt.rel (S₁.L₂ a) η ∧
        ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
      (∀ a b, S₁.innerF a b = S₁.innerF b a) ∧
      (∀ a, 0 ≤ S₁.innerF a a) ∧
      (∀ a, S₁.innerF a a = 0 ↔ a = 0) :=
    ⟨S₁.surj₁, S₁.away₁, S₁.surj₂, S₁.away₂, S₁.innerF_symm, S₁.innerF_nonneg, S₁.innerF_pos⟩
  have hP₂_prop :
      Function.Surjective (stabilizedValue m₁.op S₂.L₁) ∧
      (∀ a : Aux S₂.n₁, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₁.tgt.rel (S₂.L₁ a) η ∧
        ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
      Function.Surjective (stabilizedValue m₂.op S₂.L₂) ∧
      (∀ a : Aux S₂.n₂, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₂.tgt.rel (S₂.L₂ a) η ∧
        ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
      (∀ a b, S₂.innerF a b = S₂.innerF b a) ∧
      (∀ a, 0 ≤ S₂.innerF a a) ∧
      (∀ a, S₂.innerF a a = 0 ↔ a = 0) :=
    ⟨S₂.surj₁, S₂.away₁, S₂.surj₂, S₂.away₂, S₂.innerF_symm, S₂.innerF_nonneg, S₂.innerF_pos⟩
  have hL1' : Lthresh hFormula hPreglue hLinear Neck.proved h m₁ m₂ hm A₁
      ⟨S₁.n₁, S₁.L₁, S₁.surj₁, S₁.away₁⟩
      ⟨S₁.n₂, S₁.L₂, S₁.surj₂, S₁.away₂⟩
      ⟨S₁.innerF, S₁.innerF_symm, S₁.innerF_nonneg, S₁.innerF_pos⟩ ≤ L₁ := by
    simpa only [R₀, dif_pos hP₁_prop] using hR1
  have hL2' : Lthresh hFormula hPreglue hLinear Neck.proved h m₁ m₂ hm A₂
      ⟨S₂.n₁, S₂.L₁, S₂.surj₁, S₂.away₁⟩
      ⟨S₂.n₂, S₂.L₂, S₂.surj₂, S₂.away₂⟩
      ⟨S₂.innerF, S₂.innerF_symm, S₂.innerF_nonneg, S₂.innerF_pos⟩ ≤ L₂ := by
    simpa only [R₀, dif_pos hP₂_prop] using hR2
  have h1 : FloerGluingCompat h d₁ dstar Φ₁ Φstar :=
    toRef_compat hFormula hPreglue hLinear Neck.proved h
      m₁ m₂ hm Diagram.proved Inner.proved StabAlg.proved StabHom.proved Tube.proved A₁ Astar
      ⟨S₁.n₁, S₁.L₁, S₁.surj₁, S₁.away₁⟩ C1star
      ⟨S₁.n₂, S₁.L₂, S₁.surj₂, S₁.away₂⟩ C2star
      ⟨S₁.innerF, S₁.innerF_symm, S₁.innerF_nonneg, S₁.innerF_pos⟩
      L₁ _ d₁ dstar S₁ Sstar κ₁ κstar Φ₁ Φstar
      hP1 hL1' ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ hG1 hF1
      hPstar le_rfl hMstar hGstar hFstar
  have h2 : FloerGluingCompat h d₂ dstar Φ₂ Φstar :=
    toRef_compat hFormula hPreglue hLinear Neck.proved h
      m₁ m₂ hm Diagram.proved Inner.proved StabAlg.proved StabHom.proved Tube.proved A₂ Astar
      ⟨S₂.n₁, S₂.L₁, S₂.surj₁, S₂.away₁⟩ C1star
      ⟨S₂.n₂, S₂.L₂, S₂.surj₂, S₂.away₂⟩ C2star
      ⟨S₂.innerF, S₂.innerF_symm, S₂.innerF_nonneg, S₂.innerF_pos⟩
      L₂ _ d₂ dstar S₂ Sstar κ₂ κstar Φ₂ Φstar
      hP2 hL2' ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ hG2 hF2
      hPstar le_rfl hMstar hGstar hFstar
  exact compat_trans h h1 (compat_symm h h2) t

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep

end
