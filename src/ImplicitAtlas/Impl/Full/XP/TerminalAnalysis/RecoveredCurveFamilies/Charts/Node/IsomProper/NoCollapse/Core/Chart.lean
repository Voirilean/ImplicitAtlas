import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic

/-!
# Node coordinates with their inverse, and holomorphic discs at smooth points
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy

variable {g n : ℕ} (F : CurveFamilyData g n)

/-- Holomorphic coordinates `X Y = τ` at the node `q` of the fibre over `b`, with inverse `P`. -/
structure NChart (b : F.B) (q : F.T) where
  O : Set F.T
  V : Set F.B
  X : F.T → ℂ
  Y : F.T → ℂ
  τ : F.B → ℂ
  δ : ℝ
  P : ℂ → ℂ → F.B → F.T
  hO : IsOpen O
  hV : IsOpen V
  bV : b ∈ V
  δpos : 0 < δ
  hX : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O
  hY : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O
  mem : ∀ z ∈ O, F.F.proj z ∈ V ∧ ‖X z‖ < δ ∧ ‖Y z‖ < δ ∧ X z * Y z = τ (F.F.proj z)
  inj : ∀ z ∈ O, ∀ z' ∈ O, F.F.proj z = F.F.proj z' → X z = X z' → Y z = Y z' → z = z'
  node : ∀ z ∈ O, (z ∉ Sm F ↔ X z = 0 ∧ Y z = 0)
  surj : ∀ s ∈ V, ∀ x y : ℂ, ‖x‖ < δ → ‖y‖ < δ → x * y = τ s →
    P x y s ∈ O ∧ F.F.proj (P x y s) = s ∧ X (P x y s) = x ∧ Y (P x y s) = y
  cont : ContinuousOn (fun w : ℂ × ℂ × F.B => P w.1 w.2.1 w.2.2)
    {w | ‖w.1‖ < δ ∧ ‖w.2.1‖ < δ ∧ w.2.2 ∈ V}
  qO : q ∈ O
  qX : X q = 0
  qY : Y q = 0
  qproj : F.F.proj q = b

variable {F}

/-- Exchange the two branches. -/
def NChart.swap {b : F.B} {q : F.T} (C : NChart F b q) : NChart F b q where
  O := C.O
  V := C.V
  X := C.Y
  Y := C.X
  τ := C.τ
  δ := C.δ
  P := fun x y s => C.P y x s
  hO := C.hO
  hV := C.hV
  bV := C.bV
  δpos := C.δpos
  hX := C.hY
  hY := C.hX
  mem := fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := C.mem z hz
    exact ⟨h1, h3, h2, by rw [mul_comm]; exact h4⟩
  inj := fun z hz z' hz' h1 h2 h3 => C.inj z hz z' hz' h1 h3 h2
  node := fun z hz => (C.node z hz).trans and_comm
  surj := fun s hs x y hx hy hxy => by
    obtain ⟨h1, h2, h3, h4⟩ := C.surj s hs y x hy hx (by rw [mul_comm]; exact hxy)
    exact ⟨h1, h2, h4, h3⟩
  cont := by
    refine C.cont.comp (f := fun w : ℂ × ℂ × F.B => (w.2.1, w.1, w.2.2)) ?_ ?_
    · exact (continuous_snd.fst.prod_mk (continuous_fst.prod_mk continuous_snd.snd)).continuousOn
    · exact fun w hw => ⟨hw.2.1, hw.1, hw.2.2⟩
  qO := C.qO
  qX := C.qY
  qY := C.qX
  qproj := C.qproj

theorem exists_nchart (hg : stableRange g n) {b : F.B} {q : F.T} (hq : F.F.proj q = b)
    (hn : q ∉ Sm F) : Nonempty (NChart F b q) := by
  obtain ⟨m, a, bc, hpa, hap, hmaps, ha, has, hb, hbs, hid⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g n hg F q hn
  have h0t : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ a.target := by
    have := a.map_source hpa
    rwa [hap] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 a.open_target 0 h0t
  set O : Set F.T := a.source ∩ a ⁻¹' ball 0 δ with hO
  set V : Set F.B := bc.source ∩ bc ⁻¹' {w : ℂ × (Fin m → ℂ) | ‖w.2‖ < δ} with hV
  have hOo : IsOpen O := a.isOpen_inter_preimage isOpen_ball
  have hVo : IsOpen V := bc.isOpen_inter_preimage (isOpen_lt continuous_snd.norm continuous_const)
  have hnorm : ∀ w : ℂ × ℂ × (Fin m → ℂ),
      w ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ↔ ‖w.1‖ < δ ∧ ‖w.2.1‖ < δ ∧ ‖w.2.2‖ < δ := by
    intro w
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  have hsurj : ∀ s ∈ V, ∀ x y : ℂ, ‖x‖ < δ → ‖y‖ < δ → x * y = (bc s).1 →
      a.symm (x, y, (bc s).2) ∈ O ∧ F.F.proj (a.symm (x, y, (bc s).2)) = s ∧
        (a (a.symm (x, y, (bc s).2))).1 = x ∧ (a (a.symm (x, y, (bc s).2))).2.1 = y := by
    intro s hs x y hx hy hxy
    set v : ℂ × ℂ × (Fin m → ℂ) := (x, y, (bc s).2) with hv
    have hvb : v ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ := (hnorm v).2 ⟨hx, hy, hs.2⟩
    have hvt : v ∈ a.target := hball hvb
    have hza : a.symm v ∈ a.source := a.map_target hvt
    have haz : a (a.symm v) = v := a.right_inv hvt
    have hpr : F.F.proj (a.symm v) = s := by
      refine bc.injOn (hmaps hza) hs.1 ?_
      rw [hid _ hza, haz]
      exact Prod.ext hxy rfl
    refine ⟨⟨hza, ?_⟩, hpr, ?_, ?_⟩
    · rw [mem_preimage, haz]
      exact hvb
    · rw [haz]
    · rw [haz]
  have hbq : b ∈ bc.source := hq ▸ hmaps hpa
  have hb0 : bc b = 0 := by
    rw [← hq, hid q hpa, hap]
    simp
  refine ⟨{
    O := O, V := V, X := fun z => (a z).1, Y := fun z => (a z).2.1, τ := fun s => (bc s).1,
    δ := δ, P := fun x y s => a.symm (x, y, (bc s).2), hO := hOo, hV := hVo,
    bV := ⟨hbq, ?_⟩, δpos := hδ, hX := ?_, hY := ?_, mem := ?_, inj := ?_, node := ?_,
    surj := hsurj, cont := ?_, qO := ⟨hpa, ?_⟩, qX := ?_, qY := ?_, qproj := hq }⟩
  · rw [mem_preimage, hb0]
    simpa using hδ
  · exact (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_left)
  · exact ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_left)
  · intro z hz
    have hz' := (hnorm (a z)).1 hz.2
    have hi := hid z hz.1
    refine ⟨⟨hmaps hz.1, ?_⟩, hz'.1, hz'.2.1, ?_⟩
    · change ‖(bc (F.F.proj z)).2‖ < δ
      rw [hi]
      exact hz'.2.2
    · change (a z).1 * (a z).2.1 = (bc (F.F.proj z)).1
      rw [hi]
  · intro z hz z' hz' hpr hX hY
    have h2 : (a z).2.2 = (a z').2.2 := by
      have h1 := congrArg bc hpr
      rw [hid z hz.1, hid z' hz'.1] at h1
      exact (Prod.ext_iff.1 h1).2
    exact a.injOn hz.1 hz'.1 (Prod.ext hX (Prod.ext hY h2))
  · intro z hz
    have hza : z ∈ a.source := hz.1
    have hzb : F.F.proj z ∈ bc.source := hmaps hza
    letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
    letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
    have hω : (1 : WithTop ℕ∞) ≤ ω := le_top
    have hae : a.MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) :=
      ⟨ha.mdifferentiableOn hω, has.mdifferentiableOn hω⟩
    have hbe : bc.MDifferentiable 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin m → ℂ)) :=
      ⟨hb.mdifferentiableOn hω, hbs.mdifferentiableOn hω⟩
    set M : ℂ × ℂ × (Fin m → ℂ) → ℂ × (Fin m → ℂ) := fun w => (w.1 * w.2.1, w.2.2) with hM
    set DM : (ℂ × ℂ × (Fin m → ℂ)) →L[ℂ] (ℂ × (Fin m → ℂ)) :=
      (((a z).1 • ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) +
        (a z).2.1 • ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).prod
        ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ))))) with hDM
    have hMd : HasFDerivAt M DM (a z) := by
      have h1 : HasFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))) (a z) :=
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.2.1)
          ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) (a z) :=
        ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).hasFDerivAt
      have h3 : HasFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.2.2)
          ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) (a z) :=
        ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).hasFDerivAt
      exact (h1.mul h2).prod h3
    have hMm : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin m → ℂ)) M (a z) :=
      hMd.differentiableAt.mdifferentiableAt
    have haz : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) a z :=
      hae.mdifferentiableAt hza
    have hMt : M (a z) ∈ bc.target := by
      have h1 := bc.map_source hzb
      rwa [hid z hza] at h1
    have hbs' : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) bc.symm (M (a z)) :=
      hbe.mdifferentiableAt_symm hMt
    have heq : F.F.proj =ᶠ[𝓝 z] (bc.symm ∘ M) ∘ a := by
      filter_upwards [a.open_source.mem_nhds hza] with y hy
      have h1 : bc (F.F.proj y) = M (a y) := hid y hy
      change F.F.proj y = bc.symm (M (a y))
      rw [← h1, bc.left_inv (hmaps hy)]
    have hder : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z =
        (mfderiv 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) bc.symm (M (a z))).comp
          ((mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin m → ℂ)) M (a z)).comp
            (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) a z)) := by
      rw [heq.mfderiv_eq, mfderiv_comp z (hbs'.comp _ hMm) haz, mfderiv_comp (a z) hbs' hMm]
      rfl
    have hMfd : mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin m → ℂ)) M (a z) = DM := by
      rw [mfderiv_eq_fderiv]
      exact hMd.fderiv
    have hsur : Function.Surjective
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z) ↔
        Function.Surjective DM := by
      rw [hder, ← hMfd]
      have h1 := hbe.symm.mfderiv_bijective (x := M (a z)) hMt
      have h2 := hae.mfderiv_bijective hza
      constructor
      · intro h w
        obtain ⟨v, hv⟩ := h (mfderiv 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) bc.symm
          (M (a z)) w)
        exact ⟨_, h1.1 hv⟩
      · intro h
        exact h1.2.comp (h.comp h2.2)
    have hreal := surjective_real_iff (E := TotalModel g n) (F' := BaseModel g n) F.F.proj z
      (F.hol.mdifferentiableAt hω)
    have hmodel : Function.Surjective DM ↔ ¬ ((a z).1 = 0 ∧ (a z).2.1 = 0) := by
      have hDMa : ∀ w : ℂ × ℂ × (Fin m → ℂ),
          DM w = ((a z).1 * w.2.1 + (a z).2.1 * w.1, w.2.2) := fun w => rfl
      constructor
      · rintro h ⟨hx, hy⟩
        obtain ⟨w, hw⟩ := h (1, 0)
        rw [hDMa, hx, hy] at hw
        have h1 := congrArg Prod.fst hw
        simp at h1
      · intro h w
        by_cases hx : (a z).1 = 0
        · have hy : (a z).2.1 ≠ 0 := fun hy => h ⟨hx, hy⟩
          refine ⟨(w.1 / (a z).2.1, 0, w.2), ?_⟩
          rw [hDMa]
          refine Prod.ext ?_ rfl
          dsimp only
          rw [mul_zero, zero_add, mul_div_cancel₀ _ hy]
        · refine ⟨(0, w.1 / (a z).1, w.2), ?_⟩
          rw [hDMa]
          refine Prod.ext ?_ rfl
          dsimp only
          rw [mul_zero, add_zero, mul_div_cancel₀ _ hx]
    change ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj z) ↔ _
    rw [hreal, hsur, hmodel, not_not]
  · have hτ : ContinuousOn (fun w : ℂ × ℂ × F.B => (w.1, w.2.1, (bc w.2.2).2))
        {w | ‖w.1‖ < δ ∧ ‖w.2.1‖ < δ ∧ w.2.2 ∈ V} := by
      refine continuous_fst.continuousOn.prod (continuous_snd.fst.continuousOn.prod ?_)
      exact (bc.continuousOn.comp continuous_snd.snd.continuousOn fun w hw => hw.2.2.1).snd
    exact a.continuousOn_symm.comp hτ fun w hw => hball ((hnorm _).2 ⟨hw.1, hw.2.1, hw.2.2.2⟩)
  · rw [mem_preimage, hap]
    exact mem_ball_self hδ
  · simp only [hap, Prod.fst_zero]
  · simp only [hap, Prod.snd_zero, Prod.fst_zero]

/-- The neck of a fibre is connected. -/
theorem NChart.neck_preconnected {b : F.B} {q : F.T} (C : NChart F b q) {s : F.B} (hs : s ∈ C.V)
    {ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ C.δ) :
    IsPreconnected {z | z ∈ C.O ∧ F.F.proj z = s ∧ ‖C.X z‖ < ρ ∧ ‖C.Y z‖ < ρ} := by
  have h : {z | z ∈ C.O ∧ F.F.proj z = s ∧ ‖C.X z‖ < ρ ∧ ‖C.Y z‖ < ρ} =
      (fun w : ℂ × ℂ => C.P w.1 w.2 s) ''
        {w : ℂ × ℂ | ‖w.1‖ < ρ ∧ ‖w.2‖ < ρ ∧ w.1 * w.2 = C.τ s} := by
    ext z
    constructor
    · rintro ⟨hz, rfl, hx, hy⟩
      have hm := C.mem z hz
      refine ⟨(C.X z, C.Y z), ⟨hx, hy, hm.2.2.2⟩, ?_⟩
      have h1 := C.surj _ hm.1 (C.X z) (C.Y z) hm.2.1 hm.2.2.1 hm.2.2.2
      exact C.inj _ h1.1 z hz h1.2.1 h1.2.2.1 h1.2.2.2
    · rintro ⟨w, ⟨hx, hy, hxy⟩, rfl⟩
      have h1 := C.surj s hs w.1 w.2 (hx.trans_le hρδ) (hy.trans_le hρδ) hxy
      exact ⟨h1.1, h1.2.1, by rw [h1.2.2.1]; exact hx, by rw [h1.2.2.2]; exact hy⟩
  rw [h]
  refine (isPreconnected_neck hρ (C.τ s)).image _ ?_
  refine C.cont.comp (f := fun w : ℂ × ℂ => (w.1, w.2, s)) ?_ ?_
  · exact (continuous_fst.prod_mk (continuous_snd.prod_mk continuous_const)).continuousOn
  · exact fun w hw => ⟨hw.1.trans_le hρδ, hw.2.1.trans_le hρδ, hs⟩

/-! ### Discs at smooth points -/

/-- A family of holomorphic coordinate discs in the fibres near the smooth point `p`. -/
structure SDisc (F : CurveFamilyData g n) (b : F.B) (p : F.T) where
  ψ : ℂ → F.B → F.T
  κ : F.T → ℂ
  D : Set F.T
  W : Set F.B
  hD : IsOpen D
  pD : p ∈ D
  hW : IsOpen W
  bW : b ∈ W
  ψ0 : ψ 0 b = p
  mem : ∀ s ∈ W, ∀ w ∈ ball (0:ℂ) 1, F.F.proj (ψ w s) = s ∧ ψ w s ∈ Sm F
  cont : ContinuousOn (fun z : ℂ × F.B => ψ z.1 z.2) (ball (0:ℂ) 1 ×ˢ W)
  holo : ∀ s ∈ W, ∀ w ∈ ball (0:ℂ) 1,
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => ψ w s) w
  left : ∀ s ∈ W, ∀ w ∈ ball (0:ℂ) 1, κ (ψ w s) = w
  right : ∀ y ∈ D, F.F.proj y ∈ W ∧ κ y ∈ ball (0:ℂ) (1/4) ∧ ψ (κ y) (F.F.proj y) = y
  κholo : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω κ D

theorem exists_sdisc {b : F.B} {p : F.T} (hp : F.F.proj p = b) (hs : p ∈ Sm F) {U : Set F.T}
    (hU : U ∈ 𝓝 p) : ∃ d : SDisc F b p, ∀ s ∈ d.W, ∀ w ∈ ball (0:ℂ) 1, d.ψ w s ∈ U := by
  letI := F.geom.total_hausdorff
  obtain ⟨Φ, hΦs, hΦp, hΦh, hΦi, hΦo⟩ := exists_disc F b hp hs
  set e := chartAt (BaseModel g n) b with he
  have hbs : b ∈ e.source := mem_chart_source _ b
  have h0 : (e b, (0 : ℂ)) ∈ Φ.target := hΦp ▸ Φ.map_source hΦs
  have hD0 : Φ.symm (e b, 0) = p := by rw [← hΦp, Φ.left_inv hΦs]
  have hS : Φ.target ∩ Φ.symm ⁻¹' (interior U ∩ Sm F) ∈ 𝓝 (e b, (0:ℂ)) := by
    refine inter_mem (Φ.open_target.mem_nhds h0) ((Φ.continuousAt_symm h0).preimage_mem_nhds ?_)
    rw [hD0]
    exact inter_mem (interior_mem_nhds.2 hU) (F.geom.open_smooth.mem_nhds hs)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  set W : Set F.B := e.source ∩ e ⁻¹' ball (e b) ε with hW
  have hin : ∀ s ∈ W, ∀ w ∈ ball (0:ℂ) 1, (e s, (r:ℂ) * w) ∈ ball (e b, (0:ℂ)) ε := by
    intro s hs w hw
    rw [← ball_prod_same]
    refine ⟨hs.2, ?_⟩
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have : r * ‖w‖ ≤ r := mul_le_of_le_one_right hr0.le hw.le
    rw [hr] at this hr0 ⊢
    linarith
  set D : Set F.T := (Φ.source ∩ Φ ⁻¹' {v | ‖v.2‖ < r / 4}) ∩ F.F.proj ⁻¹' W with hDd
  have hWo : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have hDo : IsOpen D :=
    (Φ.isOpen_inter_preimage (isOpen_lt continuous_snd.norm continuous_const)).inter
      (hWo.preimage F.hol.continuous)
  refine ⟨{
    ψ := fun w s => Φ.symm (e s, (r:ℂ) * w), κ := fun y => (Φ y).2 / (r:ℂ), D := D, W := W,
    hD := hDo, pD := ?_, hW := hWo, bW := ⟨hbs, mem_ball_self hε⟩, ψ0 := ?_, mem := ?_,
    cont := ?_, holo := ?_, left := ?_, right := ?_, κholo := ?_ }, ?_⟩
  · refine ⟨⟨hΦs, ?_⟩, ?_⟩
    · rw [mem_preimage, hΦp]
      show ‖(0:ℂ)‖ < r / 4
      rw [norm_zero]; positivity
    · show F.F.proj p ∈ W
      rw [hp]
      exact ⟨hbs, mem_ball_self hε⟩
  · show Φ.symm (e b, (r:ℂ) * 0) = p
    rw [mul_zero, hD0]
  · intro s hs w hw
    have h1 := hball (hin s hs w hw)
    exact ⟨disc_proj F hΦo hs.1 h1.1, h1.2.2⟩
  · refine Φ.continuousOn_symm.comp ?_ fun z hz => (hball (hin z.2 hz.2 z.1 hz.1)).1
    refine ContinuousOn.prod ?_ (continuous_const.mul continuous_fst).continuousOn
    exact e.continuousOn.comp continuous_snd.continuousOn fun z hz => hz.2.1
  · intro s hs w hw
    have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun w : ℂ => (e s, (r:ℂ) * w)) :=
      (contDiff_const.prod (contDiff_const.mul contDiff_id)).contMDiff
    exact (hΦi.contMDiffAt (Φ.open_target.mem_nhds (hball (hin s hs w hw)).1)).comp w (h1 w)
  · intro s hs w hw
    dsimp only
    rw [Φ.right_inv (hball (hin s hs w hw)).1]
    exact mul_div_cancel_left₀ _ hrc
  · rintro y ⟨⟨hy, hy2⟩, hyW⟩
    refine ⟨hyW, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        div_lt_iff₀ hr0]
      have : ‖(Φ y).2‖ < r / 4 := hy2
      linarith
    · dsimp only
      rw [mul_div_cancel₀ _ hrc, ← (hΦo y hy).2, Prod.mk.eta, Φ.left_inv hy]
  · have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ D :=
      hΦh.mono fun y hy => hy.1.1
    have h2 : ContMDiff 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, ℂ) ω
        (fun v : BaseModel g n × ℂ => v.2 / (r:ℂ)) :=
      (contDiff_snd.div_const _).contMDiff
    exact h2.comp_contMDiffOn h1
  · intro s hs w hw
    exact interior_subset (hball (hin s hs w hw)).2.1

/-! ### The isomorphisms read along a disc -/

variable (F) in
/-- A holomorphic coordinate of the image of a disc under the isomorphisms is holomorphic. -/
theorem differentiableOn_along {a c : ℕ → F.B}
    (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)
    {b : F.B} {p : F.T} (d : SDisc F b p) {O : Set F.T} (hO : IsOpen O) {Q : F.T → ℂ}
    (hQ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q O) {k : ℕ} (hk : a k ∈ d.W)
    (hm : ∀ w ∈ ball (0:ℂ) 1, Rm F a c e k (d.ψ w (a k)) ∈ O) :
    DifferentiableOn ℂ (fun w => Q (Rm F a c e k (d.ψ w (a k)))) (ball (0:ℂ) 1) := by
  intro w₁ hw₁
  refine DifferentiableAt.differentiableWithinAt ?_
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  obtain ⟨L, hL, hLS⟩ := (fam_Rm F a c e).holo k
  have hfib : ∀ᶠ w in 𝓝 w₁, F.F.proj (d.ψ w (a k)) = a k :=
    mem_of_superset (isOpen_ball.mem_nhds hw₁) fun w hw => (d.mem _ hk w hw).1
  obtain ⟨ℓ, hℓ, hℓD⟩ := exists_local_lift F (a k) _ w₁ (d.holo _ hk w₁ hw₁) hfib
    (d.mem _ hk w₁ hw₁).2
  have hmu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => mu F (c k) (L (ℓ w))) w₁ :=
    (contMDiff_mu F (c k) _).comp w₁ ((hL _).comp w₁ hℓ)
  have heq : (fun w => Rm F a c e k (d.ψ w (a k))) =ᶠ[𝓝 w₁] fun w => mu F (c k) (L (ℓ w)) := by
    filter_upwards [hℓD] with w hw
    rw [← hw, hLS]
  have hSD := hmu.congr_of_eventuallyEq heq
  have hv : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q (Rm F a c e k (d.ψ w₁ (a k))) :=
    hQ.contMDiffAt (hO.mem_nhds (hm w₁ hw₁))
  exact (contMDiffAt_iff_contDiffAt.1 (hv.comp w₁ hSD)).differentiableAt le_top

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core
