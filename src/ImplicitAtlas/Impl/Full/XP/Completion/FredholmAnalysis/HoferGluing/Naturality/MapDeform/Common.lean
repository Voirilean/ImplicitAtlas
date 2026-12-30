import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformKersSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic


/-!
# One real transport used in all charts

Extends PathDeform.Family.Kers.Local.TrivDomain to prescribed real
coefficients. The same real transport is needed for both pieces, the
glued trajectory and the short neck, so restrictions away from the
transition region commute exactly with the trivializations.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff Topology


section
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open Set

def CommonSmooth {T : FloerTarget} (P : FloerRealTransport T) : Prop :=
  ∀ a b : T.M, ContDiffOn ℝ ∞
    (fun z : ℝ × T.E × T.E =>
      let m₁ := (extChartAt T.I a).symm z.2.1
      let m₂ := (extChartAt T.I b).symm z.2.2
      (T.toCoords b m₂).comp ((P.map m₁ m₂).comp (T.fromCoords a m₁)))
    {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
      ((extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ P.diagNbhd}

theorem exists_common (F : FloerCylinderInput) :
    ∃ P : FloerRealTransport F.target, CommonSmooth P := by
  obtain ⟨τ⟩ := FloerOperatorFredholm.Approximation.Perturbation.Transport.proved F
  exact ⟨{ diagNbhd := τ.dom, isOpen_diagNbhd := τ.isOpen_dom, diag_mem := τ.diag_mem
           map := fun m₁ m₂ => τ.map 0 m₁ m₂
           map_diag := fun m => τ.map_self 0 m
           smooth_in_charts := transport_smooth F τ }, smooth_realCoeff F τ⟩

def commonDom {T : FloerTarget} (P : FloerRealTransport T) : Set (ℝ × T.M × T.M) :=
  {z | z.2 ∈ P.diagNbhd}

def commonCoeff {T : FloerTarget} (P : FloerRealTransport T) :
    ℝ → T.M → T.M → (T.E →L[ℝ] T.E) := fun _ => P.map

theorem commonOpen {T : FloerTarget} (P : FloerRealTransport T) : IsOpen (commonDom P) :=
  P.isOpen_diagNbhd.preimage continuous_snd

variable (F : FloerCylinderInput) (P : FloerRealTransport F.target)
  (P₀ P₁ : FloerCylinderPath F.target F.p F.q)
private theorem smooth_complexAt (Q : FloerCylinderPath F.target F.p F.q)
    (hQ : Q.admissible F.k F.δ) (a : F.target.M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E =>
      (⟨F.target, F.p, F.q, Q, F.map, F.k, F.δ, hQ⟩ : FloerCylinderInput).complexAt p.1 a p.2)
      (univ ×ˢ (extChartAt F.target.I a).target) := by
  haveI := F.target.σ.finite
  exact contDiffOn_clm_apply.2 fun w =>
    Connection.contDiffOn_complexAt_apply ⟨F.target, F.p, F.q, Q, F.map, F.k, F.δ, hQ⟩ a w

private theorem smooth_complex (hP : CommonSmooth P)
    (h₀ : P₀.admissible F.k F.δ) (h₁ : P₁.admissible F.k F.δ) :
    SmoothCoeff F (commonDom P) (complexCoeff F P P₀ P₁) := by
  intro a b
  have hK : ContDiffOn ℝ ∞ (chartCoeff F (commonCoeff P) a b) (chartDom F (commonDom P) a b) := hP a b
  have hJ₀ := smooth_complexAt F P₀ h₀ a
  have hJ₁ := smooth_complexAt F P₁ h₁ b
  have m₀ : ContDiffOn ℝ ∞ (fun z : ℝ × F.target.E × F.target.E =>
      (⟨F.target, F.p, F.q, P₀, F.map, F.k, F.δ, h₀⟩ : FloerCylinderInput).complexAt z.1 a z.2.1)
      (chartDom F (commonDom P) a b) :=
    hJ₀.comp (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
      fun z hz => ⟨mem_univ _, hz.1⟩
  have m₁ : ContDiffOn ℝ ∞ (fun z : ℝ × F.target.E × F.target.E =>
      (⟨F.target, F.p, F.q, P₁, F.map, F.k, F.δ, h₁⟩ : FloerCylinderInput).complexAt z.1 b z.2.2)
      (chartDom F (commonDom P) a b) :=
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
  have c' := chartCoeff_eq F (commonCoeff P) a b s s₁ s₂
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
    (f₂ (P.map n₁ n₂ (f₁.symm v)) -
      f₂ (K₁ (f₂.symm (f₂ (P.map n₁ n₂ (f₁.symm (f₁ (K₀ (f₁.symm v)))))))))
  rw [f₂.symm_apply_apply, f₁.symm_apply_apply]
  show f₂ ((1 / 2 : ℝ) • (P.map n₁ n₂ (f₁.symm v) - K₁ (P.map n₁ n₂ (K₀ (f₁.symm v))))) = _
  rw [_root_.map_smul, _root_.map_sub]


end

section
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem outward_shift' (u : FloerCylinderMap T p q) (y : PlaneCoord) :
    u.outward true (y + planeDir 0) = u.outward true y :=
  FloerEndMap.Tube.outward_periodic u true y

private theorem shift_one' (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by
  show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
  simp [planeDir]

/-- Construct a `FloerGeometricTrivialization` directly on `floerTrivializationDomain x₀ P c₀`
for a prescribed `FloerNormChoice` `c₀`, exposing the domain explicitly. -/
theorem common_triv (P : FloerRealTransport T) (hsmP : CommonSmooth P) (x₀ : FloerParameterFiber T p q k δ)
    (c₀ : FloerNormChoice x₀.1.raw) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen (floerTrivializationDomain x₀ P c₀) ∧
    x₀ ∈ floerTrivializationDomain x₀ P c₀ ∧
    ∃ g : FloerGeometricTrivialization x₀ (floerTrivializationDomain x₀ P c₀),
      g.transport = P ∧
      g.toTrivialization.srcRef.choice = c₀ ∧
      g.toTrivialization.tgtRef.choice = c₀ := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  obtain ⟨⟨⟨T', p', q', P₀, u₀, k', δ', small₀⟩, w₀⟩, hT, hp, hq, hk, hδ⟩ := x₀
  dsimp only at hT hp hq hk hδ
  subst T
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  subst k
  subst δ
  let F : FloerCylinderInput := ⟨T', p', q', P₀, u₀, k', δ', small₀⟩
  haveI := T'.σ.finite
  let x₀ : FloerParameterFiber T' p' q' k' δ' :=
    ⟨⟨F, w₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩
  let U : Set (FloerParameterFiber T' p' q' k' δ') := floerTrivializationDomain x₀ P c₀
  have hUo : IsOpen U := Open.proved T' p' q' k' δ' x₀ P c₀
  have hmem₀ : x₀ ∈ U := by
    refine ⟨fun y => ⟨P.diag_mem _, ?_, ?_⟩, fun j => (c₀.patch j).inPatch, fun b => c₀.inTube b⟩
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
    have hu : ∀ y : PlaneCoord, IsUnit (P.map (u₀.outward true y) (u₁.outward true y)) :=
      fun y => (hdom y).2.1
    have hv : ∀ y : PlaneCoord, IsUnit (P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y)) := fun y => (hdom y).2.2
    set σs : PlaneCoord → (T'.E ≃L[ℝ] T'.E) := fun y => unitEquiv _ (hu y)
    set σt : PlaneCoord → (T'.E ≃L[ℝ] T'.E) := fun y => unitEquiv _ (hv y)
    have σs_apply : ∀ y v, σs y v = P.map (u₀.outward true y) (u₁.outward true y) v :=
      fun y v => unitEquiv_apply _ _ v
    have σs_symm : ∀ y v, (σs y).symm v =
        Ring.inverse (P.map (u₀.outward true y) (u₁.outward true y)) v :=
      fun y v => unitEquiv_symm_apply _ _ v
    have σt_apply : ∀ y v, σt y v = P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y) v := fun y v => unitEquiv_apply _ _ v
    have σt_symm : ∀ y v, (σt y).symm v = Ring.inverse (P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y)) v := fun y v => unitEquiv_symm_apply _ _ v
    have σt_per : ∀ y v, σt (y + planeDir 0) v = σt y v := by
      intro y v
      rw [σt_apply, σt_apply, outward_shift', outward_shift', shift_one']
    have hsm : SmoothCoeff F (commonDom P) (commonCoeff P) := hsmP
    have hsmQ : SmoothCoeff F (commonDom P) (complexCoeff F P P₀ P₁) :=
      smooth_complex F P P₀ P₁ hsmP small₀ small₁
    have hdiag : ∀ s z, (s, z, z) ∈ commonDom P := fun _ z => P.diag_mem z
    have hdiagR : ∀ s z, (s, z, z) ∈ invDom F (commonDom P) (commonCoeff P) := by
      intro s z
      refine ⟨P.diag_mem z, ?_⟩
      show IsUnit (commonCoeff P s z z)
      rw [commonCoeff, P.map_diag]
      exact isUnit_one
    have hdiagQ : ∀ s z, (s, z, z) ∈ invDom F (commonDom P) (complexCoeff F P P₀ P₁) := by
      intro s z
      exact ⟨P.diag_mem z, isUnit_complexMap_diag (P₀.J s) (P₁.J s) P (P₀.compatible _)
        (P₁.compatible _) z⟩
    obtain ⟨R₀, -, hR₀⟩ := path_stationary P₀
    obtain ⟨R₁, -, hR₁⟩ := path_stationary P₁
    set R := max R₀ R₁
    have J₀st := hR₀ R (le_max_left _ _)
    have J₁st := hR₁ R (le_max_right _ _)
    have stQ : (∀ s, R ≤ s → complexCoeff F P P₀ P₁ s = complexCoeff F P P₀ P₁ R) ∧
        ∀ s, s ≤ -R → complexCoeff F P P₀ P₁ s = complexCoeff F P P₀ P₁ (-R) := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · funext m₁ m₂; simp only [complexCoeff]; rw [J₀st.1 s hs, J₁st.1 s hs]
      · funext m₁ m₂; simp only [complexCoeff]; rw [J₀st.2 s hs, J₁st.2 s hs]
    have h4k : 4 ≤ k' := le_trans (by norm_num) small₀.1
    have h4k' : 4 ≤ k' - 1 := by have h : 6 ≤ k' := small₀.1; omega
    have s01 : ∀ f ∈ (sourceSpace (x := x₀.1) c₀).sub,
        (fun y => σs y (f y)) ∈ (sourceSpace (x := d₁) c₁).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₀ P₁ small₀ small₁ u₀ u₁ w₀ w₁
        (commonDom P) (commonOpen P) hdiag (commonCoeff P) hsm
        ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun y => (hdom y).1) c₀ c₁ k' h4k le_rfl f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => σs y (f y)) = fun y : PlaneCoord =>
          commonCoeff P (y 1) (u₀.outward true y) (u₁.outward true y) (f y) :=
        funext fun y => σs_apply y (f y)
      rwa [e]
    have s10 : ∀ f ∈ (sourceSpace (x := d₁) c₁).sub,
        (fun y => (σs y).symm (f y)) ∈ (sourceSpace (x := x₀.1) c₀).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₁ P₀ small₁ small₀ u₁ u₀ w₁ w₀
        (invDom F (commonDom P) (commonCoeff P)) (isOpen_invDom F (commonOpen P) hsm) hdiagR
        (invCoeff F (commonCoeff P)) (smooth_invCoeff F (commonOpen P) hsm)
        ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun y => ⟨(hdom y).1, hu y⟩) c₁ c₀ k' h4k le_rfl
        f hf.1 hf.2.1 hf.2.2
      have e : (fun y => (σs y).symm (f y)) = fun y : PlaneCoord =>
          invCoeff F (commonCoeff P) (y 1) (u₁.outward true y) (u₀.outward true y) (f y) :=
        funext fun y => σs_symm y (f y)
      rwa [e]
    have t01 : ∀ f ∈ (componentSpace (x := x₀.1) c₀).sub,
        (fun y => σt y (f y)) ∈ (componentSpace (x := d₁) c₁).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₀ P₁ small₀ small₁ u₀ u₁ w₀ w₁
        (commonDom P) (commonOpen P) hdiag (complexCoeff F P P₀ P₁) hsmQ
        ⟨R, stQ.1, stQ.2⟩ (fun y => (hdom y).1) c₀ c₁ (k' - 1) h4k' (Nat.sub_le _ _) f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => σt y (f y)) = fun y : PlaneCoord =>
          complexCoeff F P P₀ P₁ (y 1) (u₀.outward true y) (u₁.outward true y) (f y) :=
        funext fun y => σt_apply y (f y)
      rwa [e]
    have t10 : ∀ f ∈ (componentSpace (x := d₁) c₁).sub,
        (fun y => (σt y).symm (f y)) ∈ (componentSpace (x := x₀.1) c₀).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₁ P₀ small₁ small₀ u₁ u₀ w₁ w₀
        (invDom F (commonDom P) (complexCoeff F P P₀ P₁))
        (isOpen_invDom F (commonOpen P) hsmQ) hdiagQ
        (invCoeff F (complexCoeff F P P₀ P₁)) (smooth_invCoeff F (commonOpen P) hsmQ)
        ⟨R, fun s hs => by unfold invCoeff; rw [stQ.1 s hs],
          fun s hs => by unfold invCoeff; rw [stQ.2 s hs]⟩
        (fun y => ⟨(hdom y).1, hv y⟩) c₁ c₀ (k' - 1) h4k' (Nat.sub_le _ _) f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => (σt y).symm (f y)) = fun y : PlaneCoord =>
          invCoeff F (complexCoeff F P P₀ P₁) (y 1) (u₁.outward true y) (u₀.outward true y) (f y) :=
        funext fun y => σt_symm y (f y)
      rwa [e]
    have r₀ : IsClassRealization W m₀.rel
        ((sourceSpace (x := x₀.1) c₀).sub : Set (PlaneCoord → T'.E))
        (sourceSpace (x := x₀.1) c₀).nrm := by
      have h := m₀.isRealization; rwa [hm₀] at h
    have r₁ : IsClassRealization V ms.rel
        ((sourceSpace (x := d₁) c₁).sub : Set (PlaneCoord → T'.E))
        (sourceSpace (x := d₁) c₁).nrm := by
      have h := ms.isRealization; rwa [hms] at h
    obtain ⟨es, hes⟩ := exists_iso (source_controlled (x := x₀.1) c₀)
      (source_controlled (x := d₁) c₁) σs s01 s10 r₀ r₁
    have q₀ : IsClassRealization Y n₀.rel
        ((targetSpace (x := x₀.1) c₀).sub : Set (PlaneCoord → (PlaneCoord →L[ℝ] T'.E)))
        (targetSpace (x := x₀.1) c₀).nrm := by
      have h := n₀.isRealization; rwa [hn₀] at h
    have q₁ : IsClassRealization Z mt.rel
        ((targetSpace (x := d₁) c₁).sub : Set (PlaneCoord → (PlaneCoord →L[ℝ] T'.E)))
        (targetSpace (x := d₁) c₁).nrm := by
      have h := mt.isRealization; rwa [hmt] at h
    let A : PlaneCoord → ((PlaneCoord →L[ℝ] T'.E) ≃L[ℝ] (PlaneCoord →L[ℝ] T'.E)) :=
      fun y => (ContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ PlaneCoord) (σt y))
    have A_apply : ∀ y (L : PlaneCoord →L[ℝ] T'.E) v, A y L v = σt y (L v) := fun _ _ _ => rfl
    have A_symm : ∀ y (L : PlaneCoord →L[ℝ] T'.E) v, (A y).symm L v = (σt y).symm (L v) :=
      fun _ _ _ => rfl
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
          -((show T'.E →L[ℝ] T'.E from (P₁.J (y 1)).endo (u₁.outward true y)) (σt y (η y v)))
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
      V := V, Z := Z, ms := ms, mt := mt, σs := σs, σt := σt, es := es, et := et
      src_rep := fun w ξ h => hes w ξ h
      tgt_rep := fun w η h => ?_
      src_eq := fun y v => σs_apply y v
      tgt_eq := fun y v => σt_apply y v
      hs := by rw [hm₀, hms]; exact same
      ht := by rw [hn₀, hmt]; exact same }⟩
    have e : floerTransportForm (x₀ := x₀.1) (x := d₁) σt η = fun y => A y (η y) :=
      funext fun _ => ContinuousLinearMap.ext fun _ => rfl
    exact e ▸ het w η h
  have f : ∀ x : U, Slice P x₀ x.1 m₀ n₀ := fun x => Classical.choice (hslice x)
  refine ⟨hUo, hmem₀,
    { W := W, Y := Y
      toTrivialization :=
        { srcRef := m₀, tgtRef := n₀
          Ws := fun x => (f x).V, normedWs := fun x => (f x).nV, spaceWs := fun x => (f x).sV
          Ys := fun x => (f x).Z, normedYs := fun x => (f x).nZ, spaceYs := fun x => (f x).sZ
          srcModel := fun x => (f x).ms, tgtModel := fun x => (f x).mt
          srcTransport := fun x => (f x).σs, tgtTransport := fun x => (f x).σt
          srcIso := fun x => (f x).es, tgtIso := fun x => (f x).et
          src_rep := fun x => (f x).src_rep, tgt_rep := fun x => (f x).tgt_rep }
      transport := P
      inDiagNbhd := fun x y => (x.2.1 y).1
      srcTransport_eq := fun x => (f x).src_eq
      tgtTransport_eq := fun x => (f x).tgt_eq
      same_src_choice := fun x => (f x).hs
      same_tgt_choice := fun x => (f x).ht },
    rfl, hm₀, hn₀⟩

end
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
