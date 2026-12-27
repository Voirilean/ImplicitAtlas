import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivativeTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
Pardon, arXiv:1309.2370v6, proof of C.11.1 and B.5: the pointwise coefficient of the difference
between the transported linearised operator along `u` and the linearised operator along `U`.

In target charts `a` (for `u`) and `b` (for `U`) the transport is a matrix `M(s, u_a, U_b)`.
Since the transport is complex linear, the principal parts cancel and the difference is
multiplication of the coordinates of the section by `Ξ`, which depends on `(s, t)`, the two
coordinate maps and their first derivatives, and vanishes when `u = U` to first order.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
  (value_time value_axis contDiffOn_fieldAt contDiffOn_fderiv_fieldAt)
open scoped ContDiff Topology Manifold

variable {x : FloerOperatorDatum}

/-- `(s, t, (y₁, ∂ₜy₁, ∂ₛy₁, y₂, ∂ₜy₂, ∂ₛy₂))`. -/
abbrev Jet (x : FloerOperatorDatum) := ℝ × ℝ × (Fin 6 → x.raw.target.E)

def yv (w : Jet x) : ℝ × x.raw.target.E × x.raw.target.E := (w.1, w.2.2 0, w.2.2 3)

theorem contDiff_entry (i : Fin 6) : ContDiff ℝ ∞ (fun w : Jet x => w.2.2 i) :=
  (contDiff_apply ℝ x.raw.target.E i).comp (contDiff_snd.comp contDiff_snd)

theorem contDiff_yv : ContDiff ℝ ∞ (yv : Jet x → _) :=
  contDiff_fst.prod ((contDiff_entry 0).prod (contDiff_entry 3))

section Transport

variable (τ : FloerPullbackTransport x.raw) (a b : x.raw.target.M)

def mDom : Set (ℝ × x.raw.target.E × x.raw.target.E) :=
  {z | z.2.1 ∈ (x.raw.localChart a).target ∧ z.2.2 ∈ (x.raw.localChart b).target ∧
    ((x.raw.localChart a).symm z.2.1, (x.raw.localChart b).symm z.2.2) ∈ τ.dom}

/-- The transport in the charts `a` and `b`. -/
def mC (z : ℝ × x.raw.target.E × x.raw.target.E) : x.raw.target.E →L[ℝ] x.raw.target.E :=
  ((x.raw.toCoords b ((x.raw.localChart b).symm z.2.2)).comp
    ((τ.map z.1 ((x.raw.localChart a).symm z.2.1) ((x.raw.localChart b).symm z.2.2)).comp
      (x.raw.fromCoords a z.2.1)) : x.raw.target.E →L[ℝ] x.raw.target.E)

theorem contDiffOn_mC : ContDiffOn ℝ ∞ (mC τ a b) (mDom τ a b) := τ.smooth_map a b

theorem isOpen_mDom : IsOpen (mDom τ a b) := by
  haveI := x.raw.target.σ.manifold
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  set O : Set (ℝ × x.raw.target.E × x.raw.target.E) :=
    {z | z.2.1 ∈ (x.raw.localChart a).target ∧ z.2.2 ∈ (x.raw.localChart b).target} with hO
  have hOo : IsOpen O :=
    ((isOpen_extChartAt_target a).preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_extChartAt_target b).preimage (continuous_snd.comp continuous_snd))
  have hc : ContinuousOn (fun z : ℝ × x.raw.target.E × x.raw.target.E =>
      ((x.raw.localChart a).symm z.2.1, (x.raw.localChart b).symm z.2.2)) O := by
    refine ContinuousOn.prod ?_ ?_
    · exact (continuousOn_extChartAt_symm a).comp
        (continuous_fst.comp continuous_snd).continuousOn (fun z hz => hz.1)
    · exact (continuousOn_extChartAt_symm b).comp
        (continuous_snd.comp continuous_snd).continuousOn (fun z hz => hz.2)
  have h := hc.isOpen_inter_preimage hOo τ.isOpen_dom
  have e : mDom τ a b = O ∩ (fun z => ((x.raw.localChart a).symm z.2.1,
      (x.raw.localChart b).symm z.2.2)) ⁻¹' τ.dom := by
    ext z
    simp only [mDom, hO, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact h

/-- The transport is complex linear in the charts. -/
theorem complexAt_mC {z : ℝ × x.raw.target.E × x.raw.target.E} (hz : z ∈ mDom τ a b)
    (v : x.raw.target.E) :
    x.raw.complexAt z.1 b z.2.2 (mC τ a b z v) =
      mC τ a b z (x.raw.complexAt z.1 a z.2.1 v) := by
  haveI := x.raw.target.σ.manifold
  obtain ⟨h1, h2, h3⟩ := hz
  have key : ∀ (c : x.raw.target.M) (y : x.raw.target.E), y ∈ (x.raw.localChart c).target →
      ∀ u : x.raw.target.E,
      (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.fromCoords c y)
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords c ((x.raw.localChart c).symm y)) u) = u := by
    intro c y hy u
    have hs : (x.raw.localChart c).symm y ∈ (chartAt x.raw.target.B c).source := by
      have := (x.raw.localChart c).map_target hy
      rwa [show x.raw.localChart c = extChartAt x.raw.target.I c from rfl,
        extChartAt_source] at this
    have h := Connection.fromCoords_toCoords x.raw c hs u
    rw [(x.raw.localChart c).right_inv hy] at h
    exact h
  have e1 : ∀ u : x.raw.target.E,
      (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.toCoords a ((x.raw.localChart a).symm z.2.1))
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.fromCoords a z.2.1) u) = u :=
    fun u => Connection.toCoords_fromCoords x.raw a h1 u
  set X1 := (x.raw.localChart a).symm z.2.1 with hX1
  set X2 := (x.raw.localChart b).symm z.2.2 with hX2
  set f1 : x.raw.target.E →L[ℝ] x.raw.target.E := x.raw.fromCoords a z.2.1 with hf1
  set f2 : x.raw.target.E →L[ℝ] x.raw.target.E := x.raw.fromCoords b z.2.2 with hf2
  set g1 : x.raw.target.E →L[ℝ] x.raw.target.E := x.raw.toCoords a X1 with hg1
  set g2 : x.raw.target.E →L[ℝ] x.raw.target.E := x.raw.toCoords b X2 with hg2
  set T : x.raw.target.E →L[ℝ] x.raw.target.E := τ.map z.1 X1 X2 with hT
  set J1 : x.raw.target.E →L[ℝ] x.raw.target.E := (x.raw.path.J z.1).endo X1 with hJ1
  set J2 : x.raw.target.E →L[ℝ] x.raw.target.E := (x.raw.path.J z.1).endo X2 with hJ2
  have hc : ∀ u, J2 (T u) = T (J1 u) := fun u => τ.complex z.1 X1 X2 h3 u
  have k1 : ∀ u, f1 (g1 u) = u := key a z.2.1 h1
  have k2 : ∀ u, f2 (g2 u) = u := key b z.2.2 h2
  change g2 (J2 (f2 (g2 (T (f1 v))))) = g2 (T (f1 (g1 (J1 (f1 v)))))
  rw [k2, k1, hc]

end Transport

section Symbols

variable (C : FloerConnectionData x.raw) (a : x.raw.target.M)

/-- The zeroth order coefficient of `∂ₜ`. -/
def zt (s t : ℝ) (y Dt v : x.raw.target.E) : x.raw.target.E :=
  C.corrected s a y v (Dt - x.raw.fieldAt (t, s) a y) - fderiv ℝ (x.raw.fieldAt (t, s) a) y v

/-- The zeroth order coefficient of `∂ₛ`. -/
def za (s : ℝ) (y Ds v : x.raw.target.E) : x.raw.target.E := C.corrected s a y v Ds

/-- The value of the linearised operator on the basis vector `d`. -/
def princ (s t : ℝ) (y Dt Ds : x.raw.target.E) (d : Fin 2) (v dvt dvs : x.raw.target.E) :
    x.raw.target.E :=
  (1 / 2 : ℝ) • (if d = 0 then
    (dvt + zt C a s t y Dt v) - x.raw.complexAt s a y (dvs + za C a s y Ds v)
  else (dvs + za C a s y Ds v) + x.raw.complexAt s a y (dvt + zt C a s t y Dt v))

theorem principal_eq (s t : ℝ) (d : Fin 2) (v : x.raw.target.E)
    (du dv : (ℝ × ℝ) →L[ℝ] x.raw.target.E) :
    floerPrincipalValue C .trajectory a (t, s) v du dv (floerTS (planeDir d)) =
      princ C a s t (x.raw.localMap a (t, s)) (du (1, 0)) (du (0, 1)) d v (dv (1, 0))
        (dv (0, 1)) := by
  have htor : ∀ e : x.raw.target.E,
      C.corrected s a (x.raw.localMap a (t, s)) e v +
          C.torsion s a (x.raw.localMap a (t, s)) v e =
        C.corrected s a (x.raw.localMap a (t, s)) v e := fun e => by
    rw [C.torsion_apply]
    abel
  fin_cases d
  · rw [show floerTS (planeDir (⟨0, by omega⟩ : Fin 2)) = (1, 0) from floerTS_time,
      value_time]
    simp only [princ, zt, za, Fin.zero_eta, if_pos]
    congr 2
    · rw [map_sub, ← htor (du (1, 0))]
      abel
    · congr 1
      rw [← htor (du (0, 1))]
      abel
  · rw [show floerTS (planeDir (⟨1, by omega⟩ : Fin 2)) = (0, 1) from floerTS_axis,
      value_axis]
    have h1 : ((⟨1, by omega⟩ : Fin 2) = 0) = False := by simp [Fin.ext_iff]
    simp only [princ, zt, za, h1, if_false]
    congr 2
    · rw [← htor (du (0, 1))]
      abel
    · congr 1
      rw [map_sub, ← htor (du (1, 0))]
      abel

end Symbols

section Xi

variable (τ : FloerPullbackTransport x.raw) (C : FloerConnectionData x.raw)
  (a b : x.raw.target.M)

def pDom : Set (Jet x) := {w | yv w ∈ mDom τ a b}

theorem isOpen_pDom : IsOpen (pDom τ a b) :=
  (isOpen_mDom τ a b).preimage contDiff_yv.continuous

def qt (w : Jet x) (v : x.raw.target.E) : x.raw.target.E :=
  mC τ a b (yv w) (zt C a w.1 w.2.1 (w.2.2 0) (w.2.2 1) v) -
    zt C b w.1 w.2.1 (w.2.2 3) (w.2.2 4) (mC τ a b (yv w) v) -
    fderiv ℝ (mC τ a b) (yv w) (0, w.2.2 1, w.2.2 4) v

def qs (w : Jet x) (v : x.raw.target.E) : x.raw.target.E :=
  mC τ a b (yv w) (za C a w.1 (w.2.2 0) (w.2.2 2) v) -
    za C b w.1 (w.2.2 3) (w.2.2 5) (mC τ a b (yv w) v) -
    fderiv ℝ (mC τ a b) (yv w) (1, w.2.2 2, w.2.2 5) v

def xiVal (d : Fin 2) (w : Jet x) (v : x.raw.target.E) : x.raw.target.E :=
  (1 / 2 : ℝ) • (if d = 0 then
    qt τ C a b w v - x.raw.complexAt w.1 b (w.2.2 3) (qs τ C a b w v)
  else qs τ C a b w v + x.raw.complexAt w.1 b (w.2.2 3) (qt τ C a b w v))

/-- The transported value minus the value along the second map is multiplication by `Ξ`. -/
theorem diff_identity (w : Jet x) (hw : w ∈ pDom τ a b) (d : Fin 2)
    (v dvt dvs : x.raw.target.E) :
    mC τ a b (yv w) (princ C a w.1 w.2.1 (w.2.2 0) (w.2.2 1) (w.2.2 2) d v dvt dvs) -
      princ C b w.1 w.2.1 (w.2.2 3) (w.2.2 4) (w.2.2 5) d (mC τ a b (yv w) v)
        (fderiv ℝ (mC τ a b) (yv w) (0, w.2.2 1, w.2.2 4) v + mC τ a b (yv w) dvt)
        (fderiv ℝ (mC τ a b) (yv w) (1, w.2.2 2, w.2.2 5) v + mC τ a b (yv w) dvs) =
    xiVal τ C a b d w v := by
  have hc : ∀ u, x.raw.complexAt w.1 b (w.2.2 3) (mC τ a b (yv w) u) =
      mC τ a b (yv w) (x.raw.complexAt w.1 a (w.2.2 0) u) :=
    fun u => complexAt_mC τ a b hw u
  unfold princ xiVal qt qs
  split_ifs
  · simp only [map_smul, map_sub, map_add, ← hc]
    module
  · simp only [map_smul, map_sub, map_add, ← hc]
    module

theorem contDiffOn_xiVal (d : Fin 2) (v : x.raw.target.E) :
    ContDiffOn ℝ ∞ (fun w => xiVal τ C a b d w v) (pDom τ a b) := by
  haveI := x.raw.target.σ.finite
  have hy : ∀ w ∈ pDom τ a b, yv w ∈ mDom τ a b := fun w hw => hw
  have hM : ContDiffOn ℝ ∞ (fun w => mC τ a b (yv w)) (pDom τ a b) :=
    (contDiffOn_mC τ a b).comp contDiff_yv.contDiffOn hy
  have hdM : ∀ (c : ℝ) (i j : Fin 6), ContDiffOn ℝ ∞
      (fun w : Jet x => fderiv ℝ (mC τ a b) (yv w) (c, w.2.2 i, w.2.2 j)) (pDom τ a b) := by
    intro c i j
    exact (((contDiffOn_mC τ a b).fderiv_of_isOpen (isOpen_mDom τ a b)
      (by exact_mod_cast le_top)).comp contDiff_yv.contDiffOn hy).clm_apply
      (contDiff_const.prod ((contDiff_entry i).prod (contDiff_entry j))).contDiffOn
  have hpt : ∀ (c : x.raw.target.M) (i : Fin 6),
      (∀ w ∈ pDom τ a b, w.2.2 i ∈ (x.raw.localChart c).target) →
      (∀ u : Jet x → x.raw.target.E, ContDiffOn ℝ ∞ u (pDom τ a b) →
        ∀ u' : Jet x → x.raw.target.E, ContDiffOn ℝ ∞ u' (pDom τ a b) →
        ContDiffOn ℝ ∞ (fun w => C.corrected w.1 c (w.2.2 i) (u w) (u' w)) (pDom τ a b)) ∧
      ContDiffOn ℝ ∞ (fun w => x.raw.fieldAt (w.2.1, w.1) c (w.2.2 i)) (pDom τ a b) ∧
      ContDiffOn ℝ ∞ (fun w => fderiv ℝ (x.raw.fieldAt (w.2.1, w.1) c) (w.2.2 i))
        (pDom τ a b) ∧
      ∀ u : x.raw.target.E,
        ContDiffOn ℝ ∞ (fun w => x.raw.complexAt w.1 c (w.2.2 i) u) (pDom τ a b) := by
    intro c i hi
    have h1 : ContDiffOn ℝ ∞ (fun w : Jet x => (w.1, w.2.2 i)) (pDom τ a b) :=
      (contDiff_fst.prod (contDiff_entry i)).contDiffOn
    have h1m : MapsTo (fun w : Jet x => (w.1, w.2.2 i)) (pDom τ a b)
        (univ ×ˢ (x.raw.localChart c).target) := fun w hw => ⟨mem_univ _, hi w hw⟩
    have h2 : ContDiffOn ℝ ∞ (fun w : Jet x => ((w.2.1, w.1), w.2.2 i)) (pDom τ a b) :=
      (((contDiff_fst.comp contDiff_snd).prod contDiff_fst).prod (contDiff_entry i)).contDiffOn
    have h2m : MapsTo (fun w : Jet x => ((w.2.1, w.1), w.2.2 i)) (pDom τ a b)
        (univ ×ˢ (x.raw.localChart c).target) := fun w hw => ⟨mem_univ _, hi w hw⟩
    refine ⟨fun u hu u' hu' => ?_, ?_, ?_, fun u => ?_⟩
    · have h := ((Connection.corrected_smooth_changes x.raw C).1 c).comp h1 h1m
      exact (h.clm_apply hu).clm_apply hu'
    · exact (contDiffOn_fieldAt x.raw c).comp h2 h2m
    · exact (contDiffOn_fderiv_fieldAt x.raw c).comp h2 h2m
    · exact (Connection.contDiffOn_complexAt_apply x.raw c u).comp h1 h1m
  have ha := hpt a 0 (fun w hw => (hy w hw).1)
  have hb := hpt b 3 (fun w hw => (hy w hw).2.1)
  have hcx : ∀ u : Jet x → x.raw.target.E, ContDiffOn ℝ ∞ u (pDom τ a b) →
      ContDiffOn ℝ ∞ (fun w => x.raw.complexAt w.1 b (w.2.2 3) (u w)) (pDom τ a b) := by
    intro u hu
    have h : ContDiffOn ℝ ∞ (fun w => x.raw.complexAt w.1 b (w.2.2 3)) (pDom τ a b) :=
      contDiffOn_clm_apply.2 hb.2.2.2
    exact h.clm_apply hu
  have hv : ContDiffOn ℝ ∞ (fun _ : Jet x => v) (pDom τ a b) := contDiffOn_const
  have hMv : ContDiffOn ℝ ∞ (fun w => mC τ a b (yv w) v) (pDom τ a b) := hM.clm_apply hv
  have hqt : ContDiffOn ℝ ∞ (fun w => qt τ C a b w v) (pDom τ a b) := by
    have z1 : ContDiffOn ℝ ∞ (fun w => zt C a w.1 w.2.1 (w.2.2 0) (w.2.2 1) v) (pDom τ a b) :=
      (ha.1 _ hv _ ((contDiff_entry 1).contDiffOn.sub ha.2.1)).sub (ha.2.2.1.clm_apply hv)
    have z2 : ContDiffOn ℝ ∞ (fun w => zt C b w.1 w.2.1 (w.2.2 3) (w.2.2 4)
        (mC τ a b (yv w) v)) (pDom τ a b) :=
      (hb.1 _ hMv _ ((contDiff_entry 4).contDiffOn.sub hb.2.1)).sub (hb.2.2.1.clm_apply hMv)
    exact ((hM.clm_apply z1).sub z2).sub ((hdM 0 1 4).clm_apply hv)
  have hqs : ContDiffOn ℝ ∞ (fun w => qs τ C a b w v) (pDom τ a b) := by
    have z1 : ContDiffOn ℝ ∞ (fun w => za C a w.1 (w.2.2 0) (w.2.2 2) v) (pDom τ a b) :=
      ha.1 _ hv _ (contDiff_entry 2).contDiffOn
    have z2 : ContDiffOn ℝ ∞ (fun w => za C b w.1 (w.2.2 3) (w.2.2 5)
        (mC τ a b (yv w) v)) (pDom τ a b) :=
      hb.1 _ hMv _ (contDiff_entry 5).contDiffOn
    exact ((hM.clm_apply z1).sub z2).sub ((hdM 1 2 5).clm_apply hv)
  unfold xiVal
  split_ifs
  · exact (hqt.sub (hcx _ hqs)).const_smul _
  · exact (hqs.add (hcx _ hqt)).const_smul _

/-- On the diagonal the coefficient vanishes. -/
theorem xiVal_diag (d : Fin 2) (s t : ℝ) (y Dt Ds v : x.raw.target.E)
    (hy : y ∈ (x.raw.localChart a).target) :
    xiVal τ C a a d (s, t, ![y, Dt, Ds, y, Dt, Ds]) v = 0 := by
  haveI := x.raw.target.σ.manifold
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hid : ∀ (s : ℝ) (y : x.raw.target.E), y ∈ (x.raw.localChart a).target →
      mC τ a a (s, y, y) = ContinuousLinearMap.id ℝ x.raw.target.E := by
    intro s y hy
    refine ContinuousLinearMap.ext fun u => ?_
    have h : mC τ a a (s, y, y) u =
        (show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords a ((x.raw.localChart a).symm y))
          ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.fromCoords a y) u) := by
      unfold mC
      rw [τ.map_self]
      rfl
    rw [h]
    exact Connection.toCoords_fromCoords x.raw a hy u
  have hmem : (s, y, y) ∈ mDom τ a a := ⟨hy, hy, τ.diag_mem _⟩
  set g : ℝ × x.raw.target.E →L[ℝ] ℝ × x.raw.target.E × x.raw.target.E :=
    (ContinuousLinearMap.fst ℝ ℝ x.raw.target.E).prod
      ((ContinuousLinearMap.snd ℝ ℝ x.raw.target.E).prod
        (ContinuousLinearMap.snd ℝ ℝ x.raw.target.E)) with hg
  have hd : ∀ (c : ℝ) (D : x.raw.target.E), fderiv ℝ (mC τ a a) (s, y, y) (c, D, D) = 0 := by
    intro c D
    have hdiff : DifferentiableAt ℝ (mC τ a a) (g (s, y)) :=
      ((contDiffOn_mC τ a a).contDiffAt ((isOpen_mDom τ a a).mem_nhds hmem)).differentiableAt
        (by exact_mod_cast le_top)
    have h1 := hdiff.hasFDerivAt.comp (s, y) g.hasFDerivAt
    have h2 : HasFDerivAt (mC τ a a ∘ g)
        (0 : ℝ × x.raw.target.E →L[ℝ] (x.raw.target.E →L[ℝ] x.raw.target.E)) (s, y) := by
      refine (hasFDerivAt_const (ContinuousLinearMap.id ℝ x.raw.target.E) (s, y)
        ).congr_of_eventuallyEq ?_
      have ho : IsOpen {p : ℝ × x.raw.target.E | p.2 ∈ (x.raw.localChart a).target} :=
        (isOpen_extChartAt_target a).preimage continuous_snd
      filter_upwards [ho.mem_nhds (show (s, y) ∈ _ from hy)] with p hp
      exact hid p.1 p.2 hp
    have h := DFunLike.congr_fun (h1.unique h2) (c, D)
    exact h
  have e0 : (![y, Dt, Ds, y, Dt, Ds] : Fin 6 → x.raw.target.E) 0 = y := rfl
  have e1 : (![y, Dt, Ds, y, Dt, Ds] : Fin 6 → x.raw.target.E) 1 = Dt := rfl
  have e2 : (![y, Dt, Ds, y, Dt, Ds] : Fin 6 → x.raw.target.E) 2 = Ds := rfl
  have e3 : (![y, Dt, Ds, y, Dt, Ds] : Fin 6 → x.raw.target.E) 3 = y := rfl
  have e4 : (![y, Dt, Ds, y, Dt, Ds] : Fin 6 → x.raw.target.E) 4 = Dt := rfl
  have e5 : (![y, Dt, Ds, y, Dt, Ds] : Fin 6 → x.raw.target.E) 5 = Ds := rfl
  have hyv : yv ((s, t, ![y, Dt, Ds, y, Dt, Ds]) : Jet x) = (s, y, y) := rfl
  have hqt : qt τ C a a (s, t, ![y, Dt, Ds, y, Dt, Ds]) v = 0 := by
    simp only [qt, hyv, e0, e1, e3, e4, hid s y hy, hd, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.zero_apply, sub_self]
  have hqs : qs τ C a a (s, t, ![y, Dt, Ds, y, Dt, Ds]) v = 0 := by
    simp only [qs, hyv, e0, e2, e3, e5, hid s y hy, hd, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.zero_apply, sub_self]
  simp only [xiVal, hqt, hqs, map_zero, sub_self, add_zero, ite_self, smul_zero]

end Xi

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
