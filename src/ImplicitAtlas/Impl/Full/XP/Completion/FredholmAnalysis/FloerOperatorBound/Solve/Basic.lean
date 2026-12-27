import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Change.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Pointwise.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Solving the weak Floer derivative equation

Pardon, arXiv:1309.2370v6, C.13.4: the linearised operator applied to a section `ξ` of the source
is a (0,1)-form on the whole cylinder.  In a patch the form is given by the principal value of the
first jets of `u` and of the coordinate expression of `ξ`.  The maps `u` and `ξ` are of class
`W^{k,2}` with `k ≥ 6`, so their coordinates have `C¹` representatives (B.1.7), and the pointwise
formula with classical derivatives does not depend on the patch: under a change of chart the
connection term absorbs the second derivative of the transition map (C.5).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open scoped Topology ContDiff Manifold

/-! ### `C¹` representatives -/

theorem exists_rep {n : ℕ} {R : Set PlaneCoord} (hR : IsOpen R) {k : ℕ} (hk : 4 ≤ k)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsChartSobolevVec R k 2 f) :
    ∃ F : PlaneCoord → Fin n → ℝ, ContDiffOn ℝ 1 F R ∧ f =ᵐ[volume.restrict R] F := by
  have hkℓ : ChartSobolevPointwiseCondition k 1 2 := by
    unfold ChartSobolevPointwiseCondition
    have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num
    linarith
  choose F hF hFe using fun i => representativeEmbedding R hR k 1 2 two_exponent hkℓ _ (hf i)
  refine ⟨fun y i => F i y, contDiffOn_pi.2 hF, ?_⟩
  filter_upwards [ae_all_iff.2 hFe] with y hy
  exact funext hy

theorem contDiffOn_uCoord (x : FloerOperatorDatum) (P : FloerPatch x.raw) :
    ContDiffOn ℝ 1 P.uCoord P.region := by
  haveI := x.raw.target.σ.finite
  haveI := x.raw.target.σ.manifold
  have hk : 4 ≤ x.raw.k := by
    have h := x.raw.small.1
    omega
  have hR := P.isOpen_region
  have hs : IsChartSobolevVec P.region x.raw.k 2 (x.raw.map.coord P.base P.frame) :=
    x.weighted.1 P.base P.region hR P.isCompact_closure P.inPatch P.dim P.frame
  obtain ⟨F, hF, he⟩ := exists_rep hR hk hs
  have hsrc : MapsTo x.raw.liftMap P.region (extChartAt x.raw.target.I P.base).source :=
    fun y hy => P.inPatch (subset_closure hy)
  have hc : ContinuousOn (x.raw.map.coord P.base P.frame) P.region :=
    P.frame.continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := x.raw.target.I) P.base).comp
        (continuous_liftMap x.raw).continuousOn hsrc)
  have heq : EqOn (x.raw.map.coord P.base P.frame) F P.region :=
    Measure.eqOn_open_of_ae_eq he hR hc hF.continuousOn
  have h2 : ContDiffOn ℝ 1 (x.raw.map.coord P.base P.frame) P.region := hF.congr heq
  have h3 := (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).contDiff.comp_contDiffOn h2
  refine h3.congr fun y _ => ?_
  show P.uCoord y = P.frame.symm (P.frame (P.uCoord y))
  rw [P.frame.symm_apply_apply]

/-! ### The formula in a patch -/

variable {X : FloerCylinderInput}

/-- The coordinate section given by the representative `F`. -/
def vf (P : FloerPatch X) (F : PlaneCoord → Fin P.dim → ℝ) (y : PlaneCoord) : X.target.E :=
  P.frame.symm (F y)

/-- The columns of the classical derivative. -/
def cols (g : PlaneCoord → X.target.E) : FloerColumns X :=
  fun d y => fderiv ℝ g y (planeDir d)

theorem atPoint_cols (g : PlaneCoord → X.target.E) (y : PlaneCoord) (v : ℝ × ℝ) :
    FloerColumns.atPoint (F := X) (cols g) y v = fderiv ℝ g y (tsE.symm v) := by
  have h : floerTS (tsE.symm v) = v := by
    rw [← tsE_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h0 : (tsE.symm v) 0 = v.1 := congrArg Prod.fst h
  have h1 : (tsE.symm v) 1 = v.2 := congrArg Prod.snd h
  conv_rhs => rw [plane_decomp (tsE.symm v), h0, h1]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  rfl

/-- The principal value of the classical first jet of the patch. -/
def pvP (C : FloerConnectionData X) (P : FloerPatch X) (F : PlaneCoord → Fin P.dim → ℝ)
    (y : PlaneCoord) : (ℝ × ℝ) →L[ℝ] X.target.E :=
  floerPrincipalValue C .trajectory P.base (floerTS y) (vf P F y)
    (FloerColumns.atPoint (F := X) (cols P.uCoord) y)
    (FloerColumns.atPoint (F := X) (cols (vf P F)) y)

/-- The form defined in the patch. -/
def etaP (C : FloerConnectionData X) (P : FloerPatch X) (F : PlaneCoord → Fin P.dim → ℝ)
    (y : PlaneCoord) : PlaneCoord →L[ℝ] X.target.E :=
  (show X.target.E →L[ℝ] X.target.E from
      X.fromCoords P.base (extChartAt X.target.I P.base (X.liftMap y))).comp
    ((pvP C P F y).comp (tsE : PlaneCoord →L[ℝ] ℝ × ℝ))

theorem toCoords_congr (a p q : X.target.M) (h : p = q) (v : X.target.E) :
    (show X.target.E →L[ℝ] X.target.E from X.toCoords a p) v =
      (show X.target.E →L[ℝ] X.target.E from X.toCoords a q) v := by
  subst h
  rfl

/-! ### Change of chart -/

theorem fderiv_trans (a b x : X.target.M) (ha : x ∈ (extChartAt X.target.I a).source)
    (hb : x ∈ (extChartAt X.target.I b).source) (v : X.target.E) :
    fderiv ℝ (correctedChartMap X a b) (extChartAt X.target.I a x)
      ((show X.target.E →L[ℝ] X.target.E from X.toCoords a x) v) =
    (show X.target.E →L[ℝ] X.target.E from X.toCoords b x) v := by
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hy : extChartAt X.target.I a x ∈ (extChartAt X.target.I a).target :=
    (extChartAt X.target.I a).map_source ha
  have hinv : (extChartAt X.target.I a).symm (extChartAt X.target.I a x) = x :=
    (extChartAt X.target.I a).left_inv ha
  have h2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I a).symm
      (extChartAt X.target.I a x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I b)
      ((extChartAt X.target.I a).symm (extChartAt X.target.I a x)) :=
    mdifferentiableAt_extChartAt (by rw [hinv]; rwa [extChartAt_source] at hb)
  have hc := mfderiv_comp (extChartAt X.target.I a x) h1 h2
  rw [mfderiv_eq_fderiv] at hc
  have key : ∀ p : X.target.M, p = x → ∀ w : X.target.E,
      (show X.target.E →L[ℝ] X.target.E from mfderiv X.target.I 𝓘(ℝ, X.target.E)
        (extChartAt X.target.I b) p) w =
      (show X.target.E →L[ℝ] X.target.E from X.toCoords b x) w := by
    rintro p rfl w
    rfl
  refine (DFunLike.congr_fun hc _).trans ?_
  refine (key _ hinv _).trans (congrArg _ ?_)
  exact fromCoords_toCoords X a x ha v

theorem field_change (z : ℝ × ℝ) (a b : X.target.M) (w : X.target.E)
    (hw : w ∈ correctedOverlap X a b) :
    X.fieldAt z b (correctedChartMap X a b w) =
      fderiv ℝ (correctedChartMap X a b) w (X.fieldAt z a w) := by
  set m : X.target.M := (extChartAt X.target.I a).symm w with hm
  have hma : m ∈ (extChartAt X.target.I a).source := (extChartAt X.target.I a).map_target hw.1
  have hmb : m ∈ (extChartAt X.target.I b).source := hw.2
  have hw' : w = extChartAt X.target.I a m := ((extChartAt X.target.I a).right_inv hw.1).symm
  have hsymm : (extChartAt X.target.I b).symm (correctedChartMap X a b w) = m :=
    (extChartAt X.target.I b).left_inv hmb
  have key : ∀ p : X.target.M, p = m →
      (show X.target.E →L[ℝ] X.target.E from X.toCoords b p)
        (hamiltonianField X.target.σ (fun n => X.path.H z.2 n z.1) p) =
      (show X.target.E →L[ℝ] X.target.E from X.toCoords b m)
        (hamiltonianField X.target.σ (fun n => X.path.H z.2 n z.1) m) := by
    rintro p rfl
    rfl
  refine (key _ hsymm).trans ?_
  have h := fderiv_trans a b m hma hmb
    (hamiltonianField X.target.σ (fun n => X.path.H z.2 n z.1) m)
  rw [← hw'] at h
  exact h.symm

theorem pv_change (C : FloerConnectionData X) (a b : X.target.M) (z : ℝ × ℝ)
    (hy : X.localMap a z ∈ correctedOverlap X a b)
    (hz : X.localMap b z = correctedChartMap X a b (X.localMap a z)) (ξ ξ' : X.target.E)
    (D dD D' dD' : (ℝ × ℝ) →L[ℝ] X.target.E)
    (hξ : ξ' = fderiv ℝ (correctedChartMap X a b) (X.localMap a z) ξ)
    (hD : ∀ v, D' v = fderiv ℝ (correctedChartMap X a b) (X.localMap a z) (D v))
    (hdD : ∀ v, dD' v = fderiv ℝ (correctedChartMap X a b) (X.localMap a z) (dD v) +
      fderiv ℝ (fderiv ℝ (correctedChartMap X a b)) (X.localMap a z) (D v) ξ)
    (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory b z ξ' D' dD' v =
      fderiv ℝ (correctedChartMap X a b) (X.localMap a z)
        (floerPrincipalValue C .trajectory a z ξ D dD v) := by
  set y : X.target.E := X.localMap a z with hydef
  set f := correctedChartMap X a b with hfdef
  set A := fderiv ℝ f y with hAdef
  set H := fderiv ℝ (fderiv ℝ f) y with hHdef
  obtain ⟨hopen, hsmooth, -, htrans⟩ := corrected_complex_geometry.2 X a b
  have hf : ContDiffAt ℝ ∞ f y := hsmooth.contDiffAt (hopen.mem_nhds hy)
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by norm_cast
  have hdf : HasFDerivAt f A y := (hf.differentiableAt h1le).hasFDerivAt
  have hdA : HasFDerivAt (fderiv ℝ f) H y :=
    ((hf.fderiv_right (m := 1) h2le).differentiableAt le_rfl).hasFDerivAt
  have hsymm : ∀ p q, H p q = H q p := by
    have hev : ∀ᶠ w in 𝓝 y, HasFDerivAt f (fderiv ℝ f w) w := by
      filter_upwards [hopen.mem_nhds hy] with w hw
      exact ((hsmooth.contDiffAt (hopen.mem_nhds hw)).differentiableAt h1le).hasFDerivAt
    exact fun p q => second_derivative_symmetric_of_eventually hev hdA p q
  have hfield : X.fieldAt z b (f y) = A (X.fieldAt z a y) := field_change z a b y hy
  have hXa : DifferentiableAt ℝ (X.fieldAt z a) y :=
    (pointwise_identities X C z a y hy.1).1
  have hXb : DifferentiableAt ℝ (X.fieldAt z b) (f y) :=
    (pointwise_identities X C z b (f y) ((extChartAt X.target.I b).map_source hy.2)).1
  have hdfield : fderiv ℝ (X.fieldAt z b) (f y) (A ξ) =
      H ξ (X.fieldAt z a y) + A (fderiv ℝ (X.fieldAt z a) y ξ) := by
    have e : (fun w => X.fieldAt z b (f w)) =ᶠ[𝓝 y]
        fun w => fderiv ℝ f w (X.fieldAt z a w) := by
      filter_upwards [hopen.mem_nhds hy] with w hw
      exact field_change z a b w hw
    have h1 : HasFDerivAt (fun w => X.fieldAt z b (f w))
        ((fderiv ℝ (X.fieldAt z b) (f y)).comp A) y := hXb.hasFDerivAt.comp y hdf
    have h2 := hdA.clm_apply hXa.hasFDerivAt
    have h3 := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq e)) ξ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.flip_apply] at h3
    rw [h3, add_comm]
  have hT : ∀ u, floerPrincipalTensor C .trajectory b z (X.localMap b z) ξ' D' dD' u =
      A (floerPrincipalTensor C .trajectory a z y ξ D dD u) := by
    intro u
    rw [floerPrincipalTensor_apply, floerPrincipalTensor_apply]
    set c : ℝ := FloerHamiltonianConvention.trajectory.coeff with hc
    set w : X.target.E := D u + c • (u.1 • X.fieldAt z a y) with hw
    have hw' : D' u + c • (u.1 • X.fieldAt z b (X.localMap b z)) = A w := by
      rw [hD, hz, hfield, hw, map_add, _root_.map_smul, _root_.map_smul]
    have hΓ : C.corrected z.2 b (f y) (A ξ) (A w) = A (C.corrected z.2 a y ξ w) - H ξ w := by
      have h : A (C.corrected z.2 a y ξ w) = H ξ w + C.corrected z.2 b (f y) (A ξ) (A w) :=
        corrected_changes_coordinates X C z.2 a b y hy.1 hy.2 ξ w
      exact eq_sub_of_add_eq' h.symm
    rw [hw', hz, hξ, hΓ, hdD, hdfield, hsymm (D u) ξ, hw]
    simp only [map_add, _root_.map_smul, smul_add]
    abel
  have hJ : ∀ u, X.complexAt z.2 b (X.localMap b z) (A u) = A (X.complexAt z.2 a y u) := by
    intro u
    rw [hz]
    exact (htrans z.2 y hy u).symm
  simp only [floerPrincipalValue, ← hydef, cylinderProject, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hT, hJ, map_add,
    _root_.map_smul]

/-! ### The formula does not depend on the patch -/

set_option maxHeartbeats 1600000 in
theorem etaP_eq (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    {ξ : FloerAlong x.raw} (P Q : FloerPatch x.raw) {F : PlaneCoord → Fin P.dim → ℝ}
    {G : PlaneCoord → Fin Q.dim → ℝ} (hF : ContDiffOn ℝ 1 F P.region)
    (hFe : P.expr ξ =ᵐ[volume.restrict P.region] F) (hG : ContDiffOn ℝ 1 G Q.region)
    (hGe : Q.expr ξ =ᵐ[volume.restrict Q.region] G) {y : PlaneCoord} (hyP : y ∈ P.region)
    (hyQ : y ∈ Q.region) : etaP C P F y = etaP C Q G y := by
  haveI := x.raw.target.σ.finite
  haveI := x.raw.target.σ.manifold
  set a := P.base with had
  set b := Q.base with hbd
  set W : Set PlaneCoord := P.region ∩ Q.region with hWd
  have hW : IsOpen W := P.isOpen_region.inter Q.isOpen_region
  have hyW : y ∈ W := ⟨hyP, hyQ⟩
  set f := correctedChartMap x.raw a b with hfd
  obtain ⟨hopen, hsmooth, -, -⟩ := corrected_complex_geometry.2 x.raw a b
  have hsa : ∀ w ∈ W, x.raw.liftMap w ∈ (extChartAt x.raw.target.I a).source :=
    fun w hw => P.inPatch (subset_closure hw.1)
  have hsb : ∀ w ∈ W, x.raw.liftMap w ∈ (extChartAt x.raw.target.I b).source :=
    fun w hw => Q.inPatch (subset_closure hw.2)
  have huO : ∀ w ∈ W, P.uCoord w ∈ correctedOverlap x.raw a b := by
    intro w hw
    refine ⟨(extChartAt x.raw.target.I a).map_source (hsa w hw), ?_⟩
    show (extChartAt x.raw.target.I a).symm (extChartAt x.raw.target.I a (x.raw.liftMap w)) ∈ _
    rw [(extChartAt x.raw.target.I a).left_inv (hsa w hw)]
    exact hsb w hw
  have hfu : ∀ w ∈ W, Q.uCoord w = f (P.uCoord w) := by
    intro w hw
    show extChartAt x.raw.target.I b (x.raw.liftMap w) =
      extChartAt x.raw.target.I b ((extChartAt x.raw.target.I a).symm
        (extChartAt x.raw.target.I a (x.raw.liftMap w)))
    rw [(extChartAt x.raw.target.I a).left_inv (hsa w hw)]
  have huP : ContDiffOn ℝ 1 P.uCoord W := (contDiffOn_uCoord x P).mono inter_subset_left
  -- the representatives of the section transform by the derivative of the transition
  set h : PlaneCoord → Fin Q.dim → ℝ :=
    fun w => Q.frame (fderiv ℝ f (P.uCoord w) (vf P F w)) with hhd
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by norm_cast
  have hhc : ContinuousOn h W := by
    have hd : ContinuousOn (fderiv ℝ f) (correctedOverlap x.raw a b) :=
      hsmooth.continuousOn_fderiv_of_isOpen hopen h1le
    have h2 : ContinuousOn (vf P F) W :=
      (P.frame.symm.continuous.comp_continuousOn hF.continuousOn).mono inter_subset_left
    exact Q.frame.continuous.comp_continuousOn
      ((hd.comp huP.continuousOn huO).clm_apply h2)
  have hGh : G =ᵐ[volume.restrict W] h := by
    filter_upwards [ae_mono (Measure.restrict_mono (inter_subset_right : W ⊆ Q.region) le_rfl) hGe,
      ae_mono (Measure.restrict_mono (inter_subset_left : W ⊆ P.region) le_rfl) hFe,
      ae_restrict_mem hW.measurableSet] with w h1 h2 hw
    have e1 : (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.toCoords a (x.raw.liftMap w)) (ξ w) = vf P F w := by
      show _ = P.frame.symm (F w)
      rw [← h2]
      exact (P.frame.symm_apply_apply _).symm
    have e2 := fderiv_trans a b (x.raw.liftMap w) (hsa w hw) (hsb w hw) (ξ w)
    rw [e1] at e2
    rw [← h1]
    show Q.frame ((show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords b (x.raw.liftMap w)) (ξ w)) = Q.frame _
    exact congrArg Q.frame e2.symm
  have hGW : EqOn G h W :=
    Measure.eqOn_open_of_ae_eq hGh hW (hG.continuousOn.mono inter_subset_right) hhc
  have hvf : ∀ w ∈ W, vf Q G w = fderiv ℝ f (P.uCoord w) (vf P F w) := by
    intro w hw
    show Q.frame.symm (G w) = _
    rw [hGW hw]
    exact Q.frame.symm_apply_apply _
  -- the first jets
  have hfy : ContDiffAt ℝ ∞ f (P.uCoord y) := hsmooth.contDiffAt (hopen.mem_nhds (huO y hyW))
  have hdu : HasFDerivAt P.uCoord (fderiv ℝ P.uCoord y) y :=
    ((huP.contDiffAt (hW.mem_nhds hyW)).differentiableAt le_rfl).hasFDerivAt
  have hdv : HasFDerivAt (vf P F) (fderiv ℝ (vf P F) y) y := by
    have h1 : ContDiffOn ℝ 1 (vf P F) P.region :=
      (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).contDiff.comp_contDiffOn hF
    exact ((h1.contDiffAt (P.isOpen_region.mem_nhds hyP)).differentiableAt le_rfl).hasFDerivAt
  have hdQu : fderiv ℝ Q.uCoord y =
      (fderiv ℝ f (P.uCoord y)).comp (fderiv ℝ P.uCoord y) := by
    have e : Q.uCoord =ᶠ[𝓝 y] fun w => f (P.uCoord w) := by
      filter_upwards [hW.mem_nhds hyW] with w hw
      exact hfu w hw
    rw [e.fderiv_eq]
    exact ((hfy.differentiableAt h1le).hasFDerivAt.comp y hdu).fderiv
  have hdQv : fderiv ℝ (vf Q G) y =
      (fderiv ℝ f (P.uCoord y)).comp (fderiv ℝ (vf P F) y) +
        ((fderiv ℝ (fderiv ℝ f) (P.uCoord y)).comp (fderiv ℝ P.uCoord y)).flip (vf P F y) := by
    have e : vf Q G =ᶠ[𝓝 y] fun w => fderiv ℝ f (P.uCoord w) (vf P F w) := by
      filter_upwards [hW.mem_nhds hyW] with w hw
      exact hvf w hw
    have hdA : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (P.uCoord y)) (P.uCoord y) :=
      ((hfy.fderiv_right (m := 1) h2le).differentiableAt le_rfl).hasFDerivAt
    have h1 : HasFDerivAt (fun w => fderiv ℝ f (P.uCoord w))
        ((fderiv ℝ (fderiv ℝ f) (P.uCoord y)).comp (fderiv ℝ P.uCoord y)) y := hdA.comp y hdu
    rw [e.fderiv_eq]
    exact (h1.clm_apply hdv).fderiv
  -- the principal values
  have hpv : ∀ v : ℝ × ℝ, pvP C Q G y v = fderiv ℝ f (P.uCoord y) (pvP C P F y v) := by
    intro v
    unfold pvP
    refine pv_change C a b (floerTS y) (huO y hyW) (hfu y hyW) (vf P F y) (vf Q G y) _ _ _ _
      (hvf y hyW) (fun u => ?_) (fun u => ?_) v
    · rw [atPoint_cols, atPoint_cols, hdQu]
      rfl
    · rw [atPoint_cols, atPoint_cols, atPoint_cols, hdQv]
      rfl
  -- back to the fibre
  refine ContinuousLinearMap.ext fun ζ => ?_
  show (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.fromCoords a (extChartAt x.raw.target.I a (x.raw.liftMap y)))
      (pvP C P F y (tsE ζ)) =
    (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.fromCoords b (extChartAt x.raw.target.I b (x.raw.liftMap y)))
      (pvP C Q G y (tsE ζ))
  rw [hpv]
  set u := pvP C P F y (tsE ζ) with hu
  set w := (show x.raw.target.E →L[ℝ] x.raw.target.E from
    x.raw.fromCoords a (extChartAt x.raw.target.I a (x.raw.liftMap y))) u with hwd
  have e1 : (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords a (x.raw.liftMap y)) w = u :=
    toCoords_fromCoords x.raw a _ (hsa y hyW) u
  have e2 := fderiv_trans a b (x.raw.liftMap y) (hsa y hyW) (hsb y hyW) w
  rw [e1] at e2
  have e3 : fderiv ℝ f (P.uCoord y) u =
      (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords b (x.raw.liftMap y)) w := e2
  rw [e3]
  exact (fromCoords_toCoords x.raw b _ (hsb y hyW) w).symm

/-! ### The solution -/

/-- The patch obtained by a shift by the period. -/
def shiftPatch (P : FloerPatch X) : FloerPatch X where
  base := P.base
  dim := P.dim
  frame := P.frame
  region := shift 1 ⁻¹' P.region
  isOpen_region := P.isOpen_region.preimage (continuous_shift 1)
  isCompact_closure := by
    have h : (Homeomorph.addRight (((1 : ℤ) : ℝ) • planeDir 0) : PlaneCoord → PlaneCoord) =
        shift 1 := rfl
    rw [← h, ← Homeomorph.preimage_closure]
    exact (Homeomorph.addRight _).isCompact_preimage.2 P.isCompact_closure
  inPatch := by
    intro y hy
    have h : (Homeomorph.addRight (((1 : ℤ) : ℝ) • planeDir 0) : PlaneCoord → PlaneCoord) =
        shift 1 := rfl
    rw [← h, ← Homeomorph.preimage_closure] at hy
    have h1 : X.liftMap (shift 1 y) ∈ (extChartAt X.target.I P.base).source := P.inPatch hy
    rwa [liftMap_shift] at h1

set_option maxHeartbeats 1600000 in
theorem exists_solution :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (c : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ c.sourceCarrier →
      ∃ η : FloerForms x.raw, IsPeriodicAE η ∧ AntiLinearForm x.raw η ∧
        FloerWeakEquation C .trajectory ξ η := by
  intro x C c ξ hξ
  haveI := x.raw.target.σ.finite
  haveI := x.raw.target.σ.manifold
  obtain ⟨hξp, hξs, -⟩ := hξ
  have hk : 4 ≤ x.raw.k := by
    have h := x.raw.small.1
    omega
  choose F hF hFe using fun P : FloerPatch x.raw => exists_rep P.isOpen_region hk (hξs P)
  choose Q hQ _hQb using exists_patch x.raw
  set η : FloerForms x.raw := fun y => etaP C (Q y) (F (Q y)) y with hηd
  have key : ∀ (P : FloerPatch x.raw) (y : PlaneCoord), y ∈ P.region →
      η y = etaP C P (F P) y := fun P y hy =>
    etaP_eq x C (Q y) P (hF _) (hFe _) (hF P) (hFe P) (hQ y) hy
  have hsrc : ∀ (P : FloerPatch x.raw), ∀ y ∈ P.region,
      x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
    fun P y hy => P.inPatch (subset_closure hy)
  refine ⟨η, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun y => ?_
    rw [← shift_one_eq]
    set P := Q (shift 1 y) with hPd
    set P' := shiftPatch P with hP'd
    have hyP' : y ∈ P'.region := hQ (shift 1 y)
    set G : PlaneCoord → Fin P'.dim → ℝ := fun w => F P (shift 1 w) with hGd
    have hG : ContDiffOn ℝ 1 G P'.region :=
      (hF P).comp (contDiff_shift 1 1).contDiffOn (fun w hw => hw)
    have hGe : P'.expr ξ =ᵐ[volume.restrict P'.region] G := by
      have hmp := (measurePreserving_shift 1).restrict_preimage (s := P.region)
        P.isOpen_region.measurableSet
      have h1 : ∀ᵐ w ∂(volume.restrict P'.region), P.expr ξ (shift 1 w) = F P (shift 1 w) :=
        hmp.quasiMeasurePreserving.ae (hFe P)
      filter_upwards [h1, ae_restrict_of_ae hξp] with w hw1 hw2
      show _ = F P (shift 1 w)
      rw [← hw1]
      show P.frame ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords P.base (x.raw.liftMap w)) (ξ w)) =
        P.frame ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords P.base (x.raw.liftMap (shift 1 w))) (ξ (shift 1 w)))
      rw [shift_one_eq w, hw2, ← shift_one_eq w]
      exact congrArg P.frame (toCoords_congr P.base _ _ (liftMap_shift x.raw 1 w).symm (ξ w))
    have h1 : η y = etaP C P' G y :=
      etaP_eq x C (Q y) P' (hF _) (hFe _) hG hGe (hQ y) hyP'
    have h2 : η (shift 1 y) = etaP C P (F P) (shift 1 y) := rfl
    rw [h1, h2]
    have hu : P'.uCoord = fun w => P.uCoord (w + ((1 : ℤ) : ℝ) • planeDir 0) := by
      funext w
      show extChartAt x.raw.target.I P.base (x.raw.liftMap w) =
        extChartAt x.raw.target.I P.base (x.raw.liftMap (shift 1 w))
      rw [liftMap_shift]
    have hv : vf P' G = fun w => vf P (F P) (w + ((1 : ℤ) : ℝ) • planeDir 0) := rfl
    have hdu : fderiv ℝ P'.uCoord y = fderiv ℝ P.uCoord (shift 1 y) := by
      rw [hu, fderiv_comp_add_right]
      rfl
    have hdv : fderiv ℝ (vf P' G) y = fderiv ℝ (vf P (F P)) (shift 1 y) := by
      rw [hv, fderiv_comp_add_right]
      rfl
    have hpv : pvP C P' G y = pvP C P (F P) (shift 1 y) := by
      have hcu : FloerColumns.atPoint (F := x.raw) (cols P'.uCoord) y =
          FloerColumns.atPoint (F := x.raw) (cols P.uCoord) (shift 1 y) :=
        ContinuousLinearMap.ext fun v => by rw [atPoint_cols, atPoint_cols, hdu]
      have hcv : FloerColumns.atPoint (F := x.raw) (cols (vf P' G)) y =
          FloerColumns.atPoint (F := x.raw) (cols (vf P (F P))) (shift 1 y) :=
        ContinuousLinearMap.ext fun v => by rw [atPoint_cols, atPoint_cols, hdv]
      unfold pvP
      rw [hcu, hcv]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (DFunLike.congr_fun (pv_shift x.raw C P.base 1 y _ _ _) v).symm
    unfold etaP
    rw [hpv, liftMap_shift]
    rfl
  · refine Eventually.of_forall fun y v => ?_
    set P := Q y with hPd
    set m := x.raw.liftMap y with hmd
    have hm : m ∈ (extChartAt x.raw.target.I P.base).source := hsrc P y (hQ y)
    set Tc : x.raw.target.E →L[ℝ] x.raw.target.E := x.raw.toCoords P.base m with hTc
    set Fc : x.raw.target.E →L[ℝ] x.raw.target.E :=
      x.raw.fromCoords P.base (extChartAt x.raw.target.I P.base m) with hFc
    set Jx : x.raw.target.E →L[ℝ] x.raw.target.E := (x.raw.path.J (y 1)).endo m with hJx
    have hFT : ∀ w, Fc (Tc w) = w := fromCoords_toCoords x.raw P.base m hm
    set J : x.raw.target.E →L[ℝ] x.raw.target.E :=
      x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)) with hJ
    have hJc : ∀ w, J w = Tc (Jx (Fc w)) := fun w => complexAt_chart x.raw (y 1) P.base m hm w
    have hJsq : ∀ w, J (J w) = -w := corrected_complex_geometry.1 x.raw (floerTS y).2 P.base
      (x.raw.localMap P.base (floerTS y)) ((extChartAt x.raw.target.I P.base).map_source hm)
    have hrot : floerTS (planeRot v) = cylinderRotation (floerTS v) := by
      ext <;> simp [floerTS, planeRot, planeDir, EuclideanSpace.single_apply, cylinderRotation]
    have hanti : pvP C P (F P) y (cylinderRotation (floerTS v)) =
        -(J (pvP C P (F P) y (floerTS v))) :=
      cylinderProject_type J hJsq _ (floerTS v)
    show Fc (pvP C P (F P) y (floerTS (planeRot v))) =
      -(Jx (Fc (pvP C P (F P) y (floerTS v))))
    rw [hrot, hanti, map_neg, hJc, hFT]
  · intro P
    have hR := P.isOpen_region
    have huP := contDiffOn_uCoord x P
    have hcu : ContDiffOn ℝ 1 (fun y => P.frame (P.uCoord y)) P.region :=
      (P.frame : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ)).contDiff.comp_contDiffOn huP
    have hvP : ContDiffOn ℝ 1 (vf P (F P)) P.region :=
      (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).contDiff.comp_contDiffOn (hF P)
    have hcomp : ∀ (g : PlaneCoord → Fin P.dim → ℝ), ContDiffOn ℝ 1 g P.region →
        ∀ (d : Fin 2) (i : Fin P.dim), chartWeakDeriv P.region (planeDir d) (fun y => g y i)
          (fun y => fderiv ℝ g y (planeDir d) i) := by
      intro g hg d i
      refine weak_congr hR (extClassical_weak (v := planeDir d) hR (contDiffOn_pi.1 hg i))
        EventuallyEq.rfl ?_
      filter_upwards [ae_restrict_mem hR.measurableSet] with y hy
      have h1 := ((hg.contDiffAt (hR.mem_nhds hy)).differentiableAt le_rfl).hasFDerivAt
      have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.dim => ℝ)
        i).hasFDerivAt).comp y h1
      exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d)) h2.fderiv
    have hfu : ∀ y ∈ P.region, ∀ d : Fin 2,
        P.frame (cols (X := x.raw) P.uCoord d y) =
          fderiv ℝ (fun w => P.frame (P.uCoord w)) y (planeDir d) := by
      intro y hy d
      have h1 := ((huP.contDiffAt (hR.mem_nhds hy)).differentiableAt le_rfl).hasFDerivAt
      have h2 := ((P.frame : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ)).hasFDerivAt).comp y h1
      exact (congrArg (fun L : PlaneCoord →L[ℝ] (Fin P.dim → ℝ) => L (planeDir d))
        h2.fderiv).symm
    have hfv : ∀ y ∈ P.region, ∀ d : Fin 2,
        P.frame (cols (X := x.raw) (vf P (F P)) d y) = fderiv ℝ (F P) y (planeDir d) := by
      intro y hy d
      have h1 := (((hF P).contDiffAt (hR.mem_nhds hy)).differentiableAt le_rfl).hasFDerivAt
      have h2 := ((P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).hasFDerivAt).comp y h1
      have h3 : fderiv ℝ (vf P (F P)) y =
          (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).comp (fderiv ℝ (F P) y) :=
        h2.fderiv
      show P.frame (fderiv ℝ (vf P (F P)) y (planeDir d)) = _
      rw [h3]
      exact P.frame.apply_symm_apply _
    have hvae : ∀ᵐ y ∂(volume.restrict P.region), P.frame (P.vCoord ξ y) = F P y := by
      filter_upwards [hFe P] with y hy
      exact hy
    have hUw : P.WeakColumns P.uCoord (cols (X := x.raw) P.uCoord) := by
      intro d i
      refine weak_congr hR (hcomp _ hcu d i) EventuallyEq.rfl ?_
      filter_upwards [ae_restrict_mem hR.measurableSet] with y hy
      rw [hfu y hy d]
    have hVw : P.WeakColumns (P.vCoord ξ) (cols (X := x.raw) (vf P (F P))) := by
      intro d i
      refine weak_congr hR (hcomp _ (hF P) d i) ?_ ?_
      · filter_upwards [hvae] with y hy
        rw [hy]
      · filter_upwards [ae_restrict_mem hR.measurableSet] with y hy
        rw [hfv y hy d]
    refine ⟨⟨_, _, hUw, hVw⟩, fun U V hUV => ?_⟩
    have hU : ∀ d : Fin 2, ∀ᵐ y ∂(volume.restrict P.region),
        U d y = cols (X := x.raw) P.uCoord d y := by
      intro d
      have h : ∀ i, ∀ᵐ y ∂(volume.restrict P.region),
          P.frame (U d y) i = P.frame (cols (X := x.raw) P.uCoord d y) i := fun i =>
        weak_unique hR (hUV.1 d i) (hUw d i)
      filter_upwards [ae_all_iff.2 h] with y hy
      exact P.frame.injective (funext hy)
    have hV : ∀ d : Fin 2, ∀ᵐ y ∂(volume.restrict P.region),
        V d y = cols (X := x.raw) (vf P (F P)) d y := by
      intro d
      have h : ∀ i, ∀ᵐ y ∂(volume.restrict P.region),
          P.frame (V d y) i = P.frame (cols (X := x.raw) (vf P (F P)) d y) i := fun i =>
        weak_unique hR (hUV.2 d i) (hVw d i)
      filter_upwards [ae_all_iff.2 h] with y hy
      exact P.frame.injective (funext hy)
    filter_upwards [ae_all_iff.2 hU, ae_all_iff.2 hV, hvae,
      ae_restrict_mem hR.measurableSet] with y hUy hVy hvy hy
    intro v
    have hv : P.vCoord ξ y = vf P (F P) y := by
      show _ = P.frame.symm (F P y)
      rw [← hvy]
      exact (P.frame.symm_apply_apply _).symm
    have hcU : FloerColumns.atPoint (F := x.raw) U y =
        FloerColumns.atPoint (F := x.raw) (cols P.uCoord) y := by
      unfold FloerColumns.atPoint
      rw [hUy 0, hUy 1]
    have hcV : FloerColumns.atPoint (F := x.raw) V y =
        FloerColumns.atPoint (F := x.raw) (cols (vf P (F P))) y := by
      unfold FloerColumns.atPoint
      rw [hVy 0, hVy 1]
    rw [key P y hy, hv, hcU, hcV]
    exact toCoords_fromCoords x.raw P.base (x.raw.liftMap y) (hsrc P y hy)
      (pvP C P (F P) y (floerTS v))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve

end
