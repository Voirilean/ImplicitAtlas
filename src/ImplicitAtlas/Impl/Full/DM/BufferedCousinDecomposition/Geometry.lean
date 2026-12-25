import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Lift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Branch
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Branch
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Enumeration.Basic

/-!
# The finite cover of the normalization of the central fibre

For a `WorkingCover D` of the central fibre we build one finite open cover of the normalization:
the preimages of the central (product) discs, and for every node the two branch discs, which are
separate neighbourhoods of the two preimages of the node.  Every member comes with a holomorphic
coordinate onto a disc of the working radius and its holomorphic inverse, and the cover realises
exactly the maps `ψ i · b`, `Z j b · 0` and `Z j b 0 ·` of the working cover.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- Marks and branch points of the normalization of the central fibre. -/
def specialSet (F : CurveFamilyData g n) (b : F.B) : Set (F.obj b).val.curve.N :=
  Existence.specialSet (F.obj b).val

/-- The point of the total space below a point of the normalization. -/
def normPoint (F : CurveFamilyData g n) (b : F.B) (x : (F.obj b).val.curve.N) : F.T :=
  (F.realise b ((F.obj b).val.curve.ν x)).val

/-- Indices of the cover: the central discs, and two branch discs for every node. -/
abbrev NI (D : WorkingCover F b) : Type := Fin D.m ⊕ (Fin D.δ × Bool)

/-- The index of a central disc. -/
def pi (D : WorkingCover F b) (i : Fin D.m) : NI D := .inl i

/-- The index of the `X`-branch of a node. -/
def xi (D : WorkingCover F b) (j : Fin D.δ) : NI D := .inr (j, true)

/-- The index of the `Y`-branch of a node. -/
def yi (D : WorkingCover F b) (j : Fin D.δ) : NI D := .inr (j, false)

/-- The working radius of a member of the cover. -/
def radius (D : WorkingCover F b) : NI D → ℝ := Sum.elim (fun _ => D.r) (fun _ => D.δr)

/-- One finite cover of the normalization of the central fibre, with its coordinates. -/
structure NormalizationCharts (D : WorkingCover F b) where
  U : NI D → Set (F.obj b).val.curve.N
  p : NI D → ℂ → (F.obj b).val.curve.N
  coord : NI D → (F.obj b).val.curve.N → ℂ
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  p_mem : ∀ i, ∀ z ∈ ball (0 : ℂ) (radius D i), p i z ∈ U i
  coord_mem : ∀ i, ∀ x ∈ U i, coord i x ∈ ball (0 : ℂ) (radius D i)
  coord_p : ∀ i, ∀ z ∈ ball (0 : ℂ) (radius D i), coord i (p i z) = z
  p_coord : ∀ i, ∀ x ∈ U i, p i (coord i x) = x
  p_smooth : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (p i) (ball (0 : ℂ) (radius D i))
  coord_smooth : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (coord i) (U i)
  product_real : ∀ i, ∀ z ∈ ball (0 : ℂ) D.r, normPoint F b (p (pi D i) z) = D.ψ i z b
  x_real : ∀ j, ∀ ζ ∈ ball (0 : ℂ) D.δr, normPoint F b (p (xi D j) ζ) = D.Z j b ζ 0
  y_real : ∀ j, ∀ ζ ∈ ball (0 : ℂ) D.δr, normPoint F b (p (yi D j) ζ) = D.Z j b 0 ζ
  overlap : ∀ i j, ∀ z ∈ D.Ov i j, p (pi D i) z = p (pi D j) (D.G i j z)
  overlap_mem : ∀ i j x, x ∈ U (pi D i) → x ∈ U (pi D j) → coord (pi D i) x ∈ D.Ov i j
  overlap_x : ∀ i j, ∀ z ∈ D.Ax i j, p (pi D i) z = p (xi D j) (D.Xb i j z)
  overlap_x_mem : ∀ i j x, x ∈ U (pi D i) → x ∈ U (xi D j) → coord (pi D i) x ∈ D.Ax i j
  overlap_y : ∀ i j, ∀ z ∈ D.Ay i j, p (pi D i) z = p (yi D j) (D.Yb i j z)
  overlap_y_mem : ∀ i j x, x ∈ U (pi D i) → x ∈ U (yi D j) → coord (pi D i) x ∈ D.Ay i j
  branch_disjoint : Pairwise fun a c : Fin D.δ × Bool => Disjoint (U (.inr a)) (U (.inr c))
  center_branch : ∀ a : Fin D.δ × Bool, p (.inr a) 0 ∈ (F.obj b).val.curve.branchPoints
  center_x : ∀ j, (F.obj b).val.curve.ν (p (xi D j) 0) = D.q j
  center_y : ∀ j, (F.obj b).val.curve.ν (p (yi D j) 0) = D.q j
  branch_points : ∀ x ∈ (F.obj b).val.curve.branchPoints,
    ∃ a : Fin D.δ × Bool, x = p (.inr a) 0
  product_no_branch : ∀ i, ∀ x ∈ U (pi D i), x ∉ (F.obj b).val.curve.branchPoints
  branch_special : ∀ a : Fin D.δ × Bool, ∀ x ∈ U (.inr a), x ∈ specialSet F b →
    coord (.inr a) x = 0
  product_special : ∀ i, ∀ x ∈ U (pi D i), x ∈ specialSet F b → coord (pi D i) x = 0
  special_unique : ∀ x ∈ specialSet F b, ∀ i j, x ∈ U i → x ∈ U j → i = j

/-! ## Points of the normalization -/

theorem normPoint_proj (x : (F.obj b).val.curve.N) : F.F.proj (normPoint F b x) = b :=
  (F.realise b ((F.obj b).val.curve.ν x)).2

theorem normPoint_geom (x : (F.obj b).val.curve.N) :
    normPoint F b x = ((F.geom.norm b).ν (F.norm b x)).val :=
  congrArg Subtype.val (F.descent b x)

theorem normPoint_smooth :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (normPoint F b) := by
  have e : normPoint F b = (fun z => ((F.geom.norm b).ν z).val) ∘ (F.norm b) :=
    funext fun x => normPoint_geom x
  rw [e]
  exact (F.holNorm b).comp (F.norm b).contMDiff

theorem normPoint_surj (y : F.T) (hy : F.F.proj y = b) :
    ∃ x : (F.obj b).val.curve.N, normPoint F b x = y := by
  obtain ⟨x, hx⟩ := (F.obj b).val.curve.ν_surjective ((F.realise b).symm ⟨y, hy⟩)
  refine ⟨x, ?_⟩
  unfold normPoint
  rw [hx, Homeomorph.apply_symm_apply]

theorem normPoint_eq_iff (x x' : (F.obj b).val.curve.N) :
    normPoint F b x = normPoint F b x' ↔
      (F.obj b).val.curve.ν x = (F.obj b).val.curve.ν x' :=
  ⟨fun h => (F.realise b).injective (Subtype.ext h), fun h => by unfold normPoint; rw [h]⟩

theorem not_branch_of_smooth {x : (F.obj b).val.curve.N}
    (hx : normPoint F b x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    x ∉ (F.obj b).val.curve.branchPoints := by
  rintro ⟨x', hne, he⟩
  exact (mem_smoothLocus_iff_not_mem_nodes F b _).1 hx ⟨x, x', hne, rfl, he.symm⟩

theorem eq_of_smooth {x x' : (F.obj b).val.curve.N}
    (hx : normPoint F b x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    (h : normPoint F b x = normPoint F b x') : x = x' := by
  by_contra hne
  exact not_branch_of_smooth hx ⟨x', hne, (normPoint_eq_iff x x').1 h⟩

/-- A holomorphic coordinate with a two-sided inverse has a holomorphic inverse. -/
theorem contMDiffOn_of_inverse {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {U : Set N} {V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {c : N → ℂ} {p : ℂ → N} (hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c U)
    (hp : ∀ z ∈ V, p z ∈ U ∧ c (p z) = z) (hq : ∀ x ∈ U, c x ∈ V ∧ p (c x) = x) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p V := by
  intro z0 hz0
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨hx0, hcx0⟩ := hp z0 hz0
  set e := chartAt ℂ (p z0) with he
  set w0 : ℂ := e (p z0) with hw0
  set S : Set ℂ := e.target ∩ e.symm ⁻¹' U with hS
  have hSo : IsOpen S := e.isOpen_inter_preimage_symm hU
  have hxs : p z0 ∈ e.source := mem_chart_source ℂ _
  have hw0S : w0 ∈ S := ⟨e.map_source hxs, by rw [mem_preimage, hw0, e.left_inv hxs]; exact hx0⟩
  set h : ℂ → ℂ := fun w => c (e.symm w) with hh
  have hhs : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h S :=
    hc.comp ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := p z0)).mono inter_subset_left)
      (fun w hw => hw.2)
  have hhd : ContDiffOn ℂ ω h S := contMDiffOn_iff_contDiffOn.1 hhs
  have hinj : InjOn h S := by
    intro v hv v' hv' hvv
    have h1 : e.symm v = e.symm v' := by
      rw [← (hq _ hv.2).2, ← (hq _ hv'.2).2]
      exact congrArg p hvv
    rw [← e.right_inv hv.1, ← e.right_inv hv'.1, h1]
  have hd : deriv h w0 ≠ 0 :=
    CousinLinear.NodalLinear.deriv_ne_zero_of_injOn hSo (hhd.differentiableOn le_top) hinj hw0S
  have han : AnalyticAt ℂ h w0 :=
    (hhd.differentiableOn le_top).analyticAt (hSo.mem_nhds hw0S)
  have hs : HasStrictDerivAt h (deriv h w0) w0 := by
    have := han.hasStrictFDerivAt.hasStrictDerivAt
    rwa [fderiv_deriv] at this
  have hsf := hs.hasStrictFDerivAt_equiv hd
  set Φ := hsf.toPartialHomeomorph h with hΦ
  have hΦc : (Φ : ℂ → ℂ) = h := hsf.toPartialHomeomorph_coe
  have hw0Φ : w0 ∈ Φ.source := hsf.mem_toPartialHomeomorph_source
  have hhw0 : h w0 = z0 := by
    show c (e.symm (e (p z0))) = z0
    rw [e.left_inv hxs, hcx0]
  have hΦw0 : Φ w0 = z0 := by rw [hΦc]; exact hhw0
  have hz0Φ : z0 ∈ Φ.target := by
    rw [← hΦw0]
    exact Φ.map_source hw0Φ
  have hsymm0 : Φ.symm z0 = w0 := by
    rw [← hΦw0]
    exact Φ.left_inv hw0Φ
  have hΦan : AnalyticAt ℂ Φ.symm z0 := by
    refine Φ.analyticAt_symm hz0Φ (i := ContinuousLinearEquiv.unitsEquivAut ℂ
      (Units.mk0 (deriv h w0) hd)) ?_ ?_
    · rw [hsymm0, hΦc]
      exact han
    · rw [hsymm0, hΦc]
      exact hsf.hasFDerivAt.fderiv
  have hcont : ContinuousAt Φ.symm z0 := hΦan.continuousAt
  have hev : p =ᶠ[𝓝 z0] fun z => e.symm (Φ.symm z) := by
    have h1 : ∀ᶠ z in 𝓝 z0, Φ.symm z ∈ S :=
      hcont.preimage_mem_nhds (by rw [hsymm0]; exact hSo.mem_nhds hw0S)
    filter_upwards [h1, Φ.open_target.mem_nhds hz0Φ, hV.mem_nhds hz0] with z hz hzt hzV
    have h2 : h (Φ.symm z) = z := by
      rw [← hΦc]
      exact Φ.right_inv hzt
    have h3 := (hq _ hz.2).2
    show p z = e.symm (Φ.symm z)
    rw [← h3]
    exact congrArg p h2.symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ.symm z0 :=
    contMDiffAt_iff_contDiffAt.2 hΦan.contDiffAt
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (Φ.symm z0) := by
    rw [hsymm0]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := p z0)).contMDiffAt
      (e.open_target.mem_nhds hw0S.1)
  exact h2.comp z0 h1

/-! ## The node preimages -/

namespace WorkingCover

variable (D : WorkingCover F b)

/-- The point of the total space at the node `j`. -/
def nodePoint (j : Fin D.δ) : F.T := (F.realise b (D.q j)).val

theorem nodePoint_mem (j : Fin D.δ) : D.nodePoint j ∈ D.O j := D.hpO j

theorem eq_nodePoint {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j) (hyb : F.F.proj y = b)
    (hX : D.X j y = 0) (hY : D.Y j y = 0) : y = D.nodePoint j := by
  have hp : F.F.proj (D.nodePoint j) = b := (F.realise b (D.q j)).2
  exact D.hinj j y (D.O_subset j hy) _ (D.O_subset j (D.nodePoint_mem j)) (hyb.trans hp.symm)
    (hX.trans (D.hX0 j).symm) (hY.trans (D.hY0 j).symm)

theorem normPoint_eq_nodePoint_iff (j : Fin D.δ) (x : (F.obj b).val.curve.N) :
    normPoint F b x = D.nodePoint j ↔ (F.obj b).val.curve.ν x = D.q j :=
  ⟨fun h => (F.realise b).injective (Subtype.ext h), fun h => by
    unfold normPoint nodePoint; rw [h]⟩

theorem smooth_of_ne {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j)
    (h : ¬ (D.X j y = 0 ∧ D.Y j y = 0)) :
    y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  by_contra hc
  exact h ((D.hns j y (D.O_subset j hy)).1 hc)

theorem XY_zero (j : Fin D.δ) {x : (F.obj b).val.curve.N} (hx : normPoint F b x ∈ D.O j) :
    D.X j (normPoint F b x) * D.Y j (normPoint F b x) = 0 := by
  rw [D.hprod j _ (D.O_subset j hx), normPoint_proj, D.hτb]

theorem cont_X (j : Fin D.δ) : ContinuousOn (fun x => D.X j (normPoint F b x))
    (normPoint F b ⁻¹' D.O j) :=
  ((D.hX j).continuousOn.mono (D.O_subset j)).comp (normPoint_smooth (F := F) (b := b)).continuous.continuousOn
    fun _ h => h

theorem cont_Y (j : Fin D.δ) : ContinuousOn (fun x => D.Y j (normPoint F b x))
    (normPoint F b ⁻¹' D.O j) :=
  ((D.hY j).continuousOn.mono (D.O_subset j)).comp (normPoint_smooth (F := F) (b := b)).continuous.continuousOn
    fun _ h => h

theorem isOpen_preO (j : Fin D.δ) : IsOpen (normPoint F b ⁻¹' D.O j) :=
  (D.hO j).preimage (normPoint_smooth (F := F) (b := b)).continuous

/-- A branch coordinate read in a chart of the normalization is analytic. -/
theorem analytic_read {Q : F.T → ℂ} {j : Fin D.δ}
    (hQ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q (D.Oplus j))
    (z : (F.obj b).val.curve.N) :
    AnalyticOnNhd ℂ (fun v => Q (normPoint F b ((chartAt ℂ z).symm v)))
      ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' (normPoint F b ⁻¹' D.O j)) := by
  have hSo : IsOpen ((chartAt ℂ z).target ∩
      (chartAt ℂ z).symm ⁻¹' (normPoint F b ⁻¹' D.O j)) :=
    (chartAt ℂ z).isOpen_inter_preimage_symm (D.isOpen_preO j)
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun v => normPoint F b ((chartAt ℂ z).symm v))
      ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' (normPoint F b ⁻¹' D.O j)) :=
    (normPoint_smooth (F := F) (b := b)).comp_contMDiffOn
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := z)).mono inter_subset_left)
  have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun v => Q (normPoint F b ((chartAt ℂ z).symm v)))
      ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' (normPoint F b ⁻¹' D.O j)) :=
    (hQ.mono (D.O_subset j)).comp h1 fun v hv => hv.2
  exact ((contMDiffOn_iff_contDiffOn.1 h2).differentiableOn le_top).analyticOnNhd hSo

/-- Near a preimage of a node there is a disc on which one branch coordinate vanishes, and not
both. -/
theorem branch_type {j : Fin D.δ} {z : (F.obj b).val.curve.N}
    (hz : (F.obj b).val.curve.ν z = D.q j) :
    ((∀ᶠ x in 𝓝 z, D.Y j (normPoint F b x) = 0) ∨
      (∀ᶠ x in 𝓝 z, D.X j (normPoint F b x) = 0)) ∧
    ¬ ((∀ᶠ x in 𝓝 z, D.Y j (normPoint F b x) = 0) ∧
      (∀ᶠ x in 𝓝 z, D.X j (normPoint F b x) = 0)) := by
  classical
  have hzO : normPoint F b z ∈ D.O j := by
    rw [(D.normPoint_eq_nodePoint_iff j z).2 hz]
    exact D.nodePoint_mem j
  set e := chartAt ℂ z with he
  set S : Set ℂ := e.target ∩ e.symm ⁻¹' (normPoint F b ⁻¹' D.O j) with hS
  have hSo : IsOpen S := e.isOpen_inter_preimage_symm (D.isOpen_preO j)
  have hzs : z ∈ e.source := mem_chart_source ℂ z
  have hv0 : e z ∈ S := ⟨e.map_source hzs, by rw [mem_preimage, e.left_inv hzs]; exact hzO⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo (e z) hv0
  set fX : ℂ → ℂ := fun v => D.X j (normPoint F b (e.symm v)) with hfX
  set fY : ℂ → ℂ := fun v => D.Y j (normPoint F b (e.symm v)) with hfY
  have hXa : AnalyticOnNhd ℂ fX (ball (e z) ε) := (D.analytic_read (D.hX j) z).mono hball
  have hYa : AnalyticOnNhd ℂ fY (ball (e z) ε) := (D.analytic_read (D.hY j) z).mono hball
  have hpre : IsPreconnected (ball (e z) ε) := (convex_ball _ _).isPreconnected
  have hmul : ∀ v ∈ ball (e z) ε, fX v * fY v = 0 := fun v hv => D.XY_zero j (hball hv).2
  have hev : ∀ Q : ℂ → ℂ, (∀ᶠ x in 𝓝 z, Q (e x) = 0) ↔ Q =ᶠ[𝓝 (e z)] 0 := by
    intro Q
    constructor
    · intro h
      have hc : ContinuousAt e.symm (e z) := e.continuousAt_symm (e.map_source hzs)
      have h1 : ∀ᶠ v in 𝓝 (e z), Q (e (e.symm v)) = 0 := by
        have h2 : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
          have := hc.tendsto
          rwa [e.left_inv hzs] at this
        exact h2.eventually h
      filter_upwards [h1, e.open_target.mem_nhds (e.map_source hzs)] with v hv hvt
      rwa [e.right_inv hvt] at hv
    · intro h
      exact (e.continuousAt hzs).eventually h
  have hconv : ∀ (Q : F.T → ℂ), (∀ᶠ x in 𝓝 z, Q (normPoint F b x) = 0) ↔
      (fun v => Q (normPoint F b (e.symm v))) =ᶠ[𝓝 (e z)] 0 := by
    intro Q
    rw [← hev]
    refine eventually_congr ?_
    filter_upwards [e.open_source.mem_nhds hzs] with x hx
    rw [e.left_inv hx]
  have hor : (∀ v ∈ ball (e z) ε, fY v = 0) ∨ (∀ v ∈ ball (e z) ε, fX v = 0) := by
    by_cases h : ∀ v ∈ ball (e z) ε, fX v = 0
    · exact Or.inr h
    left
    push_neg at h
    obtain ⟨v0, hv0', hne⟩ := h
    have h0 : fY =ᶠ[𝓝 v0] 0 := by
      filter_upwards [(hXa v0 hv0').continuousAt.eventually_ne hne,
        isOpen_ball.mem_nhds hv0'] with v hv hvb
      exact (mul_eq_zero.1 (hmul v hvb)).resolve_left hv
    exact fun v hv => hYa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hv0' h0 hv
  refine ⟨?_, ?_⟩
  · rcases hor with h | h
    · exact Or.inl ((hconv (D.Y j)).2 (mem_of_superset (ball_mem_nhds _ hε) h))
    · exact Or.inr ((hconv (D.X j)).2 (mem_of_superset (ball_mem_nhds _ hε) h))
  · rintro ⟨hY, hX⟩
    have hsmall : ∀ᶠ v in 𝓝 (e z), v ∈ S ∧ fX v = 0 ∧ fY v = 0 := by
      filter_upwards [hSo.mem_nhds hv0, (hconv (D.X j)).1 hX, (hconv (D.Y j)).1 hY]
        with v h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hsmall
    have hfin : (normPoint F b ⁻¹' {D.nodePoint j}).Finite := by
      have h2 : ((F.obj b).val.curve.ν ⁻¹' (F.obj b).val.curve.nodes).Finite := by
        rw [← branchPoints_eq_preimage]
        exact (finite_ncard_branchPoints (F.obj b).val.curve).1
      refine h2.subset fun x hx => ?_
      rw [mem_preimage, (D.normPoint_eq_nodePoint_iff j x).1 hx]
      exact D.hq_nodes j
    have hinf : (ball (e z) r).Infinite :=
      infinite_of_mem_nhds (e z) (ball_mem_nhds _ hr)
    refine hinf (Set.Finite.of_finite_image (f := e.symm) (hfin.subset ?_) ?_)
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hrS hv
      exact D.eq_nodePoint h1.2 (normPoint_proj _) h2 h3
    · intro v hv v' hv' h
      rw [← e.right_inv (hrS hv).1.1, ← e.right_inv (hrS hv').1.1, h]

/-- Two different preimages of a node cannot both lie on the branch cut out by `Q' = 0`. -/
theorem not_same_branch {j : Fin D.δ} {Q Q' : F.T → ℂ}
    (hQ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q (D.Oplus j))
    (h0 : Q (D.nodePoint j) = 0)
    (hsep : ∀ y ∈ D.O j, ∀ y' ∈ D.O j, F.F.proj y = b → F.F.proj y' = b → Q y = Q y' →
      Q' y = 0 → Q' y' = 0 → y = y')
    (hsm : ∀ y ∈ D.O j, Q y ≠ 0 →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    (hnc : ∀ z : (F.obj b).val.curve.N, (F.obj b).val.curve.ν z = D.q j →
      (∀ᶠ x in 𝓝 z, Q' (normPoint F b x) = 0) → ¬ ∀ᶠ x in 𝓝 z, Q (normPoint F b x) = 0)
    {z z' : (F.obj b).val.curve.N} (hz : (F.obj b).val.curve.ν z = D.q j)
    (hz' : (F.obj b).val.curve.ν z' = D.q j) (hne : z ≠ z')
    (hY : ∀ᶠ x in 𝓝 z, Q' (normPoint F b x) = 0)
    (hY' : ∀ᶠ x in 𝓝 z', Q' (normPoint F b x) = 0) : False := by
  obtain ⟨A, A', hA, hA', hzA, hzA', hd⟩ := t2_separation hne
  have key : ∀ (z : (F.obj b).val.curve.N), (F.obj b).val.curve.ν z = D.q j →
      (∀ᶠ x in 𝓝 z, Q' (normPoint F b x) = 0) → ∀ A : Set (F.obj b).val.curve.N, IsOpen A →
      z ∈ A → ∀ᶠ ζ in 𝓝 (0 : ℂ), ∃ x ∈ A, normPoint F b x ∈ D.O j ∧
        Q' (normPoint F b x) = 0 ∧ Q (normPoint F b x) = ζ := by
    intro z hz hY A hA hzA
    set e := chartAt ℂ z with he
    have hzs : z ∈ e.source := mem_chart_source ℂ z
    have hzO : normPoint F b z ∈ D.O j := by
      rw [(D.normPoint_eq_nodePoint_iff j z).2 hz]
      exact D.nodePoint_mem j
    have hsymm : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
      have := (e.continuousAt_symm (e.map_source hzs)).tendsto
      rwa [e.left_inv hzs] at this
    have hgood : ∀ᶠ v in 𝓝 (e z), e.symm v ∈ A ∧ normPoint F b (e.symm v) ∈ D.O j ∧
        Q' (normPoint F b (e.symm v)) = 0 := by
      have h1 : ∀ᶠ x in 𝓝 z, x ∈ A ∧ normPoint F b x ∈ D.O j ∧ Q' (normPoint F b x) = 0 := by
        filter_upwards [hA.mem_nhds hzA, (D.isOpen_preO j).mem_nhds hzO, hY] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
      exact hsymm.eventually h1
    set f : ℂ → ℂ := fun v => Q (normPoint F b (e.symm v)) with hf
    have hfa : AnalyticAt ℂ f (e z) :=
      D.analytic_read hQ z (e z) ⟨e.map_source hzs, by
        rw [mem_preimage, ← he, e.left_inv hzs]; exact hzO⟩
    have hf0 : f (e z) = 0 := by
      show Q (normPoint F b (e.symm (e z))) = 0
      rw [e.left_inv hzs, (D.normPoint_eq_nodePoint_iff j z).2 hz, h0]
    rcases hfa.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      refine hnc z hz hY ?_
      have h1 : ∀ᶠ x in 𝓝 z, f (e x) = 0 := by
        refine (e.continuousAt hzs).eventually (p := fun v => f v = 0) ?_
        filter_upwards [h] with v hv
        rw [hv, hf0]
      filter_upwards [h1, e.open_source.mem_nhds hzs] with x hx hxs
      have h2 : Q (normPoint F b (e.symm (e x))) = 0 := hx
      rwa [e.left_inv hxs] at h2
    · rw [hf0] at h
      have h1 : ∀ᶠ ζ in map f (𝓝 (e z)), ∃ x ∈ A, normPoint F b x ∈ D.O j ∧
          Q' (normPoint F b x) = 0 ∧ Q (normPoint F b x) = ζ := by
        rw [eventually_map]
        filter_upwards [hgood] with v hv
        exact ⟨e.symm v, hv.1, hv.2.1, hv.2.2, rfl⟩
      exact h h1
  have h1 := (key z hz hY A hA hzA).and (key z' hz' hY' A' hA' hzA')
  have h2 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ((∃ x ∈ A, normPoint F b x ∈ D.O j ∧
      Q' (normPoint F b x) = 0 ∧ Q (normPoint F b x) = ζ) ∧
      (∃ x ∈ A', normPoint F b x ∈ D.O j ∧ Q' (normPoint F b x) = 0 ∧
        Q (normPoint F b x) = ζ)) ∧ ζ ≠ 0 :=
    (h1.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
  obtain ⟨ζ, ⟨⟨x, hxA, hxO, hxQ', hxQ⟩, x', hx'A, hx'O, hx'Q', hx'Q⟩, hζ⟩ := h2.exists
  have he : normPoint F b x = normPoint F b x' :=
    hsep _ hxO _ hx'O (normPoint_proj _) (normPoint_proj _) (hxQ.trans hx'Q.symm) hxQ' hx'Q'
  have hs := hsm _ hxO (by rw [hxQ]; exact hζ)
  have hxx := eq_of_smooth hs he
  exact Set.disjoint_left.1 hd hxA (hxx ▸ hx'A)

/-- The two preimages of a node are the centres of its two branches. -/
theorem exists_node_preimages (j : Fin D.δ) :
    ∃ zx zy : (F.obj b).val.curve.N, zx ≠ zy ∧ (F.obj b).val.curve.ν zx = D.q j ∧
      (F.obj b).val.curve.ν zy = D.q j ∧
      (∀ z, (F.obj b).val.curve.ν z = D.q j → z = zx ∨ z = zy) ∧
      (∀ᶠ x in 𝓝 zx, D.Y j (normPoint F b x) = 0) ∧
      (∀ᶠ x in 𝓝 zy, D.X j (normPoint F b x) = 0) := by
  obtain ⟨a, c, hne, ha, hc⟩ := D.hq_nodes j
  have hall : ∀ z, (F.obj b).val.curve.ν z = D.q j → z = a ∨ z = c := by
    intro z hz
    rcases (F.obj b).val.curve.fibre_le_two a c z (ha.trans hc.symm) (ha.trans hz.symm) with
      h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hXsm : ∀ y ∈ D.O j, D.X j y ≠ 0 →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
    fun y hy h => D.smooth_of_ne hy fun hc => h hc.1
  have hYsm : ∀ y ∈ D.O j, D.Y j y ≠ 0 →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
    fun y hy h => D.smooth_of_ne hy fun hc => h hc.2
  have notX : ∀ z z' : (F.obj b).val.curve.N, (F.obj b).val.curve.ν z = D.q j →
      (F.obj b).val.curve.ν z' = D.q j → z ≠ z' →
      (∀ᶠ x in 𝓝 z, D.Y j (normPoint F b x) = 0) →
      (∀ᶠ x in 𝓝 z', D.Y j (normPoint F b x) = 0) → False := by
    intro z z' hz hz' h h1 h2
    refine D.not_same_branch (Q := D.X j) (Q' := D.Y j) (D.hX j) (D.hX0 j) ?_ hXsm ?_
      hz hz' h h1 h2
    · intro y hy y' hy' hyb hy'b hQ h0 h0'
      exact D.hinj j y (D.O_subset j hy) y' (D.O_subset j hy') (hyb.trans hy'b.symm) hQ
        (h0.trans h0'.symm)
    · intro w hw hY hX
      exact (D.branch_type hw).2 ⟨hY, hX⟩
  have notY : ∀ z z' : (F.obj b).val.curve.N, (F.obj b).val.curve.ν z = D.q j →
      (F.obj b).val.curve.ν z' = D.q j → z ≠ z' →
      (∀ᶠ x in 𝓝 z, D.X j (normPoint F b x) = 0) →
      (∀ᶠ x in 𝓝 z', D.X j (normPoint F b x) = 0) → False := by
    intro z z' hz hz' h h1 h2
    refine D.not_same_branch (Q := D.Y j) (Q' := D.X j) (D.hY j) (D.hY0 j) ?_ hYsm ?_
      hz hz' h h1 h2
    · intro y hy y' hy' hyb hy'b hQ h0 h0'
      exact D.hinj j y (D.O_subset j hy) y' (D.O_subset j hy') (hyb.trans hy'b.symm)
        (h0.trans h0'.symm) hQ
    · intro w hw hX hY
      exact (D.branch_type hw).2 ⟨hY, hX⟩
  rcases (D.branch_type ha).1 with h1 | h1 <;> rcases (D.branch_type hc).1 with h2 | h2
  · exact (notX a c ha hc hne h1 h2).elim
  · exact ⟨a, c, hne, ha, hc, hall, h1, h2⟩
  · exact ⟨c, a, hne.symm, hc, ha, fun z hz => (hall z hz).symm, h2, h1⟩
  · exact (notY a c ha hc hne h1 h2).elim

/-- The centre of the `X`-branch. -/
def zx (j : Fin D.δ) : (F.obj b).val.curve.N := (D.exists_node_preimages j).choose

/-- The centre of the `Y`-branch. -/
def zy (j : Fin D.δ) : (F.obj b).val.curve.N := (D.exists_node_preimages j).choose_spec.choose

theorem zx_zy (j : Fin D.δ) : D.zx j ≠ D.zy j ∧ (F.obj b).val.curve.ν (D.zx j) = D.q j ∧
    (F.obj b).val.curve.ν (D.zy j) = D.q j ∧
    (∀ z, (F.obj b).val.curve.ν z = D.q j → z = D.zx j ∨ z = D.zy j) ∧
    (∀ᶠ x in 𝓝 (D.zx j), D.Y j (normPoint F b x) = 0) ∧
    (∀ᶠ x in 𝓝 (D.zy j), D.X j (normPoint F b x) = 0) :=
  (D.exists_node_preimages j).choose_spec.choose_spec

theorem np_zx (j : Fin D.δ) : normPoint F b (D.zx j) = D.nodePoint j :=
  (D.normPoint_eq_nodePoint_iff j _).2 (D.zx_zy j).2.1

theorem np_zy (j : Fin D.δ) : normPoint F b (D.zy j) = D.nodePoint j :=
  (D.normPoint_eq_nodePoint_iff j _).2 (D.zx_zy j).2.2.1

/-! ## The members of the cover -/

/-- The open set of a member of the cover. -/
def nU : NI D → Set (F.obj b).val.curve.N
  | .inl i => {x | normPoint F b x ∈ D.W i ∧ D.φ i (normPoint F b x) ∈ ball (0 : ℂ) D.r}
  | .inr (j, true) => {x | normPoint F b x ∈ D.O j ∧ D.Y j (normPoint F b x) = 0 ∧ x ≠ D.zy j}
  | .inr (j, false) => {x | normPoint F b x ∈ D.O j ∧ D.X j (normPoint F b x) = 0 ∧ x ≠ D.zx j}

/-- The coordinate of a member of the cover. -/
def ncoord : NI D → (F.obj b).val.curve.N → ℂ
  | .inl i => fun x => D.φ i (normPoint F b x)
  | .inr (j, true) => fun x => D.X j (normPoint F b x)
  | .inr (j, false) => fun x => D.Y j (normPoint F b x)

theorem isOpen_xset (j : Fin D.δ) : IsOpen (D.nU (.inr (j, true))) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hO, hY, hne⟩
  have hOn := (D.isOpen_preO j).mem_nhds (show x ∈ normPoint F b ⁻¹' D.O j from hO)
  by_cases hX : D.X j (normPoint F b x) = 0
  · have hxq : normPoint F b x = D.nodePoint j := D.eq_nodePoint hO (normPoint_proj _) hX hY
    have hx : x = D.zx j := ((D.zx_zy j).2.2.2.1 x
      ((D.normPoint_eq_nodePoint_iff j x).1 hxq)).resolve_right hne
    have h1 := (D.zx_zy j).2.2.2.2.1
    rw [← hx] at h1
    filter_upwards [hOn, h1, isOpen_ne.mem_nhds hne] with x' a1 a2 a3
    exact ⟨a1, a2, a3⟩
  · have h1 : ∀ᶠ x' in 𝓝 x, D.X j (normPoint F b x') ≠ 0 :=
      ((D.cont_X j).continuousAt hOn).eventually_ne hX
    filter_upwards [hOn, h1] with x' a1 a2
    refine ⟨a1, (mul_eq_zero.1 (D.XY_zero j a1)).resolve_left a2, fun h => a2 ?_⟩
    rw [h, D.np_zy]
    exact D.hX0 j

theorem isOpen_yset (j : Fin D.δ) : IsOpen (D.nU (.inr (j, false))) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hO, hX, hne⟩
  have hOn := (D.isOpen_preO j).mem_nhds (show x ∈ normPoint F b ⁻¹' D.O j from hO)
  by_cases hY : D.Y j (normPoint F b x) = 0
  · have hxq : normPoint F b x = D.nodePoint j := D.eq_nodePoint hO (normPoint_proj _) hX hY
    have hx : x = D.zy j := ((D.zx_zy j).2.2.2.1 x
      ((D.normPoint_eq_nodePoint_iff j x).1 hxq)).resolve_left hne
    have h1 := (D.zx_zy j).2.2.2.2.2
    rw [← hx] at h1
    filter_upwards [hOn, h1, isOpen_ne.mem_nhds hne] with x' a1 a2 a3
    exact ⟨a1, a2, a3⟩
  · have h1 : ∀ᶠ x' in 𝓝 x, D.Y j (normPoint F b x') ≠ 0 :=
      ((D.cont_Y j).continuousAt hOn).eventually_ne hY
    filter_upwards [hOn, h1] with x' a1 a2
    refine ⟨a1, (mul_eq_zero.1 (D.XY_zero j a1)).resolve_right a2, fun h => a2 ?_⟩
    rw [h, D.np_zx]
    exact D.hY0 j

theorem isOpen_nU (i : NI D) : IsOpen (D.nU i) := by
  rcases i with i | ⟨j, s⟩
  · have h1 : IsOpen (normPoint F b ⁻¹' D.W i) :=
      (D.hW i).1.preimage (normPoint_smooth (F := F) (b := b)).continuous
    have h2 : ContinuousOn (fun x => D.φ i (normPoint F b x)) (normPoint F b ⁻¹' D.W i) :=
      (D.hW i).2.2.1.continuousOn.comp (normPoint_smooth (F := F) (b := b)).continuous.continuousOn
        fun _ h => h
    exact h2.isOpen_inter_preimage h1 isOpen_ball
  · cases s
    · exact D.isOpen_yset j
    · exact D.isOpen_xset j

theorem product_point {i : Fin D.m} {x : (F.obj b).val.curve.N} (hx : x ∈ D.nU (.inl i)) :
    D.ψ i (D.φ i (normPoint F b x)) b = normPoint F b x ∧
      normPoint F b x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  have h := (D.chart_mem i hx.1).2
  rw [normPoint_proj] at h
  refine ⟨h, ?_⟩
  have h1 := D.smooth_psi i (D.ball_sub hx.2)
  rwa [h] at h1

theorem x_point {j : Fin D.δ} {x : (F.obj b).val.curve.N} (hx : x ∈ D.nU (.inr (j, true))) :
    D.Z j b (D.X j (normPoint F b x)) 0 = normPoint F b x := by
  have h := D.work_inverse_left hx.1
  rwa [normPoint_proj, hx.2.1] at h

theorem y_point {j : Fin D.δ} {x : (F.obj b).val.curve.N} (hx : x ∈ D.nU (.inr (j, false))) :
    D.Z j b 0 (D.Y j (normPoint F b x)) = normPoint F b x := by
  have h := D.work_inverse_left hx.1
  rwa [normPoint_proj, hx.2.1] at h

theorem bij (i : NI D) : BijOn (D.ncoord i) (D.nU i) (ball (0 : ℂ) (radius D i)) := by
  rcases i with i | ⟨j, s⟩
  · refine ⟨fun x hx => hx.2, fun x hx x' hx' h => ?_, fun z hz => ?_⟩
    · have h1 := D.product_point hx
      have h2 := D.product_point hx'
      refine eq_of_smooth h1.2 (h1.1.symm.trans (Eq.trans ?_ h2.1))
      exact congrArg (fun t => D.ψ i t b) h
    · have hz' : z ∈ ball (0 : ℂ) D.r := hz
      obtain ⟨hW, hp, hφ⟩ := D.psi_mem i (D.ball_sub hz')
      obtain ⟨x, hx⟩ := normPoint_surj _ hp
      refine ⟨x, ⟨by rw [hx]; exact hW, by rw [hx, hφ]; exact hz'⟩, ?_⟩
      show D.φ i (normPoint F b x) = z
      rw [hx, hφ]
  · have hr := D.hδr
    cases s
    · refine ⟨fun x hx => mem_ball_zero_iff.2 (D.work_bound hx.1).2, fun x hx x' hx' h => ?_,
        fun ζ hζ => ?_⟩
      · have h1 : normPoint F b x = normPoint F b x' := by
          rw [← D.y_point hx, ← D.y_point hx']
          exact congrArg (fun t => D.Z j b 0 t) h
        by_cases hsm : D.X j (normPoint F b x) = 0 ∧ D.Y j (normPoint F b x) = 0
        · have hq := D.eq_nodePoint hx.1 (normPoint_proj _) hsm.1 hsm.2
          have e1 := ((D.zx_zy j).2.2.2.1 x
            ((D.normPoint_eq_nodePoint_iff j x).1 hq)).resolve_left hx.2.2
          have e2 := ((D.zx_zy j).2.2.2.1 x'
            ((D.normPoint_eq_nodePoint_iff j x').1 (h1 ▸ hq))).resolve_left hx'.2.2
          rw [e1, e2]
        · exact eq_of_smooth (D.smooth_of_ne hx.1 hsm) h1
      · have hζ' : ‖ζ‖ < D.δr := mem_ball_zero_iff.1 hζ
        obtain ⟨hO, hp, hX, hY⟩ := D.work_inverse j b D.hbVn 0 ζ (by simpa using hr) hζ'
          (by rw [zero_mul, D.hτb])
        obtain ⟨x, hx⟩ := normPoint_surj _ hp
        by_cases hxz : x = D.zx j
        · have h0 : ζ = 0 := by
            rw [← hY, ← hx, hxz, D.np_zx]
            exact D.hY0 j
          refine ⟨D.zy j, ⟨by rw [D.np_zy]; exact D.nodePoint_mem j,
            by rw [D.np_zy]; exact D.hX0 j, (D.zx_zy j).1.symm⟩, ?_⟩
          show D.Y j (normPoint F b (D.zy j)) = ζ
          rw [D.np_zy, h0]
          exact D.hY0 j
        · refine ⟨x, ⟨by rw [hx]; exact hO, by rw [hx]; exact hX, hxz⟩, ?_⟩
          show D.Y j (normPoint F b x) = ζ
          rw [hx]
          exact hY
    · refine ⟨fun x hx => mem_ball_zero_iff.2 (D.work_bound hx.1).1, fun x hx x' hx' h => ?_,
        fun ζ hζ => ?_⟩
      · have h1 : normPoint F b x = normPoint F b x' := by
          rw [← D.x_point hx, ← D.x_point hx']
          exact congrArg (fun t => D.Z j b t 0) h
        by_cases hsm : D.X j (normPoint F b x) = 0 ∧ D.Y j (normPoint F b x) = 0
        · have hq := D.eq_nodePoint hx.1 (normPoint_proj _) hsm.1 hsm.2
          have e1 := ((D.zx_zy j).2.2.2.1 x
            ((D.normPoint_eq_nodePoint_iff j x).1 hq)).resolve_right hx.2.2
          have e2 := ((D.zx_zy j).2.2.2.1 x'
            ((D.normPoint_eq_nodePoint_iff j x').1 (h1 ▸ hq))).resolve_right hx'.2.2
          rw [e1, e2]
        · exact eq_of_smooth (D.smooth_of_ne hx.1 hsm) h1
      · have hζ' : ‖ζ‖ < D.δr := mem_ball_zero_iff.1 hζ
        obtain ⟨hO, hp, hX, hY⟩ := D.work_inverse j b D.hbVn ζ 0 hζ' (by simpa using hr)
          (by rw [mul_zero, D.hτb])
        obtain ⟨x, hx⟩ := normPoint_surj _ hp
        by_cases hxz : x = D.zy j
        · have h0 : ζ = 0 := by
            rw [← hX, ← hx, hxz, D.np_zy]
            exact D.hX0 j
          refine ⟨D.zx j, ⟨by rw [D.np_zx]; exact D.nodePoint_mem j,
            by rw [D.np_zx]; exact D.hY0 j, (D.zx_zy j).1⟩, ?_⟩
          show D.X j (normPoint F b (D.zx j)) = ζ
          rw [D.np_zx, h0]
          exact D.hX0 j
        · refine ⟨x, ⟨by rw [hx]; exact hO, by rw [hx]; exact hY, hxz⟩, ?_⟩
          show D.X j (normPoint F b x) = ζ
          rw [hx]
          exact hX

theorem smooth_ncoord (i : NI D) : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (D.ncoord i) (D.nU i) := by
  rcases i with i | ⟨j, s⟩
  · exact (D.hW i).2.2.1.comp (normPoint_smooth (F := F) (b := b)).contMDiffOn fun _ h => h.1
  · cases s
    · exact (D.hY j).comp (normPoint_smooth (F := F) (b := b)).contMDiffOn
        fun _ h => D.O_subset j h.1
    · exact (D.hX j).comp (normPoint_smooth (F := F) (b := b)).contMDiffOn
        fun _ h => D.O_subset j h.1

end WorkingCover

/-- The cover of the normalization of the central fibre exists. -/
theorem normalization_charts (D : WorkingCover F b) : Nonempty (NormalizationCharts D) := by
  classical
  haveI : Nonempty (F.obj b).val.curve.N :=
    ⟨(F.norm b).symm (F.geom.norm b).surface.nonempty.some⟩
  set p : NI D → ℂ → (F.obj b).val.curve.N :=
    fun i => Function.invFunOn (D.ncoord i) (D.nU i) with hp
  have h1 : ∀ i, ∀ z ∈ ball (0 : ℂ) (radius D i), p i z ∈ D.nU i ∧ D.ncoord i (p i z) = z := by
    intro i z hz
    have h : ∃ a ∈ D.nU i, D.ncoord i a = z := (D.bij i).surjOn hz
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have h2 : ∀ i, ∀ x ∈ D.nU i, p i (D.ncoord i x) = x := fun i x hx =>
    (D.bij i).injOn.leftInvOn_invFunOn hx
  have h3 : ∀ i x, x ∈ D.nU i → ∀ z, D.ncoord i x = z → p i z = x := fun i x hx z hz => by
    rw [← hz]; exact h2 i x hx
  have hprod : ∀ i, ∀ z ∈ ball (0 : ℂ) D.r,
      normPoint F b (p (pi D i) z) = D.ψ i z b := by
    intro i z hz
    obtain ⟨hm, hc⟩ := h1 (pi D i) z hz
    have h := (D.product_point hm).1
    have hc' : D.φ i (normPoint F b (p (pi D i) z)) = z := hc
    rw [hc'] at h
    exact h.symm
  have hcx : ∀ j, p (xi D j) 0 = D.zx j := fun j =>
    h3 (xi D j) (D.zx j) ⟨by rw [D.np_zx]; exact D.nodePoint_mem j,
      by rw [D.np_zx]; exact D.hY0 j, (D.zx_zy j).1⟩ 0 (by
        show D.X j (normPoint F b (D.zx j)) = 0
        rw [D.np_zx]; exact D.hX0 j)
  have hcy : ∀ j, p (yi D j) 0 = D.zy j := fun j =>
    h3 (yi D j) (D.zy j) ⟨by rw [D.np_zy]; exact D.nodePoint_mem j,
      by rw [D.np_zy]; exact D.hX0 j, (D.zx_zy j).1.symm⟩ 0 (by
        show D.Y j (normPoint F b (D.zy j)) = 0
        rw [D.np_zy]; exact D.hY0 j)
  have hbp : ∀ x ∈ (F.obj b).val.curve.branchPoints, ∃ j, x = D.zx j ∨ x = D.zy j := by
    rintro x ⟨x', hne, he⟩
    obtain ⟨j, hj⟩ := D.hq_all _ ⟨x, x', hne, rfl, he.symm⟩
    exact ⟨j, (D.zx_zy j).2.2.2.1 x hj.symm⟩
  have hmark : ∀ (k : Fin n) (x : (F.obj b).val.curve.N),
      (F.obj b).val.curve.ν x = (F.obj b).val.mark k → normPoint F b x = F.F.mark k b := by
    intro k x hx
    unfold normPoint
    rw [hx]
    exact F.mark b k
  have hnode : ∀ (a : Fin D.δ × Bool) (x : (F.obj b).val.curve.N), x ∈ D.nU (.inr a) →
      normPoint F b x ∈ D.O a.1 := by
    rintro ⟨j, s⟩ x hx
    cases s <;> exact hx.1
  have hbd : Pairwise fun a c : Fin D.δ × Bool => Disjoint (D.nU (.inr a)) (D.nU (.inr c)) := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ hne
    rw [Set.disjoint_left]
    intro x hx hx'
    have hjj : j = j' := by
      by_contra h
      exact Set.disjoint_left.1 (D.hdisj j j' h) (D.O_subset j (hnode (j, s) x hx))
        (D.O_subset j' (hnode (j', s') x hx'))
    subst hjj
    have key : x ∈ D.nU (.inr (j, true)) → x ∈ D.nU (.inr (j, false)) → False := by
      rintro ⟨hO, hY, hy⟩ ⟨_, hX, hx⟩
      have hq := D.eq_nodePoint hO (normPoint_proj _) hX hY
      rcases (D.zx_zy j).2.2.2.1 x ((D.normPoint_eq_nodePoint_iff j x).1 hq) with h | h
      · exact hx h
      · exact hy h
    cases s <;> cases s'
    · exact hne rfl
    · exact key hx' hx
    · exact key hx hx'
    · exact hne rfl
  have hbs : ∀ a : Fin D.δ × Bool, ∀ x ∈ D.nU (.inr a), x ∈ specialSet F b →
      D.ncoord (.inr a) x = 0 := by
    rintro ⟨j, s⟩ x hx hs
    have hO := hnode (j, s) x hx
    rcases hs with hbr | ⟨k, hk⟩
    · obtain ⟨j', hj'⟩ := hbp x hbr
      have hq : normPoint F b x = D.nodePoint j' := by
        rcases hj' with h | h
        · rw [h, D.np_zx]
        · rw [h, D.np_zy]
      have hjj : j = j' := by
        by_contra h
        refine Set.disjoint_left.1 (D.hdisj j j' h) (D.O_subset j hO) (D.O_subset j' ?_)
        rw [hq]
        exact D.nodePoint_mem j'
      rw [← hjj] at hq
      cases s
      · show D.Y j (normPoint F b x) = 0
        rw [hq]; exact D.hY0 j
      · show D.X j (normPoint F b x) = 0
        rw [hq]; exact D.hX0 j
    · refine absurd (D.O_subset j hO) ?_
      rw [hmark k x hk.symm]
      exact D.hmark_node j k
  have hpnb : ∀ i, ∀ x ∈ D.nU (pi D i), x ∉ (F.obj b).val.curve.branchPoints :=
    fun i x hx => not_branch_of_smooth (D.product_point hx).2
  have hmarkchart : ∀ (k : Fin n) (x : (F.obj b).val.curve.N),
      (F.obj b).val.curve.ν x = (F.obj b).val.mark k →
      ∃ i0, ∀ i, x ∈ D.nU (pi D i) → i = i0 ∧ D.φ i (normPoint F b x) = 0 := by
    intro k x hx
    obtain ⟨i0, hc, hne⟩ := D.hmark k
    refine ⟨i0, fun i hi => ?_⟩
    have hi0 : i = i0 := by
      by_contra h
      have h4 := hi.1
      rw [hmark k x hx] at h4
      exact hne i h b D.hbV h4
    refine ⟨hi0, ?_⟩
    rw [hmark k x hx, ← hc b D.hbV, hi0]
    exact (D.psi_mem i0 (mem_ball_self one_pos)).2.2
  have hps : ∀ i, ∀ x ∈ D.nU (pi D i), x ∈ specialSet F b → D.ncoord (pi D i) x = 0 := by
    intro i x hx hs
    rcases hs with hbr | ⟨k, hk⟩
    · exact absurd hbr (hpnb i x hx)
    · obtain ⟨i0, h⟩ := hmarkchart k x hk.symm
      exact (h i hx).2
  have hsu : ∀ x ∈ specialSet F b, ∀ i j, x ∈ D.nU i → x ∈ D.nU j → i = j := by
    intro x hs i j hi hj
    rcases hs with hbr | ⟨k, hk⟩
    · rcases i with i | a
      · exact absurd hbr (hpnb i x hi)
      rcases j with j | c
      · exact absurd hbr (hpnb j x hj)
      by_contra h
      exact Set.disjoint_left.1 (hbd (fun e => h (congrArg _ e))) hi hj
    · have hnb : ∀ a : Fin D.δ × Bool, x ∉ D.nU (.inr a) := by
        intro a ha
        refine absurd (D.O_subset a.1 (hnode a x ha)) ?_
        rw [hmark k x hk.symm]
        exact D.hmark_node a.1 k
      rcases i with i | a
      swap
      · exact absurd hi (hnb a)
      rcases j with j | c
      swap
      · exact absurd hj (hnb c)
      obtain ⟨i0, h⟩ := hmarkchart k x hk.symm
      rw [(h i hi).1, (h j hj).1]
  refine ⟨
    { U := D.nU
      p := p
      coord := D.ncoord
      isOpen := D.isOpen_nU
      cover := ?_
      p_mem := fun i z hz => (h1 i z hz).1
      coord_mem := fun i x hx => (D.bij i).mapsTo hx
      coord_p := fun i z hz => (h1 i z hz).2
      p_coord := h2
      p_smooth := fun i => contMDiffOn_of_inverse (D.isOpen_nU i) isOpen_ball (D.smooth_ncoord i)
        (h1 i) (fun x hx => ⟨(D.bij i).mapsTo hx, h2 i x hx⟩)
      coord_smooth := D.smooth_ncoord
      product_real := hprod
      x_real := ?_
      y_real := ?_
      overlap := ?_
      overlap_mem := ?_
      overlap_x := ?_
      overlap_x_mem := ?_
      overlap_y := ?_
      overlap_y_mem := ?_
      branch_disjoint := hbd
      center_branch := ?_
      center_x := fun j => by rw [hcx]; exact (D.zx_zy j).2.1
      center_y := fun j => by rw [hcy]; exact (D.zx_zy j).2.2.1
      branch_points := ?_
      product_no_branch := hpnb
      branch_special := hbs
      product_special := hps
      special_unique := hsu }⟩
  · intro x
    have hr := D.r_lo
    rcases D.hcov (normPoint F b x) (normPoint_proj _) with ⟨i, z, hz, h⟩ | ⟨j, hO, -, -⟩
    · have hz1 : z ∈ ball (0 : ℂ) D.r := ball_subset_ball (by linarith) hz
      obtain ⟨hW, -, hφ⟩ := D.psi_mem i (D.ball_sub hz1)
      rw [h] at hW hφ
      exact ⟨.inl i, hW, by rw [hφ]; exact hz1⟩
    · by_cases hY : D.Y j (normPoint F b x) = 0
      · by_cases hxz : x = D.zy j
        · refine ⟨.inr (j, false), hO, ?_, fun h => (D.zx_zy j).1 (h.symm.trans hxz)⟩
          rw [hxz, D.np_zy]; exact D.hX0 j
        · exact ⟨.inr (j, true), hO, hY, hxz⟩
      · refine ⟨.inr (j, false), hO, (mul_eq_zero.1 (D.XY_zero j hO)).resolve_right hY,
          fun h => hY ?_⟩
        rw [h, D.np_zx]; exact D.hY0 j
  · intro j ζ hζ
    obtain ⟨hm, hc⟩ := h1 (xi D j) ζ hζ
    have h := D.x_point hm
    have hc' : D.X j (normPoint F b (p (xi D j) ζ)) = ζ := hc
    rw [hc'] at h
    exact h.symm
  · intro j ζ hζ
    obtain ⟨hm, hc⟩ := h1 (yi D j) ζ hζ
    have h := D.y_point hm
    have hc' : D.Y j (normPoint F b (p (yi D j) ζ)) = ζ := hc
    rw [hc'] at h
    exact h.symm
  · intro i j z hz
    obtain ⟨hW, hG, hψ, -⟩ := D.Ov_spec hz
    have hz1 : z ∈ ball (0 : ℂ) D.r := hz.1
    obtain ⟨hm, hc⟩ := h1 (pi D i) z hz1
    have hpt := hprod i z hz1
    refine (h3 (pi D j) _ ⟨by rw [hpt]; exact hW, ?_⟩ _ ?_).symm
    · rw [hpt]; exact hG
    · show D.φ j (normPoint F b (p (pi D i) z)) = D.G i j z
      rw [hpt]
      rfl
  · intro i j x hi hj
    have h := (D.product_point hi).1
    refine D.mem_Ov_iff.2 ⟨hi.2, ?_, ?_⟩
    · show D.ψ i (D.φ i (normPoint F b x)) b ∈ D.W j
      rw [h]; exact hj.1
    · show D.φ j (D.ψ i (D.φ i (normPoint F b x)) b) ∈ ball (0 : ℂ) D.r
      rw [h]; exact hj.2
  · intro i j z hz
    have hpt := hprod i z hz.1
    have hY : D.Y j (D.ψ i z b) = 0 := D.Yb_eq_zero hz
    obtain ⟨hm, hc⟩ := h1 (pi D i) z hz.1
    refine (h3 (xi D j) _ ⟨by rw [hpt]; exact hz.2.1, by rw [hpt]; exact hY, fun h => hz.2.2 ?_⟩ _
      ?_).symm
    · rw [← hpt, h, D.np_zy]; exact D.hX0 j
    · show D.X j (normPoint F b (p (pi D i) z)) = D.Xb i j z
      rw [hpt]
      rfl
  · intro i j x hi hj
    have h := (D.product_point hi).1
    refine ⟨hi.2, ?_, ?_⟩
    · show D.ψ i (D.φ i (normPoint F b x)) b ∈ D.O j
      rw [h]; exact hj.1
    · show D.X j (D.ψ i (D.φ i (normPoint F b x)) b) ≠ 0
      rw [h]
      intro h0
      have hq := D.eq_nodePoint hj.1 (normPoint_proj _) h0 hj.2.1
      exact hpnb i x hi ⟨if x = D.zx j then D.zy j else D.zx j, by
        split_ifs with hx
        · rw [hx]; exact (D.zx_zy j).1
        · exact hx, by
        rw [(D.normPoint_eq_nodePoint_iff j x).1 hq]
        split_ifs
        · exact (D.zx_zy j).2.2.1.symm
        · exact (D.zx_zy j).2.1.symm⟩
  · intro i j z hz
    have hpt := hprod i z hz.1
    have hX : D.X j (D.ψ i z b) = 0 := D.Xb_eq_zero hz
    obtain ⟨hm, hc⟩ := h1 (pi D i) z hz.1
    refine (h3 (yi D j) _ ⟨by rw [hpt]; exact hz.2.1, by rw [hpt]; exact hX, fun h => hz.2.2 ?_⟩ _
      ?_).symm
    · rw [← hpt, h, D.np_zx]; exact D.hY0 j
    · show D.Y j (normPoint F b (p (pi D i) z)) = D.Yb i j z
      rw [hpt]
      rfl
  · intro i j x hi hj
    have h := (D.product_point hi).1
    refine ⟨hi.2, ?_, ?_⟩
    · show D.ψ i (D.φ i (normPoint F b x)) b ∈ D.O j
      rw [h]; exact hj.1
    · show D.Y j (D.ψ i (D.φ i (normPoint F b x)) b) ≠ 0
      rw [h]
      intro h0
      have hq := D.eq_nodePoint hj.1 (normPoint_proj _) hj.2.1 h0
      exact hpnb i x hi ⟨if x = D.zx j then D.zy j else D.zx j, by
        split_ifs with hx
        · rw [hx]; exact (D.zx_zy j).1
        · exact hx, by
        rw [(D.normPoint_eq_nodePoint_iff j x).1 hq]
        split_ifs
        · exact (D.zx_zy j).2.2.1.symm
        · exact (D.zx_zy j).2.1.symm⟩
  · rintro ⟨j, s⟩
    cases s
    · show p (yi D j) 0 ∈ _
      rw [hcy]
      exact ⟨D.zx j, (D.zx_zy j).1.symm, by rw [(D.zx_zy j).2.2.1, (D.zx_zy j).2.1]⟩
    · show p (xi D j) 0 ∈ _
      rw [hcx]
      exact ⟨D.zy j, (D.zx_zy j).1, by rw [(D.zx_zy j).2.1, (D.zx_zy j).2.2.1]⟩
  · intro x hx
    obtain ⟨j, h | h⟩ := hbp x hx
    · exact ⟨(j, true), h.trans (hcx j).symm⟩
    · exact ⟨(j, false), h.trans (hcy j).symm⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

end
