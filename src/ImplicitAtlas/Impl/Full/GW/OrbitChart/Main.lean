import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.OrbitChart.Restrict
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart

/-!
# Existence of orbit charts (`XT3_GW_ATLAS_ORBIT_CHART`)

Pardon §9.2: for any holomorphic `ThickeningAtlas`, `(g, n, r)` in the marked stable range,
and `A : DM.StableMarked g (n + r)`, there exists a `ThickeningFamily g n r` with
`openPresentation (atlas.charts g (n + r) _)` whose base contains a point `m₀` with
`MarkedCurve.Iso A.val (F.obj m₀).val`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.OrbitChart.Main

variable {g n r : ℕ}

/-- Local pullback of any holomorphic `CurvePatch` `Q` onto `buildThickeningFamily P hP.1 b₀ D`. -/
private theorem localPullback_build (P : CurvePatch g (n + r)) (hP : VersalPatch P)
    (b₀ : P.B) (D : OrbitData P b₀) (Q : CurvePatch g (n + r)) (hQ : WT.HolomorphicPatch Q) :
    (buildThickeningFamily P hP.1 b₀ D).localPullback Q := by
  let F := buildThickeningFamily P hP.1 b₀ D
  let M : Opens P.B := restrictBase (P.toData hP.1) D.U D.isOpen_U
  let C : Opens P.T := restrictTotal (P.toData hP.1) D.U D.isOpen_U
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + r)) ∞ P.B := P.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + r)) ∞ P.T := P.geom.total
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + r)) ∞ Q.B := Q.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + r)) ∞ Q.T := Q.geom.total
  intro m b σ e
  obtain ⟨f, u, hmsrc, hfmb, husrc, hutgt, hfhol, hfsymmhol, huhol, husymmhol, hcent, hfib⟩ :=
    hP.2 (reindexPatch Q σ) (holomorphic_reindexPatch Q hQ σ) m.1 b e
  -- Projection compatibility of `u` on `u.source`.
  have hproj_u : ∀ z ∈ u.source, Q.F.proj (u z) = f (P.F.proj z) := by
    intro z hz
    have ha : P.F.proj z ∈ f.source := by rwa [husrc] at hz
    obtain ⟨i, hi⟩ := hfib (P.F.proj z) ha
    let x : (P.obj (P.F.proj z)).val.curve.C := (P.realise (P.F.proj z)).symm ⟨z, rfl⟩
    have hx : (P.realise (P.F.proj z) x).val = z :=
      congrArg Subtype.val ((P.realise (P.F.proj z)).apply_symm_apply ⟨z, rfl⟩)
    calc Q.F.proj (u z)
        = Q.F.proj (u (P.realise (P.F.proj z) x).val) := by rw [hx]
      _ = Q.F.proj ((reindexPatch Q σ).realise (f (P.F.proj z)) (i.hom x)).val := by rw [hi x]
      _ = f (P.F.proj z) := (Q.realise (f (P.F.proj z)) (i.hom x)).property
  have hproj_usymm : ∀ w ∈ u.target, P.F.proj (u.symm w) = f.symm (Q.F.proj w) := by
    intro w hw
    have huz : u.symm w ∈ u.source := u.map_target hw
    have h1 : Q.F.proj w = f (P.F.proj (u.symm w)) := by
      rw [← hproj_u (u.symm w) huz, u.right_inv hw]
    have hmem : P.F.proj (u.symm w) ∈ f.source := by rwa [husrc] at huz
    rw [h1, f.left_inv hmem]
  -- Restricted base partial homeomorphism `f' : PartialHomeomorph F.M Q.B`.
  let srcB : Set M := {a : M | a.1 ∈ f.source}
  let tgtB : Set Q.B := f.target ∩ f.symm ⁻¹' D.U
  have hsrcB : IsOpen srcB := f.open_source.preimage continuous_subtype_val
  have htgtB : IsOpen tgtB := f.continuousOn_symm.isOpen_inter_preimage f.open_target D.isOpen_U
  let f' : PartialHomeomorph M Q.B :=
    { toFun := fun a => f a.1
      invFun := fun y => if hy : f.symm y ∈ D.U then ⟨f.symm y, hy⟩ else m
      source := srcB
      target := tgtB
      map_source' := fun a ha => ⟨f.map_source ha, by rw [Set.mem_preimage, f.left_inv ha]; exact a.2⟩
      map_target' := fun y hy => by
        show (if h : f.symm y ∈ D.U then (⟨f.symm y, h⟩ : M) else m).1 ∈ f.source
        rw [dif_pos (show f.symm y ∈ D.U from hy.2)]
        exact f.map_target hy.1
      left_inv' := fun a ha => by
        apply Subtype.ext
        show (if h : f.symm (f a.1) ∈ D.U then (⟨f.symm (f a.1), h⟩ : M) else m).1 = a.1
        have hmem : f.symm (f a.1) ∈ D.U := by rw [f.left_inv ha]; exact a.2
        rw [dif_pos hmem]
        exact f.left_inv ha
      right_inv' := fun y hy => by
        show f (if h : f.symm y ∈ D.U then (⟨f.symm y, h⟩ : M) else m).1 = y
        rw [dif_pos (show f.symm y ∈ D.U from hy.2)]
        exact f.right_inv hy.1
      open_source := hsrcB
      open_target := htgtB
      continuousOn_toFun := f.continuousOn.comp continuous_subtype_val.continuousOn (fun _ ha => ha)
      continuousOn_invFun := by
        have hval : ContinuousOn
            (fun y : Q.B => (if h : f.symm y ∈ D.U then (⟨f.symm y, h⟩ : M) else m).1) tgtB :=
          (f.continuousOn_symm.mono Set.inter_subset_left).congr fun y hy => by
            show (if h : f.symm y ∈ D.U then (⟨f.symm y, h⟩ : M) else m).1 = f.symm y
            rw [dif_pos (show f.symm y ∈ D.U from hy.2)]
        exact continuousOn_iff_continuous_restrict.mpr
          (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp hval)) }
  -- Pick a fallback point in `C` over `m`.
  obtain ⟨z0_norm⟩ := (P.geom.norm m.1).surface.nonempty
  let c0 : C :=
    ⟨((P.geom.norm m.1).ν z0_norm).val, by
      show P.F.proj ((P.geom.norm m.1).ν z0_norm).val ∈ D.U
      rw [((P.geom.norm m.1).ν z0_norm).property]
      exact m.2⟩
  -- Restricted total-space partial homeomorphism `u' : PartialHomeomorph F.C Q.T`.
  let srcC : Set C := F.F.proj ⁻¹' srcB
  let tgtC : Set Q.T := Q.F.proj ⁻¹' tgtB
  have hsrcC_eq : ∀ z : C, z ∈ srcC ↔ z.1 ∈ u.source := fun z => by
    simp only [srcC, srcB, Set.mem_preimage, Set.mem_setOf_eq, husrc]; rfl
  have htgtC_eq : ∀ w : Q.T, w ∈ tgtC ↔ w ∈ u.target ∧ u.symm w ∈ P.F.proj ⁻¹' D.U := by
    intro w
    constructor
    · intro hw
      have hwt : w ∈ u.target := by rw [hutgt]; exact hw.1
      refine ⟨hwt, ?_⟩
      show P.F.proj (u.symm w) ∈ D.U
      rw [hproj_usymm w hwt]
      exact hw.2
    · rintro ⟨hwt, hwu⟩
      have hft : Q.F.proj w ∈ f.target := by rwa [hutgt] at hwt
      refine ⟨hft, ?_⟩
      show f.symm (Q.F.proj w) ∈ D.U
      rw [← hproj_usymm w hwt]
      exact hwu
  let u' : PartialHomeomorph C Q.T :=
    { toFun := fun z => u z.1
      invFun := fun w => if hw : u.symm w ∈ P.F.proj ⁻¹' D.U then ⟨u.symm w, hw⟩ else c0
      source := srcC
      target := tgtC
      map_source' := fun z hz => by
        have hzu : z.1 ∈ u.source := (hsrcC_eq z).mp hz
        refine (htgtC_eq (u z.1)).mpr ⟨u.map_source hzu, ?_⟩
        rw [u.left_inv hzu]
        exact z.2
      map_target' := fun w hw => by
        obtain ⟨hwt, hwu⟩ := (htgtC_eq w).mp hw
        refine (hsrcC_eq _).mpr ?_
        show (if h : u.symm w ∈ P.F.proj ⁻¹' D.U then (⟨u.symm w, h⟩ : C) else c0).1 ∈ u.source
        rw [dif_pos hwu]
        exact u.map_target hwt
      left_inv' := fun z hz => by
        have hzu : z.1 ∈ u.source := (hsrcC_eq z).mp hz
        apply Subtype.ext
        show (if h : u.symm (u z.1) ∈ P.F.proj ⁻¹' D.U then (⟨u.symm (u z.1), h⟩ : C) else c0).1 = z.1
        have hmem : u.symm (u z.1) ∈ P.F.proj ⁻¹' D.U := by rw [u.left_inv hzu]; exact z.2
        rw [dif_pos hmem]
        exact u.left_inv hzu
      right_inv' := fun w hw => by
        obtain ⟨hwt, hwu⟩ := (htgtC_eq w).mp hw
        show u (if h : u.symm w ∈ P.F.proj ⁻¹' D.U then (⟨u.symm w, h⟩ : C) else c0).1 = w
        rw [dif_pos hwu]
        exact u.right_inv hwt
      open_source := hsrcB.preimage F.F.proj_continuous
      open_target := htgtB.preimage Q.F.proj_continuous
      continuousOn_toFun := u.continuousOn.comp continuous_subtype_val.continuousOn
        (fun z hz => (hsrcC_eq z).mp hz)
      continuousOn_invFun := by
        have hval : ContinuousOn
            (fun w : Q.T =>
              (if h : u.symm w ∈ P.F.proj ⁻¹' D.U then (⟨u.symm w, h⟩ : C) else c0).1) tgtC :=
          (u.continuousOn_symm.mono fun w hw => ((htgtC_eq w).mp hw).1).congr fun w hw => by
            have hwu := ((htgtC_eq w).mp hw).2
            show (if h : u.symm w ∈ P.F.proj ⁻¹' D.U then (⟨u.symm w, h⟩ : C) else c0).1 = u.symm w
            rw [dif_pos hwu]
        exact continuousOn_iff_continuous_restrict.mpr
          (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp hval)) }
  refine ⟨f', u', hmsrc, hfmb, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContMDiffOn f'
    have hfR := contMDiffOn_real_of_hol hfhol
    exact hfR.comp (contMDiff_subtype_val (n := ∞)).contMDiffOn (fun _ ha => ha)
  · -- ContMDiffOn f'.symm
    have hfsR := contMDiffOn_real_of_hol hfsymmhol
    intro y hy
    rw [contMDiffWithinAt_opens_iff M f'.symm tgtB y]
    refine (hfsR y hy.1).mono Set.inter_subset_left |>.congr (fun y' hy' => ?_) ?_
    · change (if h : f.symm y' ∈ D.U then (⟨f.symm y', h⟩ : M) else m).1 = f.symm y'
      rw [dif_pos (show f.symm y' ∈ D.U from hy'.2)]
    · change (if h : f.symm y ∈ D.U then (⟨f.symm y, h⟩ : M) else m).1 = f.symm y
      rw [dif_pos (show f.symm y ∈ D.U from hy.2)]
  · -- ContMDiffOn u'
    have huR := contMDiffOn_real_of_hol huhol
    exact huR.comp (contMDiff_subtype_val (n := ∞)).contMDiffOn (fun z hz => (hsrcC_eq z).mp hz)
  · -- ContMDiffOn u'.symm
    have husR := contMDiffOn_real_of_hol husymmhol
    intro w hw
    rw [contMDiffWithinAt_opens_iff C u'.symm tgtC w]
    refine (husR w ((htgtC_eq w).mp hw).1).mono (fun w' hw' => ((htgtC_eq w').mp hw').1) |>.congr
      (fun w' hw' => ?_) ?_
    · change (if h : u.symm w' ∈ P.F.proj ⁻¹' D.U then (⟨u.symm w', h⟩ : C) else c0).1 = u.symm w'
      rw [dif_pos ((htgtC_eq w').mp hw').2]
    · change (if h : u.symm w ∈ P.F.proj ⁻¹' D.U then (⟨u.symm w, h⟩ : C) else c0).1 = u.symm w
      rw [dif_pos ((htgtC_eq w).mp hw).2]
  · -- Central fibre
    intro x
    exact hcent x
  · -- Fibre isomorphisms on `f'.source`
    intro a ha
    obtain ⟨i, hi⟩ := hfib a.1 ha
    exact ⟨σ, i, hi⟩

/-- `openPresentation` follows from `localPullback` for every chart in a holomorphic atlas. -/
private theorem openPresentation_of_localPullback (F : ThickeningFamily g n r)
    (atlas : StableClasses g (n + r) → CurvePatch g (n + r))
    (hloc : ∀ y, F.localPullback (atlas y)) :
    F.openPresentation atlas := by
  intro y
  refine ⟨hloc y, fun U hU => ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro b₀ hb₀
  rcases hb₀ with ⟨m, hmU, hm_eq⟩
  obtain ⟨σ, ⟨e⟩⟩ := (GW.auxiliaryClass_eq_iff (F.obj m) ((atlas y).obj b₀)).mp hm_eq
  obtain ⟨f, u, hmsrc, hfmb, -, -, -, -, -, -, -, hfib⟩ := hloc y m b₀ σ e
  let W : Set (atlas y).B := f.target ∩ f.symm ⁻¹' U
  have hW_open : IsOpen W := f.continuousOn_symm.isOpen_inter_preimage f.open_target hU
  have hb₀W : b₀ ∈ W := by
    refine ⟨hfmb ▸ f.map_source hmsrc, ?_⟩
    rw [Set.mem_preimage, ← hfmb, f.left_inv hmsrc]
    exact hmU
  refine Filter.mem_of_superset (hW_open.mem_nhds hb₀W) ?_
  intro b hb
  have ha_src : f.symm b ∈ f.source := f.map_target hb.1
  obtain ⟨τ, i, -⟩ := hfib (f.symm b) ha_src
  refine ⟨f.symm b, hb.2, ?_⟩
  simpa [f.right_inv hb.1] using
    (GW.auxiliaryClass_eq_iff (F.obj (f.symm b)) ((atlas y).obj (f (f.symm b)))).mpr ⟨τ, ⟨i⟩⟩

/-- Pardon §9.2: Existence of a thickening family (orbit chart) around any stable marked curve
`A : DM.StableMarked g (n + r)` with `openPresentation` relative to any holomorphic atlas. -/
theorem proved :
    ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (g n r : ℕ) (hr : markedRange g n r) (A : DM.StableMarked g (n + r)),
        ∃ (F : ThickeningFamily g n r)
          (_ : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr)))
          (m₀ : F.M), Nonempty (MarkedCurve.Iso A.val (F.obj m₀).val) := by
  intro atlas hatlas g n r hr A
  have hg : stableRange g (n + r) := markedRange_iff.mp hr
  obtain ⟨P, hP, b₀, -, hIso⟩ := KSChart.exists_chart g (n + r) hg A
  obtain ⟨D⟩ := exists_orbitData hg P hP b₀
  let F := buildThickeningFamily P hP.1 b₀ D
  have hopen : F.openPresentation (atlas.charts g (n + r) hg) :=
    openPresentation_of_localPullback F (atlas.charts g (n + r) hg)
      (fun y => localPullback_build P hP b₀ D (atlas.charts g (n + r) hg y)
        (hatlas g (n + r) hg y))
  let m₀ : F.M := ⟨b₀, D.mem_U⟩
  exact ⟨F, hopen, m₀, hIso.elim fun e => ⟨e.symm⟩⟩

end ImplicitAtlas.Impl.Full.GW.OrbitChart.Main
