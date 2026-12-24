import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# Restriction of a family of stable curves to an open subset of the base

The base is replaced by an open set `U`, the total space by `proj⁻¹ U`.  All the differential
data of the family is local, so it restricts along the two open embeddings: charts, the smooth
locus, node charts, fibre normalizations and the vertical complex structure.  The derivative of
the inclusion of an open submanifold is the identity, hence Kodaira–Spencer injectivity at a
point of `U` is inherited.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set TopologicalSpace Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.Deformation

/-! ## Open submanifolds -/

section OpenSubmanifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞}

/-- Smoothness into an open submanifold is smoothness into the ambient manifold. -/
theorem contMDiffWithinAt_opens_iff (U : Opens M) (f : N → U) (s : Set N) (x : N) :
    ContMDiffWithinAt I' I n f s x ↔ ContMDiffWithinAt I' I n (fun y => (f y : M)) s x := by
  rw [contMDiffWithinAt_iff, contMDiffWithinAt_iff]
  refine and_congr ?_ Iff.rfl
  exact Topology.IsInducing.subtypeVal.continuousWithinAt_iff

theorem hasMFDerivAt_opens_val (U : Opens M) (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id 𝕜 E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : writtenInExtChartAt I I x (Subtype.val : U → M)
      =ᶠ[𝓝[range I] (extChartAt I x x)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    exact (extChartAt I x).right_inv hz
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (mem_range_self _))

theorem mfderiv_opens_val (U : Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_opens_val U x).mfderiv

/-- The derivative does not see the restriction of the domain to an open set. -/
theorem mfderiv_opens_dom (U : Opens M) (f : M → N) (x : U) (hf : MDifferentiableAt I I' f x) :
    mfderiv I I' (fun y : U => f y) x = mfderiv I I' f (x : M) := by
  have h := mfderiv_comp x hf (hasMFDerivAt_opens_val (I := I) U x).mdifferentiableAt
  rw [mfderiv_opens_val] at h
  exact h.trans (ContinuousLinearMap.comp_id _)

/-- The derivative does not see the restriction of the codomain to an open set. -/
theorem mfderiv_opens_cod (U : Opens M) (g : N → U) (y : N) (hg : MDifferentiableAt I' I g y) :
    mfderiv I' I (fun z => (g z : M)) y = mfderiv I' I g y := by
  have h := mfderiv_comp y (hasMFDerivAt_opens_val (I := I) U (g y)).mdifferentiableAt hg
  rw [mfderiv_opens_val] at h
  exact h.trans (ContinuousLinearMap.id_comp _)

theorem tangentMap_opens_val (U : Opens M) (p : TangentBundle I U) :
    tangentMap I I (Subtype.val : U → M) p = ⟨(p.proj : M), p.snd⟩ := by
  unfold tangentMap
  rw [mfderiv_opens_val]
  rfl

end OpenSubmanifold

/-! ## The restricted family -/

section Restriction

variable {g n : ℕ} (P : CurveFamilyData g n) (U : Set P.B) (hU : IsOpen U)

/-- The restricted base. -/
def restrictBase : Opens P.B := ⟨U, hU⟩

/-- The restricted total space. -/
def restrictTotal : Opens P.T := ⟨P.F.proj ⁻¹' U, hU.preimage P.F.proj_continuous⟩

/-- The restricted marked projection. -/
def restrictFamily : NodalCurveFamily (restrictBase P U hU) (restrictTotal P U hU) n where
  proj z := ⟨P.F.proj z.1, z.2⟩
  mark i s := ⟨P.F.mark i s.1, show P.F.proj (P.F.mark i s.1) ∈ U by
    rw [P.F.mark_section]; exact s.2⟩
  mark_section i s := Subtype.ext (P.F.mark_section i s.1)
  distinct s i j h := P.F.distinct s.1 (congrArg Subtype.val h)
  proj_continuous := (P.F.proj_continuous.comp continuous_subtype_val).subtype_mk _
  mark_continuous i := ((P.F.mark_continuous i).comp continuous_subtype_val).subtype_mk _

local notation "IM" => 𝓘(ℝ, BaseModel g n)
local notation "IC" => 𝓘(ℝ, TotalModel g n)
local notation "F'" => restrictFamily P U hU
local notation "Vo" => restrictBase P U hU
local notation "Wo" => restrictTotal P U hU

theorem restrict_projection : ContMDiff IC IM ∞ (restrictFamily P U hU).proj := by
  haveI := P.geom.base
  haveI := P.geom.total
  exact fun z => (contMDiffWithinAt_opens_iff Vo (F').proj univ z).2
    ((P.geom.projection.comp contMDiff_subtype_val) z)

theorem restrict_mfderiv_proj (z : Wo) :
    mfderiv IC IM (restrictFamily P U hU).proj z = mfderiv IC IM P.F.proj (z : P.T) := by
  haveI := P.geom.base
  haveI := P.geom.total
  have h1 := mfderiv_opens_cod (I := IM) (I' := IC) Vo (F').proj z
    ((restrict_projection P U hU z).mdifferentiableAt (by exact_mod_cast le_top))
  have h2 := mfderiv_opens_dom (I := IC) (I' := IM) Wo P.F.proj z
    ((P.geom.projection z.1).mdifferentiableAt (by exact_mod_cast le_top))
  exact h1.symm.trans h2

theorem restrict_smoothLocus (z : Wo) :
    z ∈ (restrictFamily P U hU).smoothLocus IM IC ↔ (z : P.T) ∈ P.F.smoothLocus IM IC := by
  show Function.Surjective (mfderiv IC IM (F').proj z) ↔
    Function.Surjective (mfderiv IC IM P.F.proj (z : P.T))
  rw [restrict_mfderiv_proj P U hU z]
  exact Iff.rfl

theorem restrict_vertical (z : Wo) :
    (restrictFamily P U hU).vertical IM IC z = P.F.vertical IM IC (z : P.T) := by
  unfold NodalCurveFamily.vertical
  rw [restrict_mfderiv_proj P U hU z]

theorem restrict_nodes (c : Wo) (hc : c ∉ (restrictFamily P U hU).smoothLocus IM IC) :
    (restrictFamily P U hU).HasNodeChart IM IC c := by
  haveI := P.geom.base
  haveI := P.geom.total
  obtain ⟨m, a, b, hca, ha0, hmaps, ha, has, hb, hbs, heq⟩ :=
    P.geom.nodes c.1 (fun h => hc ((restrict_smoothLocus P U hU c).2 h))
  let eT := (restrictTotal P U hU).partialHomeomorphSubtypeCoe ⟨c⟩
  let eB := (restrictBase P U hU).partialHomeomorphSubtypeCoe ⟨(F').proj c⟩
  refine ⟨m, eT.trans a, eB.trans b, ⟨mem_univ _, hca⟩, ha0, fun y hy => ⟨mem_univ _, hmaps hy.2⟩,
    ?_, ?_, ?_, ?_, fun y hy => heq y.1 hy.2⟩
  · exact ha.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy.2
  · intro w hw
    exact (contMDiffWithinAt_opens_iff Wo _ _ w).2
      (((has.mono inter_subset_left) w hw).congr (fun w' hw' => eT.right_inv hw'.2)
        (eT.right_inv hw.2))
  · exact hb.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy.2
  · intro w hw
    exact (contMDiffWithinAt_opens_iff Vo _ _ w).2
      (((hbs.mono inter_subset_left) w hw).congr (fun w' hw' => eB.right_inv hw'.2)
        (eB.right_inv hw.2))

theorem restrict_nu_mem (s : Vo) (z : (P.geom.norm s.1).surface.carrier) :
    ((P.geom.norm s.1).ν z).1 ∈ restrictTotal P U hU := by
  show P.F.proj ((P.geom.norm s.1).ν z).1 ∈ U
  have h : P.F.proj ((P.geom.norm s.1).ν z).1 = s.1 := ((P.geom.norm s.1).ν z).2
  rw [h]
  exact s.2

/-- The normalization of a fibre of the restricted family. -/
def restrictNu (s : Vo) (z : (P.geom.norm s.1).surface.carrier) : (restrictFamily P U hU).fibre s :=
  ⟨⟨((P.geom.norm s.1).ν z).1, restrict_nu_mem P U hU s z⟩,
    Subtype.ext ((P.geom.norm s.1).ν z).2⟩

theorem restrictNu_smooth (s : Vo) :
    ContMDiff 𝓘(ℝ, ℂ) IC ∞ (fun z => (restrictNu P U hU s z).1) := by
  haveI := P.geom.total
  exact fun z => (contMDiffWithinAt_opens_iff Wo _ univ z).2 ((P.geom.norm s.1).smooth z)

theorem restrict_mfderiv_nu (s : Vo) (z : (P.geom.norm s.1).surface.carrier) :
    mfderiv 𝓘(ℝ, ℂ) IC (fun q => (restrictNu P U hU s q).1) z
      = mfderiv 𝓘(ℝ, ℂ) IC (fun q => ((P.geom.norm s.1).ν q).1) z := by
  haveI := P.geom.total
  exact (mfderiv_opens_cod (I := IC) (I' := 𝓘(ℝ, ℂ)) Wo (fun q => (restrictNu P U hU s q).1) z
    ((restrictNu_smooth P U hU s z).mdifferentiableAt (by exact_mod_cast le_top))).symm

/-- The fibre normalization of the restricted family. -/
def restrictNorm (s : Vo) : FibreNormalization (restrictFamily P U hU) IM IC s where
  surface := (P.geom.norm s.1).surface
  ν := restrictNu P U hU s
  continuous := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp (P.geom.norm s.1).continuous) _) _
  onto p := by
    have hp : (F').proj p.1 = s := p.2
    obtain ⟨z, hz⟩ := (P.geom.norm s.1).onto ⟨p.1.1, congrArg Subtype.val hp⟩
    have e := congrArg Subtype.val hz
    exact ⟨z, Subtype.ext (Subtype.ext e)⟩
  unique_lift z w h1 h2 := by
    have := (P.geom.norm s.1).unique_lift z w ((restrict_smoothLocus P U hU _).1 h1)
      (Subtype.ext (congrArg (fun q => q.1.1) h2))
    exact this
  two_lifts p hp := by
    have hp' : (F').proj p.1 = s := p.2
    let q : P.F.fibre s.1 := ⟨p.1.1, congrArg Subtype.val hp'⟩
    have hq : q.1 ∉ P.F.smoothLocus IM IC := fun h => hp ((restrict_smoothLocus P U hU p.1).2 h)
    obtain ⟨z, w, hzw, h⟩ := (P.geom.norm s.1).two_lifts q hq
    refine ⟨z, w, hzw, fun r => ?_⟩
    rw [← h r]
    constructor
    · intro e
      exact Subtype.ext (congrArg (fun t => t.1.1) e)
    · intro e
      have e' := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext e')
  smooth := restrictNu_smooth P U hU s
  vertical z v := by
    rw [restrict_vertical, restrict_mfderiv_nu]
    exact (P.geom.norm s.1).vertical z v
  immersion z := by
    rw [restrict_mfderiv_nu]
    exact (P.geom.norm s.1).immersion z
  spans z hz v hv := by
    rw [restrict_vertical] at hv
    obtain ⟨w, hw⟩ := (P.geom.norm s.1).spans z ((restrict_smoothLocus P U hU _).1 hz) v hv
    refine ⟨w, ?_⟩
    rw [restrict_mfderiv_nu]
    exact hw

/-- The vertical spaces of the restricted family are those of the original one. -/
def restrictVerticalEquiv (c : Wo) :
    (restrictFamily P U hU).vertical IM IC c ≃ₗ[ℝ] P.F.vertical IM IC (c : P.T) :=
  LinearEquiv.ofEq _ _ (restrict_vertical P U hU c)

/-- The vertical complex structure of the restricted family. -/
def restrictJ (c : Wo) (h : c ∈ (restrictFamily P U hU).smoothLocus IM IC) :
    (restrictFamily P U hU).vertical IM IC c →ₗ[ℝ] (restrictFamily P U hU).vertical IM IC c :=
  (restrictVerticalEquiv P U hU c).symm.toLinearMap ∘ₗ
    P.geom.j c.1 ((restrict_smoothLocus P U hU c).1 h) ∘ₗ
    (restrictVerticalEquiv P U hU c).toLinearMap

theorem restrict_smooth_j :
    letI : IsManifold IC ∞ (restrictTotal P U hU) := by haveI := P.geom.total; infer_instance
    (restrictFamily P U hU).SmoothVerticalComplex IM IC (restrictJ P U hU) := by
  haveI := P.geom.total
  obtain ⟨gv, hg, hgv⟩ := P.geom.smooth_j
  refine ⟨fun p => ⟨p.proj, (gv ⟨(p.proj : P.T), p.snd⟩).snd⟩, ?_, ?_⟩
  swap
  · intro c h v
    have e := hgv c.1 ((restrict_smoothLocus P U hU c).1 h) (restrictVerticalEquiv P U hU c v)
    show (⟨c, (gv ⟨(c : P.T), (restrictVerticalEquiv P U hU c v).1⟩).snd⟩ :
      TangentBundle IC Wo) = _
    rw [e]
    rfl
  intro p0 hp0
  classical
  let r : P.T → Wo := fun y => if h : y ∈ restrictTotal P U hU then ⟨y, h⟩ else p0.proj
  have hr : ∀ y ∈ (restrictTotal P U hU : Set P.T), (r y : P.T) = y := by
    intro y hy
    have h' : y ∈ restrictTotal P U hU := hy
    simp only [r, dif_pos h']
  have hrs : ContMDiffOn IC IC ∞ r (restrictTotal P U hU : Set P.T) := fun y hy =>
    (contMDiffWithinAt_opens_iff Wo r _ y).2
      (contMDiffWithinAt_id.congr (fun y' hy' => hr y' hy') (hr y hy))
  have hdr : ∀ y ∈ (restrictTotal P U hU : Set P.T),
      mfderiv IC IC r y = ContinuousLinearMap.id ℝ (TotalModel g n) := by
    intro y hy
    have hd : MDifferentiableAt IC IC r y :=
      ((hrs y hy).contMDiffAt ((restrictTotal P U hU).2.mem_nhds hy)).mdifferentiableAt
        (by exact_mod_cast le_top)
    have h1 := mfderiv_opens_cod (I := IC) (I' := IC) Wo r y hd
    have h2 : (fun z => (r z : P.T)) =ᶠ[𝓝 y] id := by
      filter_upwards [(restrictTotal P U hU).2.mem_nhds hy] with z hz
      exact hr z hz
    exact h1.symm.trans (h2.mfderiv_eq.trans mfderiv_id)
  have htr : ContMDiffOn (IC).tangent (IC).tangent ∞
      (tangentMapWithin IC IC r (restrictTotal P U hU : Set P.T))
      (Bundle.TotalSpace.proj ⁻¹' (restrictTotal P U hU : Set P.T)) :=
    hrs.contMDiffOn_tangentMapWithin (m := ∞) (by exact_mod_cast le_top)
      (restrictTotal P U hU).2.uniqueMDiffOn
  have htv : ContMDiff (IC).tangent (IC).tangent ∞
      (tangentMap IC IC (Subtype.val : Wo → P.T)) :=
    (contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap (m := ∞) (by exact_mod_cast le_top)
  have hmaps : ∀ p : TangentBundle IC Wo,
      (p.proj ∈ (restrictFamily P U hU).smoothLocus IM IC ∧
        p.snd ∈ (restrictFamily P U hU).vertical IM IC p.proj) →
      (p.proj : P.T) ∈ P.F.smoothLocus IM IC ∧ p.snd ∈ P.F.vertical IM IC (p.proj : P.T) := by
    intro p hp
    refine ⟨(restrict_smoothLocus P U hU _).1 hp.1, ?_⟩
    have h := hp.2
    rw [restrict_vertical] at h
    exact h
  have h1 := hg.comp (htv.contMDiffOn (s := {p : TangentBundle IC Wo |
      p.proj ∈ (restrictFamily P U hU).smoothLocus IM IC ∧
        p.snd ∈ (restrictFamily P U hU).vertical IM IC p.proj})) (fun p hp => by
    rw [mem_preimage, tangentMap_opens_val]
    exact hmaps p hp)
  have h2 := htr.comp h1 (fun p hp => by
    have hv := hmaps p hp
    have e := hgv (p.proj : P.T) hv.1 ⟨p.snd, hv.2⟩
    rw [mem_preimage, mem_preimage, Function.comp_apply, tangentMap_opens_val, e]
    exact p.proj.2)
  have key : ∀ p : TangentBundle IC Wo,
      (p.proj ∈ (restrictFamily P U hU).smoothLocus IM IC ∧
        p.snd ∈ (restrictFamily P U hU).vertical IM IC p.proj) →
      (⟨p.proj, (gv ⟨(p.proj : P.T), p.snd⟩).snd⟩ : TangentBundle IC Wo)
        = tangentMapWithin IC IC r (restrictTotal P U hU : Set P.T)
            (gv (tangentMap IC IC (Subtype.val : Wo → P.T) p)) := by
    intro p hp
    have hv := hmaps p hp
    have e := hgv (p.proj : P.T) hv.1 ⟨p.snd, hv.2⟩
    have hbase : r (p.proj : P.T) = p.proj := Subtype.ext (hr _ p.proj.2)
    rw [tangentMap_opens_val, e]
    have hw : mfderivWithin IC IC r (restrictTotal P U hU : Set P.T) (p.proj : P.T)
        = ContinuousLinearMap.id ℝ (TotalModel g n) :=
      (mfderivWithin_of_isOpen (restrictTotal P U hU).2 p.proj.2).trans (hdr _ p.proj.2)
    unfold tangentMapWithin
    rw [hw]
    have move : ∀ (y : Wo) (w : TotalModel g n), y = p.proj →
        (⟨p.proj, w⟩ : TangentBundle IC Wo) = ⟨y, w⟩ := fun y w h => by subst h; rfl
    exact move _ _ hbase
  exact (h2 p0 hp0).congr (fun p hp => key p hp) (key p0 hp0)

/-- The differential geometry of the restricted family. -/
def restrictGeometry : NodalGeometry (restrictFamily P U hU) IM IC where
  base := by haveI := P.geom.base; infer_instance
  total := by haveI := P.geom.total; infer_instance
  base_finite := P.geom.base_finite
  total_finite := P.geom.total_finite
  base_hausdorff := by haveI := P.geom.base_hausdorff; infer_instance
  total_hausdorff := by haveI := P.geom.total_hausdorff; infer_instance
  projection := restrict_projection P U hU
  sections i := by
    haveI := P.geom.base
    haveI := P.geom.total
    exact fun s => (contMDiffWithinAt_opens_iff Wo ((F').mark i) univ s).2
      (((P.geom.sections i).comp contMDiff_subtype_val) s)
  marked_smooth i s := (restrict_smoothLocus P U hU _).2 (P.geom.marked_smooth i s.1)
  open_smooth := by
    have h : (restrictFamily P U hU).smoothLocus IM IC
        = (fun z : Wo => (z : P.T)) ⁻¹' P.F.smoothLocus IM IC :=
      Set.ext fun z => restrict_smoothLocus P U hU z
    rw [h]
    exact P.geom.open_smooth.preimage continuous_subtype_val
  nodes := restrict_nodes P U hU
  norm := restrictNorm P U hU
  j := restrictJ P U hU
  sq c h v := by
    apply Subtype.ext
    have e := congrArg Subtype.val
      (P.geom.sq c.1 ((restrict_smoothLocus P U hU c).1 h) (restrictVerticalEquiv P U hU c v))
    exact e
  smooth_j := restrict_smooth_j P U hU
  compatible s z h v := by
    apply Subtype.ext
    have h' : ((P.geom.norm s.1).ν z).1 ∈ P.F.smoothLocus IM IC :=
      (restrict_smoothLocus P U hU _).1 h
    have e := congrArg Subtype.val (P.geom.compatible s.1 z h' v)
    have hd : restrictVerticalEquiv P U hU _ ((restrictNorm P U hU s).dν z v)
        = (P.geom.norm s.1).dν z v := by
      apply Subtype.ext
      show mfderiv 𝓘(ℝ, ℂ) IC (fun q => (restrictNu P U hU s q).1) z v
        = mfderiv 𝓘(ℝ, ℂ) IC (fun q => ((P.geom.norm s.1).ν q).1) z v
      rw [restrict_mfderiv_nu]
      rfl
    refine (congrArg (fun w => (P.geom.j _ h' w).1) hd).trans (e.trans ?_)
    show mfderiv 𝓘(ℝ, ℂ) IC (fun q => ((P.geom.norm s.1).ν q).1) z
        ((P.geom.norm s.1).surface.j z v)
      = mfderiv 𝓘(ℝ, ℂ) IC (fun q => (restrictNu P U hU s q).1) z
        ((P.geom.norm s.1).surface.j z v)
    rw [restrict_mfderiv_nu]
    rfl

/-- A fibre of the restricted family is the corresponding fibre of the original family. -/
def restrictFibreHomeo (s : Vo) : P.F.fibre s.1 ≃ₜ (restrictFamily P U hU).fibre s where
  toFun q := ⟨⟨q.1, show P.F.proj q.1 ∈ U by
    have h : P.F.proj q.1 = s.1 := q.2
    rw [h]; exact s.2⟩, Subtype.ext q.2⟩
  invFun p := ⟨p.1.1, congrArg Subtype.val (show (F').proj p.1 = s from p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _

/-- The restriction of a family of stable curves to an open subset of its base. -/
def restrictData : CurveFamilyData g n where
  B := restrictBase P U hU
  T := restrictTotal P U hU
  F := restrictFamily P U hU
  geom := restrictGeometry P U hU
  hol := fun z => (contMDiffWithinAt_opens_iff Vo (F').proj univ z).2
    ((P.hol.comp contMDiff_subtype_val) z)
  proper K hK := by
    rw [Subtype.isCompact_iff]
    have h : (Subtype.val : Wo → P.T) '' ((restrictFamily P U hU).proj ⁻¹' K)
        = P.F.proj ⁻¹' ((Subtype.val : Vo → P.B) '' K) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(F').proj z, hz, rfl⟩
      · rintro ⟨s, hs, h⟩
        have hy : y ∈ restrictTotal P U hU := by
          show P.F.proj y ∈ U
          rw [← h]; exact s.2
        refine ⟨⟨y, hy⟩, ?_, rfl⟩
        have e : (restrictFamily P U hU).proj ⟨y, hy⟩ = s := Subtype.ext h.symm
        rw [mem_preimage, e]
        exact hs
    rw [h]
    exact P.proper _ (hK.image continuous_subtype_val)
  sections i := fun s => (contMDiffWithinAt_opens_iff Wo ((F').mark i) univ s).2
    (((P.sections i).comp contMDiff_subtype_val) s)
  obj s := P.obj s.1
  realise s := (P.realise s.1).trans (restrictFibreHomeo P U hU s)
  mark s i := Subtype.ext (P.mark s.1 i)
  norm s := P.norm s.1
  descent s z := by
    have e := congrArg Subtype.val (P.descent s.1 z)
    exact Subtype.ext (Subtype.ext e)
  holNorm s := fun z => (contMDiffWithinAt_opens_iff Wo _ univ z).2 (P.holNorm s.1 z)

theorem restrict_KSInjective (x : (restrictData P U hU).B) (hKS : KSInjective P x.1) :
    KSInjective (restrictData P U hU) x := by
  intro v ξ hξ hnode hproj hmark
  refine hKS v ξ ?_ ?_ ?_ ?_
  · have h : ContMDiff (𝓘(ℂ, TotalModel g n)).tangent (𝓘(ℂ, TotalModel g n)).tangent ω
        (tangentMap 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (Subtype.val : Wo → P.T)) :=
      (contMDiff_subtype_val (n := ω)).contMDiff_tangentMap (m := ω) le_top
    refine cast (congrArg (ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω)
      (funext fun z => ?_)) (h.comp hξ)
    exact tangentMap_opens_val (I := 𝓘(ℂ, TotalModel g n)) Wo _
  · intro z z' h
    have e := congrArg Subtype.val h
    exact hnode z z' (Subtype.ext (Subtype.ext e))
  · intro z
    have h := hproj z
    have hd : ∀ w : Wo, mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
        (restrictFamily P U hU).proj w
        = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) P.F.proj (w : P.T) := by
      intro w
      have h1 := mfderiv_opens_cod (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, TotalModel g n)) Vo
        (F').proj w (((restrictData P U hU).hol w).mdifferentiableAt le_top)
      have h2 := mfderiv_opens_dom (I := 𝓘(ℂ, TotalModel g n)) (I' := 𝓘(ℂ, BaseModel g n)) Wo
        P.F.proj w ((P.hol w.1).mdifferentiableAt le_top)
      exact h1.symm.trans h2
    refine Eq.trans ?_ h
    exact (congrArg (fun L : TotalModel g n →L[ℂ] BaseModel g n => L (ξ z))
      (hd (((restrictData P U hU).geom.norm x).ν z).1)).symm
  · intro i z h
    have h' := hmark i z (Subtype.ext h)
    have hd : mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
        ((restrictFamily P U hU).mark i) x
        = mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (P.F.mark i) (x.1 : P.B) := by
      have hs : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω
          ((restrictFamily P U hU).mark i) := (restrictData P U hU).sections i
      have h1 := mfderiv_opens_cod (I := 𝓘(ℂ, TotalModel g n)) (I' := 𝓘(ℂ, BaseModel g n)) Wo
        ((F').mark i) x ((hs x).mdifferentiableAt le_top)
      have h2 := mfderiv_opens_dom (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, TotalModel g n)) Vo
        (P.F.mark i) x ((P.sections i x.1).mdifferentiableAt le_top)
      exact h1.symm.trans h2
    refine h'.trans ?_
    exact congrArg (fun L : BaseModel g n →L[ℂ] TotalModel g n => L v) hd

end Restriction

/-- A family which is Kodaira–Spencer injective on an open neighbourhood of `b` restricts to a
family which is Kodaira–Spencer injective everywhere and has the same fibre at `b`. -/
theorem exists_restriction (g n : ℕ) (P : CurveFamilyData g n) (b : P.B) (U : Set P.B)
    (hU : IsOpen U) (hb : b ∈ U) (hKS : ∀ x ∈ U, KSInjective P x) :
    ∃ (P' : CurveFamilyData g n) (b' : P'.B),
      Nonempty (MarkedCurve.Iso (P'.obj b').val (P.obj b).val) ∧ ∀ x : P'.B, KSInjective P' x :=
  ⟨restrictData P U hU, ⟨b, hb⟩, ⟨MarkedCurve.Iso.refl _⟩,
    fun x => restrict_KSInjective P U hU x (hKS x.1 x.2)⟩

end ImplicitAtlas.Full.DM.Impl.Deformation
end
