import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarDeriv

/-! The one parameter family of maps along a line of the model, read on the domain of the
solution: its singular preimages are finite, and in every coordinate patch of the domain it is
differentiable in the parameter, twice continuously differentiable at regular points. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Family

open Set Filter Topology Bundle
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {I : Context} {g : G I} (w : W g) {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}
  (e : MarkedCurve.Iso a.val.domain (dropAux (n := I.n) (r := g.D.S.stab.ℓ)
        (g.D.S.P.obj (g.D.base p)).val))

/-- The identification of the normalization of the domain with that of the fibre. -/
def psi : a.val.domain.curve.N ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ g.D.Riem p :=
  e.lift.trans (g.D.S.P.norm (g.D.base p))

/-- The point of the fibre under a point of the domain. -/
def pt (x : a.val.domain.curve.C) : g.D.C p := g.D.S.P.realise (g.D.base p) (e.hom x)

lemma pt_nu (z : a.val.domain.curve.N) :
    pt e (a.val.domain.curve.ν z) = (g.D.norm p).ν (psi e z) := by
  unfold pt
  rw [e.hom_ν]
  exact g.D.S.P.descent _ (e.lift z)

lemma pt_injective : Function.Injective (pt e) :=
  (g.D.S.P.realise (g.D.base p)).injective.comp e.hom.injective

/-- The maps of the tuples along the line `ξ + s ζ`, on the domain of the solution. -/
def fam (ξ ζ : (w.f p).X) (s : ℝ) (x : a.val.domain.curve.C) : I.X :=
  (w.tuple p (ξ + s • ζ)).map (pt e x)

lemma fam_zero (ξ ζ : (w.f p).X)
    (hu : ∀ z, a.val.u z = g.tube.exp (g.u p (pt e z)) (w.fld p ξ (pt e z))) :
    fam w e ξ ζ 0 = a.val.u := by
  funext x
  unfold fam
  rw [zero_smul, add_zero]
  exact (hu x).symm

lemma finite_singular :
    {z : a.val.domain.curve.N | ((g.D.norm p).ν (psi e z)).val ∉ g.D.reg}.Finite := by
  have hfib : ∀ c : a.val.domain.curve.C, (a.val.domain.curve.ν ⁻¹' {c}).Finite := by
    intro c
    by_cases h : ∃ x0 x1, x0 ≠ x1 ∧ a.val.domain.curve.ν x0 = c ∧ a.val.domain.curve.ν x1 = c
    · obtain ⟨x0, x1, hne, h0, h1⟩ := h
      refine (Set.toFinite ({x0, x1} : Set _)).subset (fun x hx => ?_)
      rcases a.val.domain.curve.fibre_le_two x0 x1 x (h0.trans h1.symm)
          (h0.trans (Eq.symm hx)) with h | h | h
      · exact (hne h).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine Set.Subsingleton.finite (fun x hx y hy => ?_)
      by_contra hne
      exact h ⟨x, y, hne, hx, hy⟩
  refine (Set.Finite.preimage' a.val.domain.curve.nodes_finite (fun c _ => hfib c)).subset
    (fun z hz => ?_)
  obtain ⟨z1, z2, hne, hz12⟩ := (g.D.norm p).two_lifts _ hz
  have hν : ∀ zz, (g.D.norm p).ν zz = (g.D.norm p).ν (psi e z) →
      a.val.domain.curve.ν ((psi e).symm zz) = a.val.domain.curve.ν z := by
    intro zz h
    apply pt_injective e
    rw [pt_nu, pt_nu, (psi e).apply_symm_apply, h]
  exact ⟨(psi e).symm z1, (psi e).symm z2, fun h => hne ((psi e).symm.injective h),
    hν z1 ((hz12 z1).2 (Or.inl rfl)), hν z2 ((hz12 z2).2 (Or.inr rfl))⟩

variable (H : Cover a.val)

/-- The point of the normalization of the fibre at a coordinate point of the domain. -/
def zc (i : Fin H.count) (y : PlaneCoord) : g.D.Riem p := psi e ((H.coord i).symm y)

/-- The derivative of the family in the chart of the target. -/
def zf (ξ ζ : (w.f p).X) (i : Fin H.count) (y : PlaneCoord) : I.V :=
  deriv (fun s : ℝ => chartAt I.V (H.center i)
    (fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm y)))) 0

theorem family_at (hg : g.Good) (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) {ξ ζ : (w.f p).X}
    (hξ : ξ ∈ w.dom p) (hev : ∀ᶠ s : ℝ in 𝓝 0, ξ + s • ζ ∈ w.dom p)
    (hu : ∀ z, a.val.u z = g.tube.exp (g.u p (pt e z)) (w.fld p ξ (pt e z)))
    (i : Fin H.count) {y : PlaneCoord} (hy : y ∈ chartDomain H i) :
    letI := I.J.ac.manifold
    (∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, y),
      fam w e ξ ζ q.1 (a.val.domain.curve.ν ((H.coord i).symm q.2)) ∈
        (chartAt I.V (H.center i)).source) ∧
    (∀ᶠ x in 𝓝 y, HasDerivAt (fun s : ℝ => chartAt I.V (H.center i)
        (fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm x)))) (zf w e H ξ ζ i x) 0) ∧
    ContinuousAt (zf w e H ξ ζ i) y ∧
    (((g.D.norm p).ν (zc e H i y)).val ∈ g.D.reg →
      ContDiffAt ℝ 2 (fun q : ℝ × PlaneCoord => chartAt I.V (H.center i)
        (fam w e ξ ζ q.1 (a.val.domain.curve.ν ((H.coord i).symm q.2)))) (0, y) ∧
      ContDiffAt ℝ 1 (zf w e H ξ ζ i) y) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have hcoordc : ContinuousAt (H.coord i).symm y :=
    (H.coord i).continuousOn_symm.continuousAt ((H.coord i).open_target.mem_nhds hy.1)
  have hzc : ContinuousAt (zc e H i) y := (psi e).continuous.continuousAt.comp hcoordc
  have hfam0 := fam_zero w e ξ ζ hu
  have hc : (w.tuple p ξ).map ((g.D.norm p).ν (zc e H i y)) ∈
      (chartAt I.V (H.center i)).source := by
    have h : a.val.u (a.val.domain.curve.ν ((H.coord i).symm y)) ∈
        (chartAt I.V (H.center i)).source := hy.2
    rw [← congrFun hfam0] at h
    unfold fam at h
    rw [zero_smul, add_zero, pt_nu] at h
    exact h
  have hsq : ∀ η : (w.f p).X, ∃ r, g.SourceSq p (w.fld p η) (w.coeff p η) r := fun η =>
    (hsp.1 (w.fld p η) (w.coeff p η)).1 ⟨η, rfl, rfl⟩
  have hcont : ∀ η : (w.f p).X, Continuous (fun z : g.D.Riem p =>
      (⟨g.u p ((g.D.norm p).ν z), w.fld p η ((g.D.norm p).ν z)⟩ : I.TX)) := fun η => by
    obtain ⟨r, hr⟩ := hsq η
    exact NodeCont.section_continuous g hg p hp _ _ r hr
  obtain ⟨F, O, P, Q, hO, hF, hPx, hPc, hQc, hC2, hrep⟩ :=
    Local.local_rep g hg w hξ hev (zc e H i y) (H.center i) hc hcont
  have hrep' : ∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, y),
      fam w e ξ ζ q.1 (a.val.domain.curve.ν ((H.coord i).symm q.2)) ∈
        (chartAt I.V (H.center i)).source ∧
      P (zc e H i q.2) + q.1 • Q (zc e H i q.2) ∈ O ∧
      F (P (zc e H i q.2) + q.1 • Q (zc e H i q.2)) =
        chartAt I.V (H.center i)
          (fam w e ξ ζ q.1 (a.val.domain.curve.ν ((H.coord i).symm q.2))) := by
    have ht : ContinuousAt (fun q : ℝ × PlaneCoord => (q.1, zc e H i q.2)) (0, y) :=
      continuousAt_fst.prod
        (ContinuousAt.comp (x := ((0:ℝ), y)) (g := zc e H i) (f := Prod.snd) hzc
          continuousAt_snd)
    have h := ht.tendsto.eventually hrep
    filter_upwards [h] with q hq
    unfold fam
    rw [pt_nu]
    exact hq
  have hsw : ∀ᶠ x in 𝓝 y, ∀ᶠ s : ℝ in 𝓝 0,
      fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm x)) ∈
        (chartAt I.V (H.center i)).source ∧
      P (zc e H i x) + s • Q (zc e H i x) ∈ O ∧
      F (P (zc e H i x) + s • Q (zc e H i x)) =
        chartAt I.V (H.center i)
          (fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm x))) := by
    have h := (continuous_swap.continuousAt (x := (y, (0:ℝ)))).tendsto.eventually hrep'
    rw [nhds_prod_eq] at h
    exact h.curry
  have hzf : ∀ᶠ x in 𝓝 y,
      HasDerivAt (fun s : ℝ => chartAt I.V (H.center i)
        (fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm x)))) (zf w e H ξ ζ i x) 0 ∧
      zf w e H ξ ζ i x = fderiv ℝ F (P (zc e H i x)) (Q (zc e H i x)) := by
    filter_upwards [hsw] with x hx
    have h0 : P (zc e H i x) ∈ O := by
      have := hx.self_of_nhds.2.1
      rwa [zero_smul, add_zero] at this
    have hFd : HasFDerivAt F (fderiv ℝ F (P (zc e H i x)))
        (P (zc e H i x) + (0:ℝ) • Q (zc e H i x)) := by
      rw [zero_smul, add_zero]
      exact ((hF.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => P (zc e H i x) + s • Q (zc e H i x))
        (Q (zc e H i x)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Q (zc e H i x))).const_add
        (P (zc e H i x))
    have hd : HasDerivAt (fun s : ℝ => chartAt I.V (H.center i)
        (fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm x))))
        (fderiv ℝ F (P (zc e H i x)) (Q (zc e H i x))) 0 :=
      (hFd.comp_hasDerivAt (0:ℝ) hl).congr_of_eventuallyEq (hx.mono fun s hs => hs.2.2.symm)
    have hz : zf w e H ξ ζ i x = fderiv ℝ F (P (zc e H i x)) (Q (zc e H i x)) := hd.deriv
    exact ⟨hz ▸ hd, hz⟩
  refine ⟨hrep'.mono fun q hq => hq.1, hzf.mono fun x hx => hx.1, ?_, ?_⟩
  · have hDF : ContinuousAt (fderiv ℝ F) (P (zc e H i y)) :=
      (hF.continuousOn_fderiv_of_isOpen hO (mod_cast le_top)).continuousAt (hO.mem_nhds hPx)
    have hA : ContinuousAt (fun x => fderiv ℝ F (P (zc e H i x))) y :=
      ContinuousAt.comp (x := y) (g := fderiv ℝ F) (f := fun x => P (zc e H i x)) hDF
        (ContinuousAt.comp (x := y) (g := P) (f := zc e H i) hPc hzc)
    have hB : ContinuousAt (fun x => Q (zc e H i x)) y :=
      ContinuousAt.comp (x := y) (g := Q) (f := zc e H i) hQc hzc
    have h1 : ContinuousAt (fun x => fderiv ℝ F (P (zc e H i x)) (Q (zc e H i x))) y :=
      ContinuousAt.comp (x := y)
        (g := fun q : (I.V × I.V →L[ℝ] I.V) × (I.V × I.V) => q.1 q.2)
        (f := fun x => (fderiv ℝ F (P (zc e H i x)), Q (zc e H i x)))
        isBoundedBilinearMap_apply.continuous.continuousAt (hA.prod hB)
    exact h1.congr (hzf.mono fun x hx => hx.2.symm)
  · intro hreg
    have h2 := hC2 (fun η => by
      obtain ⟨r, hr⟩ := hsq η
      exact SectionC2.section_c2 g hg p hp _ _ r hr (zc e H i y) hreg)
    have hzcm : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) 2 (zc e H i) y :=
      ContMDiffAt.of_le (n := ∞)
        ((contMDiff_real_of_complex (psi e).contMDiff).contMDiffAt.comp y
          ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy.1)))
        (WithTop.coe_le_coe.2 le_top)
    have hPd : ContDiffAt ℝ 2 (fun x => P (zc e H i x)) y :=
      contMDiffAt_iff_contDiffAt.mp (h2.1.comp y hzcm)
    have hQd : ContDiffAt ℝ 2 (fun x => Q (zc e H i x)) y :=
      contMDiffAt_iff_contDiffAt.mp (h2.2.comp y hzcm)
    have hin : ContDiffAt ℝ 2 (fun q : ℝ × PlaneCoord =>
        P (zc e H i q.2) + q.1 • Q (zc e H i q.2)) (0, y) :=
      (ContDiffAt.comp (x := ((0:ℝ), y)) (g := fun x => P (zc e H i x)) (f := Prod.snd)
        hPd contDiffAt_snd).add (contDiffAt_fst.smul
        (ContDiffAt.comp (x := ((0:ℝ), y)) (g := fun x => Q (zc e H i x)) (f := Prod.snd)
          hQd contDiffAt_snd))
    have hFat : ContDiffAt ℝ 2 F (P (zc e H i y) + (0:ℝ) • Q (zc e H i y)) := by
      rw [zero_smul, add_zero]
      exact (hF.contDiffAt (hO.mem_nhds hPx)).of_le (WithTop.coe_le_coe.2 le_top)
    have hjoint : ContDiffAt ℝ 2 (fun q : ℝ × PlaneCoord => chartAt I.V (H.center i)
        (fam w e ξ ζ q.1 (a.val.domain.curve.ν ((H.coord i).symm q.2)))) (0, y) :=
      (ContDiffAt.comp (x := ((0:ℝ), y)) (g := F) (f := fun q : ℝ × PlaneCoord =>
        P (zc e H i q.2) + q.1 • Q (zc e H i q.2)) hFat hin).congr_of_eventuallyEq
        (hrep'.mono fun q hq => hq.2.2.symm)
    exact ⟨hjoint, (FamilyDbar.slice_deriv (fun s x => chartAt I.V (H.center i)
      (fam w e ξ ζ s (a.val.domain.curve.ν ((H.coord i).symm x)))) y hjoint
      (zf w e H ξ ζ i) (hzf.mono fun x hx => hx.1)).1⟩

/-- The velocity of the family at the solution, as a direction field. -/
def v0 (ξ ζ : (w.f p).X) : Directions a.val := fun x =>
  letI := I.J.ac.manifold
  (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,I.V) (fun s : ℝ => fam w e ξ ζ s x) 0 (1:ℝ) : I.V)

theorem source_v0 (hg : g.Good) (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) {ξ ζ : (w.f p).X}
    (hξ : ξ ∈ w.dom p) (hev : ∀ᶠ s : ℝ in 𝓝 0, ξ + s • ζ ∈ w.dom p)
    (hu : ∀ z, a.val.u z = g.tube.exp (g.u p (pt e z)) (w.fld p ξ (pt e z)))
    (i : Fin H.count) (j : Fin H.dim) {y : PlaneCoord} (hy : y ∈ chartDomain H i) :
    H.source (v0 w e ξ ζ) i j y = H.frame (zf w e H ξ ζ i y) j := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  obtain ⟨hs, hd, -, -⟩ := family_at w e H hg hp hsp hξ hev hu i hy
  set x := a.val.domain.curve.ν ((H.coord i).symm y) with hx
  set c := chartAt I.V (H.center i) with hcdef
  have h0 : fam w e ξ ζ 0 x = a.val.u x := congrFun (fam_zero w e ξ ζ hu) x
  have hsx : ∀ᶠ s : ℝ in 𝓝 0, fam w e ξ ζ s x ∈ c.source := by
    have ht : ContinuousAt (fun s : ℝ => (s, y)) 0 := continuousAt_id.prod continuousAt_const
    exact ht.tendsto.eventually hs
  have hd0 : HasDerivAt (fun s : ℝ => c (fam w e ξ ζ s x)) (zf w e H ξ ζ i y) 0 :=
    hd.self_of_nhds
  have hmc : MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) c (fam w e ξ ζ 0 x) :=
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ,I.V)) (H := I.V) (x := H.center i)).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt (c.open_source.mem_nhds hsx.self_of_nhds)
  have hmd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,I.V) (fun s : ℝ => fam w e ξ ζ s x) 0 := by
    have htar : c (fam w e ξ ζ 0 x) ∈ c.target := c.map_source hsx.self_of_nhds
    have hci : MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) c.symm (c (fam w e ξ ζ 0 x)) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ,I.V)) (H := I.V)
        (x := H.center i)).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
          (c.open_target.mem_nhds htar)
    have hcomp := MDifferentiableAt.comp (I' := 𝓘(ℝ,I.V)) (x := (0:ℝ)) (g := c.symm)
      (f := fun s : ℝ => c (fam w e ξ ζ s x)) hci
      hd0.differentiableAt.mdifferentiableAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hsx] with s hs'
    exact (c.left_inv hs').symm
  have hcm := mfderiv_comp (0:ℝ) hmc hmd
  have h1 := congrArg (fun L => (L (1:ℝ) : I.V)) hcm
  have h2 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,I.V) (c ∘ fun s : ℝ => fam w e ξ ζ s x) 0 (1:ℝ) : I.V) =
      zf w e H ξ ζ i y := by
    rw [mfderiv_eq_fderiv]
    exact hd0.deriv
  have key : (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) c (a.val.u x) (v0 w e ξ ζ x) : I.V) =
      zf w e H ξ ζ i y := by
    rw [← h0]
    exact h1.symm.trans h2
  exact congrArg (fun v => H.frame v j) key

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Family
