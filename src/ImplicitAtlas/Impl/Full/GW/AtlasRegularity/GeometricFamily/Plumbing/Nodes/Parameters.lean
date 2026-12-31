import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Submersion
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothParameters
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Strata
import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit.Basic

/-! Pardon B.2.1–5. Base coordinates on the prescribed slice and uniform choice of radii. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes

open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
open Universality.Existence.BufferedCousin
open ImplicitAtlas.Full.DM.Impl.Deformation
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000


section Setup

/-- The transverse factor is the full real kernel, including when either
factor has dimension zero. Simultaneously rescaling both branch coordinates
by r changes their product by the square of r. -/
theorem parameter_equiv {m N : ℕ} (L : (Fin m → ℂ) →L[ℂ] (Fin N → ℂ))
    (R : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ)) (hR : ∀ z, L (R z) = z)
    (r : ℝ) (hr : 0 < r) :
    ∃ b : ℕ, 2 * N + b = 2 * m ∧
      ∃ A : GWChartParameters N b ≃L[ℝ] (Fin m → ℂ),
        ∀ p, L (A p) = (r ^ 2 : ℝ) • p.1 := by
  let l := (L.restrictScalars ℝ).toLinearMap
  let K := LinearMap.ker l
  let b := Module.finrank ℝ K
  have hf : Module.finrank ℝ (Fin b → ℝ) = Module.finrank ℝ K := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one]
  let T : (Fin b → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ hf
  let f : GWChartParameters N b →ₗ[ℝ] (Fin m → ℂ) :=
    ((r ^ 2 : ℝ) • (R.restrictScalars ℝ).toLinearMap).coprod (K.subtype.comp T.toLinearMap)
  have hval (p : GWChartParameters N b) :
      f p = (r ^ 2 : ℝ) • R p.1 + (T p.2).val := rfl
  have hl (p : GWChartParameters N b) : L (f p) = (r ^ 2 : ℝ) • p.1 := by
    have hT : L (T p.2).val = 0 := (T p.2).property
    rw [hval, map_add, hT, add_zero]
    change (L.restrictScalars ℝ) _ = _
    rw [map_smul, show (L.restrictScalars ℝ) (R p.1) = p.1 from hR _]
  have hr2 : (r ^ 2 : ℝ) ≠ 0 := by positivity
  have hinj : Function.Injective f := by
    intro x y he
    have hx := congrArg L he
    rw [hl, hl] at hx
    have hxy := smul_right_injective _ hr2 hx
    rw [hval, hval, hxy] at he
    exact Prod.ext hxy (T.injective (Subtype.ext (add_left_cancel he)))
  have hsurj : Function.Surjective f := by
    intro x
    let k : K := ⟨x - R (L x), show L (x - R (L x)) = 0 by rw [map_sub, hR, sub_self]⟩
    refine ⟨((r ^ 2 : ℝ)⁻¹ • L x, T.symm k), ?_⟩
    rw [hval]
    change (r ^ 2 : ℝ) • (R.restrictScalars ℝ) ((r ^ 2 : ℝ)⁻¹ • L x) +
      (T (T.symm k)).val = x
    rw [map_smul, smul_inv_smul₀ hr2, T.apply_symm_apply]
    exact add_sub_cancel _ _
  let A := (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨b, ?_, A, hl⟩
  have hd : Module.finrank ℝ (GWChartParameters N b) = Module.finrank ℝ (Fin m → ℂ) :=
    A.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype] at hd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Complex.finrank_real_complex, Module.finrank_self, mul_one] at hd
  omega

/-- Local base chart with prescribed smoothing parameters. -/
theorem smoothing_coordinates {m N : ℕ} (f : (Fin m → ℂ) → (Fin N → ℂ))
    (hf : ContDiffAt ℂ ω f 0) (hz : f 0 = 0)
    (hs : Function.Surjective (fderiv ℂ f 0)) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℕ, 2 * N + b = 2 * m ∧
      ∃ A : PartialHomeomorph (GWChartParameters N b) (Fin m → ℂ),
        0 ∈ A.source ∧ A 0 = 0 ∧ ContDiffAt ℝ ω A 0 ∧ ContDiffAt ℝ ω A.symm 0 ∧
        ∀ p ∈ A.source, f (A p) = (r ^ 2 : ℝ) • p.1 := by
  obtain ⟨R,H,hR,hx,hy,h0,hg,hi,_,_,hl⟩ := Smoothing.straighten f hf hz hs
  obtain ⟨b,hb,T,hT⟩ := parameter_equiv _ R hR r hr
  let A := T.toHomeomorph.toPartialHomeomorph.trans H.symm
  refine ⟨b,hb,A,⟨Set.mem_univ _,show T 0 ∈ H.target by rwa [map_zero]⟩,?_,?_,?_,?_⟩
  · change H.symm (T 0) = _
    rw [map_zero]
    exact (congrArg H.symm h0.symm).trans (H.left_inv hx)
  · exact (show ContDiffAt ℝ ω H.symm (T 0) by
      rw [map_zero]; exact hi.restrict_scalars ℝ).comp 0 T.contDiff.contDiffAt
  · exact T.symm.contDiff.contDiffAt.comp 0 (hg.restrict_scalars ℝ)
  · intro p hp
    change f (H.symm (T p)) = _
    rw [← hl, H.right_inv (show T p ∈ H.target from hp.2), hT]


/-- The KS chart is chosen over the actual slice centre. Compatibility
supplies the two coordinate changes over whole fibres. -/
theorem slice_patch {I : Context} {a : StableThickened I.J I.β (FinFam I.data I.B)}
    (S : Slice a.val) :
    ∃ (Q : CurvePatch I.g (I.n+S.stab.ℓ)) (hQ : VersalPatch Q) (b : Q.B),
      KSInjective (Q.toData hQ.1) b ∧
      Nonempty (MarkedCurve.Iso (Q.obj b).val (S.P.obj S.s).val) ∧ Q.compatible S.P := by
  obtain ⟨Q,hQ,b,hks,hi⟩ := KSChart.exists_chart _ _ S.stab.range_ok (S.P.obj S.s)
  refine ⟨Q,hQ,b,hks,hi,hQ.2 _ ?_⟩
  obtain ⟨x,hP⟩ := S.fromAtlas
  rw [hP]
  exact I.hol _ _ S.stab.range_ok x

variable {g n : ℕ} (F : CurveFamilyData g n) (b : F.B)

/-- The smooth case uses ordinary base coordinates without invoking any
nonempty-node cover. No node occurs in any nearby fibre. -/
theorem smooth_neighbourhood (hn : (F.obj b).val.curve.nodes = ∅) :
    ∀ᶠ y in 𝓝 b, ∀ z : F.F.fibre y,
      z.val ∈ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) := by
  have hG : ∀ z, F.F.proj z = b →
      z ∈ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) := by
    intro z hz
    obtain ⟨x,hx⟩ := (F.realise b).surjective ⟨z,hz⟩
    have he : (F.realise b x).val = z := congrArg Subtype.val hx
    rw [← he]
    by_contra h
    have he' := (singular F b x).mp h
    rw [hn] at he'
    exact he'
  obtain ⟨U,hU,hb,hUG⟩ := IsomRigid.Limit.Basic.fibre_tube F b _ F.geom.open_smooth hG
  filter_upwards [hU.mem_nhds hb] with y hy z
  exact hUG _ (show F.F.proj z.val ∈ U by rwa [show F.F.proj z.val = y from z.property])

/-- All partial smoothings, in the same real chart, with the correct
multiplicity and location of every remaining singular point. -/
theorem nodal_neighbourhood (hg : stableRange g n) (hks : KSInjective F b)
    (hn : (F.obj b).val.curve.nodes.Nonempty) :
    ∃ D : WorkingCover F b, ∀ r : ℝ, 0 < r →
      ∃ d : ℕ, 2 * D.δ + d = 2 * (3 * g + n - 3) ∧
        ∃ A : PartialHomeomorph (GWChartParameters D.δ d) (BaseModel g n),
          0 ∈ A.source ∧ A 0 = 0 ∧ ContDiffAt ℝ ω A 0 ∧ ContDiffAt ℝ ω A.symm 0 ∧
          ∀ᶠ p in 𝓝 (0 : GWChartParameters D.δ d),
            let y := (chartAt (BaseModel g n) b).symm (D.s0 + A p)
            (∀ j, D.τ j y = (r ^ 2 : ℝ) • p.1 j) ∧
            ∃ e : {j : Fin D.δ // p.1 j = 0} ≃ ↥(F.obj y).val.curve.nodes,
              ∀ j, (F.realise y (e j).val).val = D.Z j.val y 0 0 := by
  obtain ⟨D⟩ := exists_working_cover hg F b hn F b (MarkedCurve.Iso.refl _)
  refine ⟨D,?_⟩
  intro r hr
  obtain ⟨d,hd,A,hA,h0,ha,hi,hτ⟩ := smoothing_coordinates (Smoothing.centred D)
    (Smoothing.hol D) (Smoothing.centred_zero D) (Smoothing.submersion D hg hks) r hr
  refine ⟨d,hd,A,hA,h0,ha,hi,?_⟩
  let t := chartAt (BaseModel g n) b
  have ht : ContinuousAt t.symm (D.s0 + A 0) := by
    rw [h0, add_zero]
    exact t.continuousAt_symm (t.map_source (mem_chart_source _ b))
  have hlim : Tendsto (fun p => t.symm (D.s0 + A p)) (𝓝 0) (𝓝 b) := by
    have h := ht.comp (f := fun p => D.s0 + A p) (continuousAt_const.add ha.continuousAt)
    convert h.tendsto using 2
    change b = t.symm (D.s0 + A 0)
    rw [h0, add_zero]
    exact (t.left_inv (mem_chart_source _ b)).symm
  filter_upwards [A.open_source.mem_nhds hA, hlim.eventually (Smoothing.strata D)] with p hp he
  obtain ⟨e,he⟩ := he
  let y := t.symm (D.s0 + A p)
  have hval (j : Fin D.δ) : D.τ j y = (r ^ 2 : ℝ) • p.1 j := congrFun (hτ p hp) j
  have heq (j : Fin D.δ) : p.1 j = 0 ↔ D.τ j y = 0 := by
    rw [hval, smul_eq_zero]
    simp [ne_of_gt hr]
  exact ⟨hval, (Equiv.subtypeEquivRight heq).trans e, fun j => he _⟩

end Setup

section KS

variable {g n : ℕ}

/-- Injectivity of the Kodaira-Spencer map is invariant under the given
change of charts. Push a hypothetical lift back along the inverse tangent
map, using the prescribed identification of the normalization. -/
theorem ks_transport (Q P : CurvePatch g n) (hq : WT.HolomorphicPatch Q)
    (hp : WT.HolomorphicPatch P) (b : Q.B) (c : P.B)
    (e : MarkedCurve.Iso (Q.obj b).val (P.obj c).val)
    (hc : Q.compatible P) (hk : KSInjective (Q.toData hq) b) :
    KSInjective (P.toData hp) c := by
  obtain ⟨f,u,hb,rfl,hs,ht,hf,hfi,hu,hui,h0,hall⟩ := hc b c e
  let IB := 𝓘(ℂ,BaseModel g n)
  let IT := 𝓘(ℂ,TotalModel g n)
  have over (x : Q.T) (hx : x ∈ u.source) : P.F.proj (u x) = f (Q.F.proj x) := by
    rw [hs] at hx
    obtain ⟨i,hi⟩ := hall _ hx
    obtain ⟨w,hw⟩ := (Q.realise (Q.F.proj x)).surjective ⟨x,rfl⟩
    have hh := hi w
    rw [show (Q.realise _ w).val = x from congrArg Subtype.val hw] at hh
    exact (congrArg P.F.proj hh).trans (P.realise _ _).property
  have over' : EqOn (Q.F.proj ∘ u.symm) (f.symm ∘ P.F.proj) u.target := by
    intro y hy
    have h := over _ (u.map_target hy)
    rw [u.right_inv hy] at h
    have hm := u.map_target hy
    rw [hs] at hm
    exact ((congrArg f.symm h).trans (f.left_inv hm)).symm
  have mark (i : Fin n) : EqOn (u.symm ∘ P.F.mark i) (Q.F.mark i ∘ f.symm) f.target := by
    intro y hy
    obtain ⟨l,hl⟩ := hall _ (f.map_target hy)
    have h := hl ((Q.obj _).val.mark i)
    rw [Q.mark, l.hom_mark, P.mark, f.right_inv hy] at h
    exact (congrArg u.symm h.symm).trans (u.left_inv (by
      rw [hs]; exact show Q.F.proj (Q.F.mark i (f.symm y)) ∈ f.source by
        rw [Q.F.mark_section]; exact f.map_target hy))
  have hfb := f.map_source hb
  have df := (hf.contMDiffAt (f.open_source.mem_nhds hb)).mdifferentiableAt le_top
  have dfi := (hfi.contMDiffAt (f.open_target.mem_nhds hfb)).mdifferentiableAt le_top
  have dfi_inj : Function.Injective (mfderiv IB IB f.symm (f b)) := by
    have dff : MDifferentiableAt IB IB f (f.symm (f b)) := by rw [f.left_inv hb]; exact df
    have id' : f ∘ f.symm =ᶠ[𝓝 (f b)] id :=
      Filter.mem_of_superset (f.open_target.mem_nhds hfb) fun _ h => f.right_inv h
    have he := id'.mfderiv_eq (I := IB) (I' := IB)
    rw [mfderiv_comp _ dff dfi, mfderiv_id] at he
    intro v w hvw
    have he' := congrArg (mfderiv IB IB f (f.symm (f b))) hvw
    change (mfderiv IB IB f (f.symm (f b))).comp (mfderiv IB IB f.symm (f b)) v =
      (mfderiv IB IB f (f.symm (f b))).comp (mfderiv IB IB f.symm (f b)) w at he'
    rwa [he] at he'
  intro v ξ hξ heq hπ hm
  let L := ((Q.norm b).symm.trans e.lift).trans (P.norm (f b))
  let q := fun z => ((Q.geom.norm b).ν z).val
  let p := fun z => ((P.geom.norm (f b)).ν z).val
  have qp (z) : u (q z) = p (L z) := by
    obtain ⟨a,rfl⟩ := (Q.norm b).surjective z
    change u ((Q.geom.norm b).ν (Q.norm b a)).val =
      ((P.geom.norm (f b)).ν (P.norm (f b) (e.lift ((Q.norm b).symm (Q.norm b a))))).val
    rw [Diffeomorph.symm_apply_apply, ← Q.descent, h0, e.hom_ν, P.descent]
  have pm (z) : p z ∈ u.target := by
    rw [ht]
    exact show P.F.proj (p z) ∈ f.target by
      rw [show P.F.proj (p z) = f b from ((P.geom.norm _).ν z).property]
      exact hfb
  have pq (z) : u.symm (p (L z)) = q z := by
    rw [← qp]
    apply u.left_inv
    rw [hs]
    exact show Q.F.proj (q z) ∈ f.source by
      rw [show Q.F.proj (q z) = b from ((Q.geom.norm _).ν z).property]
      exact hb
  let du := fun z => mfderiv IT IT u.symm (p z)
  let η := fun z => show TotalModel g n from du (L z) (ξ (L z))
  apply dfi_inj
  rw [map_zero]
  apply hk _ η
  · let σ := fun z => (⟨p z,ξ z⟩ : TangentBundle IT P.T)
    have hh : ContMDiff 𝓘(ℂ,ℂ) IT.tangent ω (σ ∘ L) := hξ.comp L.contMDiff
    have h' : ContMDiff 𝓘(ℂ,ℂ) IT.tangent ω (tangentMap IT IT u.symm ∘ (σ ∘ L)) := by
      have hm := hui.contMDiffOn_tangentMapWithin (m := ω) le_top u.open_target.uniqueMDiffOn
      rw [← contMDiffOn_univ]
      apply (hm.comp hh.contMDiffOn (fun z _ => pm (L z))).congr
      intro z _
      change tangentMap IT IT u.symm (σ (L z)) = tangentMapWithin IT IT u.symm u.target (σ (L z))
      unfold tangentMap tangentMapWithin
      rw [mfderivWithin_of_mem_nhds (u.open_target.mem_nhds (pm (L z)))]
    have hz : (fun z => (⟨q z,η z⟩ : TangentBundle IT Q.T)) =
        tangentMap IT IT u.symm ∘ (σ ∘ L) := by
      funext z
      change (⟨q z, η z⟩ : TangentBundle IT Q.T) = ⟨u.symm (p (L z)),η z⟩
      exact congrArg (fun x => (⟨x,η z⟩ : TangentBundle IT Q.T)) (pq z).symm
    exact hz.symm ▸ h'
  · intro z w h
    have eq : p (L z) = p (L w) := by
      rw [← qp, ← qp, show q z = q w from congrArg Subtype.val h]
    unfold η du
    rw [heq _ _ (Subtype.ext eq)]
    exact congrArg (fun x => show TotalModel g n from mfderiv IT IT u.symm x (ξ (L w))) eq
  · intro z
    have H := (over'.eventuallyEq_of_mem (u.open_target.mem_nhds (pm (L z)))).mfderiv_eq
      (I := IT) (I' := IB)
    have hpb : P.F.proj (p (L z)) = f b := ((P.geom.norm _).ν _).property
    have di := (hui.contMDiffAt (u.open_target.mem_nhds (pm (L z)))).mdifferentiableAt le_top
    rw [mfderiv_comp _ (Q.hol.mdifferentiableAt le_top) di,
      mfderiv_comp _ (show MDifferentiableAt IB IB f.symm (P.F.proj (p (L z))) by
        rw [hpb]; exact dfi) (P.hol.mdifferentiableAt le_top)] at H
    have H' := congrArg (fun l : TotalModel g n →L[ℂ] BaseModel g n => l (ξ (L z))) H
    simp only [ContinuousLinearMap.comp_apply] at H'
    change (mfderiv IT IB Q.F.proj (u.symm (p (L z))) (η z) : BaseModel g n) =
      mfderiv IB IB f.symm (P.F.proj (p (L z))) (mfderiv IT IB P.F.proj (p (L z)) (ξ (L z))) at H'
    rw [pq, hpb] at H'
    exact H'.trans (congrArg (mfderiv IB IB f.symm (f b)) (hπ (L z)))
  · intro i z h
    have hh : p (L z) = P.F.mark i (f b) := by
      rw [← qp, show q z = Q.F.mark i b from h, ← Q.mark, h0, e.hom_mark, P.mark]
    have H := ((mark i).eventuallyEq_of_mem (f.open_target.mem_nhds hfb)).mfderiv_eq
      (I := IB) (I' := IT)
    have di := (hui.contMDiffAt (u.open_target.mem_nhds (show P.F.mark i (f b) ∈ u.target by
      rw [← hh]; exact pm _))).mdifferentiableAt le_top
    rw [mfderiv_comp _ di ((P.sections i).mdifferentiableAt le_top),
      mfderiv_comp _ ((Q.sections i).mdifferentiableAt le_top) dfi] at H
    have H' := congrArg (fun l : BaseModel g n →L[ℂ] TotalModel g n => l v) H
    simp only [ContinuousLinearMap.comp_apply] at H'
    unfold η du
    rw [hm _ _ hh]
    exact (congrArg (fun x => show TotalModel g n from
      mfderiv IT IT u.symm x (mfderiv IB IT (P.F.mark i) (f b) v)) hh).trans
      (H'.trans (congrArg (fun x => show TotalModel g n from
        mfderiv IB IT (Q.F.mark i) x (mfderiv IB IB f.symm (f b) v)) (f.left_inv hb)))

end KS

section Base

variable {I : Context} (A : Pointed I) {N d : ℕ}

abbrev BM (A : Pointed I) := BaseModel I.g (I.n + A.S.stab.ℓ)

def centerChart (e : PartialHomeomorph (GWChartParameters N d) (BM A)) :=
  (e.trans (Homeomorph.addLeft (chartAt (BM A) A.S.s A.S.s)).toPartialHomeomorph).trans
    (chartAt (BM A) A.S.s).symm

theorem center_zero (e : PartialHomeomorph (GWChartParameters N d) (BM A))
    (he : 0 ∈ e.source) (h0 : e 0 = 0) :
    0 ∈ (centerChart A e).source ∧ centerChart A e 0 = A.S.s := by
  let t := chartAt (BM A) A.S.s
  have hs := mem_chart_source (BM A) A.S.s
  refine ⟨⟨⟨he,Set.mem_univ _⟩,?_⟩,?_⟩
  · change t A.S.s + e 0 ∈ t.target
    rw [h0,add_zero]; exact t.map_source hs
  · change t.symm (t A.S.s + e 0) = A.S.s
    rw [h0,add_zero]; exact t.left_inv hs

/-- A sufficiently small open domain in simultaneous coordinates. Every
additional neighbourhood condition is imposed before choosing the domain. -/
theorem good_base (e : PartialHomeomorph (GWChartParameters N d) (BM A))
    (hd : 2 * N + d = 2 * (3 * I.g + (I.n + A.S.stab.ℓ) - 3))
    (he : 0 ∈ e.source) (h0 : e 0 = 0)
    (ha : ContDiffAt ℝ ω e 0) (hi : ContDiffAt ℝ ω e.symm 0)
    (R : GWChartParameters N d → Prop) (hR : ∀ᶠ p in 𝓝 0, R p) :
    ∃ U, ChartOK (A := A) ⟨N,d,centerChart A e,(centerChart A e).symm,U⟩ ∧
      ∀ p ∈ U, R p := by
  let t := chartAt (BM A) A.S.s
  let c := centerChart A e
  obtain ⟨hc,hc0⟩ := center_zero A e he h0
  have hi' := hi.eventually (by simp)
  have hh : ∀ᶠ p in 𝓝 (0 : GWChartParameters N d), ContDiffAt ℝ ∞ e.symm (e p) := by
    apply ha.continuousAt.eventually
    rw [h0]; exact hi'.mono fun _ h => h.of_le le_top
  have hl := ha.eventually (by simp)
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_source.mem_nhds hc) (hR.and (hl.and hh)))
  have hs : U ⊆ c.source := fun _ h => (hU h).1
  haveI := A.S.P.geom.base
  refine ⟨U,⟨hd,ho,hz,hc0,c.isOpen_image_of_subset_source ho hs,
    fun _ h => c.left_inv (hs h),?_,?_⟩,fun _ h => (hU h).2.1⟩
  · intro p hp
    have ht : t A.S.s + e p ∈ t.target := (hs hp).2
    have he' : ContDiffAt ℝ ∞ (fun p => t A.S.s + e p) p :=
      contDiffAt_const.add ((hU hp).2.2.1.of_le le_top)
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ,BM A)) (x := A.S.s) (n := ∞)).contMDiffAt
      (t.open_target.mem_nhds ht) |>.comp p he'.contMDiffAt).contMDiffWithinAt
  · rintro _ ⟨p,hp,rfl⟩
    have ht : c p ∈ t.source := (c.map_source (hs hp)).1
    have hi'' : ContDiffAt ℝ ∞ e.symm (-t A.S.s + t (c p)) := by
      have ht' : t (c p) = t A.S.s + e p := t.right_inv (hs hp).2
      rw [ht',neg_add_cancel_left]
      exact (hU hp).2.2.2
    have hd' : ContDiffAt ℝ ∞ (fun x => e.symm (-t A.S.s + x)) (t (c p)) :=
      hi''.comp _ (contDiffAt_const.add contDiffAt_id)
    exact (hd'.contMDiffAt.comp _ ((contMDiffOn_chart (I := 𝓘(ℝ,BM A))
      (x := A.S.s) (n := ∞)).contMDiffAt (t.open_source.mem_nhds ht))).contMDiffWithinAt

theorem empty_nodes (h : WT.HolomorphicPatch A.S.P)
    (hn : (A.S.P.obj A.S.s).val.curve.nodes = ∅)
    (K : Set A.S.P.T) (W : Central A → Set I.X) :
    ∃ (P : Parameters A) (c : Disks P), ChartOK P ∧ c.NodeAtlas ∧ Clearance c K W := by
  obtain ⟨d,hd,T,_⟩ := parameter_equiv (m := 3 * I.g + (I.n + A.S.stab.ℓ) - 3)
    (N := 0) 0 0 (fun _ => Subsingleton.elim _ _) 1 one_pos
  let e := T.toHomeomorph.toPartialHomeomorph
  have h0 : e 0 = 0 := T.map_zero
  have hsrc : 0 ∈ e.source := Set.mem_univ _
  obtain ⟨hc,hc0⟩ := center_zero A e hsrc h0
  have ht := (centerChart A e).continuousAt hc
  have ht' : Tendsto (centerChart A e) (𝓝 0) (𝓝 A.S.s) := hc0 ▸ ht.tendsto
  obtain ⟨U,hU,hs⟩ := good_base A e hd hsrc h0 T.contDiff.contDiffAt T.symm.contDiff.contDiffAt
    _ (ht'.eventually (smooth_neighbourhood (A.S.P.toData h) A.S.s hn))
  let P : Parameters A := ⟨0,d,centerChart A e,(centerChart A e).symm,U⟩
  let c : Disks P := ⟨0,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun _ j => Fin.elim0 j,fun j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  refine ⟨P,c,hU,⟨fun j => Fin.elim0 j,fun p hp =>
    ⟨fun q => ⟨fun hx => False.elim (hx (hs p hp q)),?_⟩,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩⟩,⟨?_,fun j => Fin.elim0 j⟩⟩
  · rintro ⟨j,_⟩; exact Fin.elim0 j
  · intro p hp
    constructor
    · apply Set.disjoint_left.mpr
      rintro x ⟨q,⟨j,_⟩,_⟩; exact Fin.elim0 j
    · rintro l ⟨q,⟨j,_⟩,_⟩; exact Fin.elim0 j

end Base

section Radius

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

/-- The whole radius-two bidisc can be fitted into prescribed open sets,
with one common scale chosen before straightening the base. -/
theorem fit (V : Fin D.δ → Set F.T) (ho : ∀ j, IsOpen (V j))
    (hm : ∀ j, (F.realise b (D.q j)).val ∈ V j) :
    ∃ r : ℝ, 0 < r ∧ 2*r < D.δrPlus ∧
      ∀ᶠ y in 𝓝 b, y ∈ D.Vn ∧ ∀ j (x z : ℂ), ‖x‖ < 2*r → ‖z‖ < 2*r →
        x*z = D.τ j y → D.Z j y x z ∈ V j := by
  have hp := D.hδr.trans D.hδr_lt
  let U (j : Fin D.δ) : Set ((F.B × ℂ) × ℂ) :=
    {t | t.1.1 ∈ D.Vn ∧ ‖t.1.2‖ < D.δrPlus ∧ ‖t.2‖ < D.δrPlus ∧
      t.1.2 * t.2 = D.τ j t.1.1}
  have each (j : Fin D.δ) : ∀ᶠ t : (F.B × ℂ) × ℂ in 𝓝 ((b,0),0),
      t ∈ U j → D.Z j t.1.1 t.1.2 t.2 ∈ V j := by
    have hz : D.Z j b 0 0 = (F.realise b (D.q j)).val := by
      obtain ⟨h,p,x,y⟩ := D.hinverse j b D.hbVn 0 0 (by simpa using hp) (by simpa using hp)
        (by rw [zero_mul,D.hτb])
      have hq := D.hpO j
      rw [D.hO_eq] at hq
      exact D.hinj j _ h _ hq.1 (p.trans (F.realise _ _).property.symm)
        (x.trans (D.hX0 j).symm) (y.trans (D.hY0 j).symm)
    have h0 : ((b,(0:ℂ)),(0:ℂ)) ∈ U j :=
      ⟨D.hbVn,by simpa using hp,by simpa using hp,by rw [zero_mul,D.hτb]⟩
    have hl := (D.hZ j).continuousOn _ h0
    have h := hl.preimage_mem_nhdsWithin (ho j |>.mem_nhds (show D.Z j b 0 0 ∈ V j by
      rw [hz]; exact hm j))
    exact eventually_nhdsWithin_iff.mp h
  have hall := eventually_all.mpr each
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hall
  obtain ⟨B,hB,X,hX,hBX⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hX hT)
  let r := min ε D.δrPlus / 4
  have hr : 0 < r := by unfold r; positivity
  have hε' : 2*r < ε := by unfold r; linarith [min_le_left ε D.δrPlus]
  have hr' : 2*r < D.δrPlus := by unfold r; linarith [min_le_right ε D.δrPlus]
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [hB,D.hVn.mem_nhds D.hbVn] with a ha hav
  refine ⟨hav,?_⟩
  intro j x z hx hz he
  have hX' : x ∈ X := (hs (mem_ball_zero_iff.mpr (hx.trans hε'))).1
  have hZ' : z ∈ T := (hs (mem_ball_zero_iff.mpr (hz.trans hε'))).2
  exact hST (a := ((a,x),z)) ⟨hBX ⟨ha,hX'⟩,hZ'⟩ j
    ⟨hav,hx.trans hr',hz.trans hr',he⟩

variable {I : Context} (A : Pointed I)

/-- The marked graphs are closed. Take a total-space representative of
each central inverse image and remove all the graphs and the closed set. -/
theorem windows (K : Set A.S.P.T) (hK : IsClosed K)
    (hk : ∀ z : Central A, z.val ∈ K → z.val ∈ regular A.S)
    (W : Central A → Set I.X) (hw : ∀ z, z.val ∉ regular A.S →
      IsOpen (W z) ∧ A.S.center.map z ∈ W z)
    (hc : Continuous A.S.center.map) (z : Central A) (hz : z.val ∉ regular A.S) :
    ∃ U : Set A.S.P.T, IsOpen U ∧ z.val ∈ U ∧ ∀ t ∈ U, t ∉ K ∧
      (∀ l, t ≠ A.S.P.F.mark l (A.S.P.F.proj t)) ∧
      ∀ y : Central A, y.val = t → A.S.center.map y ∈ W z := by
  haveI := A.S.P.geom.total_hausdorff
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp ((hw z hz).1.preimage hc)
  let V := ⋂ l, {t | t ≠ A.S.P.F.mark l (A.S.P.F.proj t)}
  have hv : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun continuous_id ((A.S.P.geom.sections i).continuous.comp A.S.P.F.proj_continuous)
  refine ⟨O ∩ Kᶜ ∩ V,(ho.inter hK.isOpen_compl).inter hv,⟨⟨?_,fun h => hz (hk z h)⟩,?_⟩,?_⟩
  · exact (congrArg (fun T => z ∈ T) he).mpr (hw z hz).2
  · apply mem_iInter.mpr
    intro l hl
    exact hz (hl.symm ▸ A.S.P.geom.marked_smooth l _)
  · intro t ht
    refine ⟨ht.1.2,mem_iInter.mp ht.2,?_⟩
    intro y hy
    change y ∈ A.S.center.map ⁻¹' W z
    rw [← he]
    exact show y.val ∈ O by rw [hy]; exact ht.1.1

end Radius

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
