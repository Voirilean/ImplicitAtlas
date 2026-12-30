import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Specs.Full.EL.SectionBanach

noncomputable section
open scoped Manifold ContDiff ENNReal

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso

open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open DM Filter Topology

section ModelPullback
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a b : ThickenedMap J β α}

lemma lift_contMDiff_real (e : ThickenedMap.Iso a b) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.hom.lift :=
  contMDiff_real_of_complex e.hom.lift.contMDiff

lemma lift_symm_contMDiff_real (e : ThickenedMap.Iso a b) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.hom.lift.symm :=
  contMDiff_real_of_complex e.hom.lift.symm.contMDiff

lemma lift_mdiff (e : ThickenedMap.Iso a b) (z : a.domain.curve.N) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z :=
  (lift_contMDiff_real e).mdifferentiable (by simp) z

lemma lift_symm_mdiff (e : ThickenedMap.Iso a b) (z' : b.domain.curve.N) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm z' :=
  (lift_symm_contMDiff_real e).mdifferentiable (by simp) z'

lemma mfderiv_lift_symm_comp (e : ThickenedMap.Iso a b) (z' : b.domain.curve.N)
    (v : TangentSpace 𝓘(ℝ, ℂ) z') :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift (e.hom.lift.symm z')
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm z' v) = v := by
  have hcomp := mfderiv_comp z' (lift_mdiff e (e.hom.lift.symm z')) (lift_symm_mdiff e z')
  have hid : (⇑e.hom.lift ∘ ⇑e.hom.lift.symm) = id :=
    funext fun y => e.hom.lift.apply_symm_apply y
  have h := congrArg (fun L => L v) hcomp
  rw [hid, mfderiv_id] at h
  exact h.symm

lemma mfderiv_symm_lift_comp (e : ThickenedMap.Iso a b) (z : a.domain.curve.N)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm (e.hom.lift z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v) = v := by
  have hcomp := mfderiv_comp z (lift_symm_mdiff e (e.hom.lift z)) (lift_mdiff e z)
  have hid : (⇑e.hom.lift.symm ∘ ⇑e.hom.lift) = id :=
    funext fun y => e.hom.lift.symm_apply_apply y
  have h := congrArg (fun L => L v) hcomp
  rw [hid, mfderiv_id] at h
  exact h.symm

lemma mfderiv_lift_j (e : ThickenedMap.Iso a b) (z : a.domain.curve.N)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z (a.domain.curve.surface.j z v) =
      b.domain.curve.surface.j (e.hom.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v) := by
  have hC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z :=
    e.hom.lift.contMDiff.mdifferentiable (by simp) z
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z) := hC.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z e.hom.lift)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    have hfR := hf.restrictScalars ℝ
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr hfR
  have hEq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z =
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z).restrictScalars ℝ := hhasR.mfderiv
  rw [hEq]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.hom.lift z) vC
  exact map_smul _ Complex.I vC

lemma mfderiv_comp_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z]
    (e : ThickenedMap.Iso a b) (g : b.domain.curve.N → Z) (z : a.domain.curve.N)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (g ∘ e.hom.lift) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) g (e.hom.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v) := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) g (e.hom.lift z)
  · exact congrArg (fun L => L v) (mfderiv_comp z hg (lift_mdiff e z))
  · have hgl : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (g ∘ e.hom.lift) z := by
      intro hcomp
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ((g ∘ e.hom.lift) ∘ e.hom.lift.symm)
          (e.hom.lift z) := by
        refine MDifferentiableAt.comp (e.hom.lift z) ?_ (lift_symm_mdiff e (e.hom.lift z))
        simpa [e.hom.lift.symm_apply_apply] using hcomp
      have h2 : (g ∘ e.hom.lift) ∘ e.hom.lift.symm = g :=
        funext fun y => by simp [Function.comp_apply, e.hom.lift.apply_symm_apply]
      rw [h2] at h1
      exact hg h1
    rw [mfderiv_zero_of_not_mdifferentiableAt hgl, mfderiv_zero_of_not_mdifferentiableAt hg]
    rfl

lemma a_u_ν (e : ThickenedMap.Iso a b) (z : a.domain.curve.N) :
    a.u (a.domain.curve.ν z) = b.u (b.domain.curve.ν (e.hom.lift z)) := by
  rw [e.u_eq, e.hom.hom_ν]

lemma a_u_ν_symm (e : ThickenedMap.Iso a b) (z' : b.domain.curve.N) :
    a.u (a.domain.curve.ν (e.hom.lift.symm z')) = b.u (b.domain.curve.ν z') := by
  rw [a_u_ν e, e.hom.lift.apply_symm_apply]

def pullCover (e : ThickenedMap.Iso a b) (H : Cover b) : Cover a where
  count := H.count
  dim := H.dim
  frame := H.frame
  coord i := e.hom.lift.toHomeomorph.transPartialHomeomorph (H.coord i)
  smooth i := (H.smooth i).comp (lift_contMDiff_real e).contMDiffOn (fun _ hz => hz)
  inv i := (lift_symm_contMDiff_real e).comp_contMDiffOn (H.inv i)
  core := H.core
  isOpen := H.isOpen
  compact := H.compact
  covers z := by
    obtain ⟨i, hsrc, hcore⟩ := H.covers (e.hom.lift z)
    exact ⟨i, hsrc, hcore⟩
  center := H.center
  fits i y hy := by
    show a.u (a.domain.curve.ν (e.hom.lift.symm ((H.coord i).symm y))) ∈
      (chartAt V (H.center i)).source
    rw [a_u_ν_symm e]
    exact H.fits i y hy

def pullDir (e : ThickenedMap.Iso a b) : Directions b ≃ₗ[ℝ] Directions a where
  toFun v c := v (e.hom.hom c)
  invFun v c := v (e.hom.hom.symm c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun c => by dsimp only; rw [e.hom.hom.apply_symm_apply]
  right_inv v := funext fun c => by dsimp only; rw [e.hom.hom.symm_apply_apply]

lemma pullCover_source (e : ThickenedMap.Iso a b) (H : Cover b) (v : Directions b) :
    (pullCover e H).source (pullDir e v) = H.source v := by
  funext i j y
  change H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
      (a.u (a.domain.curve.ν (e.hom.lift.symm ((H.coord i).symm y))))
      (v (e.hom.hom (a.domain.curve.ν (e.hom.lift.symm ((H.coord i).symm y)))))) j =
    H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
      (b.u (b.domain.curve.ν ((H.coord i).symm y)))
      (v (b.domain.curve.ν ((H.coord i).symm y)))) j
  have h1 : e.hom.hom (a.domain.curve.ν (e.hom.lift.symm ((H.coord i).symm y))) =
      b.domain.curve.ν ((H.coord i).symm y) := by
    rw [e.hom.hom_ν, e.hom.lift.apply_symm_apply]
  rw [h1, a_u_ν_symm e]

def pullSec (e : ThickenedMap.Iso a b) :
    NormalizedSections J b.domain b.u ≃ₗ[ℝ] NormalizedSections J a.domain a.u where
  toFun η z v := η (e.hom.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v)
  invFun η z' v' := η (e.hom.lift.symm z') (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm z' v')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv η := funext fun z' => funext fun v' => by
    dsimp only
    rw [mfderiv_lift_symm_comp, e.hom.lift.apply_symm_apply]
  right_inv η := funext fun z => funext fun v => by
    dsimp only
    rw [mfderiv_symm_lift_comp, e.hom.lift.symm_apply_apply]

lemma form_pullSec_iff (e : ThickenedMap.Iso a b)
    (η : NormalizedSections J b.domain b.u) :
    Form a (pullSec e η) ↔ Form b η := by
  constructor
  · intro ha z'
    have hz := ha (e.hom.lift.symm z')
    obtain ⟨L, hL⟩ := hz.1
    refine ⟨⟨L.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm z').toLinearMap, ?_⟩, ?_⟩
    · funext v'
      have h1 := congrFun hL (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm z' v')
      dsimp only [pullSec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [mfderiv_lift_symm_comp, e.hom.lift.apply_symm_apply] at h1
      exact h1
    · intro v'
      have h2 := hz.2 (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm z' v')
      dsimp only [pullSec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h2
      rw [mfderiv_lift_j, mfderiv_lift_symm_comp, e.hom.lift.apply_symm_apply, a_u_ν_symm e] at h2
      exact h2
  · intro hb z
    have hz := hb (e.hom.lift z)
    obtain ⟨L, hL⟩ := hz.1
    refine ⟨⟨L.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z).toLinearMap, ?_⟩, ?_⟩
    · funext v
      exact congrFun hL (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v)
    · intro v
      dsimp only [pullSec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mfderiv_lift_j, a_u_ν e]
      exact hz.2 _

lemma pullCover_target_eqOn (e : ThickenedMap.Iso a b) (H : Cover b)
    (η : NormalizedSections J b.domain b.u) (l : Fin 2) (i : Fin H.count) (j : Fin H.dim) :
    Set.EqOn ((pullCover e H).target (pullSec e η) l i j) (H.target η l i j) (H.core i) := by
  intro y hy
  have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy)
  have hinv_mdiff : MDifferentiableAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
    ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
  have hcomp1 := mfderiv_comp y (lift_symm_mdiff e ((H.coord i).symm y)) hinv_mdiff
  have hcomp2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift (e.hom.lift.symm ((H.coord i).symm y))
      (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (e.hom.lift.symm ∘ (H.coord i).symm) y
        (EL.planeDir l)) =
      mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (EL.planeDir l) := by
    rw [congrArg (fun L => L (EL.planeDir l)) hcomp1]
    exact mfderiv_lift_symm_comp e ((H.coord i).symm y) _
  unfold Cover.target Cover.components pullCover pullSec
  dsimp only [Homeomorph.transPartialHomeomorph_symm_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  change H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
      (a.u (a.domain.curve.ν (e.hom.lift.symm ((H.coord i).symm y))))
      (η (e.hom.lift (e.hom.lift.symm ((H.coord i).symm y)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift (e.hom.lift.symm ((H.coord i).symm y))
          (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (e.hom.lift.symm ∘ (H.coord i).symm) y
            (EL.planeDir l))))) j = _
  rw [hcomp2, e.hom.lift.apply_symm_apply, a_u_ν_symm e]

lemma pullCover_sobolev_target_iff (e : ThickenedMap.Iso a b) (H : Cover b)
    (k : ℕ) (p : ℝ) (η : NormalizedSections J b.domain b.u) (l : Fin 2) :
    (pullCover e H).sobolev k p ((pullCover e H).target (pullSec e η) l) ↔
      H.sobolev k p (H.target η l) := by
  refine forall₂_congr fun i j => ?_
  have heq := pullCover_target_eqOn e H η l i j
  have hae : (pullCover e H).target (pullSec e η) l i j =ᵐ[MeasureTheory.volume.restrict (H.core i)]
      H.target η l i j := by
    filter_upwards [MeasureTheory.ae_restrict_mem (H.isOpen i).measurableSet] with y hy
    exact heq hy
  constructor
  · rintro ⟨⟨G, hG⟩, hcont⟩
    exact ⟨⟨G, (EL.hasChartWeakJet_congr hae G).mp hG⟩, hcont.congr (fun y hy => (heq hy).symm)⟩
  · rintro ⟨⟨G, hG⟩, hcont⟩
    exact ⟨⟨G, (EL.hasChartWeakJet_congr hae G).mpr hG⟩, hcont.congr heq⟩

lemma pullCover_norm_target (e : ThickenedMap.Iso a b) (H : Cover b)
    (k : ℕ) (p : ℝ) (η : NormalizedSections J b.domain b.u) (l : Fin 2) :
    (pullCover e H).norm k p ((pullCover e H).target (pullSec e η) l) =
      H.norm k p (H.target η l) := by
  unfold Cover.norm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have heq := pullCover_target_eqOn e H η l i j
  apply EL.chartSobolevNorm_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem (H.isOpen i).measurableSet] with y hy
  exact heq hy

def pullModel (e : ThickenedMap.Iso a b) {k : ℕ} {p : ℝ} (N : Model b k p) :
    Model a k p where
  order := N.order
  H := pullCover e N.H
  U := N.U
  un := N.un
  us := N.us
  uc := N.uc
  E := N.E
  en := N.en
  es := N.es
  ef := N.ef
  coeff := N.coeff
  Y := N.Y
  yn := N.yn
  ys := N.ys
  yc := N.yc
  ξ := (pullDir e).toLinearMap.comp N.ξ
  η := (pullSec e).toLinearMap.comp N.η
  source s := by
    obtain ⟨s', rfl⟩ := (pullDir e).surjective s
    constructor
    · rintro ⟨v, hv⟩
      have hv' : N.ξ v = s' := (pullDir e).injective hv
      rw [pullCover_source]
      exact (N.source s').mp ⟨v, hv'⟩
    · intro hs
      rw [pullCover_source] at hs
      obtain ⟨v, hv⟩ := (N.source s').mpr hs
      exact ⟨v, congrArg (pullDir e) hv⟩
  target s := by
    obtain ⟨s', rfl⟩ := (pullSec e).surjective s
    constructor
    · rintro ⟨w, hw⟩
      have hw' : N.η w = s' := (pullSec e).injective hw
      have hN := (N.target s').mp ⟨w, hw'⟩
      exact ⟨(form_pullSec_iff e s').mpr hN.1,
        fun l => (pullCover_sobolev_target_iff e N.H (k - 1) p s' l).mpr (hN.2 l)⟩
    · rintro ⟨hform, hsob⟩
      have hN : s' ∈ Set.range N.η := (N.target s').mpr
        ⟨(form_pullSec_iff e s').mp hform,
          fun l => (pullCover_sobolev_target_iff e N.H (k - 1) p s' l).mp (hsob l)⟩
      obtain ⟨w, hw⟩ := hN
      exact ⟨w, congrArg (pullSec e) hw⟩
  snorm v := by
    change ‖v‖ = (pullCover e N.H).norm k p ((pullCover e N.H).source (pullDir e (N.ξ v)))
    rw [pullCover_source]
    exact N.snorm v
  tnorm w := by
    change ‖w‖ = ∑ l, (pullCover e N.H).norm (k - 1) p
      ((pullCover e N.H).target (pullSec e (N.η w)) l)
    rw [N.tnorm w]
    exact Finset.sum_congr rfl fun l _ => (pullCover_norm_target e N.H (k - 1) p (N.η w) l).symm

end ModelPullback

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso
