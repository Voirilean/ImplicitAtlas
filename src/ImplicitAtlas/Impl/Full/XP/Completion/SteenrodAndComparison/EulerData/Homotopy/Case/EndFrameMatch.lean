import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndAtlasMap
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndFrameV2
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndFrameV1V2

/-!
# Canonical frame matching under `endAtlasMap`

Assembles `EndFrameV2` and `EndFrameV1V2` to prove `endFrames_match`: the pushed-forward end
frames `pushFrames (castFrames ... e_end) τ` match the canonical frames `e` of `A₀` under
`endAtlasMap`.
-/

open CategoryTheory TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section FrameMatching

variable {R : Type} [CommRing R]
  {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

local instance (priority := high) : T2Space ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨fun x y hxy => by
    have hne : (x.val : ℝ) ≠ y.val := Subtype.coe_ne_coe.mpr hxy
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        isOpen_Iio.preimage continuous_subtype_val,
        isOpen_Ioi.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show x.val < (x.val + y.val) / 2; linarith
      · show (x.val + y.val) / 2 < y.val; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : z.val < _) (hz2 : _ < z.val) => by linarith
    · refine ⟨Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        isOpen_Ioi.preimage continuous_subtype_val,
        isOpen_Iio.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show (x.val + y.val) / 2 < x.val; linarith
      · show y.val < (x.val + y.val) / 2; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : _ < z.val) (hz2 : z.val < _) => by linarith⟩

local instance (priority := high) : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space

variable {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
  {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
  (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀)
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
  (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
  (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
  (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (emb : ↥(↑S₀ : Set ι₀) ↪ κ)
  (hemb : ∀ a : ↥(↑S₀ : Set ι₀), φ (emb a) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum a.val))
  (l : HA.RelativeShuffleLeibniz R) (σ : ℤˣ)
  (Otilde : GA.OrientationSystem ↥(famZeros S) R)
  (θtilde : CylFibreComparison R S Otilde)
  (etilde : GA.OrientationIdentification (boundaryAtlas S φ hv) R Otilde)
  (hetilde : GA.CompatibleIdentification (boundaryAtlas S φ hv) R Otilde etilde)
  (Obd : GA.OrientationSystem ↥(boundaryAtlas S φ hv).boundary R)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd eb)
  (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
  (θ : FibreComparison R s₀ O)

/-- The pushed-forward end frames on `endAtlas'` match the canonical frames `e` of `A₀`
under `endAtlasMap`. -/
theorem endFrames_match
    (e : GA.OrientationIdentification A₀.toGA R O)
    (hend : IsCylEndFrame R S φ hv l t₀ σ Otilde θtilde etilde)
    (hcanon : IsCanonicalSectionFrame R s₀ A₀ l O θ e)
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀)) :
    let O_end := pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
      (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd
    let τ := endStalkEquiv S (boundaryAtlas S φ hv) hb t₀ s₀ hs₀
      (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
      (fun _ => rfl) σ Otilde θtilde etilde hetilde Obd eb heb O θ
    let e_end := pullbackFrames (endPiece S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀) (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb))
      (fun _ => rfl) Obd eb
    let e_end' := castFrames (cylDim_sub_one n r) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid' S φ hv hb t₀ ht₀ hs₀) O_end e_end
    let e_end_on_O := pushFrames (endAtlas' S φ hv hb t₀ ht₀ hs₀) e_end' τ
    let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
    ∀ (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) (x : ↥(VFC.zeros s₀))
      (y : ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end).Regular I)
      (p : GA.Foot ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).transitions ∅ I y.val
        (((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).base x))
      (p' : GA.Foot (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).transitions ∅ (φm.intervalEmb I)
        (regMap φm I y).val ((A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).base x))
      (hy : y.val ∉ ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).charts.bd I)
      (hy' : (regMap φm I y).val ∉ (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).charts.bd (φm.intervalEmb I))
      (s : O.fiber x)
      (w : GA.ObsLine ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).lab I R)
      (hmY : Set.MapsTo (regMap φm I) {y}ᶜ {regMap φm I y}ᶜ),
      HEq ((eqToHom (GA.chartLine_of_not_bd (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀)
            (φm.intervalEmb I) (regMap φm I y) hy' R)).hom
            (VA.restrictFrames A₀.toGA (↑S₀ : Set ι₀) hv₀ R O e (φm.intervalEmb I) x
              (regMap φm I y) p' s ((obsLineIso (finI φm I) R).hom w)))
          (HA.pointMap R y (regMap φm I y)
            (GA.regDim ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end) I) (regMap φm I) hmY
            ((eqToHom (GA.chartLine_of_not_bd ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end)
              I y hy R)).hom
              (VA.restrictFrames (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ)
                hv_end R O e_end_on_O I x y p s w))) := by
  intro O_end τ e_end e_end' e_end_on_O φm I x y p p' hy hy' s w hmY
  let K := φm.intervalEmb I
  let Iκ := GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I
  let Kι := GA.upSet (↑S₀ : Set ι₀) K
  let y₀ : A₀.toGA.Regular Kι := regMap φm I y
  let yE : (endAtlas' S φ hv hb t₀ ht₀ hs₀).Regular Iκ := y
  have hy₀_notbd : y₀.val ∉ A₀.toGA.charts.bd Kι := hy'
  have hyE_notbd : yE.val ∉ (endAtlas' S φ hv hb t₀ ht₀ hs₀).charts.bd Iκ := hy
  have hp₀ : GA.Foot A₀.toGA.transitions ∅ Kι y₀.val (A₀.toGA.base x) :=
    VA.restrict_foot A₀.toGA (↑S₀ : Set ι₀) hv₀ p'
  have hpE : GA.Foot (endAtlas' S φ hv hb t₀ ht₀ hs₀).transitions ∅ Iκ yE.val
      ((endAtlas' S φ hv hb t₀ ht₀ hs₀).base x) :=
    VA.restrict_foot (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ) hv_end p
  have hdimE_eq : GA.dimE (boundaryAtlas S φ hv).lab Iκ = GA.dimE A₀.toGA.lab Kι := by
    have h1 := VA.dimE_restrict (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I
    have h2 := VA.dimE_restrict A₀.toGA.lab (↑S₀ : Set ι₀) K
    exact h1.symm.trans ((dimE_eq (finI φm I)).trans h2)
  have hregDim_eq : GA.regDim A₀.toGA Kι = GA.regDim (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ := by
    show ((n : ℤ) - r + (GA.dimE A₀.toGA.lab Kι : ℤ)).toNat =
      ((n : ℤ) - r + (GA.dimE (boundaryAtlas S φ hv).lab Iκ : ℤ)).toNat
    rw [hdimE_eq]
  let wIκ : GA.ObsLine (boundaryAtlas S φ hv).lab Iκ R :=
    VA.obsReindex (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I R w
  let wKι : GA.ObsLine A₀.toGA.lab Kι R :=
    VA.obsReindex A₀.toGA.lab (↑S₀ : Set ι₀) K R ((obsLineIso (finI φm I) R).hom w)
  let v₁ : HA.pointH R y₀ (GA.regDim A₀.toGA Kι) :=
    (eqToHom (GA.chartLine_of_not_bd A₀.toGA Kι y₀ hy₀_notbd R)).hom (e Kι x y₀ hp₀ s wKι)
  let v₂_raw : HA.pointH R yE (GA.regDim (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ) :=
    (eqToHom (GA.chartLine_of_not_bd (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ yE hyE_notbd R)).hom
      (e_end_on_O Iκ x yE hpE s wIκ)
  let v₂ : HA.pointH R y₀ (GA.regDim A₀.toGA Kι) :=
    HA.relCast R (congrArg (HA.pointH R y₀) hregDim_eq.symm)
      (HA.pointMap R yE y₀ (GA.regDim (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ) (regMap φm I) hmY v₂_raw)
  let f2 := (endPiece S φ hv hb t₀ ht₀ s₀ hs₀).reg (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
    (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb)) Iκ
  let y_bd : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).Regular Iκ := f2 yE
  let ybd : GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ :=
    ⟨⟨y_bd.val.val, y_bd.property⟩, y_bd.val.property⟩
  let hIK := φm.mem_intervalEmb I
  let g_bd := endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK
  have hg_bd_open : IsOpenEmbedding g_bd :=
    endBoundaryEmbed_isOpenEmbedding A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀ I
  have hg_bd_y₀ : g_bd y₀ = ybd := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun u => u.val.val)
      ((endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).symm_apply_apply y.val)
  have hm_gbd : Set.MapsTo g_bd {y₀}ᶜ {ybd}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr (hg_bd_open.injective
      ((Set.mem_singleton_iff.mp h).trans hg_bd_y₀.symm)))
  have hregDim_end : GA.regDim (boundaryAtlas S φ hv) Iκ - 1 =
      GA.regDim (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ := by
    have h1 := GA.Impl.BoundaryExact.regDim_boundaryAtlas (boundaryAtlas S φ hv) hb Iκ
    have h2 : GA.regDim (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) Iκ =
        GA.regDim (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ := by
      have hlab : GA.dimE (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).lab Iκ =
          GA.dimE (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab Iκ := rfl
      exact congrArg Int.toNat (by rw [hlab, cylDim_sub_one n r])
    exact h1.symm.trans h2
  have hregDim_bd : GA.regDim (boundaryAtlas S φ hv) Iκ - 1 = GA.regDim A₀.toGA Kι :=
    hregDim_end.trans hregDim_eq.symm
  have hp_tilde : GA.Foot (boundaryAtlas S φ hv).transitions ∅ Iκ ybd.val.val
      ((boundaryAtlas S φ hv).base (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val) := by
    have hp_bd := (endFoot_iff S φ hv hb t₀ ∅ Iκ yE.val _).mp hpE
    exact ⟨hp_bd.1, hp_bd.2.1, congrArg Subtype.val hp_bd.2.2⟩
  let f3 : C((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).Regular Iκ,
      GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ) :=
    ⟨(GA.Impl.BoundaryExact.edgeSwap (boundaryAtlas S φ hv) hb Iκ).symm,
      (GA.Impl.BoundaryExact.edgeSwap (boundaryAtlas S φ hv) hb Iκ).symm.continuous⟩
  have hfm2 : Set.MapsTo f2 {yE}ᶜ {y_bd}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr
      ((endPiece S φ hv hb t₀ ht₀ s₀ hs₀).reg_injective (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
        (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb)) Iκ (Set.mem_singleton_iff.mp h)))
  have hfm3 : Set.MapsTo f3 {y_bd}ᶜ {ybd}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr
      ((GA.Impl.BoundaryExact.edgeSwap (boundaryAtlas S φ hv) hb Iκ).symm.injective
        (Set.mem_singleton_iff.mp h)))
  have hcomp_bd : g_bd.comp (regMap φm I) = f3.comp f2 := ContinuousMap.ext fun z => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun u => u.val.val)
      ((endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).symm_apply_apply z.val)
  let t_tilde : Otilde.fiber (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val :=
    (GA.boundaryFiber (boundaryAtlas S φ hv) hb Otilde Obd etilde hetilde eb heb
      (endIncl S φ hv t₀ ht₀ s₀ hs₀ x)).symm
      ((pullbackStalkEquiv (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd.openModule x).symm
        ((τ x).symm s))
  have ht_tilde_θ : θtilde (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val t_tilde =
      ((σ⁻¹ : ℤˣ) : ℤ) • θ x s :=
    endStalkEquiv_symm_theta S (boundaryAtlas S φ hv) hb t₀ hs₀
      (fun z => (endIncl S φ hv t₀ ht₀ s₀ hs₀ z).property)
      (endIncl S φ hv t₀ ht₀ s₀ hs₀).continuous
      (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
      σ Otilde θtilde etilde hetilde Obd eb heb O θ x s
  have hv2_bd : HA.pointMap R y₀ ybd (GA.regDim A₀.toGA Kι) g_bd hm_gbd v₂ =
      HA.relCast R (congrArg (HA.pointH R ybd) hregDim_bd)
        ((eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) Iκ ybd.val ybd.property R)).hom
          (etilde Iκ (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val ybd.val hp_tilde t_tilde wIκ)) := by
    have h1 := pointMap_comp_relCast (R := R) (regMap φm I) g_bd f2 f3 hcomp_bd
      yE y₀ y_bd ybd hmY hm_gbd hfm2 hfm3 hregDim_eq.symm v₂_raw
    have h2 := piece_cast_push_edge_cancel (R := R) (boundaryAtlas S φ hv) hb
      (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid' S φ hv hb t₀ ht₀ hs₀)
      (cylDim_sub_one n r) (endPiece S φ hv hb t₀ ht₀ s₀ hs₀) (fun _ => rfl)
      Otilde etilde hetilde Obd eb heb O τ Iκ x yE hpE hyE_notbd s wIκ
      hfm2 hfm3 hregDim_end hp_tilde
    refine h1.trans ((congrArg (HA.relCast R (congrArg (HA.pointH R ybd) hregDim_eq.symm)) h2).trans ?_)
    have hrel_comp2 : ∀ {k₁ k₂ k₃ : ℕ} (ha : k₁ = k₂) (hb' : k₂ = k₃) (hc : k₁ = k₃)
        (u : HA.pointH R ybd k₁),
        HA.relCast R (congrArg (HA.pointH R ybd) hb')
          (HA.relCast R (congrArg (HA.pointH R ybd) ha) u) =
          HA.relCast R (congrArg (HA.pointH R ybd) hc) u := by
      rintro k₁ _ _ rfl rfl _ u; rfl
    exact hrel_comp2 hregDim_end hregDim_eq.symm hregDim_bd _
  have hmObs : Set.MapsTo (⟨obsUpEquiv A₀ S₀ φ emb hemb hIK,
        (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩ :
        C(GA.E (boundaryAtlas S φ hv).lab Iκ, GA.E A₀.toGA.lab Kι))
      {(0 : GA.E (boundaryAtlas S φ hv).lab Iκ)}ᶜ {(0 : GA.E A₀.toGA.lab Kι)}ᶜ :=
    fun v hv0 h0 => hv0 (Set.mem_singleton_iff.mpr
      ((obsUpEquiv A₀ S₀ φ emb hemb hIK).map_eq_zero_iff.mp (Set.mem_singleton_iff.mp h0)))
  have hw_eq := endObs_pointMap_eq A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀ I w
  have hv12 : v₁ = v₂ :=
    endFrames_v1_eq_v2 A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb l σ
      Otilde θtilde etilde O θ e hend hcanon I K hIK hg_bd_open x y₀ ybd hg_bd_y₀ hm_gbd
      hp₀ hy₀_notbd hp_tilde hdimE_eq hregDim_bd s wIκ wKι hmObs hw_eq v₂ t_tilde ht_tilde_θ hv2_bd
  have h1_heq : HEq
      ((eqToHom (GA.chartLine_of_not_bd (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀) K y₀ hy' R)).hom
        (VA.restrictFrames A₀.toGA (↑S₀ : Set ι₀) hv₀ R O e K x y₀ p' s
          ((obsLineIso (finI φm I) R).hom w))) v₁ := by
    change HEq
      ((eqToHom (GA.chartLine_of_not_bd (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀) K y₀ hy' R)).hom
        ((eqToIso (VA.chartLine_restrict A₀.toGA (↑S₀ : Set ι₀) hv₀ R K y₀)).toLinearEquiv.symm
          (e Kι x y₀ hp₀ s wKι)))
      ((eqToHom (GA.chartLine_of_not_bd A₀.toGA Kι y₀ hy₀_notbd R)).hom (e Kι x y₀ hp₀ s wKι))
    have haux : ∀ {M₁ M₂ N₁ N₂ : ModuleCat.{0} R} (e₁ : M₁ = M₂) (e₂ : M₁ = N₁) (e₃ : M₂ = N₂)
        (u : M₂), HEq ((eqToHom e₂).hom ((eqToIso e₁).toLinearEquiv.symm u)) ((eqToHom e₃).hom u) := by
      rintro M₁ _ _ _ rfl rfl rfl u; exact HEq.rfl
    exact haux (VA.chartLine_restrict A₀.toGA (↑S₀ : Set ι₀) hv₀ R K y₀) _ _ _
  have h2_heq : HEq
      ((eqToHom (GA.chartLine_of_not_bd ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end) I y hy R)).hom
        (VA.restrictFrames (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ) hv_end
          R O e_end_on_O I x y p s w)) v₂_raw := by
    change HEq
      ((eqToHom (GA.chartLine_of_not_bd ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end) I y hy R)).hom
        ((eqToIso (VA.chartLine_restrict (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ)
          hv_end R I y)).toLinearEquiv.symm (e_end_on_O Iκ x yE hpE s wIκ)))
      ((eqToHom (GA.chartLine_of_not_bd (endAtlas' S φ hv hb t₀ ht₀ hs₀) Iκ yE hyE_notbd R)).hom
        (e_end_on_O Iκ x yE hpE s wIκ))
    have haux : ∀ {M₁ M₂ N₁ N₂ : ModuleCat.{0} R} (e₁ : M₁ = M₂) (e₂ : M₁ = N₁) (e₃ : M₂ = N₂)
        (u : M₂), HEq ((eqToHom e₂).hom ((eqToIso e₁).toLinearEquiv.symm u)) ((eqToHom e₃).hom u) := by
      rintro M₁ _ _ _ rfl rfl rfl u; exact HEq.rfl
    exact haux (VA.chartLine_restrict (endAtlas' S φ hv hb t₀ ht₀ hs₀) _ hv_end R I y) _ _ _
  have hpm_heq : HEq
      (HA.pointMap R y y₀ (GA.regDim ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end) I)
        (regMap φm I) hmY
        ((eqToHom (GA.chartLine_of_not_bd ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end) I y hy R)).hom
          (VA.restrictFrames (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ) hv_end
            R O e_end_on_O I x y p s w)))
      v₂ := by
    have hd := VA.regDim_restrict (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ) hv_end I
    have haux : ∀ {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃)
        (u₁ : HA.pointH R y m₁) (u₂ : HA.pointH R y m₂),
        HEq u₁ u₂ →
        HEq (HA.pointMap R y y₀ m₁ (regMap φm I) hmY u₁)
            (HA.relCast R (congrArg (HA.pointH R y₀) h2) (HA.pointMap R y y₀ m₂ (regMap φm I) hmY u₂)) := by
      rintro m₁ _ _ rfl rfl u₁ u₂ hu; obtain rfl := eq_of_heq hu; exact HEq.rfl
    exact haux hd hregDim_eq.symm _ _ h2_heq
  exact h1_heq.trans ((heq_of_eq hv12).trans hpm_heq.symm)

end FrameMatching

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
