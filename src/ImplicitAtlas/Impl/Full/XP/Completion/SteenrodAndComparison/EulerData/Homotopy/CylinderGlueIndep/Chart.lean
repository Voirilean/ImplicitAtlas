import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends

/-! Interior charts of the cylinder `B × [0,1]`, and the thickened equation (5.3.1) read in them. -/

noncomputable section
open Bundle TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO glueO_old glueO_new resO_glueO nrmO_glueO glueO_res_nrm)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends
  (triv_famEq)

/-- The coordinate of an interval chart, as a linear map. -/
def singleL : ℝ →ₗ[ℝ] VFC.Rn 1 where
  toFun a := EuclideanSpace.single (0 : Fin 1) a
  map_add' a b := by
    ext i
    fin_cases i
    simp
  map_smul' c a := by
    ext i
    fin_cases i
    simp

theorem single_apply_zero (a : ℝ) : (EuclideanSpace.single (0 : Fin 1) a : VFC.Rn 1) 0 = a := by
  simp

/-- The interior chart of `[0,1]` centred at `t₀`. -/
def iccChart (t₀ : Set.Icc (0 : ℝ) 1) :
    PartialHomeomorph (Set.Icc (0 : ℝ) 1) (VFC.Rn 1) where
  toFun t := EuclideanSpace.single (0 : Fin 1) ((t : ℝ) - (t₀ : ℝ))
  invFun v := Set.projIcc 0 1 zero_le_one ((t₀ : ℝ) + v 0)
  source := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  target := {v | 0 < (t₀ : ℝ) + v 0 ∧ (t₀ : ℝ) + v 0 < 1}
  map_source' t ht := by
    simp only [Set.mem_setOf_eq, single_apply_zero, add_sub_cancel]
    exact ht
  map_target' v hv := by
    change 0 < ((Set.projIcc (0 : ℝ) 1 zero_le_one ((t₀ : ℝ) + v 0) :
        Set.Icc (0 : ℝ) 1) : ℝ) ∧
      ((Set.projIcc (0 : ℝ) 1 zero_le_one ((t₀ : ℝ) + v 0) : Set.Icc (0 : ℝ) 1) : ℝ) < 1
    rw [Set.projIcc_of_mem zero_le_one ⟨hv.1.le, hv.2.le⟩]
    exact hv
  left_inv' t _ := by
    simp only [single_apply_zero, add_sub_cancel, Set.projIcc_val]
  right_inv' v hv := by
    change EuclideanSpace.single (0 : Fin 1)
      (((Set.projIcc (0 : ℝ) 1 zero_le_one ((t₀ : ℝ) + v 0) : Set.Icc (0 : ℝ) 1) : ℝ) - t₀) = v
    rw [Set.projIcc_of_mem zero_le_one ⟨hv.1.le, hv.2.le⟩]
    ext i
    fin_cases i
    show (EuclideanSpace.single (0 : Fin 1) ((t₀ : ℝ) + v 0 - t₀) : VFC.Rn 1) 0 = v 0
    rw [single_apply_zero, add_sub_cancel_left]
  open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  open_target := by
    have h : Continuous fun v : VFC.Rn 1 => (t₀ : ℝ) + v 0 :=
      continuous_const.add (EuclideanSpace.proj (0 : Fin 1)).continuous
    exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)
  continuousOn_toFun :=
    (singleL.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.sub continuous_const)).continuousOn
  continuousOn_invFun :=
    ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
      (continuous_const.add (EuclideanSpace.proj (0 : Fin 1)).continuous)).continuousOn

theorem singleL_apply_zero (a : ℝ) : singleL a 0 = a := single_apply_zero a

theorem iccExt (t₀ q : Set.Icc (0 : ℝ) 1) (h : (t₀ : ℝ) < 1) :
    extChartAt (𝓡∂ 1) t₀ q = EuclideanSpace.single (0 : Fin 1) (q : ℝ) := by
  rw [extChartAt_coe]
  show (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) t₀ q) = _
  rw [show chartAt (EuclideanHalfSpace 1) t₀ = IccLeftChart (0 : ℝ) 1 from if_pos h]
  ext i
  fin_cases i
  show (q : ℝ) - 0 = (EuclideanSpace.single (0 : Fin 1) (q : ℝ) : VFC.Rn 1) 0
  rw [single_apply_zero, sub_zero]

theorem iccSymm (s : VFC.Rn 1) (h0 : 0 < s 0) (h1 : s 0 < 1) :
    s ∈ (extChartAt (𝓡∂ 1) cylBot).target ∧
      (extChartAt (𝓡∂ 1) cylBot).symm s = Set.projIcc 0 1 zero_le_one (s 0) := by
  set q := Set.projIcc (0 : ℝ) 1 zero_le_one (s 0) with hq
  have hqv : (q : ℝ) = s 0 := by rw [hq, Set.projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]
  have hb : ((cylBot : Set.Icc (0 : ℝ) 1) : ℝ) < 1 := show (0 : ℝ) < 1 from zero_lt_one
  have hsrc : q ∈ (extChartAt (𝓡∂ 1) cylBot).source := by
    rw [extChartAt_source]
    rw [show chartAt (EuclideanHalfSpace 1) cylBot = IccLeftChart (0 : ℝ) 1 from if_pos hb]
    show (q : ℝ) < 1
    rw [hqv]
    exact h1
  have he : extChartAt (𝓡∂ 1) cylBot q = s := by
    rw [iccExt cylBot q hb, hqv]
    ext i
    fin_cases i
    exact single_apply_zero _
  have hm := (extChartAt (𝓡∂ 1) cylBot).map_source hsrc
  have hl := (extChartAt (𝓡∂ 1) cylBot).left_inv hsrc
  rw [he] at hm hl
  exact ⟨hm, hl⟩

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

/-- The interior chart of the cylinder centred at `x`. -/
def cylChart (x : B × Set.Icc (0 : ℝ) 1) :
    PartialHomeomorph (B × Set.Icc (0 : ℝ) 1) (VFC.Rn n × VFC.Rn 1) :=
  ((chartAt (VFC.Rn n) x.1).trans
    (Homeomorph.addRight (-(chartAt (VFC.Rn n) x.1 x.1))).toPartialHomeomorph).prod
    (iccChart x.2)

theorem cylChart_apply (x p : B × Set.Icc (0 : ℝ) 1) :
    cylChart (n := n) x p = (chartAt (VFC.Rn n) x.1 p.1 - chartAt (VFC.Rn n) x.1 x.1,
      EuclideanSpace.single (0 : Fin 1) ((p.2 : ℝ) - (x.2 : ℝ))) := by
  show (chartAt (VFC.Rn n) x.1 p.1 + -(chartAt (VFC.Rn n) x.1 x.1), (iccChart x.2) p.2) = _
  rw [← sub_eq_add_neg]
  rfl

theorem cylChart_symm_apply (x : B × Set.Icc (0 : ℝ) 1) (w : VFC.Rn n × VFC.Rn 1) :
    (cylChart (n := n) x).symm w =
      ((chartAt (VFC.Rn n) x.1).symm (w.1 + chartAt (VFC.Rn n) x.1 x.1),
        Set.projIcc 0 1 zero_le_one ((x.2 : ℝ) + w.2 0)) := by
  show ((chartAt (VFC.Rn n) x.1).symm (w.1 + -(-(chartAt (VFC.Rn n) x.1 x.1))),
    (iccChart x.2).symm w.2) = _
  rw [neg_neg]
  rfl

theorem cylChart_source (x : B × Set.Icc (0 : ℝ) 1) :
    (cylChart (n := n) x).source =
      (chartAt (VFC.Rn n) x.1).source ×ˢ (iccChart x.2).source := by
  simp [cylChart]

theorem cylChart_target_mem (x : B × Set.Icc (0 : ℝ) 1) (w : VFC.Rn n × VFC.Rn 1)
    (hw : w ∈ (cylChart (n := n) x).target) :
    w.1 + chartAt (VFC.Rn n) x.1 x.1 ∈ (chartAt (VFC.Rn n) x.1).target ∧
      0 < (x.2 : ℝ) + w.2 0 ∧ (x.2 : ℝ) + w.2 0 < 1 := by
  refine ⟨?_, (show w.2 ∈ (iccChart x.2).target from hw.2)⟩
  have h := hw.1.2
  change w.1 + -(-(chartAt (VFC.Rn n) x.1 x.1)) ∈ (chartAt (VFC.Rn n) x.1).target at h
  rwa [neg_neg] at h

theorem cylChart_self (x : B × Set.Icc (0 : ℝ) 1) : cylChart (n := n) x x = 0 := by
  rw [cylChart_apply, sub_self, sub_self]
  refine Prod.ext rfl ?_
  exact map_zero singleL

theorem mem_cylChart_source (x : B × Set.Icc (0 : ℝ) 1) (h0 : 0 < (x.2 : ℝ))
    (h1 : (x.2 : ℝ) < 1) : x ∈ (cylChart (n := n) x).source := by
  rw [cylChart_source]
  exact ⟨mem_chart_source _ x.1, h0, h1⟩

theorem cylChart_symm_zero (x : B × Set.Icc (0 : ℝ) 1) (h0 : 0 < (x.2 : ℝ))
    (h1 : (x.2 : ℝ) < 1) : (cylChart (n := n) x).symm 0 = x := by
  have h := (cylChart (n := n) x).left_inv (mem_cylChart_source x h0 h1)
  rwa [cylChart_self] at h

theorem zero_mem_cylChart_target (x : B × Set.Icc (0 : ℝ) 1) (h0 : 0 < (x.2 : ℝ))
    (h1 : (x.2 : ℝ) < 1) : (0 : VFC.Rn n × VFC.Rn 1) ∈ (cylChart (n := n) x).target := by
  have h := (cylChart (n := n) x).map_source (mem_cylChart_source x h0 h1)
  rwa [cylChart_self] at h

theorem contMDiffAt_cylChart_symm (x : B × Set.Icc (0 : ℝ) 1) (w : VFC.Rn n × VFC.Rn 1)
    (hw : w ∈ (cylChart (n := n) x).target) :
    ContMDiffAt 𝓘(ℝ, VFC.Rn n × VFC.Rn 1) (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ∞
      (cylChart (n := n) x).symm w := by
  have e : ⇑(cylChart (n := n) x).symm = fun w =>
      ((chartAt (VFC.Rn n) x.1).symm (w.1 + chartAt (VFC.Rn n) x.1 x.1),
        Set.projIcc 0 1 zero_le_one ((x.2 : ℝ) + w.2 0)) := funext (cylChart_symm_apply x)
  obtain ⟨h1, h2, h3⟩ := cylChart_target_mem x w hw
  rw [e]
  refine ContMDiffAt.prod_mk ?_ ?_
  · have hA : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (chartAt (VFC.Rn n) x.1).symm
        (w.1 + chartAt (VFC.Rn n) x.1 x.1) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt (VFC.Rn n) x.1).open_target.mem_nhds h1)
    have hB : ContDiff ℝ ∞ fun w : VFC.Rn n × VFC.Rn 1 => w.1 + chartAt (VFC.Rn n) x.1 x.1 :=
      contDiff_fst.add contDiff_const
    exact hA.comp w hB.contMDiff.contMDiffAt
  · have hA : ContMDiffAt 𝓘(ℝ, VFC.Rn 1) (𝓡∂ 1) ∞ (extChartAt (𝓡∂ 1) cylBot).symm
        (singleL ((x.2 : ℝ) + w.2 0)) := by
      refine (contMDiffOn_extChartAt_symm (I := 𝓡∂ 1) (n := ∞) cylBot).contMDiffAt ?_
      have hopen : IsOpen {v : VFC.Rn 1 | 0 < v 0 ∧ v 0 < 1} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun v hv => (iccSymm v hv.1 hv.2).1
      show 0 < singleL ((x.2 : ℝ) + w.2 0) 0 ∧ singleL ((x.2 : ℝ) + w.2 0) 0 < 1
      rw [singleL_apply_zero]
      exact ⟨h2, h3⟩
    have hp : ContDiff ℝ ∞ fun w : VFC.Rn n × VFC.Rn 1 => w.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
    have hB : ContDiff ℝ ∞ fun w : VFC.Rn n × VFC.Rn 1 => singleL ((x.2 : ℝ) + w.2 0) :=
      singleL.toContinuousLinearMap.contDiff.comp (contDiff_const.add hp)
    refine (hA.comp w hB.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    have hopen : IsOpen {w' : VFC.Rn n × VFC.Rn 1 |
        0 < (x.2 : ℝ) + w'.2 0 ∧ (x.2 : ℝ) + w'.2 0 < 1} :=
      (isOpen_lt continuous_const (continuous_const.add hp.continuous)).inter
        (isOpen_lt (continuous_const.add hp.continuous) continuous_const)
    have hev : ∀ᶠ w' : VFC.Rn n × VFC.Rn 1 in 𝓝 w,
        0 < (x.2 : ℝ) + w'.2 0 ∧ (x.2 : ℝ) + w'.2 0 < 1 := hopen.mem_nhds ⟨h2, h3⟩
    filter_upwards [hev] with w' hw'
    have h := (iccSymm (singleL ((x.2 : ℝ) + w'.2 0)) (by rw [singleL_apply_zero]; exact hw'.1)
      (by rw [singleL_apply_zero]; exact hw'.2)).2
    rw [singleL_apply_zero] at h
    exact h.symm

variable {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-- The equation (5.3.1) in the interior chart at `x` and the trivialization of `E` at `x`. -/
def cylEq (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1)
    (q : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H) : VFC.Rn r :=
  (trivializationAt (VFC.Rn r) E x.1
    (TotalSpace.mk' (VFC.Rn r) ((cylChart (n := n) x).symm q.1).1
      (famEq S φ H ((cylChart (n := n) x).symm q.1) q.2 :
        E ((cylChart (n := n) x).symm q.1).1))).2

/-- The domain of `cylEq`. -/
def cylDom (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1) :
    Set ((VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H) :=
  {q | q.1 ∈ (cylChart (n := n) x).target ∧
    ((cylChart (n := n) x).symm q.1).1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
    ∀ a ∈ H, (cylChart (n := n) x).symm q.1 ∈ (φ a).V}

theorem isOpen_cylDom (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1) :
    IsOpen (cylDom (E := E) φ H x) := by
  let W : Set (B × Set.Icc (0 : ℝ) 1) :=
    Prod.fst ⁻¹' (trivializationAt (VFC.Rn r) E x.1).baseSet ∩ ⋂ a ∈ H, (φ a).V
  have hW : IsOpen W :=
    ((trivializationAt (VFC.Rn r) E x.1).open_baseSet.preimage continuous_fst).inter
      (isOpen_biInter_finset fun a _ => (φ a).isOpen_V)
  have hc : ContinuousOn
      (fun q : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H => (cylChart (n := n) x).symm q.1)
      (Prod.fst ⁻¹' (cylChart (n := n) x).target) :=
    (cylChart (n := n) x).continuousOn_symm.comp continuous_fst.continuousOn fun _ h => h
  have h := hc.isOpen_inter_preimage
    ((cylChart (n := n) x).open_target.preimage continuous_fst) hW
  have e : cylDom (E := E) φ H x = Prod.fst ⁻¹' (cylChart (n := n) x).target ∩
      (fun q : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H => (cylChart (n := n) x).symm q.1) ⁻¹'
        W := by
    ext q
    simp only [cylDom, W, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter]
  rw [e]
  exact h

theorem contDiffOn_cylEq (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (cylEq S φ H x) (cylDom (E := E) φ H x) := by
  intro q₀ hq₀
  refine ContDiffAt.contDiffWithinAt ?_
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  set p₀ := (cylChart (n := n) x).symm q₀.1 with hp₀
  set T := trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) x with hT
  have hpT : p₀ ∈ T.baseSet := hq₀.2.1
  have h1 : ContMDiffAt ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) H))
      𝓘(ℝ, VFC.Rn r) ∞
      (fun p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H => (T ⟨p.1, S p.1⟩).2)
      (p₀, q₀.2) := by
    have hmem : (⟨p₀, S p₀⟩ : TotalSpace (VFC.Rn r)
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))) ∈ T.source := by
      rw [Trivialization.mem_source]
      exact hpT
    have hsec : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun y => (⟨y, S y⟩ : TotalSpace (VFC.Rn r)
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))) p₀ := S.contMDiff p₀
    have h3 : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ, VFC.Rn r) ∞
        (fun y => (T ⟨y, S y⟩).2) p₀ :=
      ((T.contMDiffAt_iff (IB := 𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (f := fun y => (⟨y, S y⟩ : TotalSpace (VFC.Rn r)
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))) hmem).1 hsec).2
    have h4 := h3.comp (p₀, q₀.2)
      (contMDiffAt_fst : ContMDiffAt
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) H))
        (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ∞
        (Prod.fst : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H → B × Set.Icc (0 : ℝ) 1)
        (p₀, q₀.2))
    exact h4
  have h2 : ∀ a : ↥H, ContMDiffAt
      ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) H)) 𝓘(ℝ, VFC.Rn r) ∞
      (fun p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H =>
        (T ⟨p.1, (φ a.val).L p.1 (p.2 a)⟩).2) (p₀, q₀.2) := by
    intro a
    have hopen : IsOpen {p : (B × Set.Icc (0 : ℝ) 1) × VFC.Rn (φ a.val).dim |
        p.1 ∈ (φ a.val).V} := (φ a.val).isOpen_V.preimage continuous_fst
    have hL := (φ a.val).smooth.contMDiffAt
      (hopen.mem_nhds (show (p₀, q₀.2 a) ∈ _ from hq₀.2.2 _ a.2))
    have hmem : (⟨p₀, (φ a.val).L p₀ (q₀.2 a)⟩ : TotalSpace (VFC.Rn r)
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))) ∈ T.source := by
      rw [Trivialization.mem_source]
      exact hpT
    have hc : ContMDiffAt
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn (φ a.val).dim)) 𝓘(ℝ, VFC.Rn r) ∞
        (fun p : (B × Set.Icc (0 : ℝ) 1) × VFC.Rn (φ a.val).dim =>
          (T ⟨p.1, (φ a.val).L p.1 p.2⟩).2) (p₀, q₀.2 a) :=
      ((T.contMDiffAt_iff (IB := 𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (f := fun p : (B × Set.Icc (0 : ℝ) 1) × VFC.Rn (φ a.val).dim =>
          (⟨p.1, (φ a.val).L p.1 p.2⟩ : TotalSpace (VFC.Rn r)
            (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))) hmem).1 hL).2
    have hpr : ContMDiffAt
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) H))
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn (φ a.val).dim)) ∞
        (fun p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H => (p.1, p.2 a)) (p₀, q₀.2) :=
      contMDiffAt_fst.prod_mk
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun b : ↥H => VFC.Rn (φ b.val).dim)
          a).contMDiff.contMDiffAt).comp (p₀, q₀.2) contMDiffAt_snd)
    have h4 := hc.comp (p₀, q₀.2) hpr
    exact h4
  have hg := h1.add (contMDiffAt_finset_sum (t := Finset.univ) fun a _ => h2 a)
  have hF : ContMDiffAt ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) H))
      𝓘(ℝ, VFC.Rn r) ∞
      (fun p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H =>
        (T ⟨p.1, famEq S φ H p.1 p.2⟩).2) (p₀, q₀.2) := by
    refine hg.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H in 𝓝 (p₀, q₀.2),
        p.1 ∈ T.baseSet :=
      (continuous_fst.tendsto (p₀, q₀.2)).eventually (T.open_baseSet.mem_nhds hpT)
    filter_upwards [hn] with p hp
    exact triv_famEq S φ H x p.1 hp p.2
  have hmap : ContMDiffAt 𝓘(ℝ, (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H)
      ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) H)) ∞
      (fun q : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H =>
        ((cylChart (n := n) x).symm q.1, q.2)) q₀ := by
    have ha : ContDiff ℝ ∞ (Prod.fst : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H → _) :=
      contDiff_fst
    have hb : ContDiff ℝ ∞ (Prod.snd : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H → _) :=
      contDiff_snd
    exact ((contMDiffAt_cylChart_symm x q₀.1 hq₀.1).comp q₀ ha.contMDiff.contMDiffAt).prod_mk
      hb.contMDiff.contMDiffAt
  have hq : (p₀, q₀.2) = (fun q : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H =>
      ((cylChart (n := n) x).symm q.1, q.2)) q₀ := rfl
  rw [hq] at hF
  have h4 := hF.comp q₀ hmap
  exact contMDiffAt_iff_contDiffAt.1 h4

theorem cylEq_eq_zero_iff (H : Finset ι) (x p : B × Set.Icc (0 : ℝ) 1)
    (a : Obs (famDim φ) H) (hp : p ∈ (cylChart (n := n) x).source)
    (hb : p.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet) :
    cylEq S φ H x (cylChart (n := n) x p, a) = 0 ↔ famEq S φ H p a = 0 := by
  have h : cylEq S φ H x (cylChart (n := n) x p, a) =
      (trivializationAt (VFC.Rn r) E x.1
        (TotalSpace.mk' (VFC.Rn r) p.1 (famEq S φ H p a : E p.1))).2 := by
    unfold cylEq
    dsimp only
    rw [(cylChart (n := n) x).left_inv hp]
  rw [h]
  exact ((trivializationAt (VFC.Rn r) E x.1).continuousLinearEquivAt ℝ p.1 hb).map_eq_zero_iff

theorem famEq_glueO {I J : Finset ι} (h : I ⊆ J) (p : B × Set.Icc (0 : ℝ) 1)
    (a : Obs (famDim φ) I) :
    famEq S φ J p (glueO I J (a, 0)) = famEq S φ I p a := by
  classical
  unfold famEq
  congr 1
  let g : ι → CylBundle (E := E) 𝓘(ℝ, VFC.Rn n) p :=
    fun i => if hi : i ∈ I then (φ i).L p (a ⟨i, hi⟩) else 0
  have hJ : ∀ i : ↥J, (φ i.val).L p (glueO I J (a, 0) i) = g i.val := by
    intro i
    by_cases hi : i.val ∈ I
    · rw [glueO_old _ i hi]
      simp only [g, dif_pos hi]
    · rw [glueO_new _ i hi]
      simp only [g, dif_neg hi]
      exact map_zero ((φ i.val).L p)
  have hI : ∀ i : ↥I, (φ i.val).L p (a i) = g i.val := fun i => by
    simp only [g, dif_pos i.property]
  rw [Finset.sum_congr rfl fun i _ => hJ i, Finset.sum_congr rfl fun i _ => hI i,
    Finset.sum_coe_sort J g, Finset.sum_coe_sort I g]
  exact (Finset.sum_subset h fun i _ hi => dif_neg hi).symm

/-! ### Regularity at an interior point -/

theorem extChart_formula (x q : B × Set.Icc (0 : ℝ) 1) (h1 : (x.2 : ℝ) < 1) :
    extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x q =
      (chartAt (VFC.Rn n) x.1 q.1, EuclideanSpace.single (0 : Fin 1) (q.2 : ℝ)) := by
  rw [extChartAt_prod]
  show (extChartAt 𝓘(ℝ, VFC.Rn n) x.1 q.1, extChartAt (𝓡∂ 1) x.2 q.2) = _
  refine Prod.ext (by simp) ?_
  rw [extChartAt_coe]
  show (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) x.2 q.2) = _
  rw [show chartAt (EuclideanHalfSpace 1) x.2 = IccLeftChart (0 : ℝ) 1 from if_pos h1]
  ext i
  fin_cases i
  show (q.2 : ℝ) - 0 = (EuclideanSpace.single (0 : Fin 1) (q.2 : ℝ) : VFC.Rn 1) 0
  rw [single_apply_zero, sub_zero]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem surjective_fderiv_cylEq (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1)
    (h0 : 0 < (x.2 : ℝ)) (h1 : (x.2 : ℝ) < 1) (y : ↥(famRegular S φ H))
    (hy : y.val.val = (x, 0)) :
    Function.Surjective (fderiv ℝ (cylEq S φ H x) (0, 0)) := by
  have hV : ∀ a ∈ H, x ∈ (φ a).V := by
    intro a ha
    have h := y.val.property.1 a ha
    rwa [hy] at h
  have hD : ((0 : VFC.Rn n × VFC.Rn 1), (0 : Obs (famDim φ) H)) ∈ cylDom (E := E) φ H x := by
    refine ⟨zero_mem_cylChart_target x h0 h1, ?_, fun a ha => ?_⟩
    · show ((cylChart (n := n) x).symm 0).1 ∈ _
      rw [cylChart_symm_zero x h0 h1]
      exact FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.1
    · show (cylChart (n := n) x).symm 0 ∈ _
      rw [cylChart_symm_zero x h0 h1]
      exact hV a ha
  have hg : HasFDerivAt (cylEq S φ H x) (fderiv ℝ (cylEq S φ H x) (0, 0)) (0, 0) :=
    (((contDiffOn_cylEq S φ H x).contDiffAt ((isOpen_cylDom φ H x).mem_nhds hD)).differentiableAt
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
  set ux := extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x x with hux
  have hrange : Set.range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ∈ 𝓝 ux := by
    have hsub : {u : VFC.Rn n × EuclideanSpace ℝ (Fin 1) | 0 < u.2 0} ⊆
        Set.range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) := by
      intro u hu
      rw [ModelWithCorners.range_prod]
      exact ⟨⟨u.1, rfl⟩, ⟨⟨u.2, le_of_lt hu⟩, rfl⟩⟩
    have hopen : IsOpen {u : VFC.Rn n × EuclideanSpace ℝ (Fin 1) | 0 < u.2 0} :=
      isOpen_lt continuous_const
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) hsub
    show 0 < ux.2 0
    rw [hux, extChart_formula x x h1]
    show 0 < (EuclideanSpace.single (0 : Fin 1) (x.2 : ℝ) : VFC.Rn 1) 0
    rw [single_apply_zero]
    exact h0
  have hint : (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).target ∈ 𝓝 ux := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x
    rwa [nhdsWithin_eq_nhds.2 hrange] at h
  have hsymm : ContinuousAt (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).symm ux :=
    continuousAt_extChartAt_symm x
  have hnb : (cylChart (n := n) x).source ∈
      𝓝 ((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).symm ux) := by
    rw [hux, extChartAt_to_inv]
    exact (cylChart (n := n) x).open_source.mem_nhds (mem_cylChart_source x h0 h1)
  have hev : ∀ᶠ u in 𝓝 ux, (cylChart (n := n) x).symm (u - ux) =
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).symm u := by
    filter_upwards [hint, hsymm.preimage_mem_nhds hnb] with u hu hp
    set p := (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).symm u with hpdef
    have h2 : extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x p = u :=
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).right_inv hu
    have h3 : cylChart (n := n) x p = u - ux := by
      rw [← h2, hux, extChart_formula x p h1, extChart_formula x x h1, cylChart_apply]
      refine Prod.ext rfl ?_
      exact map_sub singleL (p.2 : ℝ) (x.2 : ℝ)
    rw [← h3]
    exact (cylChart (n := n) x).left_inv hp
  have hl : HasFDerivAt (localEquation S φ H x) (fderiv ℝ (cylEq S φ H x) (0, 0))
      (ux, (0 : Obs (famDim φ) H)) := by
    have hshift : HasFDerivAt
        (fun p : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H => (p.1 - ux, p.2))
        (ContinuousLinearMap.id ℝ ((VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H)) (ux, 0) := by
      rw [← ContinuousLinearMap.fst_prod_snd]
      exact (hasFDerivAt_fst.sub_const ux).prod hasFDerivAt_snd
    have hg' : HasFDerivAt (cylEq S φ H x) (fderiv ℝ (cylEq S φ H x) (0, 0))
        ((fun p : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H => (p.1 - ux, p.2)) (ux, 0)) := by
      show HasFDerivAt _ _ (ux - ux, 0)
      rw [sub_self]
      exact hg
    have hc := hg'.comp (ux, (0 : Obs (famDim φ) H)) hshift
    rw [ContinuousLinearMap.comp_id] at hc
    refine hc.congr_of_eventuallyEq ?_
    have h := (continuous_fst.tendsto (ux, (0 : Obs (famDim φ) H))).eventually hev
    filter_upwards [h] with p hp
    show localEquation S φ H x p = cylEq S φ H x (p.1 - ux, p.2)
    unfold localEquation cylEq
    dsimp only
    rw [hp]
    rfl
  intro w
  obtain ⟨v, -, e, he⟩ := y.property w
  refine ⟨(v, e), ?_⟩
  have h : jointLinearization S φ H y.val.val = fderiv ℝ (cylEq S φ H x) (0, 0) := by
    rw [hy]
    show fderivWithin ℝ (localEquation S φ H x)
      (Set.range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ Set.univ) (ux, 0) = _
    rw [fderivWithin_of_mem_nhds (prod_mem_nhds hrange univ_mem), hl.fderiv]
  rw [← h]
  exact he

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep
end
