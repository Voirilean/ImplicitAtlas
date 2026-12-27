import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Transfer
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-! The canonical comparison is compatible with the maps `ψ_{IJ}`. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_bijective mapsTo_punctured
  pointCrossLocalIso)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply rankOne_normed)

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)]
  (A : SectionDataAtlas s ι)

/-- The defining relation of the canonical frame in one chart. -/
def IsFrame (l : HA.RelativeShuffleLeibniz R) (I : Finset ι) (x : ↥(VFC.zeros s))
    (y : A.toGA.Regular I) (_p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
    (hy : y.val ∉ A.toGA.charts.bd I)
    (KK : (GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) ≃ₗ[R]
      (vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val))) :
    Prop :=
  ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × A.toGA.Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(M, B × Obs (fun a => (A.datum a).dim) I)) (_hψ : Topology.IsOpenEmbedding ψ)
    (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = thickPoint s A I m.val.2)
    (_hbase : ∀ m : M, (ψ m).1 ∈ e₀.baseSet ∧ (ψ m).1 ∈ (chartAt (VFC.Rn n) x.val).source)
    (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1
      (thickEq s (toThickening A.datum) I (ψ m).1 (ψ m).2))).2 = m.val.1)
    (ιM : C(M, VFC.Rn r × A.toGA.Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, VFC.Rn n × GA.E A.toGA.lab I))
    (_hχ : ∀ m : M, χ m =
      (chartAt (VFC.Rn n) x.val (ψ m).1 - chartAt (VFC.Rn n) x.val x.val, (ψ m).2))
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
      {((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim A.toGA I = k) (h2 : n + GA.dimE A.toGA.lab I = k)
    (f : GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R)
    (w : GA.ObsLine A.toGA.lab I R) (ε : vectorOrientation R r (E x.val))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim A.toGA I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd A.toGA I y hy R)).hom (f w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))) h2)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
          (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
            (orientationMap R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
                x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                  x.val))
              (KK f ε)) ⊗ₜ[R] w))

/-- The regular point of a chart over `x` is `(x, 0)`. -/
theorem foot_point (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
    (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x)) : y.val.val = (x.val, 0) := by
  have hfoot := (sectionFoot_iff s (toThickening A.datum) ∅ I (Finset.empty_subset I) y.val
    (A.toGA.base x)).1 p
  have hyx : x.val = y.val.val.1 := hfoot.2.1
  have hy2 : y.val.val.2 = 0 := by
    funext a
    exact hfoot.1 a (Finset.not_mem_empty _)
  exact Prod.ext hyx.symm hy2

theorem reg_add_rank (I : Finset ι) (y : A.toGA.Regular I) :
    r + GA.regDim A.toGA I = n + GA.dimE A.toGA.lab I := by
  have h := A.toGA.regular_dimension I y.val y.property
  show r + ((n : ℤ) - r + (GA.dimE A.toGA.lab I : ℤ)).toNat = n + GA.dimE A.toGA.lab I
  have h1 : 0 ≤ (n : ℤ) - r + (GA.dimE A.toGA.lab I : ℤ) := h.1
  omega

theorem finrank_obs (I : Finset ι) :
    Module.finrank ℝ (GA.E A.toGA.lab I) = GA.dimE A.toGA.lab I := by
  have hd : GA.dimE A.toGA.lab I = ∑ a ∈ I, (A.datum a).dim := by
    have h := GA.Trivial.dim_eq (sectionCharts s (toThickening A.datum)) I
    exact_mod_cast h
  rw [hd]
  show Module.finrank ℝ (Obs (fun a => (A.datum a).dim) I) = ∑ a ∈ I, (A.datum a).dim
  rw [Module.finrank_pi_fintype ℝ]
  simp only [finrank_euclideanSpace_fin]
  exact Finset.sum_coe_sort I fun a => (A.datum a).dim

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
theorem frame_compatible (u : GA.NormalProductLaws A.toGA R) (I J : Finset ι) (h : I ⊆ J)
    (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I) (z : A.toGA.Regular J)
    (pI : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
    (pJ : GA.Foot A.toGA.transitions ∅ J z.val (A.toGA.base x))
    (pJI : GA.Foot A.toGA.transitions I J z.val y.val) (NM : GA.NormalModel A.toGA I J y z)
    (hyI : y.val ∉ A.toGA.charts.bd I) (hyJ : z.val ∉ A.toGA.charts.bd J)
    (KI : (GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) ≃ₗ[R]
      (vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val)))
    (KJ : (GA.ObsLine A.toGA.lab J R →ₗ[R] GA.chartLine A.toGA J z R) ≃ₗ[R]
      (vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val)))
    (hKI : IsFrame A u.leibniz I x y pI hyI KI) (hKJ : IsFrame A u.leibniz J x z pJ hyJ KJ)
    (f : GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) :
    KJ (GA.normalExtension A.toGA R u I J h y z pJI NM f) = KI f := by
  classical
  have yv := foot_point A I x y pI
  have zv := foot_point A J x z pJ
  obtain ⟨m, Q, T, hdomT, hTf, h0T, hT0⟩ :=
    exists_straightening s (toThickening A.datum) h x.val y z yv zv
  have hxc : x.val ∈ (chartAt (VFC.Rn n) x.val).source := mem_chart_source _ x.val
  -- the product structure over `J`
  obtain ⟨jJ, hjJ⟩ : ∃ j : Obs (fun a => (A.datum a).dim) J →L[ℝ]
      Obs (fun a => (A.datum a).dim) I × Obs (fun a => (A.datum a).dim) (J \ I),
      ∀ a, j a = (resO h a, nrmO I J a) := ⟨(resO h).prod (nrmO I J), fun _ => rfl⟩
  have hjg : ∀ v, jJ (glueO I J v) = v := fun v => by
    rw [hjJ]
    exact Prod.ext (resO_glueO h v) (nrmO_glueO I J v)
  have hgj : ∀ a, glueO I J (jJ a) = a := fun a => by
    rw [hjJ]
    exact glueO_res_nrm h a
  obtain ⟨MJ, hzM, ψJ, hψJ, h0J, hbJ, heqJ, hfJ⟩ :=
    product_of_straightening s (toThickening A.datum) x.val J T jJ (glueO I J) hgj
      (fun p hp => hdomT p hp)
      (fun w a _ => by rw [hTf]; exact congrArg (fun b =>
        PhaseOne.thickLocal s (toThickening A.datum) J x.val (w, b)) (hgj a))
      (fun _ _ t _ _ _ => hjg t.2) (A.toGA.reg_open J) z zv h0T
  -- the product structure over `I`
  obtain ⟨jI, hjI⟩ : ∃ j : Obs (fun a => (A.datum a).dim) I →L[ℝ]
      Obs (fun a => (A.datum a).dim) I × Obs (fun a => (A.datum a).dim) (J \ I),
      ∀ a, j a = (a, 0) := ⟨ContinuousLinearMap.inl ℝ _ _, fun _ => rfl⟩
  obtain ⟨MI, hyM, ψI, hψI, h0I, hbI, heqI, hfI⟩ :=
    product_of_straightening s (toThickening A.datum) x.val I T jI
      (ContinuousLinearMap.fst ℝ (Obs (fun a => (A.datum a).dim) I)
        (Obs (fun a => (A.datum a).dim) (J \ I)))
      (fun a => by rw [hjI]; rfl)
      (fun p hp => ⟨(hdomT p hp).1, (hdomT p hp).2.1, fun a ha => (hdomT p hp).2.2 a (h ha)⟩)
      (fun w a _ => by
        rw [hTf, hjI]
        show PhaseOne.thickLocal s (toThickening A.datum) J x.val (w, glueO I J (a, 0)) = _
        rw [thickLocal_eq_fibreEq, thickLocal_eq_fibreEq]
        unfold CanonicalOrientation.Chart.fibreEq
        rw [thickEq_glueO s (toThickening A.datum) h])
      (fun q _ t _ ht hq => by
        rw [hjI] at hq ⊢
        have h1 : q.2.2 = 0 := (congrArg Prod.snd hq).symm
        rw [hTf, hTf] at ht
        have h2 : t.2.2 = q.2.2 := (Prod.ext_iff.1 ht).2
        exact Prod.ext rfl (h2.trans h1).symm)
      (A.toGA.reg_open I) y yv h0T
  set c := chartAt (VFC.Rn n) x.val with hc
  have hχc : ∀ (H : Finset ι) (M : Opens (VFC.Rn r × A.toGA.Regular H))
      (ψ : C(M, B × Obs (fun a => (A.datum a).dim) H)), (∀ w : M, (ψ w).1 ∈ c.source) →
      Continuous fun w : M => (c (ψ w).1 - c x.val, (ψ w).2) := by
    intro H M ψ hs
    exact ((c.continuousOn.comp_continuous (continuous_fst.comp ψ.continuous) hs).sub
      continuous_const).prod_mk (continuous_snd.comp ψ.continuous)
  obtain ⟨χI, hχI⟩ : ∃ χ : C(MI, VFC.Rn n × GA.E A.toGA.lab I),
      ∀ w, χ w = (c (ψI w).1 - c x.val, (ψI w).2) :=
    ⟨⟨_, hχc I MI ψI fun w => (hbI w).2⟩, fun _ => rfl⟩
  obtain ⟨χJ, hχJ⟩ : ∃ χ : C(MJ, VFC.Rn n × GA.E A.toGA.lab J),
      ∀ w, χ w = (c (ψJ w).1 - c x.val, (ψJ w).2) :=
    ⟨⟨_, hχc J MJ ψJ fun w => (hbJ w).2⟩, fun _ => rfl⟩
  have hinj : ∀ (H : Finset ι) (M : Opens (VFC.Rn r × A.toGA.Regular H))
      (ψ : C(M, B × Obs (fun a => (A.datum a).dim) H)), Function.Injective ψ →
      (∀ w : M, (ψ w).1 ∈ c.source) → ∀ w w' : M,
      (c (ψ w).1 - c x.val, (ψ w).2) = (c (ψ w').1 - c x.val, (ψ w').2) → w = w' := by
    intro H M ψ hψ hs w w' e
    have h1 := sub_left_inj.1 (Prod.ext_iff.1 e).1
    exact hψ (Prod.ext (c.injOn (hs w) (hs w') h1) (Prod.ext_iff.1 e).2)
  have hχIinj : Function.Injective χI := fun w w' e => by
    rw [hχI, hχI] at e
    exact hinj I MI ψI hψI.injective (fun w => (hbI w).2) w w' e
  have hχJinj : Function.Injective χJ := fun w w' e => by
    rw [hχJ, hχJ] at e
    exact hinj J MJ ψJ hψJ.injective (fun w => (hbJ w).2) w w' e
  let mI : MI := ⟨((0 : VFC.Rn r), y), hyM⟩
  let mJ : MJ := ⟨((0 : VFC.Rn r), z), hzM⟩
  have hχI0 : χI mI = (0, 0) := by
    rw [hχI, h0I mI rfl]
    show (c y.val.val.1 - c x.val, y.val.val.2) = (0, 0)
    rw [yv]
    exact Prod.ext (sub_self _) rfl
  have hχJ0 : χJ mJ = (0, 0) := by
    rw [hχJ, h0J mJ rfl]
    show (c z.val.val.1 - c x.val, z.val.val.2) = (0, 0)
    rw [zv]
    exact Prod.ext (sub_self _) rfl
  let coords := GA.NormalProduct.coordinates A.toGA.lab h
  have hcs : ∀ v : GA.E A.toGA.lab I × GA.E A.toGA.lab (J \ I),
      coords.symm v = glueO (k := fun a => (A.datum a).dim) I J v := fun v => by
    apply coords.injective
    rw [coords.apply_symm_apply]
    exact (Prod.ext (resO_glueO h v) (nrmO_glueO I J v)).symm
  have hsnd : ∀ (w : MJ), (T (c (ψJ w).1, jJ (ψJ w).2)).2 =
      (T (c w.val.2.val.val.1, jJ w.val.2.val.val.2)).2 := fun w =>
    (Prod.ext_iff.1 (hfJ w).2.2.2).2
  have hnormal : ∀ (w : MJ) (v : A.toGA.Regular I) (b : GA.E A.toGA.lab (J \ I)),
      (v, b) ∈ NM.chart.target → w.val.2 = NM.chart.symm (v, b) → (coords (χJ w).2).2 = b := by
    intro w v b hvb hw
    have hsrc : w.val.2 ∈ NM.chart.source := hw ▸ NM.chart.map_target hvb
    have hch : NM.chart w.val.2 = (v, b) := by rw [hw, NM.chart.right_inv hvb]
    have hn := NM.normal w.val.2 hsrc
    rw [hch] at hn
    have h4 := hsnd w
    rw [hTf, hTf] at h4
    have h5 : (jJ (ψJ w).2).2 = (jJ w.val.2.val.val.2).2 := congrArg (fun t => t.2) h4
    rw [hjJ, hjJ] at h5
    rw [hχJ]
    exact h5.trans hn.symm
  have hslice : ∀ (w : MI) (w' : MJ), w'.val.1 = w.val.1 →
      (w.val.2, (0 : GA.E A.toGA.lab (J \ I))) ∈ NM.chart.target →
      w'.val.2 = NM.chart.symm (w.val.2, 0) →
      χJ w' = ((χI w).1, coords.symm ((χI w).2, 0)) := by
    intro w w' hv hvb hw
    have hsrc : w'.val.2 ∈ NM.chart.source := hw ▸ NM.chart.map_target hvb
    have hch : NM.chart w'.val.2 = (w.val.2, 0) := by rw [hw, NM.chart.right_inv hvb]
    have hn := NM.normal w'.val.2 hsrc
    rw [hch] at hn
    have hez : w'.val.2.val ∈ GA.extraZero A.toGA.charts I J := by
      intro a ha
      exact (congrFun hn ⟨a.val, Finset.mem_sdiff.2 ⟨a.property, ha⟩⟩).symm
    have hft := NM.slice w'.val.2 hsrc hez
    rw [hch] at hft
    have hfoot := (sectionFoot_iff s (toThickening A.datum) I J h w'.val.2.val w.val.2.val).1 hft
    have h1 : w.val.2.val.val.1 = w'.val.2.val.val.1 := hfoot.2.1
    have h2 : jJ w'.val.2.val.val.2 = jI w.val.2.val.val.2 := by
      rw [hjJ, hjI]
      refine Prod.ext (funext fun a => (hfoot.2.2 a).symm) ?_
      exact hn.symm
    have h3 : T (c (ψJ w').1, jJ (ψJ w').2) = T (c (ψI w).1, jI (ψI w).2) := by
      rw [(hfJ w').2.2.2, (hfI w).2.2.2, h2, h1, hv]
    have h4 := T.injOn (hfJ w').2.2.1 (hfI w).2.2.1 h3
    have h5 : c (ψJ w').1 = c (ψI w).1 := (Prod.ext_iff.1 h4).1
    have h6 : jJ (ψJ w').2 = jI (ψI w).2 := (Prod.ext_iff.1 h4).2
    rw [hχJ, hχI, hcs]
    refine Prod.ext (congrArg (· - c x.val) h5) ?_
    show (ψJ w').2 = glueO I J ((ψI w).2, 0)
    rw [← hgj (ψJ w').2, h6, hjI]
  -- the framing classes
  let ιI : C(MI, VFC.Rn r × A.toGA.Regular I) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιJ : C(MJ, VFC.Rn r × A.toGA.Regular J) := ⟨Subtype.val, continuous_subtype_val⟩
  have mιI := mapsTo_punctured ιI Subtype.val_injective mI ((0 : VFC.Rn r), y) rfl
  have mιJ := mapsTo_punctured ιJ Subtype.val_injective mJ ((0 : VFC.Rn r), z) rfl
  have mχI := mapsTo_punctured χI hχIinj mI (0, 0) hχI0
  have mχJ := mapsTo_punctured χJ hχJinj mJ (0, 0) hχJ0
  let e₀ := trivializationAt (VFC.Rn r) E x.val
  have hx₀ : x.val ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val
  let τ := (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
    x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
  have h2 : n + GA.dimE A.toGA.lab I = r + GA.regDim A.toGA I := (reg_add_rank A I y).symm
  have hg : GA.regDim A.toGA J = GA.regDim A.toGA I + GA.dimE A.toGA.lab (J \ I) :=
    ImplicitAtlas.Full.GA.Impl.BoundaryExact.regDim_split A.toGA I J h y
  have hg' : GA.dimE A.toGA.lab J = GA.dimE A.toGA.lab I + GA.dimE A.toGA.lab (J \ I) :=
    GA.NormalProduct.sum_dim A.toGA.lab h
  have h1' : r + GA.regDim A.toGA J =
      r + GA.regDim A.toGA I + GA.dimE A.toGA.lab (J \ I) := by omega
  have h2' : n + GA.dimE A.toGA.lab J =
      r + GA.regDim A.toGA I + GA.dimE A.toGA.lab (J \ I) := by omega
  refine LinearMap.ext fun ε => ?_
  have key : ∀ (wI : GA.ObsLine A.toGA.lab I R) (wN : GA.ObsLine A.toGA.lab (J \ I) R),
      HA.pointCross R u.leibniz (0 : VFC.Rn n) (0 : GA.E A.toGA.lab J) n (GA.dimE A.toGA.lab J)
        (orientPoint R n τ (KJ (GA.normalExtension A.toGA R u I J h y z pJI NM f) ε) ⊗ₜ[R]
          (GA.obsDecomposition A.toGA R u I J h).symm (wI ⊗ₜ[R] wN)) =
      HA.pointCross R u.leibniz (0 : VFC.Rn n) (0 : GA.E A.toGA.lab J) n (GA.dimE A.toGA.lab J)
        (orientPoint R n τ (KI f ε) ⊗ₜ[R]
          (GA.obsDecomposition A.toGA R u I J h).symm (wI ⊗ₜ[R] wN)) := by
    intro wI wN
    let φ : HA.pointH R y (GA.regDim A.toGA I) :=
      (eqToHom (GA.chartLine_of_not_bd A.toGA I y hyI R)).hom (f wI)
    have hιIo : Topology.IsOpenEmbedding ιI := MI.2.isOpenEmbedding_subtypeVal
    obtain ⟨aI, haI⟩ := (pointMap_bijective R ιI hιIo mI ((0 : VFC.Rn r), y) rfl
      (r + GA.regDim A.toGA I) mιI).2
      (HA.pointCross R u.leibniz (0 : VFC.Rn r) y r (GA.regDim A.toGA I)
        (orientPoint R r (e₀.continuousLinearEquivAt ℝ x.val hx₀) ε ⊗ₜ[R] φ))
    have hχa := hKI e₀ hx₀ MI hyM ψI hψI h0I hbI heqI ιI (fun _ => rfl) χI hχI mιI mχI
      (r + GA.regDim A.toGA I) rfl h2 f wI ε aI (by rw [orientPoint_apply] at haI; exact haI)
    rw [← orientPoint_apply] at hχa
    obtain ⟨aJ, hJι, hJχ⟩ := transfer_class R u.leibniz u.excision (0 : VFC.Rn r) y z NM.chart
      NM.atSource NM.atPoint coords (GA.NormalProduct.coordinates_zero A.toGA.lab h)
      (fun _ _ => rfl) (fun _ _ => rfl) MI MJ hyM hzM χI χJ hχIinj hχI0 hnormal hslice ιI
      (fun _ => rfl) ιJ (fun _ => rfl) mιI mχI mιJ mχJ r n (GA.regDim A.toGA I)
      (GA.dimE A.toGA.lab I) (GA.dimE A.toGA.lab (J \ I)) (GA.regDim A.toGA J)
      (GA.dimE A.toGA.lab J) hg hg' (u.interior I J h y z pJI NM hyI) (u.obs I J h) h2 h1' h2'
      aI (orientPoint R r (e₀.continuousLinearEquivAt ℝ x.val hx₀) ε) φ
      (orientPoint R n τ (KI f ε)) wI wN haI hχa
    have hfJ' : (eqToHom (GA.chartLine_of_not_bd A.toGA J z hyJ R)).hom
        (GA.normalExtension A.toGA R u I J h y z pJI NM f
          ((GA.obsDecomposition A.toGA R u I J h).symm (wI ⊗ₜ[R] wN))) =
        (HA.pointTransport R u.excision NM.chart z NM.atSource (GA.regDim A.toGA J)).symm
          ((GA.NormalProduct.inverseCross R u.leibniz (NM.chart z) y 0 NM.atPoint
            (GA.regDim A.toGA J) (GA.regDim A.toGA I) (GA.dimE A.toGA.lab (J \ I)) hg
            (u.interior I J h y z pJI NM hyI)).symm (φ ⊗ₜ[R] wN)) := by
      have h3 : GA.normalExtension A.toGA R u I J h y z pJI NM f
          ((GA.obsDecomposition A.toGA R u I J h).symm (wI ⊗ₜ[R] wN)) =
          (GA.chartDecomposition A.toGA R u I J h y z pJI NM).symm (f wI ⊗ₜ[R] wN) := by
        show (GA.chartDecomposition A.toGA R u I J h y z pJI NM).symm
          ((TensorProduct.map f LinearMap.id)
            ((GA.obsDecomposition A.toGA R u I J h)
              ((GA.obsDecomposition A.toGA R u I J h).symm (wI ⊗ₜ[R] wN)))) = _
        rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [h3, ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_interior A.toGA R u
        I J h y z pJI NM hyI hyJ hg, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    have hχb := hKJ e₀ hx₀ MJ hzM ψJ hψJ h0J hbJ heqJ ιJ (fun _ => rfl) χJ hχJ mιJ mχJ
      (r + GA.regDim A.toGA I + GA.dimE A.toGA.lab (J \ I)) h1' h2'
      (GA.normalExtension A.toGA R u I J h y z pJI NM f)
      ((GA.obsDecomposition A.toGA R u I J h).symm (wI ⊗ₜ[R] wN)) ε aJ
      (by
        rw [← orientPoint_apply, hfJ', hJι, castH_apply])
    rw [← orientPoint_apply] at hχb
    have h4 := hχb.symm.trans hJχ
    rw [← castH_apply] at h4
    exact (castH R _ h2').injective h4
  have all : ∀ w : GA.ObsLine A.toGA.lab J R,
      HA.pointCross R u.leibniz (0 : VFC.Rn n) (0 : GA.E A.toGA.lab J) n (GA.dimE A.toGA.lab J)
        (orientPoint R n τ (KJ (GA.normalExtension A.toGA R u I J h y z pJI NM f) ε) ⊗ₜ[R] w) =
      HA.pointCross R u.leibniz (0 : VFC.Rn n) (0 : GA.E A.toGA.lab J) n (GA.dimE A.toGA.lab J)
        (orientPoint R n τ (KI f ε) ⊗ₜ[R] w) := by
    intro w
    obtain ⟨t, rfl⟩ := (GA.obsDecomposition A.toGA R u I J h).symm.surjective w
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    | tmul wI wN => exact key wI wN
    | add a b ha hb =>
      rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]
  have LE : GA.E A.toGA.lab J ≃L[ℝ] VFC.Rn (GA.dimE A.toGA.lab J) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_obs A J]
      exact finrank_euclideanSpace_fin.symm)
  have crossB : Function.Bijective (HA.pointCross R u.leibniz (0 : VFC.Rn n)
      (0 : GA.E A.toGA.lab J) n (GA.dimE A.toGA.lab J)) :=
    pointCrossLocalIso R u.leibniz _ _ _ _ (PartialHomeomorph.refl (VFC.Rn n))
      LE.toHomeomorph.toPartialHomeomorph trivial trivial
  obtain ⟨eO⟩ : CanonicalOrientation.Chart.RankOne R (GA.ObsLine A.toGA.lab J R) :=
    rankOne_normed R (GA.E A.toGA.lab J) _ (finrank_obs A J) 0
  have h5 := crossB.1 (all (eO 1))
  have h6 := congrArg (fun t => (TensorProduct.rid R _)
    (TensorProduct.map (LinearMap.id) eO.symm.toLinearMap t)) h5
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul] at h6
  exact (orientPoint R n τ).injective h6

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
end
