import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.SimplexSurjection

/-!
# Closed symplectic product `X × (Torus n × Torus n)`

Equips `ProdSpace X n := X × (Torus n × Torus n)` with the product closed symplectic form
`ω_X ⊕ ω_{T^{2n}}` and records its chart pullback and tangent coordinate change formulas.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open scoped ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.ProdManifold

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap

/-! ### Closed symplectic product `X × (Torus n × Torus n)` and lifted tame `J̃` -/

section ProductTarget

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (n : ℕ)

/-- Standard symplectic form on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def torusOmega (n : ℕ) : LinearMap.BilinForm ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun v w => ∑ j : Fin n, (v.1 j * w.2 j - v.2 j * w.1 j))
    (fun v₁ v₂ w => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun r v w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun v w₁ w₂ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun r v w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)

/-- Standard complex structure `(a, b) ↦ (-b, a)` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def torusJ (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (-(ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))

@[simp] theorem torusJ_apply (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    torusJ n v = (-v.2, v.1) := rfl

theorem torusOmega_skew (n : ℕ) (v w : (Fin n → ℝ) × (Fin n → ℝ)) :
    torusOmega n v w = -torusOmega n w v := by
  change (∑ j : Fin n, _) = -(∑ j : Fin n, _)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem torusOmega_tame (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ)) (hv : v ≠ 0) :
    0 < torusOmega n v (torusJ n v) := by
  have hval : torusOmega n v (torusJ n v) =
      ∑ j : Fin n, ((v.1 j) ^ 2 + (v.2 j) ^ 2) := by
    change ∑ j : Fin n, _ = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [torusJ_apply, Pi.neg_apply]
    ring
  rw [hval]
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (v.1 j) ^ 2 + (v.2 j) ^ 2 :=
    fun j _ => by positivity
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin n)), 0 < (v.1 j) ^ 2 + (v.2 j) ^ 2 := by
    by_contra hall
    push_neg at hall
    apply hv
    have h1 : v.1 = 0 := funext fun j => by
      have hj := hall j (Finset.mem_univ j)
      change v.1 j = 0
      nlinarith only [hj, sq_nonneg (v.1 j), sq_nonneg (v.2 j)]
    have h2 : v.2 = 0 := funext fun j => by
      have hj := hall j (Finset.mem_univ j)
      change v.2 j = 0
      nlinarith only [hj, sq_nonneg (v.1 j), sq_nonneg (v.2 j)]
    exact Prod.ext h1 h2
  exact Finset.sum_pos' hnn hex

/-- Product target `X × (Torus n × Torus n)`. -/
abbrev ProdSpace (X : Type) (n : ℕ) := X × (Torus n × Torus n)

/-- Model space `E × ((Fin n → ℝ) × (Fin n → ℝ))` of `ProdSpace X n`. -/
abbrev ProdModel (E : Type) (n : ℕ) := E × ((Fin n → ℝ) × (Fin n → ℝ))

/-- Product symplectic form `ω_X ⊕ ω_{T^{2n}}` on `ProdSpace X n`. -/
def prodOmega (p : ProdSpace X n) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ProdModel E n) p) :=
  LinearMap.mk₂ ℝ
    (fun (v w : ProdModel E n) => M.symp.omega p.1 v.1 w.1 + torusOmega n v.2 w.2)
    (fun v₁ v₂ w => by
      change M.symp.omega p.1 (v₁.1 + v₂.1) w.1 + torusOmega n (v₁.2 + v₂.2) w.2 = _
      simp only [map_add, LinearMap.add_apply]
      ring)
    (fun r v w => by
      change M.symp.omega p.1 (r • v.1) w.1 + torusOmega n (r • v.2) w.2 = _
      simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun v w₁ w₂ => by
      change M.symp.omega p.1 v.1 (w₁.1 + w₂.1) + torusOmega n v.2 (w₁.2 + w₂.2) = _
      simp only [map_add]
      ring)
    (fun r v w => by
      change M.symp.omega p.1 v.1 (r • w.1) + torusOmega n v.2 (r • w.2) = _
      simp only [_root_.map_smul, smul_eq_mul]
      ring)

omit [FiniteDimensional ℝ E] in
theorem chartTwoForm_prodOmega (p : ProdSpace X n) {y : ProdModel E n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, ProdModel E n) p).target) (v w : ProdModel E n) :
    AN.chartTwoForm 𝓘(ℝ, ProdModel E n) (ProdSpace X n) (prodOmega M n) p y v w =
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 y.1 v.1 w.1 + torusOmega n v.2 w.2 := by
  letI := M.symp.manifold
  have hy1 : y.1 ∈ (extChartAt 𝓘(ℝ, E) p.1).target := ⟨Set.mem_univ _, hy.2.1⟩
  have hy21 : y.2.1 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.1).target := ⟨Set.mem_univ _, hy.2.2.1⟩
  have hy22 : y.2.2 ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.2).target := ⟨Set.mem_univ _, hy.2.2.2⟩
  have hopen1 : IsOpen (extChartAt 𝓘(ℝ, E) p.1).target := isOpen_extChartAt_target p.1
  have hopen21 : IsOpen (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.1).target :=
    isOpen_extChartAt_target p.2.1
  have hopen22 : IsOpen (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.2).target :=
    isOpen_extChartAt_target p.2.2
  have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.1).symm y.1 :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p.1).contMDiffAt
      (hopen1.mem_nhds hy1)).mdifferentiableAt (by exact_mod_cast le_top)
  have hd21 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.1).symm y.2.1 :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) p.2.1).contMDiffAt
      (hopen21.mem_nhds hy21)).mdifferentiableAt (by exact_mod_cast le_top)
  have hd22 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.2).symm y.2.2 :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) p.2.2).contMDiffAt
      (hopen22.mem_nhds hy22)).mdifferentiableAt (by exact_mod_cast le_top)
  have hsymm_eq : (extChartAt 𝓘(ℝ, ProdModel E n) p).symm =
      fun q : ProdModel E n =>
        ((extChartAt 𝓘(ℝ, E) p.1).symm q.1,
         ((extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.1).symm q.2.1,
          (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.2).symm q.2.2)) := rfl
  have hfstP : HasMFDerivAt 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, E)
      (fun q : ProdModel E n => q.1) y
      (ContinuousLinearMap.fst ℝ E ((Fin n → ℝ) × (Fin n → ℝ))) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt
  have hsndP : HasMFDerivAt 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      (fun q : ProdModel E n => q.2) y
      (ContinuousLinearMap.snd ℝ E ((Fin n → ℝ) × (Fin n → ℝ))) :=
    (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt
  have hfstT : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ)
      (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1) y.2
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt
  have hsndT : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ)
      (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.2) y.2
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) :=
    (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt
  have hmf : HasMFDerivAt 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, ProdModel E n)
      (extChartAt 𝓘(ℝ, ProdModel E n) p).symm y
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.1).symm y.1).prodMap
        ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
            (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.1).symm y.2.1).prodMap
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
            (extChartAt 𝓘(ℝ, Fin n → ℝ) p.2.2).symm y.2.2))) := by
    rw [hsymm_eq]
    have ha := hd1.hasMFDerivAt.comp y hfstP
    have hb1 := hd21.hasMFDerivAt.comp y (hfstT.comp y hsndP)
    have hb2 := hd22.hasMFDerivAt.comp y (hsndT.comp y hsndP)
    exact (hasMFDerivAt_prod_self ha (hasMFDerivAt_prod_self hb1 hb2)).congr_mfderiv (by
      ext q <;> rfl)
  have hopenP : IsOpen (extChartAt 𝓘(ℝ, ProdModel E n) p).target := isOpen_extChartAt_target p
  have hdw : mfderivWithin 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, ProdModel E n)
      (extChartAt 𝓘(ℝ, ProdModel E n) p).symm
      (extChartAt 𝓘(ℝ, ProdModel E n) p).target y =
      ((mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p.1).symm
          (extChartAt 𝓘(ℝ, E) p.1).target y.1).prodMap
        (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ)))) := by
    rw [mfderivWithin_eq_mfderiv (hopenP.uniqueMDiffWithinAt hy) hmf.mdifferentiableAt, hmf.mfderiv]
    have h1 := mfderivWithin_eq_mfderiv (hopen1.uniqueMDiffWithinAt hy1) hd1
    have h21 := (mfderivWithin_eq_mfderiv (hopen21.uniqueMDiffWithinAt hy21) hd21).symm.trans
      (Torus.mfderivWithin_extChartAt_symm p.2.1 hy21)
    have h22 := (mfderivWithin_eq_mfderiv (hopen22.uniqueMDiffWithinAt hy22) hd22).symm.trans
      (Torus.mfderivWithin_extChartAt_symm p.2.2 hy22)
    rw [← h1, h21, h22]
    ext q <;> rfl
  change M.symp.omega _ (mfderivWithin 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, ProdModel E n)
      (extChartAt 𝓘(ℝ, ProdModel E n) p).symm (extChartAt 𝓘(ℝ, ProdModel E n) p).target y v).1
      (mfderivWithin 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, ProdModel E n)
      (extChartAt 𝓘(ℝ, ProdModel E n) p).symm (extChartAt 𝓘(ℝ, ProdModel E n) p).target y w).1 +
    torusOmega n (mfderivWithin 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, ProdModel E n)
      (extChartAt 𝓘(ℝ, ProdModel E n) p).symm (extChartAt 𝓘(ℝ, ProdModel E n) p).target y v).2
      (mfderivWithin 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, ProdModel E n)
      (extChartAt 𝓘(ℝ, ProdModel E n) p).symm (extChartAt 𝓘(ℝ, ProdModel E n) p).target y w).2 = _
  rw [hdw]
  rfl

/-- Closed symplectic manifold `X × (Torus n × Torus n)`. -/
def prodClosedSymplectic : GW.ClosedSymplectic (ProdModel E n) (ProdSpace X n) where
  compact := by haveI := M.compact; exact inferInstance
  hausdorff := by haveI := M.hausdorff; exact inferInstance
  symp :=
    letI := M.symp.manifold
    { manifold := inferInstance
      finite := inferInstance
      omega := prodOmega M n
      skew := fun p v w => by
        change M.symp.omega p.1 v.1 w.1 + torusOmega n v.2 w.2 =
          -(M.symp.omega p.1 w.1 v.1 + torusOmega n w.2 v.2)
        rw [M.symp.skew p.1 v.1 w.1, torusOmega_skew n v.2 w.2]
        ring
      nondegenerate := fun p v hv => by
        refine Prod.ext ?_ ?_
        · apply M.symp.nondegenerate p.1 v.1
          intro w1
          have h := hv (w1, 0)
          change M.symp.omega p.1 v.1 w1 + torusOmega n v.2 0 = 0 at h
          rw [map_zero, add_zero] at h
          exact h
        · by_contra hne
          have hpos := torusOmega_tame n v.2 hne
          have h := hv (0, torusJ n v.2)
          change M.symp.omega p.1 v.1 0 + torusOmega n v.2 (torusJ n v.2) = 0 at h
          rw [map_zero, zero_add] at h
          linarith only [hpos, h]
      smooth := fun p v w => by
        have h1 : ContDiffOn ℝ ∞
            (fun y : ProdModel E n =>
              AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 y.1 v.1 w.1 + torusOmega n v.2 w.2)
            (extChartAt 𝓘(ℝ, ProdModel E n) p).target :=
          ((M.symp.smooth p.1 v.1 w.1).comp contDiffOn_fst
            (fun y hy => ⟨Set.mem_univ _, hy.2.1⟩)).add contDiffOn_const
        exact h1.congr fun y hy => chartTwoForm_prodOmega M n p hy v w
      closed := fun p y hy u v w => by
        have hy1 : y.1 ∈ (extChartAt 𝓘(ℝ, E) p.1).target := ⟨Set.mem_univ _, hy.2.1⟩
        have hopenP : IsOpen (extChartAt 𝓘(ℝ, ProdModel E n) p).target :=
          isOpen_extChartAt_target p
        have hopen1 : IsOpen (extChartAt 𝓘(ℝ, E) p.1).target := isOpen_extChartAt_target p.1
        have hfd : ∀ a b c : ProdModel E n,
            fderivWithin ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, ProdModel E n) (ProdSpace X n)
              (prodOmega M n) p z b c) (extChartAt 𝓘(ℝ, ProdModel E n) p).target y a =
            fderivWithin ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 z b.1 c.1)
              (extChartAt 𝓘(ℝ, E) p.1).target y.1 a.1 := by
          intro a b c
          have hcongr : fderivWithin ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, ProdModel E n)
              (ProdSpace X n) (prodOmega M n) p z b c)
              (extChartAt 𝓘(ℝ, ProdModel E n) p).target y =
            fderivWithin ℝ (fun z : ProdModel E n =>
              AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 z.1 b.1 c.1 + torusOmega n b.2 c.2)
              (extChartAt 𝓘(ℝ, ProdModel E n) p).target y :=
            fderivWithin_congr (fun z hz => chartTwoForm_prodOmega M n p hz b c)
              (chartTwoForm_prodOmega M n p hy b c)
          rw [hcongr, fderivWithin_of_isOpen hopenP hy, fderivWithin_of_isOpen hopen1 hy1]
          have hd : DifferentiableAt ℝ
              (fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 z b.1 c.1) y.1 :=
            ((M.symp.smooth p.1 b.1 c.1).contDiffAt (hopen1.mem_nhds hy1)).differentiableAt
              (by exact_mod_cast le_top)
          have hcomp : HasFDerivAt
              (fun z : ProdModel E n =>
                AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 z.1 b.1 c.1 + torusOmega n b.2 c.2)
              ((fderiv ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.1 z b.1 c.1) y.1).comp
                (ContinuousLinearMap.fst ℝ E ((Fin n → ℝ) × (Fin n → ℝ)))) y := by
            simpa using (hd.hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ))).add
              (hasFDerivAt_const (torusOmega n b.2 c.2) y)
          rw [hcomp.fderiv]
          rfl
        unfold AN.extDeriv
        rw [hfd u v w, hfd v w u, hfd w u v]
        exact M.symp.closed p.1 y.1 hy1 u.1 v.1 w.1 }

omit [FiniteDimensional ℝ E] in
theorem tangentCoordChange_prodSpace_apply [IsManifold 𝓘(ℝ, E) ∞ X]
    (a b x : ProdSpace X n)
    (h1 : x ∈ (chartAt (ProdModel E n) a).source)
    (h2 : x ∈ (chartAt (ProdModel E n) b).source)
    (v : ProdModel E n) :
    tangentCoordChange 𝓘(ℝ, ProdModel E n) a b x v =
      (tangentCoordChange 𝓘(ℝ, E) a.1 b.1 x.1 v.1, v.2) := by
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hf1 : HasFDerivAt
      (extChartAt 𝓘(ℝ, E) b.1 ∘ (extChartAt 𝓘(ℝ, E) a.1).symm)
      (tangentCoordChange 𝓘(ℝ, E) a.1 b.1 x.1)
      (extChartAt 𝓘(ℝ, E) a.1 x.1) := by
    have ht := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := a.1) (y := b.1) (z := x.1)
      ⟨by rw [extChartAt_source]; exact h1.1, by rw [extChartAt_source]; exact h2.1⟩
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at ht
  have hf21 : HasFDerivAt
      (extChartAt 𝓘(ℝ, Fin n → ℝ) b.2.1 ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.1).symm)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.1 x.2.1) := by
    have ht := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, Fin n → ℝ))
      (x := a.2.1) (y := b.2.1) (z := x.2.1)
      ⟨by rw [extChartAt_source]; exact h1.2.1, by rw [extChartAt_source]; exact h2.2.1⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at ht
    rwa [Torus.tangentCoordChange_eq_id a.2.1 b.2.1 x.2.1 h1.2.1 h2.2.1] at ht
  have hf22 : HasFDerivAt
      (extChartAt 𝓘(ℝ, Fin n → ℝ) b.2.2 ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.2).symm)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.2 x.2.2) := by
    have ht := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, Fin n → ℝ))
      (x := a.2.2) (y := b.2.2) (z := x.2.2)
      ⟨by rw [extChartAt_source]; exact h1.2.2, by rw [extChartAt_source]; exact h2.2.2⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at ht
    rwa [Torus.tangentCoordChange_eq_id a.2.2 b.2.2 x.2.2 h1.2.2 h2.2.2] at ht
  have hfun : (extChartAt 𝓘(ℝ, ProdModel E n) b ∘ (extChartAt 𝓘(ℝ, ProdModel E n) a).symm) =
      fun q : ProdModel E n =>
        ((extChartAt 𝓘(ℝ, E) b.1 ∘ (extChartAt 𝓘(ℝ, E) a.1).symm) q.1,
         ((extChartAt 𝓘(ℝ, Fin n → ℝ) b.2.1 ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.1).symm) q.2.1,
          (extChartAt 𝓘(ℝ, Fin n → ℝ) b.2.2 ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.2).symm) q.2.2)) := by
    funext q; rfl
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hcomp : HasFDerivAt
      (fun q : ProdModel E n =>
        ((extChartAt 𝓘(ℝ, E) b.1 ∘ (extChartAt 𝓘(ℝ, E) a.1).symm) q.1,
         ((extChartAt 𝓘(ℝ, Fin n → ℝ) b.2.1 ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.1).symm) q.2.1,
          (extChartAt 𝓘(ℝ, Fin n → ℝ) b.2.2 ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) a.2.2).symm) q.2.2)))
      ((tangentCoordChange 𝓘(ℝ, E) a.1 b.1 x.1).prodMap
        (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))))
      (extChartAt 𝓘(ℝ, ProdModel E n) a x) := by
    have h1' := hf1.comp (extChartAt 𝓘(ℝ, ProdModel E n) a x) (hasFDerivAt_fst (𝕜 := ℝ))
    have h21' := hf21.comp (extChartAt 𝓘(ℝ, ProdModel E n) a x)
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    have h22' := hf22.comp (extChartAt 𝓘(ℝ, ProdModel E n) a x)
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    refine (h1'.prod (h21'.prod h22')).congr_fderiv (ContinuousLinearMap.ext fun q => rfl)
  rw [hcomp.fderiv]
  rfl

end ProductTarget

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap
end
