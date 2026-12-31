import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.RectIntegral

/-!
# Strip 2-chains, 1D subdivision telescoping, and rectangular Green's theorem

Provides `stdStripChain`, its explicit boundary decomposition into horizontal/vertical
edges, 1D barycentric subdivision telescoping for interval integrals, and Green's theorem
on `[a, b] × [0, 2π]` for `Source.beta h`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.RectIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains

/-! ### Strip 2-chain and boundary decomposition -/

/-- Standard 6-triangle strip 2-chain on `[0, 2π] × [a, b]`. Agrees with `stdAnnulusChain`
when `a = -1, b = 1`. -/
def stdStripChain {X : Type} [TopologicalSpace X] (U : C(ℝ × ℝ, X)) (a b : ℝ) : Chain 2 X :=
  let t₁ := 2 * Real.pi / 3
  let t₂ := 4 * Real.pi / 3
  let t₃ := 2 * Real.pi
  Finsupp.single (stdTriSimplex U (0, a) (t₁, a) (0, b)) (AN.orientSign (0, -1) (t₁, -1) (0, 1)) +
  Finsupp.single (stdTriSimplex U (t₁, a) (0, b) (t₁, b)) (AN.orientSign (t₁, -1) (0, 1) (t₁, 1)) +
  Finsupp.single (stdTriSimplex U (t₁, a) (t₂, a) (t₁, b)) (AN.orientSign (t₁, -1) (t₂, -1) (t₁, 1)) +
  Finsupp.single (stdTriSimplex U (t₂, a) (t₁, b) (t₂, b)) (AN.orientSign (t₂, -1) (t₁, 1) (t₂, 1)) +
  Finsupp.single (stdTriSimplex U (t₃, a) (t₂, a) (t₂, b)) (AN.orientSign (t₃, -1) (t₂, -1) (t₂, 1)) +
  Finsupp.single (stdTriSimplex U (t₃, a) (t₃, b) (t₂, b)) (AN.orientSign (t₃, -1) (t₃, 1) (t₂, 1))

theorem stdStripChain_neg_one_one {X : Type} [TopologicalSpace X] (U : C(ℝ × ℝ, X)) :
    stdStripChain U (-1) 1 = stdAnnulusChain U := rfl

theorem pushChain_stdStripChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : C(ℝ × ℝ, X)) (a b : ℝ) :
    pushChain f 2 (stdStripChain U a b) = stdStripChain (f.comp U) a b := by
  have hterm : ∀ p q r : ℝ × ℝ,
      f.comp (stdTriSimplex U p q r) = stdTriSimplex (f.comp U) p q r := fun _ _ _ =>
    ContinuousMap.ext fun _ => rfl
  unfold stdStripChain
  simp only [map_add, pushChain_single, hterm]

/-- Affine 1-simplex in `ℝ` from `u` to `v`. -/
def segSimplex (u v : ℝ) : Simplex 1 ℝ where
  toFun p := p.1 0 * u + p.1 1 * v
  continuous_toFun :=
    (((continuous_apply 0).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)

/-- The 3-segment 1-chain on `[0, 2π]` matching the top/bottom boundary of `stdStripChain`. -/
def loopChainRaw : Chain 1 ℝ :=
  let t₁ := 2 * Real.pi / 3
  let t₂ := 4 * Real.pi / 3
  let t₃ := 2 * Real.pi
  Finsupp.single (segSimplex 0 t₁) 1 +
  Finsupp.single (segSimplex t₁ t₂) 1 -
  Finsupp.single (segSimplex t₃ t₂) 1

def horizMap (c : ℝ) : C(ℝ, ℝ × ℝ) := ⟨fun t => (t, c), continuous_id.prod_mk continuous_const⟩
def vertMap (c : ℝ) : C(ℝ, ℝ × ℝ) := ⟨fun s => (c, s), continuous_const.prod_mk continuous_id⟩

private def stripEdge (p q : ℝ × ℝ) : Simplex 1 (ℝ × ℝ) where
  toFun w := (w.1 0 * p.1 + w.1 1 * q.1, w.1 0 * p.2 + w.1 1 * q.2)
  continuous_toFun :=
    ((((continuous_apply 0).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)).prod_mk
    ((((continuous_apply 0).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const))

private lemma stdTriSimplex_id_faces (a b c : ℝ × ℝ) :
    (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) a b c).comp (faceMap 1 0) = stripEdge b c ∧
    (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) a b c).comp (faceMap 1 1) = stripEdge a c ∧
    (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) a b c).comp (faceMap 1 2) = stripEdge a b := by
  have hsum : ∀ p : stdSimplex ℝ (Fin 2), p.1 0 + p.1 1 = 1 := fun p => by
    have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_,
      ContinuousMap.ext fun p => ?_⟩
  · have hs := hsum p; have h10 : 1 - p.1 1 = p.1 0 := by linarith
    change ((1 - (p.1 0 + p.1 1)) * a.1 + (p.1 0 + p.1 1 - p.1 1) * b.1 + p.1 1 * c.1,
        (1 - (p.1 0 + p.1 1)) * a.2 + (p.1 0 + p.1 1 - p.1 1) * b.2 + p.1 1 * c.2) =
      (p.1 0 * b.1 + p.1 1 * c.1, p.1 0 * b.2 + p.1 1 * c.2)
    exact Prod.ext (by rw [hs, h10]; ring) (by rw [hs, h10]; ring)
  · have hs := hsum p; have h0 : 1 - (0 + p.1 1) = p.1 0 := by linarith
    change ((1 - (0 + p.1 1)) * a.1 + (0 + p.1 1 - p.1 1) * b.1 + p.1 1 * c.1,
        (1 - (0 + p.1 1)) * a.2 + (0 + p.1 1 - p.1 1) * b.2 + p.1 1 * c.2) =
      (p.1 0 * a.1 + p.1 1 * c.1, p.1 0 * a.2 + p.1 1 * c.2)
    exact Prod.ext (by rw [h0]; ring) (by rw [h0]; ring)
  · have hs := hsum p; have h0 : 1 - (p.1 1 + 0) = p.1 0 := by linarith
    change ((1 - (p.1 1 + 0)) * a.1 + (p.1 1 + 0 - 0) * b.1 + 0 * c.1,
        (1 - (p.1 1 + 0)) * a.2 + (p.1 1 + 0 - 0) * b.2 + 0 * c.2) =
      (p.1 0 * a.1 + p.1 1 * b.1, p.1 0 * a.2 + p.1 1 * b.2)
    exact Prod.ext (by rw [h0]; ring) (by rw [h0]; ring)

private lemma boundary_stdTriSimplex_id (a b c : ℝ × ℝ) (m : ℤ) :
    boundary 2 (Finsupp.single (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) a b c) m) =
      Finsupp.single (stripEdge b c) m - Finsupp.single (stripEdge a c) m +
        Finsupp.single (stripEdge a b) m := by
  change boundaryPos 1 (Finsupp.single (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) a b c) m) = _
  rw [boundaryPos_single, Fin.sum_univ_three]
  obtain ⟨hf0, hf1, hf2⟩ := stdTriSimplex_id_faces a b c
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg]
  abel

private lemma horiz_seg (c u v : ℝ) :
    (horizMap c).comp (segSimplex u v) = stripEdge (u, c) (v, c) := by
  refine ContinuousMap.ext fun p => Prod.ext rfl ?_
  have hs : p.1 0 + p.1 1 = 1 := by have := p.2.2; rwa [Fin.sum_univ_two] at this
  change c = p.1 0 * c + p.1 1 * c
  calc c = (p.1 0 + p.1 1) * c := by rw [hs, one_mul]
    _ = p.1 0 * c + p.1 1 * c := by ring

private lemma vert_seg (c u v : ℝ) :
    (vertMap c).comp (segSimplex u v) = stripEdge (c, u) (c, v) := by
  refine ContinuousMap.ext fun p => Prod.ext ?_ rfl
  have hs : p.1 0 + p.1 1 = 1 := by have := p.2.2; rwa [Fin.sum_univ_two] at this
  change c = p.1 0 * c + p.1 1 * c
  calc c = (p.1 0 + p.1 1) * c := by rw [hs, one_mul]
    _ = p.1 0 * c + p.1 1 * c := by ring

theorem boundary_stdStripChain_id (a b : ℝ) :
    boundary 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) a b) =
      pushChain (horizMap b) 1 loopChainRaw -
      pushChain (horizMap a) 1 loopChainRaw +
      pushChain (vertMap 0) 1 (Finsupp.single (segSimplex a b) 1) -
      pushChain (vertMap (2 * Real.pi)) 1 (Finsupp.single (segSimplex a b) 1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := AN.annulus_orientSigns
  unfold stdStripChain loopChainRaw
  simp only [map_add, map_sub, pushChain_single, horiz_seg, vert_seg, s1, s2, s3, s4, s5, s6]
  simp only [boundary_stdTriSimplex_id]
  simp only [Finsupp.single_neg]
  abel

/-! ### 1D subdivision telescoping and Green's theorem on `[a, b] × [0, 2π]` -/

theorem ev_intervalIntegral_subdiv {ψ : ℝ → ℝ} (hψ : Continuous ψ) (u v : ℝ) (m : ℕ) :
    ev (fun e : C(DeltaQ 1, ℝ) => ∫ r in (e (vtx 1 0))..(e (vtx 1 1)), ψ r)
      (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex u v) 1))) = ∫ r in u..v, ψ r := by
  set G : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, ψ r
  have hstep : ∀ e : C(DeltaQ 1, ℝ),
      (∫ r in (e (vtx 1 0))..(e (vtx 1 1)), ψ r) =
        ev (fun p : C(DeltaQ 0, ℝ) => G (p (vtx 0 0))) (dL 0 (simplexChain e 1)) := by
    intro e
    rw [ev_dL1]
    dsimp only [G]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hψ.intervalIntegrable (μ := volume) 0 (e (vtx 1 0)))
      (hψ.intervalIntegrable (μ := volume) (e (vtx 1 0)) (e (vtx 1 1)))
    linarith
  have heq : ev (fun e : C(DeltaQ 1, ℝ) => ∫ r in (e (vtx 1 0))..(e (vtx 1 1)), ψ r)
      (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex u v) 1))) =
      (ev (fun p : C(DeltaQ 0, ℝ) => G (p (vtx 0 0))) ∘ₗ dL 0)
        (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex u v) 1))) := by
    refine eq_of_carried (carried_any _) _ _ fun e _ => ?_
    rw [ev_simplex, LinearMap.comp_apply, hstep e]
  rw [heq, LinearMap.comp_apply, Sp_d, Sp_zero_deg, toQ_single, one_zsmul, ev_dL1]
  have h0 : (segSimplex u v).comp (toStd 1) (vtx 1 0) = u := by
    simp [segSimplex, toStd, vtx, co]
  have h1 : (segSimplex u v).comp (toStd 1) (vtx 1 1) = v := by
    simp [segSimplex, toStd, vtx, co]
  rw [h0, h1]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hψ.intervalIntegrable (μ := volume) 0 u) (hψ.intervalIntegrable (μ := volume) u v)
  dsimp only [G]; linarith

theorem segInt_horiz (β : ℂ → ℂ →L[ℝ] ℝ) (c t₀ t₁ : ℝ) :
    segInt β ⟨c, t₀⟩ ⟨c, t₁⟩ = ∫ t in t₀..t₁, β ⟨c, t⟩ Complex.I := by
  by_cases hne : t₁ - t₀ = 0
  · have ht : t₁ = t₀ := sub_eq_zero.mp hne; subst ht
    rw [segInt_eq]; unfold pathInt
    have hd : ∀ r : ℝ, deriv (seg (⟨c, t₁⟩ : ℂ) ⟨c, t₁⟩) r = 0 := fun r => by
      simpa using (seg_deriv (⟨c, t₁⟩ : ℂ) ⟨c, t₁⟩ r).deriv
    simp [hd]
  · rw [segInt_eq]; unfold pathInt
    have hseg : ∀ r : ℝ, seg (⟨c, t₀⟩ : ℂ) ⟨c, t₁⟩ r = ⟨c, (t₁ - t₀) * r + t₀⟩ := fun r => by
      apply Complex.ext <;> simp [seg, Complex.real_smul]; ring
    have hder : ∀ r : ℝ, deriv (seg (⟨c, t₀⟩ : ℂ) ⟨c, t₁⟩) r = (t₁ - t₀) • Complex.I := fun r => by
      rw [(seg_deriv _ _ r).deriv]; apply Complex.ext <;> simp [Complex.real_smul]
    have hrew : (∫ r in (0 : ℝ)..1, β (seg ⟨c, t₀⟩ ⟨c, t₁⟩ r) (deriv (seg ⟨c, t₀⟩ ⟨c, t₁⟩) r)) =
        (t₁ - t₀) * ∫ r in (0 : ℝ)..1, β ⟨c, (t₁ - t₀) * r + t₀⟩ Complex.I := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [hseg r, hder r, _root_.map_smul, smul_eq_mul]
    rw [hrew, intervalIntegral.integral_comp_mul_add (f := fun t => β ⟨c, t⟩ Complex.I) hne]
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    congr 1 <;> ring

theorem segInt_vert (β : ℂ → ℂ →L[ℝ] ℝ) (c s₀ s₁ : ℝ) :
    segInt β ⟨s₀, c⟩ ⟨s₁, c⟩ = ∫ s in s₀..s₁, β ⟨s, c⟩ 1 := by
  by_cases hne : s₁ - s₀ = 0
  · have hs : s₁ = s₀ := sub_eq_zero.mp hne; subst hs
    rw [segInt_eq]; unfold pathInt
    have hd : ∀ r : ℝ, deriv (seg (⟨s₁, c⟩ : ℂ) ⟨s₁, c⟩) r = 0 := fun r => by
      simpa using (seg_deriv (⟨s₁, c⟩ : ℂ) ⟨s₁, c⟩ r).deriv
    simp [hd]
  · rw [segInt_eq]; unfold pathInt
    have hseg : ∀ r : ℝ, seg (⟨s₀, c⟩ : ℂ) ⟨s₁, c⟩ r = ⟨(s₁ - s₀) * r + s₀, c⟩ := fun r => by
      apply Complex.ext <;> simp [seg, Complex.real_smul]; ring
    have hder : ∀ r : ℝ, deriv (seg (⟨s₀, c⟩ : ℂ) ⟨s₁, c⟩) r = (s₁ - s₀) • (1 : ℂ) := fun r => by
      rw [(seg_deriv _ _ r).deriv]; apply Complex.ext <;> simp [Complex.real_smul]
    have hrew : (∫ r in (0 : ℝ)..1, β (seg ⟨s₀, c⟩ ⟨s₁, c⟩ r) (deriv (seg ⟨s₀, c⟩ ⟨s₁, c⟩) r)) =
        (s₁ - s₀) * ∫ r in (0 : ℝ)..1, β ⟨(s₁ - s₀) * r + s₀, c⟩ 1 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [hseg r, hder r, _root_.map_smul, smul_eq_mul]
    rw [hrew, intervalIntegral.integral_comp_mul_add (f := fun s => β ⟨s, c⟩ 1) hne]
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    congr 1 <;> ring

theorem green_rect_beta {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), beta h ⟨b, t⟩ Complex.I) -
    (∫ t in (0 : ℝ)..(2 * Real.pi), beta h ⟨a, t⟩ Complex.I) +
    (∫ s in a..b, beta h ⟨s, 0⟩ 1) -
    (∫ s in a..b, beta h ⟨s, 2 * Real.pi⟩ 1) =
      ∫ s in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), h ⟨s, t⟩ := by
  set β := beta h
  have hβ : ContDiff ℝ 1 β := beta_smooth hh
  have hmk' : Continuous (fun q : ℝ × ℝ => (⟨q.2, q.1⟩ : ℂ)) := by
    have h1 : (fun q : ℝ × ℝ => (⟨q.2, q.1⟩ : ℂ)) =
        fun q => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := by
      funext q; apply Complex.ext <;> simp
    rw [h1]
    exact (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  set Qs : ℝ × ℝ → ℝ := fun q => fderiv ℝ β ⟨q.2, q.1⟩ 1 Complex.I
  set Pt : ℝ × ℝ → ℝ := fun q => fderiv ℝ β ⟨q.2, q.1⟩ Complex.I 1
  have hQs_cont : Continuous Qs :=
    (((hβ.continuous_fderiv le_rfl).comp hmk').clm_apply continuous_const).clm_apply continuous_const
  have hPt_cont : Continuous Pt :=
    (((hβ.continuous_fderiv le_rfl).comp hmk').clm_apply continuous_const).clm_apply continuous_const
  have hftc_s : ∀ t : ℝ, (∫ s in a..b, Qs (t, s)) = β ⟨b, t⟩ Complex.I - β ⟨a, t⟩ Complex.I := by
    intro t
    have hint : IntervalIntegrable (fun s => Qs (t, s)) volume a b :=
      (hQs_cont.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable a b
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => β ⟨s, t⟩ Complex.I)
      (f' := fun s => Qs (t, s)) (fun s _ => ?_) hint
    have hline : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
      have h1 : (fun s : ℝ => (⟨s, t⟩ : ℂ)) = fun (s : ℝ) => (s : ℂ) + (t : ℂ) * Complex.I := by
        funext s; apply Complex.ext <;> simp
      rw [h1]; simpa using (hasDerivAt_id s).ofReal_comp.add_const ((t : ℂ) * Complex.I)
    have hcomp := (((hβ.differentiable le_rfl ⟨s, t⟩).hasFDerivAt).comp_hasDerivAt s hline)
    simpa [Qs] using (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp_hasDerivAt s hcomp
  have hftc_t : ∀ s : ℝ, (∫ t in (0 : ℝ)..(2 * Real.pi), Pt (t, s)) =
      β ⟨s, 2 * Real.pi⟩ 1 - β ⟨s, 0⟩ 1 := by
    intro s
    have hint : IntervalIntegrable (fun t => Pt (t, s)) volume 0 (2 * Real.pi) :=
      (hPt_cont.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 (2 * Real.pi)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => β ⟨s, t⟩ 1)
      (f' := fun t => Pt (t, s)) (fun t _ => ?_) hint
    have hline : HasDerivAt (fun t : ℝ => (⟨s, t⟩ : ℂ)) Complex.I t := by
      have h1 : (fun t : ℝ => (⟨s, t⟩ : ℂ)) = fun (t : ℝ) => (s : ℂ) + (t : ℂ) * Complex.I := by
        funext t; apply Complex.ext <;> simp
      rw [h1]; simpa using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)
    have hcomp := (((hβ.differentiable le_rfl ⟨s, t⟩).hasFDerivAt).comp_hasDerivAt t hline)
    simpa [Pt] using (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp_hasDerivAt t hcomp
  have hfub : (∫ s in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), Qs (t, s)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in a..b, Qs (t, s) := by
    rw [← integral_rect_eq_iterated_symm (by positivity) hab hQs_cont,
      integral_rect_eq_iterated (by positivity) hab hQs_cont]
  have hsub_int : (∫ s in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), h ⟨s, t⟩) =
      (∫ s in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), Qs (t, s)) -
      (∫ s in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), Pt (t, s)) := by
    have hpt : ∀ s t : ℝ, h ⟨s, t⟩ = Qs (t, s) - Pt (t, s) := fun s t => by
      have hd := beta_d hh ⟨s, t⟩ 1 Complex.I
      have hdet : det2 (1 : ℂ) Complex.I = 1 := by simp [det2]
      rw [hdet, mul_one] at hd; exact hd.symm
    have h1 : ∀ s : ℝ, (∫ t in (0 : ℝ)..(2 * Real.pi), h ⟨s, t⟩) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), Qs (t, s)) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), Pt (t, s)) := fun s => by
      simp_rw [hpt s]
      exact intervalIntegral.integral_sub
        ((hQs_cont.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _)
        ((hPt_cont.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _)
    simp_rw [h1]
    have hQint : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), Qs (t, s)) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => Qs (t, s)) (hQs_cont.comp continuous_swap) 0 (2 * Real.pi)).intervalIntegrable a b
    have hPint : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), Pt (t, s)) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => Pt (t, s)) (hPt_cont.comp continuous_swap) 0 (2 * Real.pi)).intervalIntegrable a b
    exact intervalIntegral.integral_sub hQint hPint
  rw [hsub_int, hfub]
  simp_rw [hftc_s, hftc_t]
  have hβb : Continuous (fun t : ℝ => β ⟨b, t⟩ Complex.I) :=
    ((hβ.continuous.comp (hmk'.comp (continuous_id.prod_mk continuous_const))).clm_apply continuous_const)
  have hβa : Continuous (fun t : ℝ => β ⟨a, t⟩ Complex.I) :=
    ((hβ.continuous.comp (hmk'.comp (continuous_id.prod_mk continuous_const))).clm_apply continuous_const)
  have hβ2 : Continuous (fun s : ℝ => β ⟨s, 2 * Real.pi⟩ 1) :=
    ((hβ.continuous.comp (hmk'.comp (continuous_const.prod_mk continuous_id))).clm_apply continuous_const)
  have hβ0 : Continuous (fun s : ℝ => β ⟨s, 0⟩ 1) :=
    ((hβ.continuous.comp (hmk'.comp (continuous_const.prod_mk continuous_id))).clm_apply continuous_const)
  rw [intervalIntegral.integral_sub (hβb.intervalIntegrable _ _) (hβa.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hβ2.intervalIntegrable _ _) (hβ0.intervalIntegrable _ _)]
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
end
