import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit

/-!
# Floer Kernel Gluing Associativity Split Specifications

Shared definitions and four independent flat proof obligations decomposing
`FloerGluingAssocStep` (Pardon arXiv:1309.2370v6, §C.13.5, pp. 197–199;
Floer–Hofer [FH93], Theorem 10):

1. `TripleFamilyTransportStep`: continuous stabilization family path transport and
   conjugation naturality of `stabilizationScalar`.
2. `TripleGluingGeometryStep`: continuous three-piece pregluing family interpolating
   left-iterated and right-iterated glued stages with uniform neck gaps.
3. `TripleGluingLinearStep`: three-fold linear Fredholm gluing, continuous orthogonal
   projection onto the stabilized kernel, and uniform `1/2` `L^2` lower bound.
4. `TripleEndpointCompareStep`: two-fold `L^2` projection error estimate and positive
   endpoint determinant comparison against the iterated left/right gluing equivalences.
-/

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace ImplicitAtlas.Full.EL.FloerGluingAssoc

/-- Standard Euclidean inner product on `Aux n = Fin n → ℝ`. -/
noncomputable def stdAuxInnerProduct (n : ℕ) : AuxInnerProduct n where
  inner :=
    { toFun := fun a =>
        { toFun := fun b => ∑ i : Fin n, a i * b i
          map_add' := fun b c => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r b => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun r a => LinearMap.ext fun b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  symm := fun a b => show (∑ i : Fin n, a i * b i) = ∑ i : Fin n, b i * a i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  nonneg := fun a => show 0 ≤ ∑ i : Fin n, a i * a i from
    Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  pos := fun a => by
    change (∑ i : Fin n, a i * a i) = 0 ↔ a = 0
    constructor
    · intro h
      have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), a i * a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).mp h
      funext i
      exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
    · rintro rfl
      simp

/-- Product of two `ℝ`-linear equivalences. -/
noncomputable def prodLinearEquiv {A A' B B' : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    [AddCommGroup B] [Module ℝ B] [AddCommGroup B'] [Module ℝ B']
    (u : A ≃ₗ[ℝ] A') (v : B ≃ₗ[ℝ] B') : (A × B) ≃ₗ[ℝ] (A' × B') where
  toFun x := (u x.1, v x.2)
  invFun y := (u.symm y.1, v.symm y.2)
  left_inv x := Prod.ext (u.symm_apply_apply x.1) (v.symm_apply_apply x.2)
  right_inv y := Prod.ext (u.apply_symm_apply y.1) (v.apply_symm_apply y.2)
  map_add' x y := Prod.ext (map_add u x.1 y.1) (map_add v x.2 y.2)
  map_smul' r x := Prod.ext (map_smul u r x.1) (map_smul v r x.2)

/-- Canonical order-preserving cast between `Aux n` and `Aux m` for `n = m`. -/
noncomputable def auxCast {n m : ℕ} (h : n = m) : Aux n ≃ₗ[ℝ] Aux m :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)

/-- Canonical right-associated join `(Aux n₁ × (Aux n₂ × Aux n₃)) ≃ₗ[ℝ] Aux (n₁ + (n₂ + n₃))`. -/
noncomputable def tripleAuxJoin (n₁ n₂ n₃ : ℕ) :
    (Aux n₁ × (Aux n₂ × Aux n₃)) ≃ₗ[ℝ] Aux (n₁ + (n₂ + n₃)) where
  toFun x i := Fin.addCases x.1 (fun j => Fin.addCases x.2.1 x.2.2 j) i
  invFun a :=
    (fun i => a (Fin.castAdd (n₂ + n₃) i),
      (fun j => a (Fin.natAdd n₁ (Fin.castAdd n₃ j)),
       fun k => a (Fin.natAdd n₁ (Fin.natAdd n₂ k))))
  left_inv x := by
    rcases x with ⟨a₁, a₂, a₃⟩
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right, Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
    · simp [Fin.addCases_left]
    · refine Fin.addCases (fun j => ?_) (fun k => ?_) jk
      · simp [Fin.addCases_right, Fin.addCases_left]
      · simp [Fin.addCases_right]
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
    · simp [Fin.addCases_left]
    · refine Fin.addCases (fun j => ?_) (fun k => ?_) jk
      · simp [Fin.addCases_right, Fin.addCases_left]
      · simp [Fin.addCases_right]
  map_smul' r x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
    · simp [Fin.addCases_left]
    · refine Fin.addCases (fun j => ?_) (fun k => ?_) jk
      · simp [Fin.addCases_right, Fin.addCases_left]
      · simp [Fin.addCases_right]

/-- Cast `stabilizedKernel D L₁ ≃ₗ[ℝ] stabilizedKernel D L₂` along `n₁ = n₂` and `HEq L₁ L₂`. -/
noncomputable def stabilizedKernelCast {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y)
    {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y) (L₂ : Aux n₂ →ₗ[ℝ] Y)
    (hn : n₁ = n₂) (hL : HEq L₁ L₂) :
    stabilizedKernel D L₁ ≃ₗ[ℝ] stabilizedKernel D L₂ where
  toFun x := ⟨(auxCast hn x.1.1, x.1.2), by
    subst hn
    cases eq_of_heq hL
    have hx : auxCast rfl x.1.1 = x.1.1 := by funext i; rfl
    rw [hx]
    exact x.2⟩
  invFun x := ⟨((auxCast hn).symm x.1.1, x.1.2), by
    subst hn
    cases eq_of_heq hL
    have hx : (auxCast rfl).symm x.1.1 = x.1.1 := by funext i; rfl
    rw [hx]
    exact x.2⟩
  left_inv x := Subtype.ext (Prod.ext ((auxCast hn).symm_apply_apply _) rfl)
  right_inv x := Subtype.ext (Prod.ext ((auxCast hn).apply_symm_apply _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) rfl)
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) rfl)

/-- Conjugation isomorphism on stabilized kernels. -/
noncomputable def stabilizedKernelConj {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (L₂ : Aux n₂ →ₗ[ℝ] Y) (u : Aux n₁ ≃ₗ[ℝ] Aux n₂)
    (hu : ∀ a, f (L₁ a) = L₂ (u a)) :
    stabilizedKernel D L₁ ≃ₗ[ℝ] stabilizedKernel (conjugated D e f) L₂ where
  toFun x := ⟨(u x.1.1, e x.1.2), by
    change L₂ (u x.1.1) + f (D (e.symm (e x.1.2))) = 0
    rw [e.symm_apply_apply, ← hu, ← map_add]
    have hx : L₁ x.1.1 + D x.1.2 = 0 := x.2
    rw [hx, map_zero]⟩
  invFun y := ⟨(u.symm y.1.1, e.symm y.1.2), by
    change L₁ (u.symm y.1.1) + D (e.symm y.1.2) = 0
    apply f.injective
    rw [map_add, map_zero, hu, u.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (Prod.ext (u.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv y := Subtype.ext (Prod.ext (u.apply_symm_apply _) (e.apply_symm_apply _))
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

/-- Equality cast on stabilized kernels along `D₁ = D₂`. -/
noncomputable def stabilizedKernelEq {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D₁ D₂ : W →L[ℝ] Y} {n : ℕ} {L : Aux n →ₗ[ℝ] Y}
    (hD : D₁ = D₂) : stabilizedKernel D₁ L ≃ₗ[ℝ] stabilizedKernel D₂ L where
  toFun x := ⟨x.1, by subst hD; exact x.2⟩
  invFun x := ⟨x.1, by subst hD; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A modelled Floer datum whose map is smooth and constant equal to the asymptotic orbits
outside `|s| ≥ R`. -/
noncomputable def IsSmoothEndConstantAt {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (R : ℕ) : Prop :=
  (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m.stage.map.outward true)) ∧
  ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
    m.stage.map.outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)

/-- Uniform compact support bound `|s| ≤ R` for a `FloerCompactStabilization`. -/
noncomputable def StabilizationSupportedAt {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C : FloerCompactStabilization m) (R : ℕ) : Prop :=
  ∀ a : Aux C.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m.tgt.rel (C.L a) η ∧
    ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| → η y = 0

/-- A matching triple of smooth, end-constant Floer data with uniform support radius `R₀`,
compactly supported surjective stabilizations, and intermediate orbit tubes. -/
structure SmoothTripleData (T : FloerTarget) (p q r s : FloerEnd T) (k : ℕ) (δ : ℝ) : Type 1 where
  m₁ : FloerModelledDatum T p q k δ
  m₂ : FloerModelledDatum T q r k δ
  m₃ : FloerModelledDatum T r s k δ
  h₁₂ : m₁.stage.path.matches m₂.stage.path
  h₂₃ : m₂.stage.path.matches m₃.stage.path
  C₁ : FloerCompactStabilization m₁
  C₂ : FloerCompactStabilization m₂
  C₃ : FloerCompactStabilization m₃
  A_q : FloerTube q
  A_r : FloerTube r
  R₀ : ℕ
  hR₁ : m₁.R ≤ R₀
  hR₂ : m₂.R ≤ R₀
  hR₃ : m₃.R ≤ R₀
  hSmooth₁ : IsSmoothEndConstantAt m₁ R₀
  hSmooth₂ : IsSmoothEndConstantAt m₂ R₀
  hSmooth₃ : IsSmoothEndConstantAt m₃ R₀
  hSupp₁ : StabilizationSupportedAt C₁ R₀
  hSupp₂ : StabilizationSupportedAt C₂ R₀
  hSupp₃ : StabilizationSupportedAt C₃ R₀

namespace SmoothTripleData

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  (D : SmoothTripleData T p q r s k δ)

/-- Total auxiliary dimension `n₁ + (n₂ + n₃)`. -/
noncomputable abbrev n : ℕ := D.C₁.n + (D.C₂.n + D.C₃.n)

/-- Triple product of the three stabilized kernels. -/
noncomputable abbrev K : Type :=
  stabilizedKernel D.m₁.op D.C₁.L ×
    (stabilizedKernel D.m₂.op D.C₂.L × stabilizedKernel D.m₃.op D.C₃.L)

end SmoothTripleData

/-- Canonical squared `L²` norm of a section `w : m.W` over one period. -/
noncomputable def floerL2NormSq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (w : m.W) : ℝ :=
  let ξ := Classical.choose (m.src.isRealization.exists_rep w)
  ∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1},
    m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)

/-- Squared `L² ⊕ ℓ²` norm of a stabilized kernel vector `(a, w) : Aux n × m.W`. -/
noncomputable def stabilizedL2NormSq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (n : ℕ) (x : Aux n × m.W) : ℝ :=
  (∑ i : Fin n, (x.1 i) ^ 2) + floerL2NormSq m x.2

/-- Direct-sum `L² ⊕ ℓ²` norm on `D.K = K₁ × (K₂ × K₃)`. -/
noncomputable def tripleL2Norm {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (x : D.K) : ℝ :=
  Real.sqrt
    (stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
      stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 +
      stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1)

/-- `L² ⊕ ℓ²` norm on `Aux N × W` induced by a continuous symmetric bilinear form `inner` on `W`. -/
noncomputable def gluedL2Norm {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (inner : W →L[ℝ] W →L[ℝ] ℝ) (x : Aux N × W) : ℝ :=
  Real.sqrt ((∑ i : Fin N, (x.1 i) ^ 2) + inner x.2 x.2)

/-- Centers of the three pieces in the left-associated iterated pregluing `(m₁ #_{L₁} m₂) #_{L₂} m₃`. -/
noncomputable def tripleCentersL (L₁ L₂ : ℝ) : ℝ × ℝ × ℝ := (L₂ + L₁, L₂ - L₁, -L₂)

/-- Centers of the three pieces in the right-associated iterated pregluing `m₁ #_{L'₁} (m₂ #_{L'₂} m₃)`. -/
noncomputable def tripleCentersR (L'₂ L'₁ : ℝ) : ℝ × ℝ × ℝ := (L'₁, -L'₁ + L'₂, -L'₁ - L'₂)

/-- Pointwise agreement of a path and map with the triple-glued path and map at centers `c`. -/
noncomputable def IsTripleGluedPair {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (path : FloerCylinderPath T p s) (map : FloerCylinderMap T p s) : Prop :=
  let mid₁₂ := (c.1 + c.2.1) / 2
  let mid₂₃ := (c.2.1 + c.2.2) / 2
  (∀ x : ℝ, mid₁₂ ≤ x →
    path.H x = D.m₁.stage.path.H (x - c.1) ∧ path.J x = D.m₁.stage.path.J (x - c.1)) ∧
  (∀ x : ℝ, mid₂₃ ≤ x → x ≤ mid₁₂ →
    path.H x = D.m₂.stage.path.H (x - c.2.1) ∧ path.J x = D.m₂.stage.path.J (x - c.2.1)) ∧
  (∀ x : ℝ, x ≤ mid₂₃ →
    path.H x = D.m₃.stage.path.H (x - c.2.2) ∧ path.J x = D.m₃.stage.path.J (x - c.2.2)) ∧
  (∀ (t : FloerTime) (x : ℝ), mid₁₂ ≤ x → map.u (t, x) = D.m₁.stage.map.u (t, x - c.1)) ∧
  (∀ (t : FloerTime) (x : ℝ), mid₂₃ ≤ x → x ≤ mid₁₂ →
    map.u (t, x) = D.m₂.stage.map.u (t, x - c.2.1)) ∧
  (∀ (t : FloerTime) (x : ℝ), x ≤ mid₂₃ → map.u (t, x) = D.m₃.stage.map.u (t, x - c.2.2))

/-- Explicit triple pregluing cutoff formula on representatives at centers `c = (c₁, c₂, c₃)`. -/
noncomputable def triplePreglueRep {E : Type} [AddCommGroup E] [Module ℝ E]
    (c : ℝ × ℝ × ℝ) (ξ₁ ξ₂ ξ₃ : PlaneCoord → E) (y : PlaneCoord) : E :=
  let mid₁₂ := (c.1 + c.2.1) / 2
  let mid₂₃ := (c.2.1 + c.2.2) / 2
  floerCut (y 1 - mid₁₂) • ξ₁ (y - !₂[0, c.1]) +
    (floerCut (mid₁₂ - y 1) * floerCut (y 1 - mid₂₃)) • ξ₂ (y - !₂[0, c.2.1]) +
    floerCut (mid₂₃ - y 1) • ξ₃ (y - !₂[0, c.2.2])

/-- Left-associated iterated gluing data `(m₁ #_{L₁} m₂) #_{L₂} m₃`. -/
structure LeftIteratedGluing {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (L₁ L₂ : ℝ) : Type 1 where
  d₁₂ : FloerGluingDiagram D.m₁ D.m₂
  hpre₁₂ : d₁₂.IsPregluing D.A_q L₁
  hl2₁₂ : d₁₂.L2Sub = ⊤
  S₁₂ : FloerStabilization d₁₂
  κ₁₂ : (stabilizedKernel D.m₁.op S₁₂.L₁ × stabilizedKernel D.m₂.op S₁₂.L₂) ≃ₗ[ℝ]
    stabilizedKernel d₁₂.glued.op S₁₂.L₃
  hmatch₁₂ : S₁₂.Matches D.C₁ D.C₂ (stdAuxInnerProduct (D.C₁.n + D.C₂.n))
  hglued₁₂ : S₁₂.Glued κ₁₂
  dL : FloerGluingDiagram d₁₂.glued D.m₃
  hpreL : dL.IsPregluing D.A_r L₂
  hl2L : dL.L2Sub = ⊤
  SL : FloerStabilization dL
  κL : (stabilizedKernel d₁₂.glued.op SL.L₁ × stabilizedKernel D.m₃.op SL.L₂) ≃ₗ[ℝ]
    stabilizedKernel dL.glued.op SL.L₃
  hmatchL : SL.Matches ⟨S₁₂.n₁ + S₁₂.n₂, S₁₂.L₃, S₁₂.surj₃, S₁₂.away₃⟩ D.C₃
    (stdAuxInnerProduct ((S₁₂.n₁ + S₁₂.n₂) + D.C₃.n))
  hgluedL : SL.Glued κL

/-- Right-associated iterated gluing data `m₁ #_{L'₁} (m₂ #_{L'₂} m₃)`. -/
structure RightIteratedGluing {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (L'₂ L'₁ : ℝ) : Type 1 where
  d₂₃ : FloerGluingDiagram D.m₂ D.m₃
  hpre₂₃ : d₂₃.IsPregluing D.A_r L'₂
  hl2₂₃ : d₂₃.L2Sub = ⊤
  S₂₃ : FloerStabilization d₂₃
  κ₂₃ : (stabilizedKernel D.m₂.op S₂₃.L₁ × stabilizedKernel D.m₃.op S₂₃.L₂) ≃ₗ[ℝ]
    stabilizedKernel d₂₃.glued.op S₂₃.L₃
  hmatch₂₃ : S₂₃.Matches D.C₂ D.C₃ (stdAuxInnerProduct (D.C₂.n + D.C₃.n))
  hglued₂₃ : S₂₃.Glued κ₂₃
  dR : FloerGluingDiagram D.m₁ d₂₃.glued
  hpreR : dR.IsPregluing D.A_q L'₁
  hl2R : dR.L2Sub = ⊤
  SR : FloerStabilization dR
  κR : (stabilizedKernel D.m₁.op SR.L₁ × stabilizedKernel d₂₃.glued.op SR.L₂) ≃ₗ[ℝ]
    stabilizedKernel dR.glued.op SR.L₃
  hmatchR : SR.Matches D.C₁ ⟨S₂₃.n₁ + S₂₃.n₂, S₂₃.L₃, S₂₃.surj₃, S₂₃.away₃⟩
    (stdAuxInnerProduct (D.C₁.n + (S₂₃.n₁ + S₂₃.n₂)))
  hgluedR : SR.Glued κR

namespace LeftIteratedGluing

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ} (gL : LeftIteratedGluing D L₁ L₂)

noncomputable def dimEq : gL.SL.n₁ + gL.SL.n₂ = D.n := by
  have h1 : gL.SL.n₁ = gL.S₁₂.n₁ + gL.S₁₂.n₂ := gL.hmatchL.1
  have h2 : gL.SL.n₂ = D.C₃.n := gL.hmatchL.2.1
  have h3 : gL.S₁₂.n₁ = D.C₁.n := gL.hmatch₁₂.1
  have h4 : gL.S₁₂.n₂ = D.C₂.n := gL.hmatch₁₂.2.1
  dsimp only [SmoothTripleData.n]
  omega

noncomputable def auxToStd : Aux (gL.SL.n₁ + gL.SL.n₂) ≃ₗ[ℝ] Aux D.n :=
  auxCast gL.dimEq

noncomputable def iteratedKernelEquiv :
    D.K ≃ₗ[ℝ] stabilizedKernel gL.dL.glued.op gL.SL.L₃ :=
  let e1 : stabilizedKernel D.m₁.op D.C₁.L ≃ₗ[ℝ] stabilizedKernel D.m₁.op gL.S₁₂.L₁ :=
    stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
  let e2 : stabilizedKernel D.m₂.op D.C₂.L ≃ₗ[ℝ] stabilizedKernel D.m₂.op gL.S₁₂.L₂ :=
    stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
  let e12 : stabilizedKernel gL.d₁₂.glued.op gL.S₁₂.L₃ ≃ₗ[ℝ]
      stabilizedKernel gL.d₁₂.glued.op gL.SL.L₁ :=
    stabilizedKernelCast gL.d₁₂.glued.op gL.S₁₂.L₃ gL.SL.L₁ gL.hmatchL.1.symm gL.hmatchL.2.2.1.symm
  let e3 : stabilizedKernel D.m₃.op D.C₃.L ≃ₗ[ℝ] stabilizedKernel D.m₃.op gL.SL.L₂ :=
    stabilizedKernelCast D.m₃.op D.C₃.L gL.SL.L₂ gL.hmatchL.2.1.symm gL.hmatchL.2.2.2.1.symm
  ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    (prodLinearEquiv ((prodLinearEquiv e1 e2).trans (gL.κ₁₂.trans e12)) e3)).trans gL.κL

end LeftIteratedGluing

namespace RightIteratedGluing

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ} (gR : RightIteratedGluing D L'₂ L'₁)

noncomputable def dimEq : gR.SR.n₁ + gR.SR.n₂ = D.n := by
  have h1 : gR.SR.n₁ = D.C₁.n := gR.hmatchR.1
  have h2 : gR.SR.n₂ = gR.S₂₃.n₁ + gR.S₂₃.n₂ := gR.hmatchR.2.1
  have h3 : gR.S₂₃.n₁ = D.C₂.n := gR.hmatch₂₃.1
  have h4 : gR.S₂₃.n₂ = D.C₃.n := gR.hmatch₂₃.2.1
  dsimp only [SmoothTripleData.n]
  omega

noncomputable def auxToStd : Aux (gR.SR.n₁ + gR.SR.n₂) ≃ₗ[ℝ] Aux D.n :=
  auxCast gR.dimEq

noncomputable def iteratedKernelEquiv :
    D.K ≃ₗ[ℝ] stabilizedKernel gR.dR.glued.op gR.SR.L₃ :=
  let e1 : stabilizedKernel D.m₁.op D.C₁.L ≃ₗ[ℝ] stabilizedKernel D.m₁.op gR.SR.L₁ :=
    stabilizedKernelCast D.m₁.op D.C₁.L gR.SR.L₁ gR.hmatchR.1.symm gR.hmatchR.2.2.1.symm
  let e2 : stabilizedKernel D.m₂.op D.C₂.L ≃ₗ[ℝ] stabilizedKernel D.m₂.op gR.S₂₃.L₁ :=
    stabilizedKernelCast D.m₂.op D.C₂.L gR.S₂₃.L₁ gR.hmatch₂₃.1.symm gR.hmatch₂₃.2.2.1.symm
  let e3 : stabilizedKernel D.m₃.op D.C₃.L ≃ₗ[ℝ] stabilizedKernel D.m₃.op gR.S₂₃.L₂ :=
    stabilizedKernelCast D.m₃.op D.C₃.L gR.S₂₃.L₂ gR.hmatch₂₃.2.1.symm gR.hmatch₂₃.2.2.2.1.symm
  let e23 : stabilizedKernel gR.d₂₃.glued.op gR.S₂₃.L₃ ≃ₗ[ℝ]
      stabilizedKernel gR.d₂₃.glued.op gR.SR.L₂ :=
    stabilizedKernelCast gR.d₂₃.glued.op gR.S₂₃.L₃ gR.SR.L₂ gR.hmatchR.2.1.symm gR.hmatchR.2.2.2.1.symm
  (prodLinearEquiv e1 ((prodLinearEquiv e2 e3).trans (gR.κ₂₃.trans e23))).trans gR.κR

end RightIteratedGluing

/-- Continuous family of triple-glued Floer data joining `gL.dL.glued` to `gR.dR.glued`. -/
structure TripleGluingFamily {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (L₁ L₂ L'₂ L'₁ : ℝ)
    (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁) : Type 1 where
  c : Interval → ℝ × ℝ × ℝ
  continuous_c : Continuous c
  c_zero : c 0 = tripleCentersL L₁ L₂
  c_one : c 1 = tripleCentersR L'₂ L'₁
  c_gaps : ∀ τ : Interval,
    min (2 * L₁) (2 * L'₁ - L'₂) ≤ (c τ).1 - (c τ).2.1 ∧
    min (2 * L₂ - L₁) (2 * L'₂) ≤ (c τ).2.1 - (c τ).2.2
  W : Type
  Y : Type
  [instW : NormedAddCommGroup W]
  [instSW : NormedSpace ℝ W]
  [instY : NormedAddCommGroup Y]
  [instSY : NormedSpace ℝ Y]
  [completeW : CompleteSpace W]
  [completeY : CompleteSpace Y]
  entry : gL.dL.glued.W ≃L[ℝ] W
  exit : gL.dL.glued.Y ≃L[ℝ] Y
  entry' : gR.dR.glued.W ≃L[ℝ] W
  exit' : gR.dR.glued.Y ≃L[ℝ] Y
  conj : Conjugation gL.dL.glued.op entry exit
  conj' : Conjugation gR.dR.glued.op entry' exit'
  path : Path (⟨conjugated gL.dL.glued.op entry exit, conj.fredholm⟩ : Locus W Y)
    (⟨conjugated gR.dR.glued.op entry' exit', conj'.fredholm⟩ : Locus W Y)
  family : FloerDataFamily gL.dL.glued gR.dR.glued W Y entry exit entry' exit'
    (fun t => (path t).1)
  weight_const : ∀ τ : Interval, family.weight τ = δ
  stage_triple : ∀ τ : Interval,
    IsTripleGluedPair D (c τ) (family.stage τ).path (family.stage τ).map
  M : Interval → (Aux D.n →L[ℝ] Y)
  continuous_M : Continuous M
  M_rep : ∀ (τ : Interval) (a₁ : Aux D.C₁.n) (a₂ : Aux D.C₂.n) (a₃ : Aux D.C₃.n)
    (η₁ η₂ η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₁.tgt.rel (D.C₁.L a₁) η₁ → D.m₂.tgt.rel (D.C₂.L a₂) η₂ → D.m₃.tgt.rel (D.C₃.L a₃) η₃ →
    letI := family.normedYs τ
    letI := family.spaceYs τ
    ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      (family.tgt τ).rel (family.Ψ τ (M τ (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃))))) η ∧
      AEEqOnPlane η (fun y =>
        η₁ (y - !₂[0, (c τ).1]) + η₂ (y - !₂[0, (c τ).2.1]) + η₃ (y - !₂[0, (c τ).2.2]))
  M_zero : ∀ a : Aux (gL.SL.n₁ + gL.SL.n₂), M 0 (gL.auxToStd a) = exit (gL.SL.L₃ a)
  M_one : ∀ a : Aux (gR.SR.n₁ + gR.SR.n₂), M 1 (gR.auxToStd a) = exit' (gR.SR.L₃ a)
  G : Interval → (D.K →L[ℝ] Aux D.n × W)
  continuous_G : Continuous G
  G_aux : ∀ (τ : Interval) (x : D.K),
    (G τ x).1 = tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (x.1.1.1, (x.2.1.1.1, x.2.2.1.1))
  G_rep : ∀ (τ : Interval) (x : D.K) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
    D.m₁.src.rel x.1.1.2 ξ₁ → D.m₂.src.rel x.2.1.1.2 ξ₂ → D.m₃.src.rel x.2.2.1.2 ξ₃ →
    letI := family.normedWs τ
    letI := family.spaceWs τ
    ∃ ξ : PlaneCoord → T.E, (family.src τ).rel (family.Φ τ (G τ x).2) ξ ∧
      AEEqOnPlane ξ (triplePreglueRep (c τ) ξ₁ ξ₂ ξ₃)
  inner : Interval → (W →L[ℝ] W →L[ℝ] ℝ)
  continuous_inner : Continuous inner
  inner_symm : ∀ τ x z, inner τ x z = inner τ z x
  inner_nonneg : ∀ τ x, 0 ≤ inner τ x x
  inner_pos : ∀ τ x, inner τ x x = 0 ↔ x = 0
  inner_l2 : ∀ (τ : Interval) (x z : W) (ξ ζ : PlaneCoord → T.E),
    letI := family.normedWs τ
    letI := family.spaceWs τ
    (family.src τ).rel (family.Φ τ x) ξ → (family.src τ).rel (family.Φ τ z) ζ →
    MeasureTheory.IntegrableOn (fun y : PlaneCoord =>
        (family.stage τ).includeData.1.raw.floerMetric (y 1)
          (floerPoint (family.stage τ).map y) (ξ y) (ζ y)) {y | 0 ≤ y 0 ∧ y 0 < 1} ∧
      inner τ x z = ∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1},
        (family.stage τ).includeData.1.raw.floerMetric (y 1)
          (floerPoint (family.stage τ).map y) (ξ y) (ζ y)

attribute [instance] TripleGluingFamily.instW TripleGluingFamily.instSW TripleGluingFamily.instY
  TripleGluingFamily.instSY TripleGluingFamily.completeW TripleGluingFamily.completeY

namespace TripleGluingFamily

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
  (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)

/-- The `FloerTransport` from `gL.dL.glued` to `gR.dR.glued` carried by `F`. -/
noncomputable def transport : FloerTransport gL.dL.glued gR.dR.glued where
  W := F.W
  Y := F.Y
  entry := F.entry
  exit := F.exit
  entry' := F.entry'
  exit' := F.exit'
  conj := F.conj
  conj' := F.conj'
  path := F.path
  geometric := ⟨F.family⟩

/-- The conjugated left-iterated kernel isomorphism into `stabilizedKernel (F.path 0).val (F.M 0)`. -/
noncomputable def leftIteratedEquiv :
    D.K ≃ₗ[ℝ] stabilizedKernel (F.path 0).val (F.M 0).toLinearMap :=
  (gL.iteratedKernelEquiv.trans
    (stabilizedKernelConj gL.dL.glued.op F.entry F.exit gL.SL.L₃ (F.M 0).toLinearMap
      gL.auxToStd (fun a => (F.M_zero a).symm))).trans
    (stabilizedKernelEq (congrArg Subtype.val F.path.source).symm)

/-- The conjugated right-iterated kernel isomorphism into `stabilizedKernel (F.path 1).val (F.M 1)`. -/
noncomputable def rightIteratedEquiv :
    D.K ≃ₗ[ℝ] stabilizedKernel (F.path 1).val (F.M 1).toLinearMap :=
  (gR.iteratedKernelEquiv.trans
    (stabilizedKernelConj gR.dR.glued.op F.entry' F.exit' gR.SR.L₃ (F.M 1).toLinearMap
      gR.auxToStd (fun a => (F.M_one a).symm))).trans
    (stabilizedKernelEq (congrArg Subtype.val F.path.target).symm)

end TripleGluingFamily

/-- Predicate saying `Ψτ : D.K →L[ℝ] Aux D.n × F.W` is the `(stdAuxInnerProduct D.n + F.inner τ)`-
orthogonal projection of `F.G τ` onto `stabilizedKernel (F.path τ).val (F.M τ).toLinearMap`, and
maps `D.K` bijectively onto that kernel. -/
structure TripleOrthogonalProj {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (Ψτ : D.K →L[ℝ] Aux D.n × F.W) : Prop where
  mem : ∀ x : D.K, Ψτ x ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap)
  ortho : ∀ (x : D.K) (z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap),
    (stdAuxInnerProduct D.n).inner ((F.G τ x).1 - (Ψτ x).1) z.1.1 +
      F.inner τ ((F.G τ x).2 - (Ψτ x).2) z.1.2 = 0
  bijective : Function.Bijective
    (fun x : D.K => (⟨Ψτ x, mem x⟩ : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap))

/-- The linear equivalence induced by `TripleOrthogonalProj`. -/
noncomputable def TripleOrthogonalProj.equiv {T : FloerTarget} {p q r s : FloerEnd T}
    {k : ℕ} {δ : ℝ} {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    {F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR} {τ : Interval}
    {Ψτ : D.K →L[ℝ] Aux D.n × F.W} (hP : TripleOrthogonalProj F τ Ψτ) :
    D.K ≃ₗ[ℝ] stabilizedKernel (F.path τ).val (F.M τ).toLinearMap :=
  LinearEquiv.ofBijective (Ψτ.toLinearMap.codRestrict _ hP.mem) hP.bijective

/-- Pillar 1 (`XT3_FA2_HOFER_GLUE_ASSOC_TRANS`): abstract determinant-line path transport along
continuously varying surjective stabilizations and continuous kernel frames, plus conjugation
naturality of `stabilizationScalar`. -/
noncomputable def TripleFamilyTransportStep : Prop :=
  (∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {N : ℕ} (h : PathLifting) {a b : Locus W Y} (p : Path a b)
      (M : Interval → (Aux N →L[ℝ] Y)) (_hM : Continuous M)
      (_hsurj : ∀ τ : Interval, Function.Surjective (stabilizedValue (p τ).val (M τ).toLinearMap))
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (Ψ : Interval → (V →L[ℝ] Aux N × W)) (_hΨ : Continuous Ψ)
      (hmem : ∀ τ v, Ψ τ v ∈ LinearMap.ker (stabilizedValue (p τ).val (M τ).toLinearMap))
      (hbij : ∀ τ, Function.Bijective (fun v =>
        (⟨Ψ τ v, hmem τ v⟩ : stabilizedKernel (p τ).val (M τ).toLinearMap)))
      (kV : DetFrame.Frame V) (f : DetFrame.Frame (Aux N))
      (κ₀ : V ≃ₗ[ℝ] stabilizedKernel (p 0).val (M 0).toLinearMap)
      (κ₁ : V ≃ₗ[ℝ] stabilizedKernel (p 1).val (M 1).toLinearMap),
      0 < LinearMap.det
        ((LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm.toLinearMap ∘ₗ
          κ₀.toLinearMap) →
      0 < LinearMap.det
        ((LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm.toLinearMap ∘ₗ
          κ₁.toLinearMap) →
      ∀ (hs0 : Function.Surjective (stabilizedValue a.val (M 0).toLinearMap))
        (hs1 : Function.Surjective (stabilizedValue b.val (M 1).toLinearMap))
        (φ : fredholmOrientation a.val),
        (pathTransport h p φ).val
          ((stabilizationScalar b.val b.property (M 1).toLinearMap hs1
              (DetFrame.push kV (κ₁.trans (stabilizedKernelEq (congrArg Subtype.val p.target)))) f).symm 1)
          = φ.val
              ((stabilizationScalar a.val a.property (M 0).toLinearMap hs0
                  (DetFrame.push kV (κ₀.trans (stabilizedKernelEq (congrArg Subtype.val p.source)))) f).symm 1)) ∧
  (∀ {W₁ Y₁ W Y : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
      [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (D : W₁ →L[ℝ] Y₁) (hD : fredholmCondition D) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
      (c : Conjugation D e f) {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (L₂ : Aux n₂ →ₗ[ℝ] Y)
      (hs₁ : Function.Surjective (stabilizedValue D L₁))
      (hs₂ : Function.Surjective (stabilizedValue (conjugated D e f) L₂))
      (u : Aux n₁ ≃ₗ[ℝ] Aux n₂) (hu : ∀ a, f (L₁ a) = L₂ (u a))
      (k₁ : DetFrame.Frame (stabilizedKernel D L₁)) (f₁ : DetFrame.Frame (Aux n₁))
      (φ : fredholmOrientation D),
      (c.orientation D e f hD φ).val
        ((stabilizationScalar (conjugated D e f) c.fredholm L₂ hs₂
            (DetFrame.push k₁ (stabilizedKernelConj D e f L₁ L₂ u hu))
            (DetFrame.push f₁ u)).symm 1)
        = φ.val ((stabilizationScalar D hD L₁ hs₁ k₁ f₁).symm 1))

/-- Pillar 2 (`XT3_FA2_HOFER_GLUE_ASSOC_GEOM`): existence of a continuous triple-gluing family
joining any left-iterated and right-iterated pregluing of smooth end-constant data at large necks. -/
noncomputable def TripleGluingGeometryStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (L₁ L₂ L'₂ L'₁ : ℝ),
    (D.R₀ : ℝ) + 4 ≤ L₁ → L₁ + (D.R₀ : ℝ) + 4 ≤ L₂ →
    (D.R₀ : ℝ) + 4 ≤ L'₂ → L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁ →
    ∀ (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁),
      Nonempty (TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)

/-- Pillar 3 (`XT3_FA2_HOFER_GLUE_ASSOC_TRIPLE`): analytic triple linear Fredholm gluing along
any triple-gluing family with neck gaps above a threshold `M₀` depending only on `D`. -/
noncomputable def TripleGluingLinearStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ),
    ∃ M₀ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₀ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₀ ≤ L₁ → M₀ + L₁ ≤ L₂ → M₀ ≤ L'₂ → M₀ + L'₂ ≤ L'₁ →
        (∀ τ : Interval,
            Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap)) ∧
        ∃ Ψ : Interval → (D.K →L[ℝ] Aux D.n × F.W),
          Continuous Ψ ∧
          (∀ τ : Interval, TripleOrthogonalProj F τ (Ψ τ)) ∧
          (∀ (τ : Interval) (x : D.K), (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (Ψ τ x))

/-- Pillar 4 (`XT3_FA2_HOFER_GLUE_ASSOC_COMP`): 2-fold `L²` projection error estimate and
endpoint comparison showing the iterated left/right kernel isomorphisms have positive relative
determinant against the triple orthogonal projection at `τ = 0, 1`. -/
noncomputable def TripleEndpointCompareStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ),
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ → M₁ ≤ L'₂ → M₁ + L'₂ ≤ L'₁ →
        ∀ (Ψ₀ Ψ₁ : D.K →L[ℝ] Aux D.n × F.W)
          (hP0 : TripleOrthogonalProj F 0 Ψ₀) (hP1 : TripleOrthogonalProj F 1 Ψ₁),
          (∀ x : D.K, (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner 0) (Ψ₀ x)) →
          (∀ x : D.K, (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner 1) (Ψ₁ x)) →
          0 < LinearMap.det (hP0.equiv.symm.toLinearMap ∘ₗ F.leftIteratedEquiv.toLinearMap) ∧
          0 < LinearMap.det (hP1.equiv.symm.toLinearMap ∘ₗ F.rightIteratedEquiv.toLinearMap)

end ImplicitAtlas.Full.EL.FloerGluingAssoc

end
