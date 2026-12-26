import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
Obstruction evidence for card `XT3_FREDHOLM_ANALYSIS` (checked only, not submitted).
`FloerTransport` allows arbitrary Banach isomorphisms `entry'`, `exit'`.  Reflecting one
kernel vector leaves the conjugated operator unchanged and reverses the orientation, so the
uniqueness in `FloerOrientationLocalSystem` fails on every datum whose operator has a kernel.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

/-- If two conjugations of `D` differ by an automorphism `R` of `ker D` of determinant `-1`,
their orientation maps differ by a sign, even along a constant path. -/
theorem sign_transport (h : PathLifting) {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (D E1 E2 : W →L[ℝ] Y) (hE : E2 = E1) (f1 : fredholmCondition E1) (f2 : fredholmCondition E2)
    [FiniteDimensional ℝ (operatorKernel D)] [FiniteDimensional ℝ (operatorCokernel D)]
    (u1 : operatorKernel D ≃ₗ[ℝ] operatorKernel E1)
    (u2 : operatorKernel D ≃ₗ[ℝ] operatorKernel E2)
    (v1 : operatorCokernel D ≃ₗ[ℝ] operatorCokernel E1)
    (v2 : operatorCokernel D ≃ₗ[ℝ] operatorCokernel E2)
    (R : operatorKernel D ≃ₗ[ℝ] operatorKernel D)
    (hR : LinearMap.det (R : operatorKernel D →ₗ[ℝ] operatorKernel D) = -1)
    (hu : ∀ a, (u2 a : W) = (u1 (R a) : W))
    (hv1 : ∀ y, v1 ((LinearMap.range D.toLinearMap).mkQ y) =
      (LinearMap.range E1.toLinearMap).mkQ y)
    (hv2 : ∀ y, v2 ((LinearMap.range D.toLinearMap).mkQ y) =
      (LinearMap.range E2.toLinearMap).mkQ y)
    (a : DetFrame.Frame (operatorKernel D)) (c : DetFrame.Frame (operatorCokernel D)) :
    ∃ p : Path (⟨E1, f1⟩ : Locus W Y) ⟨E2, f2⟩, ∀ x : fredholmOrientation D,
      (orientationTransport (DetFrame.transport a c u2 v2)).symm
        (pathTransport h p (orientationTransport (DetFrame.transport a c u1 v1) x)) = -x := by
  subst hE
  have hu' : u2 = R.trans u1 := LinearEquiv.ext fun b => Subtype.ext (hu b)
  have hv' : v2 = v1 := by
    refine LinearEquiv.ext fun q => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range D.toLinearMap) q
    rw [hv1, hv2]
  subst hu' hv'
  refine ⟨Path.refl _, fun x => ?_⟩
  rw [transport_constant]
  have hframe : ∀ ω : topRealForms (operatorKernel E2),
      DetFrame.eval (DetFrame.push a (R.trans u1)) ω =
        -DetFrame.eval (DetFrame.push a u1) ω := by
    intro ω
    show ω (DetFrame.push a (R.trans u1)) = -ω (DetFrame.push a u1)
    have hb : (⇑(DetFrame.push a (R.trans u1)) : _ → operatorKernel E2) =
        (u1.toLinearMap.comp (R.toLinearMap.comp u1.symm.toLinearMap)) ∘
          ⇑(DetFrame.push a u1) := by
      funext i
      simp [DetFrame.push]
    have hdet : LinearMap.det
        (u1.toLinearMap.comp (R.toLinearMap.comp u1.symm.toLinearMap)) = -1 := by
      rw [← hR]
      exact LinearMap.det_conj (R : operatorKernel D →ₗ[ℝ] operatorKernel D) u1
    have key : ∀ v, ω v = ω (DetFrame.push a u1) * (DetFrame.push a u1).det v := by
      intro v
      conv_lhs => rw [AlternatingMap.eq_smul_basis_det (DetFrame.push a u1) ω]
      rw [AlternatingMap.smul_apply, smul_eq_mul]
    rw [hb, key, Basis.det_comp, hdet, Basis.det_self]
    ring
  have hneg : ∀ z, DetFrame.transport a c (R.trans u1) v2 z =
      -DetFrame.transport a c u1 v2 z := by
    intro z
    have hcoord : ∀ t : topRealForms (operatorKernel E2) →ₗ[ℝ]
          topRealForms (operatorCokernel E2),
        DetFrame.coord (DetFrame.push a (R.trans u1)) (DetFrame.push c v2) t =
          -DetFrame.coord (DetFrame.push a u1) (DetFrame.push c v2) t := by
      intro t
      have hs : (DetFrame.eval (DetFrame.push a (R.trans u1))).symm 1 =
          -(DetFrame.eval (DetFrame.push a u1)).symm 1 := by
        apply (DetFrame.eval (DetFrame.push a (R.trans u1))).injective
        rw [LinearEquiv.apply_symm_apply, map_neg, hframe, neg_neg,
          LinearEquiv.apply_symm_apply]
      show DetFrame.eval (DetFrame.push c v2)
          (t ((DetFrame.eval (DetFrame.push a (R.trans u1))).symm 1)) =
        -DetFrame.eval (DetFrame.push c v2)
          (t ((DetFrame.eval (DetFrame.push a u1)).symm 1))
      rw [hs, map_neg, map_neg]
    apply (DetFrame.coord (DetFrame.push a (R.trans u1)) (DetFrame.push c v2)).injective
    rw [map_neg, hcoord (DetFrame.transport a c u1 v2 z), neg_neg]
    show DetFrame.coord (DetFrame.push a (R.trans u1)) (DetFrame.push c v2)
        ((DetFrame.coord (DetFrame.push a (R.trans u1)) (DetFrame.push c v2)).symm
          (DetFrame.coord a c z)) =
      DetFrame.coord (DetFrame.push a u1) (DetFrame.push c v2)
        ((DetFrame.coord (DetFrame.push a u1) (DetFrame.push c v2)).symm (DetFrame.coord a c z))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply (orientationTransport (DetFrame.transport a c (R.trans u1) v2)).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply]
  refine Subtype.ext (funext fun w => ?_)
  show x.val ((DetFrame.transport a c u1 v2).symm w) =
    (-x).val ((DetFrame.transport a c (R.trans u1) v2).symm w)
  have hsymm : (DetFrame.transport a c (R.trans u1) v2).symm w =
      -(DetFrame.transport a c u1 v2).symm w := by
    apply (DetFrame.transport a c (R.trans u1) v2).injective
    rw [LinearEquiv.apply_symm_apply, map_neg, hneg, neg_neg, LinearEquiv.apply_symm_apply]
  rw [hsymm]
  show _ = -(x.val (-(DetFrame.transport a c u1 v2).symm w))
  rw [x.property.2, neg_neg]

/-- Reflecting one kernel vector: it preserves `D` and has determinant `-1` on the kernel. -/
theorem exists_reflection {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : V →L[ℝ] Y)
    [FiniteDimensional ℝ (operatorKernel D)] [Nontrivial (operatorKernel D)] :
    ∃ (A : V ≃L[ℝ] V) (R : operatorKernel D ≃ₗ[ℝ] operatorKernel D),
      (∀ w, D (A.symm w) = D w) ∧ (∀ w, D (A w) = D w) ∧ (∀ a, (R a).val = A a.val) ∧
      LinearMap.det (R : operatorKernel D →ₗ[ℝ] operatorKernel D) = -1 := by
  have hn : 0 < Module.finrank ℝ (operatorKernel D) := Module.finrank_pos
  let b : Basis (Fin (Module.finrank ℝ (operatorKernel D))) ℝ (operatorKernel D) :=
    Module.finBasis ℝ (operatorKernel D)
  let i0 : Fin (Module.finrank ℝ (operatorKernel D)) := ⟨0, hn⟩
  obtain ⟨φ, hφ, -⟩ := Real.exists_extension_norm_eq (LinearMap.ker D.toLinearMap)
    (LinearMap.toContinuousLinearMap (b.coord i0))
  let k0 : V := (b i0 : operatorKernel D).val
  have hφk : φ k0 = 1 := by
    have h1 : φ k0 = b.coord i0 (b i0) := hφ (b i0)
    rw [h1, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  have hopk : D k0 = 0 := (b i0).property
  let A0 : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - (2 : ℝ) • φ.smulRight k0
  have hA0app : ∀ w, A0 w = w - (2 : ℝ) • (φ w • k0) := fun w => rfl
  have hinv : ∀ w, A0 (A0 w) = w := by
    intro w
    have h2 : φ (A0 w) = -φ w := by
      rw [hA0app, map_sub, map_smul, map_smul, hφk]
      simp only [smul_eq_mul, mul_one]
      ring
    rw [hA0app (A0 w), h2, hA0app]
    module
  have hop : ∀ w, D (A0 w) = D w := by
    intro w
    rw [hA0app, map_sub, map_smul, map_smul, hopk, smul_zero, smul_zero, sub_zero]
  have hRmem : ∀ a : operatorKernel D, A0 a.val ∈ LinearMap.ker D.toLinearMap := by
    intro a
    show D (A0 a.val) = 0
    rw [hop]
    exact a.property
  let R : operatorKernel D ≃ₗ[ℝ] operatorKernel D :=
    { toFun := fun a => ⟨A0 a.val, hRmem a⟩
      invFun := fun a => ⟨A0 a.val, hRmem a⟩
      left_inv := fun a => Subtype.ext (hinv a.val)
      right_inv := fun a => Subtype.ext (hinv a.val)
      map_add' := fun a a' => Subtype.ext (map_add A0 a.val a'.val)
      map_smul' := fun r a => Subtype.ext (map_smul A0 r a.val) }
  have hRb : ∀ j, R (b j) = (if j = i0 then (-1 : ℝ) else 1) • b j := by
    intro j
    apply Subtype.ext
    have hφj : φ (b j).val = if j = i0 then 1 else 0 := by
      have h1 : φ (b j).val = b.coord i0 (b j) := hφ (b j)
      rw [h1, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    show A0 (b j).val = (if j = i0 then (-1 : ℝ) else 1) • (b j).val
    rw [hA0app, hφj]
    by_cases hj : j = i0
    · rw [if_pos hj, if_pos hj, hj]
      change k0 - (2 : ℝ) • ((1 : ℝ) • k0) = (-1 : ℝ) • k0
      module
    · rw [if_neg hj, if_neg hj]
      module
  have hR : LinearMap.det (R : operatorKernel D →ₗ[ℝ] operatorKernel D) = -1 := by
    have hM : LinearMap.toMatrix b b (R : operatorKernel D →ₗ[ℝ] operatorKernel D) =
        Matrix.diagonal fun j => if j = i0 then (-1 : ℝ) else 1 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      show b.repr (R (b j)) i = _
      rw [hRb, map_smul, Basis.repr_self, Matrix.diagonal_apply, Finsupp.smul_apply,
        Finsupp.single_apply]
      by_cases hij : i = j
      · rw [if_pos hij.symm, if_pos hij, smul_eq_mul, mul_one, hij]
      · rw [if_neg (Ne.symm hij), if_neg hij, smul_zero]
    rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal,
      Finset.prod_ite_eq' Finset.univ i0 fun _ => (-1 : ℝ)]
    simp
  exact ⟨ContinuousLinearEquiv.equivOfInverse A0 A0 hinv hinv, R, hop, hop, fun _ => rfl, hR⟩

/-- An automorphism of the source preserving `D` is a conjugation of `D` to itself. -/
theorem exists_conj {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : V →L[ℝ] Y) (hD : fredholmCondition D)
    (e : V ≃L[ℝ] V) (he : ∀ w, D (e.symm w) = D w) (he' : ∀ w, D (e w) = D w) :
    conjugated D e (ContinuousLinearEquiv.refl ℝ Y) = D ∧
      ∃ c : Conjugation D e (ContinuousLinearEquiv.refl ℝ Y), ∀ a, (c.ker a).val = e a.val := by
  have hc : conjugated D e (ContinuousLinearEquiv.refl ℝ Y) = D := by
    ext w
    show D (e.symm w) = D w
    exact he w
  refine ⟨hc, ?_⟩
  have hker : ∀ w, w ∈ LinearMap.ker D.toLinearMap →
      e w ∈ LinearMap.ker (conjugated D e (ContinuousLinearEquiv.refl ℝ Y)).toLinearMap := by
    intro w hw
    rw [hc]
    show D (e w) = 0
    rw [he']
    exact hw
  have hker' : ∀ w, w ∈ LinearMap.ker
        (conjugated D e (ContinuousLinearEquiv.refl ℝ Y)).toLinearMap →
      e.symm w ∈ LinearMap.ker D.toLinearMap := by
    intro w hw
    rw [hc] at hw
    show D (e.symm w) = 0
    rw [he]
    exact hw
  have hrange : LinearMap.range D.toLinearMap =
      LinearMap.range (conjugated D e (ContinuousLinearEquiv.refl ℝ Y)).toLinearMap := by
    rw [hc]
  refine ⟨{ ker :=
              { toFun := fun a => ⟨e a.val, hker a.val a.property⟩
                invFun := fun b => ⟨e.symm b.val, hker' b.val b.property⟩
                left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
                right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
                map_add' := fun a b => Subtype.ext (map_add e a.val b.val)
                map_smul' := fun r a => Subtype.ext (map_smul e r a.val) }
            ker_apply := fun a => rfl
            coker := Submodule.quotEquivOfEq _ _ hrange
            coker_apply := fun y => rfl
            fredholm := by rw [hc]; exact hD }, fun a => rfl⟩

/-- A transport assembled from its components. -/
def mkTr {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (entry : m.W ≃L[ℝ] W) (ex : m.Y ≃L[ℝ] Y) (entry' : m'.W ≃L[ℝ] W) (ex' : m'.Y ≃L[ℝ] Y)
    (conj : Conjugation m.op entry ex) (conj' : Conjugation m'.op entry' ex')
    (path : Path (⟨conjugated m.op entry ex, conj.fredholm⟩ : Locus W Y)
      (⟨conjugated m'.op entry' ex', conj'.fredholm⟩ : Locus W Y)) : FloerTransport m m' :=
  { W := W, Y := Y, entry := entry, exit := ex, entry' := entry', exit' := ex',
    conj := conj, conj' := conj', path := path }

/-- The orientation map of a transport with constant components, in composed form. -/
theorem orient_mk (h : PathLifting) {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (entry : m.W ≃L[ℝ] W) (ex : m.Y ≃L[ℝ] Y) (entry' : m'.W ≃L[ℝ] W) (ex' : m'.Y ≃L[ℝ] Y)
    (conj : Conjugation m.op entry ex) (conj' : Conjugation m'.op entry' ex')
    (path : Path (⟨conjugated m.op entry ex, conj.fredholm⟩ : Locus W Y)
      (⟨conjugated m'.op entry' ex', conj'.fredholm⟩ : Locus W Y)) :
    (mkTr entry ex entry' ex' conj conj' path).orientation h =
      (conj.orientation m.op entry ex m.fredholm).trans
        ((pathTransport h path).trans (conj'.orientation m'.op entry' ex' m'.fredholm).symm) :=
  rfl

/-- A kernel-less-free operator has two opposite orientations. -/
theorem orientation_ne_neg {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y)
    [FiniteDimensional ℝ (operatorKernel D)] [FiniteDimensional ℝ (operatorCokernel D)] :
    ∃ x : fredholmOrientation D, x ≠ -x := by
  -- a non-zero orientation
  let χ := DetFrame.coord (Module.finBasis ℝ (operatorKernel D))
    (Module.finBasis ℝ (operatorCokernel D))
  have hsign : ∀ r s : ℝ, 0 < r → Real.sign (r * s) = Real.sign s := by
    intro r s hr
    rcases lt_trichotomy s 0 with hs | hs | hs
    · rw [Real.sign_of_neg hs, Real.sign_of_neg (mul_neg_of_pos_of_neg hr hs)]
    · rw [hs, mul_zero]
    · rw [Real.sign_of_pos hs, Real.sign_of_pos (mul_pos hr hs)]
  let sg : ℝ → ℤ := fun s => if 0 < s then 1 else if s < 0 then -1 else 0
  let x : fredholmOrientation D :=
    ⟨fun w => sg (χ w), by
      constructor
      · intro w r hr
        have h1 : 0 < r * χ w ↔ 0 < χ w := mul_pos_iff_of_pos_left hr
        have h2 : r * χ w < 0 ↔ χ w < 0 := by
          constructor
          · intro hh
            exact neg_of_mul_neg_right hh hr.le
          · intro hh
            exact mul_neg_of_pos_of_neg hr hh
        simp only [sg, map_smul, smul_eq_mul, h1, h2]
      · intro w
        simp only [sg, map_neg, neg_pos, neg_lt_zero]
        rcases lt_trichotomy (χ w) 0 with hs | hs | hs
        · rw [if_pos hs, if_neg (not_lt.2 hs.le), if_pos hs]
          simp
        · simp [hs]
        · rw [if_neg (not_lt.2 hs.le), if_pos hs, if_pos hs]⟩
  refine ⟨x, fun hx => ?_⟩
  have h1 := congrArg (fun z : fredholmOrientation D => z.val (χ.symm 1)) hx
  have h2 : x.val (χ.symm 1) = 1 := by
    show sg (χ (χ.symm 1)) = 1
    rw [LinearEquiv.apply_symm_apply]
    simp [sg]
  have h3 : (-x).val (χ.symm 1) = -x.val (χ.symm 1) := rfl
  simp only at h1
  rw [h3, h2] at h1
  omega

/-- On any Fredholm operator with non-zero kernel there are two conjugation squares, joined by
actual paths, whose composed orientation maps differ. -/
theorem exists_two_conj (h : PathLifting) {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) [Nontrivial (operatorKernel D)] :
    ∃ (A : W ≃L[ℝ] W)
      (c1 : Conjugation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y))
      (c2 : Conjugation D A (ContinuousLinearEquiv.refl ℝ Y))
      (path : Path (⟨conjugated D (ContinuousLinearEquiv.refl ℝ W)
          (ContinuousLinearEquiv.refl ℝ Y), c1.fredholm⟩ : Locus W Y)
        ⟨conjugated D A (ContinuousLinearEquiv.refl ℝ Y), c2.fredholm⟩),
      (c1.orientation D _ _ hD).trans ((pathTransport h (Path.refl (⟨conjugated D (ContinuousLinearEquiv.refl ℝ W)
          (ContinuousLinearEquiv.refl ℝ Y), c1.fredholm⟩ : Locus W Y))).trans
          (c1.orientation D _ _ hD).symm) ≠
        (c1.orientation D _ _ hD).trans ((pathTransport h path).trans
          (c2.orientation D _ _ hD).symm) := by
  haveI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  haveI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  obtain ⟨A, R, hopA, hopA', hRA, hR⟩ := exists_reflection D
  obtain ⟨hcj1, c1, hc1⟩ := exists_conj D hD (ContinuousLinearEquiv.refl ℝ W)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hcj2, c2, hc2⟩ := exists_conj D hD A hopA hopA'
  have hu : ∀ a, (c2.ker a : W) = (c1.ker (R a) : W) := by
    intro a
    rw [c2.ker_apply, c1.ker_apply, hRA]
    rfl
  obtain ⟨path, hpath⟩ := sign_transport h D
    (conjugated D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y))
    (conjugated D A (ContinuousLinearEquiv.refl ℝ Y))
    (hcj2.trans hcj1.symm) c1.fredholm c2.fredholm c1.ker c2.ker c1.coker c2.coker
    R hR hu (fun y => c1.coker_apply y) (fun y => c2.coker_apply y)
    (Module.finBasis ℝ (operatorKernel D)) (Module.finBasis ℝ (operatorCokernel D))
  obtain ⟨x, hx⟩ := orientation_ne_neg D
  refine ⟨A, c1, c2, path, fun hEq => ?_⟩
  have v1 : (c1.orientation D _ _ hD).symm
      (pathTransport h (Path.refl (⟨conjugated D (ContinuousLinearEquiv.refl ℝ W)
          (ContinuousLinearEquiv.refl ℝ Y), c1.fredholm⟩ : Locus W Y)) (c1.orientation D _ _ hD x)) = x := by
    rw [transport_constant, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]
  have v2 : (c2.orientation D _ _ hD).symm
      (pathTransport h path (c1.orientation D _ _ hD x)) = -x := hpath x
  have w := LinearEquiv.congr_fun hEq x
  simp only [LinearEquiv.trans_apply] at w
  exact hx (v1.symm.trans (w.trans v2))

/-- Two actual transports of `m` to itself with different orientation maps. -/
theorem two_transports (h : PathLifting) {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) [Nontrivial (operatorKernel m.op)] :
    ∃ t1 t2 : FloerTransport m m, t1.orientation h ≠ t2.orientation h := by
  haveI := m.completeW
  haveI := m.completeY
  obtain ⟨A, c1, c2, path, hne⟩ := exists_two_conj h m.op m.fredholm
  refine ⟨mkTr (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y)
      (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y) c1 c1 (Path.refl _),
    mkTr (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y) A
      (ContinuousLinearEquiv.refl ℝ m.Y) c1 c2 path, ?_⟩
  rw [orient_mk, orient_mk]
  exact hne

/-- **`FloerOrientationLocalSystem` is false** as soon as one modelled datum has an operator
with non-zero kernel, hence so is `FloerHoferAnalysis`. -/
theorem localSystem_false {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) [Nontrivial (operatorKernel m.op)] :
    ¬ FloerOrientationLocalSystem := by
  intro H
  obtain ⟨h, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.determinantFamilyAnalysis.2.2.2
  obtain ⟨o, -, huniq⟩ := H h T p q k δ m m rfl
  obtain ⟨t1, t2, ht⟩ := two_transports h m
  exact ht ((huniq _ ⟨t1, rfl⟩).trans (huniq _ ⟨t2, rfl⟩).symm)

#print axioms two_transports
#print axioms localSystem_false

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction
end
