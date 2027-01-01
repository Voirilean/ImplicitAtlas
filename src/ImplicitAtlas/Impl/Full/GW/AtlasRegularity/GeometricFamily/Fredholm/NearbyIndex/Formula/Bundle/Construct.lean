import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Basic
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic

/-! Pardon arXiv:1309.2370v6, B.4. The bundle `u^*TX` on the normalization of a
nodal curve, presented by a finite holomorphic atlas and cocycles. -/
noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle

/-! ### Frames of the tangent bundle -/

section Frame
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

variable (V) in
abbrev Mx : Type := Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ

/-- Change of tangent coordinates from the chart at `y` to the chart at `y'`, at `p`. -/
def cc (y y' p : X) : V →L[ℝ] V :=
  (tangentBundleCore 𝓘(ℝ,V) X).coordChange (achart V y) (achart V y') p

theorem cc_self {y p : X} (hp : p ∈ (chartAt V y).source) (v : V) : cc (V := V) y y p v = v :=
  (tangentBundleCore 𝓘(ℝ,V) X).coordChange_self (achart V y) p hp v

theorem cc_comp {y y' y'' p : X} (h : p ∈ (chartAt V y).source)
    (h' : p ∈ (chartAt V y').source) (h'' : p ∈ (chartAt V y'').source) (v : V) :
    cc y' y'' p (cc y y' p v) = cc (V := V) y y'' p v :=
  (tangentBundleCore 𝓘(ℝ,V) X).coordChange_comp (achart V y) (achart V y') (achart V y'') p
    ⟨⟨h, h'⟩, h''⟩ v

theorem cc_contMDiffOn (y y' : X) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ, V →L[ℝ] V) ∞ (cc (V := V) y y')
      ((chartAt V y).source ∩ (chartAt V y').source) := by
  have : IsManifold 𝓘(ℝ,V) (∞ + 1) X := ‹IsManifold 𝓘(ℝ,V) ∞ X›
  have : (tangentBundleCore 𝓘(ℝ,V) X).IsContMDiff 𝓘(ℝ,V) ∞ := tangentBundleCore.isContMDiff
  exact (tangentBundleCore 𝓘(ℝ,V) X).contMDiffOn_coordChange 𝓘(ℝ,V) (achart V y) (achart V y')

/-- The inverse of the tangent trivialization at `y`. -/
theorem triv_symm {y p : X} (hp : p ∈ (chartAt V y).source) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _) y).toPartialHomeomorph.symm (p, v) =
      (⟨p, cc (V := V) y p p v⟩ : TangentBundle 𝓘(ℝ,V) X) := by
  set e := trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _) y with he
  set z : TangentBundle 𝓘(ℝ,V) X := ⟨p, cc (V := V) y p p v⟩ with hz
  have hs : z ∈ e.source := e.mem_source.2 hp
  have h1 : e z = (p, v) := by
    have h2 : e z = (p, cc (V := V) p y p (cc (V := V) y p p v)) := rfl
    rw [h2, cc_comp hp (mem_chart_source V p) hp, cc_self hp]
  rw [← h1]
  exact e.toPartialHomeomorph.left_inv hs

variable (V) in
/-- The fixed frame of the model space. -/
def fr : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFunL

/-- The matrix of an endomorphism of the model space in the fixed frame. -/
def mat (L : V →L[ℝ] V) : Mx V :=
  LinearMap.toMatrix' ((fr V).toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap ∘ₗ
    (fr V).symm.toLinearEquiv.toLinearMap)

theorem mat_mulVec (L : V →L[ℝ] V) (w : Fin (Module.finrank ℝ V) → ℝ) :
    (mat L).mulVec w = fr V (L ((fr V).symm w)) := by
  unfold mat
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem mat_comp (L M : V →L[ℝ] V) : mat (L.comp M) = mat L * mat M := by
  unfold mat
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  refine LinearMap.ext fun w => ?_
  show fr V (L (M ((fr V).symm w))) = fr V (L ((fr V).symm (fr V (M ((fr V).symm w)))))
  rw [(fr V).symm_apply_apply]

theorem mat_eq_one (L : V →L[ℝ] V) (h : ∀ v, L v = v) : mat L = 1 := by
  unfold mat
  rw [← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun w => ?_
  simp [h]
  exact (fr V).apply_symm_apply w

theorem mat_apply (L : V →L[ℝ] V) (i j : Fin (Module.finrank ℝ V)) :
    mat L i j = fr V (L ((fr V).symm (Pi.single j 1))) i := by
  have h := congrFun (mat_mulVec L (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h

theorem mat_neg (L : V →L[ℝ] V) : mat (-L) = -mat L := by
  ext i j
  simp [mat_apply]

/-- Entries of `mat`, as a smooth function of the endomorphism. -/
theorem contDiff_mat :
    ContDiff ℝ ∞ (fun (L : V →L[ℝ] V) => fun i j => mat L i j) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  have h : (fun L : V →L[ℝ] V => mat L i j) =
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) i).comp
        ((fr V).toContinuousLinearMap.comp
          (ContinuousLinearMap.apply ℝ V ((fr V).symm (Pi.single j 1))))) := by
    funext L
    simp [mat_apply]
  rw [h]
  exact ContinuousLinearMap.contDiff _

/-- The matrix from the chart at `y` to the chart at `y'`. -/
def gm (y y' p : X) : Mx V := mat (cc (V := V) y y' p)

theorem gm_self {y p : X} (hp : p ∈ (chartAt V y).source) : gm (V := V) y y p = 1 :=
  mat_eq_one _ (cc_self hp)

theorem gm_comp {y y' y'' p : X} (h : p ∈ (chartAt V y).source)
    (h' : p ∈ (chartAt V y').source) (h'' : p ∈ (chartAt V y'').source) :
    gm (V := V) y' y'' p * gm (V := V) y y' p = gm (V := V) y y'' p := by
  unfold gm
  rw [← mat_comp]
  exact congrArg mat (ContinuousLinearMap.ext fun v => cc_comp h h' h'' v)

theorem gm_contMDiffOn (y y' : X) :
    ContMDiffOn 𝓘(ℝ,V)
      𝓘(ℝ, Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ) ∞
      (fun p => fun i j => gm (V := V) y y' p i j)
      ((chartAt V y).source ∩ (chartAt V y').source) :=
  (contDiff_mat (V := V)).contMDiff.comp_contMDiffOn (cc_contMDiffOn y y')

/-! ### The almost complex structure in frames -/

/-- The almost complex structure at `p` in the coordinates of the chart at `y`. -/
def jl (endo : X → V →L[ℝ] V) (y p : X) : V →L[ℝ] V :=
  (cc (V := V) p y p).comp ((endo p).comp (cc (V := V) y p p))

theorem cc_jl (endo : X → V →L[ℝ] V) {y p : X} (h : p ∈ (chartAt V y).source) (v : V) :
    cc (V := V) y p p (jl endo y p v) = endo p (cc (V := V) y p p v) := by
  show cc (V := V) y p p (cc (V := V) p y p (endo p (cc (V := V) y p p v))) = _
  rw [cc_comp (mem_chart_source V p) h (mem_chart_source V p), cc_self (mem_chart_source V p)]

theorem jl_sq (endo : X → V →L[ℝ] V) (sq : ∀ x v, endo x (endo x v) = -v) {y p : X}
    (h : p ∈ (chartAt V y).source) :
    (jl endo y p).comp (jl endo y p) = -ContinuousLinearMap.id ℝ V := by
  refine ContinuousLinearMap.ext fun v => ?_
  show cc (V := V) p y p (endo p (cc (V := V) y p p (jl endo y p v))) = -v
  rw [cc_jl endo h, sq, map_neg, cc_comp h (mem_chart_source V p) h, cc_self h]

theorem jl_cc (endo : X → V →L[ℝ] V) {a b p : X} (ha : p ∈ (chartAt V a).source)
    (hb : p ∈ (chartAt V b).source) :
    (cc (V := V) a b p).comp (jl endo a p) = (jl endo b p).comp (cc (V := V) a b p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show cc (V := V) a b p (cc (V := V) p a p (endo p (cc (V := V) a p p v))) =
    cc (V := V) p b p (endo p (cc (V := V) b p p (cc (V := V) a b p v)))
  rw [cc_comp (mem_chart_source V p) ha hb, cc_comp ha hb (mem_chart_source V p)]

theorem jl_apply_contMDiffOn (endo : X → V →L[ℝ] V)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)))
    (y : X) (v : V) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun p => jl endo y p v) (chartAt V y).source := by
  set e := trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _) y with he
  have hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V).tangent ∞
      (fun p => e.toPartialHomeomorph.symm (p, v)) (chartAt V y).source :=
    (e.contMDiffOn_symm (IB := 𝓘(ℝ,V)) (n := ∞)).comp
      (contMDiffOn_id.prod_mk contMDiffOn_const) fun p hp => e.mem_target.2 hp
  have hJ := sm.comp_contMDiffOn hσ
  have htr : ∀ p ∈ (chartAt V y).source, e.toPartialHomeomorph.symm (p, v) =
      (⟨p, cc (V := V) y p p v⟩ : TangentBundle 𝓘(ℝ,V) X) := fun p hp => triv_symm hp v
  have h := (e.contMDiffOn (IB := 𝓘(ℝ,V)) (n := ∞)).comp hJ fun p hp => by
    refine e.mem_source.2 ?_
    show (e.toPartialHomeomorph.symm (p, v)).proj ∈ e.baseSet
    rw [htr p hp]
    exact hp
  refine ((contMDiffOn_snd (s := univ)).comp h fun _ _ => mem_univ _).congr fun p hp => ?_
  show jl endo y p v = (e ⟨(e.toPartialHomeomorph.symm (p, v)).proj,
    endo (e.toPartialHomeomorph.symm (p, v)).proj (e.toPartialHomeomorph.symm (p, v)).snd⟩).2
  rw [htr p hp]
  rfl

theorem jm_contMDiffOn (endo : X → V →L[ℝ] V)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)))
    (y : X) :
    ContMDiffOn 𝓘(ℝ,V)
      𝓘(ℝ, Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ) ∞
      (fun p => fun i j => mat (jl endo y p) i j) (chartAt V y).source := by
  refine contMDiffOn_pi_space.2 fun i => contMDiffOn_pi_space.2 fun j => ?_
  let h := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) i).comp (fr V).toContinuousLinearMap
  refine (h.contMDiff.comp_contMDiffOn
    (jl_apply_contMDiffOn endo sm y ((fr V).symm (Pi.single j 1)))).congr fun p _ => ?_
  exact mat_apply (V := V) (jl endo y p) i j

end Frame

/-! ### Entrywise derivatives of matrix functions -/

section Derivative
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dM (F : PlaneCoord → Matrix ι ι ℝ) (y v : PlaneCoord) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun w => F w i j) y v

theorem sum_dM (F : PlaneCoord → Matrix ι ι ℝ) (y v : PlaneCoord) :
    ∑ d : Fin 2, v d • dM F y (planeDir d) = dM F y v := by
  ext i j
  have hv : v = ∑ d : Fin 2, v d • planeDir d := by
    ext k
    fin_cases k <;> simp [planeDir, Fin.sum_univ_two]
  conv_rhs => rw [hv]
  simp [dM, Matrix.sum_apply, Fin.sum_univ_two]

theorem dM_mul {F G : PlaneCoord → Matrix ι ι ℝ} {y : PlaneCoord}
    (hF : ∀ i j, DifferentiableAt ℝ (fun w => F w i j) y)
    (hG : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) y) (v : PlaneCoord) :
    dM (fun w => F w * G w) y v = dM F y v * G y + F y * dM G y v := by
  ext i j
  have h : HasFDerivAt (fun w => ∑ k, F w i k * G w k j)
      (∑ k, (F y i k • fderiv ℝ (fun w => G w k j) y +
        G y k j • fderiv ℝ (fun w => F w i k) y)) y :=
    HasFDerivAt.sum fun k _ => (hF i k).hasFDerivAt.mul (hG k j).hasFDerivAt
  show fderiv ℝ (fun w => ∑ k, F w i k * G w k j) y v = _
  rw [h.fderiv]
  simp only [dM, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dM_congr {F G : PlaneCoord → Matrix ι ι ℝ} {y : PlaneCoord} (h : F =ᶠ[𝓝 y] G)
    (v : PlaneCoord) : dM F y v = dM G y v := by
  ext i j
  have h' : (fun w => F w i j) =ᶠ[𝓝 y] fun w => G w i j := h.mono fun w hw => by simp only [hw]
  simp only [dM, Matrix.of_apply, h'.fderiv_eq]

theorem dM_comp {F : PlaneCoord → Matrix ι ι ℝ} {φ : PlaneCoord → PlaneCoord} {y : PlaneCoord}
    (hF : ∀ i j, DifferentiableAt ℝ (fun w => F w i j) (φ y)) (hφ : DifferentiableAt ℝ φ y)
    (v : PlaneCoord) : dM (fun w => F (φ w)) y v = dM F (φ y) (fderiv ℝ φ y v) := by
  ext i j
  show fderiv ℝ ((fun w => F w i j) ∘ φ) y v = _
  rw [fderiv_comp y (hF i j) hφ]
  rfl

theorem of_fderiv_eq_dM {F : PlaneCoord → Matrix ι ι ℝ} {y : PlaneCoord}
    (hF : ∀ i j, DifferentiableAt ℝ (fun w => F w i j) y) (v : PlaneCoord) :
    Matrix.of (fderiv ℝ (fun w => fun i j => F w i j) y v) = dM F y v := by
  ext i j
  rw [Matrix.of_apply, fderiv_pi (fun i => differentiableAt_pi.2 (hF i))]
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (hF i)]
  rfl

/-- Multiplication of `a + bJ` follows the complex product when `J² = -1`. -/
theorem complex_mul {J : Matrix ι ι ℝ} (hJ : J * J = -1) (a b c d : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • J) * (c • (1 : Matrix ι ι ℝ) + d • J) =
      (a * c - b * d) • (1 : Matrix ι ι ℝ) + (a * d + b * c) • J := by
  rw [add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJ, smul_smul,
    smul_neg]
  module

end Derivative

/-! ### The finite holomorphic atlas -/

/-- The identification of `ℂ` with the coordinate plane. -/
def plane : ℂ ≃L[ℝ] PlaneCoord :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

theorem plane_apply (z : ℂ) : plane z = (![z.re, z.im] : PlaneCoord) :=
  Complex.orthonormalBasisOneI_repr_apply z

theorem plane_symm_apply (y : PlaneCoord) :
    plane.symm y = ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply y

/-- The holomorphic chart at `x`, restricted to the open set `O`, in plane coordinates. -/
def planeChart {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] (x : N) (O : Set N) :
    PartialHomeomorph N PlaneCoord :=
  ((chartAt ℂ x).restr O).transHomeomorph plane.toHomeomorph

section Plane
variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]

theorem planeChart_source (x : N) {O : Set N} (hO : IsOpen O) :
    (planeChart x O).source = (chartAt ℂ x).source ∩ O := by
  show ((chartAt ℂ x).restr O).source = _
  rw [PartialHomeomorph.restr_source, hO.interior_eq]

theorem planeChart_apply (x : N) (O : Set N) (z : N) :
    planeChart x O z = plane (chartAt ℂ x z) := rfl

theorem planeChart_symm (x : N) (O : Set N) (y : PlaneCoord) :
    (planeChart x O).symm y = (chartAt ℂ x).symm (plane.symm y) := rfl

theorem planeChart_target_subset (x : N) (O : Set N) {y : PlaneCoord}
    (hy : y ∈ (planeChart x O).target) : plane.symm y ∈ (chartAt ℂ x).target := by
  exact (show plane.symm y ∈
    (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' interior O from hy).1

/-- The chart change between two plane charts. -/
def chg (e e' : PartialHomeomorph N PlaneCoord) (y : PlaneCoord) : PlaneCoord :=
  e' (e.symm y)

/-- The complex chart transition. -/
def ht (x x' : N) (z : ℂ) : ℂ := chartAt ℂ x' ((chartAt ℂ x).symm z)

theorem ht_contDiffOn [IsManifold 𝓘(ℂ,ℂ) ω N] (x x' : N) :
    ContDiffOn ℂ ω (ht x x')
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ x').source) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  refine (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (x := x') (n := ω)).comp
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := x) (n := ω)).mono inter_subset_left) ?_
  exact fun z hz => hz.2

theorem isOpen_ht_domain (x x' : N) :
    IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ x').source) :=
  (chartAt ℂ x).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ x).open_target
    (chartAt ℂ x').open_source

theorem ht_hasDerivAt [IsManifold 𝓘(ℂ,ℂ) ω N] (x x' : N) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hz' : (chartAt ℂ x).symm z ∈ (chartAt ℂ x').source) :
    HasDerivAt (ht x x') (deriv (ht x x') z) z :=
  (((ht_contDiffOn x x').differentiableOn le_top).differentiableAt
    ((isOpen_ht_domain x x').mem_nhds ⟨hz, hz'⟩)).hasDerivAt

theorem deriv_ht_self (x : N) {z : N} (hz : z ∈ (chartAt ℂ x).source) :
    deriv (ht x x) (chartAt ℂ x z) = 1 := by
  have h : ht x x =ᶠ[𝓝 (chartAt ℂ x z)] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hz)] with t ht'
    exact (chartAt ℂ x).right_inv ht'
  rw [h.deriv_eq]
  exact deriv_id _

theorem deriv_ht_comp [IsManifold 𝓘(ℂ,ℂ) ω N] (x y w : N) {z : N}
    (hx : z ∈ (chartAt ℂ x).source) (hy : z ∈ (chartAt ℂ y).source)
    (hw : z ∈ (chartAt ℂ w).source) :
    deriv (ht x w) (chartAt ℂ x z) =
      deriv (ht y w) (chartAt ℂ y z) * deriv (ht x y) (chartAt ℂ x z) := by
  have hz : (chartAt ℂ x).symm (chartAt ℂ x z) = z := (chartAt ℂ x).left_inv hx
  have h1 := ht_hasDerivAt x y ((chartAt ℂ x).map_source hx) (by rw [hz]; exact hy)
  have hxy : ht x y (chartAt ℂ x z) = chartAt ℂ y z := by
    show chartAt ℂ y _ = _
    rw [hz]
  have h2 := ht_hasDerivAt y w ((chartAt ℂ y).map_source hy)
    (by rw [(chartAt ℂ y).left_inv hy]; exact hw)
  rw [← hxy] at h2
  have h := h2.comp _ h1
  have he : ht x w =ᶠ[𝓝 (chartAt ℂ x z)] ht y w ∘ ht x y := by
    have ho : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) :=
      isOpen_ht_domain x y
    filter_upwards [ho.mem_nhds ⟨(chartAt ℂ x).map_source hx, show _ ∈ (chartAt ℂ y).source by
      rw [hz]; exact hy⟩] with t ht'
    show chartAt ℂ w ((chartAt ℂ x).symm t) =
      chartAt ℂ w ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm t)))
    rw [(chartAt ℂ y).left_inv ht'.2]
  rw [he.deriv_eq, h.deriv, hxy]

end Plane

/-! ### The bundle -/

/-- The finite cover data: points whose restricted charts carry relatively compact cores. -/
structure FrameCover {X : Type} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] (Γ : NodalCurve) (f : Γ.N → X) where
  pts : Finset Γ.N
  rad : pts → ℝ
  rad_pos : ∀ a, 0 < rad a
  compact : ∀ a : pts, Metric.closedBall (plane (chartAt ℂ a.1 a.1)) (rad a) ⊆
    (planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source)).target
  covers : ∀ z : Γ.N, ∃ a : pts,
    z ∈ (planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source)).source ∧
    planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source) z ∈
      Metric.ball (plane (chartAt ℂ a.1 a.1)) (rad a)

theorem exists_frameCover {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] (Γ : NodalCurve) (f : Γ.N → X) (hf : Continuous f) :
    Nonempty (FrameCover V Γ f) := by
  classical
  let O : Γ.N → Set Γ.N := fun x => f ⁻¹' (chartAt V (f x)).source
  have hO : ∀ x, IsOpen (O x) := fun x => (chartAt V (f x)).open_source.preimage hf
  let e : Γ.N → PartialHomeomorph Γ.N PlaneCoord := fun x => planeChart x (O x)
  have hx : ∀ x, x ∈ (e x).source := fun x => by
    show x ∈ (planeChart x (O x)).source
    rw [planeChart_source x (hO x)]
    exact ⟨mem_chart_source ℂ x, mem_chart_source V (f x)⟩
  have hr : ∀ x, ∃ r > 0, Metric.closedBall (e x x) r ⊆ (e x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((e x).open_target.mem_nhds ((e x).map_source (hx x)))
  choose r hr0 hr1 using hr
  let W : Γ.N → Set Γ.N := fun x => (e x).source ∩ e x ⁻¹' Metric.ball (e x x) (r x)
  have hW : ∀ x, IsOpen (W x) := fun x =>
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source Metric.isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW fun x _ =>
    mem_iUnion.2 ⟨x, hx x, Metric.mem_ball_self (hr0 x)⟩
  refine ⟨⟨s, fun a => r a.1, fun a => hr0 a.1, fun a => hr1 a.1, fun z => ?_⟩⟩
  obtain ⟨x, hxs, hz⟩ := mem_iUnion₂.1 (hs (mem_univ z))
  exact ⟨⟨x, hxs⟩, hz.1, hz.2⟩

namespace FrameCover

section Atlas
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] {Γ : NodalCurve} {f : Γ.N → X} (C : FrameCover V Γ f)

/-- The chart of index `a`. -/
def e (a : C.pts) : PartialHomeomorph Γ.N PlaneCoord :=
  planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source)

theorem source_eq (hf : Continuous f) (a : C.pts) :
    (C.e a).source = (chartAt ℂ a.1).source ∩ f ⁻¹' (chartAt V (f a.1)).source :=
  planeChart_source _ ((chartAt V (f a.1)).open_source.preimage hf)

theorem mem_chart (hf : Continuous f) (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) :
    z ∈ (chartAt ℂ a.1).source := by
  rw [C.source_eq hf a] at hz
  exact hz.1

theorem mem_target_chart (hf : Continuous f) (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) :
    f z ∈ (chartAt V (f a.1)).source := by
  rw [C.source_eq hf a] at hz
  exact hz.2

theorem chart_symm_eq (a : C.pts) (y : PlaneCoord) (hy : y ∈ (C.e a).target) :
    chartAt ℂ a.1 ((C.e a).symm y) = plane.symm y :=
  (chartAt ℂ a.1).right_inv (planeChart_target_subset _ _ hy)

/-- The overlap of two charts in the coordinates of the first. -/
abbrev ov (a b : C.pts) : Set PlaneCoord := ((C.e a).symm.trans (C.e b)).source

theorem isOpen_ov (a b : C.pts) : IsOpen (C.ov a b) :=
  ((C.e a).symm.trans (C.e b)).open_source

theorem ov_domain (hf : Continuous f) {a b : C.pts} {y : PlaneCoord} (hy : y ∈ C.ov a b) :
    plane.symm y ∈
      (chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source :=
  ⟨planeChart_target_subset _ _ hy.1, C.mem_chart hf b (z := (C.e a).symm y) hy.2⟩

theorem chg_contDiffOn (hf : Continuous f) (a b : C.pts) :
    ContDiffOn ℝ ∞ (chg (C.e a) (C.e b)) (C.ov a b) := by
  have h : ContDiffOn ℝ ∞ (ht a.1 b.1)
      ((chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source) :=
    ((ht_contDiffOn a.1 b.1).restrict_scalars ℝ).of_le le_top
  have hm : MapsTo plane.symm (C.ov a b)
      ((chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source) :=
    fun y hy => C.ov_domain hf hy
  exact plane.contDiff.comp_contDiffOn (h.comp plane.symm.contDiff.contDiffOn hm)

theorem fderiv_chg (hf : Continuous f) (a b : C.pts) {y : PlaneCoord} (hy : y ∈ C.ov a b)
    (v : PlaneCoord) :
    fderiv ℝ (chg (C.e a) (C.e b)) y v =
      plane (deriv (ht a.1 b.1) (plane.symm y) * plane.symm v) := by
  have hz := C.ov_domain hf hy
  have hd := ht_hasDerivAt a.1 b.1 hz.1 hz.2
  have hR := hd.hasFDerivAt.restrictScalars ℝ
  have h := (plane.hasFDerivAt (x := ht a.1 b.1 (plane.symm y))).comp y
    (hR.comp y plane.symm.hasFDerivAt)
  have he : chg (C.e a) (C.e b) = plane ∘ (ht a.1 b.1 ∘ plane.symm) := rfl
  rw [he, h.fderiv]
  simp [mul_comm]

/-- The chart system on the normalization. -/
def system (hf : Continuous f) : ChartSystem Γ.N C.pts where
  chart a := (C.e a).toPartialEquiv
  isOpen_target a := (C.e a).open_target
  cover z := by
    obtain ⟨a, ha, -⟩ := C.covers z
    exact ⟨a, ha⟩
  core a := Metric.ball (plane (chartAt ℂ a.1 a.1)) (C.rad a)
  isOpen_core a := Metric.isOpen_ball
  relCompact_core a := by
    have h : closure (Metric.ball (plane (chartAt ℂ a.1 a.1)) (C.rad a)) ⊆
        Metric.closedBall (plane (chartAt ℂ a.1 a.1)) (C.rad a) :=
      Metric.closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h,
      h.trans (C.compact a)⟩
  core_cover z := by
    obtain ⟨a, ha, hc⟩ := C.covers z
    exact ⟨a, ha, hc⟩
  regularity := 0
  contDiffOn_change a b := (C.chg_contDiffOn hf a b).of_le (by exact_mod_cast le_top)

theorem hasOpenOverlaps (hf : Continuous f) : (C.system hf).HasOpenOverlaps :=
  fun a b => C.isOpen_ov a b

theorem isSmoothAtlas (hf : Continuous f) : (C.system hf).IsSmoothAtlas :=
  fun m a b => (C.chg_contDiffOn hf a b).of_le (by exact_mod_cast le_top)

theorem isHolomorphicAtlas (hf : Continuous f) : (C.system hf).IsHolomorphicAtlas := by
  intro a b y hy
  have hy' : y ∈ C.ov a b := hy
  have h0 : plane.symm (planeDir 0) = 1 := by
    rw [plane_symm_apply]; simp [planeDir]
  have h1 : plane.symm (planeDir 1) = Complex.I := by
    rw [plane_symm_apply]; simp [planeDir]
  have e : (C.system hf).change a b = chg (C.e a) (C.e b) := rfl
  rw [e, C.fderiv_chg hf a b hy', C.fderiv_chg hf a b hy', h0, h1, mul_one]
  simp [plane_apply]

theorem isSeparatedAtlas (hf : Continuous f) : (C.system hf).IsSeparatedAtlas := by
  intro a b
  have ha : Continuous fun p : (C.e a).target × (C.e b).target => (C.e a).symm p.1.1 :=
    ((C.e a).continuousOn_symm.restrict).comp continuous_fst
  have hb : Continuous fun p : (C.e a).target × (C.e b).target => (C.e b).symm p.2.1 :=
    ((C.e b).continuousOn_symm.restrict).comp continuous_snd
  exact isClosed_eq ha hb

/-- Coordinates of the chart are smooth into the normalization. -/
theorem symm_contMDiffOn (a : C.pts) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (C.e a).symm (C.e a).target := by
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  have h : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ plane.symm (C.e a).target :=
    plane.symm.contDiff.contMDiff.contMDiffOn
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,ℂ)) (x := a.1) (n := ∞)).comp h
    fun y hy => planeChart_target_subset _ _ hy

end Atlas

section Bundle
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] {Γ : NodalCurve} {f : Γ.N → X} (C : FrameCover V Γ f)
  [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ X]

/-- The transition of the pullback bundle. -/
def g (a b : C.pts) (z : Γ.N) : Mx V := gm (V := V) (f a.1) (f b.1) (f z)

theorem g_self (hf : Continuous f) (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) :
    C.g a a z = 1 := gm_self (C.mem_target_chart hf a hz)

theorem g_comp (hf : Continuous f) (a b c : C.pts) {z : Γ.N} (ha : z ∈ (C.e a).source)
    (hb : z ∈ (C.e b).source) (hc : z ∈ (C.e c).source) : C.g b c z * C.g a b z = C.g a c z :=
  gm_comp (C.mem_target_chart hf a ha) (C.mem_target_chart hf b hb) (C.mem_target_chart hf c hc)

theorem g_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (a b d : C.pts) :
    ContDiffOn ℝ ∞ (fun y => fun i j => C.g b d ((C.e a).symm y) i j)
      (C.ov a b ∩ C.ov a d) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  refine (gm_contMDiffOn (V := V) (f b.1) (f d.1)).comp
    (hf.comp_contMDiffOn ((C.symm_contMDiffOn a).mono fun y hy => hy.1.1)) ?_
  intro y hy
  exact ⟨C.mem_target_chart hf.continuous b hy.1.2, C.mem_target_chart hf.continuous d hy.2.2⟩

theorem self_mem_ov {a : C.pts} {y : PlaneCoord} (hy : y ∈ (C.e a).target) : y ∈ C.ov a a :=
  ⟨hy, (C.e a).map_target hy⟩

theorem g_differentiableAt (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (a b d : C.pts) {y : PlaneCoord}
    (hy : y ∈ C.ov a b ∩ C.ov a d) (i j : Fin (Module.finrank ℝ V)) :
    DifferentiableAt ℝ (fun w => C.g b d ((C.e a).symm w) i j) y := by
  have h := ((C.g_contDiffOn hf a b d).differentiableOn (by exact_mod_cast le_top)).differentiableAt
    (((C.isOpen_ov a b).inter (C.isOpen_ov a d)).mem_nhds hy)
  exact differentiableAt_pi.1 (differentiableAt_pi.1 h i) j

def cocycle (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) :
    BundleCocycle (C.system hf.continuous) (Fin (Module.finrank ℝ V)) where
  trans := C.g
  trans_self a z hz := C.g_self hf.continuous a hz
  trans_comp a b c z ha hb hc := C.g_comp hf.continuous a b c ha hb hc
  contDiffOn_trans a b :=
    ((C.g_contDiffOn hf a a b).of_le (by exact_mod_cast le_top)).mono fun y hy =>
      have hy' : y ∈ C.ov a b := hy
      ⟨C.self_mem_ov hy'.1, hy'⟩

theorem cocycle_smooth (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) : (C.cocycle hf).IsSmooth := by
  intro m a b
  refine ((C.g_contDiffOn hf a a b).of_le (by exact_mod_cast le_top)).mono fun y hy => ?_
  have hy' : y ∈ C.ov a b := hy
  exact ⟨C.self_mem_ov hy'.1, hy'⟩

/-! #### The complex structure -/

def jm (endo : X → V →L[ℝ] V) (a : C.pts) (z : Γ.N) : Mx V := mat (jl endo (f a.1) (f z))

theorem jm_sq (hf : Continuous f) (endo : X → V →L[ℝ] V) (sq : ∀ x v, endo x (endo x v) = -v)
    (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) : C.jm endo a z * C.jm endo a z = -1 := by
  unfold jm
  rw [← mat_comp, jl_sq endo sq (C.mem_target_chart hf a hz), mat_neg,
    mat_eq_one (ContinuousLinearMap.id ℝ V) fun _ => rfl]

theorem jm_commute (hf : Continuous f) (endo : X → V →L[ℝ] V) (a b : C.pts) {z : Γ.N}
    (ha : z ∈ (C.e a).source) (hb : z ∈ (C.e b).source) :
    C.g a b z * C.jm endo a z = C.jm endo b z * C.g a b z := by
  unfold g jm gm
  rw [← mat_comp, ← mat_comp,
    jl_cc endo (C.mem_target_chart hf a ha) (C.mem_target_chart hf b hb)]

theorem jm_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)))
    (a b : C.pts) :
    ContDiffOn ℝ ∞ (fun y => fun i j => C.jm endo b ((C.e a).symm y) i j) (C.ov a b) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  refine (jm_contMDiffOn endo sm (f b.1)).comp
    (hf.comp_contMDiffOn ((C.symm_contMDiffOn a).mono fun y hy => hy.1)) ?_
  intro y hy
  exact C.mem_target_chart hf.continuous b hy.2

def complex (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sq : ∀ x v, endo x (endo x v) = -v)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X))) :
    FibreComplexStructure (C.system hf.continuous) (C.cocycle hf) where
  J a y := C.jm endo a ((C.e a).symm y)
  sq a y hy := C.jm_sq hf.continuous endo sq a ((C.e a).map_target hy)
  smooth m a :=
    ((C.jm_contDiffOn hf endo sm a a).of_le (by exact_mod_cast le_top)).mono
      fun y hy => C.self_mem_ov hy
  commute a b y hy := by
    have hy' : y ∈ C.ov a b := hy
    show C.g a b ((C.e a).symm y) * C.jm endo a ((C.e a).symm y) =
      C.jm endo b ((C.e b).symm (C.e b ((C.e a).symm y))) * C.g a b ((C.e a).symm y)
    erw [(C.e b).left_inv hy'.2]
    try rfl
    exact C.jm_commute hf.continuous endo a b ((C.e a).map_target hy'.1) hy'.2

/-! #### The connection -/

/-- The connection obtained from the flat connections of the frames by a partition of unity. -/
def gam (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ) (a : C.pts) (y : PlaneCoord)
    (d : Fin 2) : Mx V :=
  ∑ c, ρ c ((C.e a).symm y) •
    (C.g c a ((C.e a).symm y) * dM (fun w => C.g a c ((C.e a).symm w)) y (planeDir d))

theorem sum_gam (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ) (a : C.pts)
    (y v : PlaneCoord) :
    ∑ d : Fin 2, v d • C.gam ρ a y d = ∑ c, ρ c ((C.e a).symm y) •
      (C.g c a ((C.e a).symm y) * dM (fun w => C.g a c ((C.e a).symm w)) y v) := by
  simp only [gam, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_dM (fun w => C.g a c ((C.e a).symm w)) y v, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_smul, smul_comm]

theorem gam_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) (a : C.pts) :
    ContDiffOn ℝ ∞ (fun y => fun (d : Fin 2) (i j : Fin (Module.finrank ℝ V)) =>
      C.gam ρ a y d i j) (C.e a).target := by
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  refine contDiffOn_pi.2 fun d => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [gam, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ContDiffOn.sum fun c _ => ?_
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : (C.e a).symm y ∈ tsupport (ρ c)
  · have hc : (C.e a).symm y ∈ (C.e c).source := hρ c hz
    have hac : y ∈ C.ov a c := ⟨hy, hc⟩
    have haa : y ∈ C.ov a a := C.self_mem_ov hy
    have hρs : ContDiffOn ℝ ∞ (fun w => ρ c ((C.e a).symm w)) (C.e a).target :=
      contMDiffOn_iff_contDiffOn.1 ((ρ c).contMDiff.comp_contMDiffOn (C.symm_contMDiffOn a))
    refine (hρs.contDiffAt ((C.e a).open_target.mem_nhds hy)).mul ?_
    simp only [Matrix.mul_apply]
    refine ContDiffAt.sum fun k _ => ContDiffAt.mul ?_ ?_
    · have h := (C.g_contDiffOn hf a c a).contDiffAt
        (((C.isOpen_ov a c).inter (C.isOpen_ov a a)).mem_nhds ⟨hac, haa⟩)
      exact contDiffAt_pi.1 (contDiffAt_pi.1 h i) k
    · have h := (C.g_contDiffOn hf a a c).contDiffAt
        (((C.isOpen_ov a a).inter (C.isOpen_ov a c)).mem_nhds ⟨haa, hac⟩)
      have hk : ContDiffAt ℝ ∞ (fun w => C.g a c ((C.e a).symm w) k j) y :=
        contDiffAt_pi.1 (contDiffAt_pi.1 h k) j
      exact (hk.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiffAt_const
  · have h0 : ∀ᶠ w in 𝓝 y, ρ c ((C.e a).symm w) = 0 := by
      have hc := ((C.e a).continuousOn_symm.continuousAt
        ((C.e a).open_target.mem_nhds hy)).preimage_mem_nhds
        ((isClosed_tsupport (ρ c)).isOpen_compl.mem_nhds hz)
      filter_upwards [hc] with w hw
      exact image_eq_zero_of_nmem_tsupport hw
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (h0.mono fun w hw => by simp [hw])

theorem gam_transform (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) (a b : C.pts) {y : PlaneCoord}
    (hy : y ∈ C.ov a b) (v : PlaneCoord) :
    (∑ d : Fin 2, (fderiv ℝ (chg (C.e a) (C.e b)) y v) d •
        C.gam ρ b (chg (C.e a) (C.e b) y) d) * C.g a b ((C.e a).symm y) =
      C.g a b ((C.e a).symm y) * (∑ d : Fin 2, v d • C.gam ρ a y d) -
        Matrix.of (fderiv ℝ (fun w => fun i j => C.g a b ((C.e a).symm w) i j) y v) := by
  set z := (C.e a).symm y with hzdef
  have hza : z ∈ (C.e a).source := (C.e a).map_target hy.1
  have hzb : z ∈ (C.e b).source := hy.2
  have hzb' : (C.e b).symm (chg (C.e a) (C.e b) y) = z := (C.e b).left_inv hzb
  have haa : y ∈ C.ov a a := C.self_mem_ov hy.1
  have hG : ∀ i j, DifferentiableAt ℝ (fun w => C.g a b ((C.e a).symm w) i j) y :=
    fun i j => C.g_differentiableAt hf a a b ⟨haa, hy⟩ i j
  rw [C.sum_gam ρ b, C.sum_gam ρ a, hzb', of_fderiv_eq_dM hG]
  simp only [← hzdef]
  have h1 : dM (fun w => C.g a b ((C.e a).symm w)) y v =
      ∑ c, ρ c z • dM (fun w => C.g a b ((C.e a).symm w)) y v := by
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ z), one_smul]
  conv_rhs => arg 2; rw [h1]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : ρ c z = 0
  · simp [h0]
  have hzc : z ∈ (C.e c).source := hρ c (subset_tsupport _ h0)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  congr 1
  have hac : y ∈ C.ov a c := ⟨hy.1, hzc⟩
  have hH : ∀ i j, DifferentiableAt ℝ (fun w => C.g b c ((C.e a).symm w) i j) y :=
    fun i j => C.g_differentiableAt hf a b c ⟨hy, hac⟩ i j
  have hbc : chg (C.e a) (C.e b) y ∈ C.ov b c := by
    refine ⟨(C.e b).map_source hzb, ?_⟩
    show (C.e b).symm (chg (C.e a) (C.e b) y) ∈ (C.e c).source
    rw [hzb']
    exact hzc
  have hK : ∀ i j, DifferentiableAt ℝ (fun w => C.g b c ((C.e b).symm w) i j)
      (chg (C.e a) (C.e b) y) := fun i j =>
    C.g_differentiableAt hf b b c ⟨C.self_mem_ov ((C.e b).map_source hzb), hbc⟩ i j
  have hφ : DifferentiableAt ℝ (chg (C.e a) (C.e b)) y :=
    ((C.chg_contDiffOn hf.continuous a b).differentiableOn
      (by exact_mod_cast le_top)).differentiableAt ((C.isOpen_ov a b).mem_nhds hy)
  have h2 : dM (fun w => C.g b c ((C.e b).symm w)) (chg (C.e a) (C.e b) y)
      (fderiv ℝ (chg (C.e a) (C.e b)) y v) =
      dM (fun w => C.g b c ((C.e a).symm w)) y v := by
    rw [← dM_comp hK hφ]
    refine dM_congr ?_ v
    filter_upwards [(C.isOpen_ov a b).mem_nhds hy] with w hw
    show C.g b c ((C.e b).symm (C.e b ((C.e a).symm w))) = _
    erw [(C.e b).left_inv hw.2]
    try rfl
  have h3 : dM (fun w => C.g a c ((C.e a).symm w)) y v =
      dM (fun w => C.g b c ((C.e a).symm w)) y v * C.g a b z +
        C.g b c z * dM (fun w => C.g a b ((C.e a).symm w)) y v := by
    rw [hzdef, ← dM_mul hH hG]
    refine dM_congr ?_ v
    filter_upwards [(C.isOpen_ov a b).mem_nhds hy, (C.isOpen_ov a c).mem_nhds hac]
      with w hw hw'
    exact (C.g_comp hf.continuous a b c ((C.e a).map_target hw.1) hw.2 hw'.2).symm
  have h4 : C.g a b z * C.g c a z = C.g c b z := C.g_comp hf.continuous c a b hzc hza hzb
  have h5 : C.g c b z * C.g b c z = 1 := by
    rw [C.g_comp hf.continuous b c b hzb hzc hzb, C.g_self hf.continuous b hzb]
  rw [h2, h3, ← Matrix.mul_assoc (C.g a b z), h4, Matrix.mul_add, ← Matrix.mul_assoc (C.g c b z),
    ← Matrix.mul_assoc (C.g c b z), h5, Matrix.one_mul, add_sub_cancel_right]

def connection (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) :
    BundleConnection (C.system hf.continuous) (C.cocycle hf) where
  gamma := C.gam ρ
  contDiffOn_gamma a := (C.gam_contDiffOn hf ρ hρ a).of_le (by exact_mod_cast le_top)
  transformation a b _ hy v := C.gam_transform hf ρ hρ a b hy v

theorem connection_smooth (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) : (C.connection hf ρ hρ).IsSmooth :=
  fun _ a => (C.gam_contDiffOn hf ρ hρ a).of_le (by exact_mod_cast le_top)

theorem exists_partition : ∃ ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ,
    ρ.IsSubordinate fun a => (C.e a).source := by
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  refine SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,ℂ)) isClosed_univ _
    (fun a => (C.e a).open_source) fun z _ => ?_
  obtain ⟨a, ha, -⟩ := C.covers z
  exact mem_iUnion.2 ⟨a, ha⟩

/-! #### The bundle of `(0,1)`-forms -/

/-- The complex derivative of the chart change at a point of the surface. -/
def tr (a b : C.pts) (z : Γ.N) : ℂ := deriv (ht a.1 b.1) (chartAt ℂ a.1 z)

def f01 (endo : X → V →L[ℝ] V) (a b : C.pts) (z : Γ.N) : Mx V :=
  (Complex.normSq (C.tr a b z))⁻¹ •
    (((C.tr a b z).re • (1 : Mx V) + (C.tr a b z).im • C.jm endo b z) * C.g a b z)

theorem f01_self (hf : Continuous f) (endo : X → V →L[ℝ] V) (a : C.pts) {z : Γ.N}
    (hz : z ∈ (C.e a).source) : C.f01 endo a a z = 1 := by
  have h : C.tr a a z = 1 := deriv_ht_self a.1 (C.mem_chart hf a hz)
  simp [f01, h, C.g_self hf a hz]

theorem f01_comp (hf : Continuous f) (endo : X → V →L[ℝ] V) (sq : ∀ x v, endo x (endo x v) = -v)
    (a b c : C.pts) {z : Γ.N} (ha : z ∈ (C.e a).source) (hb : z ∈ (C.e b).source)
    (hc : z ∈ (C.e c).source) : C.f01 endo b c z * C.f01 endo a b z = C.f01 endo a c z := by
  have h : C.tr a c z = C.tr b c z * C.tr a b z :=
    deriv_ht_comp a.1 b.1 c.1 (C.mem_chart hf a ha) (C.mem_chart hf b hb) (C.mem_chart hf c hc)
  have hcom : C.g b c z * ((C.tr a b z).re • (1 : Mx V) + (C.tr a b z).im • C.jm endo b z) =
      ((C.tr a b z).re • (1 : Mx V) + (C.tr a b z).im • C.jm endo c z) * C.g b c z := by
    rw [Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      C.jm_commute hf endo b c hb hc]
  unfold f01
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, h, Complex.normSq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.g b c z), hcom, Matrix.mul_assoc,
    C.g_comp hf a b c ha hb hc, ← Matrix.mul_assoc,
    complex_mul (C.jm_sq hf endo sq c hc), Complex.mul_re, Complex.mul_im]

theorem tr_symm (a b : C.pts) {y : PlaneCoord} (hy : y ∈ (C.e a).target) :
    C.tr a b ((C.e a).symm y) = deriv (ht a.1 b.1) (plane.symm y) := by
  unfold tr
  rw [C.chart_symm_eq a y hy]

theorem f01_continuousOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)))
    (a b : C.pts) :
    ContinuousOn (fun y => C.f01 endo a b ((C.e a).symm y)) (C.ov a b) := by
  have hd : ContinuousOn (fun y => deriv (ht a.1 b.1) (plane.symm y)) (C.ov a b) := by
    have h := (ht_contDiffOn a.1 b.1).continuousOn_deriv_of_isOpen
      (isOpen_ht_domain a.1 b.1) le_top
    exact h.comp plane.symm.continuous.continuousOn fun y hy => C.ov_domain hf.continuous hy
  have hJ : ContinuousOn (fun y => C.jm endo b ((C.e a).symm y)) (C.ov a b) :=
    (C.jm_contDiffOn hf endo sm a b).continuousOn
  have hg : ContinuousOn (fun y => C.g a b ((C.e a).symm y)) (C.ov a b) :=
    ((C.g_contDiffOn hf a a b).continuousOn).mono fun y hy => ⟨C.self_mem_ov hy.1, hy⟩
  have h : ContinuousOn (fun y => (Complex.normSq (deriv (ht a.1 b.1) (plane.symm y)))⁻¹ •
      (((deriv (ht a.1 b.1) (plane.symm y)).re • (1 : Mx V) +
        (deriv (ht a.1 b.1) (plane.symm y)).im • C.jm endo b ((C.e a).symm y)) *
        C.g a b ((C.e a).symm y))) (C.ov a b) := by
    refine ContinuousOn.smul ?_ (ContinuousOn.mul (ContinuousOn.add ?_ ?_) hg)
    · refine (Complex.continuous_normSq.comp_continuousOn hd).inv₀ fun y hy => ?_
      have hne : deriv (ht a.1 b.1) (plane.symm y) ≠ 0 := by
        have hz := C.ov_domain hf.continuous hy
        have hz' : (C.e a).symm y ∈ (chartAt ℂ a.1).source :=
          C.mem_chart hf.continuous a ((C.e a).map_target hy.1)
        have hzb : (C.e a).symm y ∈ (chartAt ℂ b.1).source := C.mem_chart hf.continuous b hy.2
        have h1 := deriv_ht_comp a.1 b.1 a.1 hz' hzb hz'
        rw [deriv_ht_self a.1 hz', C.chart_symm_eq a y hy.1] at h1
        intro h0
        rw [h0, mul_zero] at h1
        exact one_ne_zero h1
      exact (Complex.normSq_pos.2 hne).ne'
    · exact (Complex.continuous_re.comp_continuousOn hd).smul continuousOn_const
    · exact (Complex.continuous_im.comp_continuousOn hd).smul hJ
  refine h.congr fun y hy => ?_
  simp only [f01, C.tr_symm a b hy.1]

def forms (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sq : ∀ x v, endo x (endo x v) = -v)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X))) :
    BundleCocycle (C.system hf.continuous) (Fin (Module.finrank ℝ V)) where
  trans := C.f01 endo
  trans_self a _ hz := C.f01_self hf.continuous endo a hz
  trans_comp a b c _ ha hb hc := C.f01_comp hf.continuous endo sq a b c ha hb hc
  contDiffOn_trans a b := by
    refine contDiffOn_zero.2 ?_
    exact C.f01_continuousOn hf endo sm a b

theorem zeroOne (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sq : ∀ x v, endo x (endo x v) = -v)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X))) :
    IsZeroOneCocycle (C.system hf.continuous) (C.cocycle hf) (C.complex hf endo sq sm)
      (C.forms hf endo sq sm) := by
  intro a b y hy
  have hy' : y ∈ C.ov a b := hy
  have h0 : plane.symm (planeDir 0) = 1 := by
    rw [plane_symm_apply]; simp [planeDir]
  have e : (C.system hf.continuous).change a b = chg (C.e a) (C.e b) := rfl
  have hw : fderiv ℝ ((C.system hf.continuous).change a b) y (planeDir 0) =
      plane (C.tr a b ((C.e a).symm y)) := by
    rw [e, C.fderiv_chg hf.continuous a b hy', h0, mul_one, C.tr_symm a b hy'.1]
  have hre : plane (C.tr a b ((C.e a).symm y)) 0 = (C.tr a b ((C.e a).symm y)).re := by
    simp [plane_apply]
  have him : plane (C.tr a b ((C.e a).symm y)) 1 = (C.tr a b ((C.e a).symm y)).im := by
    simp [plane_apply]
  have hJ : (C.complex hf endo sq sm).J b ((C.system hf.continuous).change a b y) =
      C.jm endo b ((C.e a).symm y) := by
    show C.jm endo b ((C.e b).symm (C.e b ((C.e a).symm y))) = _
    erw [(C.e b).left_inv hy'.2]
    try rfl
  rw [hw, hre, him, hJ]
  show _ * C.f01 endo a b ((C.e a).symm y) = C.g a b ((C.e a).symm y)
  set z := (C.e a).symm y with hz
  have hzb : z ∈ (C.e b).source := hy'.2
  have hne : Complex.normSq (C.tr a b z) ≠ 0 := by
    have hza : z ∈ (chartAt ℂ a.1).source :=
      C.mem_chart hf.continuous a ((C.e a).map_target hy'.1)
    have h1 := deriv_ht_comp a.1 b.1 a.1 hza (C.mem_chart hf.continuous b hzb) hza
    rw [deriv_ht_self a.1 hza] at h1
    refine (Complex.normSq_pos.2 fun h => ?_).ne'
    rw [show deriv (ht a.1 b.1) (chartAt ℂ a.1 z) = 0 from h, mul_zero] at h1
    exact one_ne_zero h1
  have hsub : (C.tr a b z).re • (1 : Mx V) - (C.tr a b z).im • C.jm endo b z =
      (C.tr a b z).re • (1 : Mx V) + (-(C.tr a b z).im) • C.jm endo b z := by
    rw [neg_smul, sub_eq_add_neg]
  unfold f01
  rw [hsub, Matrix.mul_smul, ← Matrix.mul_assoc,
    complex_mul (C.jm_sq hf.continuous endo sq b hzb)]
  have h1 : (C.tr a b z).re * (C.tr a b z).re - -(C.tr a b z).im * (C.tr a b z).im =
      Complex.normSq (C.tr a b z) := by
    rw [Complex.normSq_apply]; ring
  have h2 : (C.tr a b z).re * (C.tr a b z).im + -(C.tr a b z).im * (C.tr a b z).re = 0 := by ring
  rw [h1, h2, zero_smul, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-! #### The pullback frames -/

/-- The frame of `u^*TX` over the chart `a` (arbitrary outside the chart). -/
def frame (a : C.pts) (z : Γ.N) : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V :=
  open Classical in
  if h : f z ∈ (chartAt V (f a.1)).source then
    (fr V).symm.trans (ContinuousLinearEquiv.equivOfInverse (cc (V := V) (f a.1) (f z) (f z))
      (cc (V := V) (f z) (f a.1) (f z))
      (fun v => by rw [cc_comp h (mem_chart_source V (f z)) h, cc_self h])
      (fun v => by
        rw [cc_comp (mem_chart_source V (f z)) h (mem_chart_source V (f z)),
          cc_self (mem_chart_source V (f z))]))
  else (fr V).symm

theorem frame_apply (a : C.pts) {z : Γ.N} (h : f z ∈ (chartAt V (f a.1)).source)
    (v : Fin (Module.finrank ℝ V) → ℝ) :
    C.frame a z v = cc (V := V) (f a.1) (f z) (f z) ((fr V).symm v) := by
  unfold frame
  rw [dif_pos h]
  rfl

end Bundle
end FrameCover

/-- Pardon B.4: the pullback of `TX` to the normalization is a compact normalized bundle,
with holomorphic charts and smooth complex linear frames. -/
theorem exists_pullbackBundle {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X} (J : TameJ M)
    (Γ : NodalCurve) (u : Γ.C → X) (hu : Γ.IsSmooth 𝓘(ℝ,V) u) :
    letI := J.ac.manifold
    ∃ (A : Type) (_ : Fintype A)
      (B : CompactNormalizedBundle Γ.N A (Fin (Module.finrank ℝ V)))
      (e : ∀ (_ : A) (_ : Γ.N), (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V),
      (∀ a : A,
        IsOpen (B.S.chart a).source ∧
        ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
          (fun z : Γ.N => ((B.S.chart a z 0 : ℝ) : ℂ) +
            ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.S.chart a).source ∧
        ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
          (fun w : ℂ => (B.S.chart a).symm ![w.re,w.im])
          {w : ℂ | ![w.re,w.im] ∈ (B.S.chart a).target}) ∧
      (∀ a (v : Fin (Module.finrank ℝ V) → ℝ), ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,V).tangent ∞
        (fun z : Γ.N => (⟨u (Γ.ν z), e a z v⟩ : TangentBundle 𝓘(ℝ,V) X))
        (B.S.chart a).source) ∧
      (∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
        ∀ v, e b z (Matrix.mulVec (B.T.trans a b z) v) = e a z v) ∧
      ∀ a z, z ∈ (B.S.chart a).source → ∀ v,
        e a z (Matrix.mulVec (B.J.J a (B.S.chart a z)) v) = J.ac.endo (u (Γ.ν z)) (e a z v) := by
  letI := J.ac.manifold
  haveI := J.ac.finite
  have hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ (fun z => u (Γ.ν z)) := hu
  have sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X =>
        (⟨v.1, J.ac.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)) := J.smooth
  obtain ⟨C⟩ := exists_frameCover (V := V) Γ (fun z => u (Γ.ν z)) hf.continuous
  obtain ⟨ρ, hρ⟩ := C.exists_partition
  refine ⟨C.pts, inferInstance,
    { S := C.system hf.continuous
      hasOpenOverlaps := C.hasOpenOverlaps hf.continuous
      smoothAtlas := C.isSmoothAtlas hf.continuous
      holomorphicAtlas := C.isHolomorphicAtlas hf.continuous
      separatedAtlas := C.isSeparatedAtlas hf.continuous
      T := C.cocycle hf
      smoothT := C.cocycle_smooth hf
      J := C.complex hf J.ac.endo J.ac.sq sm
      Γ := C.connection hf ρ hρ
      smoothΓ := C.connection_smooth hf ρ hρ
      F := C.forms hf J.ac.endo J.ac.sq sm
      zeroOne := C.zeroOne hf J.ac.endo J.ac.sq sm },
    fun a z => C.frame a z, fun a => ⟨(C.e a).open_source, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (chartAt ℂ a.1) (C.e a).source :=
      (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (x := a.1) (n := ω)).mono
        fun z hz => C.mem_chart hf.continuous a hz
    refine h.congr fun z _ => ?_
    show ((C.e a z 0 : ℝ) : ℂ) + ((C.e a z 1 : ℝ) : ℂ) * Complex.I = chartAt ℂ a.1 z
    exact (plane_symm_apply (C.e a z)).symm.trans (plane.symm_apply_apply (chartAt ℂ a.1 z))
  · have hsub : {w : ℂ | (![w.re,w.im] : PlaneCoord) ∈ (C.e a).target} ⊆
        (chartAt ℂ a.1).target := fun w hw => by
      have h := planeChart_target_subset _ _ (y := (![w.re,w.im] : PlaneCoord)) hw
      rwa [← plane_apply, plane.symm_apply_apply] at h
    refine ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := a.1) (n := ω)).mono hsub).congr
      fun w _ => ?_
    show (chartAt ℂ a.1).symm (plane.symm (![w.re,w.im] : PlaneCoord)) = (chartAt ℂ a.1).symm w
    rw [← plane_apply, plane.symm_apply_apply]
  · intro a v
    let t := trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _) (u (Γ.ν a.1))
    have h : ContMDiffOn 𝓘(ℝ,ℂ) (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞
        (fun z => t.toPartialHomeomorph.symm (u (Γ.ν z), (fr V).symm v)) (C.e a).source :=
      ((trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _)
          (u (Γ.ν a.1))).contMDiffOn_symm (n := ∞) (IB := 𝓘(ℝ,V))).comp
        (hf.prod_mk contMDiff_const).contMDiffOn
        fun z hz => t.mem_target.2 (C.mem_target_chart hf.continuous a hz)
    refine h.congr fun z hz => ?_
    have hm := C.mem_target_chart hf.continuous a hz
    have htr : t.toPartialHomeomorph.symm (u (Γ.ν z), (fr V).symm v) =
        (⟨u (Γ.ν z), cc (V := V) (u (Γ.ν a.1)) (u (Γ.ν z)) (u (Γ.ν z)) ((fr V).symm v)⟩ :
          TangentBundle 𝓘(ℝ,V) X) := triv_symm hm _
    rw [htr, C.frame_apply a hm]
  · intro a b z ha hb v
    have hma := C.mem_target_chart hf.continuous a ha
    have hmb := C.mem_target_chart hf.continuous b hb
    show C.frame b z ((C.g a b z).mulVec v) = C.frame a z v
    rw [C.frame_apply b hmb, C.frame_apply a hma]
    unfold FrameCover.g gm
    rw [mat_mulVec, ContinuousLinearEquiv.symm_apply_apply,
      cc_comp hma hmb (mem_chart_source V _)]
  · intro a z ha v
    have hm := C.mem_target_chart hf.continuous a ha
    show C.frame a z ((C.jm J.ac.endo a ((C.e a).symm (C.e a z))).mulVec v) =
      J.ac.endo (u (Γ.ν z)) (C.frame a z v)
    rw [(C.e a).left_inv ha, C.frame_apply a hm, C.frame_apply a hm]
    unfold FrameCover.jm
    rw [mat_mulVec, ContinuousLinearEquiv.symm_apply_apply]
    exact cc_jl J.ac.endo hm _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle

