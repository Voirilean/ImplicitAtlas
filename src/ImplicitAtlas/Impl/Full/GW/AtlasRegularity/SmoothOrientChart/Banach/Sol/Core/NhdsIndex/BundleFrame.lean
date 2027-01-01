import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Basic
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic

/-! Tangent frames, almost complex structure in frames, matrix derivatives, and holomorphic
plane charts on the normalization of a nodal curve. -/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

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
  have h := congrArg (fun f => f w)
    (Matrix.toLin'_toMatrix' ((fr V).toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap ∘ₗ
      (fr V).symm.toLinearEquiv.toLinearMap))
  dsimp only at h
  rw [Matrix.toLin'_apply] at h
  exact h

theorem mat_comp (L M : V →L[ℝ] V) : mat (L.comp M) = mat L * mat M := by
  unfold mat
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  refine LinearMap.ext fun w => ?_
  change fr V (L (M ((fr V).symm w))) = fr V (L ((fr V).symm (fr V (M ((fr V).symm w)))))
  rw [(fr V).symm_apply_apply]

theorem mat_eq_one (L : V →L[ℝ] V) (h : ∀ v, L v = v) : mat L = 1 := by
  unfold mat
  rw [← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, h]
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
  rw [← mat_comp (cc (V := V) y' y'' p) (cc (V := V) y y' p)]
  exact congrArg mat (ContinuousLinearMap.ext fun v => cc_comp (V := V) h h' h'' v)

theorem gm_contMDiffOn (y y' : X) :
    ContMDiffOn 𝓘(ℝ,V)
      𝓘(ℝ, Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ) ∞
      (fun p => fun i j => gm (V := V) y y' p i j)
      ((chartAt V y).source ∩ (chartAt V y').source) :=
  (contDiff_mat (V := V)).contMDiff.comp_contMDiffOn (cc_contMDiffOn (V := V) y y')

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
  exact mat_apply (jl endo y p) i j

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

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
