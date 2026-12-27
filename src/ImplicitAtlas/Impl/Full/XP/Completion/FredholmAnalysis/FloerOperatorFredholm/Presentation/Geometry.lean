import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Linear

/-! A Whitney embedding of the target turns the tangent bundle, the almost complex structure and
the symplectic form along a smooth map into smooth families of linear maps of Euclidean spaces. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology RealInnerProductSpace

section LeftInverse

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- The orthogonal left inverse of an injective map. -/
def linv (G : U →L[ℝ] V) : V →L[ℝ] U :=
  haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
  (Ring.inverse ((ContinuousLinearMap.adjoint G).comp G)).comp (ContinuousLinearMap.adjoint G)

theorem gram_isUnit (G : U →L[ℝ] V) (hG : Function.Injective G) :
    haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
    IsUnit ((ContinuousLinearMap.adjoint G).comp G) := by
  haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
  have hinj : Function.Injective ((ContinuousLinearMap.adjoint G).comp G) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h : ⟪(ContinuousLinearMap.adjoint G) (G u), u⟫ = (0 : ℝ) := by
      rw [show (ContinuousLinearMap.adjoint G) (G u) = 0 from hu, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h
    exact hG (by rw [h, map_zero])
  set e := (LinearEquiv.ofInjectiveEndo
    ((ContinuousLinearMap.adjoint G).comp G).toLinearMap hinj).toContinuousLinearEquiv with he
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ U).symm e, ?_⟩
  exact ContinuousLinearMap.ext fun x => rfl

theorem linv_apply (G : U →L[ℝ] V) (hG : Function.Injective G) (u : U) : linv G (G u) = u := by
  haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
  have h := Ring.inverse_mul_cancel _ (gram_isUnit G hG)
  exact DFunLike.congr_fun h u

theorem adjoint_linv (G : U →L[ℝ] V) (hG : Function.Injective G) (w : V) :
    haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
    (ContinuousLinearMap.adjoint G) (G (linv G w)) = (ContinuousLinearMap.adjoint G) w := by
  haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
  have h := Ring.mul_inverse_cancel _ (gram_isUnit G hG)
  exact DFunLike.congr_fun h ((ContinuousLinearMap.adjoint G) w)

theorem linv_comp (G : U →L[ℝ] V) (hG : Function.Injective G) (R : U ≃L[ℝ] U) (w : V) :
    linv (G.comp (R : U →L[ℝ] U)) w = R.symm (linv G w) := by
  haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
  have hGR : Function.Injective (G.comp (R : U →L[ℝ] U)) := hG.comp R.injective
  have h1 := adjoint_linv (G.comp (R : U →L[ℝ] U)) hGR w
  have h2 : (ContinuousLinearMap.adjoint (G.comp (R : U →L[ℝ] U)))
      ((G.comp (R : U →L[ℝ] U)) (R.symm (linv G w))) =
      (ContinuousLinearMap.adjoint (G.comp (R : U →L[ℝ] U))) w := by
    rw [ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [adjoint_linv G hG]
  have hu := gram_isUnit (G.comp (R : U →L[ℝ] U)) hGR
  have hinj : Function.Injective
      ((ContinuousLinearMap.adjoint (G.comp (R : U →L[ℝ] U))).comp (G.comp (R : U →L[ℝ] U))) := by
    intro x y hxy
    have h := Ring.inverse_mul_cancel _ hu
    have hx := DFunLike.congr_fun h x
    have hy := DFunLike.congr_fun h y
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hx hy
    rw [← hx, ← hy, hxy]
  exact hinj (h1.trans h2.symm)

theorem contDiffOn_linv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {G : D → U →L[ℝ] V}
    {s : Set D} (hG : ContDiffOn ℝ ∞ G s) (hinj : ∀ y ∈ s, Function.Injective (G y)) :
    ContDiffOn ℝ ∞ (fun y => linv (G y)) s := by
  haveI : CompleteSpace U := FiniteDimensional.complete ℝ U
  set adj : (U →L[ℝ] V) →L[ℝ] (V →L[ℝ] U) := LinearMap.toContinuousLinearMap
    { toFun := fun f => ContinuousLinearMap.adjoint f
      map_add' := fun f g => map_add _ f g
      map_smul' := fun c f => by
        show ContinuousLinearMap.adjoint (c • f) = c • ContinuousLinearMap.adjoint f
        rw [LinearIsometryEquiv.map_smulₛₗ]
        simp } with hadj
  have ha : ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.adjoint (G y)) s :=
    adj.contDiff.comp_contDiffOn hG
  have hgram : ContDiffOn ℝ ∞ (fun y => (ContinuousLinearMap.adjoint (G y)).comp (G y)) s :=
    ha.clm_comp hG
  have hinv : ContDiffOn ℝ ∞
      (fun y => Ring.inverse ((ContinuousLinearMap.adjoint (G y)).comp (G y))) s := by
    intro y hy
    obtain ⟨u, hu⟩ := gram_isUnit (G y) (hinj y hy)
    have h : ContDiffAt ℝ ∞ Ring.inverse ((ContinuousLinearMap.adjoint (G y)).comp (G y)) := by
      rw [← hu]
      exact contDiffAt_ring_inverse ℝ u
    exact h.comp_contDiffWithinAt y (hgram y hy)
  exact hinv.clm_comp ha

end LeftInverse

section Target

variable (X : FloerCylinderInput)

/-- A Whitney embedding of the target. -/
structure Emb where
  N : ℕ
  e : X.target.M → EuclideanSpace ℝ (Fin N)
  smooth : ContMDiff X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e
  inj : ∀ x, Function.Injective (mfderiv X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)

theorem exists_emb : Nonempty (Emb X) := by
  haveI := X.target.σ.manifold
  haveI := X.target.σ.finite
  obtain ⟨n, e, h1, _, h3⟩ := exists_embedding_euclidean_of_compact (I := X.target.I) (M := X.target.M)
  exact ⟨⟨n, e, h1, h3⟩⟩

/-- Euclidean coordinates of the model space. -/
abbrev Eu := EuclideanSpace ℝ (Fin (Module.finrank ℝ X.target.E))

instance finiteModel : FiniteDimensional ℝ X.target.E := X.target.σ.finite

instance manifoldModel : IsManifold X.target.I ∞ X.target.M := X.target.σ.manifold

instance boundarylessModel : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩

def coordA : X.target.E ≃L[ℝ] Eu X := toEuclidean

/-- The derivative of the chart at `a`, at a point. -/
def toC (a x : X.target.M) : X.target.E →L[ℝ] X.target.E :=
  mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I a) x

/-- The derivative of the inverse chart. -/
def fromC (a : X.target.M) (z : X.target.E) : X.target.E →L[ℝ] X.target.E :=
  mfderiv 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I a).symm z

variable {X}

theorem fromC_toC {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (v : X.target.E) : fromC X a (extChartAt X.target.I a x) (toC X a x v) = v := by
  set φ := extChartAt X.target.I a with hφ
  have hz : φ x ∈ φ.target := φ.map_source hx
  have h1 : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) φ x :=
    mdifferentiableAt_chart (I := X.target.I) a hx
  have h2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I φ.symm (φ x) :=
    (contMDiffAt_chart_symm (I := X.target.I) a hz).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp x h2 h1
  have h4 : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with y hy
    exact φ.left_inv hy
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 v).symm

theorem toC_fromC {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (v : X.target.E) : toC X a x (fromC X a (extChartAt X.target.I a x) v) = v := by
  have hinj : Function.Injective (fromC X a (extChartAt X.target.I a x)) := by
    have hsur : Function.Surjective (fromC X a (extChartAt X.target.I a x)) := fun w =>
      ⟨toC X a x w, fromC_toC hx w⟩
    exact (LinearMap.injective_iff_surjective
      (f := (fromC X a (extChartAt X.target.I a x)).toLinearMap)).2 hsur
  exact hinj (fromC_toC hx _)

/-- The chart derivative as an equivalence of Euclidean coordinates. -/
def chartR {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) : Eu X ≃L[ℝ] Eu X :=
  (coordA X).symm.trans ((ContinuousLinearEquiv.equivOfInverse
    (fromC X a (extChartAt X.target.I a x)) (toC X a x) (fun v => toC_fromC hx v)
    (fun v => fromC_toC hx v)).trans (coordA X))

theorem chartR_apply {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (v : Eu X) : chartR hx v =
      coordA X (fromC X a (extChartAt X.target.I a x) ((coordA X).symm v)) := rfl

theorem chartR_symm_apply {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (v : Eu X) : (chartR hx).symm v = coordA X (toC X a x ((coordA X).symm v)) := rfl

variable (B : Emb X)

/-- The derivative of the embedding. -/
def Phi (x : X.target.M) : Eu X →L[ℝ] EuclideanSpace ℝ (Fin B.N) :=
  (show X.target.E →L[ℝ] EuclideanSpace ℝ (Fin B.N) from
    mfderiv X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin B.N)) B.e x).comp
    ((coordA X).symm : Eu X →L[ℝ] X.target.E)

theorem Phi_inj (x : X.target.M) : Function.Injective (Phi B x) := by
  intro a b h
  exact (coordA X).symm.injective (B.inj x h)

/-- The projection onto the tangent space. -/
def Pr (x : X.target.M) : EuclideanSpace ℝ (Fin B.N) →L[ℝ] EuclideanSpace ℝ (Fin B.N) :=
  (Phi B x).comp (linv (Phi B x))

/-- The almost complex structure in Euclidean coordinates of the model space. -/
def Jc (s : ℝ) (x : X.target.M) : Eu X →L[ℝ] Eu X :=
  (coordA X : X.target.E →L[ℝ] Eu X).comp
    ((show X.target.E →L[ℝ] X.target.E from (X.path.J s).endo x).comp
      ((coordA X).symm : Eu X →L[ℝ] X.target.E))

theorem Jc_apply (s : ℝ) (x : X.target.M) (v : Eu X) :
    Jc s x v = coordA X ((X.path.J s).endo x ((coordA X).symm v)) := rfl

theorem Jc_Jc (s : ℝ) (x : X.target.M) (v : Eu X) : Jc s x (Jc s x v) = -v := by
  rw [Jc_apply, Jc_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h : (show X.target.E from (X.path.J s).endo x
      ((X.path.J s).endo x ((coordA X).symm v))) = -((coordA X).symm v) :=
    (X.path.J s).sq x ((coordA X).symm v)
  change coordA X (show X.target.E from (X.path.J s).endo x
    ((X.path.J s).endo x ((coordA X).symm v))) = -v
  rw [h, map_neg, ContinuousLinearEquiv.apply_symm_apply]

/-- The almost complex structure on the image of the tangent space. -/
def Kr (s : ℝ) (x : X.target.M) :
    EuclideanSpace ℝ (Fin B.N) →L[ℝ] EuclideanSpace ℝ (Fin B.N) :=
  (Phi B x).comp ((Jc s x).comp (linv (Phi B x)))

theorem linv_Phi (x : X.target.M) (v : Eu X) : linv (Phi B x) (Phi B x v) = v :=
  linv_apply _ (Phi_inj B x) v

theorem geo (s : ℝ) (x : X.target.M) : Geo (Pr B x) (Kr B s x) := by
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  all_goals simp only [Pr, Kr, ContinuousLinearMap.comp_apply, linv_Phi, Jc_Jc, map_neg]

/-! ### Representation in a chart -/

/-- The derivative of the embedding read in the chart at `a`. -/
def Gc (a : X.target.M) (z : X.target.E) : Eu X →L[ℝ] EuclideanSpace ℝ (Fin B.N) :=
  (fderiv ℝ (B.e ∘ (extChartAt X.target.I a).symm) z).comp
    ((coordA X).symm : Eu X →L[ℝ] X.target.E)

theorem Gc_eq {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) :
    Gc B a (extChartAt X.target.I a x) = (Phi B x).comp (chartR hx : Eu X →L[ℝ] Eu X) := by
  set φ := extChartAt X.target.I a with hφ
  have hz : φ x ∈ φ.target := φ.map_source hx
  have hx' : φ.symm (φ x) = x := φ.left_inv hx
  have h2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I φ.symm (φ x) :=
    (contMDiffAt_chart_symm (I := X.target.I) a hz).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin B.N)) B.e (φ.symm (φ x)) :=
    (B.smooth.contMDiffAt).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp (φ x) h1 h2
  rw [mfderiv_eq_fderiv] at h3
  have key : ∀ p : X.target.M, p = x → ∀ w : X.target.E,
      (show X.target.E →L[ℝ] EuclideanSpace ℝ (Fin B.N) from
        mfderiv X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin B.N)) B.e p) w =
      (show X.target.E →L[ℝ] EuclideanSpace ℝ (Fin B.N) from
        mfderiv X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin B.N)) B.e x) w := by
    rintro p rfl w
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 := DFunLike.congr_fun h3 ((coordA X).symm v)
  refine h4.trans ((key _ hx' _).trans ?_)
  show _ = (show X.target.E →L[ℝ] EuclideanSpace ℝ (Fin B.N) from
        mfderiv X.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin B.N)) B.e x)
      ((coordA X).symm (chartR hx v))
  rw [chartR_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem Gc_inj {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) :
    Function.Injective (Gc B a (extChartAt X.target.I a x)) := by
  rw [Gc_eq B hx]
  exact (Phi_inj B x).comp (chartR hx).injective

theorem linv_Gc {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (w : EuclideanSpace ℝ (Fin B.N)) :
    linv (Gc B a (extChartAt X.target.I a x)) w = (chartR hx).symm (linv (Phi B x) w) := by
  rw [Gc_eq B hx]
  exact linv_comp _ (Phi_inj B x) _ w

theorem linv_Phi_eq {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (w : EuclideanSpace ℝ (Fin B.N)) :
    linv (Phi B x) w = chartR hx (linv (Gc B a (extChartAt X.target.I a x)) w) := by
  rw [linv_Gc B hx, ContinuousLinearEquiv.apply_symm_apply]

theorem Pr_eq {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) :
    Pr B x = (Gc B a (extChartAt X.target.I a x)).comp
      (linv (Gc B a (extChartAt X.target.I a x))) := by
  refine ContinuousLinearMap.ext fun w => ?_
  show Phi B x (linv (Phi B x) w) = Gc B a (extChartAt X.target.I a x)
    (linv (Gc B a (extChartAt X.target.I a x)) w)
  rw [linv_Phi_eq B hx]
  exact (DFunLike.congr_fun (Gc_eq B hx) _).symm

/-- The almost complex structure of the chart, in Euclidean coordinates. -/
def Jz (s : ℝ) (a : X.target.M) (z : X.target.E) : Eu X →L[ℝ] Eu X :=
  (coordA X : X.target.E →L[ℝ] Eu X).comp
    ((X.complexAt s a z).comp ((coordA X).symm : Eu X →L[ℝ] X.target.E))

theorem chartR_Jz {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) (s : ℝ)
    (v : Eu X) : chartR hx (Jz s a (extChartAt X.target.I a x) v) = Jc s x (chartR hx v) := by
  have key : ∀ p : X.target.M, p = x → ∀ w : X.target.E,
      fromC X a (extChartAt X.target.I a x) (toC X a x
        (show X.target.E from (X.path.J s).endo p w)) =
      (show X.target.E from (X.path.J s).endo x w) := by
    rintro p rfl w
    exact fromC_toC hx _
  have h : fromC X a (extChartAt X.target.I a x)
      (X.complexAt s a (extChartAt X.target.I a x) ((coordA X).symm v)) =
      (show X.target.E from (X.path.J s).endo x
        (fromC X a (extChartAt X.target.I a x) ((coordA X).symm v))) := by
    have hinv : (extChartAt X.target.I a).symm (extChartAt X.target.I a x) = x :=
      (extChartAt X.target.I a).left_inv hx
    have e : X.complexAt s a (extChartAt X.target.I a x) ((coordA X).symm v) =
        toC X a ((extChartAt X.target.I a).symm (extChartAt X.target.I a x))
          (show X.target.E from (X.path.J s).endo
            ((extChartAt X.target.I a).symm (extChartAt X.target.I a x))
            (fromC X a (extChartAt X.target.I a x) ((coordA X).symm v))) := rfl
    have e2 : ∀ p : X.target.M, p = x → ∀ w : X.target.E,
        toC X a p (show X.target.E from (X.path.J s).endo p w) =
        toC X a x (show X.target.E from (X.path.J s).endo x w) := by
      rintro p rfl w
      rfl
    rw [e, e2 _ hinv]
    exact fromC_toC hx _
  rw [chartR_apply, Jc_apply, chartR_apply, ContinuousLinearEquiv.symm_apply_apply]
  show coordA X (fromC X a (extChartAt X.target.I a x) ((coordA X).symm
    (coordA X (X.complexAt s a (extChartAt X.target.I a x) ((coordA X).symm v))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, h]

theorem Kr_eq {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) (s : ℝ) :
    Kr B s x = (Gc B a (extChartAt X.target.I a x)).comp
      ((Jz s a (extChartAt X.target.I a x)).comp
        (linv (Gc B a (extChartAt X.target.I a x)))) := by
  refine ContinuousLinearMap.ext fun w => ?_
  show Phi B x (Jc s x (linv (Phi B x) w)) = Gc B a (extChartAt X.target.I a x)
    (Jz s a (extChartAt X.target.I a x) (linv (Gc B a (extChartAt X.target.I a x)) w))
  rw [linv_Phi_eq B hx, ← chartR_Jz hx]
  exact (DFunLike.congr_fun (Gc_eq B hx) _).symm

theorem contDiffOn_Gc (a : X.target.M) :
    ContDiffOn ℝ ∞ (Gc B a) (extChartAt X.target.I a).target := by
  have h : ContDiffOn ℝ ∞ (B.e ∘ (extChartAt X.target.I a).symm)
      (extChartAt X.target.I a).target :=
    (B.smooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  exact (h.fderiv_of_isOpen (isOpen_extChartAt_target a) (m := ∞) (by simp)).clm_comp
    contDiffOn_const

theorem contDiffOn_linv_Gc (a : X.target.M) :
    ContDiffOn ℝ ∞ (fun z => linv (Gc B a z)) (extChartAt X.target.I a).target := by
  refine contDiffOn_linv (contDiffOn_Gc B a) fun z hz => ?_
  have h := Gc_inj B ((extChartAt X.target.I a).map_target hz)
  rwa [(extChartAt X.target.I a).right_inv hz] at h

theorem contDiffOn_Jz (a : X.target.M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X.target.E => Jz p.1 a p.2)
      (univ ×ˢ (extChartAt X.target.I a).target) := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × X.target.E => X.complexAt p.1 a p.2)
      (univ ×ˢ (extChartAt X.target.I a).target) :=
    contDiffOn_clm_apply.2 fun w => contDiffOn_complexAt_apply X a w
  exact contDiffOn_const.clm_comp (h.clm_comp contDiffOn_const)

/-! ### Along a smooth map -/

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Y : D → X.target.M}

theorem contDiffAt_chart (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) {a : X.target.M} {y : D}
    (hy : Y y ∈ (extChartAt X.target.I a).source) :
    ContDiffAt ℝ ∞ (fun y => extChartAt X.target.I a (Y y)) y := by
  have h : ContMDiffAt X.target.I 𝓘(ℝ, X.target.E) ∞ (extChartAt X.target.I a) (Y y) :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)
  exact (h.comp y hY.contMDiffAt).contDiffAt

theorem eventually_source (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) {a : X.target.M} {y : D}
    (hy : Y y ∈ (extChartAt X.target.I a).source) :
    ∀ᶠ w in 𝓝 y, Y w ∈ (extChartAt X.target.I a).source :=
  hY.continuous.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds hy)

theorem contDiffAt_Gc (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) {a : X.target.M} {y : D}
    (hy : Y y ∈ (extChartAt X.target.I a).source) :
    ContDiffAt ℝ ∞ (fun w => Gc B a (extChartAt X.target.I a (Y w))) y := by
  have h := (contDiffOn_Gc B a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds
    ((extChartAt X.target.I a).map_source hy))
  exact h.comp (f := fun w => extChartAt X.target.I a (Y w)) y (contDiffAt_chart hY hy)

theorem contDiffAt_linv_Gc (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) {a : X.target.M} {y : D}
    (hy : Y y ∈ (extChartAt X.target.I a).source) :
    ContDiffAt ℝ ∞ (fun w => linv (Gc B a (extChartAt X.target.I a (Y w)))) y := by
  have h := (contDiffOn_linv_Gc B a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds
    ((extChartAt X.target.I a).map_source hy))
  exact h.comp (f := fun w => extChartAt X.target.I a (Y w)) y (contDiffAt_chart hY hy)

theorem contDiffAt_Jz (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) {σ : D → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {a : X.target.M} {y : D}
    (hy : Y y ∈ (extChartAt X.target.I a).source) :
    ContDiffAt ℝ ∞ (fun w => Jz (σ w) a (extChartAt X.target.I a (Y w))) y := by
  have h := (contDiffOn_Jz (X := X) a).contDiffAt
    (x := (σ y, extChartAt X.target.I a (Y y)))
    ((isOpen_univ.prod (isOpen_extChartAt_target a)).mem_nhds
      ⟨mem_univ _, (extChartAt X.target.I a).map_source hy⟩)
  exact h.comp (f := fun w => (σ w, extChartAt X.target.I a (Y w))) y
    (hσ.contDiffAt.prod (contDiffAt_chart hY hy))

theorem contDiff_Pr (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) :
    ContDiff ℝ ∞ (fun y => Pr B (Y y)) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hy : Y y ∈ (extChartAt X.target.I (Y y)).source := mem_extChartAt_source _
  refine ((contDiffAt_Gc B hY hy).clm_comp (contDiffAt_linv_Gc B hY hy)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_source hY hy] with w hw
  exact Pr_eq B hw

theorem contDiff_Kr (hY : ContMDiff 𝓘(ℝ, D) X.target.I ∞ Y) {σ : D → ℝ}
    (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (fun y => Kr B (σ y) (Y y)) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hy : Y y ∈ (extChartAt X.target.I (Y y)).source := mem_extChartAt_source _
  refine ((contDiffAt_Gc B hY hy).clm_comp
    ((contDiffAt_Jz hY hσ hy).clm_comp (contDiffAt_linv_Gc B hY hy))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_source hY hy] with w hw
  exact Kr_eq B hw (σ w)

/-- The tangent vector of a Euclidean representative. -/
def vec (x : X.target.M) (w : EuclideanSpace ℝ (Fin B.N)) : X.target.E :=
  (coordA X).symm (linv (Phi B x) w)

theorem toC_vec {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (w : EuclideanSpace ℝ (Fin B.N)) :
    toC X a x (vec B x w) =
      (coordA X).symm (linv (Gc B a (extChartAt X.target.I a x)) w) := by
  unfold vec
  rw [linv_Phi_eq B hx, chartR_apply, ContinuousLinearEquiv.symm_apply_apply,
    toC_fromC hx]

theorem fromC_vec {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (w : EuclideanSpace ℝ (Fin B.N)) :
    vec B x w = fromC X a (extChartAt X.target.I a x)
      ((coordA X).symm (linv (Gc B a (extChartAt X.target.I a x)) w)) := by
  rw [← toC_vec B hx, fromC_toC hx]

end Target


end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
