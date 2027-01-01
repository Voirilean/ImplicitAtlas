import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Tube
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak

/-! The principal part of the linearized operator on a node disk.

Pardon, arXiv:1309.2370v6, §B.7 and Lemma B.6.1: in the flat target trivialization `pt`, which
intertwines the almost complex structures, the linearized equation on the disk around a node is
`½(∂ₛ + J(p₀)∂ₜ)` plus a zeroth order term, with no error in the principal part. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends

open scoped Manifold ContDiff Topology Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open Set Metric Filter

set_option maxHeartbeats 1000000

/-- A derivative of a map from the normalized curve into a normed space, read in its chart. -/
theorem mfderiv_eq_fderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {f : M → F} {z : M}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f z) :
    DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, ℂ) z).symm) (extChartAt 𝓘(ℝ, ℂ) z z) ∧
      ∀ w : ℂ, (show F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f z w) =
        fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, ℂ) z).symm) (extChartAt 𝓘(ℝ, ℂ) z z) w := by
  have hd := hf.differentiableWithinAt_writtenInExtChartAt
  have he : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) z f = f ∘ (extChartAt 𝓘(ℝ, ℂ) z).symm := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  rw [he, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd
  refine ⟨hd, fun w => ?_⟩
  rw [hf.mfderiv, he, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- A transported fibre field over a smooth base map is a smooth tangent vector field. -/
theorem contMDiffAt_pt_field {I : Context} [IsManifold 𝓘(ℝ, I.V) ∞ I.X] (T : Tube I)
    (hT : T.Good) {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (N : I.X) (W : M → I.V) (b : M → I.X) (z : M)
    (hW : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ W z) (hb : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ b z)
    (ht : (N, b z) ∈ T.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun l => (⟨b l, T.pt N (b l) (W l)⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z := by
  have hopen : IsOpen {t : TangentBundle 𝓘(ℝ, I.V) I.X × I.X | (t.1.1, t.2) ∈ T.target} :=
    hT.2.1.preimage (((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))).comp
      continuous_fst).prod_mk continuous_snd)
  have hF : ContMDiffAt (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X × I.X =>
        (⟨t.2, T.pt t.1.1 t.2 t.1.2⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (⟨N, W z⟩, b z) :=
    hT.2.2.2.2.1.contMDiffAt (hopen.mem_nhds ht)
  have hN : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun l => (⟨N, W l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun l =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) N
        (⟨N, W l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) z
    have he : (fun l => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) N
        (⟨N, W l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) = W :=
      funext fun l => trivializationAt_tangent_self N (W l)
    rw [he]
    exact hW
  exact ContMDiffAt.comp (g := fun t : TangentBundle 𝓘(ℝ, I.V) I.X × I.X =>
      (⟨t.2, T.pt t.1.1 t.2 t.1.2⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
    z hF (hN.prod_mk hb)

variable {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)

/-- On a node disk the principal part of the realizing operator is exactly
`½(∂ₓ + J(p₀) ∂_y)`. -/
theorem node_symbol (e : NodeEnd g p) (es : g.D.S.E) (pts : Fin I.r → g.D.C p)
    (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hreal : Realizes (modelWeightedAtlasData hg hp) es pts hx op)
    {x : PlaneCoord} (hx1 : x ∈ disk 1)
    (hreg : ((g.D.norm p).ν (nodeDiscMap hg hp e x)).val ∈ g.D.reg) (d : Fin 2) (c : I.R) :
    ((op (Sum.inr (Sum.inl e))).A x d).mulVec c =
      (1 / 2 : ℝ) • (if d = 0 then c else (endJ g e.1.1).mulVec c) := by
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have htube : g.tube.Good := hg.2.2.2.1
  obtain ⟨a, ha⟩ : ∃ a : ModelChart g p, a = Sum.inr (Sum.inl e) := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨φ, hφ⟩ : ∃ φ : PlaneCoord → g.D.Riem p, φ = nodeDiscMap hg hp e := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PartialEquiv (g.D.Riem p) PlaneCoord, ψ = modelChart hg hp a :=
    ⟨_, rfl⟩
  have hψs : ∀ y, ψ.symm y = φ y := by
    intro y
    rw [hψ, ha, hφ]
    rfl
  have hψt : ψ.target = disk 1 := by
    rw [hψ, ha]
    rfl
  obtain ⟨z, hz⟩ : ∃ z : g.D.Riem p, z = φ x := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : I.X, N = g.node e.1.1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : g.D.Riem p → I.X, b = fun l => g.u p ((g.D.norm p).ν l) := ⟨_, rfl⟩
  have hxt : x ∈ ψ.target := by rw [hψt]; exact hx1
  have hψz : ψ z = x := by rw [hz, ← hψs x]; exact ψ.right_inv hxt
  have hzs : z ∈ ψ.source := by rw [hz, ← hψs x]; exact ψ.map_target hxt
  have htar : ∀ y ∈ disk 1, (b (φ y), N) ∈ g.tube.target ∧ (N, b (φ y)) ∈ g.tube.target := by
    intro y hy
    rw [hb, hN, hφ]
    exact nodeDiscMap_tube_target hg hp e hy
  have htz : (b z, N) ∈ g.tube.target ∧ (N, b z) ∈ g.tube.target := by
    rw [hz]
    exact htar x hx1
  -- the test field
  obtain ⟨H0, hH0⟩ : ∃ H0 : PlaneCoord → I.R, H0 = fun y => (y d - x d) • c := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : I.R →L[ℝ] I.V,
      L = LinearMap.toContinuousLinearMap (g.nodeFrame e.1.1).symm.toLinearMap := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : g.D.Riem p → I.V, W = fun l => L (H0 (ψ l)) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : g.D.Riem p → I.V, h = fun l => g.tube.pt N (b l) (W l) := ⟨_, rfl⟩
  have hFL : ∀ u : I.R, g.nodeFrame e.1.1 (L u) = u := fun u => by
    rw [hL]
    exact (g.nodeFrame e.1.1).apply_symm_apply u
  have hH0d : ∀ y : PlaneCoord,
      HasFDerivAt H0 ((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).smulRight c) y := by
    intro y
    rw [hH0]
    exact (((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).hasFDerivAt).sub_const (x d)).smul_const c
  have hH0x : H0 x = 0 := by rw [hH0]; simp
  have hsrc : ∀ y ∈ disk 1, modelSrcTriv hg hp a (φ y) (h (φ y)) = H0 y := by
    intro y hy
    have h1 : modelSrcTriv hg hp a (φ y) (h (φ y)) =
        g.nodeFrame e.1.1 (g.tube.pt (b (φ y)) N (h (φ y))) := by
      rw [ha, hb, hN]
      rfl
    have h2 : g.tube.pt (b (φ y)) N (h (φ y)) = W (φ y) := by
      rw [hh]
      exact ((htube.2.2.2.2.2.2.2 N (b (φ y)) (htar y hy).2).2.2.2 (W (φ y))).1
    have h3 : ψ (φ y) = y := by
      rw [← hψs y]
      exact ψ.right_inv (by rw [hψt]; exact hy)
    rw [h1, h2, hW]
    simp only [h3, hFL]
  have hev : (fun y => modelSrcTriv hg hp a (ψ.symm y) (h (ψ.symm y))) =ᶠ[𝓝 x] H0 := by
    filter_upwards [isOpen_ball.mem_nhds hx1] with y hy
    rw [hψs]
    exact hsrc y hy
  have hdiff : DifferentiableAt ℝ
      (fun y => modelSrcTriv hg hp a (ψ.symm y) (h (ψ.symm y))) x :=
    (hH0d x).differentiableAt.congr_of_eventuallyEq hev
  have hD : HasDerivAt (fun s : ℝ => modelTgtTriv hg hp a (ψ.symm x)
        (locResidual p es pts hx (s • h) (ψ.symm x) (modelTgtVec hg hp a (ψ.symm x))))
      ((op a).applySmooth (fun y => modelSrcTriv hg hp a (ψ.symm y) (h (ψ.symm y))) x) 0 := by
    rw [hψ] at hdiff ⊢
    refine hreal a x (by rw [hψ] at hxt; exact hxt) ?_ h hdiff
    show ((g.D.norm p).ν ((modelChart hg hp a).symm x)).val ∈ g.D.reg
    rw [← hψ, hψs x, hφ]
    exact hreg
  have happ : (op a).applySmooth (fun y => modelSrcTriv hg hp a (ψ.symm y) (h (ψ.symm y))) x =
      ((op a).A x d).mulVec c := by
    have hu : modelSrcTriv hg hp a (ψ.symm x) (h (ψ.symm x)) = 0 := hev.eq_of_nhds.trans hH0x
    have hfd : fderiv ℝ (fun y => modelSrcTriv hg hp a (ψ.symm y) (h (ψ.symm y))) x =
        (EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).smulRight c := by
      rw [hev.fderiv_eq]
      exact (hH0d x).fderiv
    funext i
    rw [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.applySmooth_apply,
      hfd, hu]
    have hz0 : ∑ j, (op a).B x i j * (0 : I.R) j = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hz0, add_zero]
    have hco : ∀ k : Fin 2, ((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).smulRight c)
        (planeDir k) = if d = k then c else 0 := by
      intro k
      show (planeDir k) d • c = _
      simp [planeDir, EuclideanSpace.single_apply, ite_smul]
    simp only [hco]
    rw [Finset.sum_eq_single d]
    · simp only [if_pos rfl]
      rfl
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
    · intro h'
      exact absurd (Finset.mem_univ d) h'
  -- derivative of the residual
  have hψsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ ψ z := by
    rw [hψ]
    exact (modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
      ((modelChart_isOpen_source hg hp a).mem_nhds (by rw [← hψ]; exact hzs))
  have hbsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ b z := by
    rw [hb]
    exact ((hg.2.2.2.2.1.2.2 p hp).1).contMDiffAt
  have hH0sm : ContDiff ℝ ∞ H0 := by
    rw [hH0]
    exact ((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const).smul
      contDiff_const
  have hWsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ W z := by
    rw [hW]
    exact ((L.contDiff.comp hH0sm).contMDiff.contMDiffAt).comp z hψsm
  have hW0 : W z = 0 := by
    rw [hW]
    simp only [hψz, hH0x, map_zero]
  have hh0 : h z = 0 := by
    rw [hh]
    simp only [hW0, map_zero]
  have hΦ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun l => (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z := by
    rw [hh]
    exact contMDiffAt_pt_field g.tube htube N W b z hWsm hbsm htz.2
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = modelTgtVec hg hp a z := ⟨_, rfl⟩
  obtain ⟨Hf, hHf⟩ : ∃ Hf : g.D.Riem p → I.V, Hf = fun l =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
        (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2 := ⟨_, rfl⟩
  obtain ⟨Db, hDb⟩ : ∃ Db : ℂ → I.V, Db = fun w =>
      (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) b z w) := ⟨_, rfl⟩
  obtain ⟨DH, hDH⟩ : ∃ DH : ℂ → I.V, DH = fun w =>
      (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) Hf z w) := ⟨_, rfl⟩
  have htl := fun s : ℝ => mfderiv_tube_exp_smul g.tube htube b h z hh0 hΦ s
  have hms : ∀ s : ℝ, g.tube.exp (b z) (s • h z) = b z := fun s => by
    rw [hh0, smul_zero]
    exact (htube.2.2.2.2.2.1 (b z)).2.1
  obtain ⟨J0, hJ0⟩ : ∃ J0 : I.V →L[ℝ] I.V, J0 = I.J.ac.endo (b z) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ → I.V, lam = fun a' =>
      g.D.S.lam.pullback es (g.D.base p) (fun i => (pts i).val)
        (fun i => ⟨hx i, (pts i).property⟩) z (b z) a' := ⟨_, rfl⟩
  have hR : ∀ s : ℝ, locResidual p es pts hx (s • h) z v =
      ((1 / 2 : ℝ) • (Db v + J0 (Db (Complex.I * v))) + lam v) +
        s • ((1 / 2 : ℝ) • (DH v + J0 (DH (Complex.I * v)))) := by
    intro s
    have key : ∀ (y : I.X) (D : ℂ → I.V), y = b z → (∀ w, D w = Db w + s • DH w) →
        g.tube.pt y (b z) (gwResidual ((g.D.norm p).surface.j z) (⇑(I.J.ac.endo y)) D
          (fun a' => g.D.S.lam.pullback es (g.D.base p) (fun i => (pts i).val)
            (fun i => ⟨hx i, (pts i).property⟩) z y a') v) =
        ((1 / 2 : ℝ) • (Db v + J0 (Db (Complex.I * v))) + lam v) +
          s • ((1 / 2 : ℝ) • (DH v + J0 (DH (Complex.I * v)))) := by
      intro y D hy hDw
      subst hy
      refine ((htube.2.2.2.2.2.1 (b z)).2.2.2 _).trans ?_
      have h1 : gwResidual ((g.D.norm p).surface.j z) (⇑(I.J.ac.endo (b z))) D
          (fun a' => g.D.S.lam.pullback es (g.D.base p) (fun i => (pts i).val)
            (fun i => ⟨hx i, (pts i).property⟩) z (b z) a') v =
          (1 / 2 : ℝ) • (D v + J0 (D (Complex.I * v))) + lam v := by
        rw [hJ0, hlam]
        rfl
      rw [h1, hDw, hDw, map_add, map_smul]
      module
    have h0 : locResidual p es pts hx (s • h) z v =
        g.tube.pt (g.tube.exp (b z) (s • h z)) (b z)
          (gwResidual ((g.D.norm p).surface.j z)
            (⇑(I.J.ac.endo (g.tube.exp (b z) (s • h z))))
            (fun w => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => g.tube.exp (b l) (s • h l)) z w)
            (fun a' => g.D.S.lam.pullback es (g.D.base p) (fun i => (pts i).val)
              (fun i => ⟨hx i, (pts i).property⟩) z (g.tube.exp (b z) (s • h z)) a') v) := by
      rw [hb]
      rfl
    rw [h0]
    refine key _ _ (hms s) fun w => ?_
    rw [hDb, hDH, hHf]
    exact (htl s).2 w
  have hRd : HasDerivAt (fun s : ℝ => locResidual p es pts hx (s • h) z v)
      ((1 / 2 : ℝ) • (DH v + J0 (DH (Complex.I * v)))) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const
      ((1 / 2 : ℝ) • (DH v + J0 (DH (Complex.I * v))))).const_add
      ((1 / 2 : ℝ) • (Db v + J0 (Db (Complex.I * v))) + lam v)
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hR)
  have hzx : ψ.symm x = z := by rw [hψs, hz]
  rw [hzx, ← hv, happ] at hD
  have hTd := (LinearMap.toContinuousLinearMap
    (modelTgtTriv hg hp a z).toLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hRd
  have heq := hD.unique hTd
  -- the derivative of the fibre field
  have hHfsm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) Hf z := by
    rw [hHf]
    exact (((Bundle.contMDiffAt_totalSpace
      (fun l => (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z).mp hΦ).2).mdifferentiableAt
      (by simp)
  obtain ⟨hHd, hHf'⟩ := mfderiv_eq_fderiv_chart hHfsm
  obtain ⟨hWd, _⟩ := mfderiv_eq_fderiv_chart (hWsm.mdifferentiableAt (by simp))
  obtain ⟨hψd, hψ'⟩ := mfderiv_eq_fderiv_chart (hψsm.mdifferentiableAt (by simp))
  obtain ⟨χ, hχ⟩ : ∃ χ : ℂ → g.D.Riem p, χ = (extChartAt 𝓘(ℝ, ℂ) z).symm := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = extChartAt 𝓘(ℝ, ℂ) z z := ⟨_, rfl⟩
  rw [← hχ, ← hζ] at hHd hWd hψd
  simp only [← hχ, ← hζ] at hHf' hψ'
  have hχζ : χ ζ = z := by rw [hχ, hζ]; exact extChartAt_to_inv z
  have hχc : ContinuousAt χ ζ := by rw [hχ, hζ]; exact continuousAt_extChartAt_symm z
  obtain ⟨B, hB⟩ : ∃ B : Basis (Fin (Module.finrank ℝ I.V)) ℝ I.V,
      B = Module.finBasis ℝ I.V := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin (Module.finrank ℝ I.V) → g.D.Riem p → I.V, E = fun i l =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
        (⟨b l, g.tube.pt N (b l) (B i)⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2 := ⟨_, rfl⟩
  have hEz : ∀ i, E i z = g.tube.pt N (b z) (B i) := fun i => by
    rw [hE]
    exact trivializationAt_tangent_self (b z) _
  have hEsm : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (E i) z := fun i => by
    have h1 := contMDiffAt_pt_field g.tube htube N (fun _ => B i) b z contMDiffAt_const hbsm htz.2
    have h2 := ((Bundle.contMDiffAt_totalSpace _ _).mp h1).2
    rw [hE]
    exact h2.mdifferentiableAt (by simp)
  have hEd : ∀ i, DifferentiableAt ℝ (E i ∘ χ) ζ := fun i => by
    have h1 := (mfderiv_eq_fderiv_chart (hEsm i)).1
    rwa [← hχ, ← hζ] at h1
  have hsum : Hf =ᶠ[𝓝 z] fun l => ∑ i, (B.repr (W l) i) • E i l := by
    have : ∀ᶠ l in 𝓝 z, b l ∈ (chartAt I.V (b z)).source :=
      hbsm.continuousAt.preimage_mem_nhds
        ((chartAt I.V (b z)).open_source.mem_nhds (mem_chart_source I.V (b z)))
    filter_upwards [this] with l hl
    have hlin := (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)).linear ℝ
      (show b l ∈ (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)).baseSet from hl)
    obtain ⟨M, hM⟩ : ∃ M : I.V →ₗ[ℝ] I.V, ∀ u : I.V,
        M u = (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
          (⟨b l, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2 :=
      ⟨hlin.mk' _, fun u => rfl⟩
    have h1 : Hf l = M (g.tube.pt N (b l) (W l)) := by
      rw [hM, hHf, hh]
    have h2 : ∀ i, E i l = M (g.tube.pt N (b l) (B i)) := fun i => by rw [hM, hE]
    have h3 : W l = ∑ i, B.repr (W l) i • B i := (B.sum_repr (W l)).symm
    rw [h1]
    conv_lhs => rw [h3]
    simp only [map_sum, map_smul, h2]
  have hDHW : ∀ w : ℂ, DH w = g.tube.pt N (b z) (fderiv ℝ (W ∘ χ) ζ w) := by
    intro w
    have h1 : (Hf ∘ χ) =ᶠ[𝓝 ζ] fun y => ∑ i, (B.repr (W (χ y)) i) • E i (χ y) :=
      hsum.comp_tendsto (by rw [← hχζ]; exact hχc)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Module.finrank ℝ I.V) → I.V →L[ℝ] ℝ,
        ∀ i u, ℓ i u = B.repr u i :=
      ⟨fun i => LinearMap.toContinuousLinearMap (B.coord i), fun i u => rfl⟩
    have hc : ∀ i, DifferentiableAt ℝ (fun y => B.repr (W (χ y)) i) ζ := fun i => by
      have h2 := (ℓ i).differentiableAt.comp ζ hWd
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => (hℓ i _).symm)
    have hcd : ∀ i, fderiv ℝ (fun y => B.repr (W (χ y)) i) ζ w =
        B.repr (fderiv ℝ (W ∘ χ) ζ w) i := fun i => by
      have h2 : (fun y => B.repr (W (χ y)) i) = (ℓ i) ∘ (W ∘ χ) :=
        funext fun y => (hℓ i _).symm
      rw [h2, fderiv_comp ζ (ℓ i).differentiableAt hWd, ContinuousLinearMap.fderiv]
      exact hℓ i _
    have hc0 : ∀ i, B.repr (W (χ ζ)) i = 0 := fun i => by
      rw [hχζ, hW0, map_zero]
      rfl
    have h3 : fderiv ℝ (Hf ∘ χ) ζ w = ∑ i, (B.repr (fderiv ℝ (W ∘ χ) ζ w) i) • E i z := by
      have hcE : ∀ i, DifferentiableAt ℝ (fun y => (B.repr (W (χ y)) i) • E i (χ y)) ζ :=
        fun i => (hc i).smul (hEd i)
      rw [h1.fderiv_eq, fderiv_sum (fun i _ => hcE i), ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : fderiv ℝ (fun y => (B.repr (W (χ y)) i) • E i (χ y)) ζ =
          (B.repr (W (χ ζ)) i) • fderiv ℝ (E i ∘ χ) ζ +
            (fderiv ℝ (fun y => B.repr (W (χ y)) i) ζ).smulRight (E i (χ ζ)) :=
        fderiv_smul (hc i) (hEd i)
      rw [h4, hc0, zero_smul, zero_add, ContinuousLinearMap.smulRight_apply, hcd, hχζ]
    have h5 : DH w = fderiv ℝ (Hf ∘ χ) ζ w := by
      rw [hDH]
      exact hHf' w
    rw [h5, h3]
    conv_rhs => rw [← B.sum_repr (fderiv ℝ (W ∘ χ) ζ w)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hEz, map_smul]
  have hDW : ∀ w : ℂ, fderiv ℝ (W ∘ χ) ζ w =
      L (((show PlaneCoord from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z w) d) • c) := by
    intro w
    have h1 : W ∘ χ = (L ∘ H0) ∘ (ψ ∘ χ) := by
      rw [hW]
      rfl
    have h2 : HasFDerivAt (L ∘ H0)
        (L.comp ((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).smulRight c)) ((ψ ∘ χ) ζ) :=
      L.hasFDerivAt.comp _ (hH0d _)
    have h3 := h2.comp ζ hψd.hasFDerivAt
    rw [h1, h3.fderiv, hψ' w]
    rfl
  have hinv : ∀ u : PlaneCoord, (show PlaneCoord from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ x u)) = u := by
    intro u
    have hφsm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ φ x := by
      rw [hφ]
      exact (nodeDiscMap_contMDiffOn hg hp e).contMDiffAt (isOpen_ball.mem_nhds hx1)
    have hψx : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ (φ x) := by
      rw [← hz]
      exact hψsm.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp x hψx (hφsm.mdifferentiableAt (by simp))
    have h2 : ψ ∘ φ =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx1] with y hy
      show ψ (φ y) = y
      rw [← hψs y]
      exact ψ.right_inv (by rw [hψt]; exact hy)
    rw [h2.mfderiv_eq, mfderiv_id, ← hz] at h1
    exact (congrArg (fun A => (show PlaneCoord from A u)) h1).symm
  have hv0 : v = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ x (planeDir 0) := by
    have h1 : (fun y => (modelChart hg hp a).symm y) = φ := by
      funext y
      rw [← hψ]
      exact hψs y
    rw [hv]
    show mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (fun y => (modelChart hg hp a).symm y)
      (modelChart hg hp a z) (planeDir 0) = _
    rw [h1, ← hψ, hψz]
    rfl
  have hv1 : Complex.I * v = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ x (planeDir 1) := by
    have h1 := nodeDiscMap_holo hg hp e hx1
    rw [← hφ] at h1
    rw [hv0]
    exact h1.symm
  have hW0d : fderiv ℝ (W ∘ χ) ζ v = L ((planeDir 0 : PlaneCoord) d • c) := by
    rw [hDW v, hv0, hinv]
  have hW1d : fderiv ℝ (W ∘ χ) ζ (Complex.I * v) = L ((planeDir 1 : PlaneCoord) d • c) := by
    rw [hDW (Complex.I * v), hv1, hinv]
  have hJm : ∀ u : I.R, (endJ g e.1.1).mulVec u =
      g.nodeFrame e.1.1 (show I.V from I.J.ac.endo N (L u)) := fun u => by
    rw [hN, hL, endJ, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hfin : modelTgtTriv hg hp a z ((1 / 2 : ℝ) • (DH v + J0 (DH (Complex.I * v)))) =
      (1 / 2 : ℝ) • ((planeDir 0 : PlaneCoord) d • c +
        (endJ g e.1.1).mulVec ((planeDir 1 : PlaneCoord) d • c)) := by
    have h1 : ∀ u : I.V, modelTgtTriv hg hp a z u = g.nodeFrame e.1.1 (g.tube.pt (b z) N u) := by
      intro u
      rw [ha, hb, hN]
      rfl
    have h2 : g.tube.pt (b z) N (DH v) = fderiv ℝ (W ∘ χ) ζ v := by
      rw [hDHW]
      exact ((htube.2.2.2.2.2.2.2 N (b z) htz.2).2.2.2 _).1
    have h3 : g.tube.pt (b z) N (J0 (DH (Complex.I * v))) =
        (show I.V from I.J.ac.endo N (fderiv ℝ (W ∘ χ) ζ (Complex.I * v))) := by
      rw [hJ0]
      refine (((htube.2.2.2.2.2.2.2 (b z) N htz.1).2.2.2 (DH (Complex.I * v))).2).trans ?_
      have h4 : g.tube.pt (b z) N (DH (Complex.I * v)) =
          fderiv ℝ (W ∘ χ) ζ (Complex.I * v) := by
        rw [hDHW]
        exact ((htube.2.2.2.2.2.2.2 N (b z) htz.2).2.2.2 _).1
      exact congrArg (fun u : I.V => (show I.V from I.J.ac.endo N u)) h4
    rw [h1, map_smul, map_smul, map_add, map_add, h2, h3, hW0d, hW1d, hFL, hJm]
  have hfinal : ((op a).A x d).mulVec c =
      modelTgtTriv hg hp a z ((1 / 2 : ℝ) • (DH v + J0 (DH (Complex.I * v)))) := heq
  rw [hfinal, hfin]
  have h00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have h01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have h10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have h11 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  congr 1
  fin_cases d
  · simp [h00, h10, Matrix.mulVec_zero]
  · simp [h01, h11, Matrix.mulVec_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends
end
