import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts

/-! Linearization of the tube's local addition along the zero section.

Pardon, arXiv:1309.2370v6, Appendix B: the curves near the preglued curve are written as
`exp_u ξ`.  Along the zero section the derivative of the local addition is the identity on both
the horizontal and the vertical directions, so that `d(exp_b (s h)) = db + s dh` at points where
`h` vanishes. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open Set Filter Bundle

variable {I : Context} [IsManifold 𝓘(ℝ, I.V) ∞ I.X]

/-- In the chart of the tangent bundle at a zero vector, a nearby tangent vector is read as the
chart of its base point together with its fibre coordinate in the trivialization. -/
theorem extChartAt_tangent_zero (x₀ : I.X) (q : TangentBundle 𝓘(ℝ, I.V) I.X)
    (hq : q.proj ∈ (chartAt I.V x₀).source) :
    extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X) q =
      (extChartAt 𝓘(ℝ, I.V) x₀ q.proj,
        (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ q).2) := by
  rw [FiberBundle.extChartAt]
  have h1 : (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ q).1 = q.proj :=
    (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).coe_fst
      ((Trivialization.mem_source _).2 hq)
  simp only [PartialEquiv.coe_trans, Function.comp_apply, PartialEquiv.prod_coe,
    PartialEquiv.refl_coe, id_eq, PartialHomeomorph.coe_coe, Trivialization.coe_coe]
  rw [h1]

/-- The derivative of a map into the tangent bundle at a point sent to the zero section. -/
theorem mfderiv_tangent_valued {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
    (S : M → TangentBundle 𝓘(ℝ, I.V) I.X) (z : M) (x₀ : I.X) (hz : S z = ⟨x₀, 0⟩)
    (hS : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, I.V).tangent ∞ S z) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, I.V).tangent S z v : I.V × I.V) =
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, I.V) (fun l => (S l).proj) z v : I.V),
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, I.V)
          (fun l => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ (S l)).2) z v : I.V)) := by
  have h2 := (Bundle.contMDiffAt_totalSpace S z).mp hS
  have hx0 : (S z).proj = x₀ := by rw [hz]
  rw [hx0] at h2
  have hp : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, I.V) (fun l => (S l).proj) z :=
    h2.1.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, I.V)
      (fun l => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ (S l)).2) z :=
    h2.2.mdifferentiableAt (by simp)
  have hSd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, I.V).tangent S z := hS.mdifferentiableAt (by simp)
  have dp := hp.differentiableWithinAt_writtenInExtChartAt
  have df := hf.differentiableWithinAt_writtenInExtChartAt
  rw [hSd.mfderiv, hp.mfderiv, hf.mfderiv]
  simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    differentiableWithinAt_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at dp df ⊢
  rw [hz]
  dsimp only at dp df ⊢
  rw [hx0] at dp
  have hev : (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X) ∘ S ∘
        (extChartAt 𝓘(ℝ, F) z).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, F) z z)]
      fun ζ => ((extChartAt 𝓘(ℝ, I.V) x₀ ∘ (fun l => (S l).proj) ∘ (extChartAt 𝓘(ℝ, F) z).symm) ζ,
        ((fun l => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ (S l)).2) ∘
          (extChartAt 𝓘(ℝ, F) z).symm) ζ) := by
    have hχ : ContinuousAt (extChartAt 𝓘(ℝ, F) z).symm (extChartAt 𝓘(ℝ, F) z z) :=
      continuousAt_extChartAt_symm z
    have hχz : (extChartAt 𝓘(ℝ, F) z).symm (extChartAt 𝓘(ℝ, F) z z) = z :=
      extChartAt_to_inv z
    have hb : ContinuousAt (fun ζ => (S ((extChartAt 𝓘(ℝ, F) z).symm ζ)).proj)
        (extChartAt 𝓘(ℝ, F) z z) :=
      ContinuousAt.comp (g := fun l => (S l).proj) (by rw [hχz]; exact hp.continuousAt) hχ
    have hmem : ∀ᶠ ζ in 𝓝 (extChartAt 𝓘(ℝ, F) z z),
        (S ((extChartAt 𝓘(ℝ, F) z).symm ζ)).proj ∈ (chartAt I.V x₀).source := by
      refine hb.preimage_mem_nhds ((chartAt I.V x₀).open_source.mem_nhds ?_)
      show (S ((extChartAt 𝓘(ℝ, F) z).symm (extChartAt 𝓘(ℝ, F) z z))).proj ∈ _
      rw [hχz, hx0]
      exact mem_chart_source I.V x₀
    filter_upwards [hmem] with ζ hζ
    exact extChartAt_tangent_zero x₀ _ hζ
  rw [hev.fderiv_eq, DifferentiableAt.fderiv_prod dp df]
  rfl

/-- The trivialization of the tangent bundle at `x₀` is the identity on the fibre over `x₀`. -/
theorem trivializationAt_tangent_self (x₀ : I.X) (w : I.V) :
    (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
      (⟨x₀, w⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2 = w :=
  (tangentBundleCore 𝓘(ℝ, I.V) I.X).coordChange_self (achart I.V x₀) x₀
    (mem_chart_source I.V x₀) w

variable (T : Tube I) (hT : T.Good)

include hT in
theorem tube_exp_contMDiffAt (x₀ : I.X) :
    ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ⟨x₀, 0⟩ :=
  hT.2.2.1.contMDiffAt (hT.1.mem_nhds (hT.2.2.2.2.2.1 x₀).1)

include hT in
/-- The derivative of the local addition along horizontal directions is the identity. -/
theorem mfderiv_tube_exp_left (x₀ : I.X) (α : I.V) :
    (mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ⟨x₀, 0⟩ ((α, 0) : I.V × I.V) : I.V)
      = α := by
  have hZ : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun x : I.X => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) x₀ :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, I.V) : I.X → Type _)).contMDiffAt
  have hc := mfderiv_comp (I := 𝓘(ℝ, I.V)) (I' := 𝓘(ℝ, I.V).tangent) (I'' := 𝓘(ℝ, I.V)) x₀
    (g := fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2)
    (f := fun x : I.X => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
    ((tube_exp_contMDiffAt T hT x₀).mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
  have hid : (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ∘
      (fun x : I.X => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) = id :=
    funext fun x => (hT.2.2.2.2.2.1 x).2.1
  rw [hid, mfderiv_id] at hc
  have hS := mfderiv_tangent_valued (I := I)
    (fun x : I.X => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) x₀ x₀ rfl hZ α
  have h1 : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V)
      (fun l : I.X => (⟨l, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X).proj) x₀ α : I.V) = α := by
    have : (fun l : I.X => (⟨l, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X).proj) = id := rfl
    rw [this, mfderiv_id]
    rfl
  have h2 : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun l : I.X =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
        (⟨l, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) x₀ α : I.V) = 0 := by
    have : (fun l : I.X => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
        (⟨l, 0⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) =ᶠ[𝓝 x₀] fun _ => (0 : I.V) := by
      filter_upwards [(chartAt I.V x₀).open_source.mem_nhds (mem_chart_source I.V x₀)] with l hl
      exact ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).linear ℝ
        (show l ∈ (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).baseSet from hl)).map_zero
    rw [this.mfderiv_eq, mfderiv_const]
    rfl
  rw [h1, h2] at hS
  have := congrArg (fun A => (A α : I.V)) hc
  exact (congrArg (fun p : I.V × I.V => (mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
    (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ⟨x₀, 0⟩ p : I.V)) hS).symm.trans
    this.symm

include hT in
/-- The derivative of the local addition along fibre directions is the identity. -/
theorem mfderiv_tube_exp_right (x₀ : I.X) (w : I.V) :
    (mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ⟨x₀, 0⟩ ((0, w) : I.V × I.V) : I.V)
      = w := by
  have htriv : (fun u : I.V => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
      (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) = id :=
    funext fun u => trivializationAt_tangent_self x₀ u
  have hι : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun u : I.V => (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) 0 := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    show ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (fun u : I.V =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
        (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) 0
    rw [htriv]
    exact contMDiffAt_id
  have hc := mfderiv_comp (I := 𝓘(ℝ, I.V)) (I' := 𝓘(ℝ, I.V).tangent) (I'' := 𝓘(ℝ, I.V)) (0 : I.V)
    (g := fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2)
    (f := fun u : I.V => (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
    ((tube_exp_contMDiffAt T hT x₀).mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  have hS := mfderiv_tangent_valued (I := I)
    (fun u : I.V => (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) (0 : I.V) x₀ rfl hι w
  have h1 : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V)
      (fun u : I.V => (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X).proj) 0 w : I.V) = 0 := by
    have : (fun u : I.V => (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X).proj) = fun _ => x₀ := rfl
    rw [this, mfderiv_const]
    rfl
  have h2 : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun u : I.V =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
        (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) 0 w : I.V) = w := by
    rw [htriv, mfderiv_id]
    rfl
  rw [h1, h2] at hS
  have he : (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ∘
      (fun u : I.V => (⟨x₀, u⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) = T.exp x₀ := rfl
  rw [he] at hc
  have := congrArg (fun A => (A w : I.V)) hc
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at this
  rw [hS, (hT.2.2.2.2.2.1 x₀).2.2.1 w] at this
  exact this.symm

include hT in
omit hT in
/-- The derivative of the local addition does not depend on how its base point is written. -/
theorem mfderiv_tube_exp_congr {p q : TangentBundle 𝓘(ℝ, I.V) I.X} (h : p = q) (u : I.V × I.V) :
    (mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) p u : I.V) =
    (mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) q u : I.V) := by
  subst h
  rfl

include hT in
/-- At a zero of the fibre field `h`, the derivative of `exp_b (s h)` is `db + s dh`, where `dh`
is read in the trivialization at `b z`. -/
theorem mfderiv_tube_exp_smul {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] (b : M → I.X) (h : M → I.V) (z : M) (hh : h z = 0)
    (hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun l => (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z) (s : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => T.exp (b l) (s • h l)) z ∧
      ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => T.exp (b l) (s • h l)) z v : I.V) =
        (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) b z v) +
          s • (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l =>
            (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
              (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) z v) := by
  have h1 := (Bundle.contMDiffAt_totalSpace
    (fun l => (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z).mp hsm
  have hb : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ b z := h1.1
  have hH : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun l =>
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
        (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) z := h1.2
  have hev : (fun l => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
        (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) =ᶠ[𝓝 z]
      s • fun l => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)
        (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2 := by
    have : ∀ᶠ l in 𝓝 z, b l ∈ (chartAt I.V (b z)).source :=
      hb.continuousAt.preimage_mem_nhds
        ((chartAt I.V (b z)).open_source.mem_nhds (mem_chart_source I.V (b z)))
    filter_upwards [this] with l hl
    exact ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)).linear ℝ
      (show b l ∈ (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (b z)).baseSet from hl)).map_smul
        s (h l)
  have hS : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun l => (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨hb, ((contMDiffAt_const (c := s)).smul hH).congr_of_eventuallyEq hev⟩
  have hSz : (⟨b z, s • h z⟩ : TangentBundle 𝓘(ℝ, I.V) I.X) = ⟨b z, 0⟩ := by
    rw [hh, smul_zero]
  have hexp : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2)
      ((fun l => (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z) := by
    show ContMDiffAt _ _ _ _ (⟨b z, s • h z⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)
    rw [hSz]
    exact tube_exp_contMDiffAt T hT (b z)
  have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun l => T.exp (b l) (s • h l)) z :=
    hexp.comp z hS
  refine ⟨hm.mdifferentiableAt (by simp), fun v => ?_⟩
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, I.V).tangent) (I'' := 𝓘(ℝ, I.V)) z
    (g := fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2)
    (f := fun l : M => (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
    (hexp.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))
  have hc' := congrArg (fun A => (A v : I.V)) hc
  have hD := mfderiv_tangent_valued (I := I)
    (fun l : M => (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z (b z) hSz hS v
  have h3 : (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l =>
        (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V))
          (b z) (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) z v) =
      s • (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l =>
        (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V))
          (b z) (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) z v) := by
    rw [hev.mfderiv_eq, const_smul_mfderiv (hH.mdifferentiableAt (by simp)) s]
    rfl
  have hD' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent
        (fun l : M => (⟨b l, s • h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) z v : I.V × I.V) =
      ((show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) b z v), 0) +
        (0, s • (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l =>
          (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V))
            (b z) (⟨b l, h l⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)).2) z v)) := by
    refine hD.trans (Prod.ext ?_ ?_)
    · exact (add_zero (M := I.V) _).symm
    · exact h3.trans (zero_add (M := I.V) _).symm
  refine hc'.trans ((mfderiv_tube_exp_congr T hSz _).trans ?_)
  refine (congrArg (fun p : I.V × I.V => (mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
    (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ⟨b z, 0⟩ p : I.V)) hD').trans ?_
  refine ((mfderiv 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
    (fun t : TangentBundle 𝓘(ℝ, I.V) I.X => T.exp t.1 t.2) ⟨b z, 0⟩).map_add _ _).trans ?_
  exact congrArg₂ (fun a c : I.V => a + c) (mfderiv_tube_exp_left T hT (b z) _)
    (mfderiv_tube_exp_right T hT (b z) _)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends
end
