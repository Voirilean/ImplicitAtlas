import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.FibreSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Charts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

/-!
# The perturbed equation in a fibre coordinate and a target chart

For a local fibre trivialization, trivializations at the marked points and a target chart, the
perturbed Cauchy–Riemann equation of a map on a nearby fibre reads
`∂_y H = J(H) ∂_x H + N(π, ζ, H)` with `N` smooth in the parameters `π` (base point, marked
points, perturbation coefficients), the fibre coordinate `ζ` and the value.
-/

noncomputable section

open Set Filter Metric Bundle
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance pdeTotal (g k : ℕ) (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := Q.geom.total

local instance pdeBase (g k : ℕ) (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, BaseModel g k) ∞ Q.B := Q.geom.base

variable {g k : ℕ} {Q : CurvePatch g k} {b₀ : Q.B} {p : Q.T}
  {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
  {M : ClosedSymplectic V X} {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parameters of the perturbation: base coordinates, fibre coordinates of the marked points and
coefficients of the perturbation parameter. -/
abbrev PertParam (g k r d : ℕ) := BaseModel g k × (Fin r → ℂ) × (Fin d → ℝ)

/-- The open set on which the chart form of the perturbation is defined. -/
def pertDom (triv : LocalFibreTriv Q b₀ p) {pp : Fin r → Q.T}
    (T : ∀ a, LocalFibreTriv Q b₀ (pp a)) (φ : PartialHomeomorph X V) (d : ℕ) :
    Set (PertParam g k r d × ℂ × V) :=
  {n | (n.1.1 ∈ trivBaseDom triv ∧ n.2.1 ∈ ball (0 : ℂ) triv.R ∧ n.2.2 ∈ φ.target) ∧
    ∀ a, n.1.1 ∈ trivBaseDom (T a) ∧ n.1.2.1 a ∈ ball (0 : ℂ) (T a).R}

theorem isOpen_pertDom (triv : LocalFibreTriv Q b₀ p) {pp : Fin r → Q.T}
    (T : ∀ a, LocalFibreTriv Q b₀ (pp a)) (φ : PartialHomeomorph X V) (d : ℕ) :
    IsOpen (pertDom triv T φ d) := by
  have hβ : Continuous fun n : PertParam g k r d × ℂ × V => n.1.1 :=
    continuous_fst.comp continuous_fst
  have hz : ∀ a, Continuous fun n : PertParam g k r d × ℂ × V => n.1.2.1 a := fun a =>
    (continuous_apply a).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have h1 : IsOpen {n : PertParam g k r d × ℂ × V |
      n.1.1 ∈ trivBaseDom triv ∧ n.2.1 ∈ ball (0 : ℂ) triv.R ∧ n.2.2 ∈ φ.target} :=
    ((isOpen_trivBaseDom triv).preimage hβ).inter
      ((isOpen_ball.preimage (continuous_fst.comp continuous_snd)).inter
        (φ.open_target.preimage (continuous_snd.comp continuous_snd)))
  have h2 : IsOpen {n : PertParam g k r d × ℂ × V |
      ∀ a, n.1.1 ∈ trivBaseDom (T a) ∧ n.1.2.1 a ∈ ball (0 : ℂ) (T a).R} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun a =>
      ((isOpen_trivBaseDom (T a)).preimage hβ).inter (isOpen_ball.preimage (hz a))
  exact h1.inter h2

/-- The chart form of `J` applied to the chart form of a tangent vector. -/
theorem chartJ_mfderiv (J : TameJ M) (φ : PartialHomeomorph X V)
    (hφ : letI := J.ac.manifold; φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {x : X} (hx : x ∈ φ.source) (w : V) :
    chartJ J φ (φ x) (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ x w) =
      (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ x (J.ac.endo x w)) := by
  letI := J.ac.manifold
  have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ x :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mdifferentiableAt
      (φ.open_source.mem_nhds hx)
  have hmds : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mdifferentiableAt
      (φ.open_target.mem_nhds (φ.map_source hx))
  have hid : (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ x)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ x w)) = w := by
    have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (φ.open_source.mem_nhds hx) (fun y hy => φ.left_inv hy)
    have h := (mfderiv_comp x hmds hmd).symm.trans (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h w
  change (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (φ.symm (φ x))
    (J.ac.endo (φ.symm (φ x)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ x)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ x w)))) = _
  refine (congrArg (fun t : V => (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (φ.symm (φ x))
    (J.ac.endo (φ.symm (φ x)) t))) hid).trans ?_
  have hy : φ.symm (φ x) = x := φ.left_inv hx
  revert hy
  generalize φ.symm (φ x) = y
  rintro rfl
  rfl

/-- A vertical form only depends on the underlying points and vector. -/
private theorem value_congr (J : TameJ M) (lam : AN.NodalPerturbation Q.geom J.ac r E) (e : E)
    {t t' : Fin r → Q.T} {c c' : Q.T} (ht : t = t') (hc : c = c')
    (h : Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) t c)
    (h' : Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) t' c') (x : X)
    (v : Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) c)
    (v' : Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) c')
    (hv : (show TotalModel g k from v.val) = (show TotalModel g k from v'.val)) :
    (show V from lam.value e ⟨(t, c), h⟩ x v) = (show V from lam.value e ⟨(t', c'), h'⟩ x v') := by
  subst ht hc
  have : v = v' := Subtype.ext hv
  subst this
  rfl

/-- Linearity of the perturbation in its parameter, evaluated on one vertical vector. -/
private theorem value_sum (J : TameJ M) (lam : AN.NodalPerturbation Q.geom J.ac r E) {n : ℕ}
    (bas : Fin n → E) (c : Fin n → ℝ) (e : E) (he : e = ∑ i, c i • bas i)
    (P : {q : (Fin r → Q.T) × Q.T // Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k)
      𝓘(ℝ, TotalModel g k) q.1 q.2}) (x : X)
    (v : Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) P.val.2) :
    (show V from lam.value e P x v) = ∑ i, c i • (show V from lam.value (bas i) P x v) := by
  let ev : E →ₗ[ℝ] V :=
    { toFun := fun a => (show V from lam.value a P x v)
      map_add' := fun a a' => by simp only [map_add]; rfl
      map_smul' := fun t a => by simp only [_root_.map_smul]; rfl }
  show ev e = ∑ i, c i • ev (bas i)
  conv_lhs => rw [he]
  rw [map_sum]
  simp only [_root_.map_smul]

set_option maxHeartbeats 1600000 in
/-- The perturbed equation of a map on a nearby fibre, read in the fibre coordinate of a local
trivialization and a target chart. -/
theorem exists_chart_equation (hQ : CurvePatchHolomorphic Q) (J : TameJ M)
    (lam : AN.NodalPerturbation Q.geom J.ac r E) (triv : LocalFibreTriv Q b₀ p)
    {pp : Fin r → Q.T} (T : ∀ a, LocalFibreTriv Q b₀ (pp a)) (φ : PartialHomeomorph X V)
    (hφ : letI := J.ac.manifold; φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X) :
    ∃ (N : PertParam g k r (Module.finrank ℝ E) × ℂ × V → V)
      (cf : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)),
      ContDiffOn ℝ ∞ N (pertDom triv T φ (Module.finrank ℝ E)) ∧
      ∀ (b : Q.B) (hbU : b ∈ triv.U_B)
        (_ : b ∈ (extChartAt 𝓘(ℝ, BaseModel g k) b₀).source)
        (u : Q.F.fibre b → X) (_ : (Q.geom.norm b).IsSmooth 𝓘(ℝ, V) u)
        (ts : Fin r → Q.F.fibre b) (_ : ∀ a, b ∈ (T a).U_B ∧ (ts a).val ∈ (T a).W_T) (e : E)
        (_ : ∀ (ht : ∀ a, (ts a).val ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)
              ∧ Q.F.proj (ts a).val = b)
            (z : (Q.geom.norm b).surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z),
            AN.gwResidual ((Q.geom.norm b).surface.j z)
              (⇑(J.ac.endo (u ((Q.geom.norm b).ν z))))
              (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => u ((Q.geom.norm b).ν q)) z))
              (fun w => lam.pullback e b (fun a => (ts a).val) ht z (u ((Q.geom.norm b).ν z)) w)
              v = 0)
        (H : ℂ → V) (R₁ : ℝ) (_ : R₁ ≤ triv.R)
        (_ : ∀ ζ ∈ ball (0 : ℂ) R₁, ∀ w : Q.F.fibre b, w.val = triv.Φ (b, ζ) →
          u w ∈ φ.source ∧ H ζ = φ (u w)),
        ContDiffOn ℝ ∞ H (ball (0 : ℂ) R₁) ∧
        ∀ ζ ∈ ball (0 : ℂ) R₁, fderiv ℝ H ζ Complex.I =
          chartJ J φ (H ζ) (fderiv ℝ H ζ 1) +
            N ((extChartAt 𝓘(ℝ, BaseModel g k) b₀ b, fun a => (T a).coord (ts a).val, cf e),
              ζ, H ζ) := by
  letI := J.ac.manifold
  haveI : FiniteDimensional ℝ V := J.ac.finite
  haveI : FiniteDimensional ℝ E := lam.finite
  let bas := Module.finBasis ℝ E
  have hsm : ∀ i, ∃ gg : (Fin r → Q.T) × TangentBundle 𝓘(ℝ, TotalModel g k) Q.T × X →
        TangentBundle 𝓘(ℝ, V) X,
      ContMDiffOn ((ModelWithCorners.pi (fun _ : Fin r => 𝓘(ℝ, TotalModel g k))).prod
          ((𝓘(ℝ, TotalModel g k)).tangent.prod 𝓘(ℝ, V))) (𝓘(ℝ, V)).tangent ∞ gg
        {q | Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) q.1 q.2.1.proj ∧
          q.2.1.snd ∈ Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) q.2.1.proj} ∧
      ∀ t c (h : Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) t c) x
        (v : Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) c),
        gg (t, ⟨c, v.val⟩, x) = ⟨x, lam.value (bas i) ⟨(t, c), h⟩ x v⟩ := fun i =>
    lam.smooth (bas i)
  choose gg hgg hgv using hsm
  let m : PertParam g k r (Module.finrank ℝ E) × ℂ × V →
      (Fin r → Q.T) × TangentBundle 𝓘(ℝ, TotalModel g k) Q.T × X :=
    fun n => (fun a => trivMap (T a) (n.1.1, n.1.2.1 a), trivLift triv (n.1.1, n.2.1),
      φ.symm n.2.2)
  let U := pertDom triv T φ (Module.finrank ℝ E)
  have hU : IsOpen U := isOpen_pertDom triv T φ _
  -- the points produced by the trivializations lie in the fibre product
  have hfp : ∀ (β : BaseModel g k) (z : Fin r → ℂ) (ζ : ℂ), β ∈ trivBaseDom triv →
      ζ ∈ ball (0 : ℂ) triv.R →
      (∀ a, β ∈ trivBaseDom (T a) ∧ z a ∈ ball (0 : ℂ) (T a).R) →
      Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)
        (fun a => trivMap (T a) (β, z a)) (trivLift triv (β, ζ)).proj := by
    intro β z ζ hβ hζ hz
    refine ⟨triv.W_T_smooth (triv.Φ_mem _ hβ.2 ζ hζ), fun a =>
      ⟨(T a).W_T_smooth ((T a).Φ_mem _ (hz a).1.2 _ (hz a).2), ?_⟩⟩
    exact ((T a).Φ_proj _ (hz a).1.2 _ (hz a).2).trans (triv.Φ_proj _ hβ.2 ζ hζ).symm
  have hmS : MapsTo m U
      {q | Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) q.1 q.2.1.proj ∧
        q.2.1.snd ∈ Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) q.2.1.proj} := by
    intro n hn
    exact ⟨hfp _ _ _ hn.1.1 hn.1.2.1 hn.2, trivLift_vertical triv ⟨hn.1.1, hn.1.2.1⟩⟩
  have hβs : ContDiff ℝ ∞ (fun n : PertParam g k r (Module.finrank ℝ E) × ℂ × V => n.1.1) :=
    contDiff_fst.fst
  have hζs : ContDiff ℝ ∞ (fun n : PertParam g k r (Module.finrank ℝ E) × ℂ × V => n.2.1) :=
    contDiff_snd.fst
  have hys : ContDiff ℝ ∞ (fun n : PertParam g k r (Module.finrank ℝ E) × ℂ × V => n.2.2) :=
    contDiff_snd.snd
  have hzs : ∀ a, ContDiff ℝ ∞
      (fun n : PertParam g k r (Module.finrank ℝ E) × ℂ × V => n.1.2.1 a) := fun a =>
    (contDiff_apply ℝ ℂ a).comp contDiff_fst.snd.fst
  have hcs : ∀ i, ContDiff ℝ ∞
      (fun n : PertParam g k r (Module.finrank ℝ E) × ℂ × V => n.1.2.2 i) := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst.snd.snd
  have hm : ContMDiffOn 𝓘(ℝ, PertParam g k r (Module.finrank ℝ E) × ℂ × V)
      ((ModelWithCorners.pi (fun _ : Fin r => 𝓘(ℝ, TotalModel g k))).prod
          ((𝓘(ℝ, TotalModel g k)).tangent.prod 𝓘(ℝ, V))) ∞ m U := by
    have h1 : ContMDiffOn 𝓘(ℝ, PertParam g k r (Module.finrank ℝ E) × ℂ × V)
        (ModelWithCorners.pi (fun _ : Fin r => 𝓘(ℝ, TotalModel g k))) ∞
        (fun n a => trivMap (T a) (n.1.1, n.1.2.1 a)) U := by
      intro n hn
      refine (contMDiffAt_pi_self (f := fun (n' : PertParam g k r (Module.finrank ℝ E) × ℂ × V) a =>
        trivMap (T a) (n'.1.1, n'.1.2.1 a)) (fun a => ?_)).contMDiffWithinAt
      have h := (contMDiffOn_trivMap (T a)).comp
        ((hβs.prod (hzs a)).contMDiff.contMDiffOn (s := U))
        (fun n' hn' => ⟨(hn'.2 a).1, (hn'.2 a).2⟩)
      exact h.contMDiffAt (hU.mem_nhds hn)
    have h2 : ContMDiffOn 𝓘(ℝ, PertParam g k r (Module.finrank ℝ E) × ℂ × V)
        (𝓘(ℝ, TotalModel g k)).tangent ∞ (fun n => trivLift triv (n.1.1, n.2.1)) U :=
      (contMDiffOn_trivLift triv).comp ((hβs.prod hζs).contMDiff.contMDiffOn (s := U))
        (fun n hn => ⟨hn.1.1, hn.1.2.1⟩)
    have h3 : ContMDiffOn 𝓘(ℝ, PertParam g k r (Module.finrank ℝ E) × ℂ × V) 𝓘(ℝ, V) ∞
        (fun n => φ.symm n.2.2) U :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp (hys.contMDiff.contMDiffOn (s := U))
        (fun n hn => hn.1.2.2)
    exact h1.prod_mk (h2.prod_mk h3)
  have hproj : ∀ i, ∀ n ∈ U, (gg i (m n)).proj = φ.symm n.2.2 := by
    intro i n hn
    exact congrArg Bundle.TotalSpace.proj (hgv i _ _ (hmS hn).1 (φ.symm n.2.2)
      ⟨(trivLift triv (n.1.1, n.2.1)).snd, (hmS hn).2⟩)
  let G : Fin (Module.finrank ℝ E) → PertParam g k r (Module.finrank ℝ E) × ℂ × V → V :=
    fun i n => (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (gg i (m n)).proj (gg i (m n)).snd)
  have hG : ∀ i, ContDiffOn ℝ ∞ (G i) U := fun i =>
    contDiffOn_chartVec (c := φ) hφ (F := fun n => gg i (m n)) hU
      ((hgg i).comp hm hmS) (fun n hn => by
        show (gg i (m n)).proj ∈ φ.source
        rw [hproj i n hn]; exact φ.map_target hn.1.2.2)
  let N : PertParam g k r (Module.finrank ℝ E) × ℂ × V → V := fun n =>
    (2 : ℝ) • chartJ J φ n.2.2 (∑ i, n.1.2.2 i • G i n)
  have hN : ContDiffOn ℝ ∞ N U := by
    have h1 : ContDiffOn ℝ ∞ (fun n => chartJ J φ n.2.2) U :=
      (chartJ_contDiffOn J φ hφ).comp (hys.contDiffOn (s := U)) (fun n hn => hn.1.2.2)
    have h2 : ContDiffOn ℝ ∞ (fun n => ∑ i, n.1.2.2 i • G i n) U :=
      ContDiffOn.sum fun i _ => (hcs i).contDiffOn.smul (hG i)
    exact (h1.clm_apply h2).const_smul (2 : ℝ)
  let cf : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := bas.equivFun.toContinuousLinearEquiv
  refine ⟨N, cf, hN, ?_⟩
  intro b hbU hbs u hu ts hts e heq H R₁ hR₁ hH
  obtain ⟨ψ, hψ_val, hψ_hol, _⟩ := triv.lift_norm_hol hQ hbU
  let Nb := Q.geom.norm b
  have hsub : ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) triv.R := ball_subset_ball hR₁
  have hνψ : ∀ ζ ∈ ball (0 : ℂ) triv.R, (Nb.ν (ψ ζ)).val = triv.Φ (b, ζ) := hψ_val
  have hHv : ∀ ζ ∈ ball (0 : ℂ) R₁, u (Nb.ν (ψ ζ)) ∈ φ.source ∧ H ζ = φ (u (Nb.ν (ψ ζ))) :=
    fun ζ hζ => hH ζ hζ _ (hνψ ζ (hsub hζ))
  have hψ_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (ball 0 triv.R) :=
    contMDiffOn_real_of_hol isOpen_ball hψ_hol
  have hφs : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ φ.source := contMDiffOn_of_mem_maximalAtlas hφ
  have hHeq : EqOn H (fun ζ => φ (u (Nb.ν (ψ ζ)))) (ball 0 R₁) := fun ζ hζ => (hHv ζ hζ).2
  have hHsm : ContDiffOn ℝ ∞ H (ball 0 R₁) := by
    have h : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun ζ => φ (u (Nb.ν (ψ ζ)))) (ball 0 R₁) :=
      hφs.comp (hu.comp_contMDiffOn (hψ_real.mono hsub)) (fun ζ hζ => (hHv ζ hζ).1)
    exact (contMDiffOn_iff_contDiffOn.mp h).congr hHeq
  refine ⟨hHsm, fun ζ hζ => ?_⟩
  have hζR : ζ ∈ ball (0 : ℂ) triv.R := hsub hζ
  have hmd_ψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ζ :=
    (hψ_real.contMDiffAt (isOpen_ball.mem_nhds hζR)).mdifferentiableAt (by exact_mod_cast le_top)
  have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ Nb.ν) (ψ ζ) :=
    (hu (ψ ζ)).mdifferentiableAt (by exact_mod_cast le_top)
  have hmd_φ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ (u (Nb.ν (ψ ζ))) :=
    (hφs.contMDiffAt (φ.open_source.mem_nhds (hHv ζ hζ).1)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hfderiv : fderiv ℝ H ζ =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (u (Nb.ν (ψ ζ)))).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ Nb.ν) (ψ ζ)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ζ)) := by
    have hev : H =ᶠ[𝓝 ζ] fun ζ => φ (u (Nb.ν (ψ ζ))) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) hHeq
    rw [hev.fderiv_eq, ← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (φ ∘ (u ∘ Nb.ν) ∘ ψ) ζ = _
    rw [mfderiv_comp ζ hmd_φ (hmd_u.comp ζ hmd_ψ), mfderiv_comp ζ hmd_u hmd_ψ]
    rfl
  let w1 : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ζ (1 : ℂ)
  let wI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ζ Complex.I
  have hj : wI = Complex.I * w1 := by
    have h := mfderiv_hol_mul_I (hψ_hol.contMDiffAt (isOpen_ball.mem_nhds hζR)) (1 : ℂ)
    rw [mul_one] at h
    exact h
  let x : X := u (Nb.ν (ψ ζ))
  let Jx : V →L[ℝ] V := J.ac.endo x
  let du : ℂ →L[ℝ] V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ Nb.ν) (ψ ζ)
  let dφ : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ x
  -- the data of the marked points
  have ht : ∀ a, (ts a).val ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)
      ∧ Q.F.proj (ts a).val = b := fun a => ⟨(T a).W_T_smooth (hts a).2, (ts a).property⟩
  let β := extChartAt 𝓘(ℝ, BaseModel g k) b₀ b
  let z : Fin r → ℂ := fun a => (T a).coord (ts a).val
  have hββ : (extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm β = b :=
    (extChartAt 𝓘(ℝ, BaseModel g k) b₀).left_inv hbs
  have hβdom : ∀ (W : Set Q.B), b ∈ W →
      β ∈ (extChartAt 𝓘(ℝ, BaseModel g k) b₀).target ∩
        (extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm ⁻¹' W := fun W hW =>
    ⟨(extChartAt 𝓘(ℝ, BaseModel g k) b₀).map_source hbs, by
      show (extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm β ∈ W
      rw [hββ]; exact hW⟩
  have hβt : β ∈ trivBaseDom triv := hβdom _ hbU
  have hβT : ∀ a, β ∈ trivBaseDom (T a) ∧ z a ∈ ball (0 : ℂ) (T a).R := fun a =>
    ⟨hβdom _ (hts a).1, (T a).W_T_coord _ (hts a).2⟩
  have htriv : ∀ ζ', trivMap triv (β, ζ') = triv.Φ (b, ζ') := fun ζ' => by
    show triv.Φ ((extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm β, ζ') = _
    rw [hββ]
  have htT : (fun a => trivMap (T a) (β, z a)) = fun a => (ts a).val := by
    funext a
    show (T a).Φ ((extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm β, z a) = _
    rw [hββ]
    have h := (T a).Φ_coord _ (hts a).2
    rwa [(ht a).2] at h
  have hc0 : trivMap triv (β, ζ) = (Nb.ν (ψ ζ)).val := by rw [htriv, hνψ ζ hζR]
  have hcs' : (Nb.ν (ψ ζ)).val ∈
      Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) := by
    rw [hνψ ζ hζR]; exact triv.W_T_smooth (triv.Φ_mem b hbU ζ hζR)
  have hIFP : Q.F.InFibreProduct 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)
      (fun a => (ts a).val) (Nb.ν (ψ ζ)).val :=
    ⟨hcs', fun a => ⟨(ht a).1, (ht a).2.trans (Nb.ν (ψ ζ)).property.symm⟩⟩
  have hdν : (show TotalModel g k from (Nb.dν (ψ ζ) w1).val) =
      (show TotalModel g k from (trivLift triv (β, ζ)).snd) := by
    have hmd_ν : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun q => (Nb.ν q).val) (ψ ζ) :=
      (Nb.smooth (ψ ζ)).mdifferentiableAt (by exact_mod_cast le_top)
    have hev : ((fun q => (Nb.ν q).val) ∘ ψ) =ᶠ[𝓝 ζ] fun ζ' => trivMap triv (β, ζ') := by
      filter_upwards [isOpen_ball.mem_nhds hζR] with ζ' hζ'
      show (Nb.ν (ψ ζ')).val = trivMap triv (β, ζ')
      rw [htriv, hνψ ζ' hζ']
    have h := (mfderiv_comp ζ hmd_ν hmd_ψ).symm.trans
      (hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, TotalModel g k)))
    exact DFunLike.congr_fun h (1 : ℂ)
  let Lw : V := lam.pullback e b (fun a => (ts a).val) ht (ψ ζ) x w1
  have hLw : Lw = (show V from lam.value e
      ⟨(fun a => trivMap (T a) (β, z a), (trivLift triv (β, ζ)).proj),
        hfp β z ζ hβt hζR hβT⟩ x
      ⟨(trivLift triv (β, ζ)).snd, trivLift_vertical triv ⟨hβt, hζR⟩⟩) := by
    have h : Lw = (show V from lam.value e ⟨(fun a => (ts a).val, (Nb.ν (ψ ζ)).val), hIFP⟩ x
        (Nb.dν (ψ ζ) w1)) := by
      show (show V from lam.pullback e b (fun a => (ts a).val) ht (ψ ζ) x w1) = _
      unfold AN.NodalPerturbation.pullback
      rw [dif_pos hcs']
    rw [h]
    exact value_congr J lam e htT.symm hc0.symm _ _ x _ _ hdν
  have hres : (1 / 2 : ℝ) • (du w1 + Jx (du (Complex.I * w1))) + Lw = 0 :=
    heq ht (ψ ζ) w1
  rw [← hj] at hres
  have h1 : du w1 + Jx (du wI) = -((2 : ℝ) • Lw) := by
    have h2 := congrArg (fun y : V => (2 : ℝ) • y) (eq_neg_of_add_eq_zero_left hres)
    simp only [smul_smul] at h2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, smul_neg] at h2
    exact h2
  have h3 : du wI = Jx (du w1) + (2 : ℝ) • Jx Lw := by
    have h4 := congrArg Jx h1
    rw [map_add, show Jx (Jx (du wI)) = -(du wI) from J.ac.sq x (du wI), map_neg, map_smul] at h4
    have h5 : du wI = Jx (du w1) - (Jx (du w1) + -(du wI)) := by abel
    rw [h5, h4]; abel
  have hfI : fderiv ℝ H ζ Complex.I = dφ (du wI) :=
    congrArg (fun L : ℂ →L[ℝ] V => L Complex.I) hfderiv
  have hf1 : fderiv ℝ H ζ 1 = dφ (du w1) :=
    congrArg (fun L : ℂ →L[ℝ] V => L 1) hfderiv
  have hHx : H ζ = φ x := (hHv ζ hζ).2
  have hxs : x ∈ φ.source := (hHv ζ hζ).1
  have hNv : N ((β, z, cf e), ζ, H ζ) = (2 : ℝ) • dφ (Jx Lw) := by
    have hsum : (∑ i, cf e i • G i ((β, z, cf e), ζ, H ζ)) = dφ Lw := by
      have hxx : φ.symm (H ζ) = x := by rw [hHx]; exact φ.left_inv hxs
      have hGi : ∀ i, G i ((β, z, cf e), ζ, H ζ) = dφ (show V from lam.value (bas i)
          ⟨(fun a => trivMap (T a) (β, z a), (trivLift triv (β, ζ)).proj),
            hfp β z ζ hβt hζR hβT⟩ x
          ⟨(trivLift triv (β, ζ)).snd, trivLift_vertical triv ⟨hβt, hζR⟩⟩) := by
        intro i
        have hg : gg i (m ((β, z, cf e), ζ, H ζ)) = ⟨x, lam.value (bas i)
            ⟨(fun a => trivMap (T a) (β, z a), (trivLift triv (β, ζ)).proj),
              hfp β z ζ hβt hζR hβT⟩ x
            ⟨(trivLift triv (β, ζ)).snd, trivLift_vertical triv ⟨hβt, hζR⟩⟩⟩ := by
          have h := hgv i _ _ (hfp β z ζ hβt hζR hβT) x
            ⟨(trivLift triv (β, ζ)).snd, trivLift_vertical triv ⟨hβt, hζR⟩⟩
          rw [← h]
          show gg i (_, _, φ.symm (H ζ)) = _
          rw [hxx]
        show (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (gg i (m ((β, z, cf e), ζ, H ζ))).proj
          (gg i (m ((β, z, cf e), ζ, H ζ))).snd) = _
        rw [hg]
        rfl
      simp only [hGi]
      rw [hLw]
      rw [value_sum J lam bas (fun i => cf e i) e (bas.sum_equivFun e).symm, map_sum]
      simp only [_root_.map_smul]
    show (2 : ℝ) • chartJ J φ (H ζ) (∑ i, cf e i • G i ((β, z, cf e), ζ, H ζ)) = _
    rw [hsum, hHx]
    exact congrArg (fun y : V => (2 : ℝ) • y) (chartJ_mfderiv J φ hφ hxs Lw)
  have hJv : chartJ J φ (H ζ) (dφ (du w1)) = dφ (Jx (du w1)) := by
    rw [hHx]; exact chartJ_mfderiv J φ hφ hxs (du w1)
  show fderiv ℝ H ζ Complex.I = chartJ J φ (H ζ) (fderiv ℝ H ζ 1) + N ((β, z, cf e), ζ, H ζ)
  rw [hfI, hf1, hJv, hNv, h3, map_add, map_smul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
