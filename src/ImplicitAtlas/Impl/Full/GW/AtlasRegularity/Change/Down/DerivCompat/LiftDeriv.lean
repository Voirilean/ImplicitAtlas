import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.LocalZero
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.BumpSpan
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.LocalZeroData

/-!
# Matching lift curves in a smooth reference chart

Given two charts `f : Chart M` and `f₀ : Chart M₀` with `M.ξ u = M₀.ξ v`, and a reference chart
`b₁ : Chart M₁`, we construct `C¹` curves `γ, γ₀ : ℝ → M₁.U` with `γ 0 = γ₀ 0 = 0` and identical
velocity `w' : M₁.U` at `t = 0` such that `f.φ (t • u) i = b₁.φ (γ t) i` and
`f₀.φ (t • v) i = b₁.φ (γ₀ t) i` near `t = 0`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section LiftDeriv

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Linear isomorphism `ℝ × ℝ →L[ℝ] (Fin 2 → ℝ)`. -/
def pairToFin2 : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun s =>
    Fin.cases (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) s

lemma pairToFin2_surjective : Function.Surjective pairToFin2 := fun y =>
  ⟨(y 0, y 1), funext fun s => by fin_cases s <;> rfl⟩

lemma pairToFin2_injective : Function.Injective pairToFin2 := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

lemma pairToFin2_eq_zero_iff (q : ℝ × ℝ) : pairToFin2 q = 0 ↔ q = 0 :=
  ⟨fun h => pairToFin2_injective (h.trans (map_zero pairToFin2).symm),
   fun h => by rw [h, map_zero]⟩

/-- Any surjective continuous linear map `EL.PlaneCoord →L[ℝ] (Fin 2 → ℝ)` is injective. -/
lemma plane_surj_to_inj (A : EL.PlaneCoord →L[ℝ] (Fin 2 → ℝ))
    (hsurj : Function.Surjective A) : Function.Injective A := by
  have hfr : Module.finrank ℝ EL.PlaneCoord = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsurj

/-- Transversality to `D` implies surjectivity of the spatial derivative `fderiv ℝ (P ∘ ch ∘ a.u ∘ ν ∘ ψ.symm)`. -/
lemma fderiv_zero_surj_of_transverse {a : ThickenedMap J β α} (i : ι)
    {c : a.domain.curve.C} (hc : a.u c ∈ (α i).D.carrier)
    (ψ : PartialHomeomorph a.domain.curve.N EL.PlaneCoord)
    (hψ_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target)
    (hz_src : branchAt a.domain c ∈ ψ.source)
    {ch : PartialHomeomorph X V}
    (hch : letI := J.ac.manifold; ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hx_src : a.u c ∈ ch.source)
    (p : V →L[ℝ] ℝ × ℝ)
    (hnorm_surj : Function.Surjective (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u c))))
    (htan : (α i).D.tangent (a.u c) =
      LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u c))).toLinearMap) :
    Function.Surjective (fderiv ℝ
      (fun y : EL.PlaneCoord => pairToFin2 (p (ch (a.u (a.domain.curve.ν (ψ.symm y))))))
      (ψ (branchAt a.domain c))) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let z := branchAt a.domain c
  have hz : a.domain.curve.ν z = c := branchAt_spec a.domain c
  let y₀ := ψ z
  let P : V →L[ℝ] (Fin 2 → ℝ) := pairToFin2.comp p
  have hψi_md : MDifferentiableAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ψ.symm y₀ :=
    (hψ_inv.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hz_src))).mdifferentiableAt (by simp)
  have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ψ z :=
    (hψ_sm.contMDiffAt (ψ.open_source.mem_nhds hz_src)).mdifferentiableAt (by simp)
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z :=
    a.smooth.mdifferentiable (by simp) z
  have hch_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (a.domain.curve.ν z)) := by
    rw [hz]; exact (contMDiffAt_of_mem_maxAtlas hch hx_src).mdifferentiableAt (by simp)
  have hP_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, Fin 2 → ℝ) P (ch (a.u (a.domain.curve.ν z))) :=
    P.contDiff.contMDiff.mdifferentiable le_top _
  -- Surjectivity of mfderiv ψ.symm y₀
  have hψi_surj : Function.Surjective (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ψ.symm y₀) := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, EL.PlaneCoord)) (I'' := 𝓘(ℝ, ℂ)) z
      (g := (ψ.symm : EL.PlaneCoord → a.domain.curve.N))
      (f := (ψ : a.domain.curve.N → EL.PlaneCoord)) hψi_md hψ_md
    have heq : (ψ.symm : EL.PlaneCoord → a.domain.curve.N) ∘ (ψ : a.domain.curve.N → EL.PlaneCoord) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (ψ.open_source.mem_nhds hz_src) fun q hq => ψ.left_inv hq
    have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((ψ.symm : EL.PlaneCoord → a.domain.curve.N) ∘ (ψ : a.domain.curve.N → EL.PlaneCoord)) z =
        ContinuousLinearMap.id ℝ _ := by
      rw [heq.mfderiv_eq, mfderiv_id]
    rw [hid] at hcomp
    intro v
    refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ψ z v, ?_⟩
    have := congrArg (fun L => L v) hcomp.symm
    simpa using this
  -- Chain rule for fderiv
  have hchain : fderiv ℝ (fun y : EL.PlaneCoord => P (ch (a.u (a.domain.curve.ν (ψ.symm y))))) y₀ =
      (P.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (a.domain.curve.ν z)))).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z).comp
          (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ψ.symm y₀)) := by
    rw [← mfderiv_eq_fderiv]
    have hPch_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, Fin 2 → ℝ) (fun x : X => P (ch x)) (a.u (a.domain.curve.ν z)) :=
      MDifferentiableAt.comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, Fin 2 → ℝ))
        (a.u (a.domain.curve.ν z)) hP_md hch_md
    have hPchu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℝ) (fun q : a.domain.curve.N => P (ch (a.u (a.domain.curve.ν q)))) z :=
      MDifferentiableAt.comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, Fin 2 → ℝ))
        (g := fun x : X => P (ch x)) (f := a.u ∘ a.domain.curve.ν) z hPch_md hu_md
    have h1 := mfderiv_comp (I := 𝓘(ℝ, EL.PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, Fin 2 → ℝ)) y₀
      (g := fun q : a.domain.curve.N => P (ch (a.u (a.domain.curve.ν q)))) (f := (ψ.symm : EL.PlaneCoord → a.domain.curve.N))
      (by rw [ψ.left_inv hz_src]; exact hPchu_md) hψi_md
    rw [ψ.left_inv hz_src] at h1
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, Fin 2 → ℝ)) z
      (g := fun x : X => P (ch x)) (f := a.u ∘ a.domain.curve.ν) hPch_md hu_md
    have h3 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, Fin 2 → ℝ))
      (a.u (a.domain.curve.ν z)) (g := (P : V → Fin 2 → ℝ)) (f := (ch : X → V)) hP_md hch_md
    have hP_mf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin 2 → ℝ) (P : V → Fin 2 → ℝ) (ch (a.u (a.domain.curve.ν z))) = P := by
      rw [mfderiv_eq_fderiv, P.fderiv]
    rw [hP_mf] at h3
    change mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, Fin 2 → ℝ)
      ((fun q => P (ch (a.u (a.domain.curve.ν q)))) ∘ (ψ.symm : EL.PlaneCoord → a.domain.curve.N)) y₀ = _
    rw [h1, show (fun q => P (ch (a.u (a.domain.curve.ν q)))) = (fun x => P (ch x)) ∘ (a.u ∘ a.domain.curve.ν) from rfl,
      h2]
    dsimp only [Function.comp_apply]
    rw [show (fun x => P (ch x)) = (P : V → Fin 2 → ℝ) ∘ (ch : X → V) from rfl, h3]
    exact ContinuousLinearMap.comp_assoc _ _ _
  change Function.Surjective (fderiv ℝ (fun y : EL.PlaneCoord => P (ch (a.u (a.domain.curve.ν (ψ.symm y))))) y₀)
  rw [hchain]
  -- Surjectivity of P ∘ dch ∘ du
  have htrans := (normalDerivative_surjective_iff (α i).D a.domain a.u c).mp
    ((a.incident i).2.2.1 c hc).2
  have hsurj_comp : Function.Surjective
      ((P.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (a.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z)) := by
    have aux : ∀ (c' : a.domain.curve.C) (h : a.domain.curve.ν z = c')
        (hns : Function.Surjective (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u c'))))
        (ht : (α i).D.tangent (a.u c') =
          LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u c'))).toLinearMap)
        (htr : LinearMap.range
          ((congrArg (fun x => TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u x)) h ▸
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z).toLinearMap)) ⊔
          (α i).D.tangent (a.u c') = ⊤),
        Function.Surjective ((P.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (a.domain.curve.ν z)))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z)) := by
      rintro _ rfl hns ht htr w
      obtain ⟨q, rfl⟩ := pairToFin2_surjective w
      obtain ⟨v, hv⟩ := hns q
      have hv_top : v ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z).toLinearMap ⊔
          (α i).D.tangent (a.u (a.domain.curve.ν z)) := htr.symm ▸ Submodule.mem_top
      obtain ⟨_, ⟨t, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hv_top
      rw [ht] at hb
      refine ⟨t, ?_⟩
      change pairToFin2 (p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (a.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z t))) = pairToFin2 q
      congr 1
      have hb0 : (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (a.domain.curve.ν z)))) b = 0 := hb
      rw [map_add, hb0, add_zero] at hv
      exact hv
    exact aux c hz hnorm_surj htan htrans
  exact hsurj_comp.comp hψi_surj

/-- Pairwise disjoint open neighbourhoods of finitely many distinct points in a Hausdorff space. -/
lemma exists_disjoint_open_nhds {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {r : ℕ} (z : Fin r → Y) (hinj : Function.Injective z)
    (U : Fin r → Set Y) (hU_open : ∀ j, IsOpen (U j)) (hzU : ∀ j, z j ∈ U j) :
    ∃ W : Fin r → Set Y,
      (∀ j, IsOpen (W j)) ∧ (∀ j, z j ∈ W j) ∧ (∀ j, W j ⊆ U j) ∧
      Pairwise (fun j j' => Disjoint (W j) (W j')) := by
  classical
  have hsep : ∀ j j' : Fin r, j ≠ j' →
      ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ z j ∈ A ∧ z j' ∈ B ∧ Disjoint A B :=
    fun j j' hne => t2_separation (hinj.ne hne)
  let A : ∀ j j' : Fin r, j ≠ j' → Set Y := fun j j' h => (hsep j j' h).choose
  let B : ∀ j j' : Fin r, j ≠ j' → Set Y := fun j j' h => (hsep j j' h).choose_spec.choose
  have hspec : ∀ j j' (h : j ≠ j'),
      IsOpen (A j j' h) ∧ IsOpen (B j j' h) ∧ z j ∈ A j j' h ∧ z j' ∈ B j j' h ∧
      Disjoint (A j j' h) (B j j' h) :=
    fun j j' h => (hsep j j' h).choose_spec.choose_spec
  let W : Fin r → Set Y := fun j =>
    U j ∩ (⋂ j' : Fin r, ⋂ h : j ≠ j', A j j' h) ∩ (⋂ j' : Fin r, ⋂ h : j' ≠ j, B j' j h)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ((hU_open j).inter (isOpen_iInter_of_finite fun j' => isOpen_iInter_of_finite fun h => (hspec j j' h).1)).inter
      (isOpen_iInter_of_finite fun j' => isOpen_iInter_of_finite fun h => (hspec j' j h).2.1)
  · intro j
    refine ⟨⟨hzU j, ?_⟩, ?_⟩
    · simp only [mem_iInter]; intro j' h; exact (hspec j j' h).2.2.1
    · simp only [mem_iInter]; intro j' h; exact (hspec j' j h).2.2.2.1
  · intro j _ hx; exact hx.1.1
  · intro j j' hne
    refine (hspec j j' hne).2.2.2.2.mono ?_ ?_
    · intro x hx; exact (mem_iInter.mp (mem_iInter.mp hx.1.2 j') hne)
    · intro x hx; exact (mem_iInter.mp (mem_iInter.mp hx.2 j) hne)

/-- Under `movingIdentification`, any `r` distinct points in `u ⁻¹' D.carrier` exhaust it. -/
lemma preimage_eq_range_of_moving {a : ThickenedMap J β α} (i : ι)
    {u : a.domain.curve.C → X} {φ : a.domain.curve.C → (α i).C}
    (hm : movingIdentification (α i) a.domain u φ)
    (p : Fin (α i).r → a.domain.curve.C) (hp_inj : Function.Injective p)
    (hp_mem : ∀ j, u (p j) ∈ (α i).D.carrier) :
    u ⁻¹' (α i).D.carrier = Set.range p := by
  obtain ⟨_, _, m, iso, _, hcar⟩ := hm
  let q : Fin (α i).r → a.domain.curve.C :=
    fun k => iso.hom.symm ((α i).family.obj m |>.val.mark (Fin.natAdd n k))
  have hrange_q : u ⁻¹' (α i).D.carrier = Set.range q := by
    ext c
    simp only [mem_preimage, hcar c, mem_range, q]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk, iso.hom.symm_apply_apply]⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, iso.hom.apply_symm_apply _⟩
  have hσ_ex : ∀ j, ∃ k, q k = p j := fun j => by
    have : p j ∈ Set.range q := hrange_q ▸ hp_mem j
    exact this
  let σ : Fin (α i).r → Fin (α i).r := fun j => (hσ_ex j).choose
  have hσ_spec : ∀ j, q (σ j) = p j := fun j => (hσ_ex j).choose_spec
  have hσ_inj : Function.Injective σ := fun j₁ j₂ h =>
    hp_inj (by rw [← hσ_spec j₁, ← hσ_spec j₂, h])
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  rw [hrange_q]
  ext c
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ := hσ_surj k
    exact ⟨j, (hσ_spec j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, hσ_spec j⟩

/-- Continuity of the coordinate exponential map `q ↦ c.exp ((chartAt V x₀).symm q.1) (mfderiv ... q.2)`
at `(chartAt V x₀ x₀, 0)`. -/
lemma continuousAt_exp_tangent {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (x₀ : X) :
    ContinuousAt (fun q : V × V =>
      c.exp ((chartAt V x₀).symm q.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm q.1 q.2))
      (chartAt V x₀ x₀, 0) := by
  letI := J.ac.manifold
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  have hx : x₀ ∈ (chartAt V x₀).source := mem_chart_source V x₀
  have htx : chartAt V x₀ x₀ ∈ (chartAt V x₀).target := (chartAt V x₀).map_source hx
  let ι : V × V → TangentBundle 𝓘(ℝ, V) X := fun q =>
    e.toPartialHomeomorph.symm ((chartAt V x₀).symm q.1, q.2)
  have hι_cont : ContinuousAt ι (chartAt V x₀ x₀, 0) := by
    have hfst : ContinuousAt (fun q : V × V => (chartAt V x₀).symm q.1) (chartAt V x₀ x₀, 0) :=
      ContinuousAt.comp (g := (chartAt V x₀).symm) (f := Prod.fst)
        ((chartAt V x₀).symm.continuousOn.continuousAt ((chartAt V x₀).open_target.mem_nhds htx))
        continuousAt_fst
    have hmem : ((chartAt V x₀).symm (chartAt V x₀ x₀), (0 : V)) ∈ e.target := by
      rw [(chartAt V x₀).left_inv hx]; exact e.mem_target.2 hx
    exact ContinuousAt.comp (g := e.toPartialHomeomorph.symm)
      (f := fun q : V × V => ((chartAt V x₀).symm q.1, q.2))
      (e.toPartialHomeomorph.symm.continuousOn.continuousAt (e.open_target.mem_nhds hmem))
      (hfst.prod continuousAt_snd)
  have hι0 : ι (chartAt V x₀ x₀, 0) = ⟨x₀, 0⟩ := by
    dsimp only [ι]
    rw [triv_symm_eq_mfderiv x₀ (chartAt V x₀ x₀) 0 htx, (chartAt V x₀).left_inv hx, map_zero]
  have hexp_cont : ContinuousAt (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2)
      (ι (chartAt V x₀ x₀, 0)) := by
    rw [hι0]; exact (c.smooth x₀).continuousAt
  refine (hexp_cont.comp hι_cont).congr ?_
  have hnb : (chartAt V x₀).target ×ˢ (univ : Set V) ∈ 𝓝 (chartAt V x₀ x₀, 0) :=
    ((chartAt V x₀).open_target.prod isOpen_univ).mem_nhds ⟨htx, mem_univ _⟩
  filter_upwards [hnb] with q hq
  dsimp only [ι, Function.comp_apply]
  rw [triv_symm_eq_mfderiv x₀ q.1 q.2 hq.1]

/-- Existence of matching `C¹` lift curves `γ, γ₀ : ℝ → M₁.U` with identical velocity `w'` at `0`
for any two charts `(M, f, u)` and `(M₀, f₀, v)` with `M.ξ u = M₀.ξ v`. -/
theorem exists_matching_lift_curves {a : ThickenedMap J β α} (i : ι)
    {k' : ℕ} {M₁ : Model a k' 2} (b₁ : Chart M₁)
    {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (u : M.U)
    {k₀ : ℕ} {M₀ : Model a k₀ 2} (f₀ : Chart M₀) (v : M₀.U)
    (hξ : M.ξ u = M₀.ξ v) :
    ∃ (γ γ₀ : ℝ → M₁.U) (w' : M₁.U),
      γ 0 = 0 ∧ γ₀ 0 = 0 ∧ HasDerivAt γ w' 0 ∧ HasDerivAt γ₀ w' 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • u) i = b₁.φ (γ t) i) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), f₀.φ (t • v) i = b₁.φ (γ₀ t) i) := by
  classical
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  let d := α i
  obtain ⟨e_int⟩ := ((meetsExactly_iff d.D a.domain a.u d.r).mp (a.incident i)).2
  let c : Fin d.r → a.domain.curve.C := fun j => (e_int.symm j).val
  have hc_mem : ∀ j, a.u (c j) ∈ d.D.carrier := fun j => (e_int.symm j).property
  have hc_inj : Function.Injective c := fun j₁ j₂ h => e_int.symm.injective (Subtype.ext h)
  let z : Fin d.r → a.domain.curve.N := fun j => branchAt a.domain (c j)
  have hz_spec : ∀ j, a.domain.curve.ν (z j) = c j := fun j => branchAt_spec a.domain (c j)
  have hz_inj : Function.Injective z := fun j₁ j₂ h =>
    hc_inj (by rw [← hz_spec j₁, ← hz_spec j₂, h])
  have hz_nb : ∀ j, z j ∉ a.domain.curve.branchPoints := by
    intro j hbr
    have hnode : c j ∈ a.domain.curve.nodes := by
      obtain ⟨z', hne, heq⟩ := hbr
      exact ⟨z j, z', hne, hz_spec j, heq.symm.trans (hz_spec j)⟩
    exact ((a.incident i).2.2.1 (c j) (hc_mem j)).1 (Or.inl hnode)
  -- Adapted charts at each intersection point a.u (c j)
  have hadapt : ∀ j, ∃ (ch : PartialHomeomorph X V) (pL : V →L[ℝ] ℝ × ℝ),
      ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X ∧ a.u (c j) ∈ ch.source ∧
      Function.Surjective (pL.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (c j)))) ∧
      d.D.tangent (a.u (c j)) = LinearMap.ker (pL.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (a.u (c j)))).toLinearMap ∧
      ∀ y ∈ ch.source, y ∈ d.D.carrier ↔ pL (ch y) = 0 := by
    intro j
    obtain ⟨ch, hch, hsrc, pL, _, hns, htan, hcase⟩ := d.D.localModel (a.u (c j)) (hc_mem j)
    have hnotb : a.u (c j) ∉ d.D.bdry := fun hb =>
      Set.eq_empty_iff_forall_not_mem.mp (a.incident i).2.1 (c j) hb
    rcases hcase with ⟨_, hiff⟩ | ⟨hb, _⟩
    · exact ⟨ch, pL, hch, hsrc, hns, htan, fun y hy => (hiff y hy).1⟩
    · exact absurd hb hnotb
  let ch : Fin d.r → PartialHomeomorph X V := fun j => (hadapt j).choose
  let pL : Fin d.r → V →L[ℝ] ℝ × ℝ := fun j => (hadapt j).choose_spec.choose
  have hch_spec : ∀ j, ch j ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X ∧ a.u (c j) ∈ (ch j).source ∧
      Function.Surjective ((pL j).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)))) ∧
      d.D.tangent (a.u (c j)) = LinearMap.ker ((pL j).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)))).toLinearMap ∧
      ∀ y ∈ (ch j).source, y ∈ d.D.carrier ↔ pL j (ch j y) = 0 :=
    fun j => (hadapt j).choose_spec.choose_spec
  let P : Fin d.r → V →L[ℝ] (Fin 2 → ℝ) := fun j => pairToFin2.comp (pL j)
  -- Surface charts from M₁.H
  let ic : Fin d.r → Fin M₁.H.count := fun j => (M₁.H.covers (z j)).choose
  let ψ : Fin d.r → PartialHomeomorph a.domain.curve.N EL.PlaneCoord := fun j => M₁.H.coord (ic j)
  have hz_src : ∀ j, z j ∈ (ψ j).source := fun j => (M₁.H.covers (z j)).choose_spec.1
  let y₀ : Fin d.r → EL.PlaneCoord := fun j => ψ j (z j)
  -- Pairwise disjoint open neighbourhoods W j ∋ z j
  have hnb_open : IsOpen (a.domain.curve.branchPointsᶜ) :=
    (finite_branchPoints a.domain.curve).isClosed.isOpen_compl
  let U_init : Fin d.r → Set a.domain.curve.N := fun j =>
    (ψ j).source ∩ a.domain.curve.branchPointsᶜ ∩ ((a.u ∘ a.domain.curve.ν) ⁻¹' (ch j).source)
  have hU_open : ∀ j, IsOpen (U_init j) := fun j =>
    ((ψ j).open_source.inter hnb_open).inter ((ch j).open_source.preimage a.smooth.continuous)
  have hzU : ∀ j, z j ∈ U_init j := fun j =>
    ⟨⟨hz_src j, hz_nb j⟩, by show a.u (a.domain.curve.ν (z j)) ∈ (ch j).source; rw [hz_spec j]; exact (hch_spec j).2.1⟩
  obtain ⟨W, hW_open, hzW, hW_sub, hW_disj⟩ := exists_disjoint_open_nhds z hz_inj U_init hU_open hzU
  -- Localized bump directions u_b j s ∈ M₁.U supported in W j with P j (d(ch j) (M₁.ξ (u_b j s) (c j))) = Pi.single s 1
  have hbump : ∀ (j : Fin d.r) (s : Fin 2), ∃ ub : M₁.U,
      P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M₁.ξ ub (c j))) = Pi.single s 1 ∧
      ∀ z' : a.domain.curve.N, z' ∉ W j → M₁.ξ ub (a.domain.curve.ν z') = 0 := by
    intro j s
    obtain ⟨q, hq⟩ := pairToFin2_surjective (Pi.single s (1 : ℝ))
    obtain ⟨v_t, hv_t⟩ := (hch_spec j).2.2.1 q
    let hv_t' : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν (z j))) := (hz_spec j).symm ▸ v_t
    obtain ⟨ub, hub_val, hub_supp⟩ := exists_bump_direction M₁ (z j) (hz_nb j) (W j) (hW_open j) (hzW j) hv_t'
    refine ⟨ub, ?_, hub_supp⟩
    have hval : M₁.ξ ub (c j) = v_t := by
      have aux : ∀ (c' : a.domain.curve.C) (h : a.domain.curve.ν (z j) = c')
          (vt : TangentSpace 𝓘(ℝ, V) (a.u c')),
          M₁.ξ ub (a.domain.curve.ν (z j)) = (h.symm ▸ vt) → M₁.ξ ub c' = vt := by
        rintro _ rfl vt hval; exact hval
      exact aux (c j) (hz_spec j) v_t hub_val
    rw [hval]
    change pairToFin2 ((pL j).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j))) v_t) = Pi.single s 1
    rw [hv_t, hq]
  let ub : Fin d.r → Fin 2 → M₁.U := fun j s => (hbump j s).choose
  have hub_val : ∀ j s, P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M₁.ξ (ub j s) (c j))) = Pi.single s 1 :=
    fun j s => (hbump j s).choose_spec.1
  have hub_supp : ∀ j s z', z' ∉ W j → M₁.ξ (ub j s) (a.domain.curve.ν z') = 0 :=
    fun j s => (hbump j s).choose_spec.2
  -- Model-independent bump-combination CLM L : (Fin d.r → EL.PlaneCoord) →L[ℝ] M₁.U
  let L : (Fin d.r → EL.PlaneCoord) →L[ℝ] M₁.U :=
    ∑ j : Fin d.r,
      (((EuclideanSpace.proj (0 : Fin 2) : EL.PlaneCoord →L[ℝ] ℝ).comp (ContinuousLinearMap.proj j)).smulRight (ub j 0) +
       ((EuclideanSpace.proj (1 : Fin 2) : EL.PlaneCoord →L[ℝ] ℝ).comp (ContinuousLinearMap.proj j)).smulRight (ub j 1))
  have hL_apply : ∀ w : Fin d.r → EL.PlaneCoord,
      L w = ∑ j : Fin d.r, (w j 0 • ub j 0 + w j 1 • ub j 1) := by
    intro w; simp [L, ContinuousLinearMap.sum_apply]
  -- Step 1: Model-independent q_j : EL.PlaneCoord → EL.PlaneCoord via parametricLocalZero
  have hq_ex : ∀ j : Fin d.r, ∃ (qj : EL.PlaneCoord → EL.PlaneCoord) (Ωq : Set EL.PlaneCoord),
      IsOpen Ωq ∧ y₀ j ∈ Ωq ∧ qj (y₀ j) = 0 ∧ ContDiffOn ℝ 1 qj Ωq ∧
      ∀ y ∈ Ωq, P j (ch j (vary b₁.toCoordinates (qj y 0 • ub j 0 + qj y 1 • ub j 1)
        (a.domain.curve.ν ((ψ j).symm y)))) = 0 := by
    intro j
    let Gj : EL.PlaneCoord → EL.PlaneCoord → (Fin 2 → ℝ) := fun y q =>
      P j (ch j (vary b₁.toCoordinates (q 0 • ub j 0 + q 1 • ub j 1)
        (a.domain.curve.ν ((ψ j).symm y))))
    have hGj_c1 : ContDiffAt ℝ 1 (fun pq : EL.PlaneCoord × EL.PlaneCoord => Gj pq.1 pq.2) (y₀ j, 0) :=
      (P j).contDiff.contDiffAt.comp (y₀ j, 0)
        (contDiffAt_vary_lin2_chart b₁.toCoordinates (ub j 0) (ub j 1) (ψ j) (M₁.H.inv (ic j))
          (hz_src j) (hch_spec j).1 (by rw [hz_spec j]; exact (hch_spec j).2.1))
    have hGj0 : Gj (y₀ j) 0 = 0 := by
      dsimp only [Gj, y₀]
      rw [(ψ j).left_inv (hz_src j), hz_spec j]
      simp only [PiLp.zero_apply, zero_smul, add_zero, vary_zero,
        P, ContinuousLinearMap.comp_apply, pairToFin2_eq_zero_iff]
      exact ((hch_spec j).2.2.2.2 (a.u (c j)) (hch_spec j).2.1).mp (hc_mem j)
    have hGj_surj : Function.Surjective (fderiv ℝ (Gj (y₀ j)) 0) := by
      have hfd : ∀ s : Fin 2, fderiv ℝ (Gj (y₀ j)) 0 (EuclideanSpace.single s 1) = Pi.single s 1 := by
        intro s
        have hray : HasDerivAt (fun t : ℝ => Gj (y₀ j) (t • EuclideanSpace.single s (1 : ℝ)))
            (P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M₁.ξ (ub j s) (c j)))) 0 := by
          have heq : (fun t : ℝ => Gj (y₀ j) (t • EuclideanSpace.single s (1 : ℝ))) =
              fun t : ℝ => P j (ch j (b₁.toCoordinates.exp (a.u (c j)) (t • M₁.ξ (ub j s) (c j)))) := by
            funext t
            dsimp only [Gj, y₀]
            rw [(ψ j).left_inv (hz_src j), hz_spec j]
            simp only [vary, PiLp.smul_apply, smul_eq_mul]
            fin_cases s <;> simp [EuclideanSpace.single_apply, map_add, map_smul]
          rw [heq]
          exact (P j).hasFDerivAt.comp_hasDerivAt 0
            (hasDerivAt_ch_exp_ray b₁.toCoordinates (hch_spec j).1 (hch_spec j).2.1 (M₁.ξ (ub j s) (c j)))
        have hdiff : DifferentiableAt ℝ (Gj (y₀ j)) 0 :=
          (hGj_c1.comp (0 : EL.PlaneCoord) (contDiffAt_const.prod contDiffAt_id)).differentiableAt le_rfl
        have hray2 : HasDerivAt (fun t : ℝ => Gj (y₀ j) (t • EuclideanSpace.single s (1 : ℝ)))
            (fderiv ℝ (Gj (y₀ j)) 0 (EuclideanSpace.single s 1)) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single s (1 : ℝ)) (EuclideanSpace.single s 1) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single s (1 : ℝ))
          have h2 : HasFDerivAt (Gj (y₀ j)) (fderiv ℝ (Gj (y₀ j)) 0) ((0 : ℝ) • EuclideanSpace.single s (1 : ℝ)) := by
            simpa using hdiff.hasFDerivAt
          exact h2.comp_hasDerivAt 0 h1
        rw [hray2.unique hray, hub_val j s]
      intro w
      refine ⟨w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1, ?_⟩
      rw [map_add, map_smul, map_smul, hfd 0, hfd 1]
      ext s; fin_cases s <;> simp
    obtain ⟨qj, Ωq, _, hΩq, hy0Ω, _, _, _, hqj0, hqj_c1, hqj_eq⟩ :=
      EL.Impl.MovingIntersectionIFT.parametricLocalZero 1 le_rfl Gj (y₀ j) 0 univ isOpen_univ (mem_univ _)
        hGj_c1 hGj0 hGj_surj
    exact ⟨qj, Ωq, hΩq, hy0Ω, hqj0, hqj_c1, fun y hy => (hqj_eq y hy).2.1⟩
  let qj : Fin d.r → EL.PlaneCoord → EL.PlaneCoord := fun j => (hq_ex j).choose
  let Ωq : Fin d.r → Set EL.PlaneCoord := fun j => (hq_ex j).choose_spec.choose
  have hq_spec : ∀ j, IsOpen (Ωq j) ∧ y₀ j ∈ Ωq j ∧ qj j (y₀ j) = 0 ∧ ContDiffOn ℝ 1 (qj j) (Ωq j) ∧
      ∀ y ∈ Ωq j, P j (ch j (vary b₁.toCoordinates (qj j y 0 • ub j 0 + qj j y 1 • ub j 1)
        (a.domain.curve.ν ((ψ j).symm y)))) = 0 :=
    fun j => (hq_ex j).choose_spec.choose_spec
  -- Step 2: Construct y_j : ℝ → EL.PlaneCoord for any chart (M', f', u') and show deriv y_j 0 depends only on M'.ξ u'
  have hsolve : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a k₁ p₁} (f' : Chart M') (u' : M'.U),
      ∃ (yj : Fin d.r → ℝ → EL.PlaneCoord) (vy : Fin d.r → EL.PlaneCoord),
        (∀ j, yj j 0 = y₀ j) ∧
        (∀ j, HasDerivAt (yj j) (vy j) 0) ∧
        (∀ j, fderiv ℝ (fun y : EL.PlaneCoord => P j (ch j (a.u (a.domain.curve.ν ((ψ j).symm y))))) (y₀ j) (vy j) =
          - P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M'.ξ u' (c j)))) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ),
          ∀ j, (ψ j).symm (yj j t) ∈ W j ∧ yj j t ∈ Ωq j ∧
            vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (yj j t))) ∈ (ch j).source ∧
            P j (ch j (vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (yj j t))))) = 0) := by
    intro k₁ p₁ M' f' u'
    have hper : ∀ j : Fin d.r, ∃ (y : ℝ → EL.PlaneCoord) (vy : EL.PlaneCoord),
        y 0 = y₀ j ∧ HasDerivAt y vy 0 ∧
        fderiv ℝ (fun y' : EL.PlaneCoord => P j (ch j (a.u (a.domain.curve.ν ((ψ j).symm y'))))) (y₀ j) vy =
          - P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M'.ξ u' (c j))) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), (ψ j).symm (y t) ∈ W j ∧ y t ∈ Ωq j ∧
          vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (y t))) ∈ (ch j).source ∧
          P j (ch j (vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (y t))))) = 0) := by
      intro j
      let Fj : ℝ → EL.PlaneCoord → (Fin 2 → ℝ) := fun t y =>
        P j (ch j (vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm y))))
      have hFj_c1 : ContDiffAt ℝ 1 (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j) :=
        (P j).contDiff.contDiffAt.comp ((0 : ℝ), y₀ j)
          (contDiffAt_vary_ray_chart f'.toCoordinates u' (ψ j) (M₁.H.inv (ic j))
            (hz_src j) (hch_spec j).1 (by rw [hz_spec j]; exact (hch_spec j).2.1))
      have hFj0_eq : Fj 0 = fun y => P j (ch j (a.u (a.domain.curve.ν ((ψ j).symm y)))) := by
        funext y; simp [Fj, vary_zero]
      have hFj0 : Fj 0 (y₀ j) = 0 := by
        rw [hFj0_eq]; simp only [y₀, (ψ j).left_inv (hz_src j), hz_spec j, P, ContinuousLinearMap.comp_apply,
          pairToFin2_eq_zero_iff]
        exact ((hch_spec j).2.2.2.2 (a.u (c j)) (hch_spec j).2.1).mp (hc_mem j)
      have hFj_surj : Function.Surjective (fderiv ℝ (Fj 0) (y₀ j)) := by
        rw [hFj0_eq]
        exact fderiv_zero_surj_of_transverse i (hc_mem j) (ψ j) (M₁.H.smooth (ic j)) (M₁.H.inv (ic j))
          (hz_src j) (hch_spec j).1 (hch_spec j).2.1 (pL j) (hch_spec j).2.2.1 (hch_spec j).2.2.2.1
      let V_open : Set EL.PlaneCoord := (ψ j).target ∩ (ψ j).symm ⁻¹' W j ∩ Ωq j
      have hV_open : IsOpen V_open :=
        ((M₁.H.inv (ic j)).continuousOn.isOpen_inter_preimage (ψ j).open_target (hW_open j)).inter (hq_spec j).1
      have hy0V : y₀ j ∈ V_open :=
        ⟨⟨(ψ j).map_source (hz_src j), by simpa [y₀, (ψ j).left_inv (hz_src j)] using hzW j⟩, (hq_spec j).2.1⟩
      obtain ⟨y, Ωy, Uy, hΩy, h0Ωy, _, _, hUy_sub, hy0, hy_c1, hy_eq⟩ :=
        EL.Impl.MovingIntersectionIFT.parametricLocalZero 1 le_rfl Fj (0 : ℝ) (y₀ j) V_open
          hV_open hy0V hFj_c1 hFj0 hFj_surj
      have hy_diff : DifferentiableAt ℝ y 0 := (hy_c1.contDiffAt (hΩy.mem_nhds h0Ωy)).differentiableAt le_rfl
      let vy : EL.PlaneCoord := deriv y 0
      have hvy : HasDerivAt y vy 0 := hy_diff.hasDerivAt
      -- Differentiate t ↦ Fj t (y t) = 0 at t = 0
      have hzero_ev : (fun t => Fj t (y t)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
        Filter.eventually_of_mem (hΩy.mem_nhds h0Ωy) fun t ht => (hy_eq t ht).2.1
      have hcomp_d : HasDerivAt (fun t => Fj t (y t))
          (fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j) (1, vy)) 0 := by
        have hpair : HasDerivAt (fun t : ℝ => (t, y t)) (1, vy) 0 := (hasDerivAt_id (0 : ℝ)).prod hvy
        have hfd : HasFDerivAt (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2)
            (fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j)) (0, y 0) := by
          rw [hy0]; exact (hFj_c1.differentiableAt le_rfl).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hpair
      have hsum0 : fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j) (1, vy) = 0 :=
        hcomp_d.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)).congr_of_eventuallyEq hzero_ev)
      have hsplit : (1, vy) = ((1 : ℝ), (0 : EL.PlaneCoord)) + ((0 : ℝ), vy) := by ext <;> simp
      rw [hsplit, map_add] at hsum0
      -- Identify partial derivatives
      have ht_part : fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j) (1, 0) =
          P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M'.ξ u' (c j))) := by
        have h1 : HasDerivAt (fun t : ℝ => Fj t (y₀ j))
            (fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j) (1, 0)) 0 := by
          have hp : HasDerivAt (fun t : ℝ => (t, y₀ j)) ((1 : ℝ), (0 : EL.PlaneCoord)) 0 :=
            (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const 0 (y₀ j))
          exact (hFj_c1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 hp
        have h2 : HasDerivAt (fun t : ℝ => Fj t (y₀ j))
            (P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M'.ξ u' (c j)))) 0 := by
          have heq : (fun t : ℝ => Fj t (y₀ j)) =
              fun t => P j (ch j (f'.toCoordinates.exp (a.u (c j)) (t • M'.ξ u' (c j)))) := by
            funext t
            dsimp only [Fj, y₀]
            rw [(ψ j).left_inv (hz_src j), hz_spec j]
            simp only [vary, map_smul, Pi.smul_apply]
          rw [heq]
          exact (P j).hasFDerivAt.comp_hasDerivAt 0
            (hasDerivAt_ch_exp_ray f'.toCoordinates (hch_spec j).1 (hch_spec j).2.1 (M'.ξ u' (c j)))
        exact h1.unique h2
      have hy_part : fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j) (0, vy) =
          fderiv ℝ (Fj 0) (y₀ j) vy := by
        have h1 : HasFDerivAt (Fj 0)
            ((fderiv ℝ (fun ty : ℝ × EL.PlaneCoord => Fj ty.1 ty.2) ((0 : ℝ), y₀ j)).comp
              (ContinuousLinearMap.inr ℝ ℝ EL.PlaneCoord)) (y₀ j) := by
          have hin : HasFDerivAt (fun y' : EL.PlaneCoord => ((0 : ℝ), y'))
              (ContinuousLinearMap.inr ℝ ℝ EL.PlaneCoord) (y₀ j) :=
            (hasFDerivAt_const (0 : ℝ) (y₀ j)).prod (hasFDerivAt_id (y₀ j))
          exact (hFj_c1.differentiableAt le_rfl).hasFDerivAt.comp (y₀ j) hin
        exact congrArg (fun L => L vy) h1.fderiv.symm
      have hvy_eq : fderiv ℝ (fun y' : EL.PlaneCoord => P j (ch j (a.u (a.domain.curve.ν ((ψ j).symm y'))))) (y₀ j) vy =
          - P j (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch j) (a.u (c j)) (M'.ξ u' (c j))) := by
        rw [ht_part, hy_part, hFj0_eq] at hsum0
        exact eq_neg_of_add_eq_zero_right hsum0
      -- Continuity of vary f' (t • u') (ν (ψ_j.symm (y t))) into ch_j.source
      have hvar_src : ∀ᶠ t in 𝓝 (0 : ℝ),
          vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (y t))) ∈ (ch j).source := by
        let x₀ := a.u (a.domain.curve.ν (z j))
        let pMap : EL.PlaneCoord → V := fun y' => chartAt V x₀ (a.u (a.domain.curve.ν ((ψ j).symm y')))
        let vMap : EL.PlaneCoord → V := fun y' =>
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν ((ψ j).symm y')))
            (M'.ξ u' (a.domain.curve.ν ((ψ j).symm y')))
        have hp_cont : ContinuousAt (fun t : ℝ => pMap (y t)) 0 :=
          ContinuousAt.comp (g := pMap) (f := y)
            (by rw [hy0]; exact (contDiffAt_u_in_planeChart (J := J) (ψ j) (M₁.H.inv (ic j)) (hz_src j)).continuousAt)
            hy_diff.continuousAt
        have hv_cont : ContinuousAt (fun t : ℝ => vMap (y t)) 0 :=
          ContinuousAt.comp (g := vMap) (f := y)
            (by rw [hy0]; exact (contDiffAt_xi_in_planeChart M' u' (ψ j) (M₁.H.inv (ic j)) (hz_src j)).continuousAt)
            hy_diff.continuousAt
        have hpair_cont : ContinuousAt (fun t : ℝ => (pMap (y t), t • vMap (y t))) 0 :=
          hp_cont.prod (continuousAt_id.smul hv_cont)
        have hpair0 : (pMap (y 0), (0 : ℝ) • vMap (y 0)) = (chartAt V x₀ x₀, 0) := by
          dsimp only [pMap, x₀]; rw [hy0]; dsimp only [y₀]; rw [(ψ j).left_inv (hz_src j), zero_smul]
        have hexp_c : ContinuousAt (fun t : ℝ =>
            f'.toCoordinates.exp ((chartAt V x₀).symm (pMap (y t)))
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap (y t)) (t • vMap (y t)))) 0 :=
          ContinuousAt.comp
            (g := fun q : V × V => f'.toCoordinates.exp ((chartAt V x₀).symm q.1)
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm q.1 q.2))
            (f := fun t : ℝ => (pMap (y t), t • vMap (y t)))
            (by dsimp only; rw [hpair0]; exact continuousAt_exp_tangent f'.toCoordinates x₀)
            hpair_cont
        have hψ_cont : ContinuousAt (fun t : ℝ => (ψ j).symm (y t)) 0 :=
          ((M₁.H.inv (ic j)).continuousOn.continuousAt
            ((ψ j).open_target.mem_nhds (by rw [hy0]; exact (ψ j).map_source (hz_src j)))).comp
            hy_diff.continuousAt
        have hchart_ev : ∀ᶠ t in 𝓝 (0 : ℝ), a.u (a.domain.curve.ν ((ψ j).symm (y t))) ∈ (chartAt V x₀).source :=
          (a.smooth.continuous.continuousAt.comp hψ_cont).eventually
            ((chartAt V x₀).open_source.mem_nhds (by
              dsimp only [Function.comp_apply, x₀]; rw [hy0]; dsimp only [y₀]
              rw [(ψ j).left_inv (hz_src j)]; exact mem_chart_source V _))
        have hexp_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
            f'.toCoordinates.exp ((chartAt V x₀).symm (pMap (y t)))
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap (y t)) (t • vMap (y t))) ∈ (ch j).source :=
          hexp_c.eventually ((ch j).open_source.mem_nhds (by
            dsimp only [pMap]; rw [hy0]; dsimp only [y₀]
            rw [(ψ j).left_inv (hz_src j), zero_smul, map_zero,
              (chartAt V x₀).left_inv (mem_chart_source V x₀), f'.toCoordinates.based]
            dsimp only [x₀]; rw [hz_spec j]; exact (hch_spec j).2.1))
        filter_upwards [hchart_ev, hexp_ev] with t ht_ch ht_exp
        have hinv := mfderiv_chartAt_symm_comp x₀ (a.u (a.domain.curve.ν ((ψ j).symm (y t)))) ht_ch
          (M'.ξ u' (a.domain.curve.ν ((ψ j).symm (y t))))
        have heq_t : vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (y t))) =
            f'.toCoordinates.exp ((chartAt V x₀).symm (pMap (y t)))
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap (y t)) (t • vMap (y t))) := by
          dsimp only [vary, pMap, vMap]
          rw [(chartAt V x₀).left_inv ht_ch, map_smul, Pi.smul_apply, map_smul]
          exact congrArg (fun w => f'.toCoordinates.exp (a.u (a.domain.curve.ν ((ψ j).symm (y t)))) (t • w)) hinv.symm
        exact heq_t.symm ▸ ht_exp
      refine ⟨y, vy, hy0, hvy, hvy_eq, ?_⟩
      filter_upwards [hΩy.mem_nhds h0Ωy, hvar_src] with t ht hsrc
      have hU := hUy_sub (hy_eq t ht).1
      exact ⟨hU.1.2, hU.2, hsrc, (hy_eq t ht).2.1⟩
    refine ⟨fun j => (hper j).choose, fun j => (hper j).choose_spec.choose,
      fun j => (hper j).choose_spec.choose_spec.1,
      fun j => (hper j).choose_spec.choose_spec.2.1,
      fun j => (hper j).choose_spec.choose_spec.2.2.1, ?_⟩
    rw [eventually_all]
    exact fun j => (hper j).choose_spec.choose_spec.2.2.2
  -- Apply hsolve to both (f, u) and (f₀, v)
  obtain ⟨y, vy, hy0, hvy, hvy_eq, hy_ev⟩ := hsolve f u
  obtain ⟨y', vy', hy'0, hvy', hvy'_eq, hy'_ev⟩ := hsolve f₀ v
  have hvy_same : vy = vy' := by
    funext j
    have hsurj := fderiv_zero_surj_of_transverse i (hc_mem j) (ψ j) (M₁.H.smooth (ic j)) (M₁.H.inv (ic j))
      (hz_src j) (hch_spec j).1 (hch_spec j).2.1 (pL j) (hch_spec j).2.2.1 (hch_spec j).2.2.2.1
    refine plane_surj_to_inj _ hsurj ?_
    change (fderiv ℝ (fun y => P j (ch j (a.u (a.domain.curve.ν ((ψ j).symm y))))) (y₀ j)) (vy j) =
      (fderiv ℝ (fun y => P j (ch j (a.u (a.domain.curve.ν ((ψ j).symm y))))) (y₀ j)) (vy' j)
    rw [hvy_eq j, hvy'_eq j, hξ]
  -- Define γ, γ₀, w'
  let γ : ℝ → M₁.U := fun t => L (fun j => qj j (y j t))
  let γ₀ : ℝ → M₁.U := fun t => L (fun j => qj j (y' j t))
  let w' : M₁.U := L (fun j => fderiv ℝ (qj j) (y₀ j) (vy j))
  have hγ0 : γ 0 = 0 := by
    change L (fun j => qj j (y j 0)) = 0
    simp only [hy0, (fun j => (hq_spec j).2.2.1)]
    exact map_zero L
  have hγ₀0 : γ₀ 0 = 0 := by
    change L (fun j => qj j (y' j 0)) = 0
    simp only [hy'0, (fun j => (hq_spec j).2.2.1)]
    exact map_zero L
  have hderiv_comp : ∀ (yr : Fin d.r → ℝ → EL.PlaneCoord),
      (∀ j, yr j 0 = y₀ j) → (∀ j, HasDerivAt (yr j) (vy j) 0) →
      HasDerivAt (fun t => L (fun j => qj j (yr j t))) w' 0 := by
    intro yr hyr0 hvyr
    have hpi : HasDerivAt (fun t => fun j => qj j (yr j t)) (fun j => fderiv ℝ (qj j) (y₀ j) (vy j)) 0 := by
      rw [hasDerivAt_pi]
      intro j
      have hq_diff : DifferentiableAt ℝ (qj j) (yr j 0) := by
        rw [hyr0 j]
        exact ((hq_spec j).2.2.2.1.contDiffAt ((hq_spec j).1.mem_nhds (hq_spec j).2.1)).differentiableAt le_rfl
      have hres := hq_diff.hasFDerivAt.comp_hasDerivAt 0 (hvyr j)
      rwa [hyr0 j] at hres
    exact L.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hγ_d : HasDerivAt γ w' 0 := hderiv_comp y hy0 hvy
  have hγ₀_d : HasDerivAt γ₀ w' 0 := hderiv_comp y' hy'0 (hvy_same ▸ hvy')
  -- Show f.φ (t • u) i = b₁.φ (γ t) i near t = 0 (and identically for f₀)
  have hmatch : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a k₁ p₁} (f' : Chart M') (u' : M'.U)
      (yr : Fin d.r → ℝ → EL.PlaneCoord) (hyr0 : ∀ j, yr j 0 = y₀ j)
      (hyr_cont : ∀ j, ContinuousAt (yr j) 0)
      (hγr_d : HasDerivAt (fun t => L (fun j => qj j (yr j t))) w' 0)
      (hyr_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, (ψ j).symm (yr j t) ∈ W j ∧ yr j t ∈ Ωq j ∧
        vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (yr j t))) ∈ (ch j).source ∧
        P j (ch j (vary f'.toCoordinates (t • u') (a.domain.curve.ν ((ψ j).symm (yr j t))))) = 0),
      ∀ᶠ t in 𝓝 (0 : ℝ), f'.φ (t • u') i = b₁.φ (L (fun j => qj j (yr j t))) i := by
    intro k₁ p₁ M' f' u' yr hyr0 hyr_cont hγr_d hyr_ev
    let γr : ℝ → M₁.U := fun t => L (fun j => qj j (yr j t))
    have hγr0 : γr 0 = 0 := by
      change L (fun j => qj j (yr j 0)) = 0
      simp only [hyr0, (fun j => (hq_spec j).2.2.1)]
      exact map_zero L
    have hf_rad : ∀ᶠ t in 𝓝 (0 : ℝ), t • u' ∈ f'.radius :=
      (continuous_id.smul continuous_const).continuousAt.eventually
        (f'.isOpen.mem_nhds (by simpa using f'.zero_mem))
    have hb_rad : ∀ᶠ t in 𝓝 (0 : ℝ), γr t ∈ b₁.radius :=
      hγr_d.continuousAt.eventually (b₁.isOpen.mem_nhds (by change γr 0 ∈ b₁.radius; rw [hγr0]; exact b₁.zero_mem))
    have hb_src : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
        vary b₁.toCoordinates (qj j (yr j t) 0 • ub j 0 + qj j (yr j t) 1 • ub j 1)
          (a.domain.curve.ν ((ψ j).symm (yr j t))) ∈ (ch j).source := by
      rw [eventually_all]
      intro j
      let x₀ := a.u (a.domain.curve.ν (z j))
      let pMap : EL.PlaneCoord → V := fun y' => chartAt V x₀ (a.u (a.domain.curve.ν ((ψ j).symm y')))
      let v₀Map : EL.PlaneCoord → V := fun y' =>
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν ((ψ j).symm y')))
          (M₁.ξ (ub j 0) (a.domain.curve.ν ((ψ j).symm y')))
      let v₁Map : EL.PlaneCoord → V := fun y' =>
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν ((ψ j).symm y')))
          (M₁.ξ (ub j 1) (a.domain.curve.ν ((ψ j).symm y')))
      have hp_cont : ContinuousAt (fun t : ℝ => pMap (yr j t)) 0 :=
        ContinuousAt.comp (g := pMap) (f := yr j)
          (by rw [hyr0 j]; exact (contDiffAt_u_in_planeChart (J := J) (ψ j) (M₁.H.inv (ic j)) (hz_src j)).continuousAt)
          (hyr_cont j)
      have hv₀_cont : ContinuousAt (fun t : ℝ => v₀Map (yr j t)) 0 :=
        ContinuousAt.comp (g := v₀Map) (f := yr j)
          (by rw [hyr0 j]; exact (contDiffAt_xi_in_planeChart M₁ (ub j 0) (ψ j) (M₁.H.inv (ic j)) (hz_src j)).continuousAt)
          (hyr_cont j)
      have hv₁_cont : ContinuousAt (fun t : ℝ => v₁Map (yr j t)) 0 :=
        ContinuousAt.comp (g := v₁Map) (f := yr j)
          (by rw [hyr0 j]; exact (contDiffAt_xi_in_planeChart M₁ (ub j 1) (ψ j) (M₁.H.inv (ic j)) (hz_src j)).continuousAt)
          (hyr_cont j)
      have hq_cont : ContinuousAt (fun t : ℝ => qj j (yr j t)) 0 :=
        ContinuousAt.comp (g := qj j) (f := yr j)
          (by rw [hyr0 j]; exact ((hq_spec j).2.2.2.1.contDiffAt ((hq_spec j).1.mem_nhds (hq_spec j).2.1)).continuousAt)
          (hyr_cont j)
      have hq0_cont : ContinuousAt (fun t : ℝ => qj j (yr j t) 0) 0 :=
        (EuclideanSpace.proj (0 : Fin 2) : EL.PlaneCoord →L[ℝ] ℝ).continuous.continuousAt.comp hq_cont
      have hq1_cont : ContinuousAt (fun t : ℝ => qj j (yr j t) 1) 0 :=
        (EuclideanSpace.proj (1 : Fin 2) : EL.PlaneCoord →L[ℝ] ℝ).continuous.continuousAt.comp hq_cont
      have hpair_cont : ContinuousAt (fun t : ℝ =>
          (pMap (yr j t), qj j (yr j t) 0 • v₀Map (yr j t) + qj j (yr j t) 1 • v₁Map (yr j t))) 0 :=
        hp_cont.prod ((hq0_cont.smul hv₀_cont).add (hq1_cont.smul hv₁_cont))
      have hpair0 : (pMap (yr j 0),
          qj j (yr j 0) 0 • v₀Map (yr j 0) + qj j (yr j 0) 1 • v₁Map (yr j 0)) =
          (chartAt V x₀ x₀, 0) := by
        dsimp only [pMap, x₀]; rw [hyr0 j, (hq_spec j).2.2.1]; dsimp only [y₀]
        rw [(ψ j).left_inv (hz_src j)]
        simp only [PiLp.zero_apply, zero_smul, add_zero]
      have hexp_c : ContinuousAt (fun t : ℝ =>
          b₁.toCoordinates.exp ((chartAt V x₀).symm (pMap (yr j t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap (yr j t))
              (qj j (yr j t) 0 • v₀Map (yr j t) + qj j (yr j t) 1 • v₁Map (yr j t)))) 0 :=
        ContinuousAt.comp
          (g := fun q : V × V => b₁.toCoordinates.exp ((chartAt V x₀).symm q.1)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm q.1 q.2))
          (f := fun t : ℝ =>
            (pMap (yr j t), qj j (yr j t) 0 • v₀Map (yr j t) + qj j (yr j t) 1 • v₁Map (yr j t)))
          (by dsimp only; rw [hpair0]; exact continuousAt_exp_tangent b₁.toCoordinates x₀)
          hpair_cont
      have hψ_cont : ContinuousAt (fun t : ℝ => (ψ j).symm (yr j t)) 0 :=
        ((M₁.H.inv (ic j)).continuousOn.continuousAt
          ((ψ j).open_target.mem_nhds (by rw [hyr0 j]; exact (ψ j).map_source (hz_src j)))).comp
          (hyr_cont j)
      have hchart_ev : ∀ᶠ t in 𝓝 (0 : ℝ), a.u (a.domain.curve.ν ((ψ j).symm (yr j t))) ∈ (chartAt V x₀).source :=
        (a.smooth.continuous.continuousAt.comp hψ_cont).eventually
          ((chartAt V x₀).open_source.mem_nhds (by
            dsimp only [Function.comp_apply, x₀]; rw [hyr0 j]; dsimp only [y₀]
            rw [(ψ j).left_inv (hz_src j)]; exact mem_chart_source V _))
      have hexp_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
          b₁.toCoordinates.exp ((chartAt V x₀).symm (pMap (yr j t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap (yr j t))
              (qj j (yr j t) 0 • v₀Map (yr j t) + qj j (yr j t) 1 • v₁Map (yr j t))) ∈ (ch j).source :=
        hexp_c.eventually ((ch j).open_source.mem_nhds (by
          dsimp only [pMap]; rw [hyr0 j, (hq_spec j).2.2.1]; dsimp only [y₀]
          rw [(ψ j).left_inv (hz_src j)]
          simp only [PiLp.zero_apply, zero_smul, add_zero, map_zero]
          rw [(chartAt V x₀).left_inv (mem_chart_source V x₀), b₁.toCoordinates.based]
          dsimp only [x₀]; rw [hz_spec j]; exact (hch_spec j).2.1))
      filter_upwards [hchart_ev, hexp_ev] with t ht_ch ht_exp
      have hinv0 := mfderiv_chartAt_symm_comp x₀ (a.u (a.domain.curve.ν ((ψ j).symm (yr j t)))) ht_ch
        (M₁.ξ (ub j 0) (a.domain.curve.ν ((ψ j).symm (yr j t))))
      have hinv1 := mfderiv_chartAt_symm_comp x₀ (a.u (a.domain.curve.ν ((ψ j).symm (yr j t)))) ht_ch
        (M₁.ξ (ub j 1) (a.domain.curve.ν ((ψ j).symm (yr j t))))
      have heq_t : vary b₁.toCoordinates (qj j (yr j t) 0 • ub j 0 + qj j (yr j t) 1 • ub j 1)
            (a.domain.curve.ν ((ψ j).symm (yr j t))) =
          b₁.toCoordinates.exp ((chartAt V x₀).symm (pMap (yr j t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap (yr j t))
              (qj j (yr j t) 0 • v₀Map (yr j t) + qj j (yr j t) 1 • v₁Map (yr j t))) := by
        dsimp only [vary, pMap, v₀Map, v₁Map]
        rw [(chartAt V x₀).left_inv ht_ch, map_add, Pi.add_apply, map_smul, map_smul,
          Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul]
        exact congrArg (fun w => b₁.toCoordinates.exp (a.u (a.domain.curve.ν ((ψ j).symm (yr j t)))) w)
          (congrArg₂ (· + ·)
            (congrArg (fun w => qj j (yr j t) 0 • w) hinv0.symm)
            (congrArg (fun w => qj j (yr j t) 1 • w) hinv1.symm))
      exact heq_t.symm ▸ ht_exp
    refine lift_eq_of_same_preimage f' u' b₁ i hγr0 hγr_d.continuousAt ?_
    filter_upwards [hf_rad, hb_rad, hyr_ev, hb_src] with t htf htb hte hbs
    let pt : Fin d.r → a.domain.curve.C := fun j => a.domain.curve.ν ((ψ j).symm (yr j t))
    have hpt_inj : Function.Injective pt := by
      intro j₁ j₂ heq
      by_contra hne
      have hw1 : (ψ j₁).symm (yr j₁ t) ∈ W j₁ := (hte j₁).1
      have hw2 : (ψ j₂).symm (yr j₂ t) ∈ W j₂ := (hte j₂).1
      have hzn1 : (ψ j₁).symm (yr j₁ t) ≠ (ψ j₂).symm (yr j₂ t) := fun h =>
        Set.disjoint_left.mp (hW_disj hne) hw1 (h ▸ hw2)
      have hbr : (ψ j₁).symm (yr j₁ t) ∈ a.domain.curve.branchPoints := ⟨(ψ j₂).symm (yr j₂ t), hzn1, heq⟩
      exact (hW_sub j₁ hw1).1.2 hbr
    have hpre_f : vary f'.toCoordinates (t • u') ⁻¹' d.D.carrier = Set.range pt :=
      preimage_eq_range_of_moving i ((f'.extendsMap.2 i).2 (t • u') htf) pt hpt_inj fun j =>
        ((hch_spec j).2.2.2.2 _ (hte j).2.2.1).mpr ((pairToFin2_eq_zero_iff _).mp (hte j).2.2.2)
    have hpre_b : vary b₁.toCoordinates (γr t) ⁻¹' d.D.carrier = Set.range pt := by
      refine preimage_eq_range_of_moving i ((b₁.extendsMap.2 i).2 (γr t) htb) pt hpt_inj fun j => ?_
      have hξ_loc : M₁.ξ (γr t) (pt j) = M₁.ξ (qj j (yr j t) 0 • ub j 0 + qj j (yr j t) 1 • ub j 1) (pt j) := by
        dsimp only [γr]
        rw [hL_apply, map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · intro j' _ hne
          have hnotW : (ψ j).symm (yr j t) ∉ W j' := fun h =>
            Set.disjoint_left.mp (hW_disj hne.symm) (hte j).1 h
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, pt,
            hub_supp j' 0 _ hnotW, hub_supp j' 1 _ hnotW, smul_zero, add_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hvar_eq : vary b₁.toCoordinates (γr t) (pt j) =
          vary b₁.toCoordinates (qj j (yr j t) 0 • ub j 0 + qj j (yr j t) 1 • ub j 1) (pt j) := by
        simp only [vary, hξ_loc]
      rw [hvar_eq]
      exact ((hch_spec j).2.2.2.2 _ (hbs j)).mpr
        ((pairToFin2_eq_zero_iff _).mp ((hq_spec j).2.2.2.2 (yr j t) (hte j).2.1))
    rw [hpre_f, hpre_b]
  exact ⟨γ, γ₀, w', hγ0, hγ₀0, hγ_d, hγ₀_d,
    hmatch f u y hy0 (fun j => (hvy j).continuousAt) hγ_d hy_ev,
    hmatch f₀ v y' hy'0 (fun j => (hvy' j).continuousAt) hγ₀_d hy'_ev⟩

end LiftDeriv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
