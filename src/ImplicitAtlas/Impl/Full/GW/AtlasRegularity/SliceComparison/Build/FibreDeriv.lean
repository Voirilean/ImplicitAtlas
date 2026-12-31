import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Incidence
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.DropSmooth

/-!
# Fibre differential properties of relabelling maps

For a smooth `Vertical.Relabelling P d`, proves that on every fibre `(b, t) ∈ L.domain`:
- `L.lift t` commutes with the fibre normalizations via a biholomorphism `ψ`,
- `L.lift t` preserves the smooth locus (both directions),
- `mfderiv (L.lift t)` maps vertical vectors to vertical vectors and intertwines the vertical
  complex structures `P.geom.j` and `d.family.geom.j`.
-/

set_option maxHeartbeats 800000 in
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

/-- A biholomorphism between compact Riemann surfaces has `ℂ`-linear real differential,
hence commutes with `NormalizingSurface.j`. -/
theorem mfderiv_complex_comm_I {N₁ N₂ : AN.NormalizingSurface}
    (ψ : N₁.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N₂.carrier)
    (z : N₁.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z (N₁.j z v) =
      N₂.j (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) := by
  have hψ_hol : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z :=
    ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hψ_real : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z :=
    (contMDiff_real_of_complex' ψ.contMDiff).mdifferentiableAt (by simp)
  let f : ℂ → ℂ := writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z ψ
  have hf_diff : DifferentiableAt ℂ f (extChartAt 𝓘(ℂ, ℂ) z z) := by
    have h : DifferentiableWithinAt ℂ f Set.univ (extChartAt 𝓘(ℂ, ℂ) z z) := by
      simpa [f, writtenInExtChartAt, extChartAt, DifferentiableWithinAtProp] using hψ_hol.2
    exact h.differentiableAt Filter.univ_mem
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z =
      (fderiv ℂ f (extChartAt 𝓘(ℂ, ℂ) z z)).restrictScalars ℝ := by
    rw [mfderiv, if_pos hψ_real]
    have hwr : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ψ = f := rfl
    have hpt : extChartAt 𝓘(ℝ, ℂ) z z = extChartAt 𝓘(ℂ, ℂ) z z := rfl
    rw [hwr, hpt, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact (hf_diff.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hmf]
  let vc : ℂ := v
  change fderiv ℂ f (extChartAt 𝓘(ℂ, ℂ) z z) (Complex.I • vc) =
    Complex.I • fderiv ℂ f (extChartAt 𝓘(ℂ, ℂ) z z) vc
  exact map_smul (fderiv ℂ f (extChartAt 𝓘(ℂ, ℂ) z z)) Complex.I vc

section RelabelFibre

variable {g n ℓ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {P : CurvePatch g (n + ℓ)} {d : ThickeningDatum g n atlas J}

/-- For `(b, t) ∈ L.domain` with all `t j` in the fibre over `b`, `L.lift t` lifts to a
biholomorphism between the fibre normalizations and preserves the smooth locus in both
directions. -/
theorem relabel_fibre_iso (L : Vertical.Relabelling P d)
    (b : P.B) (t : Fin d.r → P.T)
    (ht : ∀ j, P.F.proj (t j) = b) (hdom : (b, t) ∈ L.domain) :
    ∃ (m : d.M)
      (ψ : (P.geom.norm b).surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
            (d.family.geom.norm m).surface.carrier),
      (∀ z, L.lift t ((P.geom.norm b).ν z).val = ((d.family.geom.norm m).ν (ψ z)).val) ∧
      (∀ z, ((P.geom.norm b).ν z).val ∈
          P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) ↔
        ((d.family.geom.norm m).ν (ψ z)).val ∈ d.family.regular) := by
  let y : Fin d.r → (P.obj b).val.curve.C := fun j => (P.realise b).symm ⟨t j, ht j⟩
  have hlist : Vertical.listPoints P b y = t := by
    ext j
    simp [Vertical.listPoints, y]
  have hdom' : (b, Vertical.listPoints P b y) ∈ L.domain := hlist.symm ▸ hdom
  obtain ⟨h, m, σ, e, he⟩ := L.classifies b y hdom'
  rw [hlist] at he
  let ψ : (P.geom.norm b).surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (d.family.geom.norm m).surface.carrier :=
    ((P.norm b).symm.trans e.lift).trans (d.family.norm m)
  have hcomm : ∀ z, L.lift t ((P.geom.norm b).ν z).val =
      ((d.family.geom.norm m).ν (ψ z)).val := by
    intro z
    let u := (P.norm b).symm z
    have hu : P.norm b u = z := (P.norm b).apply_symm_apply z
    have h1 : (P.geom.norm b).ν z = P.realise b ((P.obj b).val.curve.ν u) := by
      rw [P.descent b u, hu]
    rw [h1, he]
    have h2 : e.hom ((P.obj b).val.curve.ν u) = (d.family.obj m).val.curve.ν (e.lift u) :=
      e.hom_ν u
    rw [h2, d.family.descent m (e.lift u)]
    rfl
  have hν_eq_iff : ∀ z₁ z₂,
      (P.geom.norm b).ν z₁ = (P.geom.norm b).ν z₂ ↔
      (d.family.geom.norm m).ν (ψ z₁) = (d.family.geom.norm m).ν (ψ z₂) := by
    intro z₁ z₂
    constructor
    · intro hν
      apply Subtype.ext
      rw [← hcomm z₁, ← hcomm z₂, hν]
    · intro hν
      let u₁ := (P.norm b).symm z₁
      let u₂ := (P.norm b).symm z₂
      have h1 : (P.geom.norm b).ν z₁ = P.realise b ((P.obj b).val.curve.ν u₁) := by
        rw [P.descent b u₁, (P.norm b).apply_symm_apply]
      have h2 : (P.geom.norm b).ν z₂ = P.realise b ((P.obj b).val.curve.ν u₂) := by
        rw [P.descent b u₂, (P.norm b).apply_symm_apply]
      rw [h1, h2]
      congr 1
      apply e.hom.injective
      apply (d.family.realise m).injective
      have he1 : e.hom ((P.obj b).val.curve.ν u₁) = (d.family.obj m).val.curve.ν (e.lift u₁) :=
        e.hom_ν u₁
      have he2 : e.hom ((P.obj b).val.curve.ν u₂) = (d.family.obj m).val.curve.ν (e.lift u₂) :=
        e.hom_ν u₂
      rw [he1, he2, d.family.descent m (e.lift u₁), d.family.descent m (e.lift u₂)]
      exact hν
  refine ⟨m, ψ, hcomm, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · by_contra hnot
    obtain ⟨w₁, w₂, hne, htwo⟩ := (d.family.geom.norm m).two_lifts ((d.family.geom.norm m).ν (ψ z)) hnot
    have hw₁ : (d.family.geom.norm m).ν w₁ = (d.family.geom.norm m).ν (ψ z) := (htwo w₁).mpr (Or.inl rfl)
    have hw₂ : (d.family.geom.norm m).ν w₂ = (d.family.geom.norm m).ν (ψ z) := (htwo w₂).mpr (Or.inr rfl)
    have hz₁ : (P.geom.norm b).ν (ψ.symm w₁) = (P.geom.norm b).ν z :=
      (hν_eq_iff _ _).mpr (by simpa using hw₁)
    have hz₂ : (P.geom.norm b).ν (ψ.symm w₂) = (P.geom.norm b).ν z :=
      (hν_eq_iff _ _).mpr (by simpa using hw₂)
    have h1 := (P.geom.norm b).unique_lift z (ψ.symm w₁) hz hz₁.symm
    have h2 := (P.geom.norm b).unique_lift z (ψ.symm w₂) hz hz₂.symm
    exact hne (ψ.symm.injective (h1.symm.trans h2))
  · by_contra hnot
    obtain ⟨z₁, z₂, hne, htwo⟩ := (P.geom.norm b).two_lifts ((P.geom.norm b).ν z) hnot
    have hz₁ : (P.geom.norm b).ν z₁ = (P.geom.norm b).ν z := (htwo z₁).mpr (Or.inl rfl)
    have hz₂ : (P.geom.norm b).ν z₂ = (P.geom.norm b).ν z := (htwo z₂).mpr (Or.inr rfl)
    have hw₁ : (d.family.geom.norm m).ν (ψ z₁) = (d.family.geom.norm m).ν (ψ z) :=
      (hν_eq_iff _ _).mp hz₁
    have hw₂ : (d.family.geom.norm m).ν (ψ z₂) = (d.family.geom.norm m).ν (ψ z) :=
      (hν_eq_iff _ _).mp hz₂
    have h1 := (d.family.geom.norm m).unique_lift (ψ z) (ψ z₁) hz hw₁.symm
    have h2 := (d.family.geom.norm m).unique_lift (ψ z) (ψ z₂) hz hw₂.symm
    exact hne (ψ.injective (h1.symm.trans h2))

/-- For fixed `t` with `(P.F.proj c, t) ∈ L.domain`, `L.lift t` is smooth at `c`. -/
theorem relabel_smooth_at (L : Vertical.Relabelling P d)
    (hL_open : ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun q : (Fin d.r → P.T) × P.T => L.lift q.1 q.2)
      {q | (P.F.proj q.2, q.1) ∈ L.domain})
    (t : Fin d.r → P.T) (c : P.T) (hdom : (P.F.proj c, t) ∈ L.domain) :
    ContMDiffAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) ∞ (L.lift t) c := by
  let U : Set P.T := {x | (P.F.proj x, t) ∈ L.domain}
  have hU_open : IsOpen U :=
    L.isOpen.preimage (P.F.proj_continuous.prod_mk continuous_const)
  have hpair : ContMDiff 𝓘(ℝ, TotalModel g (n + ℓ))
      ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ))) ∞ (fun x : P.T => (t, x)) :=
    contMDiff_const.prod_mk contMDiff_id
  have hcomp : ContMDiffOn 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (L.lift t) U :=
    hL_open.comp hpair.contMDiffOn fun x hx => hx
  exact hcomp.contMDiffAt (hU_open.mem_nhds hdom)

/-- Smooth points map to regular points, vertical vectors map to vertical vectors, and
`mfderiv (L.lift t)` intertwines the vertical complex structures `P.geom.j` and `d.family.geom.j`. -/
theorem relabel_deriv_props (L : Vertical.Relabelling P d)
    (hL_open : ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun q : (Fin d.r → P.T) × P.T => L.lift q.1 q.2)
      {q | (P.F.proj q.2, q.1) ∈ L.domain})
    (b : P.B) (t : Fin d.r → P.T) (ht : ∀ j, P.F.proj (t j) = b)
    (hdom : (b, t) ∈ L.domain) (c : P.T) (hcb : P.F.proj c = b)
    (hc : c ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ))) :
    ∃ hreg : L.lift t c ∈ d.family.regular,
      (∀ v : P.F.vertical 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) c,
        mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t) c v.val ∈
          d.family.vertical (L.lift t c)) ∧
      (∀ (v : P.F.vertical 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) c)
         (hv : mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t) c v.val ∈
           d.family.vertical (L.lift t c)),
        mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t) c
          (P.geom.j c hc v).val =
        (d.family.geom.j (L.lift t c) hreg
          ⟨mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t) c v.val,
            hv⟩).val) := by
  obtain ⟨m, ψ, hcomm, hreg_iff⟩ := relabel_fibre_iso L b t ht hdom
  obtain ⟨z, hz⟩ := (P.geom.norm b).onto ⟨c, hcb⟩
  have hcz : ((P.geom.norm b).ν z).val = c := congrArg Subtype.val hz
  have hreg : L.lift t c ∈ d.family.regular := by
    rw [← hcz, hcomm z]
    exact (hreg_iff z).mp (hcz.symm ▸ hc)
  have hsm_at : MDifferentiableAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r))
      (L.lift t) c :=
    (relabel_smooth_at L hL_open t c (hcb.symm ▸ hdom)).mdifferentiableAt (by simp)
  have hcomp_deriv : ∀ u : TangentSpace 𝓘(ℝ, ℂ) z,
      mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t)
        ((P.geom.norm b).ν z).val (((P.geom.norm b).dν z u).val) =
      ((d.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z u)).val := by
    intro u
    have h1 := mfderiv_comp z (hcz ▸ hsm_at)
      ((P.geom.norm b).smooth.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp z ((d.family.geom.norm m).smooth.mdifferentiableAt (by simp))
      ((contMDiff_real_of_complex' ψ.contMDiff).mdifferentiableAt (by simp))
    have hfun : (L.lift t ∘ fun q => ((P.geom.norm b).ν q).val) =
        ((fun q => ((d.family.geom.norm m).ν q).val) ∘ ψ) := funext hcomm
    have h3 := congrArg (fun F => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r)) F z u) hfun
    dsimp only at h3
    rw [h1, h2] at h3
    exact h3
  refine ⟨hreg, ?_, ?_⟩
  · intro v
    obtain ⟨u, hu⟩ := (P.geom.norm b).spans z (hcz.symm ▸ hc) v.val (hcz.symm ▸ v.property)
    subst hcz
    have hvu : v.val = ((P.geom.norm b).dν z u).val := hu.symm
    change _ ∈ d.family.vertical (L.lift t ((P.geom.norm b).ν z).val)
    rw [hvu, hcomp_deriv u, hcomm z]
    exact ((d.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z u)).property
  · intro v hv
    obtain ⟨u, hu⟩ := (P.geom.norm b).spans z (hcz.symm ▸ hc) v.val (hcz.symm ▸ v.property)
    subst hcz
    have hv_eq : v = (P.geom.norm b).dν z u := Subtype.ext hu.symm
    subst hv_eq
    have hlhs : mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t)
        ((P.geom.norm b).ν z).val
        (P.geom.j ((P.geom.norm b).ν z).val hc ((P.geom.norm b).dν z u)).val =
      ((d.family.geom.norm m).dν (ψ z)
        ((d.family.geom.norm m).surface.j (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z u))).val := by
      rw [P.geom.compatible b z hc u, hcomp_deriv, mfderiv_complex_comm_I ψ z u]
    rw [hlhs]
    have hlc : L.lift t ((P.geom.norm b).ν z).val = ((d.family.geom.norm m).ν (ψ z)).val := hcomm z
    have hvec : mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + d.r)) (L.lift t)
        ((P.geom.norm b).ν z).val ((P.geom.norm b).dν z u).val =
      ((d.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z u)).val := hcomp_deriv u
    revert hreg hv hvec
    rw [hlc]
    intro hreg hv hvec
    have hcompat := congrArg Subtype.val
      (d.family.geom.compatible m (ψ z) hreg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z u))
    rw [← hcompat]
    exact congrArg (fun w => (d.family.geom.j ((d.family.geom.norm m).ν (ψ z)).val hreg w).val)
      (Subtype.ext hvec.symm)

end RelabelFibre

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
