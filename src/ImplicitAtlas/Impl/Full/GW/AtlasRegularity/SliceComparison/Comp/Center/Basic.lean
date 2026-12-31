import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic

/-!
# Proof of `XT3_GW_REG_SLICE_COMP_CENTER` (Pardon B.1.9 Center Matching)

Shows that for any assembled B.1 slice `S` around `a`, the canonical center tuple `S.center`
is a moduli point of `S.input` and satisfies `S.Same ⟨S.center, h⟩ a.classOf`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Center.Basic

set_option maxHeartbeats 1600000

private lemma mfderiv_real_of_biholo {S₁ S₂ : AN.NormalizingSurface}
    (φ : S₁.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ S₂.carrier)
    (q : S₁.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q (S₁.j q v) =
      S₂.j (φ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q v) := by
  have hC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q) :=
    (φ.contMDiff.mdifferentiable le_top q).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q).restrictScalars ℝ) :=
    ⟨hC.1, hC.2.restrictScalars ℝ⟩
  rw [hR.mfderiv]
  let vC : TangentSpace 𝓘(ℂ, ℂ) q := v
  exact map_smul (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ q) Complex.I vC

section CenterLemmas

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private lemma center_norm_eq {a : ThickenedMap J β α} (S : Slice a)
    (q : (S.P.geom.norm S.s).surface.carrier) :
    let Φ := S.iso.lift.trans (S.P.norm S.s)
    (S.P.geom.norm S.s).ν q =
      S.P.realise S.s (S.iso.hom (a.domain.curve.ν (Φ.symm q))) := by
  intro Φ
  have h1 : S.iso.hom (a.domain.curve.ν (Φ.symm q)) =
      (S.P.obj S.s).val.curve.ν (S.iso.lift (Φ.symm q)) := S.iso.hom_ν (Φ.symm q)
  have h2 : S.P.norm S.s (S.iso.lift (Φ.symm q)) = q := Φ.apply_symm_apply q
  rw [h1, S.P.descent S.s, h2]

private lemma center_map_comp_norm {a : ThickenedMap J β α} (S : Slice a)
    (q : (S.P.geom.norm S.s).surface.carrier) :
    let Φ := S.iso.lift.trans (S.P.norm S.s)
    S.center.map ((S.P.geom.norm S.s).ν q) = a.u (a.domain.curve.ν (Φ.symm q)) := by
  intro Φ
  rw [center_norm_eq S q]
  simp [Slice.center, Φ]

private lemma center_pts_index {a : ThickenedMap J β α} (S : Slice a) (i : ι) :
    (fun j => (S.center.pts (S.index ⟨i, j⟩)).val) =
      listPoints S.P S.s (fun j => S.iso.hom ((S.enumerate i).symm j).val) := by
  funext j
  dsimp only [Slice.center, listPoints]
  rw [S.index.symm_apply_apply]

private lemma center_pts_smooth {a : ThickenedMap J β α} (S : Slice a)
    (j : Fin (∑ i, (α i).r)) :
    (S.center.pts j).1 ∈ S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
  by_contra hns
  obtain ⟨q₁, q₂, hne, hlifts⟩ := (S.P.geom.norm S.s).two_lifts (S.center.pts j) hns
  let Φ := S.iso.lift.trans (S.P.norm S.s)
  have h1 : (S.P.geom.norm S.s).ν q₁ = S.center.pts j := (hlifts q₁).mpr (Or.inl rfl)
  have h2 : (S.P.geom.norm S.s).ν q₂ = S.center.pts j := (hlifts q₂).mpr (Or.inr rfl)
  rw [center_norm_eq S q₁] at h1
  rw [center_norm_eq S q₂] at h2
  let t := S.index.symm j
  have hc1 : a.domain.curve.ν (Φ.symm q₁) = ((S.enumerate t.1).symm t.2).val :=
    S.iso.hom.injective ((S.P.realise S.s).injective h1)
  have hc2 : a.domain.curve.ν (Φ.symm q₂) = ((S.enumerate t.1).symm t.2).val :=
    S.iso.hom.injective ((S.P.realise S.s).injective h2)
  have hspec : ((S.enumerate t.1).symm t.2).val ∉ specialPoints a.domain :=
    ((a.incident t.1).2.2.1 _ ((S.enumerate t.1).symm t.2).property).1
  exact hspec (Or.inl ⟨Φ.symm q₁, Φ.symm q₂, fun heq => hne (Φ.symm.injective heq), hc1, hc2⟩)

private lemma center_pushes_class {a : ThickenedMap J β α} (S : Slice a) :
    (S.P.geom.norm S.s).surface.PushesFundamentalClass
      (fun z => S.center.map ((S.P.geom.norm S.s).ν z)) β := by
  let Φ : a.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (S.P.geom.norm S.s).surface.carrier :=
    S.iso.lift.trans (S.P.norm S.s)
  obtain ⟨hf, c, hc, hβ⟩ := a.represents
  have hfun : (fun z => S.center.map ((S.P.geom.norm S.s).ν z)) =
      (a.u ∘ a.domain.curve.ν) ∘ Φ.symm :=
    funext fun q => center_map_comp_norm S q
  have hcont : Continuous (fun z => S.center.map ((S.P.geom.norm S.s).ν z)) := by
    rw [hfun]
    exact hf.comp Φ.symm.continuous
  let Φc : C(a.domain.curve.surface.carrier, (S.P.geom.norm S.s).surface.carrier) :=
    ⟨Φ, Φ.continuous⟩
  refine ⟨hcont, AN.SingHom.homologyMap Φc 2 c,
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic.proved
      a.domain.curve.surface (S.P.geom.norm S.s).surface Φ hc, ?_⟩
  let gmap : C((S.P.geom.norm S.s).surface.carrier, X) :=
    ⟨fun z => S.center.map ((S.P.geom.norm S.s).ν z), hcont⟩
  have hcomp : gmap.comp Φc = ⟨a.u ∘ a.domain.curve.ν, hf⟩ := by
    ext z
    show S.center.map ((S.P.geom.norm S.s).ν (Φ z)) = a.u (a.domain.curve.ν z)
    rw [center_map_comp_norm S (Φ z)]
    change a.u (a.domain.curve.ν (Φ.symm (Φ z))) = a.u (a.domain.curve.ν z)
    rw [Φ.symm_apply_apply]
  have hpush : ∀ ch : AN.SingHom.Simplex 2 a.domain.curve.surface.carrier →₀ ℤ,
      AN.SingHom.pushChain gmap 2 (AN.SingHom.pushChain Φc 2 ch) =
        AN.SingHom.pushChain (gmap.comp Φc) 2 ch := fun ch => by
    induction ch using Finsupp.induction_linear with
    | h0 => simp only [map_zero]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsingle σ m =>
      rw [AN.SingHom.pushChain_single, AN.SingHom.pushChain_single, AN.SingHom.pushChain_single,
        ContinuousMap.comp_assoc]
  have hmap_comp :
      AN.SingHom.homologyMap gmap 2 (AN.SingHom.homologyMap Φc 2 c) =
        AN.SingHom.homologyMap (gmap.comp Φc) 2 c := by
    obtain ⟨⟨ch, hch⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (hpush ch))
  rw [hmap_comp, hcomp, hβ]

private lemma center_equation {a : ThickenedMap J β α} (S : Slice a) (hAssem : S.Assembled)
    (hx : ∀ j, (S.center.pts j).1 ∈ S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))) :
    S.center.Equation S.input hx := by
  let Φ : a.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (S.P.geom.norm S.s).surface.carrier :=
    S.iso.lift.trans (S.P.norm S.s)
  obtain ⟨χ, hχ1, _, hχeq⟩ := hAssem
  have hχcenter : χ (S.s, fun j => (S.center.pts j).val) = 1 := hχ1.self_of_nhds
  intro q v
  let z : a.domain.curve.surface.carrier := Φ.symm q
  let dΦ : TangentSpace 𝓘(ℝ, ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q
  let v₀ : TangentSpace 𝓘(ℝ, ℂ) z := dΦ v
  have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q :=
    (contMDiff_real_of_complex Φ.symm.contMDiff).mdifferentiable (by simp) q
  have hudiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z :=
    a.smooth.mdifferentiable (by simp) z
  have hmap_eq : (fun q' => S.center.map ((S.P.geom.norm S.s).ν q')) =
      (a.u ∘ a.domain.curve.ν) ∘ Φ.symm :=
    funext fun q' => center_map_comp_norm S q'
  have hval_eq : S.center.map ((S.P.geom.norm S.s).ν q) = a.u (a.domain.curve.ν z) :=
    center_map_comp_norm S q
  have hdu : ∀ w : TangentSpace 𝓘(ℝ, ℂ) q,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => S.center.map ((S.P.geom.norm S.s).ν q')) q w =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z (dΦ w) := by
    intro w
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) q hudiff hΦdiff
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => S.center.map ((S.P.geom.norm S.s).ν q')) q =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((a.u ∘ a.domain.curve.ν) ∘ Φ.symm) q := by rw [hmap_eq]
    rw [hcomp, hc]
    rfl
  have hdbar : AN.antilinearPart ((S.P.geom.norm S.s).surface.j q)
      (⇑(J.ac.endo (S.center.map ((S.P.geom.norm S.s).ν q))))
      (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => S.center.map ((S.P.geom.norm S.s).ν q')) q)) v =
      normalizedDbar J a.domain.curve.surface a.domain.curve.ν a.u z v₀ := by
    unfold normalizedDbar curveDbar AN.antilinearPart
    rw [hdu v, hdu ((S.P.geom.norm S.s).surface.j q v), mfderiv_real_of_biholo Φ.symm q v]
    have hJ : (J.ac.endo (S.center.map ((S.P.geom.norm S.s).ν q))) =
        (J.ac.endo (a.u (a.domain.curve.ν z))) := by rw [hval_eq]
    rw [hJ]
    rfl
  have hpert :
      S.lam.pullback S.center.param S.s (fun j => (S.center.pts j).1)
        (fun j => ⟨hx j, (S.center.pts j).2⟩) q (S.center.map ((S.P.geom.norm S.s).ν q)) v =
      ∑ i, (α i).pulledForm a.domain a.u (a.φ i) (a.param i) z v₀ := by
    rw [hχeq, hχcenter, one_smul]
    unfold Slice.sum
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Slice.term ThickeningDatum.pulledForm
    have hlift_eq : (fun q' => S.lifting (fun j => (S.center.pts j).val) i
        ((S.P.geom.norm S.s).ν q').val) =
        (fun z' : a.domain.curve.surface.carrier => a.φ i (a.domain.curve.ν z')) ∘ Φ.symm := by
      funext q'
      simp only [Function.comp_apply, Slice.lifting]
      rw [center_norm_eq S q', center_pts_index S i]
      exact (S.central i).2 (a.domain.curve.ν (Φ.symm q'))
    have hφdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
        (fun z' : a.domain.curve.surface.carrier => a.φ i (a.domain.curve.ν z')) z :=
      (a.identifies i).contMDiff_comp.mdifferentiable (by simp) z
    have hfc : S.lifting (fun j => (S.center.pts j).val) i ((S.P.geom.norm S.s).ν q).val =
        a.φ i (a.domain.curve.ν z) := congrFun hlift_eq q
    have hdw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
        (fun q' => S.lifting (fun j => (S.center.pts j).val) i ((S.P.geom.norm S.s).ν q').val) q v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
          (fun z' : a.domain.curve.surface.carrier => a.φ i (a.domain.curve.ν z')) z v₀ := by
      rw [hlift_eq, mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (I'' := 𝓘(ℝ, TotalModel g (n + (α i).r))) q hφdiff hΦdiff]
      rfl
    have hparam : S.coeff S.center.param i = a.param i :=
      congrFun (LinearEquiv.apply_symm_apply S.coeff a.param) i
    open Classical in
    have hcong : ∀ {y₁ y₂} (_ : y₁ = y₂)
        {w₁ : TangentSpace 𝓘(ℝ, TotalModel g (n + (α i).r)) y₁}
        {w₂ : TangentSpace 𝓘(ℝ, TotalModel g (n + (α i).r)) y₂}
        (_ : HEq w₁ w₂) {x₁ x₂ : X} (_ : x₁ = x₂),
        (if h : y₁ ∈ (α i).family.regular ∧ w₁ ∈ (α i).family.vertical y₁ then
          (α i).lam (a.param i) ((α i).family.atRegular y₁ h.1) x₁ ⟨w₁, h.2⟩
        else 0) =
        (if h : y₂ ∈ (α i).family.regular ∧ w₂ ∈ (α i).family.vertical y₂ then
          (α i).lam (a.param i) ((α i).family.atRegular y₂ h.1) x₂ ⟨w₂, h.2⟩
        else 0) := by
      rintro y₁ _ rfl w₁ _ hw x₁ _ rfl
      cases eq_of_heq hw; rfl
    rw [hparam]
    exact hcong hfc (heq_of_eq hdw) hval_eq
  change AN.antilinearPart ((S.P.geom.norm S.s).surface.j q)
      (⇑(J.ac.endo (S.center.map ((S.P.geom.norm S.s).ν q))))
      (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q' => S.center.map ((S.P.geom.norm S.s).ν q')) q)) v +
    S.lam.pullback S.center.param S.s (fun j => (S.center.pts j).1)
      (fun j => ⟨hx j, (S.center.pts j).2⟩) q (S.center.map ((S.P.geom.norm S.s).ν q)) v = 0
  rw [hdbar, hpert]
  simpa [GW.residual, ThickeningDatum.pulled, Finset.sum_apply] using
    congrFun (congrFun a.equation z) v₀

private lemma center_isModuliPoint {a : ThickenedMap J β α} (S : Slice a) (hAssem : S.Assembled) :
    S.center.IsModuliPoint S.input := by
  let Φ : a.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (S.P.geom.norm S.s).surface.carrier :=
    S.iso.lift.trans (S.P.norm S.s)
  refine ⟨center_pts_smooth S, ?_, center_pushes_class S, ?_, ?_, ?_,
    center_equation S hAssem (center_pts_smooth S)⟩
  · have hfun : S.center.map ∘ (S.P.geom.norm S.s).ν = (a.u ∘ a.domain.curve.ν) ∘ Φ.symm :=
      funext fun q => center_map_comp_norm S q
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (S.center.map ∘ (S.P.geom.norm S.s).ν)
    rw [hfun]
    exact a.smooth.comp (contMDiff_real_of_complex Φ.symm.contMDiff)
  · intro i
    have hmk : (⟨S.P.F.mark (Fin.natAdd n i) S.s, S.P.F.mark_section _ _⟩ :
        S.P.F.fibre S.s) = S.P.realise S.s ((S.P.obj S.s).val.mark (Fin.natAdd n i)) :=
      Subtype.ext (S.P.mark S.s (Fin.natAdd n i)).symm
    change S.center.map ⟨S.P.F.mark (Fin.natAdd n i) S.s, S.P.F.mark_section _ _⟩ ∈
      S.stab.D.interior
    rw [hmk]
    have hadd : (addMarks a.domain S.stab.ℓ S.stab.y S.stab.legal).mark (Fin.natAdd n i) =
        S.stab.y i := by
      change Sum.elim a.domain.mark S.stab.y (finSumFinEquiv.symm (Fin.natAdd n i)) = S.stab.y i
      have : finSumFinEquiv.symm (Fin.natAdd n i) = Sum.inr i := by
        apply finSumFinEquiv.injective; simp
      rw [this]; rfl
    have hiso : (S.P.obj S.s).val.mark (Fin.natAdd n i) = S.iso.hom (S.stab.y i) := by
      rw [← hadd]; exact (S.iso.hom_mark (Fin.natAdd n i)).symm
    rw [hiso]
    simpa [Slice.center] using S.stab.hits i
  · intro j
    let t := S.index.symm j
    have hval : S.center.map (S.center.pts j) = a.u ((S.enumerate t.1).symm t.2).val := by
      simp [Slice.center, t]
    rw [hval]
    refine ⟨((S.enumerate t.1).symm t.2).property, ?_⟩
    intro hbd
    have hempty : a.u ⁻¹' (α t.1).D.bdry = ∅ := (a.incident t.1).2.1
    have hmem : ((S.enumerate t.1).symm t.2).val ∈ a.u ⁻¹' (α t.1).D.bdry := hbd
    rw [hempty] at hmem
    exact hmem
  · intro j
    let t := S.index.symm j
    let c : a.domain.curve.C := ((S.enumerate t.1).symm t.2).val
    let q : (S.P.geom.norm S.s).surface.carrier := Φ (branchAt a.domain c)
    refine ⟨q, ?_, ?_⟩
    · change (S.P.geom.norm S.s).ν q = S.center.pts j
      rw [center_norm_eq S q]
      change S.P.realise S.s (S.iso.hom (a.domain.curve.ν (Φ.symm (Φ (branchAt a.domain c))))) = _
      rw [Φ.symm_apply_apply, branchAt_spec]
      rfl
    · unfold AN.IsTransverseAt
      have hmap_eq : (fun q' => S.center.map ((S.P.geom.norm S.s).ν q')) =
          (a.u ∘ a.domain.curve.ν) ∘ Φ.symm :=
        funext fun q' => center_map_comp_norm S q'
      have hval_q : S.center.map ((S.P.geom.norm S.s).ν q) = a.u c := by
        rw [center_map_comp_norm S q]
        change a.u (a.domain.curve.ν (Φ.symm (Φ (branchAt a.domain c)))) = a.u c
        rw [Φ.symm_apply_apply, branchAt_spec]
      have hsurj_norm : Function.Surjective (normalDerivative (α t.1).D a.domain a.u c) :=
        ((a.incident t.1).2.2.1 c ((S.enumerate t.1).symm t.2).property).2
      have hrange_c : LinearMap.range (curveDerivative a.domain a.u c) ⊔
          (α t.1).D.tangent (a.u c) = ⊤ :=
        (normalDerivative_surjective_iff (α t.1).D a.domain a.u c).mp hsurj_norm
      have hΦsymm_q : Φ.symm q = branchAt a.domain c := Φ.symm_apply_apply _
      have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q :=
        (contMDiff_real_of_complex Φ.symm.contMDiff).mdifferentiable (by simp) q
      have hΦdiff' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (branchAt a.domain c) :=
        (contMDiff_real_of_complex Φ.contMDiff).mdifferentiable (by simp) _
      have hudiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) (Φ.symm q) :=
        a.smooth.mdifferentiable (by simp) _
      have hdΦ_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q) := by
        intro w
        refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (branchAt a.domain c) w, ?_⟩
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (branchAt a.domain c) hΦdiff hΦdiff'
        have hid : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
        rw [hid, mfderiv_id] at hc
        exact congrArg (fun f : TangentSpace 𝓘(ℝ, ℂ) (branchAt a.domain c) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) (branchAt a.domain c) => f w) hc.symm
      dsimp only [Slice.input, Slice.center]
      rw [show (fun q' => a.u (S.iso.hom.symm ((S.P.realise S.s).symm ((S.P.geom.norm S.s).ν q')))) =
          (a.u ∘ a.domain.curve.ν) ∘ Φ.symm from hmap_eq,
        show a.u (S.iso.hom.symm ((S.P.realise S.s).symm ((S.P.geom.norm S.s).ν q))) = a.u c from hval_q]
      apply top_unique
      rw [← hrange_c]
      refine sup_le ?_ le_sup_right
      rintro y ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := hdΦ_surj w
      refine Submodule.mem_sup_left ⟨v, ?_⟩
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) q hudiff hΦdiff
      have hcast : curveDerivative a.domain a.u c w =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) (branchAt a.domain c) w := by
        simp [curveDerivative]; rfl
      rw [hcast, hcomp]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) (Φ.symm q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q v) = _
      rw [hv]
      have hmf : ∀ {b₁ b₂ : a.domain.curve.surface.carrier} (_ : b₁ = b₂) (u : ℂ),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) b₁ u =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) b₂ u := by
        rintro b₁ _ rfl u; rfl
      exact hmf hΦsymm_q w

private lemma center_same (a : StableThickened J β α) (S : Slice a.val)
    (h : S.center.IsModuliPoint S.input) : S.Same ⟨S.center, h⟩ a.classOf := by
  let e : MarkedCurve.Iso a.val.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj S.s).val) :=
    { lift := S.iso.lift
      hom := S.iso.hom
      hom_ν := S.iso.hom_ν
      hom_mark := fun i => by
        have hadd : (addMarks a.val.domain S.stab.ℓ S.stab.y S.stab.legal).mark
            (Fin.castAdd S.stab.ℓ i) = a.val.domain.mark i := by
          change Sum.elim a.val.domain.mark S.stab.y
            (finSumFinEquiv.symm (Fin.castAdd S.stab.ℓ i)) = a.val.domain.mark i
          have : finSumFinEquiv.symm (Fin.castAdd S.stab.ℓ i) = Sum.inl i := by
            apply finSumFinEquiv.injective; simp
          rw [this]; rfl
        rw [← hadd]
        exact S.iso.hom_mark (Fin.castAdd S.stab.ℓ i) }
  refine ⟨a, rfl, e, LinearEquiv.apply_symm_apply S.coeff a.val.param, ?_, ?_, ?_⟩
  · intro z
    simp only [Slice.center, e, Homeomorph.symm_apply_apply]
    exact congrArg a.val.u (S.iso.hom.symm_apply_apply z)
  · intro i
    rw [center_pts_index S i]
    exact (S.central i).1
  · intro i z
    change (S.lift i).lift (fun j => (S.center.pts (S.index ⟨i, j⟩)).val)
      (S.P.realise S.s (S.iso.hom z)).val = a.val.φ i z
    rw [center_pts_index S i]
    exact (S.central i).2 z

end CenterLemmas

theorem proved : ImplicitAtlas.Full.GW.SliceHomeoStages.SliceHomeoCenter := by
  intro E X _ _ _ _ M atlas J β D g n _ _ Idx _ data _ _ _ _ _ _ _ _ _ _ a _ _ S hAssem _
  exact ⟨center_isModuliPoint S hAssem, fun h => center_same a S h⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Center.Basic
