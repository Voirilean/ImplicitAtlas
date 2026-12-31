import ImplicitAtlas.Specs.Full.GW.SliceFwdStages
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic

/-!
# Empty-Family Slice Solution Construction (`B = ∅`)

For `IsEmpty ι`, every slice solution `z : S.Solutions` defines a smooth `J`-holomorphic
map `solMap S z` on `solDomain S z := dropAux (S.P.obj z.val.base).val` representing `β`,
with compact graph in `S.P.T × X`. Given `mapStable`, it builds `buildStableMap` and
`buildEmpty` satisfying `S.Same` and center matching.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty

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

private lemma antilinearPart_eq_zero_congr {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)
    {S : AN.NormalizingSurface} {f₁ f₂ : S.carrier → X} (h : f₁ = f₂)
    (q : S.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    AN.antilinearPart (S.j q) (J.ac.endo (f₁ q)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f₁ q) v = 0 ↔
    AN.antilinearPart (S.j q) (J.ac.endo (f₂ q)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f₂ q) v = 0 := by
  subst h; rfl

private lemma antilinearPart_comp_biholo {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)
    {S₁ S₂ : AN.NormalizingSurface}
    (Φ : S₁.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ S₂.carrier)
    {f : S₂.carrier → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f)
    (q : S₁.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    AN.antilinearPart (S₁.j q) (J.ac.endo (f (Φ q)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ Φ) q) v =
    AN.antilinearPart (S₂.j (Φ q)) (J.ac.endo (f (Φ q)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (Φ q)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ q v) := by
  have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ q :=
    (contMDiff_real_of_complex Φ.contMDiff).mdifferentiable (by simp) q
  have hfdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (Φ q) :=
    hf.mdifferentiable (by simp) (Φ q)
  have hdu : ∀ w : TangentSpace 𝓘(ℝ, ℂ) q,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ Φ) q w =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (Φ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ q w) := by
    intro w
    rw [mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) q hfdiff hΦdiff]
    rfl
  unfold AN.antilinearPart
  rw [hdu v, hdu (S₁.j q v), mfderiv_real_of_biholo Φ q v]

section EmptyBuild

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {ι : Type} [Fintype ι] [IsEmpty ι] {α : ι → ThickeningDatum g n atlas J}
  {a : StableThickened J β α} (S : Slice a.val)

/-- Domain marked curve `dropAux (S.P.obj z.val.base).val` of a slice solution. -/
def solDomain (z : S.Solutions) : MarkedCurve g n :=
  dropAux (n := n) (r := S.stab.ℓ) (S.P.obj z.val.base).val

/-- Underlying map `u_z : (solDomain S z).curve.C → X` of a slice solution. -/
def solMap (z : S.Solutions) : (solDomain S z).curve.C → X :=
  fun c => z.val.map (S.P.realise z.val.base c)

omit [IsEmpty ι] in
lemma solMap_comp_norm (z : S.Solutions) (q : (solDomain S z).curve.N) :
    solMap S z ((solDomain S z).curve.ν q) =
      z.val.map ((S.P.geom.norm z.val.base).ν (S.P.norm z.val.base q)) := by
  unfold solMap solDomain
  exact congrArg z.val.map (S.P.descent z.val.base q)

omit [IsEmpty ι] in
lemma solMap_smooth (z : S.Solutions) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (solMap S z ∘ (solDomain S z).curve.ν) := by
  obtain ⟨_, hsm, _, _, _, _, _⟩ := z.property
  have hfun : solMap S z ∘ (solDomain S z).curve.ν =
      (z.val.map ∘ (S.P.geom.norm z.val.base).ν) ∘ (S.P.norm z.val.base) :=
    funext fun q => solMap_comp_norm S z q
  rw [hfun]
  exact hsm.comp (contMDiff_real_of_complex (S.P.norm z.val.base).contMDiff)

omit [IsEmpty ι] in
lemma solMap_pushes_class (z : S.Solutions) :
    (solDomain S z).curve.surface.PushesFundamentalClass
      (solMap S z ∘ (solDomain S z).curve.ν) β := by
  obtain ⟨_, _, ⟨hf, c, hc, hβ⟩, _, _, _, _⟩ := z.property
  let Φ := (S.P.norm z.val.base).symm
  have hfun : solMap S z ∘ (solDomain S z).curve.ν =
      (z.val.map ∘ (S.P.geom.norm z.val.base).ν) ∘ Φ.symm :=
    funext fun q => solMap_comp_norm S z q
  have hcont : Continuous (solMap S z ∘ (solDomain S z).curve.ν) := by
    rw [hfun]; exact hf.comp Φ.symm.continuous
  let Φc : C((S.P.geom.norm z.val.base).surface.carrier, (solDomain S z).curve.surface.carrier) :=
    ⟨Φ, Φ.continuous⟩
  refine ⟨hcont, AN.SingHom.homologyMap Φc 2 c,
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic.proved
      (S.P.geom.norm z.val.base).surface (solDomain S z).curve.surface Φ hc, ?_⟩
  let gmap : C((solDomain S z).curve.surface.carrier, X) :=
    ⟨solMap S z ∘ (solDomain S z).curve.ν, hcont⟩
  have hcomp : gmap.comp Φc = ⟨z.val.map ∘ (S.P.geom.norm z.val.base).ν, hf⟩ := by
    ext q
    show solMap S z ((solDomain S z).curve.ν (Φ q)) = z.val.map ((S.P.geom.norm z.val.base).ν q)
    rw [solMap_comp_norm S z (Φ q)]
    change z.val.map ((S.P.geom.norm z.val.base).ν (Φ.symm (Φ q))) = _
    rw [Φ.symm_apply_apply]
  have hpush : ∀ ch : AN.SingHom.Simplex 2 (S.P.geom.norm z.val.base).surface.carrier →₀ ℤ,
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
  rw [hmap_comp, hcomp]
  exact hβ

omit [IsEmpty ι] in
/-- The graph of any slice solution in `S.P.T × X` is compact. -/
lemma graph_isCompact (z : S.Solutions) : IsCompact (AN.GWTuple.graph z.val) := by
  obtain ⟨_, hsm, _, _, _, _, _⟩ := z.property
  let N := S.P.geom.norm z.val.base
  have hcont : Continuous (fun q : N.surface.carrier => ((N.ν q).1, z.val.map (N.ν q))) :=
    (continuous_subtype_val.comp N.continuous).prod_mk hsm.continuous
  have hrange : AN.GWTuple.graph z.val =
      Set.range (fun q : N.surface.carrier => ((N.ν q).1, z.val.map (N.ν q))) := by
    ext ⟨p, x⟩
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨q, rfl⟩ := N.onto c
      exact ⟨q, hc⟩
    · rintro ⟨q, hq⟩
      exact ⟨N.ν q, hq⟩
  rw [hrange]
  exact isCompact_range hcont

lemma solMap_holomorphic (hAss : S.Assembled) (z : S.Solutions) :
    IsHolomorphicOnNormalization J (solDomain S z).curve.surface (solDomain S z).curve.ν
      (solMap S z) := by
  refine ⟨solMap_smooth S z, fun q v => ?_⟩
  obtain ⟨hx, hsm, _, _, _, _, heq⟩ := z.property
  obtain ⟨χ, _, _, hχeq⟩ := hAss
  let Φ := S.P.norm z.val.base
  let q0 : (S.P.obj z.val.base).val.curve.surface.carrier := q
  let v0 : TangentSpace 𝓘(ℝ, ℂ) q0 := v
  let q1 : (S.P.geom.norm z.val.base).surface.carrier := Φ q0
  let w1 : TangentSpace 𝓘(ℝ, ℂ) q1 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ q0 v0
  have hfun : solMap S z ∘ (solDomain S z).curve.ν =
      (z.val.map ∘ (S.P.geom.norm z.val.base).ν) ∘ Φ :=
    funext fun q' => solMap_comp_norm S z q'
  have hpert : ∀ ht, S.input.perturbation.pullback z.val.param z.val.base
      (fun i => (z.val.pts i).1) ht q1
      (z.val.map ((S.input.geometry.norm z.val.base).ν q1)) w1 = 0 := fun ht => by
    change S.lam.pullback z.val.param z.val.base (fun i => (z.val.pts i).1) ht q1
      (z.val.map ((S.P.geom.norm z.val.base).ν q1)) w1 = 0
    rw [hχeq]
    simp only [Slice.sum, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
  have hres := heq q1 w1
  rw [AN.gwResidual_eq_zero_iff] at hres
  have hres := hres.trans (show _ = (0 : TangentSpace 𝓘(ℝ, E) _) by rw [hpert, neg_zero])
  unfold normalizedDbar curveDbar
  refine (antilinearPart_eq_zero_congr J hfun q v).mpr ?_
  dsimp only [solDomain, dropAux]
  exact (antilinearPart_comp_biholo J Φ hsm q0 v0).trans hres

/-- Construct the `StableMap J β g n` associated to a stable slice solution `z`. -/
def buildStableMap (hAss : S.Assembled) (z : S.Solutions)
    (hstab : mapStable (solDomain S z).curve.analyticAut (solDomain S z).mark (solMap S z)) :
    StableMap J β g n where
  domain := solDomain S z
  u := solMap S z
  hol := solMap_holomorphic S hAss z
  represents := solMap_pushes_class S z
  stable := hstab

/-- Construct the `StableThickened J β α` (for `IsEmpty ι`) associated to a stable slice solution. -/
def buildEmpty (hAss : S.Assembled) (z : S.Solutions)
    (hstab : mapStable (solDomain S z).curve.analyticAut (solDomain S z).mark (solMap S z)) :
    StableThickened J β α :=
  stableToEmpty (α := α) (buildStableMap S hAss z hstab)

lemma buildEmpty_same (hAss : S.Assembled) (z : S.Solutions)
    (hstab : mapStable (solDomain S z).curve.analyticAut (solDomain S z).mark (solMap S z)) :
    S.Same z (buildEmpty S hAss z hstab).classOf := by
  refine ⟨buildEmpty S hAss z hstab, rfl, MarkedCurve.Iso.refl _, ?_, fun _ => rfl,
    fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  funext i; exact isEmptyElim i

lemma buildEmpty_center (hAss : S.Assembled) (h : S.center.IsModuliPoint S.input)
    (hstab : mapStable (solDomain S ⟨S.center, h⟩).curve.analyticAut
      (solDomain S ⟨S.center, h⟩).mark (solMap S ⟨S.center, h⟩)) :
    (buildEmpty S hAss ⟨S.center, h⟩ hstab).classOf = a.classOf := by
  let e : MarkedCurve.Iso (solDomain S ⟨S.center, h⟩) a.val.domain :=
    { lift := S.iso.lift.symm
      hom := S.iso.hom.symm
      hom_ν := fun q => by
        apply S.iso.hom.injective
        have h1 : S.iso.hom (a.val.domain.curve.ν (S.iso.lift.symm q)) =
            (solDomain S ⟨S.center, h⟩).curve.ν (S.iso.lift (S.iso.lift.symm q)) :=
          S.iso.hom_ν (S.iso.lift.symm q)
        rw [S.iso.lift.apply_symm_apply] at h1
        exact (S.iso.hom.apply_symm_apply _).trans h1.symm
      hom_mark := fun i => by
        have hadd : (addMarks a.val.domain S.stab.ℓ S.stab.y S.stab.legal).mark
            (Fin.castAdd S.stab.ℓ i) = a.val.domain.mark i := by
          change Sum.elim a.val.domain.mark S.stab.y
            (finSumFinEquiv.symm (Fin.castAdd S.stab.ℓ i)) = a.val.domain.mark i
          have : finSumFinEquiv.symm (Fin.castAdd S.stab.ℓ i) = Sum.inl i := by
            apply finSumFinEquiv.injective; simp
          rw [this]; rfl
        apply S.iso.hom.injective
        have h1 : S.iso.hom ((addMarks a.val.domain S.stab.ℓ S.stab.y S.stab.legal).mark
            (Fin.castAdd S.stab.ℓ i)) = (solDomain S ⟨S.center, h⟩).mark i :=
          S.iso.hom_mark (Fin.castAdd S.stab.ℓ i)
        rw [hadd] at h1
        exact (S.iso.hom.apply_symm_apply _).trans h1.symm }
  exact Quotient.sound (s := thickenedSetoid J β α) ⟨{
    hom := e
    u_eq := fun z => by
      change S.center.map (S.P.realise S.s z) = a.val.u (S.iso.hom.symm z)
      simp [Slice.center]
    φ_eq := fun i => isEmptyElim i
    param_eq := fun i => isEmptyElim i }⟩

end EmptyBuild

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty
