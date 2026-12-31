import ImplicitAtlas.Specs.Full.GW.SliceFwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist

/-!
# Algebraic Reduction and Separation Openness for `SliceFwdIncidence`

Given a solution `t : S.Solutions` whose `i`-th divisor points are distinct, avoid the original
`n` marks, and exhaust `u_t ⁻¹' D_i.carrier`, proves all three incidence conclusions of
`SliceFwdIncidence`. Also proves that injectivity and mark avoidance hold on an open
neighborhood of `⟨S.center, h⟩` in `S.Solutions`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist
  (eventually_ne_of_tendsto curveDerivative_apply)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Reduction

set_option maxHeartbeats 800000

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

/-- Smoothness of `u_t` on `(dropAux (S.P.obj b).val).curve` from `FibreNormalization.IsSmooth`. -/
lemma isSmooth_on_curve (t : S.Solutions) :
    (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.IsSmooth 𝓘(ℝ, V)
      (fun z => t.val.map (S.P.realise t.val.base z)) := by
  obtain ⟨_, hsm, _⟩ := t.property
  have hfun : (fun z => t.val.map (S.P.realise t.val.base z)) ∘
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.ν =
      (fun q => t.val.map ((S.P.geom.norm t.val.base).ν q)) ∘ S.P.norm t.val.base := by
    funext w
    change t.val.map (S.P.realise t.val.base ((S.P.obj t.val.base).val.curve.ν w)) =
      t.val.map ((S.P.geom.norm t.val.base).ν (S.P.norm t.val.base w))
    rw [S.P.descent t.val.base w]
  show ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞
    ((fun z => t.val.map (S.P.realise t.val.base z)) ∘
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.ν)
  rw [hfun]
  exact hsm.comp (contMDiff_real_of_complex (S.P.norm t.val.base).contMDiff)

/-- A point `z` of `(S.P.obj b).val.curve.C` whose image in `S.P.T` lies in `smoothLocus`
is not a node. -/
lemma not_mem_nodes_of_smoothLocus (b : S.P.B) (z : (S.P.obj b).val.curve.C)
    (hsm : (S.P.realise b z).1 ∈ S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))) :
    z ∉ (S.P.obj b).val.curve.nodes := by
  rintro ⟨w₁, w₂, hne, h1, h2⟩
  have hν1 : (S.P.geom.norm b).ν (S.P.norm b w₁) = S.P.realise b z := by
    rw [← S.P.descent b w₁, h1]
  have hν2 : (S.P.geom.norm b).ν (S.P.norm b w₂) = S.P.realise b z := by
    rw [← S.P.descent b w₂, h2]
  have heq : S.P.norm b w₁ = S.P.norm b w₂ :=
    (S.P.geom.norm b).unique_lift _ _ (by rw [hν1]; exact hsm) (hν1.trans hν2.symm)
  exact hne ((S.P.norm b).injective heq)

/-- Transversality on `(S.P.geom.norm b).surface` transfers to `normalDerivative` on
`(dropAux (S.P.obj b).val)`. -/
lemma normalDerivative_surjective_of_transverse (t : S.Solutions) (i : ι) (j : Fin (α i).r)
    (hnot_spec : (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩)) ∉
      specialPoints (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)) :
    let A := dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val
    let u := fun z => t.val.map (S.P.realise t.val.base z)
    Function.Surjective (normalDerivative (α i).D A u
      ((S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩)))) := by
  intro A u
  obtain ⟨hx, hsm, _, _, _, htr_all, _⟩ := t.property
  let k := S.index ⟨i, j⟩
  let z₀ : A.curve.C := (S.P.realise t.val.base).symm (t.val.pts k)
  obtain ⟨q₀, hq₀, htr⟩ := htr_all k
  change (S.P.geom.norm t.val.base).ν q₀ = t.val.pts k at hq₀
  have hDi : (S.input.Dpt k) = (α i).D.toCodimTwoSubmanifold := by
    change (α (S.index.symm (S.index ⟨i, j⟩)).1).D.toCodimTwoSubmanifold = _
    rw [S.index.symm_apply_apply]
  rw [hDi] at htr
  let Φ := S.P.norm t.val.base
  let w₀ : A.curve.N := Φ.symm q₀
  have hνw₀ : A.curve.ν w₀ = z₀ := by
    apply (S.P.realise t.val.base).injective
    change S.P.realise t.val.base ((S.P.obj t.val.base).val.curve.ν (Φ.symm q₀)) =
      S.P.realise t.val.base ((S.P.realise t.val.base).symm (t.val.pts k))
    rw [S.P.descent t.val.base, Φ.apply_symm_apply, hq₀, Homeomorph.apply_symm_apply]
  have hbr : branchAt A z₀ = w₀ := branchAt_unique A z₀ hnot_spec w₀ hνw₀
  let f : (S.P.geom.norm t.val.base).surface.carrier → X :=
    fun q => t.val.map ((S.P.geom.norm t.val.base).ν q)
  have hcomp : u ∘ A.curve.ν = f ∘ Φ := by
    funext w
    change t.val.map (S.P.realise t.val.base ((S.P.obj t.val.base).val.curve.ν w)) =
      t.val.map ((S.P.geom.norm t.val.base).ν (Φ w))
    rw [S.P.descent t.val.base w]
  have hval : f q₀ = u z₀ := by
    show t.val.map ((S.P.geom.norm t.val.base).ν q₀) =
      t.val.map (S.P.realise t.val.base ((S.P.realise t.val.base).symm (t.val.pts k)))
    rw [hq₀, Homeomorph.apply_symm_apply]
  rw [normalDerivative_surjective_iff]
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f q₀).toLinearMap ≤
      LinearMap.range (curveDerivative (V := V) A u z₀) := by
    rintro y ⟨v, rfl⟩
    let Φ_R : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ := contMDiff_real_of_complex Φ.contMDiff
    let Φs_R : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm := contMDiff_real_of_complex Φ.symm.contMDiff
    have hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w₀ := (Φ_R w₀).mdifferentiableAt (by decide)
    have hΦsd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q₀ :=
      (Φs_R q₀).mdifferentiableAt (by decide)
    have hinv : (Φ ∘ Φ.symm) = id := funext Φ.apply_symm_apply
    have hcid := mfderiv_comp q₀ (by simpa [w₀] using hΦd) hΦsd
    rw [hinv, mfderiv_id] at hcid
    let v' : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q₀ v
    have hv' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w₀ v' = v := by
      simpa [w₀, v'] using (DFunLike.congr_fun hcid v).symm
    have hΦw₀ : Φ w₀ = q₀ := Φ.apply_symm_apply q₀
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f (Φ w₀) :=
      (hsm (Φ w₀)).mdifferentiableAt (by decide)
    have hchain := mfderiv_comp w₀ hmd hΦd
    refine ⟨v', ?_⟩
    rw [curveDerivative_apply, hbr, hcomp]
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (f ∘ Φ) w₀ v' : V) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f (Φ w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w₀ v') := by
      rw [hchain]; rfl
    have h2 : ∀ q₁ q₂ : (S.P.geom.norm t.val.base).surface.carrier, q₁ = q₂ →
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f q₁ v : V) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f q₂ v := by
      rintro q₁ _ rfl; rfl
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f (Φ w₀)) hv').trans (h2 (Φ w₀) q₀ hΦw₀))
  have htr' : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f q₀).toLinearMap ⊔
      (α i).D.tangent (u z₀) = ⊤ := by
    rw [← hval]
    exact htr
  exact top_le_iff.1 (htr'.ge.trans (sup_le_sup_right hrange _))

/-- If `t : S.Solutions` has distinct `i`-th divisor points avoiding the original `n` marks and
exhausting `u_t ⁻¹' (α i).D.carrier`, then all three conclusions of `SliceFwdIncidence` hold for `i`. -/
theorem incidence_of_exact_cover (t : S.Solutions) (i : ι)
    (hinj : Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩)))
    (hmark : ∀ j (m : Fin n),
      (t.val.pts (S.index ⟨i, j⟩)).1 ≠ S.P.F.mark (Fin.castAdd S.stab.ℓ m) t.val.base)
    (hcov : ∀ q : S.P.F.fibre t.val.base,
      t.val.map q ∈ (α i).D.carrier → ∃ j : Fin (α i).r, q = t.val.pts (S.index ⟨i, j⟩)) :
    (α i).incident
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (fun z => t.val.map (S.P.realise t.val.base z)) ∧
    Set.range (fun j : Fin (α i).r =>
      (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) =
      (fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (α i).D.carrier ∧
    Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩)) := by
  let A := dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val
  let u := fun z => t.val.map (S.P.realise t.val.base z)
  obtain ⟨hx, _, _, _, hpts_int, _, _⟩ := t.property
  have hhit : ∀ j : Fin (α i).r,
      u ((S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) ∈
        (α i).D.toCodimTwoSubmanifold.interior := by
    intro j
    have h1 := hpts_int (S.index ⟨i, j⟩)
    have hDi : S.input.Dpt (S.index ⟨i, j⟩) = (α i).D.toCodimTwoSubmanifold := by
      change (α (S.index.symm (S.index ⟨i, j⟩)).1).D.toCodimTwoSubmanifold = _
      rw [S.index.symm_apply_apply]
    rw [hDi] at h1
    simpa [u] using h1
  have hrange : Set.range (fun j : Fin (α i).r =>
      (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) = u ⁻¹' (α i).D.carrier := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact (hhit j).1
    · intro hz
      obtain ⟨j, hj⟩ := hcov (S.P.realise t.val.base z) hz
      exact ⟨j, by dsimp only; rw [← hj, Homeomorph.symm_apply_apply]⟩
  have hnot_spec : ∀ j : Fin (α i).r,
      (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩)) ∉ specialPoints A := by
    intro j hsp
    rcases hsp with hnode | ⟨m, hm⟩
    · have hsm := hx (S.index ⟨i, j⟩)
      have hsm' : (S.P.realise t.val.base
          ((S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩)))).1 ∈
          S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
            𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
        simpa using hsm
      exact not_mem_nodes_of_smoothLocus S t.val.base _ hsm' hnode
    · apply hmark j m
      have h1 : S.P.realise t.val.base (A.mark m) = t.val.pts (S.index ⟨i, j⟩) := by
        rw [hm, Homeomorph.apply_symm_apply]
      have h2 := congrArg Subtype.val h1
      rw [show (S.P.realise t.val.base (A.mark m)).1 =
          S.P.F.mark (Fin.castAdd S.stab.ℓ m) t.val.base from S.P.mark _ _] at h2
      exact h2.symm
  refine ⟨?_, hrange, hinj⟩
  refine ⟨isSmooth_on_curve S t, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hbd
    have hcar : z ∈ u ⁻¹' (α i).D.carrier := (α i).D.bdry_subset hbd
    rw [← hrange] at hcar
    obtain ⟨j, rfl⟩ := hcar
    exact (hhit j).2 hbd
  · intro z hz
    have hmem : z ∈ Set.range (fun j : Fin (α i).r =>
        (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) := by
      rw [hrange]; exact hz
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨hnot_spec j, normalDerivative_surjective_of_transverse S t i j (hnot_spec j)⟩
  · let f : Fin (α i).r → ↥(u ⁻¹' (α i).D.carrier) :=
      fun j => ⟨(S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩)), (hhit j).1⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun j₁ j₂ he => hinj ((S.P.realise t.val.base).symm.injective
        (congrArg Subtype.val he)), fun ⟨z, hz⟩ => ?_⟩
      have hmem : z ∈ Set.range (fun j : Fin (α i).r =>
          (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) := by
        rw [hrange]; exact hz
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, Subtype.ext hj⟩
    exact ⟨(Equiv.ofBijective f hf_bij).symm⟩

/-- Injectivity of `j ↦ t.val.pts (S.index ⟨i, j⟩)` and avoidance of the original `n` marks hold
on an open neighborhood of `⟨S.center, h⟩` in `S.Solutions`. -/
theorem open_separation (h : S.center.IsModuliPoint S.input) :
    ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
      ∀ t ∈ U, ∀ i : ι,
        Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩)) ∧
        ∀ j (m : Fin n),
          (t.val.pts (S.index ⟨i, j⟩)).1 ≠ S.P.F.mark (Fin.castAdd S.stab.ℓ m) t.val.base := by
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  have hcont_pts : ∀ k, Continuous (fun t : S.Solutions => (t.val.pts k).1) := fun k =>
    (continuous_apply k).comp ((AN.GWTuple.continuous_pts S.input).comp continuous_subtype_val)
  have hcont_mark : ∀ m : Fin n,
      Continuous (fun t : S.Solutions => S.P.F.mark (Fin.castAdd S.stab.ℓ m) t.val.base) :=
    fun m => (S.P.geom.sections _).continuous.comp
      ((AN.GWTuple.continuous_base S.input).comp continuous_subtype_val)
  have hne_pts : ∀ (i : ι) (j₁ j₂ : Fin (α i).r), j₁ ≠ j₂ →
      (S.center.pts (S.index ⟨i, j₁⟩)).1 ≠ (S.center.pts (S.index ⟨i, j₂⟩)).1 := by
    intro i j₁ j₂ hne heq
    dsimp only [Slice.center] at heq
    rw [S.index.symm_apply_apply, S.index.symm_apply_apply] at heq
    have h1 := S.iso.hom.injective ((S.P.realise S.s).injective (Subtype.ext heq))
    exact hne ((S.enumerate i).symm.injective (Subtype.ext h1))
  have hne_mark : ∀ (i : ι) (j : Fin (α i).r) (m : Fin n),
      (S.center.pts (S.index ⟨i, j⟩)).1 ≠ S.P.F.mark (Fin.castAdd S.stab.ℓ m) S.center.base := by
    intro i j m heq
    dsimp only [Slice.center] at heq
    rw [S.index.symm_apply_apply] at heq
    have hm1 : S.P.F.mark (Fin.castAdd S.stab.ℓ m) S.s =
        (S.P.realise S.s ((S.P.obj S.s).val.mark (Fin.castAdd S.stab.ℓ m))).1 :=
      (S.P.mark _ _).symm
    have hm2 : (S.P.obj S.s).val.mark (Fin.castAdd S.stab.ℓ m) = S.iso.hom (a.domain.mark m) := by
      have h3 := S.iso.hom_mark (finSumFinEquiv (Sum.inl m))
      rw [addMarks_old, finSumFinEquiv_apply_left] at h3
      exact h3.symm
    rw [hm1, hm2] at heq
    have h4 := S.iso.hom.injective ((S.P.realise S.s).injective (Subtype.ext heq))
    exact ((a.incident i).2.2.1 _ ((S.enumerate i).symm j).2).1 (Or.inr ⟨m, h4.symm⟩)
  have hev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), ∀ i : ι,
      Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩)) ∧
      ∀ j (m : Fin n),
        (t.val.pts (S.index ⟨i, j⟩)).1 ≠ S.P.F.mark (Fin.castAdd S.stab.ℓ m) t.val.base := by
    refine eventually_all.2 fun i => eventually_and.2 ⟨?_, ?_⟩
    · have hpair : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
          ∀ j₁ j₂ : Fin (α i).r, j₁ ≠ j₂ →
            (t.val.pts (S.index ⟨i, j₁⟩)).1 ≠ (t.val.pts (S.index ⟨i, j₂⟩)).1 := by
        refine eventually_all.2 fun j₁ => eventually_all.2 fun j₂ => ?_
        by_cases hne : j₁ = j₂
        · exact Eventually.of_forall fun _ h => (h hne).elim
        · filter_upwards [eventually_ne_of_tendsto
            ((hcont_pts (S.index ⟨i, j₁⟩)).tendsto _)
            ((hcont_pts (S.index ⟨i, j₂⟩)).tendsto _)
            (hne_pts i j₁ j₂ hne)] with t ht _
          exact ht
      filter_upwards [hpair] with t ht j₁ j₂ heq
      by_contra hne
      exact ht j₁ j₂ hne (congrArg Subtype.val heq)
    · refine eventually_all.2 fun j => eventually_all.2 fun m => ?_
      exact eventually_ne_of_tendsto
        ((hcont_pts (S.index ⟨i, j⟩)).tendsto _)
        ((hcont_mark m).tendsto _)
        (hne_mark i j m)
  obtain ⟨U, hUsub, hUo, hUmem⟩ := mem_nhds_iff.1 hev
  exact ⟨U, hUo, hUmem, fun t ht => hUsub ht⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Reduction
