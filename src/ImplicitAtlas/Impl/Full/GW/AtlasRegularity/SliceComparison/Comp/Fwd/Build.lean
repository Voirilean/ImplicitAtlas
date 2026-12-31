import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Norm

/-!
# Constructing `StableThickened` from slice solutions (nonempty index family)
Constructs `StableThickened`, proves `S.Same`, and checks center agreement for `B.Nonempty`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical DM Filter Topology

section Helpers

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

lemma isFibreIdentification_of_classifies {a : ThickenedMap J β α} (S : Slice a)
    (t : S.Solutions) (i : ι)
    (hinc : (α i).incident (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (fun z => t.val.map (S.P.realise t.val.base z)))
    (hrange : Set.range (fun j : Fin (α i).r =>
      (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) =
      (fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (α i).D.carrier)
    (hinj : Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩)))
    (hdom : (t.val.base, fun j => (t.val.pts (S.index ⟨i, j⟩)).val) ∈ (S.lift i).domain) :
    (α i).IsFibreIdentification (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (fun z => t.val.map (S.P.realise t.val.base z)) hinc
      (fun z => S.lifting (fun j => (t.val.pts j).val) i (S.P.realise t.val.base z).val) := by
  let y : Fin (α i).r → (S.P.obj t.val.base).val.curve.C :=
    fun j => (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))
  have hlist : listPoints S.P t.val.base y = fun j => (t.val.pts (S.index ⟨i, j⟩)).val := by
    funext j; simp [listPoints, y]
  have hdom' : (t.val.base, listPoints S.P t.val.base y) ∈ (S.lift i).domain := by rwa [hlist]
  obtain ⟨hleg, m, σ, κ, hκ⟩ := (S.lift i).classifies t.val.base y hdom'
  have hy_inj : Function.Injective y := fun j₁ j₂ h =>
    hinj ((S.P.realise t.val.base).symm.injective h)
  have hy_mem : ∀ j, y j ∈ (fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (α i).D.carrier :=
    fun j => hrange ▸ Set.mem_range_self j
  let e_inv : Fin (α i).r ≃ ↥((fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (α i).D.carrier) :=
    Equiv.ofBijective (fun j => ⟨y j, hy_mem j⟩) ⟨fun j₁ j₂ h => hy_inj (Subtype.ext_iff.mp h),
      fun ⟨z, hz⟩ => by rw [← hrange] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨j, rfl⟩⟩
  let e := e_inv.symm
  have he_symm : ∀ j, (e.symm j).val = y j := fun _ => rfl
  let A_int := (α i).withIntersections hinc e
  let A_rem := remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj t.val.base).val y hleg
  let eq_iso : MarkedCurve.Iso A_int A_rem :=
    { lift := (MarkedCurve.Iso.refl A_int).lift
      hom := Equiv.refl _
      hom_ν := fun _ => rfl
      hom_mark := fun k => by
        refine Fin.addCases (m := n) (n := (α i).r) (fun a => ?_) (fun b => ?_) k
        · change Fin.append (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).mark
            ((α i).extra e) (Fin.castAdd (α i).r a) =
            newLabels (n := n) (ℓ := S.stab.ℓ) (S.P.obj t.val.base).val y (Fin.castAdd (α i).r a)
          rw [Fin.append_left]; unfold newLabels
          have hfa : finSumFinEquiv.symm (Fin.castAdd (α i).r a) = Sum.inl a :=
            finSumFinEquiv.injective (by simp)
          rw [Function.comp_apply, hfa, Sum.elim_inl]
        · change Fin.append (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).mark
            ((α i).extra e) (Fin.natAdd n b) =
            newLabels (n := n) (ℓ := S.stab.ℓ) (S.P.obj t.val.base).val y (Fin.natAdd n b)
          rw [Fin.append_right]; unfold newLabels
          have hfb : finSumFinEquiv.symm (Fin.natAdd n b) = Sum.inr b :=
            finSumFinEquiv.injective (by simp)
          rw [Function.comp_apply, hfb, Sum.elim_inr]; exact he_symm b }
  refine ⟨e, m, σ, eq_iso.trans κ, fun z => ?_⟩
  change (S.lift i).lift (fun j => (t.val.pts (S.index ⟨i, j⟩)).val)
    (S.P.realise t.val.base z).val = ((α i).family.realise m (κ.hom z)).val
  rw [← hlist]; exact hκ z

private lemma pulled_eq_term {a : ThickenedMap J β α} (S : Slice a) (t : S.Solutions) (i : ι)
    (z : (S.P.obj t.val.base).val.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (α i).pulled (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (fun z' => t.val.map (S.P.realise t.val.base z'))
      (fun z' => S.lifting (fun j => (t.val.pts j).val) i (S.P.realise t.val.base z').val)
      (S.coeff t.val.param i) z v =
    S.term (fun j => (t.val.pts j).val) i t.val.param t.val.base (S.P.norm t.val.base z)
      (t.val.map ((S.P.geom.norm t.val.base).ν (S.P.norm t.val.base z)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.P.norm t.val.base) z v) := by
  unfold ThickeningDatum.pulled ThickeningDatum.pulledForm Slice.term
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  classical
  have hdesc := S.P.descent t.val.base z
  have hφ_comp : (fun z' : (S.P.obj t.val.base).val.curve.N =>
      S.lifting (fun j => (t.val.pts j).val) i
        (S.P.realise t.val.base ((S.P.obj t.val.base).val.curve.ν z')).val) =
      (fun q' => S.lifting (fun j => (t.val.pts j).val) i
        ((S.P.geom.norm t.val.base).ν q').val) ∘ S.P.norm t.val.base :=
    funext fun z' => congrArg (fun p : S.P.F.fibre t.val.base =>
      S.lifting (fun j => (t.val.pts j).val) i p.val) (S.P.descent t.val.base z')
  have hdw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
      (fun z' : (S.P.obj t.val.base).val.curve.N =>
        S.lifting (fun j => (t.val.pts j).val) i
          (S.P.realise t.val.base ((S.P.obj t.val.base).val.curve.ν z')).val) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
        (fun q' => S.lifting (fun j => (t.val.pts j).val) i
          ((S.P.geom.norm t.val.base).ν q').val) (S.P.norm t.val.base z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.P.norm t.val.base) z v) :=
    (congrArg (fun f => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f z v) hφ_comp).trans
      (mfderiv_comp_norm (F := TotalModel g (n + (α i).r)) t.val.base
        (fun q' => S.lifting (fun j => (t.val.pts j).val) i
          ((S.P.geom.norm t.val.base).ν q').val) z v)
  have haux : ∀ (c₁ c₂ : (α i).C) (u₁ u₂ : X) (w₁ w₂ : TotalModel g (n + (α i).r)),
      c₁ = c₂ → u₁ = u₂ → w₁ = w₂ →
      (if hc : c₁ ∈ (α i).family.regular ∧ w₁ ∈ (α i).family.vertical c₁ then
        (α i).lam (S.coeff t.val.param i) ((α i).family.atRegular c₁ hc.1) u₁ ⟨w₁, hc.2⟩
      else 0) =
      (if hc : c₂ ∈ (α i).family.regular ∧ w₂ ∈ (α i).family.vertical c₂ then
        (α i).lam (S.coeff t.val.param i) ((α i).family.atRegular c₂ hc.1) u₂ ⟨w₂, hc.2⟩
      else 0) := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact haux _ _ _ _ _ _
    (congrArg (fun p : S.P.F.fibre t.val.base =>
      S.lifting (fun j => (t.val.pts j).val) i p.val) hdesc)
    (congrArg t.val.map hdesc) hdw

omit [NormedSpace ℝ V] in
private lemma add_eq_zero_of_eq {a₁ a₂ b₁ b₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h : a₂ + b₂ = 0) : a₁ + b₁ = 0 := by rw [ha, hb]; exact h

set_option maxHeartbeats 400000 in
private lemma buildThickened_equation_pt {a : ThickenedMap J β α} (S : Slice a)
    {χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ}
    (hlam : ∀ e b t ht z x v, S.lam.pullback e b t ht z x v = χ (b, t) • S.sum t e b z x v)
    (t : S.Solutions) (hχ : χ (t.val.base, fun j => (t.val.pts j).val) = 1)
    (z : (S.P.obj t.val.base).val.curve.N)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    normalizedDbar J (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.surface
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.ν
        (fun z' => t.val.map (S.P.realise t.val.base z')) z v +
      ∑ i, (α i).pulled (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
        (fun z' => t.val.map (S.P.realise t.val.base z'))
        (fun z' => S.lifting (fun j => (t.val.pts j).val) i (S.P.realise t.val.base z').val)
        (S.coeff t.val.param i) z v = 0 := by
  obtain ⟨hx, _, _, _, _, _, heq_t⟩ := t.2
  let q := S.P.norm t.val.base z
  let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.P.norm t.val.base) z v
  have h0 := heq_t q w
  dsimp only [AN.gwResidual, Slice.input] at h0
  rw [hlam, hχ, one_smul] at h0
  unfold Slice.sum at h0
  have hdbar : normalizedDbar J
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.surface
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.ν
      (fun z' => t.val.map (S.P.realise t.val.base z')) z v =
      AN.antilinearPart ((S.P.geom.norm t.val.base).surface.j q)
        (⇑(J.ac.endo (t.val.map ((S.P.geom.norm t.val.base).ν q))))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (fun q' => t.val.map ((S.P.geom.norm t.val.base).ν q')) q)) w := by
    dsimp only [dropAux]
    exact dbar_eq_norm (J := J) t.val.base t.val.map z v
  exact add_eq_zero_of_eq (V := V) hdbar
    (Finset.sum_congr rfl fun i _ => pulled_eq_term S t i z v)
    h0

private lemma buildThickened_equation {a : ThickenedMap J β α} (S : Slice a)
    {χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ}
    (hlam : ∀ e b t ht z x v, S.lam.pullback e b t ht z x v = χ (b, t) • S.sum t e b z x v)
    (t : S.Solutions) (hχ : χ (t.val.base, fun j => (t.val.pts j).val) = 1) :
    GW.residual
      (normalizedDbar J (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.surface
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val).curve.ν
        (fun z => t.val.map (S.P.realise t.val.base z)))
      (fun i => (α i).pulled (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
        (fun z => t.val.map (S.P.realise t.val.base z))
        (fun z => S.lifting (fun j => (t.val.pts j).val) i (S.P.realise t.val.base z).val))
      (S.coeff t.val.param) = 0 := by
  funext z v
  simpa only [GW.residual, Pi.add_apply, Pi.zero_apply, Finset.sum_apply] using
    buildThickened_equation_pt S hlam t hχ z v

def buildThickened [Nonempty ι] {a : ThickenedMap J β α} (S : Slice a)
    {χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ}
    (hlam : ∀ e b t ht z x v, S.lam.pullback e b t ht z x v = χ (b, t) • S.sum t e b z x v)
    (t : S.Solutions) (hχ : χ (t.val.base, fun j => (t.val.pts j).val) = 1)
    (hdom : ∀ i, (t.val.base, fun j => (t.val.pts (S.index ⟨i, j⟩)).val) ∈ (S.lift i).domain)
    (hinc : ∀ i, (α i).incident (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (fun z => t.val.map (S.P.realise t.val.base z)))
    (hrange : ∀ i, Set.range (fun j : Fin (α i).r =>
      (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) =
      (fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (α i).D.carrier)
    (hinj : ∀ i, Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩))) :
    StableThickened J β α :=
  let r : ThickenedMap J β α :=
    { domain := dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val
      u := fun z => t.val.map (S.P.realise t.val.base z)
      smooth := by
        have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞
            (t.val.map ∘ (S.P.geom.norm t.val.base).ν) := t.2.2.1
        have heq : (fun z => t.val.map (S.P.realise t.val.base z)) ∘
            (S.P.obj t.val.base).val.curve.ν =
            (t.val.map ∘ (S.P.geom.norm t.val.base).ν) ∘ S.P.norm t.val.base :=
          funext fun z => congrArg t.val.map (S.P.descent t.val.base z)
        change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞
          ((fun z => t.val.map (S.P.realise t.val.base z)) ∘ (S.P.obj t.val.base).val.curve.ν)
        rw [heq]
        exact hsm.comp (contMDiff_norm_real t.val.base)
      incident := hinc
      φ := fun i z => S.lifting (fun j => (t.val.pts j).val) i (S.P.realise t.val.base z).val
      identifies := fun i =>
        isFibreIdentification_of_classifies S t i (hinc i) (hrange i) (hinj i) (hdom i)
      param := S.coeff t.val.param
      equation := buildThickened_equation S hlam t hχ
      represents := pushesCurveClass_of_norm t.val.base t.2.2.2.1 }
  ⟨r, ThickenedMap.isStable_of_nonempty r⟩

lemma buildThickened_same [Nonempty ι] {a : ThickenedMap J β α} (S : Slice a)
    {χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ}
    (hlam : ∀ e b t ht z x v, S.lam.pullback e b t ht z x v = χ (b, t) • S.sum t e b z x v)
    (t : S.Solutions) (hχ : χ (t.val.base, fun j => (t.val.pts j).val) = 1)
    (hdom : ∀ i, (t.val.base, fun j => (t.val.pts (S.index ⟨i, j⟩)).val) ∈ (S.lift i).domain)
    (hinc : ∀ i, (α i).incident (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (fun z => t.val.map (S.P.realise t.val.base z)))
    (hrange : ∀ i, Set.range (fun j : Fin (α i).r =>
      (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) =
      (fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (α i).D.carrier)
    (hinj : ∀ i, Function.Injective (fun j : Fin (α i).r => t.val.pts (S.index ⟨i, j⟩))) :
    S.Same t (buildThickened S hlam t hχ hdom hinc hrange hinj).classOf :=
  ⟨buildThickened S hlam t hχ hdom hinc hrange hinj, rfl, MarkedCurve.Iso.refl _,
    rfl, fun _ => rfl, hdom, fun _ _ => rfl⟩

lemma buildThickened_center [Nonempty ι] {a : StableThickened J β α} (S : Slice a.val)
    {χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ}
    (hlam : ∀ e b t ht z x v, S.lam.pullback e b t ht z x v = χ (b, t) • S.sum t e b z x v)
    (h : S.center.IsModuliPoint S.input)
    (hχ : χ (S.center.base, fun j => (S.center.pts j).val) = 1)
    (hdom : ∀ i, (S.center.base, fun j => (S.center.pts (S.index ⟨i, j⟩)).val) ∈ (S.lift i).domain)
    (hinc : ∀ i, (α i).incident (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj S.center.base).val)
      (fun z => S.center.map (S.P.realise S.center.base z)))
    (hrange : ∀ i, Set.range (fun j : Fin (α i).r =>
      (S.P.realise S.center.base).symm (S.center.pts (S.index ⟨i, j⟩))) =
      (fun z => S.center.map (S.P.realise S.center.base z)) ⁻¹' (α i).D.carrier)
    (hinj : ∀ i, Function.Injective (fun j : Fin (α i).r => S.center.pts (S.index ⟨i, j⟩))) :
    (buildThickened S hlam ⟨S.center, h⟩ hχ hdom hinc hrange hinj).classOf = a.classOf := by
  let e_dom : MarkedCurve.Iso a.val.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj S.s).val) :=
    { lift := S.iso.lift
      hom := S.iso.hom
      hom_ν := S.iso.hom_ν
      hom_mark := fun k => by
        have hk := S.iso.hom_mark (Fin.castAdd S.stab.ℓ k)
        change S.iso.hom ((Sum.elim a.val.domain.mark S.stab.y ∘ finSumFinEquiv.symm)
          (Fin.castAdd S.stab.ℓ k)) = (S.P.obj S.s).val.mark (Fin.castAdd S.stab.ℓ k) at hk
        have hfa : finSumFinEquiv.symm (Fin.castAdd S.stab.ℓ k) = Sum.inl k :=
          finSumFinEquiv.injective (by simp)
        rw [Function.comp_apply, hfa, Sum.elim_inl] at hk; exact hk }
  let iso : ThickenedMap.Iso a.val
      (buildThickened S hlam ⟨S.center, h⟩ hχ hdom hinc hrange hinj).val :=
    { hom := e_dom
      u_eq := fun x => by
        change a.val.u x = a.val.u (S.iso.hom.symm ((S.P.realise S.s).symm
          (S.P.realise S.s (S.iso.hom x))))
        simp
      φ_eq := fun i x => by
        change a.val.φ i x = (S.lift i).lift
          (fun j => (S.center.pts (S.index ⟨i, j⟩)).val) (S.P.realise S.s (S.iso.hom x)).val
        have hpts : (fun j => (S.center.pts (S.index ⟨i, j⟩)).val) =
            listPoints S.P S.s (fun j => S.iso.hom ((S.enumerate i).symm j).val) := by
          funext j
          dsimp only [Slice.center, listPoints]
          have hidx : S.index.symm (S.index ⟨i, j⟩) = ⟨i, j⟩ := S.index.symm_apply_apply _
          rw [hidx]
        rw [hpts]; exact ((S.central i).2 x).symm
      param_eq := fun i => by
        change a.val.param i = S.coeff (S.coeff.symm a.val.param) i
        simp }
  exact Quotient.sound (s := thickenedSetoid J β α) ⟨iso.symm⟩

end Helpers

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
