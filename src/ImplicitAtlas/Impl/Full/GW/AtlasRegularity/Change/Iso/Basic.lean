import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso.Pullback

noncomputable section
open scoped Manifold ContDiff ENNReal

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso.Basic

open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso
open DM Filter Topology

section ChartPullback
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a b : ThickenedMap J β α}

private def pullCoordinates (e : ThickenedMap.Iso a b) {k : ℕ} {p : ℝ} {N : Model b k p}
    (c : Coordinates N) : Coordinates (pullModel e N) where
  exp := c.exp
  based := c.based
  smooth := c.smooth
  linearization := c.linearization
  transport := c.transport
  complexLinear := c.complexLinear
  identity := c.identity
  smoothTransport := c.smoothTransport
  radius := c.radius
  isOpen := c.isOpen
  zero_mem := c.zero_mem
  continuousRep t ht := by
    have hfun : (fun z : a.domain.curve.N =>
        c.exp (a.u (a.domain.curve.ν z)) ((pullModel e N).ξ t (a.domain.curve.ν z))) =
      (fun z' : b.domain.curve.N =>
        c.exp (b.u (b.domain.curve.ν z')) (N.ξ t (b.domain.curve.ν z'))) ∘ e.hom.lift := by
      funext z
      change c.exp (a.u (a.domain.curve.ν z)) (N.ξ t (e.hom.hom (a.domain.curve.ν z))) = _
      rw [a_u_ν e, e.hom.hom_ν]
      rfl
    rw [hfun]
    exact (c.continuousRep t ht).comp ((lift_contMDiff_real e).of_le (by simp))

private lemma mem_specialPoints_iff (e : ThickenedMap.Iso a b) (z : a.domain.curve.C) :
    e.hom.hom z ∈ specialPoints b.domain ↔ z ∈ specialPoints a.domain := by
  unfold specialPoints
  simp only [Set.mem_union, Set.mem_range, e.hom.mem_nodes_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, e.hom.hom.injective ?_⟩
    rw [e.hom.hom_mark, hi]
  · rintro ⟨i, rfl⟩
    exact ⟨i, (e.hom.hom_mark i).symm⟩

private lemma movingIdentification_pull (e : ThickenedMap.Iso a b)
    (d : ThickeningDatum g n atlas J) (u : b.domain.curve.C → X) (φ : b.domain.curve.C → d.C)
    (h : movingIdentification d b.domain u φ) :
    movingIdentification d a.domain (u ∘ e.hom.hom) (φ ∘ e.hom.hom) := by
  obtain ⟨hbdry, htrans, m, f, hφ, hinc⟩ := h
  refine ⟨?_, ?_, m, e.hom.trans f, ?_, ?_⟩
  · ext z
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
    intro hz
    have : e.hom.hom z ∈ u ⁻¹' d.D.bdry := hz
    rw [hbdry] at this
    exact this
  · intro z hz
    obtain ⟨hns, hsurj⟩ := htrans (e.hom.hom z) hz
    have hns_a : z ∉ specialPoints a.domain := fun hza => hns ((mem_specialPoints_iff e z).mpr hza)
    refine ⟨hns_a, ?_⟩
    rw [normalDerivative_surjective_iff] at hsurj ⊢
    have hbr : branchAt b.domain (e.hom.hom z) = e.hom.lift (branchAt a.domain z) :=
      branchAt_unique b.domain (e.hom.hom z) hns (e.hom.lift (branchAt a.domain z))
        (by rw [← e.hom.hom_ν, branchAt_spec])
    have hrange : LinearMap.range (curveDerivative (V := V) a.domain (u ∘ e.hom.hom) z) =
        LinearMap.range (curveDerivative (V := V) b.domain u (e.hom.hom z)) := by
      ext w
      simp only [LinearMap.mem_range]
      have heq_f : (u ∘ e.hom.hom) ∘ a.domain.curve.ν = (u ∘ b.domain.curve.ν) ∘ e.hom.lift :=
        funext fun q => by simp only [Function.comp_apply, e.hom.hom_ν]
      have hcd : ∀ (q' : b.domain.curve.N) (hq' : q' = e.hom.lift (branchAt a.domain z)) (v : ℂ),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ((u ∘ e.hom.hom) ∘ a.domain.curve.ν) (branchAt a.domain z) v =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ b.domain.curve.ν) q'
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift (branchAt a.domain z) v) := by
        intro q' hq' v
        subst hq'
        have hcomp := mfderiv_comp_lift (F := V) e (u ∘ b.domain.curve.ν) (branchAt a.domain z) v
        rw [← heq_f] at hcomp
        exact hcomp
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift (branchAt a.domain z) v,
          (hcd _ hbr v).symm⟩
      · rintro ⟨v', rfl⟩
        refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift.symm (e.hom.lift (branchAt a.domain z)) v', ?_⟩
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ((u ∘ e.hom.hom) ∘ a.domain.curve.ν) (branchAt a.domain z) _ =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ b.domain.curve.ν) (branchAt b.domain (e.hom.hom z)) v'
        have hcomp := mfderiv_lift_symm_comp e (e.hom.lift (branchAt a.domain z)) v'
        rw [e.hom.lift.symm_apply_apply] at hcomp
        rw [hcd _ hbr]
        exact congrArg _ hcomp
    rw [hrange]
    exact hsurj
  · intro z
    exact hφ (e.hom.hom z)
  · intro z
    exact hinc (e.hom.hom z)

private lemma normalizedDbar_comp_lift (e : ThickenedMap.Iso a b) (u : b.domain.curve.C → X)
    (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    normalizedDbar J a.domain.curve.surface a.domain.curve.ν (u ∘ e.hom.hom) z v =
      normalizedDbar J b.domain.curve.surface b.domain.curve.ν u (e.hom.lift z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v) := by
  unfold normalizedDbar curveDbar AN.antilinearPart
  have hfun : (u ∘ e.hom.hom) ∘ a.domain.curve.ν = (u ∘ b.domain.curve.ν) ∘ e.hom.lift :=
    funext fun q => by simp only [Function.comp_apply, e.hom.hom_ν]
  rw [hfun, mfderiv_comp_lift, mfderiv_comp_lift, mfderiv_lift_j]
  dsimp only [Function.comp_apply]
  rw [e.hom.hom_ν]

open Classical in
private lemma pulled_comp_lift (e : ThickenedMap.Iso a b) (d : ThickeningDatum g n atlas J)
    (u : b.domain.curve.C → X) (φ : b.domain.curve.C → d.C) (x : d.E)
    (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    d.pulled a.domain (u ∘ e.hom.hom) (φ ∘ e.hom.hom) x z v =
      d.pulled b.domain u φ x (e.hom.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v) := by
  show d.pulledForm a.domain (u ∘ e.hom.hom) (φ ∘ e.hom.hom) x z v =
    d.pulledForm b.domain u φ x (e.hom.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.hom.lift z v)
  unfold ThickeningDatum.pulledForm
  have hfun : (fun q : a.domain.curve.N => (φ ∘ e.hom.hom) (a.domain.curve.ν q)) =
      (fun q' : b.domain.curve.N => φ (b.domain.curve.ν q')) ∘ e.hom.lift :=
    funext fun q => by simp only [Function.comp_apply, e.hom.hom_ν]
  have hw := mfderiv_comp_lift (F := TotalModel g (n + d.r)) e
    (fun q' : b.domain.curve.N => φ (b.domain.curve.ν q')) z v
  rw [← hfun] at hw
  have haux : ∀ (c₁ c₂ : d.C) (u₁ u₂ : X) (w₁ w₂ : TotalModel g (n + d.r)),
      c₁ = c₂ → u₁ = u₂ → w₁ = w₂ →
      (if hc : c₁ ∈ d.family.regular ∧ w₁ ∈ d.family.vertical c₁ then
        d.lam x (d.family.atRegular c₁ hc.1) u₁ ⟨w₁, hc.2⟩ else 0) =
      (if hc : c₂ ∈ d.family.regular ∧ w₂ ∈ d.family.vertical c₂ then
        d.lam x (d.family.atRegular c₂ hc.1) u₂ ⟨w₂, hc.2⟩ else 0) := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact haux _ _ _ _ _ _
    (by simp only [Function.comp_apply, e.hom.hom_ν])
    (by simp only [Function.comp_apply, e.hom.hom_ν])
    hw

private def pullChart (e : ThickenedMap.Iso a b) {k : ℕ} {p : ℝ} {N : Model b k p}
    (h : Chart N) : Chart (pullModel e N) where
  toCoordinates := pullCoordinates e h.toCoordinates
  φ t i c := h.φ t i (e.hom.hom c)
  extendsMap := by
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · funext i c
      exact (congrFun (congrFun h.extendsMap.1 i) (e.hom.hom c)).trans (e.φ_eq i c).symm
    · have hcont : ContinuousOn (fun q : a.domain.curve.C × N.U => (e.hom.hom q.1, q.2))
          (Set.univ ×ˢ h.radius) :=
        (e.hom.continuous_hom.prodMap continuous_id).continuousOn
      exact (h.extendsMap.2 i).1.comp hcont (fun q hq => ⟨Set.mem_univ _, hq.2⟩)
    · intro t ht
      have hvary : vary (pullCoordinates e h.toCoordinates) t =
          vary h.toCoordinates t ∘ e.hom.hom := by
        funext c
        show h.exp (a.u c) (N.ξ t (e.hom.hom c)) = h.exp (b.u (e.hom.hom c)) (N.ξ t (e.hom.hom c))
        rw [e.u_eq]
      rw [hvary]
      exact movingIdentification_pull e (α i) (vary h.toCoordinates t) (h.φ t i)
        ((h.extendsMap.2 i).2 t ht)
  F := h.F
  equation q hq := by
    change pullSec e (N.η (h.F q)) = raw (pullCoordinates e h.toCoordinates)
      (fun t i c => h.φ t i (e.hom.hom c)) q
    rw [h.equation q hq]
    funext z v
    unfold raw GW.residual
    have hvary : vary (pullCoordinates e h.toCoordinates) q.1 =
        vary h.toCoordinates q.1 ∘ e.hom.hom := by
      funext c
      show h.exp (a.u c) (N.ξ q.1 (e.hom.hom c)) = h.exp (b.u (e.hom.hom c)) (N.ξ q.1 (e.hom.hom c))
      rw [e.u_eq]
    rw [hvary]
    dsimp only [pullSec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      pullCoordinates, pullModel, LinearMap.comp_apply, LinearEquiv.coe_coe, pullDir]
    rw [a_u_ν e, e.hom.hom_ν]
    congr 1
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [normalizedDbar_comp_lift]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (pulled_comp_lift e (α i) (vary h.toCoordinates q.1) (h.φ q.1 i)
      (N.coeff q.2 i) z v).symm
  differentiable := h.differentiable

end ChartPullback

theorem proved :
    Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
      ∀ A : Finset Idx, ∀ a b : StableThickened J β (FinFam data A), a.classOf = b.classOf →
        ∀ k' p', ∀ (N : Model b.val k' p') (h : Chart N),
          ∃ (M' : Model a.val k' p') (h' : Chart M'),
            Function.Surjective (fderiv ℝ h'.F h'.center) ↔
              Function.Surjective (fderiv ℝ h.F h.center)) := by
  intro E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data
  intro A a b hab k' p' N h
  obtain ⟨e⟩ := Quotient.exact hab
  refine ⟨pullModel e N, pullChart e h, ?_⟩
  have hparam : a.val.param = b.val.param := funext e.param_eq
  have hcenter : (pullChart e h).center = h.center := by
    unfold Chart.center
    change ((0 : N.U), N.coeff.symm a.val.param) = ((0 : N.U), N.coeff.symm b.val.param)
    rw [hparam]
  change Function.Surjective (fderiv ℝ h.F (pullChart e h).center) ↔
    Function.Surjective (fderiv ℝ h.F h.center)
  rw [hcenter]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso.Basic
