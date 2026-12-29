import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic

/-!
# Associativity of Floer Kernel Gluing Orientation Isomorphisms

Parent reduction assembling `FloerGluingAssocStep` from the four flat independent pillars:
- `FamilyTransport.proved : TripleFamilyTransportStep`
- `TripleGeom.proved : TripleGluingGeometryStep`
- `TripleLinear.proved : TripleGluingLinearStep`
- `EndpointCompare.proved : TripleEndpointCompareStep`
-/

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL hiding auxCast stdAuxInnerProduct
open ImplicitAtlas.Full.EL.FloerGluingAssoc ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity

section Reduction

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

private theorem discrete_of_subsingleton {T : FloerTarget} (hsub : Subsingleton T.E) :
    DiscreteTopology T.M := by
  have hsing : ∀ x : T.M, IsOpen ({x} : Set T.M) := by
    intro x
    have heq : ({x} : Set T.M) = (extChartAt T.I x).source := by
      ext y
      constructor
      · rintro rfl; exact mem_extChartAt_source y
      · intro hy
        exact (extChartAt T.I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _)
    rw [heq]
    exact isOpen_extChartAt_source x
  refine ⟨TopologicalSpace.ext_iff.2 fun s => iff_true_intro ?_⟩
  rw [← Set.biUnion_of_singleton s]
  exact isOpen_biUnion fun x _ => hsing x

private theorem const_of_continuous_real_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {f : ℝ → X} (hf : Continuous f) (a b : ℝ) : f a = f b := by
  have hcl : IsClopen {r : ℝ | f r = f b} :=
    ⟨(isClosed_discrete ({f b} : Set X)).preimage hf,
      (isOpen_discrete ({f b} : Set X)).preimage hf⟩
  rcases isClopen_iff.1 hcl with h0 | h1
  · exfalso
    have hb : b ∈ ({r : ℝ | f r = f b} : Set ℝ) := rfl
    rw [h0] at hb
    exact hb
  · have ha : a ∈ ({r : ℝ | f r = f b} : Set ℝ) := by rw [h1]; trivial
    exact ha

private theorem exists_smoothEndConstant {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) :
    ∃ (m' : FloerModelledDatum T p q k δ) (R : ℕ),
      m'.stage.path = m.stage.path ∧
      floerRelativeClass m'.stage.map = floerRelativeClass m.stage.map ∧
      m'.R ≤ R ∧ IsSmoothEndConstantAt m' R := by
  rcases subsingleton_or_nontrivial T.E with hsub | hnt
  · haveI : DiscreteTopology T.M := discrete_of_subsingleton hsub
    have hloop_p : ∀ t : FloerTime, p.loop t = p.loop 0 := fun t => by
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact const_of_continuous_real_discrete p.smooth.continuous θ 0
    have hloop_q : ∀ t : FloerTime, q.loop t = q.loop 0 := fun t => by
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact const_of_continuous_real_discrete q.smooth.continuous θ 0
    have hconst_p : ∀ z : FloerTime × ℝ, m.stage.map.u z = p.loop 0 := by
      intro z
      have hO : IsOpen (({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)) :=
        (isOpen_discrete _).prod isOpen_univ
      have hmem : ∀ t : AngleCircle, (p.loop (unitCircleToAngle.symm t), t) ∈
          ({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle) :=
        fun t => ⟨hloop_p _, Set.mem_univ _⟩
      obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (m.stage.map.positive _ hO hmem)
      have hs₀' : m.stage.map.u (z.1, s₀) = p.loop 0 := by
        simpa using (hs₀ s₀ le_rfl (unitCircleToAngle z.1)).1
      have hcont : Continuous (fun s : ℝ => m.stage.map.u (z.1, s)) :=
        m.stage.map.u.continuous.comp (continuous_const.prod_mk continuous_id)
      exact (const_of_continuous_real_discrete hcont z.2 s₀).trans hs₀'
    have hconst_q : ∀ z : FloerTime × ℝ, m.stage.map.u z = q.loop 0 := by
      intro z
      have hO : IsOpen (({q.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)) :=
        (isOpen_discrete _).prod isOpen_univ
      have hmem : ∀ t : AngleCircle, (q.loop (unitCircleToAngle.symm t), t) ∈
          ({q.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle) :=
        fun t => ⟨hloop_q _, Set.mem_univ _⟩
      obtain ⟨s₀, hs₀⟩ := Filter.eventually_atBot.1 (m.stage.map.negative _ hO hmem)
      have hs₀' : m.stage.map.u (z.1, s₀) = q.loop 0 := by
        simpa using (hs₀ s₀ le_rfl (unitCircleToAngle z.1)).1
      have hcont : Continuous (fun s : ℝ => m.stage.map.u (z.1, s)) :=
        m.stage.map.u.continuous.comp (continuous_const.prod_mk continuous_id)
      exact (const_of_continuous_real_discrete hcont z.2 s₀).trans hs₀'
    refine ⟨m, m.R, rfl, rfl, le_rfl, ?_, ?_⟩
    · have hfn : m.stage.map.outward true = fun _ => p.loop 0 := by
        funext y
        exact hconst_p ((y 0 : FloerTime), y 1)
      letI := T.σ.manifold
      rw [hfn]
      exact contMDiff_const
    · intro y _
      split_ifs
      · rw [FloerCylinderMap.outward, if_pos rfl, hconst_p, (hloop_p _).symm]
      · rw [FloerCylinderMap.outward, if_pos rfl, hconst_q, (hloop_q _).symm]
  · obtain ⟨U, hUw, _γ, _hγc, _h0p, _h0m, _h1p, _h1m, hUrel, hUsm, ⟨S, hS⟩⟩ :=
      HoferLocal.Existence.Smooth.proved T p q k δ m.R m.stage hnt
    let st : FloerStage T p q k δ m.R :=
      ⟨m.stage.path, m.stage.small, U, hUw, m.stage.left, m.stage.right⟩
    obtain ⟨W, Y, iW1, iW2, iY1, iY2, op, cW, cY, src, tgt, hop⟩ :=
      FloerDerivative.existence st.includeData.1
    letI := iW1; letI := iW2; letI := iY1; letI := iY2; letI := cW; letI := cY
    let m' : FloerModelledDatum T p q k δ :=
      ⟨m.R, st, W, Y, cW, cY, op, src, tgt, hop,
        FloerOperatorFredholm.proved st.includeData.1 W Y src tgt op hop⟩
    refine ⟨m', max m.R (Nat.ceil (max S 0)), rfl, hUrel, le_max_left _ _, hUsm, ?_⟩
    intro y hy
    apply hS y
    have hle : S ≤ ((max m.R (Nat.ceil (max S 0)) : ℕ) : ℝ) := by
      rw [Nat.cast_max]
      exact (le_max_left S 0).trans ((Nat.le_ceil _).trans (le_max_right _ _))
    exact hle.trans hy

private theorem exists_stabilizationSupportedAt {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C : FloerCompactStabilization m) :
    ∃ R : ℕ, StabilizationSupportedAt C R := by
  have hbasis : ∀ j : Fin C.n, ∃ (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (R : ℝ),
      m.tgt.rel (C.L (Pi.single j (1 : ℝ) : Aux C.n)) η ∧
        ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := by
    intro j
    obtain ⟨η, hrel, R, hR⟩ := C.away (Pi.single j (1 : ℝ) : Aux C.n)
    exact ⟨η, R, hrel, hR⟩
  choose ηb Rb hrelb hRb using hbasis
  let R : ℕ := Finset.univ.sup fun j : Fin C.n => Nat.ceil (max (Rb j) 0)
  refine ⟨R, fun a => ?_⟩
  have hzero : m.tgt.rel (0 : m.Y) (0 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) := by
    obtain ⟨η0, hη0⟩ := m.tgt.isRealization.exists_rep 0
    have h0 := m.tgt.isRealization.rel_smul (0 : ℝ) 0 η0 hη0
    simpa only [zero_smul] using h0
  have hsum : ∀ s : Finset (Fin C.n),
      m.tgt.rel (C.L (∑ j ∈ s, a j • (Pi.single j (1 : ℝ) : Aux C.n))) (∑ j ∈ s, a j • ηb j) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa only [Finset.sum_empty, map_zero] using hzero
    · intro j s hj ih
      rw [Finset.sum_insert hj, map_add, map_smul, Finset.sum_insert hj]
      exact m.tgt.isRealization.rel_add _ _ _ _
        (m.tgt.isRealization.rel_smul (a j) _ _ (hrelb j)) ih
  have ha : (∑ j ∈ (Finset.univ : Finset (Fin C.n)), a j • (Pi.single j (1 : ℝ) : Aux C.n)) = a := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨∑ j : Fin C.n, a j • ηb j, ?_, ?_⟩
  · simpa only [ha] using hsum Finset.univ
  · intro y hy
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hRj : Rb j ≤ (R : ℝ) := by
      have h1 : Rb j ≤ (Nat.ceil (max (Rb j) 0) : ℝ) :=
        (le_max_left (Rb j) 0).trans (Nat.le_ceil _)
      have h2 : Nat.ceil (max (Rb j) 0) ≤ R :=
        Finset.le_sup (f := fun i : Fin C.n => Nat.ceil (max (Rb i) 0)) (Finset.mem_univ j)
      exact h1.trans (Nat.cast_le.mpr h2)
    rw [hRb j y (hRj.trans hy), smul_zero]

private theorem isPregluing_matches_right {T : FloerTarget} {p q r s : FloerEnd T}
    {k : ℕ} {δ : ℝ} {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {m₃ : FloerModelledDatum T r s k δ}
    {A : FloerTube q} {L : ℝ} {d : FloerGluingDiagram m₁ m₂}
    (hpre : d.IsPregluing A L) (h₂₃ : m₂.stage.path.matches m₃.stage.path) :
    d.glued.stage.path.matches m₃.stage.path := by
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atBot.1 d.glued.stage.path.atMinus
  obtain ⟨s₂, hs₂⟩ := Filter.eventually_atBot.1 m₂.stage.path.atMinus
  let x : ℝ := min 0 (min s₁ (s₂ - L))
  have hx0 : x ≤ 0 := min_le_left _ _
  have hx1 : x ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hx2 : x + L ≤ s₂ := by
    have : x ≤ s₂ - L := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hJ1 : d.glued.stage.path.J x = d.glued.stage.path.minus := (hs₁ x hx1).2
  have hJ2 : m₂.stage.path.J (x + L) = m₂.stage.path.minus := (hs₂ (x + L) hx2).2
  have hJg : d.glued.stage.path.J x = m₂.stage.path.J (x + L) := (hpre.2.2.2.2.1 x hx0).2
  change d.glued.stage.path.minus = m₃.stage.path.plus
  rw [← hJ1, hJg, hJ2]
  exact h₂₃

private theorem isPregluing_matches_left {T : FloerTarget} {p q r s : FloerEnd T}
    {k : ℕ} {δ : ℝ} {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {m₃ : FloerModelledDatum T r s k δ}
    {A : FloerTube r} {L : ℝ} {d : FloerGluingDiagram m₂ m₃}
    (hpre : d.IsPregluing A L) (h₁₂ : m₁.stage.path.matches m₂.stage.path) :
    m₁.stage.path.matches d.glued.stage.path := by
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1 d.glued.stage.path.atPlus
  obtain ⟨s₂, hs₂⟩ := Filter.eventually_atTop.1 m₂.stage.path.atPlus
  let x : ℝ := max 0 (max s₁ (s₂ + L))
  have hx0 : 0 ≤ x := le_max_left _ _
  have hx1 : s₁ ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hx2 : s₂ ≤ x - L := by
    have : s₂ + L ≤ x := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hJ1 : d.glued.stage.path.J x = d.glued.stage.path.plus := (hs₁ x hx1).2
  have hJ2 : m₂.stage.path.J (x - L) = m₂.stage.path.plus := (hs₂ (x - L) hx2).2
  have hJg : d.glued.stage.path.J x = m₂.stage.path.J (x - L) := (hpre.2.2.2.1 x hx0).2
  change m₁.stage.path.minus = d.glued.stage.path.plus
  rw [← hJ1, hJg, hJ2]
  exact h₁₂

private theorem exists_transport_of_class {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (h : PathLifting) (m m' : FloerModelledDatum T p q k δ)
    (hcls : floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map) :
    Nonempty (FloerTransport m m') := by
  obtain ⟨_, ⟨t, _⟩, _⟩ := HoferLocal.proved.1 h T p q k δ m' m hcls
  exact ⟨t⟩

private theorem transport_unique {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (h : PathLifting) {m m' : FloerModelledDatum T p q k δ}
    (t₁ t₂ : FloerTransport m m')
    (hcls : floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map) :
    t₁.orientation h = t₂.orientation h := by
  obtain ⟨c, _, hc_uniq⟩ := HoferLocal.proved.1 h T p q k δ m' m hcls
  exact (hc_uniq _ ⟨t₁, rfl⟩).trans (hc_uniq _ ⟨t₂, rfl⟩).symm

private theorem frame_ext {A : Type} [AddCommGroup A] [Module ℝ A]
    {a b : DetFrame.Frame A} (h : ∀ i, a i = b i) : a = b := by
  have heq : a.repr.symm = b.repr.symm :=
    LinearEquiv.ext fun f => by
      rw [Basis.repr_symm_apply, Basis.repr_symm_apply]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, h]
  have hrepr : a.repr = b.repr := LinearEquiv.symm_bijective.injective heq
  cases a; cases b
  congr

private theorem push_apply_val {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B)
    (i : Fin (Module.finrank ℝ B)) (j : Fin (Module.finrank ℝ A)) (hij : (j : ℕ) = i) :
    DetFrame.push a u i = u (a j) := by
  unfold DetFrame.push
  rw [Basis.reindex_apply, Basis.map_apply]
  congr 2
  exact Fin.ext (by simp [hij])

private theorem joinedFrame_apply_left {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (e : (A × B) ≃ₗ[ℝ] C) (a : DetFrame.Frame A) (b : DetFrame.Frame B)
    (i : Fin (Module.finrank ℝ C)) (j : Fin (Module.finrank ℝ A)) (hij : (j : ℕ) = i) :
    joinedFrame e a b i = e (a j, 0) := by
  unfold joinedFrame
  rw [Basis.reindex_apply, Basis.map_apply]
  have hsymm :
      (finSumFinEquiv.trans (finCongr (by simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm))).symm i =
        Sum.inl j := by
    apply (finSumFinEquiv.trans (finCongr (by simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm))).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [hij])
  rw [hsymm]
  exact congrArg e (Prod.ext (Basis.prod_apply_inl_fst a b j) (Basis.prod_apply_inl_snd a b j))

private theorem joinedFrame_apply_right {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (e : (A × B) ≃ₗ[ℝ] C) (a : DetFrame.Frame A) (b : DetFrame.Frame B)
    (i : Fin (Module.finrank ℝ C)) (j : Fin (Module.finrank ℝ B))
    (hij : Module.finrank ℝ A + (j : ℕ) = i) :
    joinedFrame e a b i = e (0, b j) := by
  unfold joinedFrame
  rw [Basis.reindex_apply, Basis.map_apply]
  have hsymm :
      (finSumFinEquiv.trans (finCongr (by simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm))).symm i =
        Sum.inr j := by
    apply (finSumFinEquiv.trans (finCongr (by simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm))).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [hij])
  rw [hsymm]
  exact congrArg e (Prod.ext (Basis.prod_apply_inr_fst a b j) (Basis.prod_apply_inr_snd a b j))

private theorem joinedFrame_reassoc_left {A B C AB ABC : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup AB] [Module ℝ AB] [FiniteDimensional ℝ AB]
    [AddCommGroup ABC] [Module ℝ ABC] [FiniteDimensional ℝ ABC]
    (e₁₂ : (A × B) ≃ₗ[ℝ] AB) (eL : (AB × C) ≃ₗ[ℝ] ABC)
    (a : DetFrame.Frame A) (b : DetFrame.Frame B) (c : DetFrame.Frame C) :
    joinedFrame eL (joinedFrame e₁₂ a b) c =
      DetFrame.push
        (joinedFrame (LinearEquiv.refl ℝ (A × (B × C))) a
          (joinedFrame (LinearEquiv.refl ℝ (B × C)) b c))
        (((LinearEquiv.prodAssoc ℝ A B C).symm.trans
          (prodLinearEquiv e₁₂ (LinearEquiv.refl ℝ C))).trans eL) := by
  have hAB : Module.finrank ℝ AB = Module.finrank ℝ A + Module.finrank ℝ B := by
    rw [← e₁₂.finrank_eq, Module.finrank_prod]
  have hBC : Module.finrank ℝ (B × C) = Module.finrank ℝ B + Module.finrank ℝ C :=
    Module.finrank_prod
  have hABC : Module.finrank ℝ ABC = Module.finrank ℝ A + (Module.finrank ℝ B + Module.finrank ℝ C) := by
    rw [← eL.finrank_eq, Module.finrank_prod, hAB, Nat.add_assoc]
  have hK : Module.finrank ℝ (A × (B × C)) = Module.finrank ℝ A + (Module.finrank ℝ B + Module.finrank ℝ C) := by
    rw [Module.finrank_prod, Module.finrank_prod]
  refine frame_ext fun i => ?_
  by_cases h1 : (i : ℕ) < Module.finrank ℝ A
  · let jA : Fin (Module.finrank ℝ A) := ⟨i, h1⟩
    let jAB : Fin (Module.finrank ℝ AB) := ⟨i, by omega⟩
    let jK : Fin (Module.finrank ℝ (A × (B × C))) := ⟨i, by omega⟩
    rw [joinedFrame_apply_left eL _ c i jAB rfl,
      joinedFrame_apply_left e₁₂ a b jAB jA rfl,
      push_apply_val _ _ i jK rfl,
      joinedFrame_apply_left (LinearEquiv.refl ℝ _) a _ jK jA rfl]
    rfl
  · by_cases h2 : (i : ℕ) < Module.finrank ℝ A + Module.finrank ℝ B
    · let jB : Fin (Module.finrank ℝ B) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jAB : Fin (Module.finrank ℝ AB) := ⟨i, by omega⟩
      let jBC : Fin (Module.finrank ℝ (B × C)) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jK : Fin (Module.finrank ℝ (A × (B × C))) := ⟨i, by omega⟩
      rw [joinedFrame_apply_left eL _ c i jAB rfl,
        joinedFrame_apply_right e₁₂ a b jAB jB (by simp [jB, jAB]; omega),
        push_apply_val _ _ i jK rfl,
        joinedFrame_apply_right (LinearEquiv.refl ℝ _) a _ jK jBC (by simp [jBC, jK]; omega),
        joinedFrame_apply_left (LinearEquiv.refl ℝ _) b c jBC jB rfl]
      rfl
    · let jC : Fin (Module.finrank ℝ C) := ⟨(i : ℕ) - (Module.finrank ℝ A + Module.finrank ℝ B), by omega⟩
      let jBC : Fin (Module.finrank ℝ (B × C)) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jK : Fin (Module.finrank ℝ (A × (B × C))) := ⟨i, by omega⟩
      rw [joinedFrame_apply_right eL _ c i jC (by simp [jC, hAB]; omega),
        push_apply_val _ _ i jK rfl,
        joinedFrame_apply_right (LinearEquiv.refl ℝ _) a _ jK jBC (by simp [jBC, jK]; omega),
        joinedFrame_apply_right (LinearEquiv.refl ℝ _) b c jBC jC (by simp [jBC, jC]; omega)]
      change eL (0, c jC) = eL (e₁₂ (0, 0), c jC)
      rw [show (0, 0) = (0 : A × B) from rfl, map_zero]

private theorem joinedFrame_reassoc_right {A B C BC ABC : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup BC] [Module ℝ BC] [FiniteDimensional ℝ BC]
    [AddCommGroup ABC] [Module ℝ ABC] [FiniteDimensional ℝ ABC]
    (e₂₃ : (B × C) ≃ₗ[ℝ] BC) (eR : (A × BC) ≃ₗ[ℝ] ABC)
    (a : DetFrame.Frame A) (b : DetFrame.Frame B) (c : DetFrame.Frame C) :
    joinedFrame eR a (joinedFrame e₂₃ b c) =
      DetFrame.push
        (joinedFrame (LinearEquiv.refl ℝ (A × (B × C))) a
          (joinedFrame (LinearEquiv.refl ℝ (B × C)) b c))
        ((prodLinearEquiv (LinearEquiv.refl ℝ A) e₂₃).trans eR) := by
  have hBC : Module.finrank ℝ BC = Module.finrank ℝ B + Module.finrank ℝ C := by
    rw [← e₂₃.finrank_eq, Module.finrank_prod]
  have hBC' : Module.finrank ℝ (B × C) = Module.finrank ℝ B + Module.finrank ℝ C :=
    Module.finrank_prod
  have hABC : Module.finrank ℝ ABC = Module.finrank ℝ A + (Module.finrank ℝ B + Module.finrank ℝ C) := by
    rw [← eR.finrank_eq, Module.finrank_prod, hBC]
  have hK : Module.finrank ℝ (A × (B × C)) = Module.finrank ℝ A + (Module.finrank ℝ B + Module.finrank ℝ C) := by
    rw [Module.finrank_prod, Module.finrank_prod]
  refine frame_ext fun i => ?_
  by_cases h1 : (i : ℕ) < Module.finrank ℝ A
  · let jA : Fin (Module.finrank ℝ A) := ⟨i, h1⟩
    let jK : Fin (Module.finrank ℝ (A × (B × C))) := ⟨i, by omega⟩
    rw [joinedFrame_apply_left eR a _ i jA rfl,
      push_apply_val _ _ i jK rfl,
      joinedFrame_apply_left (LinearEquiv.refl ℝ _) a _ jK jA rfl]
    change eR (a jA, 0) = eR (a jA, e₂₃ 0)
    rw [map_zero]
  · by_cases h2 : (i : ℕ) < Module.finrank ℝ A + Module.finrank ℝ B
    · let jB : Fin (Module.finrank ℝ B) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jBC : Fin (Module.finrank ℝ BC) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jBC' : Fin (Module.finrank ℝ (B × C)) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jK : Fin (Module.finrank ℝ (A × (B × C))) := ⟨i, by omega⟩
      rw [joinedFrame_apply_right eR a _ i jBC (by simp [jBC]; omega),
        joinedFrame_apply_left e₂₃ b c jBC jB rfl,
        push_apply_val _ _ i jK rfl,
        joinedFrame_apply_right (LinearEquiv.refl ℝ _) a _ jK jBC' (by simp [jBC', jK]; omega),
        joinedFrame_apply_left (LinearEquiv.refl ℝ _) b c jBC' jB rfl]
      rfl
    · let jC : Fin (Module.finrank ℝ C) := ⟨(i : ℕ) - (Module.finrank ℝ A + Module.finrank ℝ B), by omega⟩
      let jBC : Fin (Module.finrank ℝ BC) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jBC' : Fin (Module.finrank ℝ (B × C)) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
      let jK : Fin (Module.finrank ℝ (A × (B × C))) := ⟨i, by omega⟩
      rw [joinedFrame_apply_right eR a _ i jBC (by simp [jBC]; omega),
        joinedFrame_apply_right e₂₃ b c jBC jC (by simp [jBC, jC]; omega),
        push_apply_val _ _ i jK rfl,
        joinedFrame_apply_right (LinearEquiv.refl ℝ _) a _ jK jBC' (by simp [jBC', jK]; omega),
        joinedFrame_apply_right (LinearEquiv.refl ℝ _) b c jBC' jC (by simp [jBC', jC]; omega)]
      rfl

private theorem joinedFrame_push_args {A A' B B' C : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup A'] [Module ℝ A'] [FiniteDimensional ℝ A']
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup B'] [Module ℝ B'] [FiniteDimensional ℝ B']
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    (u : A ≃ₗ[ℝ] A') (v : B ≃ₗ[ℝ] B') (e : (A' × B') ≃ₗ[ℝ] C)
    (a : DetFrame.Frame A) (b : DetFrame.Frame B) :
    joinedFrame e (DetFrame.push a u) (DetFrame.push b v) =
      joinedFrame ((prodLinearEquiv u v).trans e) a b := by
  have hA : Module.finrank ℝ A' = Module.finrank ℝ A := u.finrank_eq.symm
  have hB : Module.finrank ℝ B' = Module.finrank ℝ B := v.finrank_eq.symm
  have hC : Module.finrank ℝ C = Module.finrank ℝ A + Module.finrank ℝ B := by
    rw [← e.finrank_eq, Module.finrank_prod, hA, hB]
  refine frame_ext fun i => ?_
  by_cases h1 : (i : ℕ) < Module.finrank ℝ A
  · let jA : Fin (Module.finrank ℝ A) := ⟨i, h1⟩
    let jA' : Fin (Module.finrank ℝ A') := ⟨i, by omega⟩
    rw [joinedFrame_apply_left e _ _ i jA' rfl,
      push_apply_val a u jA' jA rfl,
      joinedFrame_apply_left _ a b i jA rfl]
    change e (u (a jA), 0) = e (u (a jA), v 0)
    rw [map_zero]
  · let jB : Fin (Module.finrank ℝ B) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
    let jB' : Fin (Module.finrank ℝ B') := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
    rw [joinedFrame_apply_right e _ _ i jB' (by simp [jB', hA]; omega),
      push_apply_val b v jB' jB rfl,
      joinedFrame_apply_right _ a b i jB (by simp [jB]; omega)]
    change e (0, v (b jB)) = e (u 0, v (b jB))
    rw [map_zero]

private theorem push_push_equiv {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B) (v : B ≃ₗ[ℝ] C) :
    DetFrame.push (DetFrame.push a u) v = DetFrame.push a (u.trans v) := by
  refine frame_ext fun i => ?_
  have hBC : Module.finrank ℝ B = Module.finrank ℝ C := v.finrank_eq
  have hAC : Module.finrank ℝ A = Module.finrank ℝ C := (u.trans v).finrank_eq
  let jB : Fin (Module.finrank ℝ B) := ⟨i, by omega⟩
  let jA : Fin (Module.finrank ℝ A) := ⟨i, by omega⟩
  rw [push_apply_val _ v i jB rfl, push_apply_val a u jB jA rfl,
    push_apply_val a (u.trans v) i jA rfl]
  rfl

private theorem push_joinedFrame {A B C C' : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup C'] [Module ℝ C'] [FiniteDimensional ℝ C']
    (e : (A × B) ≃ₗ[ℝ] C) (w : C ≃ₗ[ℝ] C')
    (a : DetFrame.Frame A) (b : DetFrame.Frame B) :
    DetFrame.push (joinedFrame e a b) w = joinedFrame (e.trans w) a b := by
  have hC : Module.finrank ℝ C = Module.finrank ℝ C' := w.finrank_eq
  have hAB : Module.finrank ℝ C = Module.finrank ℝ A + Module.finrank ℝ B := by
    rw [← e.finrank_eq, Module.finrank_prod]
  refine frame_ext fun i => ?_
  let j0 : Fin (Module.finrank ℝ C) := ⟨i, by omega⟩
  rw [push_apply_val _ w i j0 rfl]
  by_cases hlt : (i : ℕ) < Module.finrank ℝ A
  · let j1 : Fin (Module.finrank ℝ A) := ⟨i, hlt⟩
    rw [joinedFrame_apply_left e a b j0 j1 rfl, joinedFrame_apply_left (e.trans w) a b i j1 rfl]
    rfl
  · let j2 : Fin (Module.finrank ℝ B) := ⟨(i : ℕ) - Module.finrank ℝ A, by omega⟩
    rw [joinedFrame_apply_right e a b j0 j2 (by simp [j0, j2]; omega),
      joinedFrame_apply_right (e.trans w) a b i j2 (by simp [j2]; omega)]
    rfl

private theorem stabilizationScalar_symm_one_cast {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y) (L₂ : Aux n₂ →ₗ[ℝ] Y)
    (hs₁ : Function.Surjective (stabilizedValue D L₁))
    (hs₂ : Function.Surjective (stabilizedValue D L₂))
    (hn : n₁ = n₂) (hL : HEq L₁ L₂)
    (k : DetFrame.Frame (stabilizedKernel D L₁)) (f : DetFrame.Frame (Aux n₁)) :
    (stabilizationScalar D hD L₂ hs₂
        (DetFrame.push k (stabilizedKernelCast D L₁ L₂ hn hL))
        (DetFrame.push f (auxCast hn))).symm 1 =
      (stabilizationScalar D hD L₁ hs₁ k f).symm 1 := by
  subst hn
  cases eq_of_heq hL
  have hk : DetFrame.push k (stabilizedKernelCast D L₁ L₁ rfl HEq.rfl) = k := by
    refine frame_ext fun i => ?_
    rw [push_apply_val k _ i i rfl]
    apply Subtype.ext
    apply Prod.ext
    · funext j; rfl
    · rfl
  have hf : DetFrame.push f (auxCast rfl) = f := by
    refine frame_ext fun i => ?_
    rw [push_apply_val f _ i i rfl]
    funext j; rfl
  rw [hk, hf]

private theorem auxToStd_left_eq {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ} (gL : LeftIteratedGluing D L₁ L₂) :
    (((LinearEquiv.prodAssoc ℝ (Aux D.C₁.n) (Aux D.C₂.n) (Aux D.C₃.n)).symm.trans
        (prodLinearEquiv
          ((prodLinearEquiv (auxCast gL.hmatch₁₂.1.symm) (auxCast gL.hmatch₁₂.2.1.symm)).trans
            (gL.S₁₂.e.trans (auxCast gL.hmatchL.1.symm)))
          (auxCast gL.hmatchL.2.1.symm))).trans gL.SL.e).trans gL.auxToStd =
      tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n := by
  apply LinearEquiv.ext
  rintro ⟨a₁, a₂, a₃⟩
  funext i
  change (gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm
      (gL.S₁₂.e.toLinearMap (auxCast gL.hmatch₁₂.1.symm a₁, auxCast gL.hmatch₁₂.2.1.symm a₂)),
    auxCast gL.hmatchL.2.1.symm a₃)) (finCongr gL.dimEq.symm i) =
    Fin.addCases a₁ (fun jk => Fin.addCases a₂ a₃ jk) i
  rw [gL.SL.e_apply]
  have hn1 : gL.S₁₂.n₁ = D.C₁.n := gL.hmatch₁₂.1
  have hn2 : gL.S₁₂.n₂ = D.C₂.n := gL.hmatch₁₂.2.1
  have hnL1 : gL.SL.n₁ = gL.S₁₂.n₁ + gL.S₁₂.n₂ := gL.hmatchL.1
  have hnL2 : gL.SL.n₂ = D.C₃.n := gL.hmatchL.2.1
  refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
  · have hlt : (j : ℕ) < gL.SL.n₁ := by omega
    have h1 : finCongr gL.dimEq.symm (Fin.castAdd (D.C₂.n + D.C₃.n) j) =
        Fin.castAdd gL.SL.n₂ ⟨j, hlt⟩ := Fin.ext rfl
    rw [h1, Fin.addCases_left, Fin.addCases_left]
    change gL.S₁₂.e.toLinearMap (auxCast hn1.symm a₁, auxCast hn2.symm a₂) (finCongr hnL1 ⟨j, hlt⟩) = a₁ j
    rw [gL.S₁₂.e_apply]
    have hlt1 : (j : ℕ) < gL.S₁₂.n₁ := by omega
    have h2 : finCongr hnL1 ⟨j, hlt⟩ = Fin.castAdd gL.S₁₂.n₂ ⟨j, hlt1⟩ := Fin.ext rfl
    rw [h2, Fin.addCases_left]
    rfl
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) jk
    · have hlt : D.C₁.n + (j : ℕ) < gL.SL.n₁ := by omega
      have h1 : finCongr gL.dimEq.symm (Fin.natAdd D.C₁.n (Fin.castAdd D.C₃.n j)) =
          Fin.castAdd gL.SL.n₂ ⟨D.C₁.n + j, hlt⟩ := Fin.ext rfl
      rw [h1, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left]
      change gL.S₁₂.e.toLinearMap (auxCast hn1.symm a₁, auxCast hn2.symm a₂)
          (finCongr hnL1 ⟨D.C₁.n + j, hlt⟩) = a₂ j
      rw [gL.S₁₂.e_apply]
      have hlt2 : (j : ℕ) < gL.S₁₂.n₂ := by omega
      have h2 : finCongr hnL1 ⟨D.C₁.n + j, hlt⟩ = Fin.natAdd gL.S₁₂.n₁ ⟨j, hlt2⟩ :=
        Fin.ext (by simp [hn1])
      rw [h2, Fin.addCases_right]
      rfl
    · have hlt3 : (l : ℕ) < gL.SL.n₂ := by omega
      have h1 : finCongr gL.dimEq.symm (Fin.natAdd D.C₁.n (Fin.natAdd D.C₂.n l)) =
          Fin.natAdd gL.SL.n₁ ⟨l, hlt3⟩ := Fin.ext (by simp [hnL1, hn1, hn2]; omega)
      rw [h1, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      rfl

private theorem auxToStd_right_eq {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ} (gR : RightIteratedGluing D L'₂ L'₁) :
    ((prodLinearEquiv (auxCast gR.hmatchR.1.symm)
        ((prodLinearEquiv (auxCast gR.hmatch₂₃.1.symm) (auxCast gR.hmatch₂₃.2.1.symm)).trans
            (gR.S₂₃.e.trans (auxCast gR.hmatchR.2.1.symm)))).trans gR.SR.e).trans gR.auxToStd =
      tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n := by
  apply LinearEquiv.ext
  rintro ⟨a₁, a₂, a₃⟩
  funext i
  change (gR.SR.e.toLinearMap (auxCast gR.hmatchR.1.symm a₁,
    auxCast gR.hmatchR.2.1.symm
      (gR.S₂₃.e.toLinearMap (auxCast gR.hmatch₂₃.1.symm a₂, auxCast gR.hmatch₂₃.2.1.symm a₃))))
      (finCongr gR.dimEq.symm i) =
    Fin.addCases a₁ (fun jk => Fin.addCases a₂ a₃ jk) i
  rw [gR.SR.e_apply]
  have hn1 : gR.SR.n₁ = D.C₁.n := gR.hmatchR.1
  have hn2 : gR.S₂₃.n₁ = D.C₂.n := gR.hmatch₂₃.1
  have hn3 : gR.S₂₃.n₂ = D.C₃.n := gR.hmatch₂₃.2.1
  have hnR2 : gR.SR.n₂ = gR.S₂₃.n₁ + gR.S₂₃.n₂ := gR.hmatchR.2.1
  refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
  · have hlt1 : (j : ℕ) < gR.SR.n₁ := by omega
    have h1 : finCongr gR.dimEq.symm (Fin.castAdd (D.C₂.n + D.C₃.n) j) =
        Fin.castAdd gR.SR.n₂ ⟨j, hlt1⟩ := Fin.ext rfl
    rw [h1, Fin.addCases_left, Fin.addCases_left]
    rfl
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) jk
    · have hlt23 : (j : ℕ) < gR.SR.n₂ := by omega
      have h1 : finCongr gR.dimEq.symm (Fin.natAdd D.C₁.n (Fin.castAdd D.C₃.n j)) =
          Fin.natAdd gR.SR.n₁ ⟨j, hlt23⟩ := Fin.ext (by simp [hn1])
      rw [h1, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
      change gR.S₂₃.e.toLinearMap (auxCast hn2.symm a₂, auxCast hn3.symm a₃)
          (finCongr hnR2 ⟨j, hlt23⟩) = a₂ j
      rw [gR.S₂₃.e_apply]
      have hlt2 : (j : ℕ) < gR.S₂₃.n₁ := by omega
      have h2 : finCongr hnR2 ⟨j, hlt23⟩ = Fin.castAdd gR.S₂₃.n₂ ⟨j, hlt2⟩ := Fin.ext rfl
      rw [h2, Fin.addCases_left]
      rfl
    · have hlt23 : D.C₂.n + (l : ℕ) < gR.SR.n₂ := by omega
      have h1 : finCongr gR.dimEq.symm (Fin.natAdd D.C₁.n (Fin.natAdd D.C₂.n l)) =
          Fin.natAdd gR.SR.n₁ ⟨D.C₂.n + l, hlt23⟩ := Fin.ext (by simp [hn1])
      rw [h1, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      change gR.S₂₃.e.toLinearMap (auxCast hn2.symm a₂, auxCast hn3.symm a₃)
          (finCongr hnR2 ⟨D.C₂.n + l, hlt23⟩) = a₃ l
      rw [gR.S₂₃.e_apply]
      have hlt3 : (l : ℕ) < gR.S₂₃.n₂ := by omega
      have h2 : finCongr hnR2 ⟨D.C₂.n + l, hlt23⟩ = Fin.natAdd gR.S₂₃.n₁ ⟨l, hlt3⟩ :=
        Fin.ext (by simp [hn2])
      rw [h2, Fin.addCases_right]
      rfl

private theorem build_leftIterated {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hPreglue : FloerGluingPreglue) (hLinear : FloerGluingLinear)
    (Φ : FloerGluingFamily T k δ) (hCompΦ : FloerGluingFamilyComputed Φ)
    (D : SmoothTripleData T p q r s k δ) (M : ℝ) :
    ∃ (L₁ L₂ : ℝ) (gL : LeftIteratedGluing D L₁ L₂),
      M ≤ L₁ ∧ M + L₁ ≤ L₂ ∧
      FloerGluingFormula gL.d₁₂ gL.S₁₂ gL.κ₁₂
        (Φ p q r D.m₁ D.m₂ gL.d₁₂.glued D.h₁₂ gL.d₁₂.gluedClass) ∧
      FloerGluingFormula gL.dL gL.SL gL.κL
        (Φ p r s gL.d₁₂.glued D.m₃ gL.dL.glued
          (isPregluing_matches_right gL.hpre₁₂ D.h₂₃) gL.dL.gluedClass) := by
  obtain ⟨L_p12, hL_p12⟩ := hPreglue.1 D.m₁ D.m₂ D.h₁₂ D.A_q
  obtain ⟨L_l12, hL_l12⟩ := hLinear D.m₁ D.m₂ D.h₁₂ D.A_q D.C₁ D.C₂
    (stdAuxInnerProduct (D.C₁.n + D.C₂.n))
  obtain ⟨R_c12, hR_c12⟩ := hCompΦ p q r D.m₁ D.m₂ D.h₁₂ D.A_q
  let L₁ : ℝ := max M (max L_p12 (max L_l12 (R_c12 D.C₁.n D.C₂.n D.C₁.L D.C₂.L
    (stdAuxInnerProduct (D.C₁.n + D.C₂.n)).inner)))
  obtain ⟨d₁₂, hpre₁₂, hl2₁₂⟩ := hL_p12 L₁ (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨S₁₂, κ₁₂, hmatch₁₂, hglued₁₂⟩ := hL_l12 L₁ d₁₂ hpre₁₂ hl2₁₂
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hform₁₂ : FloerGluingFormula d₁₂ S₁₂ κ₁₂
      (Φ p q r D.m₁ D.m₂ d₁₂.glued D.h₁₂ d₁₂.gluedClass) := by
    have hRle : R_c12 S₁₂.n₁ S₁₂.n₂ S₁₂.L₁ S₁₂.L₂ S₁₂.innerF ≤ L₁ := by
      rcases hmatch₁₂ with ⟨hn1, hn2, hL1, hL2, hI⟩
      have heq : R_c12 S₁₂.n₁ S₁₂.n₂ S₁₂.L₁ S₁₂.L₂ S₁₂.innerF =
          R_c12 D.C₁.n D.C₂.n D.C₁.L D.C₂.L (stdAuxInnerProduct (D.C₁.n + D.C₂.n)).inner := by
        cases S₁₂; dsimp only at hn1 hn2 hL1 hL2 hI; subst hn1; subst hn2
        cases eq_of_heq hL1; cases eq_of_heq hL2; cases eq_of_heq hI; rfl
      rw [heq]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    exact hR_c12 L₁ d₁₂ S₁₂ κ₁₂ hpre₁₂ hRle hglued₁₂
  have hm₁₂_3 : d₁₂.glued.stage.path.matches D.m₃.stage.path :=
    isPregluing_matches_right hpre₁₂ D.h₂₃
  let C₁₂ : FloerCompactStabilization d₁₂.glued := ⟨S₁₂.n₁ + S₁₂.n₂, S₁₂.L₃, S₁₂.surj₃, S₁₂.away₃⟩
  obtain ⟨L_pL, hL_pL⟩ := hPreglue.1 d₁₂.glued D.m₃ hm₁₂_3 D.A_r
  obtain ⟨L_lL, hL_lL⟩ := hLinear d₁₂.glued D.m₃ hm₁₂_3 D.A_r C₁₂ D.C₃
    (stdAuxInnerProduct (C₁₂.n + D.C₃.n))
  obtain ⟨R_cL, hR_cL⟩ := hCompΦ p r s d₁₂.glued D.m₃ hm₁₂_3 D.A_r
  let L₂ : ℝ := max (M + L₁) (max L_pL (max L_lL (R_cL C₁₂.n D.C₃.n C₁₂.L D.C₃.L
    (stdAuxInnerProduct (C₁₂.n + D.C₃.n)).inner)))
  obtain ⟨dL, hpreL, hl2L⟩ := hL_pL L₂ (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨SL, κL, hmatchL, hgluedL⟩ := hL_lL L₂ dL hpreL hl2L
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hformL : FloerGluingFormula dL SL κL
      (Φ p r s d₁₂.glued D.m₃ dL.glued hm₁₂_3 dL.gluedClass) := by
    have hRle : R_cL SL.n₁ SL.n₂ SL.L₁ SL.L₂ SL.innerF ≤ L₂ := by
      rcases hmatchL with ⟨hn1, hn2, hL1, hL2, hI⟩
      have heq : R_cL SL.n₁ SL.n₂ SL.L₁ SL.L₂ SL.innerF =
          R_cL C₁₂.n D.C₃.n C₁₂.L D.C₃.L (stdAuxInnerProduct (C₁₂.n + D.C₃.n)).inner := by
        cases SL; dsimp only at hn1 hn2 hL1 hL2 hI; subst hn1; subst hn2
        cases eq_of_heq hL1; cases eq_of_heq hL2; cases eq_of_heq hI; rfl
      rw [heq]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    exact hR_cL L₂ dL SL κL hpreL hRle hgluedL
  exact ⟨L₁, L₂,
    ⟨d₁₂, hpre₁₂, hl2₁₂, S₁₂, κ₁₂, hmatch₁₂, hglued₁₂, dL, hpreL, hl2L, SL, κL, hmatchL, hgluedL⟩,
    le_max_left _ _, le_max_left _ _, hform₁₂, hformL⟩

private theorem build_rightIterated {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hPreglue : FloerGluingPreglue) (hLinear : FloerGluingLinear)
    (Φ : FloerGluingFamily T k δ) (hCompΦ : FloerGluingFamilyComputed Φ)
    (D : SmoothTripleData T p q r s k δ) (M : ℝ) :
    ∃ (L'₂ L'₁ : ℝ) (gR : RightIteratedGluing D L'₂ L'₁),
      M ≤ L'₂ ∧ M + L'₂ ≤ L'₁ ∧
      FloerGluingFormula gR.d₂₃ gR.S₂₃ gR.κ₂₃
        (Φ q r s D.m₂ D.m₃ gR.d₂₃.glued D.h₂₃ gR.d₂₃.gluedClass) ∧
      FloerGluingFormula gR.dR gR.SR gR.κR
        (Φ p q s D.m₁ gR.d₂₃.glued gR.dR.glued
          (isPregluing_matches_left gR.hpre₂₃ D.h₁₂) gR.dR.gluedClass) := by
  obtain ⟨L_p23, hL_p23⟩ := hPreglue.1 D.m₂ D.m₃ D.h₂₃ D.A_r
  obtain ⟨L_l23, hL_l23⟩ := hLinear D.m₂ D.m₃ D.h₂₃ D.A_r D.C₂ D.C₃
    (stdAuxInnerProduct (D.C₂.n + D.C₃.n))
  obtain ⟨R_c23, hR_c23⟩ := hCompΦ q r s D.m₂ D.m₃ D.h₂₃ D.A_r
  let L'₂ : ℝ := max M (max L_p23 (max L_l23 (R_c23 D.C₂.n D.C₃.n D.C₂.L D.C₃.L
    (stdAuxInnerProduct (D.C₂.n + D.C₃.n)).inner)))
  obtain ⟨d₂₃, hpre₂₃, hl2₂₃⟩ := hL_p23 L'₂ (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨S₂₃, κ₂₃, hmatch₂₃, hglued₂₃⟩ := hL_l23 L'₂ d₂₃ hpre₂₃ hl2₂₃
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hform₂₃ : FloerGluingFormula d₂₃ S₂₃ κ₂₃
      (Φ q r s D.m₂ D.m₃ d₂₃.glued D.h₂₃ d₂₃.gluedClass) := by
    have hRle : R_c23 S₂₃.n₁ S₂₃.n₂ S₂₃.L₁ S₂₃.L₂ S₂₃.innerF ≤ L'₂ := by
      rcases hmatch₂₃ with ⟨hn1, hn2, hL1, hL2, hI⟩
      have heq : R_c23 S₂₃.n₁ S₂₃.n₂ S₂₃.L₁ S₂₃.L₂ S₂₃.innerF =
          R_c23 D.C₂.n D.C₃.n D.C₂.L D.C₃.L (stdAuxInnerProduct (D.C₂.n + D.C₃.n)).inner := by
        cases S₂₃; dsimp only at hn1 hn2 hL1 hL2 hI; subst hn1; subst hn2
        cases eq_of_heq hL1; cases eq_of_heq hL2; cases eq_of_heq hI; rfl
      rw [heq]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    exact hR_c23 L'₂ d₂₃ S₂₃ κ₂₃ hpre₂₃ hRle hglued₂₃
  have hm₁_23 : D.m₁.stage.path.matches d₂₃.glued.stage.path :=
    isPregluing_matches_left hpre₂₃ D.h₁₂
  let C₂₃ : FloerCompactStabilization d₂₃.glued := ⟨S₂₃.n₁ + S₂₃.n₂, S₂₃.L₃, S₂₃.surj₃, S₂₃.away₃⟩
  obtain ⟨L_pR, hL_pR⟩ := hPreglue.1 D.m₁ d₂₃.glued hm₁_23 D.A_q
  obtain ⟨L_lR, hL_lR⟩ := hLinear D.m₁ d₂₃.glued hm₁_23 D.A_q D.C₁ C₂₃
    (stdAuxInnerProduct (D.C₁.n + C₂₃.n))
  obtain ⟨R_cR, hR_cR⟩ := hCompΦ p q s D.m₁ d₂₃.glued hm₁_23 D.A_q
  let L'₁ : ℝ := max (M + L'₂) (max L_pR (max L_lR (R_cR D.C₁.n C₂₃.n D.C₁.L C₂₃.L
    (stdAuxInnerProduct (D.C₁.n + C₂₃.n)).inner)))
  obtain ⟨dR, hpreR, hl2R⟩ := hL_pR L'₁ (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨SR, κR, hmatchR, hgluedR⟩ := hL_lR L'₁ dR hpreR hl2R
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hformR : FloerGluingFormula dR SR κR
      (Φ p q s D.m₁ d₂₃.glued dR.glued hm₁_23 dR.gluedClass) := by
    have hRle : R_cR SR.n₁ SR.n₂ SR.L₁ SR.L₂ SR.innerF ≤ L'₁ := by
      rcases hmatchR with ⟨hn1, hn2, hL1, hL2, hI⟩
      have heq : R_cR SR.n₁ SR.n₂ SR.L₁ SR.L₂ SR.innerF =
          R_cR D.C₁.n C₂₃.n D.C₁.L C₂₃.L (stdAuxInnerProduct (D.C₁.n + C₂₃.n)).inner := by
        cases SR; dsimp only at hn1 hn2 hL1 hL2 hI; subst hn1; subst hn2
        cases eq_of_heq hL1; cases eq_of_heq hL2; cases eq_of_heq hI; rfl
      rw [heq]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    exact hR_cR L'₁ dR SR κR hpreR hRle hgluedR
  exact ⟨L'₂, L'₁,
    ⟨d₂₃, hpre₂₃, hl2₂₃, S₂₃, κ₂₃, hmatch₂₃, hglued₂₃, dR, hpreR, hl2R, SR, κR, hmatchR, hgluedR⟩,
    le_max_left _ _, le_max_left _ _, hform₂₃, hformR⟩

private theorem eval_transport_vL_vR {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hTrans : TripleFamilyTransportStep) (h : PathLifting)
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (hsurj : ∀ τ : Interval,
      Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (Ψ : Interval → (D.K →L[ℝ] Aux D.n × F.W)) (hΨ_cont : Continuous Ψ)
    (hProj : ∀ τ : Interval, TripleOrthogonalProj F τ (Ψ τ))
    (hdet0 : 0 < LinearMap.det ((hProj 0).equiv.symm.toLinearMap ∘ₗ F.leftIteratedEquiv.toLinearMap))
    (hdet1 : 0 < LinearMap.det ((hProj 1).equiv.symm.toLinearMap ∘ₗ F.rightIteratedEquiv.toLinearMap))
    (kV : DetFrame.Frame D.K) (fV : DetFrame.Frame (Aux D.n))
    (φ : gL.dL.glued.orientation) :
    (F.transport.orientation h φ).val
        ((stabilizationScalar gR.dR.glued.op gR.dR.glued.fredholm gR.SR.L₃ gR.SR.surj₃
          (DetFrame.push kV gR.iteratedKernelEquiv)
          (DetFrame.push fV gR.auxToStd.symm)).symm 1) =
      φ.val
        ((stabilizationScalar gL.dL.glued.op gL.dL.glued.fredholm gL.SL.L₃ gL.SL.surj₃
          (DetFrame.push kV gL.iteratedKernelEquiv)
          (DetFrame.push fV gL.auxToStd.symm)).symm 1) := by
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  have hs0 : Function.Surjective (stabilizedValue (conjugated gL.dL.glued.op F.entry F.exit)
      (F.M 0).toLinearMap) := by
    have hsrc : (F.path 0).val = conjugated gL.dL.glued.op F.entry F.exit :=
      congrArg Subtype.val F.path.source
    simpa only [hsrc] using hsurj 0
  have hs1 : Function.Surjective (stabilizedValue (conjugated gR.dR.glued.op F.entry' F.exit')
      (F.M 1).toLinearMap) := by
    have htgt : (F.path 1).val = conjugated gR.dR.glued.op F.entry' F.exit' :=
      congrArg Subtype.val F.path.target
    simpa only [htgt] using hsurj 1
  have hpath := hTrans.1 h F.path F.M F.continuous_M hsurj Ψ hΨ_cont
    (fun τ => (hProj τ).mem) (fun τ => (hProj τ).bijective)
    kV fV F.leftIteratedEquiv F.rightIteratedEquiv hdet0 hdet1 hs0 hs1
    (F.conj.orientation gL.dL.glued.op F.entry F.exit gL.dL.glued.fredholm φ)
  have hconj0 := hTrans.2 gL.dL.glued.op gL.dL.glued.fredholm F.entry F.exit F.conj
    gL.SL.L₃ (F.M 0).toLinearMap gL.SL.surj₃ hs0 gL.auxToStd (fun a => (F.M_zero a).symm)
    (DetFrame.push kV gL.iteratedKernelEquiv) (DetFrame.push fV gL.auxToStd.symm) φ
  have hconj1 := hTrans.2 gR.dR.glued.op gR.dR.glued.fredholm F.entry' F.exit' F.conj'
    gR.SR.L₃ (F.M 1).toLinearMap gR.SR.surj₃ hs1 gR.auxToStd (fun a => (F.M_one a).symm)
    (DetFrame.push kV gR.iteratedKernelEquiv) (DetFrame.push fV gR.auxToStd.symm)
    (F.transport.orientation h φ)
  have hstep1 :
      F.conj'.orientation gR.dR.glued.op F.entry' F.exit' gR.dR.glued.fredholm
          (F.transport.orientation h φ) =
        pathTransport h F.path
          (F.conj.orientation gL.dL.glued.op F.entry F.exit gL.dL.glued.fredholm φ) := by
    change F.conj'.orientation gR.dR.glued.op F.entry' F.exit' gR.dR.glued.fredholm
        ((F.conj'.orientation gR.dR.glued.op F.entry' F.exit' gR.dR.glued.fredholm).symm
          (pathTransport h F.path
            (F.conj.orientation gL.dL.glued.op F.entry F.exit gL.dL.glued.fredholm φ))) = _
    exact (F.conj'.orientation gR.dR.glued.op F.entry' F.exit' gR.dR.glued.fredholm).apply_symm_apply _
  have hf0 : DetFrame.push (DetFrame.push fV gL.auxToStd.symm) gL.auxToStd = fV := by
    rw [push_push_equiv]
    refine frame_ext fun i => ?_
    rw [push_apply_val fV _ i i rfl]
    exact gL.auxToStd.apply_symm_apply _
  have hf1 : DetFrame.push (DetFrame.push fV gR.auxToStd.symm) gR.auxToStd = fV := by
    rw [push_push_equiv]
    refine frame_ext fun i => ?_
    rw [push_apply_val fV _ i i rfl]
    exact gR.auxToStd.apply_symm_apply _
  have hk0 :
      DetFrame.push (DetFrame.push kV gL.iteratedKernelEquiv)
          (stabilizedKernelConj gL.dL.glued.op F.entry F.exit gL.SL.L₃ (F.M 0).toLinearMap
            gL.auxToStd (fun a => (F.M_zero a).symm)) =
        DetFrame.push kV
          (F.leftIteratedEquiv.trans (stabilizedKernelEq (congrArg Subtype.val F.path.source))) := by
    rw [push_push_equiv]
    congr 1
  have hk1 :
      DetFrame.push (DetFrame.push kV gR.iteratedKernelEquiv)
          (stabilizedKernelConj gR.dR.glued.op F.entry' F.exit' gR.SR.L₃ (F.M 1).toLinearMap
            gR.auxToStd (fun a => (F.M_one a).symm)) =
        DetFrame.push kV
          (F.rightIteratedEquiv.trans (stabilizedKernelEq (congrArg Subtype.val F.path.target))) := by
    rw [push_push_equiv]
    congr 1
  rw [hk0, hf0] at hconj0
  rw [hk1, hf1, hstep1] at hconj1
  exact hconj1.symm.trans (hpath.trans hconj0)

private noncomputable def kernelFrame {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y) : DetFrame.Frame (stabilizedKernel D L) :=
  letI : FiniteDimensional ℝ (stabilizedKernel D L) := stabilized_finite D L hD
  letI : Module.Free ℝ (stabilizedKernel D L) := Module.Free.of_divisionRing ℝ _
  Module.finBasis ℝ (stabilizedKernel D L)

private theorem finrank_prod_equiv {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (hA : FiniteDimensional ℝ A) (hB : FiniteDimensional ℝ B) (e : (A × B) ≃ₗ[ℝ] C) :
    Module.finrank ℝ C = Module.finrank ℝ A + Module.finrank ℝ B := by
  rw [← e.finrank_eq, Module.finrank_prod]

private theorem vL_frame_eq {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ} (gL : LeftIteratedGluing D L₁ L₂)
    (k₁ : DetFrame.Frame (stabilizedKernel D.m₁.op D.C₁.L))
    (k₂ : DetFrame.Frame (stabilizedKernel D.m₂.op D.C₂.L))
    (k₃ : DetFrame.Frame (stabilizedKernel D.m₃.op D.C₃.L))
    (f₁ : DetFrame.Frame (Aux D.C₁.n)) (f₂ : DetFrame.Frame (Aux D.C₂.n))
    (f₃ : DetFrame.Frame (Aux D.C₃.n)) :
    let kV : DetFrame.Frame D.K :=
      joinedFrame (LinearEquiv.refl ℝ _) k₁ (joinedFrame (LinearEquiv.refl ℝ _) k₂ k₃)
    let fV : DetFrame.Frame (Aux D.n) :=
      DetFrame.push
        (joinedFrame (LinearEquiv.refl ℝ _) f₁ (joinedFrame (LinearEquiv.refl ℝ _) f₂ f₃))
        (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n)
    let e1L := stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
    let e2L := stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
    let e12L := stabilizedKernelCast gL.d₁₂.glued.op gL.S₁₂.L₃ gL.SL.L₁ gL.hmatchL.1.symm gL.hmatchL.2.2.1.symm
    let e3L := stabilizedKernelCast D.m₃.op D.C₃.L gL.SL.L₂ gL.hmatchL.2.1.symm gL.hmatchL.2.2.2.1.symm
    DetFrame.push kV gL.iteratedKernelEquiv =
      joinedFrame gL.κL
        (DetFrame.push (joinedFrame gL.κ₁₂ (DetFrame.push k₁ e1L) (DetFrame.push k₂ e2L)) e12L)
        (DetFrame.push k₃ e3L) ∧
    DetFrame.push fV gL.auxToStd.symm =
      joinedFrame gL.SL.e
        (DetFrame.push (joinedFrame gL.S₁₂.e
          (DetFrame.push f₁ (auxCast gL.hmatch₁₂.1.symm))
          (DetFrame.push f₂ (auxCast gL.hmatch₁₂.2.1.symm))) (auxCast gL.hmatchL.1.symm))
        (DetFrame.push f₃ (auxCast gL.hmatchL.2.1.symm)) := by
  intro kV fV e1L e2L e12L e3L
  constructor
  · haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) := stabilized_finite _ _ D.m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) := stabilized_finite _ _ D.m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) := stabilized_finite _ _ D.m₃.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op gL.S₁₂.L₁) := stabilized_finite _ _ D.m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op gL.S₁₂.L₂) := stabilized_finite _ _ D.m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel gL.d₁₂.glued.op gL.S₁₂.L₃) := stabilized_finite _ _ gL.d₁₂.glued.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel gL.d₁₂.glued.op gL.SL.L₁) := stabilized_finite _ _ gL.d₁₂.glued.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op gL.SL.L₂) := stabilized_finite _ _ D.m₃.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel gL.dL.glued.op gL.SL.L₃) := stabilized_finite _ _ gL.dL.glued.fredholm
    rw [joinedFrame_push_args e1L e2L gL.κ₁₂ k₁ k₂, push_joinedFrame _ e12L]
    have h2 :
        joinedFrame gL.κL
          (joinedFrame (((prodLinearEquiv e1L e2L).trans gL.κ₁₂).trans e12L) k₁ k₂)
          (DetFrame.push k₃ e3L) =
        joinedFrame ((prodLinearEquiv (LinearEquiv.refl ℝ _) e3L).trans gL.κL)
          (joinedFrame (((prodLinearEquiv e1L e2L).trans gL.κ₁₂).trans e12L) k₁ k₂) k₃ := by
      rw [← joinedFrame_push_args (LinearEquiv.refl ℝ _) e3L gL.κL _ k₃]
      congr 1
      refine frame_ext fun i => ?_
      rw [push_apply_val _ _ i i rfl]
      rfl
    rw [h2, joinedFrame_reassoc_left]
    congr 1
  · have hpush :
        DetFrame.push
          (joinedFrame gL.SL.e
            (DetFrame.push (joinedFrame gL.S₁₂.e
              (DetFrame.push f₁ (auxCast gL.hmatch₁₂.1.symm))
              (DetFrame.push f₂ (auxCast gL.hmatch₁₂.2.1.symm))) (auxCast gL.hmatchL.1.symm))
            (DetFrame.push f₃ (auxCast gL.hmatchL.2.1.symm)))
          gL.auxToStd = fV := by
      rw [joinedFrame_push_args (auxCast gL.hmatch₁₂.1.symm) (auxCast gL.hmatch₁₂.2.1.symm)
        gL.S₁₂.e f₁ f₂, push_joinedFrame _ (auxCast gL.hmatchL.1.symm)]
      have h2 :
          joinedFrame gL.SL.e
            (joinedFrame (((prodLinearEquiv (auxCast gL.hmatch₁₂.1.symm)
              (auxCast gL.hmatch₁₂.2.1.symm)).trans gL.S₁₂.e).trans
              (auxCast gL.hmatchL.1.symm)) f₁ f₂)
            (DetFrame.push f₃ (auxCast gL.hmatchL.2.1.symm)) =
          joinedFrame ((prodLinearEquiv (LinearEquiv.refl ℝ _)
              (auxCast gL.hmatchL.2.1.symm)).trans gL.SL.e)
            (joinedFrame (((prodLinearEquiv (auxCast gL.hmatch₁₂.1.symm)
              (auxCast gL.hmatch₁₂.2.1.symm)).trans gL.S₁₂.e).trans
              (auxCast gL.hmatchL.1.symm)) f₁ f₂)
            f₃ := by
        rw [← joinedFrame_push_args (LinearEquiv.refl ℝ _) (auxCast gL.hmatchL.2.1.symm)
          gL.SL.e _ f₃]
        congr 1
        refine frame_ext fun i => ?_
        rw [push_apply_val _ _ i i rfl]
        rfl
      rw [h2, joinedFrame_reassoc_left, push_push_equiv]
      have heq := auxToStd_left_eq gL
      dsimp only [fV]
      rw [← heq]
      congr 1
    rw [← hpush, push_push_equiv]
    refine frame_ext fun i => ?_
    rw [push_apply_val _ _ i i rfl]
    exact gL.auxToStd.symm_apply_apply _

private theorem vR_frame_eq {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ} (gR : RightIteratedGluing D L'₂ L'₁)
    (k₁ : DetFrame.Frame (stabilizedKernel D.m₁.op D.C₁.L))
    (k₂ : DetFrame.Frame (stabilizedKernel D.m₂.op D.C₂.L))
    (k₃ : DetFrame.Frame (stabilizedKernel D.m₃.op D.C₃.L))
    (f₁ : DetFrame.Frame (Aux D.C₁.n)) (f₂ : DetFrame.Frame (Aux D.C₂.n))
    (f₃ : DetFrame.Frame (Aux D.C₃.n)) :
    let kV : DetFrame.Frame D.K :=
      joinedFrame (LinearEquiv.refl ℝ _) k₁ (joinedFrame (LinearEquiv.refl ℝ _) k₂ k₃)
    let fV : DetFrame.Frame (Aux D.n) :=
      DetFrame.push
        (joinedFrame (LinearEquiv.refl ℝ _) f₁ (joinedFrame (LinearEquiv.refl ℝ _) f₂ f₃))
        (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n)
    let e1R := stabilizedKernelCast D.m₁.op D.C₁.L gR.SR.L₁ gR.hmatchR.1.symm gR.hmatchR.2.2.1.symm
    let e2R := stabilizedKernelCast D.m₂.op D.C₂.L gR.S₂₃.L₁ gR.hmatch₂₃.1.symm gR.hmatch₂₃.2.2.1.symm
    let e3R := stabilizedKernelCast D.m₃.op D.C₃.L gR.S₂₃.L₂ gR.hmatch₂₃.2.1.symm gR.hmatch₂₃.2.2.2.1.symm
    let e23R := stabilizedKernelCast gR.d₂₃.glued.op gR.S₂₃.L₃ gR.SR.L₂ gR.hmatchR.2.1.symm gR.hmatchR.2.2.2.1.symm
    DetFrame.push kV gR.iteratedKernelEquiv =
      joinedFrame gR.κR (DetFrame.push k₁ e1R)
        (DetFrame.push (joinedFrame gR.κ₂₃ (DetFrame.push k₂ e2R) (DetFrame.push k₃ e3R)) e23R) ∧
    DetFrame.push fV gR.auxToStd.symm =
      joinedFrame gR.SR.e (DetFrame.push f₁ (auxCast gR.hmatchR.1.symm))
        (DetFrame.push (joinedFrame gR.S₂₃.e
          (DetFrame.push f₂ (auxCast gR.hmatch₂₃.1.symm))
          (DetFrame.push f₃ (auxCast gR.hmatch₂₃.2.1.symm))) (auxCast gR.hmatchR.2.1.symm)) := by
  intro kV fV e1R e2R e3R e23R
  constructor
  · haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) := stabilized_finite _ _ D.m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) := stabilized_finite _ _ D.m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) := stabilized_finite _ _ D.m₃.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op gR.S₂₃.L₁) := stabilized_finite _ _ D.m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op gR.S₂₃.L₂) := stabilized_finite _ _ D.m₃.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel gR.d₂₃.glued.op gR.S₂₃.L₃) := stabilized_finite _ _ gR.d₂₃.glued.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op gR.SR.L₁) := stabilized_finite _ _ D.m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel gR.d₂₃.glued.op gR.SR.L₂) := stabilized_finite _ _ gR.d₂₃.glued.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel gR.dR.glued.op gR.SR.L₃) := stabilized_finite _ _ gR.dR.glued.fredholm
    rw [joinedFrame_push_args e2R e3R gR.κ₂₃ k₂ k₃, push_joinedFrame _ e23R]
    have h2 :
        joinedFrame gR.κR (DetFrame.push k₁ e1R)
          (joinedFrame (((prodLinearEquiv e2R e3R).trans gR.κ₂₃).trans e23R) k₂ k₃) =
        joinedFrame ((prodLinearEquiv e1R (LinearEquiv.refl ℝ _)).trans gR.κR) k₁
          (joinedFrame (((prodLinearEquiv e2R e3R).trans gR.κ₂₃).trans e23R) k₂ k₃) := by
      rw [← joinedFrame_push_args e1R (LinearEquiv.refl ℝ _) gR.κR k₁ _]
      congr 1
      refine frame_ext fun i => ?_
      rw [push_apply_val _ _ i i rfl]
      rfl
    rw [h2, joinedFrame_reassoc_right]
    congr 1
  · have hpush :
        DetFrame.push
          (joinedFrame gR.SR.e (DetFrame.push f₁ (auxCast gR.hmatchR.1.symm))
            (DetFrame.push (joinedFrame gR.S₂₃.e
              (DetFrame.push f₂ (auxCast gR.hmatch₂₃.1.symm))
              (DetFrame.push f₃ (auxCast gR.hmatch₂₃.2.1.symm))) (auxCast gR.hmatchR.2.1.symm)))
          gR.auxToStd = fV := by
      rw [joinedFrame_push_args (auxCast gR.hmatch₂₃.1.symm) (auxCast gR.hmatch₂₃.2.1.symm)
        gR.S₂₃.e f₂ f₃, push_joinedFrame _ (auxCast gR.hmatchR.2.1.symm)]
      have h2 :
          joinedFrame gR.SR.e (DetFrame.push f₁ (auxCast gR.hmatchR.1.symm))
            (joinedFrame (((prodLinearEquiv (auxCast gR.hmatch₂₃.1.symm)
              (auxCast gR.hmatch₂₃.2.1.symm)).trans gR.S₂₃.e).trans
              (auxCast gR.hmatchR.2.1.symm)) f₂ f₃) =
          joinedFrame ((prodLinearEquiv (auxCast gR.hmatchR.1.symm)
              (LinearEquiv.refl ℝ _)).trans gR.SR.e) f₁
            (joinedFrame (((prodLinearEquiv (auxCast gR.hmatch₂₃.1.symm)
              (auxCast gR.hmatch₂₃.2.1.symm)).trans gR.S₂₃.e).trans
              (auxCast gR.hmatchR.2.1.symm)) f₂ f₃) := by
        rw [← joinedFrame_push_args (auxCast gR.hmatchR.1.symm) (LinearEquiv.refl ℝ _)
          gR.SR.e f₁ _]
        congr 1
        refine frame_ext fun i => ?_
        rw [push_apply_val _ _ i i rfl]
        rfl
      rw [h2, joinedFrame_reassoc_right, push_push_equiv]
      have heq := auxToStd_right_eq gR
      dsimp only [fV]
      rw [← heq]
      congr 1
    rw [← hpush, push_push_equiv]
    refine frame_ext fun i => ?_
    rw [push_apply_val _ _ i i rfl]
    exact gR.auxToStd.symm_apply_apply _

private theorem sign_assoc_alg (d₁ d₂ n₁ n₂ n₃ : ℕ) (u v w : ℝ) :
    (-1 : ℝ) ^ ((d₁ + d₂ + (n₁ + n₂)) * n₃) *
        ((-1 : ℝ) ^ ((d₁ + n₁) * n₂) * (u * v) * w) =
      (-1 : ℝ) ^ ((d₁ + n₁) * (n₂ + n₃)) *
        (u * ((-1 : ℝ) ^ ((d₂ + n₂) * n₃) * (v * w))) := by
  have hexp : (d₁ + d₂ + (n₁ + n₂)) * n₃ + (d₁ + n₁) * n₂ =
      (d₁ + n₁) * (n₂ + n₃) + (d₂ + n₂) * n₃ := by ring
  have hpow :
      (-1 : ℝ) ^ ((d₁ + d₂ + (n₁ + n₂)) * n₃) * (-1 : ℝ) ^ ((d₁ + n₁) * n₂) =
      (-1 : ℝ) ^ ((d₁ + n₁) * (n₂ + n₃)) * (-1 : ℝ) ^ ((d₂ + n₂) * n₃) := by
    rw [← pow_add, ← pow_add, hexp]
  calc (-1 : ℝ) ^ ((d₁ + d₂ + (n₁ + n₂)) * n₃) * ((-1 : ℝ) ^ ((d₁ + n₁) * n₂) * (u * v) * w)
      = ((-1 : ℝ) ^ ((d₁ + d₂ + (n₁ + n₂)) * n₃) * (-1 : ℝ) ^ ((d₁ + n₁) * n₂)) * (u * v * w) := by ring
    _ = ((-1 : ℝ) ^ ((d₁ + n₁) * (n₂ + n₃)) * (-1 : ℝ) ^ ((d₂ + n₂) * n₃)) * (u * v * w) := by rw [hpow]
    _ = (-1 : ℝ) ^ ((d₁ + n₁) * (n₂ + n₃)) * (u * ((-1 : ℝ) ^ ((d₂ + n₂) * n₃) * (v * w))) := by ring

private theorem orientation_eq_of_eval_real {T : FloerTarget} {p s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p s k δ) (v : determinantModel m.op) (hv : v ≠ 0)
    (x y : m.orientation) (hxy : (x.val v : ℝ) = (y.val v : ℝ)) : x = y := by
  have hfr : Module.finrank ℝ (determinantModel m.op) = 1 :=
    determinantModel_rank m.op m.fredholm
  haveI : FiniteDimensional ℝ (determinantModel m.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; exact one_pos)
  apply (orientationEvalEquiv hfr v hv).injective
  simp only [orientationEvalEquiv_apply]
  exact Int.cast_injective (α := ℝ) hxy

private theorem eval_left_iterated {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ} (gL : LeftIteratedGluing D L₁ L₂)
    (φ₁₂ : (D.m₁.orientation ⊗[ℤ] D.m₂.orientation) ≃ₗ[ℤ] gL.d₁₂.glued.orientation)
    (φL : (gL.d₁₂.glued.orientation ⊗[ℤ] D.m₃.orientation) ≃ₗ[ℤ] gL.dL.glued.orientation)
    (hform₁₂ : FloerGluingFormula gL.d₁₂ gL.S₁₂ gL.κ₁₂ φ₁₂)
    (hformL : FloerGluingFormula gL.dL gL.SL gL.κL φL)
    (k₁ : DetFrame.Frame (stabilizedKernel D.m₁.op D.C₁.L))
    (k₂ : DetFrame.Frame (stabilizedKernel D.m₂.op D.C₂.L))
    (k₃ : DetFrame.Frame (stabilizedKernel D.m₃.op D.C₃.L))
    (f₁ : DetFrame.Frame (Aux D.C₁.n)) (f₂ : DetFrame.Frame (Aux D.C₂.n))
    (f₃ : DetFrame.Frame (Aux D.C₃.n))
    (y₁ : D.m₁.orientation) (y₂ : D.m₂.orientation) (y₃ : D.m₃.orientation) :
    let kV : DetFrame.Frame D.K :=
      joinedFrame (LinearEquiv.refl ℝ _) k₁ (joinedFrame (LinearEquiv.refl ℝ _) k₂ k₃)
    let fV : DetFrame.Frame (Aux D.n) :=
      DetFrame.push
        (joinedFrame (LinearEquiv.refl ℝ _) f₁ (joinedFrame (LinearEquiv.refl ℝ _) f₂ f₃))
        (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n)
    ((φL (φ₁₂ (y₁ ⊗ₜ[ℤ] y₂) ⊗ₜ[ℤ] y₃)).val
        ((stabilizationScalar gL.dL.glued.op gL.dL.glued.fredholm gL.SL.L₃ gL.SL.surj₃
          (DetFrame.push kV gL.iteratedKernelEquiv)
          (DetFrame.push fV gL.auxToStd.symm)).symm 1) : ℝ) =
      (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D.m₁.op D.C₁.L) +
          Module.finrank ℝ (stabilizedKernel D.m₂.op D.C₂.L) + (D.C₁.n + D.C₂.n)) * D.C₃.n) *
        ((-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D.m₁.op D.C₁.L) + D.C₁.n) * D.C₂.n) *
          ((y₁.val ((stabilizationScalar D.m₁.op D.m₁.fredholm D.C₁.L D.C₁.surj k₁ f₁).symm 1) : ℝ) *
           (y₂.val ((stabilizationScalar D.m₂.op D.m₂.fredholm D.C₂.L D.C₂.surj k₂ f₂).symm 1) : ℝ)) *
          (y₃.val ((stabilizationScalar D.m₃.op D.m₃.fredholm D.C₃.L D.C₃.surj k₃ f₃).symm 1) : ℝ)) := by
  intro kV fV
  obtain ⟨hkL, hfL⟩ := vL_frame_eq gL k₁ k₂ k₃ f₁ f₂ f₃
  rw [hkL, hfL, hformL]
  rw [stabilizationScalar_symm_one_cast gL.d₁₂.glued.op gL.d₁₂.glued.fredholm gL.S₁₂.L₃ gL.SL.L₁
      gL.S₁₂.surj₃ gL.SL.surj₁ gL.hmatchL.1.symm gL.hmatchL.2.2.1.symm]
  rw [hform₁₂]
  rw [stabilizationScalar_symm_one_cast D.m₁.op D.m₁.fredholm D.C₁.L gL.S₁₂.L₁ D.C₁.surj gL.S₁₂.surj₁
      gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm]
  rw [stabilizationScalar_symm_one_cast D.m₂.op D.m₂.fredholm D.C₂.L gL.S₁₂.L₂ D.C₂.surj gL.S₁₂.surj₂
      gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm]
  rw [stabilizationScalar_symm_one_cast D.m₃.op D.m₃.fredholm D.C₃.L gL.SL.L₂ D.C₃.surj gL.SL.surj₂
      gL.hmatchL.2.1.symm gL.hmatchL.2.2.2.1.symm]
  have hd1L : Module.finrank ℝ (stabilizedKernel D.m₁.op gL.S₁₂.L₁) =
      Module.finrank ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    (stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm).finrank_eq.symm
  have hd2L : Module.finrank ℝ (stabilizedKernel D.m₂.op gL.S₁₂.L₂) =
      Module.finrank ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    (stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm).finrank_eq.symm
  have hd12 : Module.finrank ℝ (stabilizedKernel gL.d₁₂.glued.op gL.SL.L₁) =
      Module.finrank ℝ (stabilizedKernel D.m₁.op D.C₁.L) +
        Module.finrank ℝ (stabilizedKernel D.m₂.op D.C₂.L) := by
    have h1 := (stabilizedKernelCast gL.d₁₂.glued.op gL.S₁₂.L₃ gL.SL.L₁
      gL.hmatchL.1.symm gL.hmatchL.2.2.1.symm).finrank_eq.symm
    have h2 := finrank_prod_equiv (stabilized_finite _ _ D.m₁.fredholm)
      (stabilized_finite _ _ D.m₂.fredholm) gL.κ₁₂
    rw [h1, h2, hd1L, hd2L]
  have hn1L : gL.S₁₂.n₁ = D.C₁.n := gL.hmatch₁₂.1
  have hn2L : gL.S₁₂.n₂ = D.C₂.n := gL.hmatch₁₂.2.1
  have hnL1 : gL.SL.n₁ = gL.S₁₂.n₁ + gL.S₁₂.n₂ := gL.hmatchL.1
  have hnL2 : gL.SL.n₂ = D.C₃.n := gL.hmatchL.2.1
  rw [hd1L, hd12, hnL1, hnL2, hn1L, hn2L]

private theorem eval_right_iterated {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ} (gR : RightIteratedGluing D L'₂ L'₁)
    (φ₂₃ : (D.m₂.orientation ⊗[ℤ] D.m₃.orientation) ≃ₗ[ℤ] gR.d₂₃.glued.orientation)
    (φR : (D.m₁.orientation ⊗[ℤ] gR.d₂₃.glued.orientation) ≃ₗ[ℤ] gR.dR.glued.orientation)
    (hform₂₃ : FloerGluingFormula gR.d₂₃ gR.S₂₃ gR.κ₂₃ φ₂₃)
    (hformR : FloerGluingFormula gR.dR gR.SR gR.κR φR)
    (k₁ : DetFrame.Frame (stabilizedKernel D.m₁.op D.C₁.L))
    (k₂ : DetFrame.Frame (stabilizedKernel D.m₂.op D.C₂.L))
    (k₃ : DetFrame.Frame (stabilizedKernel D.m₃.op D.C₃.L))
    (f₁ : DetFrame.Frame (Aux D.C₁.n)) (f₂ : DetFrame.Frame (Aux D.C₂.n))
    (f₃ : DetFrame.Frame (Aux D.C₃.n))
    (y₁ : D.m₁.orientation) (y₂ : D.m₂.orientation) (y₃ : D.m₃.orientation) :
    let kV : DetFrame.Frame D.K :=
      joinedFrame (LinearEquiv.refl ℝ _) k₁ (joinedFrame (LinearEquiv.refl ℝ _) k₂ k₃)
    let fV : DetFrame.Frame (Aux D.n) :=
      DetFrame.push
        (joinedFrame (LinearEquiv.refl ℝ _) f₁ (joinedFrame (LinearEquiv.refl ℝ _) f₂ f₃))
        (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n)
    ((φR (y₁ ⊗ₜ[ℤ] φ₂₃ (y₂ ⊗ₜ[ℤ] y₃))).val
        ((stabilizationScalar gR.dR.glued.op gR.dR.glued.fredholm gR.SR.L₃ gR.SR.surj₃
          (DetFrame.push kV gR.iteratedKernelEquiv)
          (DetFrame.push fV gR.auxToStd.symm)).symm 1) : ℝ) =
      (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D.m₁.op D.C₁.L) + D.C₁.n) * (D.C₂.n + D.C₃.n)) *
        ((y₁.val ((stabilizationScalar D.m₁.op D.m₁.fredholm D.C₁.L D.C₁.surj k₁ f₁).symm 1) : ℝ) *
          ((-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D.m₂.op D.C₂.L) + D.C₂.n) * D.C₃.n) *
            ((y₂.val ((stabilizationScalar D.m₂.op D.m₂.fredholm D.C₂.L D.C₂.surj k₂ f₂).symm 1) : ℝ) *
             (y₃.val ((stabilizationScalar D.m₃.op D.m₃.fredholm D.C₃.L D.C₃.surj k₃ f₃).symm 1) : ℝ)))) := by
  intro kV fV
  obtain ⟨hkR, hfR⟩ := vR_frame_eq gR k₁ k₂ k₃ f₁ f₂ f₃
  rw [hkR, hfR, hformR]
  rw [stabilizationScalar_symm_one_cast gR.d₂₃.glued.op gR.d₂₃.glued.fredholm gR.S₂₃.L₃ gR.SR.L₂
      gR.S₂₃.surj₃ gR.SR.surj₂ gR.hmatchR.2.1.symm gR.hmatchR.2.2.2.1.symm]
  rw [hform₂₃]
  rw [stabilizationScalar_symm_one_cast D.m₁.op D.m₁.fredholm D.C₁.L gR.SR.L₁ D.C₁.surj gR.SR.surj₁
      gR.hmatchR.1.symm gR.hmatchR.2.2.1.symm]
  rw [stabilizationScalar_symm_one_cast D.m₂.op D.m₂.fredholm D.C₂.L gR.S₂₃.L₁ D.C₂.surj gR.S₂₃.surj₁
      gR.hmatch₂₃.1.symm gR.hmatch₂₃.2.2.1.symm]
  rw [stabilizationScalar_symm_one_cast D.m₃.op D.m₃.fredholm D.C₃.L gR.S₂₃.L₂ D.C₃.surj gR.S₂₃.surj₂
      gR.hmatch₂₃.2.1.symm gR.hmatch₂₃.2.2.2.1.symm]
  have hd1R : Module.finrank ℝ (stabilizedKernel D.m₁.op gR.SR.L₁) =
      Module.finrank ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    (stabilizedKernelCast D.m₁.op D.C₁.L gR.SR.L₁ gR.hmatchR.1.symm gR.hmatchR.2.2.1.symm).finrank_eq.symm
  have hd2R : Module.finrank ℝ (stabilizedKernel D.m₂.op gR.S₂₃.L₁) =
      Module.finrank ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    (stabilizedKernelCast D.m₂.op D.C₂.L gR.S₂₃.L₁ gR.hmatch₂₃.1.symm gR.hmatch₂₃.2.2.1.symm).finrank_eq.symm
  have hn1R : gR.SR.n₁ = D.C₁.n := gR.hmatchR.1
  have hnR2 : gR.SR.n₂ = gR.S₂₃.n₁ + gR.S₂₃.n₂ := gR.hmatchR.2.1
  have hn2R : gR.S₂₃.n₁ = D.C₂.n := gR.hmatch₂₃.1
  have hn3R : gR.S₂₃.n₂ = D.C₃.n := gR.hmatch₂₃.2.1
  rw [hd1R, hd2R, hn1R, hnR2, hn2R, hn3R]

private theorem assoc_smooth_pair {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hTrans : TripleFamilyTransportStep) (h : PathLifting)
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (hsurj : ∀ τ : Interval,
      Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (Ψ : Interval → (D.K →L[ℝ] Aux D.n × F.W)) (hΨ_cont : Continuous Ψ)
    (hProj : ∀ τ : Interval, TripleOrthogonalProj F τ (Ψ τ))
    (hdet0 : 0 < LinearMap.det ((hProj 0).equiv.symm.toLinearMap ∘ₗ F.leftIteratedEquiv.toLinearMap))
    (hdet1 : 0 < LinearMap.det ((hProj 1).equiv.symm.toLinearMap ∘ₗ F.rightIteratedEquiv.toLinearMap))
    (φ₁₂ : (D.m₁.orientation ⊗[ℤ] D.m₂.orientation) ≃ₗ[ℤ] gL.d₁₂.glued.orientation)
    (φL : (gL.d₁₂.glued.orientation ⊗[ℤ] D.m₃.orientation) ≃ₗ[ℤ] gL.dL.glued.orientation)
    (φ₂₃ : (D.m₂.orientation ⊗[ℤ] D.m₃.orientation) ≃ₗ[ℤ] gR.d₂₃.glued.orientation)
    (φR : (D.m₁.orientation ⊗[ℤ] gR.d₂₃.glued.orientation) ≃ₗ[ℤ] gR.dR.glued.orientation)
    (hform₁₂ : FloerGluingFormula gL.d₁₂ gL.S₁₂ gL.κ₁₂ φ₁₂)
    (hformL : FloerGluingFormula gL.dL gL.SL gL.κL φL)
    (hform₂₃ : FloerGluingFormula gR.d₂₃ gR.S₂₃ gR.κ₂₃ φ₂₃)
    (hformR : FloerGluingFormula gR.dR gR.SR gR.κR φR)
    (y₁ : D.m₁.orientation) (y₂ : D.m₂.orientation) (y₃ : D.m₃.orientation) :
    F.transport.orientation h (φL (φ₁₂ (y₁ ⊗ₜ[ℤ] y₂) ⊗ₜ[ℤ] y₃)) =
      φR (y₁ ⊗ₜ[ℤ] φ₂₃ (y₂ ⊗ₜ[ℤ] y₃)) := by
  let k₁ := kernelFrame D.m₁.op D.m₁.fredholm D.C₁.L
  let k₂ := kernelFrame D.m₂.op D.m₂.fredholm D.C₂.L
  let k₃ := kernelFrame D.m₃.op D.m₃.fredholm D.C₃.L
  let f₁ : DetFrame.Frame (Aux D.C₁.n) := Module.finBasis ℝ _
  let f₂ : DetFrame.Frame (Aux D.C₂.n) := Module.finBasis ℝ _
  let f₃ : DetFrame.Frame (Aux D.C₃.n) := Module.finBasis ℝ _
  let kV : DetFrame.Frame D.K :=
    joinedFrame (LinearEquiv.refl ℝ _) k₁ (joinedFrame (LinearEquiv.refl ℝ _) k₂ k₃)
  let fV : DetFrame.Frame (Aux D.n) :=
    DetFrame.push
      (joinedFrame (LinearEquiv.refl ℝ _) f₁ (joinedFrame (LinearEquiv.refl ℝ _) f₂ f₃))
      (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n)
  refine orientation_eq_of_eval_real gR.dR.glued
    ((stabilizationScalar gR.dR.glued.op gR.dR.glued.fredholm gR.SR.L₃ gR.SR.surj₃
      (DetFrame.push kV gR.iteratedKernelEquiv)
      (DetFrame.push fV gR.auxToStd.symm)).symm 1)
    (symm_one_ne_zero _) _ _ ?_
  rw [eval_transport_vL_vR hTrans h F hsurj Ψ hΨ_cont hProj hdet0 hdet1 kV fV]
  rw [eval_left_iterated gL φ₁₂ φL hform₁₂ hformL k₁ k₂ k₃ f₁ f₂ f₃ y₁ y₂ y₃]
  rw [eval_right_iterated gR φ₂₃ φR hform₂₃ hformR k₁ k₂ k₃ f₁ f₂ f₃ y₁ y₂ y₃]
  exact sign_assoc_alg _ _ _ _ _ _ _ _

private theorem pullback_assoc_alg
    {A₁ A₂ A₃ A₁₂ A₂₃ A B₁ B₂ B₃ B₁₂ B₂₃ BL BR : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup A₁₂] [AddCommGroup A₂₃] [AddCommGroup A]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [AddCommGroup B₁₂] [AddCommGroup B₂₃] [AddCommGroup BL] [AddCommGroup BR]
    (f₁₂ : (A₁ ⊗[ℤ] A₂) ≃ₗ[ℤ] A₁₂) (fL : (A₁₂ ⊗[ℤ] A₃) ≃ₗ[ℤ] A)
    (f₂₃ : (A₂ ⊗[ℤ] A₃) ≃ₗ[ℤ] A₂₃) (fR : (A₁ ⊗[ℤ] A₂₃) ≃ₗ[ℤ] A)
    (g₁₂ : (B₁ ⊗[ℤ] B₂) ≃ₗ[ℤ] B₁₂) (gL : (B₁₂ ⊗[ℤ] B₃) ≃ₗ[ℤ] BL)
    (g₂₃ : (B₂ ⊗[ℤ] B₃) ≃ₗ[ℤ] B₂₃) (gR : (B₁ ⊗[ℤ] B₂₃) ≃ₗ[ℤ] BR)
    (e₁ : A₁ ≃ₗ[ℤ] B₁) (e₂ : A₂ ≃ₗ[ℤ] B₂) (e₃ : A₃ ≃ₗ[ℤ] B₃)
    (e₁₂ : A₁₂ ≃ₗ[ℤ] B₁₂) (e₂₃ : A₂₃ ≃ₗ[ℤ] B₂₃)
    (eL : A ≃ₗ[ℤ] BL) (eR : A ≃ₗ[ℤ] BR) (eLR : BL ≃ₗ[ℤ] BR)
    (hcomp : eL.trans eLR = eR)
    (hnatL1 : ∀ a₁ a₂, g₁₂ (e₁ a₁ ⊗ₜ[ℤ] e₂ a₂) = e₁₂ (f₁₂ (a₁ ⊗ₜ[ℤ] a₂)))
    (hnatL2 : ∀ a₁₂ a₃, gL (e₁₂ a₁₂ ⊗ₜ[ℤ] e₃ a₃) = eL (fL (a₁₂ ⊗ₜ[ℤ] a₃)))
    (hnatR1 : ∀ a₂ a₃, g₂₃ (e₂ a₂ ⊗ₜ[ℤ] e₃ a₃) = e₂₃ (f₂₃ (a₂ ⊗ₜ[ℤ] a₃)))
    (hnatR2 : ∀ a₁ a₂₃, gR (e₁ a₁ ⊗ₜ[ℤ] e₂₃ a₂₃) = eR (fR (a₁ ⊗ₜ[ℤ] a₂₃)))
    (hass : ∀ b₁ b₂ b₃, eLR (gL (g₁₂ (b₁ ⊗ₜ[ℤ] b₂) ⊗ₜ[ℤ] b₃)) = gR (b₁ ⊗ₜ[ℤ] g₂₃ (b₂ ⊗ₜ[ℤ] b₃)))
    (x₁ : A₁) (x₂ : A₂) (x₃ : A₃) :
    fL (f₁₂ (x₁ ⊗ₜ[ℤ] x₂) ⊗ₜ[ℤ] x₃) = fR (x₁ ⊗ₜ[ℤ] f₂₃ (x₂ ⊗ₜ[ℤ] x₃)) := by
  apply eR.injective
  rw [← hcomp, LinearEquiv.trans_apply, ← hnatL2, ← hnatL1, hass, hnatR1, hnatR2, ← hcomp]

private theorem pullback_assoc {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (h : PathLifting) (Φ : FloerGluingFamily T k δ) (hNat : FloerGluingFamilyNatural h Φ)
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {m₃ : FloerModelledDatum T r s k δ} {m₁₂ : FloerModelledDatum T p r k δ}
    {m₂₃ : FloerModelledDatum T q s k δ} {m : FloerModelledDatum T p s k δ}
    {m₁' : FloerModelledDatum T p q k δ} {m₂' : FloerModelledDatum T q r k δ}
    {m₃' : FloerModelledDatum T r s k δ} {m₁₂' : FloerModelledDatum T p r k δ}
    {m₂₃' : FloerModelledDatum T q s k δ} {mL' mR' : FloerModelledDatum T p s k δ}
    (h₁₂ hc₁₂ h₂₃ hc₂₃ hₗ hcₗ hᵣ hcᵣ) (h₁₂' hc₁₂' h₂₃' hc₂₃' hₗ' hcₗ' hᵣ' hcᵣ')
    (hm₁'c : floerRelativeClass m₁'.stage.map = floerRelativeClass m₁.stage.map)
    (hm₂'c : floerRelativeClass m₂'.stage.map = floerRelativeClass m₂.stage.map)
    (hm₃'c : floerRelativeClass m₃'.stage.map = floerRelativeClass m₃.stage.map)
    (tLR : FloerTransport mL' mR')
    (hass : ∀ (y₁ : m₁'.orientation) (y₂ : m₂'.orientation) (y₃ : m₃'.orientation),
      tLR.orientation h
          (Φ p r s m₁₂' m₃' mL' hₗ' hcₗ' (Φ p q r m₁' m₂' m₁₂' h₁₂' hc₁₂' (y₁ ⊗ₜ[ℤ] y₂) ⊗ₜ[ℤ] y₃)) =
        Φ p q s m₁' m₂₃' mR' hᵣ' hcᵣ' (y₁ ⊗ₜ[ℤ] Φ q r s m₂' m₃' m₂₃' h₂₃' hc₂₃' (y₂ ⊗ₜ[ℤ] y₃)))
    (x₁ : m₁.orientation) (x₂ : m₂.orientation) (x₃ : m₃.orientation) :
    Φ p r s m₁₂ m₃ m hₗ hcₗ (Φ p q r m₁ m₂ m₁₂ h₁₂ hc₁₂ (x₁ ⊗ₜ[ℤ] x₂) ⊗ₜ[ℤ] x₃) =
      Φ p q s m₁ m₂₃ m hᵣ hcᵣ (x₁ ⊗ₜ[ℤ] Φ q r s m₂ m₃ m₂₃ h₂₃ hc₂₃ (x₂ ⊗ₜ[ℤ] x₃)) := by
  obtain ⟨t₁⟩ := exists_transport_of_class h m₁ m₁' hm₁'c.symm
  obtain ⟨t₂⟩ := exists_transport_of_class h m₂ m₂' hm₂'c.symm
  obtain ⟨t₃⟩ := exists_transport_of_class h m₃ m₃' hm₃'c.symm
  have hcls₁₂ : floerRelativeClass m₁₂.stage.map = floerRelativeClass m₁₂'.stage.map := by
    rw [hc₁₂, hc₁₂', hm₁'c, hm₂'c]
  have hcls₂₃ : floerRelativeClass m₂₃.stage.map = floerRelativeClass m₂₃'.stage.map := by
    rw [hc₂₃, hc₂₃', hm₂'c, hm₃'c]
  have hclsL : floerRelativeClass m.stage.map = floerRelativeClass mL'.stage.map := by
    rw [hcₗ, hcₗ', hcls₁₂, hm₃'c]
  have hclsR : floerRelativeClass m.stage.map = floerRelativeClass mR'.stage.map := by
    rw [hcᵣ, hcᵣ', hm₁'c, hcls₂₃]
  obtain ⟨t₁₂⟩ := exists_transport_of_class h m₁₂ m₁₂' hcls₁₂
  obtain ⟨t₂₃⟩ := exists_transport_of_class h m₂₃ m₂₃' hcls₂₃
  obtain ⟨tL⟩ := exists_transport_of_class h m mL' hclsL
  obtain ⟨tR⟩ := exists_transport_of_class h m mR' hclsR
  obtain ⟨tR', htR'⟩ := HoferLocal.proved.2 h T p s k δ m mL' mR' tL tLR
  have hcomp : (tL.orientation h).trans (tLR.orientation h) = tR.orientation h :=
    htR'.symm.trans (transport_unique h tR' tR hclsR)
  exact pullback_assoc_alg
    (Φ p q r m₁ m₂ m₁₂ h₁₂ hc₁₂) (Φ p r s m₁₂ m₃ m hₗ hcₗ)
    (Φ q r s m₂ m₃ m₂₃ h₂₃ hc₂₃) (Φ p q s m₁ m₂₃ m hᵣ hcᵣ)
    (Φ p q r m₁' m₂' m₁₂' h₁₂' hc₁₂') (Φ p r s m₁₂' m₃' mL' hₗ' hcₗ')
    (Φ q r s m₂' m₃' m₂₃' h₂₃' hc₂₃') (Φ p q s m₁' m₂₃' mR' hᵣ' hcᵣ')
    (t₁.orientation h) (t₂.orientation h) (t₃.orientation h)
    (t₁₂.orientation h) (t₂₃.orientation h)
    (tL.orientation h) (tR.orientation h) (tLR.orientation h) hcomp
    (hNat p q r m₁ m₁' m₂ m₂' m₁₂ m₁₂' h₁₂ hc₁₂ h₁₂' hc₁₂' t₁ t₂ t₁₂)
    (hNat p r s m₁₂ m₁₂' m₃ m₃' m mL' hₗ hcₗ hₗ' hcₗ' t₁₂ t₃ tL)
    (hNat q r s m₂ m₂' m₃ m₃' m₂₃ m₂₃' h₂₃ hc₂₃ h₂₃' hc₂₃' t₂ t₃ t₂₃)
    (hNat p q s m₁ m₁' m₂₃ m₂₃' m mR' hᵣ hcᵣ hᵣ' hcᵣ' t₁ t₂₃ tR)
    hass x₁ x₂ x₃

private theorem build_smoothTripleData {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hPreglue : FloerGluingPreglue)
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (m₃ : FloerModelledDatum T r s k δ)
    (h₁₂ : m₁.stage.path.matches m₂.stage.path) (h₂₃ : m₂.stage.path.matches m₃.stage.path) :
    ∃ D : SmoothTripleData T p q r s k δ,
      floerRelativeClass D.m₁.stage.map = floerRelativeClass m₁.stage.map ∧
      floerRelativeClass D.m₂.stage.map = floerRelativeClass m₂.stage.map ∧
      floerRelativeClass D.m₃.stage.map = floerRelativeClass m₃.stage.map := by
  obtain ⟨m₁', R₁, hm₁'p, hm₁'c, hm₁'R, hm₁'sm⟩ := exists_smoothEndConstant m₁
  obtain ⟨m₂', R₂, hm₂'p, hm₂'c, hm₂'R, hm₂'sm⟩ := exists_smoothEndConstant m₂
  obtain ⟨m₃', R₃, hm₃'p, hm₃'c, hm₃'R, hm₃'sm⟩ := exists_smoothEndConstant m₃
  have h₁₂' : m₁'.stage.path.matches m₂'.stage.path := by
    change m₁'.stage.path.minus = m₂'.stage.path.plus
    rw [hm₁'p, hm₂'p]
    exact h₁₂
  have h₂₃' : m₂'.stage.path.matches m₃'.stage.path := by
    change m₂'.stage.path.minus = m₃'.stage.path.plus
    rw [hm₂'p, hm₃'p]
    exact h₂₃
  obtain ⟨C₁⟩ := hPreglue.2 m₁'
  obtain ⟨C₂⟩ := hPreglue.2 m₂'
  obtain ⟨C₃⟩ := hPreglue.2 m₃'
  obtain ⟨Rc₁, hRc₁⟩ := exists_stabilizationSupportedAt C₁
  obtain ⟨Rc₂, hRc₂⟩ := exists_stabilizationSupportedAt C₂
  obtain ⟨Rc₃, hRc₃⟩ := exists_stabilizationSupportedAt C₃
  obtain ⟨A_q⟩ := floerTubeAnalysis.1 T q
  obtain ⟨A_r⟩ := floerTubeAnalysis.1 T r
  let R₀ : ℕ := max (max (max R₁ R₂) R₃) (max (max Rc₁ Rc₂) Rc₃)
  have hle_R₁ : R₁ ≤ R₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hle_R₂ : R₂ ≤ R₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hle_R₃ : R₃ ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hle_Rc₁ : Rc₁ ≤ R₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hle_Rc₂ : Rc₂ ≤ R₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hle_Rc₃ : Rc₃ ≤ R₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨
    { m₁ := m₁', m₂ := m₂', m₃ := m₃', h₁₂ := h₁₂', h₂₃ := h₂₃'
      C₁ := C₁, C₂ := C₂, C₃ := C₃, A_q := A_q, A_r := A_r, R₀ := R₀
      hR₁ := hm₁'R.trans hle_R₁, hR₂ := hm₂'R.trans hle_R₂, hR₃ := hm₃'R.trans hle_R₃
      hSmooth₁ := ⟨hm₁'sm.1, fun y hy => hm₁'sm.2 y ((Nat.cast_le.mpr hle_R₁).trans hy)⟩
      hSmooth₂ := ⟨hm₂'sm.1, fun y hy => hm₂'sm.2 y ((Nat.cast_le.mpr hle_R₂).trans hy)⟩
      hSmooth₃ := ⟨hm₃'sm.1, fun y hy => hm₃'sm.2 y ((Nat.cast_le.mpr hle_R₃).trans hy)⟩
      hSupp₁ := fun a => by
        obtain ⟨η, hr, h0⟩ := hRc₁ a
        exact ⟨η, hr, fun y hy => h0 y ((Nat.cast_le.mpr hle_Rc₁).trans hy)⟩
      hSupp₂ := fun a => by
        obtain ⟨η, hr, h0⟩ := hRc₂ a
        exact ⟨η, hr, fun y hy => h0 y ((Nat.cast_le.mpr hle_Rc₂).trans hy)⟩
      hSupp₃ := fun a => by
        obtain ⟨η, hr, h0⟩ := hRc₃ a
        exact ⟨η, hr, fun y hy => h0 y ((Nat.cast_le.mpr hle_Rc₃).trans hy)⟩ },
    hm₁'c, hm₂'c, hm₃'c⟩

/-- Main assembly theorem: `FloerGluingAssocStep` proved from the 4 flat pillars with complete proof. -/
theorem assoc_of_pillars
    (hTrans : TripleFamilyTransportStep)
    (hGeom : TripleGluingGeometryStep)
    (hTriple : TripleGluingLinearStep)
    (hComp : TripleEndpointCompareStep) :
    FloerGluingAssocStep := by
  intro _hUnique hPreglue hLinear h T k δ Φ hNat hCompΦ
  intro p q r s m₁ m₂ m₃ m₁₂ m₂₃ m h₁₂ hc₁₂ h₂₃ hc₂₃ hₗ hcₗ hᵣ hcᵣ x₁ x₂ x₃
  obtain ⟨D, hm₁'c, hm₂'c, hm₃'c⟩ := build_smoothTripleData hPreglue m₁ m₂ m₃ h₁₂ h₂₃
  obtain ⟨M₀, hM₀_ge, hTriple_D⟩ := hTriple D
  obtain ⟨M₁, _hM₁_ge, hComp_D⟩ := hComp D
  let M : ℝ := max M₀ M₁
  have hM_R₀ : (D.R₀ : ℝ) + 4 ≤ M := hM₀_ge.trans (le_max_left _ _)
  obtain ⟨L₁, L₂, gL, hL₁_M, hL₂_M, hform₁₂, hformL⟩ :=
    build_leftIterated hPreglue hLinear Φ hCompΦ D M
  obtain ⟨L'₂, L'₁, gR, hL'₂_M, hL'₁_M, hform₂₃, hformR⟩ :=
    build_rightIterated hPreglue hLinear Φ hCompΦ D M
  obtain ⟨F⟩ := hGeom D L₁ L₂ L'₂ L'₁ (hM_R₀.trans hL₁_M) (by linarith)
    (hM_R₀.trans hL'₂_M) (by linarith) gL gR
  obtain ⟨hsurj, Ψ, hΨ_cont, hProj, hLower⟩ := hTriple_D L₁ L₂ L'₂ L'₁ gL gR F
    ((le_max_left M₀ M₁).trans hL₁_M) (by linarith [le_max_left M₀ M₁])
    ((le_max_left M₀ M₁).trans hL'₂_M) (by linarith [le_max_left M₀ M₁])
  obtain ⟨hdet0, hdet1⟩ := hComp_D L₁ L₂ L'₂ L'₁ gL gR F
    ((le_max_right M₀ M₁).trans hL₁_M) (by linarith [le_max_right M₀ M₁])
    ((le_max_right M₀ M₁).trans hL'₂_M) (by linarith [le_max_right M₀ M₁])
    (Ψ 0) (Ψ 1) (hProj 0) (hProj 1) (hLower 0) (hLower 1)
  exact pullback_assoc h Φ hNat h₁₂ hc₁₂ h₂₃ hc₂₃ hₗ hcₗ hᵣ hcᵣ
    D.h₁₂ gL.d₁₂.gluedClass D.h₂₃ gR.d₂₃.gluedClass
    (isPregluing_matches_right gL.hpre₁₂ D.h₂₃) gL.dL.gluedClass
    (isPregluing_matches_left gR.hpre₂₃ D.h₁₂) gR.dR.gluedClass
    hm₁'c hm₂'c hm₃'c F.transport
    (assoc_smooth_pair hTrans h F hsurj Ψ hΨ_cont hProj hdet0 hdet1
      (Φ p q r D.m₁ D.m₂ gL.d₁₂.glued D.h₁₂ gL.d₁₂.gluedClass)
      (Φ p r s gL.d₁₂.glued D.m₃ gL.dL.glued (isPregluing_matches_right gL.hpre₁₂ D.h₂₃) gL.dL.gluedClass)
      (Φ q r s D.m₂ D.m₃ gR.d₂₃.glued D.h₂₃ gR.d₂₃.gluedClass)
      (Φ p q s D.m₁ gR.d₂₃.glued gR.dR.glued (isPregluing_matches_left gR.hpre₂₃ D.h₁₂) gR.dR.gluedClass)
      hform₁₂ hformL hform₂₃ hformR)
    x₁ x₂ x₃

end Reduction

/-- Main theorem establishing `FloerGluingAssocStep` from the four flat pillars. -/
theorem proved : FloerGluingAssocStep :=
  assoc_of_pillars
    FamilyTransport.proved
    TripleGeom.proved
    TripleLinear.proved
    EndpointCompare.proved

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity

end
