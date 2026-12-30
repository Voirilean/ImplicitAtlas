import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Impl.Full.HF.SmallMorseGenerators.GeneratorEquiv

/-!
# Small Morse Hamiltonian generator comparison and vertex labeling (Pardon §10.5)

Main entry point for `HF_MORSE_GENERATORS`: constructs `smallMorseGenerators` combining
`smallMorse_constantCap_cz`, `CapGroup.exists_capGroupEquiv`, `toANOrbit_bijective`, and the
`CappedGeometryAll` flow, covering, period, and recapping laws.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.HF.SmallMorseGenerators

/-- Main theorem for `HF_MORSE_GENERATORS` (Pardon §10.5, Lemma 10.5.4). -/
theorem smallMorseGenerators :
  HamiltonianFloerSplit.CappedGeometryAll →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ)
    (F : MC.GradientFlow J₀ H₀), MC.IsMorseSmale F → MC.IsMorse E H₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ (H : Hamiltonian M) (flow : Flow H),
        AutonomousMorseInput (smallMorse H₀ ε) H flow ∧
        ∀ (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ), ChernPeriod D M c →
          ∀ (T : TriangleChart) (hT : TriangleStatement X),
            ∃ (capIso : capChangeGroup X ≃+ sphereGroup D x)
              (e : P_H D H x ≃ morseGenerator
                {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
              (∀ p, p.val.base.loop = fun _ => (e p).1.val) ∧
              (∀ p, (e p).2 = 0 → ∃ u : Cap p.val.base.loop,
                capClass D u = p.val.cap ∧ ∀ z : CappingDisk, u.val z = (e p).1.val) ∧
              (∀ a p q, Recaps D a p.val q.val ↔
                (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) ∧
              (∀ (a : capChangeGroup X) (p q : P_H D H x), Recaps D (capIso a) p.val q.val ↔
                Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) ∧
              (∀ p, conleyZehnder D flow p
                ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2*c (e p).2)) ∧
              ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
                IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
                ∃ (V : MorseVertexLabeling (smallMorse H₀ ε) σ)
                  (orbit : ∀ v, σ.Orbit v ≃ P_H D H x),
                  ∀ v p, HEq p (toANOrbit D T hT (orbit v p)) ∧
                    (V.label v p).1.val = (e (orbit v p)).1.val ∧
                    capIso (V.label v p).2 = (e (orbit v p)).2 := by
  intro hCGAll E _ _ _ X _ _ _ M J₀ H₀ _ _ hM
  haveI : PathConnectedSpace X := pathConnectedSpace_of_connected_charted (E := E)
  have hCG := hCGAll E X M
  obtain ⟨_, hFlowStmt, hCovStmt, hPerStmt, hRecStmt, _, _⟩ := hCG
  obtain ⟨δ, hδ, hSmall⟩ := smallMorse_constantCap_cz M J₀ H₀ hM
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨H, flow, hAuto, hCZ0⟩ := hSmall ε hε
  refine ⟨H, flow, hAuto, ?_⟩
  intro D x c hc T hT
  obtain ⟨capIso, hcapIso⟩ := CapGroup.exists_capGroupEquiv X D x
  have hRecapCompat : ∀ (a : capChangeGroup X) (p q : P_H D H x),
      Recaps D (capIso a) p.val q.val ↔
        Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q) :=
    recaps_iff_recapped_of_capIso D T hT x H capIso hcapIso
  -- Flow and cover data for (H, flow, D, x)
  have hFlowH := (hFlowStmt H).2.2 flow x
  obtain ⟨_, _, Tcov, hTcov_recap, _, hTcov_zero, hTcov_add, hTcov_free, hTcov_base, hTcov_ode⟩ :=
    hCovStmt D x
  let critX : Set X := {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p}
  -- Every periodic orbit of H is constant at a critical point in critX
  have hP_const : ∀ p : P_H D H x,
      p.val.base.loop (turn 0) ∈ critX ∧
      p.val.base.loop = fun _ => p.val.base.loop (turn 0) := by
    intro p
    let per : Periodic H x := ⟨p.val.base, p.property⟩
    have hfl : p.val.base.loop = flowLoop flow (p.val.base.loop (turn 0)) := hFlowH.1 per
    have hy_fix : p.val.base.loop (turn 0) ∈ fixedSet flow ∧
        Joined x (p.val.base.loop (turn 0)) := by
      refine ⟨?_, p.val.base.component⟩
      have h1 : timeOne flow (p.val.base.loop (turn 0)) = p.val.base.loop (turn 0) := by
        have := (hFlowH.2 (p.val.base.loop (turn 0))).mpr ⟨per, rfl, fun per' hper' => by
          apply Subtype.ext
          apply nullLoop_ext
          rw [hFlowH.1 per', hper', ← hfl]⟩
        exact this.1.1
      obtain ⟨u⟩ := p.val.base.bounds
      exact ⟨h1, u.val, fun z => (u.property z).trans (congrFun hfl z)⟩
    have hy_crit : p.val.base.loop (turn 0) ∈ MC.criticalLocus E (smallMorse H₀ ε) :=
      (hAuto.2.2.2.1 _).mp hy_fix.1.1
    refine ⟨⟨hy_crit, hy_fix.2⟩, ?_⟩
    funext z
    rw [congrFun hfl z]
    unfold flowLoop
    have ht := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property
    exact hAuto.2.2.2.2 _ hy_crit _ ⟨ht.1, le_of_lt (by linarith only [ht.2])⟩
  -- Construct canonical constant-cap orbit for every y ∈ critX
  have hconst_ode : ∀ y : critX, orbitODE H (fun _ : LoopCircle => y.val) := by
    intro y
    have hy_fix : y.val ∈ fixedSet flow ∧ Joined x y.val := by
      refine ⟨⟨(hAuto.2.2.2.1 y.val).mpr y.property.1, ContinuousMap.const _ y.val, fun z => ?_⟩,
        y.property.2⟩
      unfold flowLoop
      have ht := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property
      exact (hAuto.2.2.2.2 y.val y.property.1 _ ⟨ht.1, le_of_lt (by linarith only [ht.2])⟩).symm
    obtain ⟨per, hper0, _⟩ := (hFlowH.2 y.val).mp hy_fix
    have hfl : per.val.loop = fun _ => y.val := by
      funext z
      rw [congrFun (hFlowH.1 per) z, hper0]
      unfold flowLoop
      have ht := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property
      exact hAuto.2.2.2.2 y.val y.property.1 _ ⟨ht.1, le_of_lt (by linarith only [ht.2])⟩
    rw [← hfl]
    exact per.property
  let constOrbit : critX → P_H D H x := fun y =>
    ⟨⟨⟨fun _ => y.val, contMDiff_const, ⟨constantCap y.val⟩, y.property.2⟩,
      capClass D (constantCap y.val)⟩, hconst_ode y⟩
  -- Define e : P_H D H x ≃ morseGenerator critX (sphereGroup D x)
  have hbase_const : ∀ p : P_H D H x,
      (constOrbit ⟨p.val.base.loop (turn 0), (hP_const p).1⟩).val.base = p.val.base := fun p =>
    nullLoop_ext (hP_const p).2.symm
  let toGen : P_H D H x → morseGenerator critX (sphereGroup D x) := fun p =>
    let y : critX := ⟨p.val.base.loop (turn 0), (hP_const p).1⟩
    (y, Classical.choose ((hTcov_base (constOrbit y).val p.val).mp (hbase_const p)))
  let ofGen : morseGenerator critX (sphereGroup D x) → P_H D H x := fun g =>
    ⟨Tcov g.2 (constOrbit g.1).val, (hTcov_ode H g.2 (constOrbit g.1).val).mpr (constOrbit g.1).property⟩
  have htoGen_spec : ∀ p : P_H D H x,
      Tcov (toGen p).2 (constOrbit (toGen p).1).val = p.val := fun p =>
    (Classical.choose_spec ((hTcov_base (constOrbit (toGen p).1).val p.val).mp (hbase_const p))).1
  have hofGen_loop : ∀ g : morseGenerator critX (sphereGroup D x),
      (ofGen g).val.base.loop = fun _ => g.1.val := by
    intro g
    have hrec : Recaps D g.2 (constOrbit g.1).val (ofGen g).val :=
      (hTcov_recap g.2 (constOrbit g.1).val (ofGen g).val).mp rfl
    obtain ⟨l, u, v, h1, h2, _⟩ := hrec
    have hl1 : (constOrbit g.1).val.base.loop = l.loop := congrArg (fun c => c.base.loop) h1
    have hl2 : (ofGen g).val.base.loop = l.loop := congrArg (fun c => c.base.loop) h2
    exact hl2.trans hl1.symm
  let e : P_H D H x ≃ morseGenerator critX (sphereGroup D x) :=
    { toFun := toGen
      invFun := ofGen
      left_inv := fun p => Subtype.ext (htoGen_spec p)
      right_inv := fun g => by
        have h1 : (toGen (ofGen g)).1 = g.1 := by
          apply Subtype.ext
          exact congrFun (hofGen_loop g) (turn 0)
        refine Prod.ext h1 ?_
        have hspec := htoGen_spec (ofGen g)
        rw [h1] at hspec
        have huniq := (Classical.choose_spec
          ((hTcov_base (constOrbit g.1).val (ofGen g).val).mp
            (nullLoop_ext (hofGen_loop g).symm))).2
        exact (huniq _ hspec).trans (huniq g.2 rfl).symm }
  have he_loop : ∀ p : P_H D H x, p.val.base.loop = fun _ => (e p).1.val :=
    fun p => (hP_const p).2
  have he_zero : ∀ p : P_H D H x, (e p).2 = 0 →
      ∃ u : Cap p.val.base.loop, capClass D u = p.val.cap ∧
        ∀ z : CappingDisk, u.val z = (e p).1.val := by
    intro p hp0
    have hp_eq : p.val = (constOrbit (e p).1).val := by
      have h := htoGen_spec p
      change Tcov (e p).2 (constOrbit (e p).1).val = p.val at h
      rw [hp0, hTcov_zero] at h
      exact h.symm
    let u : Cap p.val.base.loop :=
      ⟨ContinuousMap.const _ (e p).1.val, fun z => (congrFun (he_loop p) z).symm⟩
    refine ⟨u, ?_, fun _ => rfl⟩
    apply eq_of_heq
    have hcap_heq : ∀ {γ₁ γ₂ : LoopCircle → X} (hγ : γ₁ = γ₂) (u₁ : Cap γ₁) (u₂ : Cap γ₂),
        u₁.val = u₂.val → HEq (capClass D u₁) (capClass D u₂) := by
      rintro γ₁ _ rfl u₁ u₂ hu; cases u₁; cases u₂; dsimp only at hu; subst hu; rfl
    have h1 : HEq (capClass D u) (constOrbit (e p).1).val.cap :=
      hcap_heq (he_loop p) u (constantCap (e p).1.val) rfl
    exact h1.trans (by rw [hp_eq])
  have he_recaps : ∀ a p q, Recaps D a p.val q.val ↔
      (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2 := by
    intro a p q
    rw [← hTcov_recap]
    constructor
    · intro h
      have hrec : Recaps D a p.val q.val := (hTcov_recap a p.val q.val).mp h
      obtain ⟨l, _, _, hp1, hq1, _⟩ := hrec
      have h1 : (e p).1 = (e q).1 := by
        apply Subtype.ext
        change p.val.base.loop (turn 0) = q.val.base.loop (turn 0)
        rw [hp1, hq1]
      refine ⟨h1, ?_⟩
      have hq_spec := htoGen_spec q
      have hp_spec := htoGen_spec p
      change Tcov (e q).2 (constOrbit (e q).1).val = q.val at hq_spec
      change Tcov (e p).2 (constOrbit (e p).1).val = p.val at hp_spec
      rw [← h1] at hq_spec
      have hcomp : Tcov (a + (e p).2) (constOrbit (e p).1).val = q.val := by
        rw [hTcov_add, hp_spec, h]
      have huniq := (Classical.choose_spec
        ((hTcov_base (constOrbit (e p).1).val q.val).mp
          (by rw [← hq_spec]; exact (hTcov_base _ _).mpr ⟨(e q).2, rfl, fun b hb => by
            have := congrArg (Tcov (-(e q).2)) (hb.trans rfl)
            rw [← hTcov_add, ← hTcov_add, neg_add_cancel, hTcov_zero] at this
            have hb0 := hTcov_free _ _ this
            exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])⟩))).2
      exact (huniq _ hq_spec).trans (huniq _ hcomp).symm
    · rintro ⟨h1, h2⟩
      have hp_spec : Tcov (e p).2 (constOrbit (e p).1).val = p.val := htoGen_spec p
      have hq_spec : Tcov (e q).2 (constOrbit (e q).1).val = q.val := htoGen_spec q
      rw [← h1, h2, hTcov_add, hp_spec] at hq_spec
      exact hq_spec
  -- Conley-Zehnder index formula
  have he_cz : ∀ p : P_H D H x,
      conleyZehnder D flow p ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2 * c (e p).2) := by
    intro p
    obtain ⟨r, hr, _⟩ := (hPerStmt D x).2.1
    have hreg := hAuto.2.2.1
    obtain ⟨k, hk, _⟩ := ((hPerStmt D x).2.2 H flow hreg p).1
    obtain ⟨t_act, ht_act, _⟩ := ((hPerStmt D x).2.2 H flow hreg p).2
    let p₀ := constOrbit (e p).1
    obtain ⟨s_act, hs_act, _⟩ := ((hPerStmt D x).2.2 H flow hreg p₀).2
    have hp₀_cz : conleyZehnder D flow p₀ (MC.morseIndex E H₀ (e p).1.val : ℤ) := by
      have hy_crit : (e p).1.val ∈ MC.criticalLocus E H₀ := by
        rw [← criticalLocus_smallMorse hM.1 hε.1]
        exact (e p).1.property.1
      exact hCZ0 D x p₀ (e p).1.val hy_crit rfl ⟨constantCap (e p).1.val, rfl, fun _ => rfl⟩
    have hrec_p : Recaps D (e p).2 p₀.val p.val :=
      (hTcov_recap (e p).2 p₀.val p.val).mp (htoGen_spec p)
    have hpair := hRecStmt D x c r hc hr H flow hreg (e p).2 p₀ p hrec_p
      (MC.morseIndex E H₀ (e p).1.val : ℤ) k s_act t_act hp₀_cz hk hs_act ht_act
    have hk_eq : k = (MC.morseIndex E H₀ (e p).1.val : ℤ) + 2 * c (e p).2 := by
      have hfst : k - (MC.morseIndex E H₀ (e p).1.val : ℤ) = 2 * c (e p).2 :=
        congrArg Prod.fst hpair
      linarith only [hfst]
    rwa [← hk_eq]
  refine ⟨capIso, e, he_loop, he_zero, he_recaps, hRecapCompat, he_cz, ?_⟩
  -- Vertex labeling on any autonomous simplex σ
  intro n σ hAutoSimp
  have hbij := toANOrbit_bijective D T hT x H
  let toANEquiv : P_H D H x ≃ AN.FloerCappedOrbit M.symp H.value := Equiv.ofBijective _ hbij
  have hham_eq : ∀ v : Fin (n + 1), σ.hamiltonian (AN.FloerSimplex.vertex v) = H.value := by
    intro v; funext y t; rw [hAutoSimp.1, hAuto.2.1]
  let castOrb : ∀ v : Fin (n + 1), σ.Orbit v ≃ AN.FloerCappedOrbit M.symp H.value := fun v =>
    Equiv.cast (congrArg (AN.FloerCappedOrbit M.symp) (hham_eq v))
  let orbit : ∀ v : Fin (n + 1), σ.Orbit v ≃ P_H D H x := fun v =>
    (castOrb v).trans toANEquiv.symm
  have horbit_heq : ∀ v (p : σ.Orbit v), HEq p (toANOrbit D T hT (orbit v p)) := by
    intro v p
    have h1 : toANOrbit D T hT (orbit v p) = castOrb v p := toANEquiv.apply_symm_apply (castOrb v p)
    rw [h1]
    exact (cast_heq (congrArg (AN.FloerCappedOrbit M.symp) (hham_eq v)) p).symm
  let critEquiv : critX ≃ MC.criticalLocus E (smallMorse H₀ ε) :=
    { toFun := fun y => ⟨y.val, y.property.1⟩
      invFun := fun y => ⟨y.val, y.property, PathConnectedSpace.joined x y.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let labelFn : ∀ v : Fin (n + 1),
      σ.Orbit v ≃ morseGenerator (MC.criticalLocus E (smallMorse H₀ ε)) (capChangeGroup X) :=
    fun v => (orbit v).trans (e.trans (Equiv.prodCongr critEquiv capIso.symm.toEquiv))
  let V : MorseVertexLabeling (smallMorse H₀ ε) σ :=
    { label := labelFn
      loop_eq := fun v p t => by
        have hheq := horbit_heq v p
        have hloop_eq : p.loop = (toANOrbit D T hT (orbit v p)).loop := by
          have hv := hham_eq v
          cases p
          dsimp only [orbit, castOrb] at hheq ⊢
          have : ∀ {H₁ H₂ : X → AN.FloerTime → ℝ} (hH : H₁ = H₂)
              (q₁ : AN.FloerCappedOrbit M.symp H₁) (q₂ : AN.FloerCappedOrbit M.symp H₂),
              HEq q₁ q₂ → q₁.loop = q₂.loop := by
            rintro H₁ _ rfl q₁ q₂ hq; exact congrArg AN.FloerCappedOrbit.loop (eq_of_heq hq)
          exact this hv _ _ hheq
        rw [congrFun hloop_eq t]
        exact congrFun (he_loop (orbit v p)) (turn t)
      constant_cap := fun v p => by
        have hv := hham_eq v
        have hheq := horbit_heq v p
        have haux : ∀ {H₁ H₂ : X → AN.FloerTime → ℝ} (hH : H₁ = H₂)
            (q₁ : AN.FloerCappedOrbit M.symp H₁) (q₂ : AN.FloerCappedOrbit M.symp H₂),
            HEq q₁ q₂ →
              ((∃ D₀ : AN.FloerCap q₁.loop, D₀.toClass = q₁.cap ∧
                  ∀ z : AN.FloerSimplex 2, D₀.disk z = (e (orbit v p)).1.val) ↔
               (∃ D₀ : AN.FloerCap q₂.loop, D₀.toClass = q₂.cap ∧
                  ∀ z : AN.FloerSimplex 2, D₀.disk z = (e (orbit v p)).1.val)) := by
          rintro H₁ _ rfl q₁ q₂ hq; rw [eq_of_heq hq]
        change capIso.symm (e (orbit v p)).2 = 0 ↔
          ∃ D₀ : AN.FloerCap p.loop, D₀.toClass = p.cap ∧
            ∀ z : AN.FloerSimplex 2, D₀.disk z = (e (orbit v p)).1.val
        rw [haux hv p (toANOrbit D T hT (orbit v p)) hheq]
        rw [AddEquiv.map_eq_zero_iff]
        constructor
        · intro h0
          obtain ⟨u, hucap, huval⟩ := he_zero (orbit v p) h0
          refine ⟨triangleCap T u, ?_, fun z => huval (T.param z)⟩
          change (triangleCap T u).toClass = Quotient.lift _ _ (orbit v p).val.cap
          rw [← hucap]; rfl
        · rintro ⟨D₀, hD₀, hD₀val⟩
          let q₀ := constOrbit (e (orbit v p)).1
          have hto_eq : toANOrbit D T hT (orbit v p) = toANOrbit D T hT q₀ := by
            have hloop_eq : (toANOrbit D T hT (orbit v p)).loop = (toANOrbit D T hT q₀).loop := by
              funext t; exact congrFun (he_loop (orbit v p)) (turn t)
            have htoClass : ∀ {γ₁ γ₂ : AN.FloerTime → X} (hγ : γ₁ = γ₂)
                (c₁ : AN.FloerCap γ₁) (c₂ : AN.FloerCap γ₂),
                c₁.disk = c₂.disk → HEq c₁.toClass c₂.toClass := by
              rintro γ₁ _ rfl c₁ c₂ hd
              cases c₁; cases c₂; dsimp only at hd; subst hd; rfl
            have hcap_heq : HEq (toANOrbit D T hT (orbit v p)).cap (toANOrbit D T hT q₀).cap := by
              rw [← hD₀]
              exact htoClass hloop_eq D₀ (triangleCap T (constantCap (e (orbit v p)).1.val))
                (ContinuousMap.ext hD₀val)
            cases hq1 : toANOrbit D T hT (orbit v p)
            cases hq2 : toANOrbit D T hT q₀
            rw [hq1, hq2] at hloop_eq hcap_heq
            dsimp only at hloop_eq hcap_heq
            subst hloop_eq; cases eq_of_heq hcap_heq; rfl
          have horb_eq : orbit v p = q₀ := hbij.1 hto_eq
          have h2 : (e (orbit v p)).2 = (e q₀).2 := congrArg (fun z => (e z).2) horb_eq
          rw [h2]
          have hq0_spec : Tcov (e q₀).2 (constOrbit (e q₀).1).val = q₀.val := htoGen_spec q₀
          have h1 : (e q₀).1 = (e (orbit v p)).1 := Subtype.ext rfl
          rw [h1] at hq0_spec
          exact hTcov_free (e q₀).2 q₀.val hq0_spec
      recaps := fun v a p q => by
        have hv := hham_eq v
        have hheq_p := horbit_heq v p
        have hheq_q := horbit_heq v q
        have haux : ∀ {H₁ H₂ : X → AN.FloerTime → ℝ} (hH : H₁ = H₂)
            (p₁ q₁ : AN.FloerCappedOrbit M.symp H₁) (p₂ q₂ : AN.FloerCappedOrbit M.symp H₂),
            HEq p₁ p₂ → HEq q₁ q₂ → (Recapped a p₁ q₁ ↔ Recapped a p₂ q₂) := by
          rintro H₁ _ rfl p₁ q₁ p₂ q₂ hp hq; rw [eq_of_heq hp, eq_of_heq hq]
        rw [haux hv p q _ _ hheq_p hheq_q, ← hRecapCompat a (orbit v p) (orbit v q),
          he_recaps (capIso a) (orbit v p) (orbit v q)]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨congrArg critEquiv h1, ?_⟩
          change capIso.symm (e (orbit v q)).2 = a + capIso.symm (e (orbit v p)).2
          rw [h2, capIso.symm.map_add, capIso.symm_apply_apply]
        · rintro ⟨h1, h2⟩
          refine ⟨critEquiv.injective h1, ?_⟩
          change capIso.symm (e (orbit v q)).2 = a + capIso.symm (e (orbit v p)).2 at h2
          have h2' := congrArg capIso h2
          rw [capIso.map_add, capIso.apply_symm_apply, capIso.apply_symm_apply] at h2'
          exact h2' }
  exact ⟨V, orbit, fun v p => ⟨horbit_heq v p, rfl, capIso.apply_symm_apply _⟩⟩

end ImplicitAtlas.Full.HF.SmallMorseGenerators
