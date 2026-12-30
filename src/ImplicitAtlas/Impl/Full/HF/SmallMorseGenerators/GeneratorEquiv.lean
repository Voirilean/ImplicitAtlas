import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Impl.Full.HF.CapGroupComparison.Main
import ImplicitAtlas.Impl.Full.HF.SmallMorseGenerators.ConstantCapCZ

/-!
# Generator bijection, recapping compatibility, and `toANOrbit` equivalence

Constructs the cap-group isomorphism `capIso : capChangeGroup X ≃+ sphereGroup D x`, the
bijection `toANOrbit D T hT : P_H D H x ≃ AN.FloerCappedOrbit M.symp H.value` for path-connected
manifolds, the generator equivalence `e : P_H D H x ≃ morseGenerator ... (sphereGroup D x)`,
recapping compatibility, and the Conley–Zehnder grading formula `morseIndex + 2 * c`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.HF.SmallMorseGenerators

section Connected

private lemma joined_chart_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (z : X) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, Joined z w := by
  let e := chartAt E z
  have hz : e z ∈ e.target := e.map_source (mem_chart_source E z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) hz
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e z) r,
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨mem_chart_source E z, Metric.mem_ball_self hr⟩, fun w hw => ?_⟩
  have hconv : Convex ℝ (Metric.ball (e z) r) := convex_ball (e z) r
  let γE : Path (e z) (e w) :=
    { toFun := fun t => (1 - (t : ℝ)) • e z + (t : ℝ) • e w
      continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
      source' := by simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      target' := by simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] }
  have hγE_mem : ∀ t : unitInterval, γE t ∈ e.target := fun t =>
    hball (hconv (Metric.mem_ball_self hr) hw.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  refine ⟨{ toFun := fun t => e.symm (γE t)
            continuous_toFun := e.continuousOn_symm.comp_continuous γE.continuous hγE_mem
            source' := by
              change e.symm (γE 0) = z
              rw [γE.source]
              exact e.left_inv (mem_chart_source E z)
            target' := by
              change e.symm (γE 1) = w
              rw [γE.target]
              exact e.left_inv hw.1 }⟩

theorem pathConnectedSpace_of_connected_charted {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X] :
    PathConnectedSpace X := by
  refine ⟨inferInstance, fun x y => ?_⟩
  let S : Set X := {z | Joined x z}
  have hopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hUo, hzU, hU⟩ := joined_chart_ball (E := E) z
    exact ⟨U, fun w hw => hz.trans (hU w hw), hUo, hzU⟩
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hUo, hzU, hU⟩ := joined_chart_ball (E := E) z
    exact ⟨U, fun w hw hxw => hz (hxw.trans (hU w hw).symm), hUo, hzU⟩
  have hne : S.Nonempty := ⟨x, Joined.refl x⟩
  have huniv : S = Set.univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  have hy : y ∈ S := by rw [huniv]; exact mem_univ y
  exact hy

end Connected

section RecappingAndToAN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

lemma nullLoop_ext {x : X} {l₁ l₂ : NullLoop M x} (h : l₁.loop = l₂.loop) : l₁ = l₂ := by
  cases l₁; cases l₂; dsimp only at h; subst h; rfl

theorem recaps_iff_recapped_of_capIso [PathConnectedSpace X]
    (D : DiskChain) (T : TriangleChart) (hT : TriangleStatement X) (x : X)
    (H : Hamiltonian M) (capIso : capChangeGroup X ≃+ sphereGroup D x)
    (hcap : ∀ (γ : LoopCircle → X) (u v : Cap γ) (T' : TriangleChart) (a : capChangeGroup X),
      gluedClass D v u = (capIso a).val ↔
        (QuotientAddGroup.mk (triangleCap T' v).chain -
            QuotientAddGroup.mk (triangleCap T' u).chain :
          AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = a.val)
    (a : capChangeGroup X) (p q : P_H D H x) :
    Recaps D (capIso a) p.val q.val ↔ Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q) := by
  constructor
  · rintro ⟨l, u, v, hp, hq, hglued⟩
    have hloop : (toANOrbit D T hT q).loop = (toANOrbit D T hT p).loop := by
      funext t
      change q.val.base.loop (turn t) = p.val.base.loop (turn t)
      rw [hp, hq]
    have hp_loop : p.val.base.loop = l.loop := congrArg (fun c : CappedLoop D M x => c.base.loop) hp
    have hq_loop : q.val.base.loop = l.loop := congrArg (fun c : CappedLoop D M x => c.base.loop) hq
    let u' : Cap p.val.base.loop := ⟨u.val, fun z => (u.property z).trans (congrFun hp_loop.symm z)⟩
    let v' : Cap q.val.base.loop := ⟨v.val, fun z => (v.property z).trans (congrFun hq_loop.symm z)⟩
    refine ⟨hloop, triangleCap T u', triangleCap T v', ?_, ?_, ?_⟩
    · cases p with
      | mk pc hpc =>
        dsimp only at hp hp_loop u'
        subst hp; rfl
    · cases q with
      | mk qc hqc =>
        dsimp only at hq hq_loop v'
        subst hq; rfl
    · exact (hcap l.loop u v T a).mp hglued
  · rintro ⟨hloop, D₀, D₁, hD₀, hD₁, hdiff⟩
    have hbase_loop : q.val.base.loop = p.val.base.loop := by
      funext z
      have hz := congrFun hloop (turn.symm z)
      simpa only [toANOrbit, Homeomorph.apply_symm_apply] using hz
    have hbase : q.val.base = p.val.base := nullLoop_ext hbase_loop
    obtain ⟨u, hu⟩ := Quotient.exists_rep p.val.cap
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep q.val.cap
    let v : Cap p.val.base.loop := ⟨v₀.val, fun z => (v₀.property z).trans (congrFun hbase_loop z)⟩
    have hp_eq : p.val = ⟨p.val.base, capClass D u⟩ := by
      cases p with
      | mk pc hpc =>
        cases pc with
        | mk pbase pcap => exact congrArg (CappedLoop.mk pbase) hu.symm
    have hq_eq : q.val = ⟨p.val.base, capClass D v⟩ := by
      cases q with
      | mk qc hqc =>
        cases qc with
        | mk qbase qcap =>
          dsimp only at hbase hv₀ v
          subst hbase
          exact congrArg (CappedLoop.mk p.val.base) hv₀.symm
    have hD₀_eq : (QuotientAddGroup.mk D₀.chain :
        AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) =
        QuotientAddGroup.mk (triangleCap T u).chain := by
      have hcls : D₀.toClass = (triangleCap T u).toClass := by
        rw [hD₀]; change Quotient.lift _ _ p.val.cap = _; rw [← hu]; rfl
      rw [AN.FloerCap.toClass_eq_iff] at hcls
      rw [QuotientAddGroup.eq]
      have hneg : -D₀.chain + (triangleCap T u).chain = -(D₀.chain - (triangleCap T u).chain) := by
        rw [neg_sub, sub_eq_add_neg, add_comm]
      rw [hneg]
      exact AddSubgroup.neg_mem _ hcls
    have hD₁_eq : (QuotientAddGroup.mk D₁.chain :
        AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) =
        QuotientAddGroup.mk (triangleCap T v).chain := by
      have hcls : D₁.toClass = (triangleCap T v₀).toClass := by
        rw [hD₁]; change Quotient.lift _ _ q.val.cap = _; rw [← hv₀]; rfl
      rw [AN.FloerCap.toClass_eq_iff] at hcls
      have hcv : (triangleCap T v₀).chain = (triangleCap T v).chain := rfl
      rw [hcv] at hcls
      rw [QuotientAddGroup.eq]
      have hneg : -D₁.chain + (triangleCap T v).chain = -(D₁.chain - (triangleCap T v).chain) := by
        rw [neg_sub, sub_eq_add_neg, add_comm]
      rw [hneg]
      exact AddSubgroup.neg_mem _ hcls
    have hglued : gluedClass D v u = (capIso a).val :=
      (hcap p.val.base.loop u v T a).mpr (by rw [← hD₁_eq, ← hD₀_eq]; exact hdiff)
    exact ⟨p.val.base, u, v, hp_eq, hq_eq, hglued⟩

/-- Pulling back a `FloerCap` along `T.param.symm` yields a `Cap` with matching boundary. -/
private def floerCapToCap {γ : AN.FloerTime → X} (T : TriangleChart) (Fcap : AN.FloerCap γ) :
    Cap (fun z => γ (turn.symm z)) where
  val := Fcap.disk.comp ⟨T.param.symm, T.param.symm.continuous⟩
  property z := by
    set w : AN.FloerTime := turn.symm z with hw
    have hzw : z = turn w := (turn.apply_symm_apply z).symm
    rw [hzw]
    set r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 w).val
    have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) 0 w).property.1
    have hr1 : r < 1 := by
      have h := (AddCircle.equivIco (1 : ℝ) 0 w).property.2
      linarith only [h]
    have hrw : (r : AN.FloerTime) = w :=
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply w
    by_cases h13 : r < 1 / 3
    · let p : AN.FloerSimplex 2 := ⟨![0, 3 * r], by
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · fin_cases i <;> fin_cases j
          · exact le_rfl
          · change (0 : ℝ) ≤ 3 * r; linarith only [hr0]
          · exact absurd hij (by decide)
          · exact le_rfl
        · fin_cases i
          · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; exact ⟨le_rfl, zero_le_one⟩
          · change (0 : ℝ) ≤ 3 * r ∧ 3 * r ≤ 1; exact ⟨by linarith only [hr0], by linarith only [h13]⟩⟩
      have hpT : T.param p = boundaryPoint (turn w) := by
        rw [T.first p rfl]
        congr 2
        change ((3 * r / 3 : ℝ) : AN.FloerTime) = w
        rw [show (3 * r / 3 : ℝ) = r by ring, hrw]
      have hsymm : T.param.symm (boundaryPoint (turn w)) = p := by
        rw [← hpT, Homeomorph.symm_apply_apply]
      change Fcap.disk (T.param.symm (boundaryPoint (turn w))) = γ (turn.symm (turn w))
      rw [hsymm, turn.symm_apply_apply, Fcap.edge01 p rfl]
      congr 1
      change ((3 * r / 3 : ℝ) : AN.FloerTime) = w
      rw [show (3 * r / 3 : ℝ) = r by ring, hrw]
    · by_cases h23 : r < 2 / 3
      · let p : AN.FloerSimplex 2 := ⟨![3 * r - 1, 1], by
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · fin_cases i <;> fin_cases j
            · exact le_rfl
            · change 3 * r - 1 ≤ 1; linarith only [h23]
            · exact absurd hij (by decide)
            · exact le_rfl
          · fin_cases i
            · change (0 : ℝ) ≤ 3 * r - 1 ∧ 3 * r - 1 ≤ 1
              exact ⟨by linarith only [h13], by linarith only [h23]⟩
            · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; exact ⟨zero_le_one, le_rfl⟩⟩
        have hpT : T.param p = boundaryPoint (turn w) := by
          rw [T.second p rfl]
          congr 2
          change (((1 + (3 * r - 1)) / 3 : ℝ) : AN.FloerTime) = w
          rw [show ((1 + (3 * r - 1)) / 3 : ℝ) = r by ring, hrw]
        have hsymm : T.param.symm (boundaryPoint (turn w)) = p := by
          rw [← hpT, Homeomorph.symm_apply_apply]
        change Fcap.disk (T.param.symm (boundaryPoint (turn w))) = γ (turn.symm (turn w))
        rw [hsymm, turn.symm_apply_apply, Fcap.edge12 p rfl]
        congr 1
        change (((1 + (3 * r - 1)) / 3 : ℝ) : AN.FloerTime) = w
        rw [show ((1 + (3 * r - 1)) / 3 : ℝ) = r by ring, hrw]
      · let p : AN.FloerSimplex 2 := ⟨![3 * (1 - r), 3 * (1 - r)], by
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · fin_cases i <;> fin_cases j
            · exact le_rfl
            · exact le_rfl
            · exact absurd hij (by decide)
            · exact le_rfl
          · fin_cases i
            · change (0 : ℝ) ≤ 3 * (1 - r) ∧ 3 * (1 - r) ≤ 1
              exact ⟨by linarith only [hr1], by linarith only [h23]⟩
            · change (0 : ℝ) ≤ 3 * (1 - r) ∧ 3 * (1 - r) ≤ 1
              exact ⟨by linarith only [hr1], by linarith only [h23]⟩⟩
        have hpT : T.param p = boundaryPoint (turn w) := by
          rw [T.third p rfl]
          congr 2
          change ((1 - 3 * (1 - r) / 3 : ℝ) : AN.FloerTime) = w
          rw [show (1 - 3 * (1 - r) / 3 : ℝ) = r by ring, hrw]
        have hsymm : T.param.symm (boundaryPoint (turn w)) = p := by
          rw [← hpT, Homeomorph.symm_apply_apply]
        change Fcap.disk (T.param.symm (boundaryPoint (turn w))) = γ (turn.symm (turn w))
        rw [hsymm, turn.symm_apply_apply, Fcap.edge20 p rfl]
        congr 1
        change ((1 - 3 * (1 - r) / 3 : ℝ) : AN.FloerTime) = w
        rw [show (1 - 3 * (1 - r) / 3 : ℝ) = r by ring, hrw]

/-- On a path-connected manifold, `toANOrbit D T hT` is a bijection `P_H D H x ≃ AN.FloerCappedOrbit`. -/
theorem toANOrbit_bijective [PathConnectedSpace X]
    (D : DiskChain) (T : TriangleChart) (hT : TriangleStatement X) (x : X) (H : Hamiltonian M) :
    Function.Bijective (toANOrbit D T hT (H := H) (x := x)) := by
  constructor
  · intro p q hpq
    have hloop : p.val.base.loop = q.val.base.loop := by
      funext z
      have h := congrFun (congrArg AN.FloerCappedOrbit.loop hpq) (turn.symm z)
      simpa only [toANOrbit, Homeomorph.apply_symm_apply] using h
    have hbase : p.val.base = q.val.base := nullLoop_ext hloop
    obtain ⟨u, hu⟩ := Quotient.exists_rep p.val.cap
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep q.val.cap
    let v : Cap p.val.base.loop := ⟨v₀.val, fun z => (v₀.property z).trans (congrFun hloop.symm z)⟩
    have hcap_eq : (triangleCap T u).toClass = (triangleCap T v).toClass := by
      have hheq : HEq (toANOrbit D T hT p).cap (toANOrbit D T hT q).cap := by rw [hpq]
      cases p with
      | mk pc hpc =>
        cases pc with
        | mk pbase pcap =>
          cases q with
          | mk qc hqc =>
            cases qc with
            | mk qbase qcap =>
              dsimp only at hbase hu hv₀ v hheq
              subst hbase
              have hceq : (Quotient.lift (fun u : Cap pbase.loop => (triangleCap T u).toClass)
                  (fun u v huv => (hT.2 D _ u v T T).mpr ((sameCap_iff D u v).mp (Quotient.sound huv)))
                  pcap) =
                  (Quotient.lift (fun u : Cap pbase.loop => (triangleCap T u).toClass)
                  (fun u v huv => (hT.2 D _ u v T T).mpr ((sameCap_iff D u v).mp (Quotient.sound huv)))
                  qcap) := eq_of_heq hheq
              rw [← hu, ← hv₀] at hceq
              exact hceq
    have hsame : capClass D u = capClass D v :=
      (sameCap_iff D u v).mpr ((hT.2 D _ u v T T).mp hcap_eq)
    apply Subtype.ext
    cases p with
    | mk pc hpc =>
      cases pc with
      | mk pbase pcap =>
        cases q with
        | mk qc hqc =>
          cases qc with
          | mk qbase qcap =>
            dsimp only at hbase hu hv₀ v hsame
            subst hbase
            exact congrArg (CappedLoop.mk pbase) (hu.symm.trans (hsame.trans hv₀))
  · intro γ
    obtain ⟨Fcap, hFcap⟩ := γ.boundsDisk
    let u : Cap (fun z => γ.loop (turn.symm z)) := floerCapToCap T Fcap
    let l : NullLoop M x :=
      { loop := fun z => γ.loop (turn.symm z)
        smooth := by simpa only [Homeomorph.symm_apply_apply] using γ.smooth
        bounds := ⟨u⟩
        component := PathConnectedSpace.joined x _ }
    have hode : orbitODE H l.loop := by
      intro t
      simpa only [l, Homeomorph.symm_apply_apply] using γ.ode t
    refine ⟨⟨⟨l, capClass D u⟩, hode⟩, ?_⟩
    have hloop_eq : (fun t => l.loop (turn t)) = γ.loop := by
      funext t; exact congrArg γ.loop (turn.symm_apply_apply t)
    have hdisk : (triangleCap T u).disk = Fcap.disk := by
      ext p; exact congrArg Fcap.disk (T.param.symm_apply_apply p)
    have htoClass : ∀ {γ₁ γ₂ : AN.FloerTime → X} (hγ : γ₁ = γ₂)
        (c₁ : AN.FloerCap γ₁) (c₂ : AN.FloerCap γ₂),
        c₁.disk = c₂.disk → HEq c₁.toClass c₂.toClass := by
      rintro γ₁ _ rfl c₁ c₂ hd
      cases c₁; cases c₂; dsimp only at hd; subst hd; rfl
    have hcap_heq : HEq (toANOrbit D T hT ⟨⟨l, capClass D u⟩, hode⟩).cap γ.cap := by
      change HEq (triangleCap T u).toClass γ.cap
      rw [← hFcap]
      exact htoClass hloop_eq (triangleCap T u) Fcap hdisk
    cases hq : toANOrbit D T hT ⟨⟨l, capClass D u⟩, hode⟩
    cases γ
    rw [hq] at hcap_heq
    dsimp only at hloop_eq hcap_heq
    have hlp : (toANOrbit D T hT ⟨⟨l, capClass D u⟩, hode⟩).loop = _ := hloop_eq
    rw [hq] at hlp; dsimp only at hlp
    subst hlp; cases eq_of_heq hcap_heq; rfl

end RecappingAndToAN

end ImplicitAtlas.Full.HF.SmallMorseGenerators
