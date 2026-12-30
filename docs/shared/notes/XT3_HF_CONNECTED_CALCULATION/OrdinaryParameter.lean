import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation.PeriodData
import ImplicitAtlas.Specs.Full.HF.MFNovikovCalculation
import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry
import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit

/-!
# Connected Calculation · Ordinary Floer Parameter, Generator Action & Constant Vertices

Constructs the ordinary Hamiltonian Floer parameter data `Ordinary.Parameter M`, the equivariant
generator action `FA.GeneratorAction`, the `HF08ActualGeneratorReadout`, the `Recapped` orbit
compatibility (`Ordinary.Realization.recap`), and constant autonomous point embeddings
`pointSimpBase → B.S` on any connected closed symplectic manifold `M` (Pardon §§10.1–10.2, §10.5,
Appendix C.1):

1. `toANOrbitEquiv`: canonical bijection `P_H D H x ≃ AN.FloerCappedOrbit M.symp H.value` on any
   connected manifold, whose forward map is `toANOrbit D T hT`, plus `recapped_transport`.
2. `ordinarySimpBase`, `ordinaryCell`, `ordinaryPull`, `ordinaryKan`, `ordinarySimplex`,
   `ordinaryActual`, `ordinaryH`, `ordinaryVertex`, `ordinaryF`, `ordinaryRegular`, `ordinaryP`,
   `ordinaryOrbit`, `ordinaryRealizes`, and `ordinaryParameter_of_finiteness` (parametrized on
   `FlowFinitenessStatement`).
3. `ordinaryGenAction`, `ordinaryGenAction_recaps`, `ordinaryGenAction_recapped`, and
   `ordinaryActualGeneratorReadout` (`HF08ActualGeneratorReadout`).
4. `constJCell`, `constHCell`, `constJHCell`, `pointSimpBase`, `constSemiMap`,
   `constSemiMap_hamiltonian`, and `constSemiMap_autonomous`.

Completely independent of `MorseRevisedBReadout` and `SmallMorseAtlasAll`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.FA

/-! ## Section 1: Orbit bijection `P_H D H x ≃ AN.FloerCappedOrbit M.symp H.value` -/

section OrbitEquiv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- Rebase a capped periodic orbit `p : P_H D H x` at its own starting point `p.val.base.loop (turn 0)`.
The underlying loop and cap class are definitionally unchanged. -/
def rebaseP_H (D : DiskChain) (H : Hamiltonian M) {x : X} (p : P_H D H x) :
    P_H D H (p.val.base.loop (turn 0)) :=
  ⟨⟨⟨p.val.base.loop, p.val.base.smooth, p.val.base.bounds, Joined.refl _⟩, p.val.cap⟩, p.property⟩

theorem floerCap_heq_of_disk {γ₁ γ₂ : AN.FloerTime → X} (hγ : γ₁ = γ₂)
    (D₁ : AN.FloerCap γ₁) (D₂ : AN.FloerCap γ₂) (hd : D₁.disk = D₂.disk) :
    HEq D₁.toClass D₂.toClass := by
  subst hγ
  have hD : D₁ = D₂ := by
    cases D₁
    cases D₂
    cases hd
    rfl
  rw [hD]

private theorem floerCappedOrbit_cap_heq {H : X → AN.FloerTime → ℝ}
    {a b : AN.FloerCappedOrbit M.symp H} (h : a = b) : HEq a.cap b.cap := by
  subst h
  rfl

theorem floerCappedOrbit_ext {H : X → AN.FloerTime → ℝ}
    {a b : AN.FloerCappedOrbit M.symp H}
    (hl : a.loop = b.loop) (hc : HEq a.cap b.cap) : a = b := by
  cases a
  cases b
  dsimp only at hl hc
  subst hl
  cases hc
  rfl

private theorem fin2_monotone_of_le {a b : ℝ} (hab : a ≤ b) : Monotone ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hab
  · exact absurd hij (by decide)
  · exact le_rfl

private theorem mem_floerSimplex2 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (![a, b] : Fin 2 → ℝ) ∈ AN.floerSimplex 2 := by
  refine ⟨fin2_monotone_of_le hab, fun j => ?_⟩
  fin_cases j
  · exact ⟨ha, hab.trans hb⟩
  · exact ⟨ha.trans hab, hb⟩

/-- Pull back a triangular `AN.FloerCap` along `T.param.symm` to obtain a circular `Cap`. -/
def triangleCapInv (T : TriangleChart) {γ : AN.FloerTime → X} (D₀ : AN.FloerCap γ) :
    Cap (fun z => γ (turn.symm z)) where
  val := D₀.disk.comp ⟨T.param.symm, T.param.symm.continuous⟩
  property := by
    intro z
    let tIco := AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)
    let t : ℝ := tIco.val
    have ht0 : 0 ≤ t := tIco.property.1
    have ht1 : t < 1 := by
      have h := tIco.property.2
      linarith only [h]
    have ht_coe : (t : AN.FloerTime) = turn.symm z := by
      change ((AddCircle.equivIco (1 : ℝ) 0).symm tIco) = turn.symm z
      exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (turn.symm z)
    have htz : turn (t : AN.FloerTime) = z := by
      rw [ht_coe]
      exact turn.apply_symm_apply z
    change D₀.disk (T.param.symm (boundaryPoint z)) = γ (turn.symm z)
    by_cases h1 : t ≤ (1 : ℝ) / 3
    · let p : AN.FloerSimplex 2 := ⟨![0, 3 * t], mem_floerSimplex2 le_rfl (by linarith only [ht0])
        (by linarith only [h1])⟩
      have hp0 : p.val 0 = 0 := rfl
      have hparam : T.param p = boundaryPoint z := by
        rw [T.first p hp0]
        have heq : p.val 1 / 3 = t := by
          change (3 * t) / 3 = t
          ring
        rw [heq, htz]
      have hsymm : T.param.symm (boundaryPoint z) = p :=
        T.param.symm_apply_eq.mpr hparam.symm
      rw [hsymm, D₀.edge01 p hp0]
      have heq : p.val 1 / 3 = t := by
        change (3 * t) / 3 = t
        ring
      rw [heq, ht_coe]
    · by_cases h2 : t ≤ (2 : ℝ) / 3
      · let p : AN.FloerSimplex 2 := ⟨![3 * t - 1, 1],
          mem_floerSimplex2 (by linarith only [h1]) (by linarith only [h2]) le_rfl⟩
        have hp1 : p.val 1 = 1 := rfl
        have hparam : T.param p = boundaryPoint z := by
          rw [T.second p hp1]
          have heq : (1 + p.val 0) / 3 = t := by
            change (1 + (3 * t - 1)) / 3 = t
            ring
          rw [heq, htz]
        have hsymm : T.param.symm (boundaryPoint z) = p :=
          T.param.symm_apply_eq.mpr hparam.symm
        rw [hsymm, D₀.edge12 p hp1]
        have heq : (1 + p.val 0) / 3 = t := by
          change (1 + (3 * t - 1)) / 3 = t
          ring
        rw [heq, ht_coe]
      · let p : AN.FloerSimplex 2 := ⟨![3 * (1 - t), 3 * (1 - t)],
          mem_floerSimplex2 (by linarith only [ht1]) le_rfl (by linarith only [h2])⟩
        have hp01 : p.val 0 = p.val 1 := rfl
        have hparam : T.param p = boundaryPoint z := by
          rw [T.third p hp01]
          have heq : 1 - p.val 0 / 3 = t := by
            change 1 - (3 * (1 - t)) / 3 = t
            ring
          rw [heq, htz]
        have hsymm : T.param.symm (boundaryPoint z) = p :=
          T.param.symm_apply_eq.mpr hparam.symm
        rw [hsymm, D₀.edge20 p hp01]
        have heq : 1 - p.val 0 / 3 = t := by
          change 1 - (3 * (1 - t)) / 3 = t
          ring
        rw [heq, ht_coe]

/-- On a connected charted manifold, `toANOrbit D T hT` is a bijection
`P_H D H x ≃ AN.FloerCappedOrbit M.symp H.value`. -/
def toANOrbitEquiv [ConnectedSpace X] (D : DiskChain) (T : TriangleChart)
    (hT : TriangleStatement X) (x : X) (H : Hamiltonian M) :
    P_H D H x ≃ AN.FloerCappedOrbit M.symp H.value :=
  Equiv.ofBijective (toANOrbit D T hT)
    ⟨by
      intro p q hpq
      have hloop : p.val.base.loop = q.val.base.loop := by
        funext z
        have h := congrFun (congrArg AN.FloerCappedOrbit.loop hpq) (turn.symm z)
        simpa only [toANOrbit, Homeomorph.apply_symm_apply] using h
      have hbase : p.val.base = q.val.base := by
        cases hp : p.val.base
        cases hq : q.val.base
        rw [hp, hq] at hloop
        dsimp only at hloop
        subst hloop
        rfl
      apply Subtype.ext
      cases p with
      | mk pc hpc =>
        cases q with
        | mk qc hqc =>
          cases pc with
          | mk pb pcap =>
            cases qc with
            | mk qb qcap =>
              dsimp only at hbase hpq ⊢
              subst hbase
              obtain ⟨u, hu⟩ := Quotient.exists_rep pcap
              obtain ⟨v, hv⟩ := Quotient.exists_rep qcap
              have hcap_an : (triangleCap T u).toClass = (triangleCap T v).toClass := by
                have h : (toANOrbit D T hT ⟨⟨pb, pcap⟩, hpc⟩).cap =
                    (toANOrbit D T hT ⟨⟨pb, qcap⟩, hqc⟩).cap :=
                  eq_of_heq (floerCappedOrbit_cap_heq hpq)
                change Quotient.lift _ _ pcap = Quotient.lift _ _ qcap at h
                rw [← hu, ← hv] at h
                exact h
              have hglued : gluedClass D u v = 0 := (hT.2 D pb.loop u v T T).mp hcap_an
              have hcap_eq : capClass D u = capClass D v := (sameCap_iff D u v).mpr hglued
              rw [← hu, ← hv]
              exact congrArg (CappedLoop.mk pb) hcap_eq,
     by
      intro γ
      obtain ⟨D₀, hD₀⟩ := γ.boundsDisk
      let l : NullLoop M x :=
        { loop := fun z => γ.loop (turn.symm z)
          smooth := by
            have hfn : (fun s : ℝ => γ.loop (turn.symm (turn (s : AN.FloerTime)))) =
                fun s : ℝ => γ.loop (s : AN.FloerTime) := by
              funext s
              exact congrArg γ.loop (turn.symm_apply_apply _)
            rw [hfn]
            exact γ.smooth
          bounds := ⟨triangleCapInv T D₀⟩
          component := joined_of_connected_charted (E := E) x _ }
      have hode : orbitODE H l.loop := by
        intro t
        have hfn : (fun s : ℝ => l.loop (turn (s : AN.FloerTime))) =
            fun s : ℝ => γ.loop (s : AN.FloerTime) := by
          funext s
          exact congrArg γ.loop (turn.symm_apply_apply _)
        rw [hfn]
        exact γ.ode t
      refine ⟨⟨⟨l, capClass D (triangleCapInv T D₀)⟩, hode⟩, ?_⟩
      apply floerCappedOrbit_ext
      · funext t
        exact congrArg γ.loop (turn.symm_apply_apply t)
      · rw [← hD₀]
        apply floerCap_heq_of_disk
        · funext t
          exact congrArg γ.loop (turn.symm_apply_apply t)
        · ext q
          exact congrArg D₀.disk (T.param.symm_apply_apply q)⟩

theorem toANOrbitEquiv_apply [ConnectedSpace X] (D : DiskChain) (T : TriangleChart)
    (hT : TriangleStatement X) (x : X) (H : Hamiltonian M) (p : P_H D H x) :
    toANOrbitEquiv D T hT x H p = toANOrbit D T hT p := rfl

/-- Transporting two `AN.FloerCappedOrbit`s along an equality of Hamiltonians preserves `Recapped`. -/
theorem recapped_cast {H₁ H₂ : X → AN.FloerTime → ℝ} (hH : H₁ = H₂)
    (a : capChangeGroup X) (γ γ' : AN.FloerCappedOrbit M.symp H₁) :
    Recapped a (cast (congrArg (AN.FloerCappedOrbit M.symp) hH) γ)
      (cast (congrArg (AN.FloerCappedOrbit M.symp) hH) γ') ↔ Recapped a γ γ' := by
  subst hH
  rfl

end OrbitEquiv

/-! ## Section 2: Ordinary Floer `Parameter M` components -/

section OrdinaryComponents

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

/-- The simplicial base `JH•(M)` extracted from `Ordinary.Continuation M`. -/
def ordinarySimpBase (hCont : Ordinary.Continuation M) : FA.SimpBase.{0} :=
  Classical.choose hCont.2.2.1.2.2

theorem ordinarySimpBase_spec (hCont : Ordinary.Continuation M) :
    BulletStructure (ordinarySimpBase hCont) (JHCell M)
      (fun n => JFamily M n × HFamily M n)
      (fun p => (p.1.val, p.2.val))
      (fun {_ _} f p => (pullback f p.1, pullback f p.2)) ∧
      ContractibleKan (ordinarySimpBase hCont).toSemiBase :=
  Classical.choose_spec hCont.2.2.1.2.2

/-- Cell equivalence `S.cell n ≃ JHCell M n` from `BulletStructure`. -/
def ordinaryCell (hCont : Ordinary.Continuation M) (n : ℕ) :
    (ordinarySimpBase hCont).cell n ≃ JHCell M n :=
  Equiv.cast (Classical.choose (ordinarySimpBase_spec hCont).1 n)

theorem ordinaryPull (hCont : Ordinary.Continuation M) {n m : ℕ}
    (c : (ordinarySimpBase hCont).cell m) (f : Fin (n + 1) → Fin (m + 1)) (h : Monotone f) :
    ((ordinaryCell hCont n ((ordinarySimpBase hCont).map c f h)).1.val,
      (ordinaryCell hCont n ((ordinarySimpBase hCont).map c f h)).2.val) =
      (pullback f (ordinaryCell hCont m c).1.val, pullback f (ordinaryCell hCont m c).2.val) := by
  have hspec :=
    @Classical.choose_spec (∀ k, (ordinarySimpBase hCont).cell k = JHCell M k) _
      (ordinarySimpBase_spec hCont).1 n m (ordinaryCell hCont m c) f h
  simpa only [ordinaryCell, Equiv.cast_apply, cast_cast, cast_eq] using hspec

theorem ordinaryKan (hCont : Ordinary.Continuation M) :
    ContractibleKan (ordinarySimpBase hCont).toSemiBase :=
  (ordinarySimpBase_spec hCont).2

/-- The `AN.FloerHamiltonianSimplex` associated to each cell of `JH•(M)`. -/
def ordinarySimplex (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    {n : ℕ} (c : (ordinarySimpBase hCont).cell n) : AN.FloerHamiltonianSimplex M.symp n :=
  Classical.choose (hCap.2.2.2.2.2.2 n (ordinaryCell hCont n c))

theorem ordinaryActual (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    {n : ℕ} (c : (ordinarySimpBase hCont).cell n) :
    SimplexOfCell (ordinaryCell hCont n c) (ordinarySimplex hCont hCap c) :=
  Classical.choose_spec (hCap.2.2.2.2.2.2 n (ordinaryCell hCont n c))

/-- The Hamiltonian attached to a 0-cell `z` of `JH•(M)`. -/
def ordinaryH (hCont : Ordinary.Continuation M) (z : (ordinarySimpBase hCont).cell 0) :
    Hamiltonian M :=
  (ordinaryCell hCont 0 z).2.val (vertexPt 0)

theorem ordinaryVertex (hCont : Ordinary.Continuation M) {n : ℕ}
    (c : (ordinarySimpBase hCont).cell n) (i : Fin (n + 1)) :
    ordinaryH hCont ((ordinarySimpBase hCont).toSemiBase.vertexAt c i) =
      (ordinaryCell hCont n c).2.val (vertexPt i) := by
  have hp : (ordinaryCell hCont 0 ((ordinarySimpBase hCont).toSemiBase.vertexAt c i)).2.val =
      pullback (fun _ : Fin 1 => i) (ordinaryCell hCont n c).2.val :=
    congrArg Prod.snd
      (ordinaryPull hCont c (fun _ : Fin 1 => i) (FA.strictMono_fin_one _).monotone)
  have hv := congrFun hp (vertexPt (0 : Fin 1))
  have hmap := (hCont.1 n 0 0).2.2.1 (fun _ : Fin 1 => i) (0 : Fin 1)
  change (ordinaryCell hCont 0 ((ordinarySimpBase hCont).toSemiBase.vertexAt c i)).2.val (vertexPt 0) = _
  rw [hv]
  exact congrArg (ordinaryCell hCont n c).2.val hmap

/-- The chosen flow at each 0-cell `z` of `JH•(M)`. -/
def ordinaryF (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (z : (ordinarySimpBase hCont).cell 0) : Flow (ordinaryH hCont z) :=
  Classical.choice (hCap.2.1 (ordinaryH hCont z)).1

theorem ordinaryRegular (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (z : (ordinarySimpBase hCont).cell 0) : Regular (ordinaryF hCont hCap z) :=
  (ordinaryCell hCont 0 z).2.property.2.2 0 (ordinaryF hCont hCap z)

/-- The graded, action-filtered generators `P_H` over `JH•(M)`. -/
def ordinaryP [ConnectedSpace X] (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) :
    FA.Generators.{0, 0} (ordinarySimpBase hCont).toSemiBase :=
  HF.generators pkg.disk (Z := (ordinarySimpBase hCont).toSemiBase) pkg.x
    (ordinaryH hCont) (ordinaryF hCont hCap) (ordinaryRegular hCont hCap) hCap.2.2.2.1

theorem ordinaryGrading [ConnectedSpace X] (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) (z : (ordinarySimpBase hCont).cell 0)
    (p : (ordinaryP hCont hCap pkg).gen z) :
    conleyZehnder pkg.disk (ordinaryF hCont hCap z) (rebaseP_H pkg.disk (ordinaryH hCont z) p)
      ((ordinaryP hCont hCap pkg).grade z p) :=
  (Classical.choose_spec
    (((hCap.2.2.2.1 pkg.disk pkg.x).2.2 (ordinaryH hCont z) (ordinaryF hCont hCap z)
      (ordinaryRegular hCont hCap z) p).1.exists))

theorem ordinaryAction [ConnectedSpace X] (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) (z : (ordinarySimpBase hCont).cell 0)
    (p : (ordinaryP hCont hCap pkg).gen z) :
    actionValue pkg.disk (rebaseP_H pkg.disk (ordinaryH hCont z) p)
      ((ordinaryP hCont hCap pkg).action z p) :=
  (Classical.choose_spec
    (((hCap.2.2.2.1 pkg.disk pkg.x).2.2 (ordinaryH hCont z) (ordinaryF hCont hCap z)
      (ordinaryRegular hCont hCap z) p).2.exists))

theorem ordinaryVertexHamiltonian_eq (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    {n : ℕ} (c : (ordinarySimpBase hCont).cell n) (i : Fin (n + 1)) :
    (ordinaryH hCont ((ordinarySimpBase hCont).toSemiBase.vertexAt c i)).value =
      (ordinarySimplex hCont hCap c).hamiltonian (AN.FloerSimplex.vertex i) := by
  rw [ordinaryVertex hCont c i, (ordinaryActual hCont hCap c).1 (AN.FloerSimplex.vertex i)]
  rfl

/-- Canonical identification of the vertex generators with `(σ c).Orbit i`. -/
def ordinaryOrbit [ConnectedSpace X] (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) {n : ℕ} (c : (ordinarySimpBase hCont).cell n)
    (i : Fin (n + 1)) :
    (ordinaryP hCont hCap pkg).gen ((ordinarySimpBase hCont).toSemiBase.vertexAt c i) ≃
      (ordinarySimplex hCont hCap c).Orbit i :=
  (toANOrbitEquiv pkg.disk pkg.triangle pkg.triangleStmt pkg.x
    (ordinaryH hCont ((ordinarySimpBase hCont).toSemiBase.vertexAt c i))).trans
    (Equiv.cast (congrArg (AN.FloerCappedOrbit M.symp)
      (ordinaryVertexHamiltonian_eq hCont hCap c i)))

theorem ordinaryRealizes [ConnectedSpace X] (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) {n : ℕ} (c : (ordinarySimpBase hCont).cell n)
    (i : Fin (n + 1))
    (p : (ordinaryP hCont hCap pkg).gen ((ordinarySimpBase hCont).toSemiBase.vertexAt c i)) :
    HEq (ordinaryOrbit hCont hCap pkg c i p)
      (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt
        (rebaseP_H pkg.disk (ordinaryH hCont ((ordinarySimpBase hCont).toSemiBase.vertexAt c i)) p)) := by
  change HEq (cast (congrArg (AN.FloerCappedOrbit M.symp)
      (ordinaryVertexHamiltonian_eq hCont hCap c i))
      (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt p))
    (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt p)
  exact cast_heq _ _

/-- Assemble `Ordinary.Parameter M` from `Ordinary.Continuation M`, `HF08CappedGeometry M`,
`ConnectedPeriodPackage M`, and the Gromov-compactness finiteness condition
`FlowFinitenessStatement` on each cell. -/
def ordinaryParameter_of_finiteness [ConnectedSpace X]
    (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M)
    (hfin : ∀ {n : ℕ} (c : (ordinarySimpBase hCont).cell n),
      FlowFinitenessStatement (ordinarySimplex hCont hCap c)
        (fun i p => (ordinaryP hCont hCap pkg).action _
          ((ordinaryOrbit hCont hCap pkg c i).symm p))) :
    Ordinary.Parameter M where
  S := ordinarySimpBase hCont
  cell := ordinaryCell hCont
  pull := ordinaryPull hCont
  kan := ordinaryKan hCont
  σ := ordinarySimplex hCont hCap
  actual := ordinaryActual hCont hCap
  disk := pkg.disk
  triangle := pkg.triangle
  comparison := pkg.triangleStmt
  H := ordinaryH hCont
  vertex := ordinaryVertex hCont
  F := ordinaryF hCont hCap
  regular := ordinaryRegular hCont hCap
  P := ordinaryP hCont hCap pkg
  base _ p := p.val.base.loop (turn 0)
  periodic z p := rebaseP_H pkg.disk (ordinaryH hCont z) p
  based _ _ := rfl
  grading := ordinaryGrading hCont hCap pkg
  action := ordinaryAction hCont hCap pkg
  orbit := ordinaryOrbit hCont hCap pkg
  realizes := ordinaryRealizes hCont hCap pkg
  finite := hfin

end OrdinaryComponents

/-! ## Section 3: Equivariant generator action & `HF08ActualGeneratorReadout` -/

section GeneratorActionSection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  {M : GW.ClosedSymplectic E X}

private def coverDeck (hCap : HF08CappedGeometry M) (pkg : ConnectedPeriodPackage M) :
    sphereGroup pkg.disk pkg.x → CappedLoop pkg.disk M pkg.x → CappedLoop pkg.disk M pkg.x :=
  Classical.choose (hCap.2.2.1 pkg.disk pkg.x).2.2

private theorem coverDeck_spec (hCap : HF08CappedGeometry M) (pkg : ConnectedPeriodPackage M) :
    let T := coverDeck hCap pkg
    (∀ a p q, T a p = q ↔ Recaps pkg.disk a p q) ∧
    (∀ a, Continuous (T a)) ∧ (∀ p, T 0 p = p) ∧
    (∀ a b p, T (a + b) p = T a (T b p)) ∧
    (∀ a p, T a p = p → a = 0) ∧
    (∀ p q, p.base = q.base ↔ ∃! a, T a p = q) ∧
    (∀ (H : Hamiltonian M) a p, orbitODE H (T a p).base.loop ↔ orbitODE H p.base.loop) :=
  Classical.choose_spec (hCap.2.2.1 pkg.disk pkg.x).2.2

/-- The free deck-transformation action of `Multiplicative (capChangeGroup X)` on
`ordinaryP hCont hCap pkg`, with grading and action homomorphisms equal to `hfCapGrading`. -/
def ordinaryGenAction (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) :
    FA.GeneratorAction (ordinarySimpBase hCont).toSemiBase (ordinaryP hCont hCap pkg)
      (Multiplicative ↥(capChangeGroup X)) where
  act z g p :=
    ⟨coverDeck hCap pkg (pkg.capIso g.toAdd) p.val,
      ((coverDeck_spec hCap pkg).2.2.2.2.2.2 (ordinaryH hCont z) (pkg.capIso g.toAdd) p.val).mpr
        p.property⟩
  act_one z p := by
    apply Subtype.ext
    change coverDeck hCap pkg (pkg.capIso 0) p.val = p.val
    rw [AddEquiv.map_zero pkg.capIso]
    exact (coverDeck_spec hCap pkg).2.2.1 p.val
  act_mul z g h p := by
    apply Subtype.ext
    change coverDeck hCap pkg (pkg.capIso (g.toAdd + h.toAdd)) p.val =
      coverDeck hCap pkg (pkg.capIso g.toAdd) (coverDeck hCap pkg (pkg.capIso h.toAdd) p.val)
    have hadd : pkg.capIso (g.toAdd + h.toAdd) = pkg.capIso g.toAdd + pkg.capIso h.toAdd :=
      pkg.capIso.map_add' g.toAdd h.toAdd
    rw [hadd]
    exact (coverDeck_spec hCap pkg).2.2.2.1 _ _ _
  free z g p hgp := by
    have hval : coverDeck hCap pkg (pkg.capIso g.toAdd) p.val = p.val := congrArg Subtype.val hgp
    have hiso : pkg.capIso g.toAdd = 0 := (coverDeck_spec hCap pkg).2.2.2.2.1 _ _ hval
    have hadd : g.toAdd = 0 := pkg.capIso.injective (hiso.trans (AddEquiv.map_zero pkg.capIso).symm)
    exact Multiplicative.toAdd.injective hadd
  gr := (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).gr
  a := (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).a
  grade_act z g p := by
    let q : (ordinaryP hCont hCap pkg).gen z :=
      ⟨coverDeck hCap pkg (pkg.capIso g.toAdd) p.val,
        ((coverDeck_spec hCap pkg).2.2.2.2.2.2 (ordinaryH hCont z) (pkg.capIso g.toAdd) p.val).mpr
          p.property⟩
    have hrec : Recaps pkg.disk (pkg.capIso g.toAdd) p.val q.val :=
      ((coverDeck_spec hCap pkg).1 _ _ _).mp rfl
    have hshift := hfPeriodShift pkg.disk pkg.x pkg.c pkg.a (ordinaryH hCont z)
      hCap.2.2.2.2.1 pkg.cperiod pkg.aperiod
      (ordinaryF hCont hCap z) (ordinaryRegular hCont hCap z)
      (pkg.capIso g.toAdd) p q hrec
      ((ordinaryP hCont hCap pkg).grade z p)
      ((ordinaryP hCont hCap pkg).grade z q)
      ((ordinaryP hCont hCap pkg).action z p)
      ((ordinaryP hCont hCap pkg).action z q)
      (ordinaryGrading hCont hCap pkg z p)
      (ordinaryGrading hCont hCap pkg z q)
      (ordinaryAction hCont hCap pkg z p)
      (ordinaryAction hCont hCap pkg z q)
    have hgr := congrArg Prod.fst hshift
    dsimp only at hgr
    have heq : (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).gr g =
        (HF08SphereGrading pkg.disk pkg.x pkg.c pkg.a).gr (Multiplicative.ofAdd (pkg.capIso g.toAdd)) :=
      rfl
    change (ordinaryP hCont hCap pkg).grade z q =
      (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).gr g + (ordinaryP hCont hCap pkg).grade z p
    rw [heq]
    omega
  action_act z g p := by
    have hrec : Recaps pkg.disk (pkg.capIso g.toAdd) p.val
        (coverDeck hCap pkg (pkg.capIso g.toAdd) p.val) :=
      ((coverDeck_spec hCap pkg).1 _ _ _).mp rfl
    have hshift := hfPeriodShift pkg.disk pkg.x pkg.c pkg.a (ordinaryH hCont z)
      hCap.2.2.2.2.1 pkg.cperiod pkg.aperiod
      (ordinaryF hCont hCap z) (ordinaryRegular hCont hCap z)
      (pkg.capIso g.toAdd) p
      ⟨coverDeck hCap pkg (pkg.capIso g.toAdd) p.val,
        ((coverDeck_spec hCap pkg).2.2.2.2.2.2 (ordinaryH hCont z) (pkg.capIso g.toAdd) p.val).mpr
          p.property⟩
      hrec
      ((ordinaryP hCont hCap pkg).grade z p)
      ((ordinaryP hCont hCap pkg).grade z _)
      ((ordinaryP hCont hCap pkg).action z p)
      ((ordinaryP hCont hCap pkg).action z _)
      (ordinaryGrading hCont hCap pkg z p)
      (ordinaryGrading hCont hCap pkg z _)
      (ordinaryAction hCont hCap pkg z p)
      (ordinaryAction hCont hCap pkg z _)
    have ha := congrArg Prod.snd hshift
    dsimp only at ha
    have heq : (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).a g =
        (HF08SphereGrading pkg.disk pkg.x pkg.c pkg.a).a (Multiplicative.ofAdd (pkg.capIso g.toAdd)) :=
      rfl
    rw [heq]
    linarith only [ha]
  gr_hom := (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).gr_mul
  a_hom := (hfCapGrading pkg.disk pkg.x pkg.c pkg.a pkg.capIso).a_mul

theorem ordinaryGenAction_recaps (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) (z : (ordinarySimpBase hCont).cell 0)
    (g : Multiplicative ↥(capChangeGroup X)) (p : (ordinaryP hCont hCap pkg).gen z) :
    Recaps pkg.disk (pkg.capIso g.toAdd) p.val
      ((ordinaryGenAction hCont hCap pkg).act z g p).val :=
  ((coverDeck_spec hCap pkg).1 _ _ _).mp rfl

/-- Exact `Ordinary.Realization.recap` compatibility for `ordinaryOrbit` and `ordinaryGenAction`. -/
theorem ordinaryGenAction_recapped (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M) {n : ℕ} (c : (ordinarySimpBase hCont).cell n)
    (i : Fin (n + 1)) (g : Multiplicative ↥(capChangeGroup X))
    (p : (ordinaryP hCont hCap pkg).gen ((ordinarySimpBase hCont).toSemiBase.vertexAt c i)) :
    Recapped (Multiplicative.toAdd g)
      (ordinaryOrbit hCont hCap pkg c i p)
      (ordinaryOrbit hCont hCap pkg c i ((ordinaryGenAction hCont hCap pkg).act _ g p)) := by
  have hrec := ordinaryGenAction_recaps hCont hCap pkg _ g p
  have han : Recapped g.toAdd
      (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt p)
      (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt
        ((ordinaryGenAction hCont hCap pkg).act _ g p)) :=
    (pkg.triangle_recaps _ g.toAdd p _).mp hrec
  exact (recapped_cast (ordinaryVertexHamiltonian_eq hCont hCap c i) g.toAdd
    (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt p)
    (toANOrbit pkg.disk pkg.triangle pkg.triangleStmt
      ((ordinaryGenAction hCont hCap pkg).act _ g p))).mpr han

/-- Full proof of `HF08ActualGeneratorReadout` for any `D : B.Diagram` whose generator action is
`ordinaryGenAction`. -/
theorem ordinaryActualGeneratorReadout
    (hCont : Ordinary.Continuation M) (hCap : HF08CappedGeometry M)
    (pkg : ConnectedPeriodPackage M)
    (hfin : ∀ {n : ℕ} (c : (ordinarySimpBase hCont).cell n),
      FlowFinitenessStatement (ordinarySimplex hCont hCap c)
        (fun i p => (ordinaryP hCont hCap pkg).action _
          ((ordinaryOrbit hCont hCap pkg c i).symm p)))
    (D : (ordinaryParameter_of_finiteness hCont hCap pkg hfin).Diagram)
    (hgen : D.gen = ordinaryGenAction hCont hCap pkg) :
    HF08ActualGeneratorReadout (ordinaryParameter_of_finiteness hCont hCap pkg hfin)
      D pkg.x pkg.c pkg.a pkg.capIso := by
  refine ⟨⟨?_, ?_⟩, fun z => Equiv.refl _, ?_, ?_⟩
  · rw [hgen]; rfl
  · rw [hgen]; rfl
  · intro z p
    exact ⟨rfl, HEq.rfl, ordinaryGrading hCont hCap pkg z p, ordinaryAction hCont hCap pkg z p⟩
  · intro g z p
    rw [hgen]
    exact ordinaryGenAction_recaps hCont hCap pkg z g p

end GeneratorActionSection

/-! ## Section 4: Constant cells & autonomous point embeddings `pointSimpBase → B.S` -/

section ConstantCells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- The constant `JCell M n` taking value `J.val` everywhere on `Δⁿ`. -/
def constJCell (J : MC.CompatibleJ M) (n : ℕ) : JCell M n :=
  ⟨fun _ => J.val, by
    refine ⟨?_, ?_, ?_⟩
    · haveI := M.symp.manifold
      exact J.val.smooth.comp contMDiff_snd
    · intro _
      exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ => rfl⟩
    · intro _
      exact J.property⟩

private theorem regular_of_timeOne_eq {φ ψ : X → X} (h : φ = ψ)
    (hψ : ∀ x (e : ψ x = x) (v : TangentSpace 𝓘(ℝ, E) x),
      (e ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x v : TangentSpace 𝓘(ℝ, E) x) = v → v = 0) :
    ∀ x (e : φ x = x) (v : TangentSpace 𝓘(ℝ, E) x),
      (e ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v : TangentSpace 𝓘(ℝ, E) x) = v → v = 0 := by
  subst h
  exact hψ

/-- The constant `HCell M n` taking value `H` everywhere on `Δⁿ`, for any regular Hamiltonian `H`. -/
def constHCell (H : Hamiltonian M) (F : Flow H) (hreg : Regular F)
    (hFlow : FlowStatement M) (n : ℕ) : HCell M n :=
  ⟨fun _ => H, by
    refine ⟨?_, ?_, ?_⟩
    · exact H.smooth.comp contMDiff_snd
    · intro _
      exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ => rfl⟩
    · intro _ G
      exact regular_of_timeOne_eq ((hFlow H).2.1 G F 1 ⟨zero_le_one, le_rfl⟩) hreg⟩

/-- The constant `JHCell M n` taking value `(J.val, H)` everywhere on `Δⁿ`. -/
def constJHCell (J : MC.CompatibleJ M) (H : Hamiltonian M) (F : Flow H)
    (hreg : Regular F) (hFlow : FlowStatement M) (n : ℕ) : JHCell M n :=
  (constJCell J n, constHCell H F hreg hFlow n)

/-- The terminal (one-point) simplicial set `Δ⁰` with `cell n = PUnit`. -/
def pointSimpBase : FA.SimpBase.{0} where
  cell _ := PUnit
  map _ _ _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

theorem pointSimpBase_unique (n : ℕ) : Nonempty (Unique (pointSimpBase.cell n)) :=
  ⟨show Unique PUnit from inferInstance⟩

/-- The constant semisimplicial embedding `pointSimpBase → B.S` picking out `(J, H)` in every
dimension. -/
def constSemiMap (B : Ordinary.Parameter M) (J : MC.CompatibleJ M)
    (H : Hamiltonian M) (F : Flow H) (hreg : Regular F) (hFlow : FlowStatement M) :
    FA.SemiMap pointSimpBase.toSemiBase B.S.toSemiBase where
  app n _ := (B.cell n).symm (constJHCell J H F hreg hFlow n)
  comm := by
    intro n m _ f hf
    apply (B.cell n).injective
    rw [Equiv.apply_symm_apply]
    have hp := B.pull ((B.cell m).symm (constJHCell J H F hreg hFlow m)) f hf.monotone
    rw [Equiv.apply_symm_apply] at hp
    have h1 : (B.cell n (B.S.map ((B.cell m).symm (constJHCell J H F hreg hFlow m)) f hf.monotone)).1.val =
        (constJHCell J H F hreg hFlow n).1.val := (congrArg Prod.fst hp).symm.symm
    have h2 : (B.cell n (B.S.map ((B.cell m).symm (constJHCell J H F hreg hFlow m)) f hf.monotone)).2.val =
        (constJHCell J H F hreg hFlow n).2.val := (congrArg Prod.snd hp).symm.symm
    exact (Prod.ext (Subtype.ext h1) (Subtype.ext h2)).symm

/-- The 0-cell `constSemiMap.app 0 PUnit.unit` has Hamiltonian equal to `H`. -/
theorem constSemiMap_hamiltonian (B : Ordinary.Parameter M) (J : MC.CompatibleJ M)
    (H : Hamiltonian M) (F : Flow H) (hreg : Regular F) (hFlow : FlowStatement M) :
    B.H ((constSemiMap B J H F hreg hFlow).app 0 PUnit.unit) = H := by
  have hv := B.vertex ((constSemiMap B J H F hreg hFlow).app 0 PUnit.unit) (0 : Fin 1)
  have hface : B.S.toSemiBase.vertexAt ((constSemiMap B J H F hreg hFlow).app 0 PUnit.unit) (0 : Fin 1) =
      (constSemiMap B J H F hreg hFlow).app 0 PUnit.unit := by
    change B.S.toSemiBase.face _ (fun _ : Fin 1 => (0 : Fin 1)) _ = _
    have hid : (fun _ : Fin 1 => (0 : Fin 1)) = id := by
      funext i; fin_cases i; rfl
    simpa only [hid] using B.S.toSemiBase.face_id _
  rw [hface] at hv
  rw [hv]
  change ((B.cell 0 ((B.cell 0).symm (constJHCell J H F hreg hFlow 0))).2.val) (vertexPt 0) = H
  rw [Equiv.apply_symm_apply]
  rfl

/-- Every cell in the image of `constSemiMap` for an autonomous Hamiltonian `H` representing `f`
yields an autonomous Floer simplex `IsAutonomousSimplex J f`. -/
theorem constSemiMap_autonomous (B : Ordinary.Parameter M) (J : MC.CompatibleJ M)
    (f : X → ℝ) (H : Hamiltonian M) (hf : ∀ x t, H.value x t = f x)
    (F : Flow H) (hreg : Regular F) (hFlow : FlowStatement M)
    {n : ℕ} (s : pointSimpBase.cell n) :
    IsAutonomousSimplex J f (B.σ ((constSemiMap B J H F hreg hFlow).app n s)) := by
  have hact := B.actual ((constSemiMap B J H F hreg hFlow).app n s)
  constructor
  · intro z x t
    rw [hact.1 z]
    change ((B.cell n ((B.cell n).symm (constJHCell J H F hreg hFlow n))).2.val z.val).value x t = f x
    rw [Equiv.apply_symm_apply]
    exact hf x t
  · intro z
    rw [hact.2 z]
    change ((B.cell n ((B.cell n).symm (constJHCell J H F hreg hFlow n))).1.val z.val).ac = J.val.ac
    rw [Equiv.apply_symm_apply]
    rfl

/-- Every regular Hamiltonian `H` occurs as `B.H z` at a 0-cell `z : B.S.cell 0`. -/
theorem exists_vertex_of_regular (B : Ordinary.Parameter M) (J : MC.CompatibleJ M)
    (H : Hamiltonian M) (F : Flow H) (hreg : Regular F) (hFlow : FlowStatement M) :
    ∃ z : B.S.cell 0, B.H z = H :=
  ⟨(constSemiMap B J H F hreg hFlow).app 0 PUnit.unit,
    constSemiMap_hamiltonian B J H F hreg hFlow⟩

end ConstantCells

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end
