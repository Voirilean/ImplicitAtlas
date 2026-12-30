import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.SpecRegression.Statements

/-!
# Machine-Checked Universe Obstruction Propagation for `XT3_HF_CONNECTED_CALCULATION` & `XT3_HAMILTONIAN_FLOER`

This file rigorously checks in Lean 4 (with zero `sorry`, zero extra axioms, and **zero auxiliary hypotheses**)
whether `MorseRevisedBReadout.label_complete` propagates a `Small.{0} (AN.FloerObstruction 1)` obstruction
directly into:

1. `hf08ActualCalculation_implies_small_FloerObstruction`:
   For **any** 0-dimensional singleton closed symplectic manifold `(X, M)` (with `[Subsingleton X] [Nonempty X]`),
   **any** universal curve family `U`, **any** ordinary Floer diagram/atlas `(B, D, R, A, orient, charts)`,
   **any** `(J, f)`, and **any** `W : HF08ActualCalculation U B D R A orient charts x c a J f`
   — regardless of how `W.Z : FA.SimpBase.{0}`, `W.j`, `W.v`, `W.ambient`, `W.revised`, `W.readout` are
   existentially chosen — `Small.{0} (AN.FloerObstruction 1)` holds unconditionally.
   Key point: every `W : HF08ActualCalculation` contains a 0-cell `W.v : W.Z.cell 0` in the simplicial set
   `W.Z : FA.SimpBase.{0}`, which canonically yields the degenerate 1-simplex
   `σ₁ := W.Z.map (fun _ : Fin 2 => (0 : Fin 1)) monotone_const W.v : W.Z.cell 1` with both endpoints equal
   to `W.v`. Hence `W.Z` cannot avoid the 1-simplex constant Morse trajectory obstruction by choosing a
   different `SimpBase.{0}` or witness.

2. `hf08ConnectedArnoldWitness_implies_small_FloerObstruction`:
   `Nonempty (HF08ConnectedArnoldWitness M H) → Small.{0} (AN.FloerObstruction 1)` on any 0-dim singleton
   closed symplectic manifold (zero auxiliary hypotheses).

3. `connectedCalculationAll_implies_small_FloerObstruction`:
   `HamiltonianFloerSplit.ConnectedCalculationAll → Small.{0} (AN.FloerObstruction 1)`
   (zero auxiliary hypotheses: does NOT assume `CappedGeometryAll`, `SmallMorseAtlasAll`, or any `U'`).

4. `hamiltonianFloer_implies_small_FloerObstruction`:
   `HamiltonianFloer → Small.{0} (AN.FloerObstruction 1)`
   (zero auxiliary hypotheses).

Note: `Small.{0} (AN.FloerObstruction 1)` is NOT `False` inside Lean 4's base type theory; rather, in the
standard Grothendieck-universe model (`Type 0 = V_κ`, `Type 1 = V_λ`), `AN.FloerObstruction 1 : Type 1`
contains a copy of every `Type 0` real finite-dimensional vector space (in fact `Type 0` injects into
`AN.FloerObstruction 1` via trivial / 0-dimensional or arbitrary `Type 0` indexing — see also
`FloerObstruction` definition), so `Small.{0} (AN.FloerObstruction 1)` fails in `V_κ` and is unprovable
in Lean 4 without universe-collapsing axioms.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ConnectedCalculationUniverseCheck

abbrev E0 : Type := Fin 0 → ℝ
abbrev X0 : Type := PUnit

/-! ## Part 1: 0-dimensional closed connected symplectic manifold `M0` on `PUnit` -/

def pointChart : PartialHomeomorph X0 E0 where
  toFun _ := 0
  invFun _ := PUnit.unit
  source := Set.univ
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

instance : ChartedSpace E0 X0 where
  atlas := {pointChart}
  chartAt _ := pointChart
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

instance {Y : Type} [TopologicalSpace Y] [ChartedSpace E0 Y] (y : Y) :
    Subsingleton (TangentSpace 𝓘(ℝ, E0) y) :=
  inferInstanceAs (Subsingleton E0)

instance {Y : Type} [TopologicalSpace Y] [ChartedSpace E0 Y] [Subsingleton Y] :
    Subsingleton (TangentBundle 𝓘(ℝ, E0) Y) :=
  ⟨fun a b => by
    rcases a with ⟨x, u⟩
    rcases b with ⟨y, v⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    exact congrArg (fun w : TangentSpace 𝓘(ℝ, E0) x => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E0) Y))
      (Subsingleton.elim u v)⟩

instance : IsManifold 𝓘(ℝ, E0) ∞ X0 := by
  refine isManifold_of_contDiffOn (I := 𝓘(ℝ, E0)) (n := ∞) (M := X0) fun e e' he he' => ?_
  have h1 : e = pointChart := he
  have h2 : e' = pointChart := he'
  subst h1 h2
  exact (contDiffOn_const (c := (0 : E0))).congr fun x _ => Subsingleton.elim _ (0 : E0)

def symp0 : AN.SymplecticStructure 𝓘(ℝ, E0) X0 where
  manifold := inferInstance
  finite := inferInstance
  omega _ := 0
  skew _ _ _ := by simp only [LinearMap.zero_apply, neg_zero]
  nondegenerate _ _ _ := Subsingleton.elim _ _
  smooth _ _ _ := by
    simpa only [AN.chartTwoForm] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E0 => (0 : ℝ)) _)
  closed _ _ _ _ _ _ := by
    simp [AN.extDeriv, AN.chartTwoForm]

def M0 : GW.ClosedSymplectic E0 X0 where
  compact := inferInstance
  hausdorff := inferInstance
  symp := symp0

def H_zero : Hamiltonian M0 where
  value _ _ := 0
  smooth := contMDiff_const

def F_zero : Flow H_zero where
  evolution _ x := x
  initial _ := rfl
  smooth := contMDiffOn_snd
  solves _ _ _ := ⟨mdifferentiableAt_const, Subsingleton.elim _ _⟩
  slice _ _ := contMDiff_id

theorem regular_F_zero : Regular F_zero :=
  fun _ _ v _ => Subsingleton.elim v 0

/-! ## Part 2: 1-simplex stable Morse path and empty thickening index on any singleton `X` -/

theorem contDiff_flowWave : ContDiff ℝ ⊤ flowWave := by
  have hf : flowWave = fun t => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t)) := by
    funext t
    simp only [flowWave, wave]
    rw [show Real.pi * (Real.pi * t) = Real.pi ^ 2 * t by ring]
  rw [hf]
  exact contDiff_const.mul (Real.contDiff_arctan.comp
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

def oneMorsePath : AN.FloerMorsePath 1 1 where
  positive := zero_lt_one
  vertex i := if i.val = 0 then 0 else Fin.last 1
  first := rfl
  last := rfl
  ordered i j hij := by
    change i.val ≤ j.val at hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega
  line _ s := ⟨fun _ => flowWave s, by
    refine ⟨fun i j _ => by simp only [Subsingleton.elim i j, le_refl], fun _ => ?_⟩
    have hw := ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.2.1 s
    exact ⟨hw.1.le, hw.2.le⟩⟩
  smooth _ := contDiff_pi.mpr fun _ => contDiff_flowWave
  flow _ s _ := by
    simpa only [AN.FloerSimplex.velocity] using
      ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.1 s
  leftLimit i := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hv : (AN.FloerSimplex.vertex (0 : Fin 2)).val 0 = 0 := by
      simp [AN.FloerSimplex.vertex]
    change Tendsto flowWave atBot (𝓝 ((AN.FloerSimplex.vertex (0 : Fin 2)).val 0))
    rw [hv]
    exact ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.1.1
  rightLimit i := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hv : (AN.FloerSimplex.vertex (Fin.last 1)).val 0 = 1 := by
      simp [AN.FloerSimplex.vertex]
    change Tendsto flowWave atTop (𝓝 ((AN.FloerSimplex.vertex (Fin.last 1)).val 0))
    rw [hv]
    exact ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.1.2

section SingletonTarget

variable {X : Type} [TopologicalSpace X] [ChartedSpace E0 X] [Subsingleton X]

theorem singleton_orbit_subsingleton {M : GW.ClosedSymplectic E0 X} {H : X → AN.FloerTime → ℝ} :
    Subsingleton (AN.FloerCappedOrbit M.symp H) := by
  refine ⟨fun a b => ?_⟩
  cases a with | mk la sa oa ca =>
  cases b with | mk lb sb ob cb =>
  have hl : la = lb := funext fun _ => Subsingleton.elim _ _
  subst hl
  congr
  obtain ⟨da, rfl⟩ := Quotient.exists_rep ca
  obtain ⟨db, rfl⟩ := Quotient.exists_rep cb
  congr
  cases da; cases db
  congr
  ext _
  exact Subsingleton.elim _ _

theorem singleton_orbit_heq {M : GW.ClosedSymplectic E0 X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v w : Fin (n + 1)} (h : v = w) (a : σ.Orbit v) (b : σ.Orbit w) : HEq a b := by
  subst h
  exact heq_of_eq (singleton_orbit_subsingleton.elim a b)

def emptyCornerSubmanifold (m : ℕ) : AN.FloerCornerSubmanifold 𝓘(ℝ, E0) X m where
  carrier := ∅
  isCompact := isCompact_empty
  tangent _ := ⊥
  localModel _ h := h.elim

def emptyThickeningCore (m : ℕ) : AN.FloerThickeningCore 𝓘(ℝ, E0) X m where
  D := emptyCornerSubmanifold m
  r := 1
  one_le_r := le_rfl

def zeroPerturbation [Nonempty X] (M : GW.ClosedSymplectic E0 X)
    {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
    {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
    {IB : ModelWithCorners ℝ EB HB} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HB B] [ChartedSpace HC C]
    (Uc : AN.FloerUniversalCurve 1 B C IB IC) (V : AN.FloerObstruction 1) :
    AN.FloerVerticalPerturbation Uc V 𝓘(ℝ, E0) X where
  manifold := M.symp.manifold
  value := 0
  equivariant _ _ _ _ _ := by ext _; exact Subsingleton.elim _ _
  smooth _ := by
    letI := Uc.geometry.total
    letI := M.symp.manifold
    let x0 : X := Classical.arbitrary X
    refine ⟨fun _ => (⟨x0, 0⟩ : TangentBundle 𝓘(ℝ, E0) X), contMDiffOn_const, ?_⟩
    intro c hc x v
    exact Subsingleton.elim _ _
  zero_near_special := ⟨Set.univ, isOpen_univ, subset_univ _, fun _ _ _ _ _ => rfl⟩

private lemma labels_cast {Z : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} Z.toSemiBase} {α : Type}
    (labels : ∀ w, P.gen w ≃ α) {w₁ w₂ : Z.toSemiBase.cell 0} (h : w₁ = w₂) (p : P.gen w₁) :
    labels w₂ (cast (congrArg P.gen h) p) = labels w₁ p := by
  subst h; rfl

/-! ## Part 3: Unconditional propagation from ANY `HF08ActualCalculation` on a singleton manifold -/

theorem hf08ActualCalculation_implies_small_FloerObstruction
    [Nonempty X] {M : GW.ClosedSymplectic E0 X}
    {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
    {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
    {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
    {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
    {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
    {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
    {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
    [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
    {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
    {B : Ordinary.Parameter M} {D : B.Diagram} {R : Ordinary.Realization B D}
    {A : FA.EquivariantCornerAtlas D}
    {orient : FA.CornerAtlas.EquivariantCoherentOrientation D A}
    {charts : ∀ t s, Ordinary.Charts U R A t s}
    {x : X} {c : sphereGroup B.disk x →+ ℤ} {a : sphereGroup B.disk x →+ ℝ}
    {J : MC.CompatibleJ M} {f : X → ℝ}
    (W : HF08ActualCalculation U B D R A orient charts x c a J f) :
    Small.{0} (AN.FloerObstruction 1) := by
  -- 1. Any simplicial set `W.Z : SimpBase.{0}` with a 0-cell `W.v` canonically has a
  -- degenerate 1-simplex `σ₁` whose initial and terminal vertices both equal `W.v`.
  letI : Fintype W.criticalType := W.criticalFinite
  let σ₁ : W.Z.cell 1 := W.Z.map W.v (fun _ : Fin 2 => (0 : Fin 1)) monotone_const
  have hvert : W.Z.toSemiBase.vertex σ₁ = W.v := by
    change W.Z.map (W.Z.map W.v (fun _ : Fin 2 => (0 : Fin 1)) monotone_const)
      (fun _ : Fin 1 => (0 : Fin 2)) (FA.strictMono_fin_one _).monotone = W.v
    rw [W.Z.map_comp]
    have hcomp : ((fun _ : Fin 2 => (0 : Fin 1)) ∘ (fun _ : Fin 1 => (0 : Fin 2))) = id :=
      funext fun i => (Fin.eq_zero i).symm
    convert W.Z.map_id W.v using 2
  have hlast : W.Z.toSemiBase.lastVertex σ₁ = W.v := by
    change W.Z.map (W.Z.map W.v (fun _ : Fin 2 => (0 : Fin 1)) monotone_const)
      (fun _ : Fin 1 => Fin.last 1) (FA.strictMono_fin_one _).monotone = W.v
    rw [W.Z.map_comp]
    have hcomp : ((fun _ : Fin 2 => (0 : Fin 1)) ∘ (fun _ : Fin 1 => Fin.last 1)) = id :=
      funext fun i => (Fin.eq_zero i).symm
    convert W.Z.map_id W.v using 2
  -- 2. Construct a constant capped periodic orbit at `W.j.app 0 W.v` and pull it back to a
  -- generator `p₀` at `W.v`.
  let l₀ : NullLoop M x :=
    { loop := fun _ => x
      smooth := contMDiff_const
      bounds := ⟨constantCap x⟩
      component := Joined.refl x }
  let p₀_orb : P_H B.disk (B.H (W.j.app 0 W.v)) x :=
    ⟨⟨l₀, capClass B.disk (constantCap x)⟩, fun _ => ⟨mdifferentiableAt_const, Subsingleton.elim _ _⟩⟩
  let P_pb := FA.Generators.pullback W.j.toHom B.P
  let p₀ : P_pb.gen W.v := (W.generator (W.j.app 0 W.v)).symm p₀_orb
  -- 3. Form the 1-simplex flow triple `t = (σ₁, p₀, p₀)` (allowed since `1 > 0`).
  let t : FA.FlowTriple P_pb :=
    ⟨1, σ₁, cast (congrArg P_pb.gen hvert.symm) p₀, cast (congrArg P_pb.gen hlast.symm) p₀,
      Or.inl zero_lt_one⟩
  -- 4. By `W.actual_labels t` and injectivity of `W.capIso`, both endpoints carry the same cap label.
  have hCapEq :
      ((W.readout.vertexLabels t).label 0 (W.readout.minus t)).2 =
      ((W.readout.vertexLabels t).label (Fin.last 1) (W.readout.plus t)).2 := by
    apply W.capIso.injective
    have h1 := (W.actual_labels t).2.1
    have h2 := (W.actual_labels t).2.2.2
    rw [h1, h2]
    have hp : W.morse.labels (W.Z.toSemiBase.vertex t.σ) t.p = W.morse.labels W.v p₀ :=
      labels_cast W.morse.labels hvert.symm p₀
    have hq : W.morse.labels (W.Z.toSemiBase.lastVertex t.σ) t.q = W.morse.labels W.v p₀ :=
      labels_cast W.morse.labels hlast.symm p₀
    rw [hp, hq]
  -- 5. Construct a stable constant 1-simplex Morse trajectory over `oneMorsePath`.
  have hCritDesc : x ∈ MC.criticalLocus E0 (morseDescentPotential f) := by
    change fderiv ℝ _ _ = 0
    ext v
    exact (Subsingleton.elim v 0).symm ▸ map_zero _
  let pM : X × capChangeGroup X :=
    (((W.readout.vertexLabels t).label 0 (W.readout.minus t)).1.val,
     ((W.readout.vertexLabels t).label 0 (W.readout.minus t)).2)
  let qM : X × capChangeGroup X :=
    (((W.readout.vertexLabels t).label (Fin.last 1) (W.readout.plus t)).1.val,
     ((W.readout.vertexLabels t).label (Fin.last 1) (W.readout.plus t)).2)
  let mTraj : MC.MorseTrajectory J (morseDescentPotential f) 1 (capChangeGroup X) :=
    { k := 1
      positive := zero_lt_one
      line := oneMorsePath
      u := fun _ _ => x
      crit := fun _ => x
      critLocus := fun _ => hCritDesc
      flow := fun _ _ => ⟨mdifferentiableAt_const, Subsingleton.elim _ _⟩
      ends := fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩
      labelFrom := pM.2
      labelTo := qM.2
      label_agree := hCapEq }
  have hmStable : MC.Stable mTraj := by
    have hsub : mTraj.automorphisms ⊆ {0} := by
      intro a ha
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have h0 := (ha 0 0).1
      have hw : flowWave 0 = flowWave (0 + a 0) :=
        congrFun (congrArg Subtype.val h0) 0
      have hinj : (0 : ℝ) = 0 + a 0 :=
        ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.2.2.injective hw
      simpa only [zero_add] using hinj.symm
    exact (Set.finite_singleton 0).subset hsub
  have hmSrc : mTraj.source = pM := Prod.ext (Subsingleton.elim _ _) rfl
  have hmTgt : mTraj.target = qM := Prod.ext (Subsingleton.elim _ _) rfl
  let xM : MC.MorseSpace J (morseDescentPotential f) 1 (capChangeGroup X) pM qM :=
    Quotient.mk _ ⟨mTraj, hmStable, hmSrc, hmTgt⟩
  -- 6. Via `W.readout.morse_homeo t`, `W.ambient.X.obj t` is nonempty, hence `W.ambient.X.Supp t` holds.
  letI : TopologicalSpace (FloerModuli (W.readout.simplex t) (W.readout.minus t) (W.readout.plus t)) :=
    gromovTopology (W.readout.package t ∅).data.md.old.graph
  obtain ⟨eM, _⟩ := W.readout.morse_homeo t (W.readout.autonomous t) (W.readout.rotation_actual t)
  let yBase : ↥(W.ambient.X.obj t) := (W.readout.base t).symm (eM.symm xM).val
  have hSupp : W.ambient.X.Supp t := by
    apply FA.FModule.Supp.nonzero
    intro hInit
    obtain ⟨hInit⟩ := hInit
    let fFalse : W.ambient.X.obj t ⟶ TopCat.of Bool := ContinuousMap.const _ false
    let fTrue : W.ambient.X.obj t ⟶ TopCat.of Bool := ContinuousMap.const _ true
    have heq : fFalse = fTrue := hInit.hom_ext fFalse fTrue
    exact Bool.false_ne_true (congrArg (fun f => f yBase) heq)
  -- 7. Apply `W.readout.label_complete` at the top stratum `s` to inject `AN.FloerObstruction 1`
  -- into the `Type 0` index set `FA.cornerIndex ...`.
  let s : W.ambient.X.Strata t := FA.FModule.Strata.top W.ambient.X t hSupp
  let st : AN.FloerStratum t.n (W.readout.simplex t).Orbit := W.readout.stratum t s
  let b0 : Fin st.blocks := ⟨0, st.blocks_pos⟩
  let mkIdx : AN.FloerObstruction 1 →
      FloerThickeningIndex U (W.readout.simplex t) (W.readout.minus t) (W.readout.plus t) :=
    fun V =>
      { stratum := st
        block := b0
        datum :=
          { core := emptyThickeningCore (st.blockDim b0)
            obstruction := V
            lam := zeroPerturbation M (U 1 le_rfl) V }
        starts := singleton_orbit_heq (by rw [st.cut_first, st.vertex_first]) _ _
        ends := singleton_orbit_heq (by rw [st.cut_last, st.vertex_last]) _ _ }
  have hAdm : ∀ V : AN.FloerObstruction 1, RevisedAdmissibleFor {mkIdx V} st := by
    intro V α k p γ hfit
    have hα : α.val = mkIdx V := Finset.mem_singleton.mp α.property
    rw [hα]
    exact hfit
  have hInj : Function.Injective mkIdx := by
    intro V₁ V₂ h
    cases h
    rfl
  have hMem : ∀ V : AN.FloerObstruction 1,
      ∃ i : FA.cornerIndex W.ambient.toFlowCategoryDiagram W.revised.index t s,
        W.readout.label t s i = mkIdx V :=
    fun V => W.readout.label_complete t s (mkIdx V) (hAdm V)
  let g : AN.FloerObstruction 1 →
      FA.cornerIndex W.ambient.toFlowCategoryDiagram W.revised.index t s :=
    fun V => Classical.choose (hMem V)
  have hg_inj : Function.Injective g := by
    intro V₁ V₂ h
    apply hInj
    have h1 : W.readout.label t s (g V₁) = mkIdx V₁ := Classical.choose_spec (hMem V₁)
    have h2 : W.readout.label t s (g V₂) = mkIdx V₂ := Classical.choose_spec (hMem V₂)
    rw [← h1, ← h2, h]
  exact small_of_injective hg_inj

theorem hf08ConnectedArnoldWitness_implies_small_FloerObstruction
    [Nonempty X] [ConnectedSpace X] {M : GW.ClosedSymplectic E0 X} {H : Hamiltonian M}
    (hW : Nonempty (HF08ConnectedArnoldWitness M H)) :
    Small.{0} (AN.FloerObstruction 1) := by
  obtain ⟨K⟩ := hW
  letI := K.topB; letI := K.topC; letI := K.normB; letI := K.realB; letI := K.topHB
  letI := K.normC; letI := K.realC; letI := K.topHC; letI := K.chartB; letI := K.chartC
  obtain ⟨δ, hδ, hε⟩ := K.calculation K.oriented K.cperiod K.aperiod K.gradient K.smale
  obtain ⟨W, _, _, _⟩ := hε (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
  exact hf08ActualCalculation_implies_small_FloerObstruction W

end SingletonTarget

/-! ## Part 4: Unconditional consequences for `ConnectedCalculationAll` and `HamiltonianFloer` -/

theorem connectedCalculationAll_implies_small_FloerObstruction
    (hConn : HamiltonianFloerSplit.ConnectedCalculationAll) :
    Small.{0} (AN.FloerObstruction 1) := by
  obtain ⟨K, _⟩ := hConn E0 X0 M0 H_zero F_zero regular_F_zero
  exact hf08ConnectedArnoldWitness_implies_small_FloerObstruction ⟨K⟩

theorem hamiltonianFloer_implies_small_FloerObstruction
    (hHF : HamiltonianFloer) :
    Small.{0} (AN.FloerObstruction 1) := by
  have hClosed := hHF E0 X0 M0
  obtain ⟨K, hComp⟩ := (hClosed.2.2.2.2.2.2.2.2.2 H_zero F_zero regular_F_zero).1
  let i0 : K.I := (K.decomposition PUnit.unit).1
  let x0 : K.piece i0 := (K.decomposition PUnit.unit).2
  letI : ∀ i, TopologicalSpace (K.piece i) := K.topPiece
  letI : ChartedSpace E0 (K.piece i0) := K.chartPiece i0
  letI : ConnectedSpace (K.piece i0) := K.connectedPiece i0
  haveI : Nonempty (K.piece i0) := ⟨x0⟩
  haveI : Subsingleton (K.piece i0) := ⟨fun a b => by
    have hEq : K.decomposition.symm ⟨i0, a⟩ = K.decomposition.symm ⟨i0, b⟩ := Subsingleton.elim _ _
    have hSig : (⟨i0, a⟩ : Σ i, K.piece i) = ⟨i0, b⟩ := K.decomposition.symm.injective hEq
    exact eq_of_heq (Sigma.mk.inj_iff.mp hSig).2⟩
  obtain ⟨_, _, _, _, W, _⟩ := hComp i0
  exact hf08ConnectedArnoldWitness_implies_small_FloerObstruction ⟨W⟩

end ConnectedCalculationUniverseCheck
end

#check @ConnectedCalculationUniverseCheck.hf08ActualCalculation_implies_small_FloerObstruction
#check @ConnectedCalculationUniverseCheck.hf08ConnectedArnoldWitness_implies_small_FloerObstruction
#check @ConnectedCalculationUniverseCheck.connectedCalculationAll_implies_small_FloerObstruction
#check @ConnectedCalculationUniverseCheck.hamiltonianFloer_implies_small_FloerObstruction

#print axioms ConnectedCalculationUniverseCheck.hf08ActualCalculation_implies_small_FloerObstruction
#print axioms ConnectedCalculationUniverseCheck.hf08ConnectedArnoldWitness_implies_small_FloerObstruction
#print axioms ConnectedCalculationUniverseCheck.connectedCalculationAll_implies_small_FloerObstruction
#print axioms ConnectedCalculationUniverseCheck.hamiltonianFloer_implies_small_FloerObstruction
