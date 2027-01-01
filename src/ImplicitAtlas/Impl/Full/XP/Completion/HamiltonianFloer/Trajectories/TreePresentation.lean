import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence
import ImplicitAtlas.Impl.Full.DM.RigidifiedNeighborhood.Basic

/-!
# Marked-curve presentation and rigidification of `AN.FloerCylinderTree`

Proves `TreePresentationAll`: every `T : AN.FloerCylinderTree k` admits a genuine
`FloerCurvePresentation T` (Pardon Def. 10.2.2(i), Def. 9.1.1, Appendix B.1) and a rigid
auxiliary marking `L : FloerAuxMarks T r` with `0 < r` and `L.Rigid`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.TreePresentation

section SphereHelpers

theorem connectedSpace_riemannSphere : ConnectedSpace AN.RiemannSphere := by
  have hconn : IsConnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image OnePoint.some OnePoint.continuous_coe.continuousOn
  have hdense : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) :=
    OnePoint.denseRange_coe
  exact connectedSpace_iff_univ.mpr (hdense.closure_eq ▸ hconn.closure)

theorem infinite_riemannSphere : Infinite AN.RiemannSphere :=
  Infinite.of_injective OnePoint.some OnePoint.coe_injective

end SphereHelpers

section PreimageManifold

/-- A chart on `Fin nB × AN.RiemannSphere` obtained by restricting a sphere chart to branch `c`. -/
def branchChart {nB : ℕ} (c : Fin nB) (e : PartialHomeomorph AN.RiemannSphere ℂ) :
    PartialHomeomorph (Fin nB × AN.RiemannSphere) ℂ where
  toFun p := e p.2
  invFun z := (c, e.symm z)
  source := ({c} : Set (Fin nB)) ×ˢ e.source
  target := e.target
  map_source' := fun _ hp => e.map_source hp.2
  map_target' := fun _ hz => ⟨rfl, e.map_target hz⟩
  left_inv' := fun _ hp => Prod.ext hp.1.symm (e.left_inv hp.2)
  right_inv' := fun _ hz => e.right_inv hz
  open_source := (isOpen_discrete _).prod e.open_source
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn_toFun.comp continuousOn_snd (fun _ hp => hp.2)
  continuousOn_invFun := continuousOn_const.prod e.continuousOn_invFun

/-- The holomorphic charted-space structure on `Fin nB × AN.RiemannSphere`. -/
def preimageChartedSpace (nB : ℕ) : ChartedSpace ℂ (Fin nB × AN.RiemannSphere) where
  atlas := {f | ∃ (c : Fin nB) (e : PartialHomeomorph AN.RiemannSphere ℂ),
    e ∈ atlas ℂ AN.RiemannSphere ∧ f = branchChart c e}
  chartAt p := branchChart p.1 (chartAt ℂ p.2)
  mem_chart_source p := ⟨rfl, mem_chart_source ℂ p.2⟩
  chart_mem_atlas p := ⟨p.1, chartAt ℂ p.2, chart_mem_atlas ℂ p.2, rfl⟩

theorem preimage_isManifold (nB : ℕ) :
    letI := preimageChartedSpace nB
    IsManifold 𝓘(ℂ, ℂ) ω (Fin nB × AN.RiemannSphere) := by
  letI := preimageChartedSpace nB
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c₁, e₁, he₁, rfl⟩ ⟨c₂, e₂, he₂, rfl⟩
  by_cases hc : c₁ = c₂
  · subst hc
    have htr : (e₁.symm ≫ₕ e₂) ∈ contDiffGroupoid ω 𝓘(ℂ, ℂ) :=
      HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ℂ)) he₁ he₂
    have hcd : ContDiffOn ℂ ω (𝓘(ℂ, ℂ) ∘ (e₁.symm ≫ₕ e₂) ∘ 𝓘(ℂ, ℂ).symm)
        (𝓘(ℂ, ℂ).symm ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ Set.range 𝓘(ℂ, ℂ)) := htr.1
    have hsrc : ((branchChart c₁ e₁).symm ≫ₕ (branchChart c₁ e₂)).source = (e₁.symm ≫ₕ e₂).source := by
      ext z
      simp only [PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
        Set.mem_inter_iff, Set.mem_preimage, branchChart]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, rfl, h2⟩⟩
    rw [hsrc]
    refine hcd.congr fun _ _ => rfl
  · have hemp : ((branchChart c₁ e₁).symm ≫ₕ (branchChart c₂ e₂)).source = ∅ := by
      ext z
      simp only [PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h2
      exact hc h2.1
    rw [hemp]
    simp only [Set.preimage_empty, Set.empty_inter]
    intro _ h
    exact False.elim h

theorem branch_incl_holomorphic (nB : ℕ) (c : Fin nB) :
    letI := preimageChartedSpace nB
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : AN.RiemannSphere => (c, x)) := by
  letI := preimageChartedSpace nB
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_const.prod_mk continuous_id).continuousAt, ?_⟩
  have hmem : (extChartAt 𝓘(ℂ, ℂ) x) x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have hopen : IsOpen (chartAt ℂ x).target := (chartAt ℂ x).open_target
  have heq : Set.EqOn
      (extChartAt 𝓘(ℂ, ℂ) (c, x) ∘ (fun y : AN.RiemannSphere => (c, y)) ∘ (extChartAt 𝓘(ℂ, ℂ) x).symm)
      id (chartAt ℂ x).target := by
    intro z hz
    show (branchChart c (chartAt ℂ x)) (c, (chartAt ℂ x).symm z) = z
    exact (chartAt ℂ x).right_inv hz
  exact (contDiffAt_id.contDiffWithinAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) heq) (heq hmem)

theorem branch_proj_holomorphic (nB : ℕ) (c : Fin nB) :
    letI := preimageChartedSpace nB
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun p : Fin nB × AN.RiemannSphere => p.2) {p | p.1 = c} := by
  letI := preimageChartedSpace nB
  intro p _
  rw [contMDiffWithinAt_iff]
  refine ⟨continuous_snd.continuousWithinAt, ?_⟩
  have hmem : (extChartAt 𝓘(ℂ, ℂ) p) p ∈ (chartAt ℂ p.2).target :=
    (chartAt ℂ p.2).map_source (mem_chart_source ℂ p.2)
  have hopen : IsOpen (chartAt ℂ p.2).target := (chartAt ℂ p.2).open_target
  have heq : Set.EqOn
      (extChartAt 𝓘(ℂ, ℂ) p.2 ∘ Prod.snd ∘ (extChartAt 𝓘(ℂ, ℂ) p).symm)
      id (chartAt ℂ p.2).target := by
    intro z hz
    show (chartAt ℂ p.2) ((branchChart p.1 (chartAt ℂ p.2)).symm z).2 = z
    exact (chartAt ℂ p.2).right_inv hz
  exact (contDiffAt_id.contDiffWithinAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) heq) (heq hmem)

end PreimageManifold

section CylinderTreeGlue

variable {k : ℕ} (T : AN.FloerCylinderTree k)

theorem posPoint_ne_bubbleNode (i : Fin k) (n : Fin T.nBubble) (s : Fin 2) :
    T.posPoint i ≠ T.bubbleNode n s := (T.ends_ne_bubbleNode i n s).2

theorem negPoint_ne_bubbleNode (i : Fin k) (n : Fin T.nBubble) (s : Fin 2) :
    T.negPoint i ≠ T.bubbleNode n s := (T.ends_ne_bubbleNode i n s).1

theorem posPoint_ne_negPoint (i j : Fin k) : T.posPoint i ≠ T.negPoint j := by
  intro h
  have h1 : T.main i = T.main j := congrArg Prod.fst h
  have hij : i = j := T.main_injective h1
  subst hij
  exact (T.negEnd_ne_posEnd i).symm (congrArg Prod.snd h)

theorem posPoint_injective : Function.Injective T.posPoint := fun _ _ h =>
  T.main_injective (congrArg Prod.fst h)

theorem negPoint_injective : Function.Injective T.negPoint := fun _ _ h =>
  T.main_injective (congrArg Prod.fst h)

theorem bubbleNode_eq_iff {n₁ n₂ : Fin T.nBubble} {s₁ s₂ : Fin 2}
    (h : T.bubbleNode n₁ s₁ = T.bubbleNode n₂ s₂) : n₁ = n₂ ∧ s₁ = s₂ :=
  Prod.mk.inj (T.bubbleNode_injective (a₁ := (n₁, s₁)) (a₂ := (n₂, s₂)) h)

theorem glueRel_ne {p q : T.Preimage} (h : T.GlueRel p q) : p ≠ q := by
  rcases h with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · intro heq
    have hs : (0 : Fin 2) = 1 := (bubbleNode_eq_iff T heq).2
    exact absurd hs (by decide)
  · exact posPoint_ne_negPoint T i ⟨i.val + 1, hi⟩

theorem glueRel_left_unique {a b c : T.Preimage} (hab : T.GlueRel a b) (hac : T.GlueRel a c) :
    b = c := by
  rcases hab with ⟨n₁, rfl, rfl⟩ | ⟨i₁, hi₁, rfl, rfl⟩
  · rcases hac with ⟨n₂, hn, rfl⟩ | ⟨i₂, _, hp, rfl⟩
    · rw [(bubbleNode_eq_iff T hn).1]
    · exact absurd hp.symm (posPoint_ne_bubbleNode T i₂ n₁ 0)
  · rcases hac with ⟨n₂, hn, rfl⟩ | ⟨i₂, _, hp, rfl⟩
    · exact absurd hn (posPoint_ne_bubbleNode T i₁ n₂ 0)
    · have hi : i₁ = i₂ := posPoint_injective T hp
      subst hi
      rfl

theorem glueRel_right_unique {a b c : T.Preimage} (hac : T.GlueRel a c) (hbc : T.GlueRel b c) :
    a = b := by
  rcases hac with ⟨n₁, rfl, rfl⟩ | ⟨i₁, hi₁, rfl, rfl⟩
  · rcases hbc with ⟨n₂, rfl, hn⟩ | ⟨i₂, _, rfl, hneg⟩
    · rw [(bubbleNode_eq_iff T hn).1]
    · exact absurd hneg.symm (negPoint_ne_bubbleNode T _ n₁ 1)
  · rcases hbc with ⟨n₂, rfl, hn⟩ | ⟨i₂, _, rfl, hneg⟩
    · exact absurd hn (negPoint_ne_bubbleNode T _ n₂ 1)
    · have hval : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val (negPoint_injective T hneg)
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hi
      rfl

theorem glueRel_no_chain {a b c : T.Preimage} (hab : T.GlueRel a b) (hbc : T.GlueRel b c) : False := by
  rcases hab with ⟨n₁, rfl, rfl⟩ | ⟨i₁, hi₁, rfl, rfl⟩
  · rcases hbc with ⟨n₂, hn, rfl⟩ | ⟨i₂, _, hp, rfl⟩
    · exact absurd (bubbleNode_eq_iff T hn).2 (by decide)
    · exact posPoint_ne_bubbleNode T i₂ n₁ 1 hp.symm
  · rcases hbc with ⟨n₂, hn, rfl⟩ | ⟨i₂, _, hp, rfl⟩
    · exact negPoint_ne_bubbleNode T _ n₂ 0 hn
    · exact posPoint_ne_negPoint T i₂ _ hp.symm

/-- Explicit equivalence relation generated by `T.GlueRel`: every equivalence class has size 1 or 2. -/
def GluePair (p q : T.Preimage) : Prop :=
  p = q ∨ T.GlueRel p q ∨ T.GlueRel q p

theorem gluePair_equivalence : Equivalence (GluePair T) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · rintro _ _ (rfl | h | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro _ _ _ (rfl | hxy | hyx) hyz
    · exact hyz
    · rcases hyz with rfl | hyz | hzy
      · exact Or.inr (Or.inl hxy)
      · exact (glueRel_no_chain T hxy hyz).elim
      · exact Or.inl (glueRel_right_unique T hxy hzy)
    · rcases hyz with rfl | hyz | hzy
      · exact Or.inr (Or.inr hyx)
      · exact Or.inl (glueRel_left_unique T hyx hyz)
      · exact (glueRel_no_chain T hzy hyx).elim

theorem glueSetoid_iff (p q : T.Preimage) : T.glueSetoid.r p q ↔ GluePair T p q := by
  constructor
  · intro h
    induction h with
    | rel _ _ hab => exact Or.inr (Or.inl hab)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact (gluePair_equivalence T).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (gluePair_equivalence T).trans ih₁ ih₂
  · rintro (rfl | h | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)

theorem curveMk_eq_iff (p q : T.Preimage) : T.curveMk p = T.curveMk q ↔ GluePair T p q :=
  (Quotient.eq (r := T.glueSetoid)).trans (glueSetoid_iff T p q)

theorem fibre_le_two (a b c : T.Preimage) (hab : T.curveMk a = T.curveMk b)
    (hac : T.curveMk a = T.curveMk c) : a = b ∨ a = c ∨ b = c := by
  rw [curveMk_eq_iff] at hab hac
  rcases hab with rfl | hab | hba
  · exact Or.inl rfl
  · rcases hac with rfl | hac | hca
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (glueRel_left_unique T hab hac))
    · exact (glueRel_no_chain T hca hab).elim
  · rcases hac with rfl | hac | hca
    · exact Or.inr (Or.inl rfl)
    · exact (glueRel_no_chain T hba hac).elim
    · exact Or.inr (Or.inr (glueRel_right_unique T hba hca))

/-- Indexing all `T.nBubble + (k - 1)` nodes of `T.Curve`. -/
def nodeIndex : Fin T.nBubble ⊕ Fin (k - 1) → T.Curve
  | Sum.inl n => T.bubbleNodePoint n
  | Sum.inr i => T.curveMk (T.posPoint ⟨i.val, by have := T.one_le; omega⟩)

theorem nodeIndex_injective : Function.Injective (nodeIndex T) := by
  intro x y h
  cases x with
  | inl n₁ =>
    cases y with
    | inl n₂ =>
      have h' := (curveMk_eq_iff T _ _).mp h
      rcases h' with h1 | h1 | h1
      · rw [(bubbleNode_eq_iff T h1).1]
      · rcases h1 with ⟨n, _, h1b⟩ | ⟨i, _, hp, _⟩
        · exact absurd (bubbleNode_eq_iff T h1b.symm).2 (by decide)
        · exact absurd hp.symm (posPoint_ne_bubbleNode T i n₁ 0)
      · rcases h1 with ⟨n, _, h1b⟩ | ⟨i, _, hp, _⟩
        · exact absurd (bubbleNode_eq_iff T h1b.symm).2 (by decide)
        · exact absurd hp.symm (posPoint_ne_bubbleNode T i n₂ 0)
    | inr i₂ =>
      have h' := (curveMk_eq_iff T _ _).mp h
      rcases h' with h1 | h1 | h1
      · exact absurd h1.symm (posPoint_ne_bubbleNode T _ n₁ 0)
      · rcases h1 with ⟨n, _, h1b⟩ | ⟨i, _, hp, _⟩
        · exact absurd h1b (posPoint_ne_bubbleNode T _ n 1)
        · exact absurd hp.symm (posPoint_ne_bubbleNode T i n₁ 0)
      · rcases h1 with ⟨n, h1a, _⟩ | ⟨i, _, _, hneg⟩
        · exact absurd h1a (posPoint_ne_bubbleNode T _ n 0)
        · exact absurd hneg.symm (negPoint_ne_bubbleNode T _ n₁ 0)
  | inr i₁ =>
    cases y with
    | inl n₂ =>
      have h' := (curveMk_eq_iff T _ _).mp h.symm
      rcases h' with h1 | h1 | h1
      · exact absurd h1.symm (posPoint_ne_bubbleNode T _ n₂ 0)
      · rcases h1 with ⟨n, _, h1b⟩ | ⟨i, _, hp, _⟩
        · exact absurd h1b (posPoint_ne_bubbleNode T _ n 1)
        · exact absurd hp.symm (posPoint_ne_bubbleNode T i n₂ 0)
      · rcases h1 with ⟨n, h1a, _⟩ | ⟨i, _, _, hneg⟩
        · exact absurd h1a (posPoint_ne_bubbleNode T _ n 0)
        · exact absurd hneg.symm (negPoint_ne_bubbleNode T _ n₂ 0)
    | inr i₂ =>
      have h' := (curveMk_eq_iff T _ _).mp h
      rcases h' with h1 | h1 | h1
      · have heq : (⟨i₁.val, by have := T.one_le; omega⟩ : Fin k) =
            ⟨i₂.val, by have := T.one_le; omega⟩ := posPoint_injective T h1
        exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq))
      · rcases h1 with ⟨n, h1a, _⟩ | ⟨i, _, _, hneg⟩
        · exact absurd h1a (posPoint_ne_bubbleNode T _ n 0)
        · exact absurd hneg (posPoint_ne_negPoint T _ _)
      · rcases h1 with ⟨n, h1a, _⟩ | ⟨i, _, _, hneg⟩
        · exact absurd h1a (posPoint_ne_bubbleNode T _ n 0)
        · exact absurd hneg (posPoint_ne_negPoint T _ _)

theorem range_nodeIndex :
    Set.range (nodeIndex T) =
      {c : T.Curve | ∃ a b : T.Preimage, a ≠ b ∧ T.curveMk a = c ∧ T.curveMk b = c} := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl n =>
      refine ⟨T.bubbleNode n 0, T.bubbleNode n 1, ?_, rfl, T.curveMk_bubbleNode n 1⟩
      exact glueRel_ne T (Or.inl ⟨n, rfl, rfl⟩)
    | inr i =>
      have hi : i.val + 1 < k := by have := i.isLt; have := T.one_le; omega
      refine ⟨T.posPoint ⟨i.val, by omega⟩, T.negPoint ⟨i.val + 1, hi⟩,
        posPoint_ne_negPoint T _ _, rfl,
        (T.curveMk_posPoint_eq_negPoint ⟨i.val, by omega⟩ hi).symm⟩
  · rintro ⟨a, b, hne, rfl, hba⟩
    have hrel := (curveMk_eq_iff T a b).mp hba.symm
    rcases hrel with rfl | hab | hba'
    · exact absurd rfl hne
    · rcases hab with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · exact ⟨Sum.inl n, rfl⟩
      · exact ⟨Sum.inr ⟨i.val, by omega⟩, rfl⟩
    · rcases hba' with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · exact ⟨Sum.inl n, (T.curveMk_bubbleNode n 1).symm⟩
      · exact ⟨Sum.inr ⟨i.val, by omega⟩, T.curveMk_posPoint_eq_negPoint i hi⟩

theorem nodes_finite :
    {c : T.Curve | ∃ a b : T.Preimage, a ≠ b ∧ T.curveMk a = c ∧ T.curveMk b = c}.Finite := by
  rw [← range_nodeIndex T]
  exact Set.finite_range _

theorem nodes_ncard :
    {c : T.Curve | ∃ a b : T.Preimage, a ≠ b ∧ T.curveMk a = c ∧ T.curveMk b = c}.ncard =
      T.nBubble + (k - 1) := by
  rw [← range_nodeIndex T, ← Set.image_univ, Set.ncard_image_of_injective _ (nodeIndex_injective T),
    Set.ncard_univ]
  simp [Nat.card_sum]

theorem nBubble_add_k : T.nBubble + k = T.nBranch := by
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    (fun i _ => T.piece_card i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  have h1 : ∑ i : Fin k, (Finset.univ.filter fun n : Fin T.nBubble => T.pieceOf (T.bubbleNode n 0).1 = i).card =
      T.nBubble := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun n : Fin T.nBubble => T.pieceOf (T.bubbleNode n 0).1)
      (fun _ _ => Finset.mem_univ _)]
    simp
  have h2 : ∑ i : Fin k, (Finset.univ.filter fun c : Fin T.nBranch => T.pieceOf c = i).card =
      T.nBranch := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := T.pieceOf) (fun _ _ => Finset.mem_univ _)]
    simp
  rw [h1, h2] at hsum
  exact hsum

theorem connectedSpace_curve : ConnectedSpace T.Curve := by
  haveI : ConnectedSpace AN.RiemannSphere := connectedSpace_riemannSphere
  let i0 : Fin k := ⟨0, by have := T.one_le; omega⟩
  let base : T.Curve := T.curveMk (T.negPoint i0)
  haveI : Nonempty T.Curve := ⟨base⟩
  have hbranch : ∀ (c : Fin T.nBranch) (x y : AN.RiemannSphere),
      connectedComponent (T.curveMk (c, x)) = connectedComponent (T.curveMk (c, y)) := by
    intro c x y
    have hcont : Continuous (fun z : AN.RiemannSphere => T.curveMk (c, z)) :=
      continuous_quotient_mk'.comp (continuous_const.prod_mk continuous_id)
    have hpre : IsPreconnected (Set.range (fun z : AN.RiemannSphere => T.curveMk (c, z))) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ hcont.continuousOn
    have hx : T.curveMk (c, x) ∈ Set.range (fun z : AN.RiemannSphere => T.curveMk (c, z)) := ⟨x, rfl⟩
    have hy : T.curveMk (c, y) ∈ Set.range (fun z : AN.RiemannSphere => T.curveMk (c, z)) := ⟨y, rfl⟩
    have hsub := hpre.subset_connectedComponent hx
    exact connectedComponent_eq (hsub hy)
  have hpiece : ∀ (i : Fin k) (c : Fin T.nBranch), T.pieceOf c = i →
      connectedComponent (T.curveMk (c, OnePoint.infty)) =
        connectedComponent (T.curveMk (T.main i, OnePoint.infty)) := by
    intro i c hc
    have hwalk : ∀ (u v : {c : Fin T.nBranch // T.pieceOf c = i}),
        ((AN.nodeAdjacency T.bubbleNode).induce {c | T.pieceOf c = i}).Walk u v →
        connectedComponent (T.curveMk (u.1, OnePoint.infty)) =
          connectedComponent (T.curveMk (v.1, OnePoint.infty)) := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        refine Eq.trans ?_ ih
        rcases hadj with ⟨_, ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩⟩
        · have he1 := hbranch u.1 OnePoint.infty (T.bubbleNode n 0).2
          have he2 : T.curveMk (u.1, (T.bubbleNode n 0).2) = T.curveMk (v.1, (T.bubbleNode n 1).2) := by
            have : (u.1, (T.bubbleNode n 0).2) = T.bubbleNode n 0 := Prod.ext h1.symm rfl
            have : (v.1, (T.bubbleNode n 1).2) = T.bubbleNode n 1 := Prod.ext h2.symm rfl
            rw [‹(u.1, _) = _›, ‹(v.1, _) = _›]
            exact (T.curveMk_bubbleNode n 1).symm
          have he3 := hbranch v.1 (T.bubbleNode n 1).2 OnePoint.infty
          exact he1.trans ((congrArg connectedComponent he2).trans he3)
        · have he1 := hbranch u.1 OnePoint.infty (T.bubbleNode n 1).2
          have he2 : T.curveMk (u.1, (T.bubbleNode n 1).2) = T.curveMk (v.1, (T.bubbleNode n 0).2) := by
            have : (u.1, (T.bubbleNode n 1).2) = T.bubbleNode n 1 := Prod.ext h2.symm rfl
            have : (v.1, (T.bubbleNode n 0).2) = T.bubbleNode n 0 := Prod.ext h1.symm rfl
            rw [‹(u.1, _) = _›, ‹(v.1, _) = _›]
            exact T.curveMk_bubbleNode n 1
          have he3 := hbranch v.1 (T.bubbleNode n 0).2 OnePoint.infty
          exact he1.trans ((congrArg connectedComponent he2).trans he3)
    obtain ⟨w⟩ := (T.piece_connected i) ⟨c, hc⟩ ⟨T.main i, T.main_piece i⟩
    exact hwalk ⟨c, hc⟩ ⟨T.main i, T.main_piece i⟩ w
  have hmain : ∀ (m : ℕ) (hm : m < k),
      connectedComponent (T.curveMk (T.main ⟨m, hm⟩, OnePoint.infty)) =
        connectedComponent (T.curveMk (T.main i0, OnePoint.infty)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m < k := by omega
      have h1 := hbranch (T.main ⟨m + 1, hm⟩) OnePoint.infty (T.negEnd ⟨m + 1, hm⟩)
      have h2 : T.curveMk (T.negPoint ⟨m + 1, hm⟩) = T.curveMk (T.posPoint ⟨m, hm'⟩) :=
        (T.curveMk_posPoint_eq_negPoint ⟨m, hm'⟩ hm).symm
      have h3 := hbranch (T.main ⟨m, hm'⟩) (T.posEnd ⟨m, hm'⟩) OnePoint.infty
      exact h1.trans ((congrArg connectedComponent h2).trans (h3.trans (ih hm')))
  have hall : ∀ y : T.Curve, y ∈ connectedComponent base := by
    intro y
    obtain ⟨⟨c, x⟩, rfl⟩ := Quotient.exists_rep y
    have h1 := hbranch c x OnePoint.infty
    have h2 := hpiece (T.pieceOf c) c rfl
    have h3 := hmain (T.pieceOf c).val (T.pieceOf c).isLt
    have h4 := hbranch (T.main i0) OnePoint.infty (T.negEnd i0)
    have hcc : connectedComponent (T.curveMk (c, x)) = connectedComponent base :=
      h1.trans (h2.trans (h3.trans h4))
    exact hcc ▸ mem_connectedComponent
  have huniv : connectedComponent base = Set.univ := Set.eq_univ_of_forall hall
  exact connectedSpace_iff_univ.mpr (huniv ▸ isConnected_connectedComponent)

/-- The `GW.NodalCurve` underlying `T : AN.FloerCylinderTree k`. -/
def toNodalCurve : GW.NodalCurve where
  N := T.Preimage
  instTopN := inferInstance
  instT2N := inferInstance
  instCompactN := inferInstance
  instChartedN := preimageChartedSpace T.nBranch
  instManifoldN := preimage_isManifold T.nBranch
  C := T.Curve
  instTopC := inferInstance
  ν := T.curveMk
  isQuotientMap := isQuotientMap_quotient_mk'
  fibre_le_two := fibre_le_two T
  nodes_finite := nodes_finite T
  connected := connectedSpace_curve T

theorem mark0_not_glueRel_left (q : T.Preimage) :
    ¬ T.GlueRel (T.negPoint ⟨0, by have := T.one_le; omega⟩) q := by
  rintro (⟨n, h1, _⟩ | ⟨i, _, hp, _⟩)
  · exact negPoint_ne_bubbleNode T _ n 0 h1
  · exact posPoint_ne_negPoint T i _ hp.symm

theorem mark0_not_glueRel_right (p : T.Preimage) :
    ¬ T.GlueRel p (T.negPoint ⟨0, by have := T.one_le; omega⟩) := by
  rintro (⟨n, _, h2⟩ | ⟨i, _, _, hneg⟩)
  · exact negPoint_ne_bubbleNode T _ n 1 h2
  · have := congrArg Fin.val (negPoint_injective T hneg)
    dsimp at this
    omega

theorem mark1_not_glueRel_left (q : T.Preimage) :
    ¬ T.GlueRel (T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) q := by
  rintro (⟨n, h1, _⟩ | ⟨i, hi, hp, _⟩)
  · exact posPoint_ne_bubbleNode T _ n 0 h1
  · have := congrArg Fin.val (posPoint_injective T hp)
    dsimp at this
    omega

theorem mark1_not_glueRel_right (p : T.Preimage) :
    ¬ T.GlueRel p (T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) := by
  rintro (⟨n, _, h2⟩ | ⟨i, _, _, hneg⟩)
  · exact posPoint_ne_bubbleNode T _ n 1 h2
  · exact posPoint_ne_negPoint T _ _ hneg

theorem markPoint_zero_eq :
    T.markPoint 0 = T.curveMk (T.negPoint ⟨0, by have := T.one_le; omega⟩) := by
  unfold AN.FloerCylinderTree.markPoint
  have h0 : (0 : Fin (k + 1)).val < k := by have := T.one_le; simp; omega
  rw [dif_pos h0]
  rfl

theorem markPoint_last_eq :
    T.markPoint (Fin.last k) = T.curveMk (T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) := by
  unfold AN.FloerCylinderTree.markPoint
  rw [dif_neg (by simp)]

theorem legalMarks_tree :
    GW.legalMarks T.curveMk (fun i : Fin 2 => if i = 0 then T.markPoint 0 else T.markPoint (Fin.last k)) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have hne : T.markPoint 0 = T.markPoint (Fin.last k) := by
        simpa using hij
      rw [markPoint_zero_eq, markPoint_last_eq, curveMk_eq_iff] at hne
      rcases hne with h1 | h1 | h1
      · exact absurd h1.symm (posPoint_ne_negPoint T _ _)
      · exact absurd h1 (mark0_not_glueRel_left T _)
      · exact absurd h1 (mark0_not_glueRel_right T _)
    · have hne : T.markPoint (Fin.last k) = T.markPoint 0 := by
        simpa using hij
      rw [markPoint_zero_eq, markPoint_last_eq, curveMk_eq_iff] at hne
      rcases hne with h1 | h1 | h1
      · exact absurd h1 (posPoint_ne_negPoint T _ _)
      · exact absurd h1 (mark1_not_glueRel_left T _)
      · exact absurd h1 (mark1_not_glueRel_right T _)
    · rfl
  · intro i
    rintro ⟨a, b, hne, ha, hb⟩
    fin_cases i
    · have ha0 : T.curveMk a = T.markPoint 0 := by simpa using ha
      have hb0 : T.curveMk b = T.markPoint 0 := by simpa using hb
      rw [markPoint_zero_eq, curveMk_eq_iff] at ha0 hb0
      have ha' : a = T.negPoint ⟨0, by have := T.one_le; omega⟩ := by
        rcases ha0 with h | h | h
        · exact h
        · exact (mark0_not_glueRel_right T a h).elim
        · exact (mark0_not_glueRel_left T a h).elim
      have hb' : b = T.negPoint ⟨0, by have := T.one_le; omega⟩ := by
        rcases hb0 with h | h | h
        · exact h
        · exact (mark0_not_glueRel_right T b h).elim
        · exact (mark0_not_glueRel_left T b h).elim
      exact hne (ha'.trans hb'.symm)
    · have ha1 : T.curveMk a = T.markPoint (Fin.last k) := by simpa using ha
      have hb1 : T.curveMk b = T.markPoint (Fin.last k) := by simpa using hb
      rw [markPoint_last_eq, curveMk_eq_iff] at ha1 hb1
      have ha' : a = T.posPoint ⟨k - 1, by have := T.one_le; omega⟩ := by
        rcases ha1 with h | h | h
        · exact h
        · exact (mark1_not_glueRel_right T a h).elim
        · exact (mark1_not_glueRel_left T a h).elim
      have hb' : b = T.posPoint ⟨k - 1, by have := T.one_le; omega⟩ := by
        rcases hb1 with h | h | h
        · exact h
        · exact (mark1_not_glueRel_right T b h).elim
        · exact (mark1_not_glueRel_left T b h).elim
      exact hne (ha'.trans hb'.symm)

/-- The connected components of `T.Preimage = Fin T.nBranch × AN.RiemannSphere` correspond
bijectively to `Fin T.nBranch`. -/
def connectedComponents_preimage_equiv :
    ConnectedComponents T.Preimage ≃ Fin T.nBranch := by
  haveI : ConnectedSpace AN.RiemannSphere := connectedSpace_riemannSphere
  refine Equiv.ofBijective (Quotient.lift (s := connectedComponentSetoid T.Preimage) Prod.fst ?_) ⟨?_, ?_⟩
  · intro p q h
    have hclopen : IsClopen ({p.1} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
      ⟨(isClosed_discrete _).prod isClosed_univ, (isOpen_discrete _).prod isOpen_univ⟩
    have hq : q ∈ ({p.1} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
      hclopen.connectedComponent_subset (show p ∈ ({p.1} ×ˢ (Set.univ : Set AN.RiemannSphere)) from ⟨rfl, trivial⟩) (by
        have heq : connectedComponent p = connectedComponent q := h
        rw [heq]
        exact mem_connectedComponent)
    exact hq.1.symm
  · intro K₁ K₂ h
    obtain ⟨⟨c₁, x₁⟩, rfl⟩ := ConnectedComponents.surjective_coe K₁
    obtain ⟨⟨c₂, x₂⟩, rfl⟩ := ConnectedComponents.surjective_coe K₂
    change c₁ = c₂ at h
    subst h
    apply Quotient.sound (s := connectedComponentSetoid T.Preimage)
    have hcont : Continuous (fun z : AN.RiemannSphere => ((c₁, z) : T.Preimage)) :=
      continuous_const.prod_mk continuous_id
    have hpre : IsPreconnected (Set.range (fun z : AN.RiemannSphere => ((c₁, z) : T.Preimage))) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ hcont.continuousOn
    have hx₁ : ((c₁, x₁) : T.Preimage) ∈ Set.range (fun z : AN.RiemannSphere => ((c₁, z) : T.Preimage)) := ⟨x₁, rfl⟩
    have hx₂ : ((c₁, x₂) : T.Preimage) ∈ Set.range (fun z : AN.RiemannSphere => ((c₁, z) : T.Preimage)) := ⟨x₂, rfl⟩
    exact connectedComponent_eq (hpre.subset_connectedComponent hx₁ hx₂)
  · intro c
    exact ⟨ConnectedComponents.mk (c, OnePoint.infty), rfl⟩

theorem componentGenus_eq_zero (K : ConnectedComponents (toNodalCurve T).N) :
    (toNodalCurve T).componentGenus K = 0 := by
  unfold GW.NodalCurve.componentGenus
  let c : Fin T.nBranch := connectedComponents_preimage_equiv T K
  have hfibre : (ConnectedComponents.mk ⁻¹' {K} : Set T.Preimage) = {p | p.1 = c} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h
      exact congrArg (connectedComponents_preimage_equiv T) h
    · intro h
      exact (connectedComponents_preimage_equiv T).injective h
  let e : ↥(ConnectedComponents.mk ⁻¹' {K} : Set (toNodalCurve T).N) ≃ₜ AN.RiemannSphere :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c, x), by rw [hfibre]; rfl⟩
      left_inv := fun p => by
        apply Subtype.ext
        have hp : p.1.1 = c := Eq.mp (congrArg (p.1 ∈ ·) hfibre) p.2
        exact Prod.ext hp.symm rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_const.prod_mk continuous_id)
        (fun _ => by rw [hfibre]; rfl) }
  rw [ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus.finrank_H1_of_homeoToRiemannSphere e]

theorem arithmeticGenus_zero : (toNodalCurve T).arithmeticGenus = 0 := by
  unfold GW.NodalCurve.arithmeticGenus GW.NodalCurve.numComponents GW.NodalCurve.numNodes
  have hsum : (∑ᶠ K : ConnectedComponents (toNodalCurve T).N,
      ((toNodalCurve T).componentGenus K : ℤ)) = 0 := by
    simp [componentGenus_eq_zero]
  have hnc : Nat.card (ConnectedComponents (toNodalCurve T).N) = T.nBranch := by
    change Nat.card (ConnectedComponents T.Preimage) = T.nBranch
    rw [Nat.card_congr (connectedComponents_preimage_equiv T)]
    simp
  have hnn : (toNodalCurve T).nodes.ncard = T.nBubble + (k - 1) := nodes_ncard T
  have hbk : T.nBubble + k = T.nBranch := nBubble_add_k T
  have hk : 1 ≤ k := T.one_le
  rw [hsum, hnc, hnn]
  omega

/-- The `GW.MarkedCurve 0 2` underlying `T`. -/
def toMarkedCurve : GW.MarkedCurve 0 2 where
  curve := toNodalCurve T
  mark := fun i => if i = 0 then T.markPoint 0 else T.markPoint (Fin.last k)
  legal := legalMarks_tree T
  genus_eq := arithmeticGenus_zero T

/-- Genuine `FloerCurvePresentation` for any `AN.FloerCylinderTree k`. -/
def presentation : FloerCurvePresentation T where
  marked := toMarkedCurve T
  normal := Homeomorph.refl T.Preimage
  curve := Homeomorph.refl T.Curve
  commute := fun _ => rfl
  minus := rfl
  plus := rfl
  inverseHolomorphic := fun c => branch_incl_holomorphic T.nBranch c
  forwardHolomorphic := fun c => branch_proj_holomorphic T.nBranch c

/-- Existence of a rigid `FloerAuxMarks T r` with `0 < r`. -/
theorem exists_rigid_auxMarks : ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid := by
  let P := presentation T
  let Γ : GW.MarkedCurve 0 2 := P.marked
  letI : IsManifold 𝓘(ℂ, ℂ) ω Γ.curve.N := Γ.curve.instManifoldN
  set B : Set Γ.curve.N := Γ.curve.branchPoints ∪ Γ.curve.ν ⁻¹' Set.range Γ.mark
  have hbranch : Γ.curve.branchPoints.Finite := by
    have hsub : Γ.curve.branchPoints ⊆ ⋃ c ∈ Γ.curve.nodes, Γ.curve.ν ⁻¹' {c} := by
      rintro x ⟨y, hne, he⟩
      exact Set.mem_iUnion₂.mpr ⟨Γ.curve.ν x, ⟨x, y, hne, rfl, he.symm⟩, rfl⟩
    refine (Set.Finite.biUnion Γ.curve.nodes_finite fun c hc => ?_).subset hsub
    exact Set.finite_of_ncard_ne_zero (by rw [Γ.curve.fibre_ncard_of_mem_nodes hc]; decide)
  have hmarks : (Γ.curve.ν ⁻¹' Set.range Γ.mark).Finite := by
    have e : Γ.curve.ν ⁻¹' Set.range Γ.mark = ⋃ i, Γ.curve.ν ⁻¹' {Γ.mark i} := by
      ext x; simp [eq_comm]
    rw [e]
    exact Set.finite_iUnion fun i =>
      Set.finite_of_ncard_ne_zero (by rw [Γ.mark_fibre_ncard i]; decide)
  have hB : B.Finite := hbranch.union hmarks
  obtain ⟨F₀, hF₀, hdisj₀, hrig₀⟩ :=
    ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.exists_finite_rigid B hB
  have hN_inf : Infinite Γ.curve.N := by
    haveI : Infinite AN.RiemannSphere := infinite_riemannSphere
    let c0 : Fin T.nBranch := T.main ⟨0, by have := T.one_le; omega⟩
    exact Infinite.of_injective (fun x : AN.RiemannSphere => ((c0, x) : T.Preimage))
      (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.diff (hB.union hF₀)).nonempty
  set F : Set Γ.curve.N := insert x₀ F₀
  have hF : F.Finite := hF₀.insert x₀
  have hdisj : Disjoint F B := by
    rw [Set.disjoint_left]
    rintro x (rfl | hx)
    · exact fun h => hx₀.2 (Or.inl h)
    · exact Set.disjoint_left.mp hdisj₀ hx
  have hrig : ∀ φ : Γ.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.curve.N,
      (∀ x ∈ F, φ x = x) → ∀ x, φ x = x :=
    fun φ hφ => hrig₀ φ (fun x hx => hφ x (Or.inr hx))
  haveI : Fintype F := hF.fintype
  set r : ℕ := Fintype.card F
  have hr : 0 < r := Fintype.card_pos_iff.mpr ⟨⟨x₀, Or.inl rfl⟩⟩
  let f : Fin r → Γ.curve.N := fun j => ((Fintype.equivFin F).symm j : Γ.curve.N)
  have hfB : ∀ j, f j ∉ B := fun j =>
    Set.disjoint_left.mp hdisj ((Fintype.equivFin F).symm j).2
  have hf_inj : Function.Injective f := fun j j' h =>
    (Fintype.equivFin F).symm.injective (Subtype.ext h)
  have hone : ∀ j x, Γ.curve.ν x = Γ.curve.ν (f j) → x = f j := by
    intro j x h
    by_contra hne
    exact hfB j (Or.inl ⟨x, Ne.symm hne, h.symm⟩)
  let y : Fin r → Γ.curve.C := fun j => Γ.curve.ν (f j)
  have hy_inj : Function.Injective y := fun j j' h => hf_inj (hone j' (f j) h)
  have hy_mark : ∀ i j, Γ.mark i ≠ y j := fun i j h => hfB j (Or.inr ⟨i, h⟩)
  have hy : GW.legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm) := by
    refine ⟨(Γ.legal.1.sum_elim hy_inj hy_mark).comp finSumFinEquiv.symm.injective, fun i => ?_⟩
    rintro ⟨u, v, huv, hu, hv⟩
    simp only [Function.comp_apply] at hu hv
    rcases h : finSumFinEquiv.symm i with i' | j
    · rw [h] at hu hv
      exact Γ.legal.2 i' ⟨u, v, huv, hu, hv⟩
    · rw [h] at hu hv
      exact huv ((hone j u hu).trans (hone j v hv).symm)
  have hsub : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + r))
      (DM.addMarks Γ r y hy)) := by
    refine ⟨fun σ τ => ?_⟩
    have key : ∀ σ : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) (DM.addMarks Γ r y hy),
        ∀ c : Γ.curve.C, σ.1 c = c := by
      intro σ c
      obtain ⟨e, he⟩ := Set.mem_range.1 σ.2.1
      have hfix : ∀ x ∈ F, e.lift x = x := by
        intro x hx
        obtain ⟨j, hj⟩ : ∃ j, f j = x :=
          ⟨Fintype.equivFin F ⟨x, hx⟩, by simp [f]⟩
        have hm := σ.2.2 (finSumFinEquiv (Sum.inr j))
        have hmk : (DM.addMarks Γ r y hy).mark (finSumFinEquiv (Sum.inr j)) = y j :=
          DM.addMarks_new Γ r y hy j
        change σ.1 ((DM.addMarks Γ r y hy).mark (finSumFinEquiv (Sum.inr j))) =
          (DM.addMarks Γ r y hy).mark (finSumFinEquiv (Sum.inr j)) at hm
        rw [hmk, ← he] at hm
        have h2 : Γ.curve.ν (e.lift (f j)) = Γ.curve.ν (f j) := (e.hom_ν (f j)).symm.trans hm
        rw [← hj]
        exact hone j _ h2
      have hid := hrig e.lift hfix
      obtain ⟨x, rfl⟩ := Γ.curve.ν_surjective c
      have h3 : e.hom (Γ.curve.ν x) = Γ.curve.ν x := (e.hom_ν x).trans (congrArg Γ.curve.ν (hid x))
      rw [← he]
      exact h3
    exact Subtype.ext (Equiv.ext fun c => (key σ c).trans (key τ c).symm)
  have hstab : DM.IsStable (DM.markedRelation 0 (2 + r)) (DM.addMarks Γ r y hy) :=
    @Finite.of_subsingleton _ hsub
  exact ⟨r, ⟨hr, P, y, hy, hstab⟩, hsub⟩

end CylinderTreeGlue

theorem treePresentationAll :
    ∀ (k : ℕ) (T : AN.FloerCylinderTree k),
      Nonempty (FloerCurvePresentation T) ∧
      ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid :=
  fun _ T => ⟨⟨presentation T⟩, exists_rigid_auxMarks T⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.TreePresentation
end
