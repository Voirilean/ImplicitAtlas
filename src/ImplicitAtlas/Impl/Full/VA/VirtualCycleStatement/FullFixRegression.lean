import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.VA.DeformationCharts.Basic

/-!
# Regression checks for the repaired conjuncts of `VA.VirtualCycle` (FIX_VA_VIRTUAL_CYCLE_FULL)

Five conjuncts of `VA.VirtualCycle` were false as stated (see
`docs/shared/notes/XT3_VIRTUAL_CYCLE-refutation/README.md`).  These checks, none of which assumes
`VirtualCycle`, verify the repaired statements:

* `deformationManifold`, `boundaryTameEmbedding`: Lemma 4.3.1 holds for every atlas and all `I J`,
  including dimension zero (Pardon p. 37);
* `extensionMap`: the extension maps (4.2.1) exist for every subatlas (Pardon Def. 4.2.1);
* `productOrientation`: the Koszul orientation data exist whenever both dimension functions are
  strictly monotone (Pardon Def. 6.3.1);
* `anticommute_of_empty_regular`: the data which refuted the anticommutation of the coboundary
  maps (orientation data on `Fin 2 × Fin 2` with identity coboundaries, on an atlas without
  regular points) is a stratified atlas with the new corner compatibility and satisfies it.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA Set

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-! ### Lemma 4.3.1: the deformation spaces are manifolds with boundary -/

section Manifold

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- In dimension zero a point of the deformation space forces `I = ∅`, `dim E_𝒜 = 0`, `d = 0`. -/
theorem zero_dim_facts (h0 : (0 : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ))
    (p : ↥(deform A I J)) : I = ∅ ∧ GA.dimE A.lab Finset.univ = 0 ∧ d = 0 := by
  have h1 := (A.regular_dimension J p.val.2.2 (deform_reg A I J p)).1
  have h2 : GA.dimE A.lab J ≤ GA.dimE A.lab Finset.univ :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hI : I = ∅ := Finset.card_eq_zero.1 (by omega)
  obtain ⟨y, hy, -⟩ := deform_posFoot A I J p
  have hP : VA.positiveIndex p.val.2.1 = ∅ :=
    Finset.subset_empty.1 (hI ▸ deform_positive_subset A I J p)
  have h3 := (A.regular_dimension _ y hy).1
  rw [hP] at h3
  have h4 : GA.dimE A.lab ∅ = 0 := Finset.sum_empty
  exact ⟨hI, by omega, by omega⟩

/-- Dimension zero: the deformation space is discrete and has no boundary. -/
theorem zero_dim (h0 : (0 : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ)) :
    DiscreteTopology ↥(deform A I J) ∧ boundaryPart A I J ∪ ⋃ α ∈ I, face A I J α = ∅ := by
  constructor
  · refine singletons_open_iff_discrete.1 fun p => ?_
    obtain ⟨hI, hE, hd⟩ := zero_dim_facts A I J h0 p
    have hsub : ∀ a, Subsingleton (A.lab.E a) := by
      intro a
      have : Module.finrank ℝ (A.lab.E a) = 0 :=
        (Finset.sum_eq_zero_iff.1 hE) a (Finset.mem_univ a)
      exact Module.finrank_zero_iff.1 this
    obtain ⟨y, hy, hf⟩ := deform_posFoot A I J p
    have hP : VA.positiveIndex p.val.2.1 = ∅ :=
      Finset.subset_empty.1 (hI ▸ deform_positive_subset A I J p)
    have hdimP : GA.dimE A.lab (VA.positiveIndex p.val.2.1) = 0 := by
      rw [hP]; exact Finset.sum_empty
    have hx : IsOpen ({p.val.2.2} : Set (A.charts.space J)) := by
      rcases (A.lifts _ J hf.choose p.val.2.2 y hf hy).2.1 with
        ⟨m, hm, e, he, -⟩ | ⟨m, hm, -⟩
      · have hm0 : m = 0 := by omega
        subst hm0
        have : ∀ z ∈ e.source, z = p.val.2.2 := by
          intro z hz
          refine e.injOn hz he (Prod.ext (Subsingleton.elim _ _) ?_)
          funext a
          exact (hsub a.val).elim _ _
        have hs : e.source = {p.val.2.2} :=
          Set.Subset.antisymm (fun z hz => this z hz) (Set.singleton_subset_iff.2 he)
        exact hs ▸ e.open_source
      · omega
    have hc : Continuous (fun q : ↥(deform A I J) => q.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hpre : (fun q : ↥(deform A I J) => q.val.2.2) ⁻¹' {p.val.2.2} = {p} := by
      refine Set.Subset.antisymm (fun q hq => ?_) (fun q hq => ?_)
      · refine Set.mem_singleton_iff.2 (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hq)))
        · funext a
          exact (hsub a.val).elim _ _
        · funext a
          have ha : a ∉ I := by rw [hI]; exact Finset.not_mem_empty a
          rw [deform_time_zero A I J q ha, deform_time_zero A I J p ha]
      · rw [Set.mem_singleton_iff] at hq
        rw [hq]
        exact rfl
    exact hpre ▸ hx.preimage hc
  · refine Set.eq_empty_of_forall_not_mem fun p hp => ?_
    obtain ⟨hI, hE, hd⟩ := zero_dim_facts A I J h0 p
    have h2 : GA.dimE A.lab J ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ J)
    rcases hp with hp | hp
    · have h1 := (A.regular_dimension J p.val.2.2 (deform_reg A I J p)).2 hp
      omega
    · obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hp
      obtain ⟨hα, -⟩ := Set.mem_iUnion.1 hα
      rw [hI] at hα
      exact Finset.not_mem_empty α hα

theorem deformationManifold : DeformationManifoldStatement (A := A) I J := by
  intro hIJ n hn
  refine ⟨fun [NeZero n] => ?_, fun h0 => ?_⟩
  · obtain ⟨c, h1, -⟩ := VA.DeformationCharts.proved X ι d A I J hIJ n hn
    exact ⟨c, h1⟩
  · subst h0
    exact zero_dim A I J (by exact_mod_cast hn)

theorem boundaryTameEmbedding : BoundaryTameEmbeddingStatement (A := A) I J := by
  intro hIJ n _ hn
  exact VA.DeformationCharts.proved X ι d A I J hIJ n hn

end Manifold

/-! ### (4.2.1): the extension maps of a subatlas -/

section Extension

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem foot_restrict {ι : Type} [DecidableEq ι] {L : GA.Labels.{0,0} ι} {C : GA.Charts.{0,0,0} L}
    (P : GA.Footprints C) (S : Set ι) (I J : Finset ↥S) (y : (C.restrict S).space J)
    (x : (C.restrict S).space I) :
    GA.Foot (P.restrict S) I J y x ↔ GA.Foot P (GA.upSet S I) (GA.upSet S J) y x := by
  constructor
  · rintro ⟨h, z, rfl⟩
    exact ⟨GA.upSet_subset h, (GA.extraZero_restrict C I J) ▸ z, rfl⟩
  · rintro ⟨h, z, rfl⟩
    have h' : I ⊆ J := by
      intro a ha
      obtain ⟨_, haJ⟩ := GA.mem_upSet.1 (h (GA.mem_upSet.2 ⟨a.property, ha⟩))
      exact haJ
    exact ⟨h', (GA.extraZero_restrict C I J).symm ▸ z, rfl⟩

theorem extensionMap (A' : GA.Atlas X ι d) (S : Set ι) [DecidablePred (· ∈ S)]
    (hS : GA.RestrictionValid A' S) (I J I' J' : Finset ↥S) (hI : I ⊆ I') (hI' : I' ⊆ J')
    (hJ : J' ⊆ J) (K : KSet X) : ExtensionMapStatement A' S hS I J I' J' hI hI' hJ K := by
  classical
  let A := A'.restrict S hS
  let W := ↥(deform A I J) × GA.E A'.lab (Finset.univ \ GA.upSet S (Finset.univ : Finset ↥S))
  have hout : ∀ a : ι, a ∉ S → a ∈ Finset.univ \ GA.upSet S (Finset.univ : Finset ↥S) :=
    fun a h => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hc => h (GA.mem_upSet.1 hc).choose⟩
  let e' : W → GA.E A'.lab Finset.univ := fun w a =>
    if h : a.val ∈ S then w.1.val.1 ⟨⟨a.val, h⟩, Finset.mem_univ _⟩
    else w.2 ⟨a.val, hout _ h⟩
  let t' : W → ι → ℝ := fun w a => if h : a ∈ S then w.1.val.2.1 ⟨a, h⟩ else 0
  let x' : W → A.charts.space J' := fun w => deformProj A I J hI hI' hJ w.1
  have htS : ∀ (w : W) (b : ↥S), t' w b.val = w.1.val.2.1 b := fun w b => dif_pos b.property
  have htout : ∀ (w : W) (a : ι), a ∉ S → t' w a = 0 := fun w a h => dif_neg h
  have heS : ∀ (w : W) (b : ↥S), e' w ⟨b.val, Finset.mem_univ _⟩ = w.1.val.1 ⟨b, Finset.mem_univ _⟩ :=
    fun w b => dif_pos b.property
  have heout : ∀ (w : W) (a : ι) (h : a ∉ S),
      e' w ⟨a, Finset.mem_univ _⟩ = w.2 ⟨a, hout _ h⟩ := fun w a h => dif_neg h
  have hpos : ∀ w : W, VA.positiveIndex (t' w) = GA.upSet S (VA.positiveIndex w.1.val.2.1) := by
    intro w
    ext a
    rw [VA.mem_positiveIndex, GA.mem_upSet]
    by_cases h : a ∈ S
    · rw [htS w ⟨a, h⟩]
      exact ⟨fun ha => ⟨h, VA.mem_positiveIndex.2 ha⟩, fun ⟨_, ha⟩ => VA.mem_positiveIndex.1 ha⟩
    · rw [htout w a h]
      exact ⟨fun ha => absurd ha (lt_irrefl _), fun ⟨h', _⟩ => absurd h' h⟩
  have hmem : ∀ w : W,
      (e' w, t' w, x' w) ∈ deform A' (GA.upSet S I') (GA.upSet S J') := by
    intro w
    have hq := (deformMap A I J hI hI' hJ w.1).property
    obtain ⟨-, hreg, hnn, hzero, hcoord, y, hy, hf⟩ := (mem_deform A I' J').1 hq
    refine (mem_deform A' _ _).2 ⟨GA.upSet_subset hI', hreg, ?_, ?_, ?_, ?_⟩
    · intro a
      dsimp only
      by_cases h : a ∈ S
      · rw [htS w ⟨a, h⟩]; exact deform_nonneg A I J w.1 _
      · rw [htout w a h]
    · intro a ha
      dsimp only
      by_cases h : a ∈ S
      · rw [htS w ⟨a, h⟩]
        exact hzero ⟨a, h⟩ fun hc => ha (GA.mem_upSet.2 ⟨h, hc⟩)
      · exact htout w a h
    · intro a
      obtain ⟨h, ha⟩ := GA.mem_upSet.1 a.property
      have h1 := hcoord ⟨⟨a.val, h⟩, ha⟩
      dsimp only
      rw [show t' w a.val = w.1.val.2.1 ⟨a.val, h⟩ from htS w ⟨a.val, h⟩,
        show e' w ⟨a.val, Finset.mem_univ _⟩ = w.1.val.1 ⟨⟨a.val, h⟩, Finset.mem_univ _⟩ from
          heS w ⟨a.val, h⟩]
      exact h1
    · dsimp only
      rw [hpos w]
      exact ⟨y, hy, (foot_restrict A'.transitions S _ _ _ _).1 hf⟩
  have he'c : Continuous e' := by
    refine continuous_pi fun a => ?_
    by_cases h : a.val ∈ S
    · simp only [e', dif_pos h]
      exact (continuous_apply _).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    · simp only [e', dif_neg h]
      exact (continuous_apply _).comp continuous_snd
  have ht'c : Continuous t' := by
    refine continuous_pi fun a => ?_
    by_cases h : a ∈ S
    · simp only [t', dif_pos h]
      exact (continuous_apply _).comp
        (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
    · simp only [t', dif_neg h]
      exact continuous_const
  have hx'c : Continuous x' := (continuous_deformProj A I J hI hI' hJ).comp continuous_fst
  let Φ : ContinuousMap W ↥(deform A' (GA.upSet S I') (GA.upSet S J')) :=
    ⟨fun w => ⟨(e' w, t' w, x' w), hmem w⟩,
      Continuous.subtype_mk (he'c.prod_mk (ht'c.prod_mk hx'c)) _⟩
  have hfoot : ∀ w : W, GA.Foot A'.transitions (GA.upSet S J') (GA.upSet S J)
      w.1.val.2.2 (x' w) := fun w =>
    (foot_restrict A'.transitions S _ _ _ _).1 (deform_foot_proj A I J hI hI' hJ w.1)
  refine ⟨Φ, fun p v => ?_, fun p v b => heS (p, v) b, fun p v => ?_, fun p v => hfoot (p, v),
    fun p v => ?_, fun p v => ?_⟩
  · show t' (p, v) = _
    funext a
    by_cases h : a ∈ S
    · rw [htS (p, v) ⟨a, h⟩]
      exact (Subtype.val_injective.extend_apply (p.val.2.1) 0 ⟨a, h⟩).symm
    · rw [htout (p, v) a h, Function.extend_apply' (p.val.2.1) (0 : ι → ℝ) a
        (show ¬∃ b : ↥S, (b : ι) = a from fun ⟨b, hb⟩ => h (hb ▸ b.property))]
      rfl
  · funext a
    have ha : a.val ∉ S := fun h =>
      (Finset.mem_sdiff.1 a.property).2 (GA.mem_upSet.2 ⟨h, Finset.mem_univ _⟩)
    exact heout (p, v) a.val ha
  · have hbase : ∀ b : A'.charts.space ∅,
        GA.Foot A'.transitions ∅ (GA.upSet S J) p.val.2.2 b ↔
          GA.Foot A'.transitions ∅ (GA.upSet S J') (x' (p, v)) b := by
      intro b
      rw [A'.compatible.2.1 ∅ (GA.upSet S J') (GA.upSet S J) (Finset.empty_subset _)
        (GA.upSet_subset hJ)]
      constructor
      · rintro ⟨y, h1, h2⟩
        rwa [show y = x' (p, v) from VA.foot_unique A' h1 (hfoot (p, v))] at h2
      · exact fun h => ⟨_, hfoot (p, v), h⟩
    have hz : e' (p, v) = 0 ↔ p.val.1 = 0 ∧ v = 0 := by
      constructor
      · intro h
        constructor
        · funext b
          rw [← show e' (p, v) ⟨b.val.val, Finset.mem_univ _⟩ = p.val.1 b from heS (p, v) b.val, h]
          rfl
        · funext a
          have ha : a.val ∉ S := fun h' =>
            (Finset.mem_sdiff.1 a.property).2 (GA.mem_upSet.2 ⟨h', Finset.mem_univ _⟩)
          rw [← show e' (p, v) ⟨a.val, Finset.mem_univ _⟩ = v a from heout (p, v) a.val ha, h]
          rfl
      · rintro ⟨h1, h2⟩
        funext a
        by_cases h : a.val ∈ S
        · simp only [e', dif_pos h, h1]; rfl
        · simp only [e', dif_neg h, h2]; rfl
    show (e' (p, v) = 0 ∧ ∃ x ∈ K.val,
        GA.Foot A'.transitions ∅ (GA.upSet S J') (x' (p, v)) (A'.base x)) ↔
      (p.val.1 = 0 ∧ ∃ x ∈ K.val, GA.Foot A.transitions ∅ J p.val.2.2 (A.base x)) ∧ v = 0
    have hex : (∃ x ∈ K.val,
          GA.Foot A'.transitions ∅ (GA.upSet S J') (x' (p, v)) (A'.base x)) ↔
        ∃ x ∈ K.val, GA.Foot A.transitions ∅ J p.val.2.2 (A.base x) := by
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [← hbase]
      exact (foot_restrict A'.transitions S ∅ J p.val.2.2 (A.base x)).symm
    rw [hz, hex]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · exact ((A'.compatible.2.2.2.2.2.2 _ _ _ _ (hfoot (p, v)))).symm

end Extension

/-! ### Definition 6.3.1: Koszul orientation data of the product -/

theorem productOrientation {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {dim₁ : S₁ → ℤ}
    {dim₂ : S₂ → ℤ} (O₁ : StratumOrientationData S₁ dim₁)
    (O₂ : StratumOrientationData S₂ dim₂) : ProductOrientationStatement O₁ O₂ := by
  classical
  intro m₁ m₂
  have split : ∀ (p q : S₁ × S₂), p ≤ q → dim₁ q.1 + dim₂ q.2 = dim₁ p.1 + dim₂ p.2 + 1 →
      p.1 ≠ q.1 → p.2 = q.2 ∧ dim₁ q.1 = dim₁ p.1 + 1 := by
    intro p q h hd h1
    have a := m₁ (lt_of_le_of_ne h.1 h1)
    by_cases h2 : p.2 = q.2
    · rw [h2] at hd
      exact ⟨h2, by omega⟩
    · have b := m₂ (lt_of_le_of_ne h.2 h2)
      omega
  have other : ∀ (p q : S₁ × S₂), dim₁ q.1 + dim₂ q.2 = dim₁ p.1 + dim₂ p.2 + 1 →
      p.1 = q.1 → dim₂ q.2 = dim₂ p.2 + 1 := by
    intro p q hd h1
    rw [h1] at hd
    omega
  let sgn : (s : S₁) → ∀ (M : Type) [AddCommGroup M], M ≃ₗ[ℤ] M := fun s M _ =>
    if (O₁.line s).parity = 0 then LinearEquiv.refl ℤ M else LinearEquiv.neg ℤ
  have hsgn : ∀ (s : S₁) (M : Type) [AddCommGroup M] (x : M),
      sgn s M x = (if (O₁.line s).parity = 0 then (1 : ℤ) else -1) • x := by
    intro s M _ x
    simp only [sgn]
    split_ifs
    · rw [one_smul]; rfl
    · rw [neg_one_smul]; rfl
  let c₂ : ∀ (s s' : S₁) (t t' : S₂), s = s' → t ≤ t' → dim₂ t' = dim₂ t + 1 →
      ((O₁.line s).tensor (O₂.line t)).carrier ≃ₗ[ℤ]
        ((O₁.line s').tensor (O₂.line t')).carrier := by
    intro s s' t t' e h hd
    subst e
    exact (TensorProduct.congr (LinearEquiv.refl ℤ _) (O₂.coboundary h hd)).trans
      (sgn s (TensorProduct ℤ (O₁.line s).carrier (O₂.line t').carrier))
  let c₁ : ∀ (s s' : S₁) (t t' : S₂), t = t' → s ≤ s' → dim₁ s' = dim₁ s + 1 →
      ((O₁.line s).tensor (O₂.line t)).carrier ≃ₗ[ℤ]
        ((O₁.line s').tensor (O₂.line t')).carrier := by
    intro s s' t t' e h hd
    subst e
    exact TensorProduct.congr (O₁.coboundary h hd) (LinearEquiv.refl ℤ _)
  refine ⟨fun p q h hd =>
    if h1 : p.1 = q.1 then c₂ p.1 q.1 p.2 q.2 h1 h.2 (other p q hd h1)
    else c₁ p.1 q.1 p.2 q.2 (split p q h hd h1).1 h.1 (split p q h hd h1).2, ?_, ?_, ?_⟩
  · intro p q h hd
    by_cases h1 : p.1 = q.1
    · rw [← h1, O₂.coboundary_odd h.2 (other p q hd h1)]
      ring
    · obtain ⟨h2, h3⟩ := split p q h hd h1
      rw [← h2, O₁.coboundary_odd h.1 h3]
      ring
  · intro s t s' h hd x y
    have hne : s ≠ s' := by
      intro e
      rw [e] at hd
      omega
    simp only
    rw [dif_neg (show (s, t).1 ≠ (s', t).1 from hne)]
    exact TensorProduct.congr_tmul _ _ _ _
  · intro s t t' h hd x y
    simp only
    rw [dif_pos trivial]
    exact hsgn s _ _

/-! ### The former counterexample to the anticommutation of the coboundary maps -/

namespace Anticommute

def lab : GA.Labels.{0,0} Unit where
  Γ := fun _ => Unit
  group := fun _ => inferInstanceAs (Group Unit)
  finiteGroup := fun _ => inferInstanceAs (Fintype Unit)
  E := fun _ => ℝ
  normed := fun _ => inferInstanceAs (NormedAddCommGroup ℝ)
  normedSpace := fun _ => inferInstanceAs (NormedSpace ℝ ℝ)
  finiteDimensional := fun _ => inferInstanceAs (FiniteDimensional ℝ ℝ)
  ρ := fun _ => 1

abbrev Pt (I : Finset Unit) : Type := {_u : Unit // I ≠ ∅}

def ch : GA.Charts.{0,0,0} lab where
  space I := Pt I
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord _ _ _ := (1 : ℝ)
  continuous_coord _ _ := continuous_const
  coord_act _ _ _ _ := rfl
  foot I J := {_x | J = I}
  foot_open I J _ := by
    by_cases h : J = I <;> simp [h]
  foot_act _ _ _ _ _ h := h
  reg _ := ∅
  reg_act _ _ _ h := h
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ h := h

instance (I : Finset Unit) : Subsingleton (ch.space I) := inferInstanceAs (Subsingleton (Pt I))
instance (I : Finset Unit) : DiscreteTopology (ch.space I) :=
  inferInstanceAs (DiscreteTopology (Pt I))
instance : IsEmpty (ch.space ∅) := ⟨fun y => y.2 rfl⟩
instance (I : Finset Unit) : Subsingleton (GA.Gamma lab I) :=
  inferInstanceAs (Subsingleton ((_ : ↥I) → Unit))

theorem extra_sub {I J : Finset Unit} {y : ch.space J} (hy : y ∈ GA.extraZero ch I J) :
    J ⊆ I := by
  intro a ha
  by_contra h
  exact one_ne_zero (α := ℝ) (hy ⟨a, ha⟩ h)

def tr : GA.Footprints ch where
  psi I J h y :=
    ⟨(⟨(), by
        have e : J = I := Finset.Subset.antisymm (extra_sub y.2) h
        have z : J ≠ ∅ := y.1.2
        rwa [e] at z⟩ : Pt I), Finset.Subset.antisymm (extra_sub y.2) h⟩
  cont _ _ _ := continuous_of_discreteTopology
  opn _ _ _ _ _ := isOpen_discrete _
  surj I J h x := by
    have e : J = I := x.2
    have z : I ≠ ∅ := x.1.2
    refine ⟨⟨(⟨(), by rw [e]; exact z⟩ : Pt J), fun a ha => ?_⟩,
      Subtype.ext (Subsingleton.elim (α := ch.space I) _ _)⟩
    exact absurd (show a.val ∈ I from e ▸ a.2) ha
  orbit _ J _ _ _ := by
    constructor
    · intro _
      exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim (α := ch.space J) _ _⟩
    · intro _
      exact Subtype.ext (Subsingleton.elim (α := ch.space _) _ _)
  equivariant _ _ _ _ _ := Subsingleton.elim (α := ch.space _) _ _

theorem foot_iff (I J : Finset Unit) (y : ch.space J) (x : ch.space I) :
    GA.Foot tr I J y x ↔ J = I := by
  constructor
  · rintro ⟨h, z, _⟩
    exact Finset.Subset.antisymm (extra_sub z) h
  · intro e
    subst e
    exact ⟨Finset.Subset.refl _, fun a ha => absurd a.2 ha,
      Subsingleton.elim (α := ch.space _) _ _⟩

def atl : GA.Atlas Empty Unit 0 where
  lab := lab
  charts := ch
  transitions := tr
  base :=
    { toEquiv := Equiv.equivOfIsEmpty Empty (ch.space ∅)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  compatible := by
    refine ⟨fun I x y => ?_, fun I J K hIJ hJK z x => ?_, fun _ _ _ _ _ _ _ => rfl,
      fun I => Set.eq_univ_of_forall fun _ => rfl, fun I J K hIJ hIK => ?_,
      fun I J K _ y x hf => ?_, fun _ _ _ _ _ => ?_⟩
    · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => (foot_iff _ _ _ _).2 rfl⟩
    · rw [foot_iff]
      constructor
      · intro e
        have e1 : J = I := Finset.Subset.antisymm (by rw [← e]; exact hJK) hIJ
        have e2 : K = J := e.trans e1.symm
        have hz : K ≠ ∅ := z.2
        exact ⟨(⟨(), by rw [← e2]; exact hz⟩ : Pt J), (foot_iff _ _ _ _).2 e2,
          (foot_iff _ _ _ _).2 e1⟩
      · rintro ⟨y, h1, h2⟩
        rw [foot_iff] at h1 h2
        exact h1.trans h2
    · ext w
      show (J = I ∧ K = I) ↔ J ∪ K = I
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2, Finset.union_self]
      · intro e
        exact ⟨Finset.Subset.antisymm (by rw [← e]; exact Finset.subset_union_left) hIJ,
          Finset.Subset.antisymm (by rw [← e]; exact Finset.subset_union_right) hIK⟩
    · rw [foot_iff] at hf
      show (K = I) ↔ (K = J)
      rw [hf]
    · exact iff_of_false (Set.not_mem_empty _) (Set.not_mem_empty _)
  reg_open _ := isOpen_empty
  lifts _ _ _ _ _ _ hx := (Set.not_mem_empty _ hx).elim
  covering x := x.elim

instance (I : Finset Unit) : IsEmpty (atl.Regular I) := ⟨fun y => Set.not_mem_empty _ y.2⟩

def zeroOrientation (Y : Type) [TopologicalSpace Y] [IsEmpty Y] : GA.OrientationSystem Y ℤ where
  openModule := HA.constantOpen (X := Y) (ModuleCat.of ℤ ℤ)
  sheaf := HA.openSheafCondition_constantOpen _
  rankOne x := isEmptyElim x

def line (n : ZMod 2) : GradedOrientationLine where
  carrier := ℤ
  addCommGroup := inferInstanceAs (AddCommGroup ℤ)
  parity := n
  rankOne := ⟨LinearEquiv.refl ℤ ℤ⟩

def dimD : Fin 2 × Fin 2 → ℤ := fun s => (s.1.val : ℤ) + (s.2.val : ℤ)

/-- Identity coboundaries on the square `Fin 2 × Fin 2`: the two paths add up to `2`. -/
def orient : StratumOrientationData (Fin 2 × Fin 2) dimD where
  line s := line (dimD s : ZMod 2)
  coboundary _ _ _ _ := LinearEquiv.refl ℤ _
  coboundary_odd s t _ h := by
    show ((dimD t : ℤ) : ZMod 2) = (dimD s : ZMod 2) + 1
    rw [h]
    push_cast
    ring

def SA : StratifiedAtlas Empty (Fin 2 × Fin 2) Unit 0 where
  atlas := atl
  baseStrata :=
    { level := fun x => x.elim
      upper_open := fun _ => isOpen_discrete _
      boundary := ∅
      boundary_downward := fun _ _ _ h => h
      dim := dimD }
  chartLevel _ _ := (0, 0)
  chart_lsc _ s := by
    by_cases h : s ≤ (0, 0) <;> simp [h]
  chart_bd _ := rfl
  chart_inv _ _ _ := rfl
  agree := ⟨Set.ext fun x => x.elim, fun x => x.elim, fun _ _ _ _ _ => rfl⟩
  stratified_lifts _ _ _ _ _ _ hx := (Set.not_mem_empty _ hx).elim
  orientData := orient
  normalCompat :=
    { regOrient := fun _ => zeroOrientation _
      stratumOrient := fun I s => by
        have : IsEmpty ↥(regClosedStratum atl (fun _ _ => ((0, 0) : Fin 2 × Fin 2)) I s) :=
          ⟨fun y => isEmptyElim y.1⟩
        exact zeroOrientation _
      boundaryIso := by
        intro I s t _ _ y
        exact isEmptyElim y.1
      footRegIso := by
        intro I J y
        exact isEmptyElim y
      footStratumIso := by
        intro I J s y
        exact isEmptyElim y.1
      normalIso := by
        intro I s y
        exact isEmptyElim y.1
      normalIso_sections := by
        intro I s K sec v _ x
        exact isEmptyElim x.1
      foot_compat := by
        intro I J s y
        exact isEmptyElim y.1
      diagram_611 := by
        intro I s t _ _ y
        exact isEmptyElim y.1
      boundaryIso_anticomm := by
        intro I s t₁ t₂ w _ _ _ _ _ _ _ _ _ y
        exact isEmptyElim y.1 }

/-- There is no regular point, so no anticommutation is required. -/
theorem anticommute_of_empty_regular : CoboundaryAnticommute SA := by
  rintro s u _ ⟨J, x, hx, -⟩
  exact (Set.not_mem_empty x hx).elim

end Anticommute

end ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression
end
