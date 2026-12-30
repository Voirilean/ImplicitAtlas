import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
Pardon, arXiv:1309.2370v6, Definition 9.2.4: the Gromov × parameter topology on the thickened
moduli spaces is Hausdorff.

For `I ≠ ∅` an isomorphism class is determined by the image `(φ_α, u)(C)` together with the
parameters `(e_α)`, and the images are compact, so distinct images have positive Hausdorff
distance.  For `I = ∅` this is the separatedness of the Gromov neighbourhood bases.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic

/-! ### Compact sets in the Hausdorff topology -/

section Hausdorff

variable {C X : Type} [TopologicalSpace C] [TopologicalSpace X]

/-- For a metric inducing the topology, compact sets at Hausdorff distance zero coincide. -/
theorem eq_of_edist_zero {Y : Type} (m : MetricSpace Y) (t : TopologicalSpace Y)
    (h : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t) {A B : Set Y}
    (hA : @IsCompact Y t A) (hB : @IsCompact Y t B)
    (h0 : letI := m; EMetric.hausdorffEdist A B = 0) : A = B := by
  subst h
  letI := m
  have h' := EMetric.hausdorffEdist_zero_iff_closure_eq_closure.mp h0
  rwa [hA.isClosed.closure_eq, hB.isClosed.closure_eq] at h'

/-- Two distinct compact subsets have disjoint neighbourhoods for the Hausdorff distance. -/
theorem separate_compact (gm : AN.GraphMetric C X) {A B : Set (C × X)} (hA : IsCompact A)
    (hB : IsCompact B) (hne : A ≠ B) :
    ∃ U V : Set (Set (C × X)), IsOpen[gm.hausdorffTopology] U ∧
      IsOpen[gm.hausdorffTopology] V ∧ A ∈ U ∧ B ∈ V ∧ Disjoint U V := by
  have hd : gm.hausdorffEdist A B ≠ 0 := fun h =>
    hne (eq_of_edist_zero gm.metric _ gm.compatible hA hB h)
  letI := gm.setPseudoEMetric
  have hd' : edist A B ≠ 0 := hd
  have hr : (0 : ENNReal) < min (edist A B / 2) 1 :=
    lt_min (ENNReal.half_pos hd') zero_lt_one
  refine ⟨EMetric.ball A (min (edist A B / 2) 1), EMetric.ball B (min (edist A B / 2) 1),
    EMetric.isOpen_ball, EMetric.isOpen_ball, EMetric.mem_ball_self hr,
    EMetric.mem_ball_self hr, ?_⟩
  rw [Set.disjoint_left]
  intro S hSA hSB
  have h1 : edist A S < min (edist A B / 2) 1 := by
    rw [edist_comm]
    exact hSA
  have h := (edist_triangle A S B).trans_lt (ENNReal.add_lt_add h1 hSB)
  exact lt_irrefl _ (h.trans_le
    ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (ENNReal.add_halves _)))

end Hausdorff

/-! ### Thickened maps -/

section Thickened

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

theorem continuous_identification (a : ThickenedMap J β α) (i : ι) : Continuous (a.φ i) := by
  obtain ⟨e, m, σ, κ, hx⟩ := a.identifies i
  have h : a.φ i = fun x => ((α i).family.realise m (κ.hom x)).val := funext hx
  rw [h]
  exact continuous_subtype_val.comp
    (((α i).family.realise m).continuous.comp κ.continuous_hom)

theorem isCompact_image (a : ThickenedMap J β α) : IsCompact a.image := by
  haveI := a.domain.curve.compactSpace_C
  have hu : Continuous a.u :=
    a.domain.curve.isQuotientMap.continuous_iff.2 a.smooth.continuous
  exact isCompact_range ((continuous_pi (continuous_identification a)).prod_mk hu)

theorem isCompact_imageOf (x : ThickenedMapSpace J β α) : IsCompact (imageOf x) := by
  induction x using Quotient.inductionOn with
  | _ a => exact isCompact_image a.1

/-- Relabelling the auxiliary points does not move the first `n` marks. -/
theorem auxIndex_castAdd {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin n) :
    auxIndex n σ (Fin.castAdd r i) = Fin.castAdd r i := by
  rw [← finSumFinEquiv_apply_left, auxIndex_apply]
  rfl

/-- For `I ≠ ∅`, two thickened maps with the same image and parameters are isomorphic. -/
theorem iso_of_image [Nonempty ι] (a b : ThickenedMap J β α) (himg : a.image = b.image)
    (hpar : ∀ i, a.param i = b.param i) : Nonempty (ThickenedMap.Iso a b) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨ea, ma, σa, κa, ha⟩ := a.identifies i₀
  obtain ⟨eb, mb, σb, κb, hb⟩ := b.identifies i₀
  have hpt : ∀ z, ∃ w, (∀ i, b.φ i w = a.φ i z) ∧ b.u w = a.u z := by
    intro z
    have hz : ((fun i => a.φ i z), a.u z) ∈ b.image := himg ▸ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hz
    exact ⟨w, fun i => congrFun (congrArg Prod.fst hw) i, congrArg Prod.snd hw⟩
  have hm : mb = ma := by
    haveI := a.domain.curve.connected
    obtain ⟨z⟩ := (inferInstance : Nonempty a.domain.curve.C)
    obtain ⟨w, hw, -⟩ := hpt z
    have h1 : ((α i₀).family.realise mb (κb.hom w)).val =
        ((α i₀).family.realise ma (κa.hom z)).val :=
      (hb w).symm.trans ((hw i₀).trans (ha z))
    have h2 : (α i₀).family.F.proj ((α i₀).family.realise mb (κb.hom w)).val = mb :=
      ((α i₀).family.realise mb (κb.hom w)).2
    have h3 : (α i₀).family.F.proj ((α i₀).family.realise ma (κa.hom z)).val = ma :=
      ((α i₀).family.realise ma (κa.hom z)).2
    rw [h1, h3] at h2
    exact h2.symm
  subst mb
  have hfib : ∀ z w, b.φ i₀ w = a.φ i₀ z → κb.hom w = κa.hom z := by
    intro z w hw
    apply ((α i₀).family.realise ma).injective
    apply Subtype.ext
    exact (hb w).symm.trans (hw.trans (ha z))
  have hmap : ∀ z, (∀ i, b.φ i (κb.symm.hom (κa.hom z)) = a.φ i z) ∧
      b.u (κb.symm.hom (κa.hom z)) = a.u z := by
    intro z
    obtain ⟨w, hw, hu⟩ := hpt z
    have h : κb.symm.hom (κa.hom z) = w := by
      show κb.hom.symm (κa.hom z) = w
      rw [Equiv.symm_apply_eq]
      exact (hfib z w (hw i₀)).symm
    rw [h]
    exact ⟨hw, hu⟩
  refine ⟨{ hom := { lift := κa.lift.trans κb.symm.lift
                     hom := κa.hom.trans κb.symm.hom
                     hom_ν := ?_
                     hom_mark := ?_ }
            u_eq := fun z => (hmap z).2.symm
            φ_eq := fun i z => ((hmap z).1 i).symm
            param_eq := hpar }⟩
  · intro p
    show κb.symm.hom (κa.hom (a.domain.curve.ν p)) =
      b.domain.curve.ν (κb.symm.lift (κa.lift p))
    exact (congrArg κb.symm.hom (κa.hom_ν p)).trans (κb.symm.hom_ν (κa.lift p))
  · intro i
    show κb.hom.symm (κa.hom (a.domain.mark i)) = b.domain.mark i
    rw [Equiv.symm_apply_eq]
    have hA : κa.hom (Fin.append a.domain.mark _ (Fin.castAdd (α i₀).r i)) =
        ((α i₀).family.obj ma).val.mark (auxIndex n σa (Fin.castAdd (α i₀).r i)) :=
      κa.hom_mark (Fin.castAdd (α i₀).r i)
    have hB : κb.hom (Fin.append b.domain.mark _ (Fin.castAdd (α i₀).r i)) =
        ((α i₀).family.obj ma).val.mark (auxIndex n σb (Fin.castAdd (α i₀).r i)) :=
      κb.hom_mark (Fin.castAdd (α i₀).r i)
    rw [Fin.append_left, auxIndex_castAdd] at hA hB
    exact hA.trans hB.symm

/-- For `I ≠ ∅` the image together with the parameters determines the isomorphism class. -/
theorem pair_injective [Nonempty ι] :
    Function.Injective (fun x : ThickenedMapSpace J β α => (imageOf x, sAll x)) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      exact Quotient.sound (s := thickenedSetoid J β α)
        (iso_of_image a.1 b.1 (congrArg Prod.fst h)
          (fun i => congrFun (congrArg Prod.snd h) i))

omit [Fintype ι] in
theorem t2_param (α : ι → ThickeningDatum g n atlas J) : @T2Space _ (paramTopology α) := by
  letI : ∀ i, TopologicalSpace (α i).E := fun i => moduleTopology ℝ (α i).E
  have h : ∀ i, T2Space (α i).E := fun i => by
    haveI : IsModuleTopology ℝ (α i).E := ⟨rfl⟩
    exact T2Space.of_injective_continuous (α i).obstruction.coords.injective
      (IsModuleTopology.continuous_of_linearMap (α i).obstruction.coords.toLinearMap)
  exact Pi.t2Space

theorem t2_thickened [Nonempty ι] (gm : AN.GraphMetric (∀ i, (α i).C) X) :
    @T2Space _ (thickenedTopology (β := β) (α := α) gm) := by
  have h1 : thickenedTopology (β := β) (α := α) gm ≤
      TopologicalSpace.induced imageOf gm.hausdorffTopology := inf_le_left
  have h2 : thickenedTopology (β := β) (α := α) gm ≤
      TopologicalSpace.induced sAll (paramTopology α) := inf_le_right
  letI := thickenedTopology (β := β) (α := α) gm
  refine ⟨fun x y hxy => ?_⟩
  by_cases hs : sAll x = sAll y
  · have himg : imageOf x ≠ imageOf y := fun h => hxy (pair_injective (Prod.ext h hs))
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ :=
      separate_compact gm (isCompact_imageOf x) (isCompact_imageOf y) himg
    have hU' : IsOpen[TopologicalSpace.induced imageOf gm.hausdorffTopology]
        (imageOf (J := J) (β := β) (α := α) ⁻¹' U) := ⟨U, hU, rfl⟩
    have hV' : IsOpen[TopologicalSpace.induced imageOf gm.hausdorffTopology]
        (imageOf (J := J) (β := β) (α := α) ⁻¹' V) := ⟨V, hV, rfl⟩
    exact ⟨_, _, h1 _ hU', h1 _ hV', hx, hy, hUV.preimage _⟩
  · letI := paramTopology α
    haveI := t2_param α
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hs
    have hU' : IsOpen[TopologicalSpace.induced sAll (paramTopology α)]
        (sAll (J := J) (β := β) (α := α) ⁻¹' U) := ⟨U, hU, rfl⟩
    have hV' : IsOpen[TopologicalSpace.induced sAll (paramTopology α)]
        (sAll (J := J) (β := β) (α := α) ⁻¹' V) := ⟨V, hV, rfl⟩
    exact ⟨_, _, h2 _ hU', h2 _ hV', hx, hy, hUV.preimage _⟩

/-- Any topology allowed by Def. 9.2.4 is Hausdorff, for every index set. -/
theorem t2_of_topologyFor (D : GraphMetrics X) (hD : D.DMCompatible)
    (hre : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (τ : TopologicalSpace (ThickenedMapSpace J β α)) (hτ : Vertical.TopologyFor D τ) :
    @T2Space _ τ := by
  cases isEmpty_or_nonempty ι with
  | inr h =>
    obtain ⟨gm, rfl⟩ := hτ.1 h
    exact t2_thickened gm
  | inl h =>
    have hp := hτ.2 h
    have hsep := ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic.proved W D hD hre J β g n
    have hT : @T2Space _ (TopologicalSpace.coinduced
        (emptyEquiv (J := J) (β := β) (α := α)) τ) := by
      letI := TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ
      refine ⟨fun x y hxy => ?_⟩
      obtain ⟨U, hU, V, hV, hUV⟩ := hsep x y hxy
      obtain ⟨a, hax, ρ, ε, hε, rfl⟩ := hU
      obtain ⟨b, hby, σ, δ, hδ, rfl⟩ := hV
      have hx := (hp a ρ _).mpr ⟨ε, hε, subset_rfl⟩
      have hy := (hp b σ _).mpr ⟨δ, hδ, subset_rfl⟩
      rw [hax] at hx
      rw [hby] at hy
      exact ⟨_, _, isOpen_interior, isOpen_interior, hx, hy,
        hUV.mono interior_subset interior_subset⟩
    letI := τ
    letI := TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ
    exact T2Space.of_injective_continuous
      (emptyEquiv (J := J) (β := β) (α := α)).injective continuous_coinduced_rng

end Thickened

theorem proved :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι] [Nonempty ι]
      (α : ι → ThickeningDatum g n atlas J) (gm : AN.GraphMetric (∀ i, (α i).C) X),
      Function.Injective (fun x : ThickenedMapSpace J β α => (imageOf x, sAll x)) ∧
        @T2Space _ (thickenedTopology (β := β) (α := α) gm)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
        letI := D.curves.curves g (n+r)
        Continuous (DM.reorderClass (g := g) (n := n) σ)) →
      ∀ (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        ∀ I : Finset Idx, @T2Space _ (chartTop data β hs τ I)) := by
  refine ⟨?_, ?_⟩
  · intro V _ _ X _ _ W atlas J β g n ι _ _ α gm
    exact ⟨pair_injective, t2_thickened gm⟩
  · intro V _ _ X _ _ W D hD hre atlas J β g n Idx _ data hs τ hτ I
    have h := t2_of_topologyFor D hD hre (τ I) (hτ I)
    letI := τ I
    letI := chartTop data β hs τ I
    exact T2Space.of_injective_continuous (chartPt data β hs I).injective continuous_induced_dom

end ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic

end
