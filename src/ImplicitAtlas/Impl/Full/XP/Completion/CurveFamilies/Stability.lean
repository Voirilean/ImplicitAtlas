import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Stability
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.WellDefined
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Injectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity

/-! Pardon, Definition 9.1.1. Extension of the component argument in
GW.GromovBubbling.Marks.Stability (lines 104–143, 202–230, 246–312,
357–396) to stable types with no markings. A component with no special
point is necessarily the entire smooth curve. Its genus is at least two,
so finite_fixing applies also to the empty special set. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g m : ℕ} (A : MarkedCurve g m)

theorem unmarked_whole (K : ConnectedComponents A.curve.N)
    (hne : specialOn A K = ∅) : E A K = univ := by
  have hbranch : ∀ x ∈ E A K, x ∉ A.curve.branchPoints := by
    intro x hx hb
    exact Set.eq_empty_iff_forall_not_mem.mp hne x ⟨hx, Or.inl hb⟩
  have hpre : A.curve.ν ⁻¹' (A.curve.ν '' E A K) = E A K := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      by_contra hx
      exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
    · exact fun hx => ⟨x, hx, rfl⟩
  have hopen : IsOpen (A.curve.ν '' E A K) := by
    exact (Topology.IsQuotientMap.isOpen_preimage A.curve.isQuotientMap).mp
      (by rw [hpre]; exact (isClopen_E A K).2)
  have hclosed : IsClosed (A.curve.ν '' E A K) := by
    haveI := A.curve.t2Space_C
    exact ((isClopen_E A K).1.isCompact.image A.curve.isQuotientMap.continuous).isClosed
  haveI := A.curve.connected
  have himguniv : A.curve.ν '' E A K = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ((E_nonempty A K).image A.curve.ν)
  rw [himguniv, preimage_univ] at hpre
  exact hpre.symm

theorem condition (hm : stableRange g m) (K : ConnectedComponents A.curve.N)
    (h : ¬ unstableRational A K) :
    2 < 2 * A.curve.componentGenus K + (specialOn A K).ncard := by
  classical
  have hfin := specialOn_finite A K
  by_cases hne : (specialOn A K).Nonempty
  · have hpos := (Set.ncard_pos hfin).mpr hne
    have h0 : A.curve.componentGenus K = 0 → ¬ (specialOn A K).ncard ≤ 2 :=
      fun hK hle => h ⟨hK, hfin, hle⟩
    omega
  have hm0 : m = 0 := by
    by_contra hpos
    exact hne (specialOn_nonempty_of_pos A (by omega) K)
  have hE := unmarked_whole A K (Set.not_nonempty_iff_eq_empty.mp hne)
  have hall : ∀ x : A.curve.N, ConnectedComponents.mk x = K := by
    intro x
    change x ∈ E A K
    rw [hE]
    exact mem_univ x
  haveI : Unique (ConnectedComponents A.curve.N) :=
    ⟨⟨K⟩, fun L => by obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe L; exact hall x⟩
  have hnodes : A.curve.nodes = ∅ := by
    refine Set.eq_empty_iff_forall_not_mem.mpr ?_
    rintro c ⟨x, y, hxy, hx, hy⟩
    exact hne ⟨x, hall x, Or.inl ⟨y, hxy, hx.trans hy.symm⟩⟩
  have hgen := A.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents NodalCurve.numNodes at hgen
  rw [hnodes, Set.ncard_empty, finsum_eq_sum_of_fintype, Fintype.sum_unique,
    Nat.card_eq_fintype_card, Fintype.card_unique] at hgen
  rw [Subsingleton.elim (default : ConnectedComponents A.curve.N) K] at hgen
  unfold stableRange at hm
  omega

/-- Finitely many automorphisms of a component fixing its special points pointwise. -/
theorem componentStabilizer (hm : stableRange g m) (K : ConnectedComponents A.curve.N)
    (hK : ¬ unstableRational A K)
    [CompactSpace (compOpen A K)] [ConnectedSpace (compOpen A K)] :
    Set.Finite {e : (compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen A K) |
      ∀ s ∈ (specialSet_finite A K).toFinset, e s = s} := by
  have hcond := condition A hm K hK
  have hcard : (specialSet_finite A K).toFinset.card = (specialOn A K).ncard := by
    rw [← specialSet_ncard A K]
    exact (Set.ncard_eq_toFinset_card _ (specialSet_finite A K)).symm
  refine finite_fixing (compOpen A K) (specialSet_finite A K).toFinset ?_
  have hfr : Module.finrank ℚ (VFC.HQ 1 (compOpen A K)) / 2 = A.curve.componentGenus K := rfl
  rw [hfr, hcard]
  exact hcond

theorem preserves (K : ConnectedComponents A.curve.N)
    {M : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N}
    (hM : ∀ x ∈ bad A, M x = x) :
    ∀ x ∈ compOpen A K, M x ∈ compOpen A K := by
  intro x hx
  by_cases hn : (specialOn A K).Nonempty
  · obtain ⟨s, hs⟩ := hn
    have hsE : s ∈ (compOpen A K : Set A.curve.N) := by
      show s ∈ E A K
      exact hs.1
    have hfixs : M s = s := hM s (specialOn_subset_bad A K hs)
    have hEeq : (compOpen A K : Set A.curve.N) = connectedComponent s := by
      rw [compOpen_coe A K]
      exact E_eq_component A K hs.1
    have hpre : IsPreconnected (M '' (compOpen A K : Set A.curve.N)) := by
      rw [hEeq]
      exact (isConnected_connectedComponent (x := s)).isPreconnected.image M
        M.continuous.continuousOn
    have hsmem : M s ∈ M '' (compOpen A K : Set A.curve.N) := ⟨s, hsE, rfl⟩
    have hsub := hpre.subset_connectedComponent hsmem
    rw [hfixs, ← hEeq] at hsub
    exact hsub ⟨x, hx, rfl⟩
  · change M x ∈ E A K
    rw [unmarked_whole A K (Set.not_nonempty_iff_eq_empty.mp hn)]
    exact mem_univ _
    
theorem finiteFixBad (hm : stableRange g m) (hno : ∀ K, ¬ unstableRational A K) :
    (FixBad A).Finite := by
  classical
  haveI : LocallyConnectedSpace A.curve.N := ChartedSpace.locallyConnectedSpace ℂ A.curve.N
  haveI hfin : Finite (ConnectedComponents A.curve.N) :=
    finite_connectedComponents A.curve.N
  let FK (K : ConnectedComponents A.curve.N) :=
    {e : (compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen A K) //
      ∀ s ∈ (specialSet_finite A K).toFinset, e s = s}
  have hFK (K : ConnectedComponents A.curve.N) : Finite (FK K) := by
    haveI : CompactSpace (compOpen A K) := compOpen_compactSpace A K
    haveI : ConnectedSpace (compOpen A K) := compOpen_connectedSpace A K
    exact (componentStabilizer A hm K (hno K)).to_subtype
  let toTuple : FixBad A → (∀ K, FK K) := fun M K =>
    ⟨diffeoRestrict M.1 (compOpen A K)
        (preserves A K M.2)
        (preserves A K (symm_fix_of_fix A M.2)),
     by
       intro s hs
       have hsmem : (s : A.curve.N) ∈ specialOn A K :=
         (Set.Finite.mem_toFinset (specialSet_finite A K)).mp hs
       apply Subtype.ext
       change M.1 s.1 = s.1
       exact M.2 s.1 (specialOn_subset_bad A K hsmem)⟩
  have hinj : Function.Injective toTuple := by
    intro M N hMN
    apply Subtype.ext
    apply Diffeomorph.ext
    intro x
    let K : ConnectedComponents A.curve.N := ConnectedComponents.mk x
    have hxK : x ∈ (compOpen A K : Set A.curve.N) := by
      show x ∈ E A K
      rfl
    have hK := congrArg (fun f : (∀ K, FK K) => f K) hMN
    have hfun : ((toTuple M K).1) ⟨x, hxK⟩ = ((toTuple N K).1) ⟨x, hxK⟩ :=
      congrArg (fun e : FK K => (e.1 ⟨x, hxK⟩ : compOpen A K)) hK
    have h2 := congrArg (fun z : compOpen A K => (z : A.curve.N)) hfun
    change M.1 x = N.1 x
    exact h2
  haveI : Finite (FixBad A) := Finite.of_injective toTuple hinj
  exact Set.finite_coe_iff.mpr this

theorem finiteIso (hm : stableRange g m) (hno : ∀ K, ¬ unstableRational A K) :
    Finite (MarkedCurve.Iso A A) := by
  classical
  haveI hbad : Finite (bad A) := (finite_bad A).to_subtype
  haveI : Fintype (bad A) := Fintype.ofFinite _
  haveI : Finite ((bad A) → (bad A)) := inferInstance
  refine finite_of_finite_fibers (isoBad A) (fun f => ?_)
  by_cases hne : Nonempty {e : MarkedCurve.Iso A A // isoBad A e = f}
  · let e₀' := Classical.choice hne
    let e₀ : MarkedCurve.Iso A A := e₀'.1
    have he₀ : isoBad A e₀ = f := e₀'.2
    let Φ : {e : MarkedCurve.Iso A A // isoBad A e = f} → FixBad A :=
      fun e => ⟨e.1.lift.trans e₀.lift.symm, by
        intro x hx
        have hx' : isoBad A e.1 ⟨x, hx⟩ = isoBad A e₀ ⟨x, hx⟩ := by
          rw [e.2, he₀]
        have hval : e.1.lift x = e₀.lift x := congrArg Subtype.val hx'
        change e₀.lift.symm (e.1.lift x) = x
        rw [hval]
        exact e₀.lift.symm_apply_apply x⟩
    have hΦ : Function.Injective Φ := by
      intro e e' h
      have hM := congrArg Subtype.val h
      apply Subtype.ext
      apply MarkedCurve.Iso.ext
      intro x
      have h1 := congrArg (fun M : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N =>
        M.trans e₀.lift) hM
      have h2 := congrArg (fun M : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N => M x) h1
      simpa [Φ, Diffeomorph.coe_trans, Diffeomorph.symm_apply_apply] using h2
    haveI : Finite (FixBad A) := (finiteFixBad A hm hno).to_subtype
    exact Finite.of_injective Φ hΦ
  · rw [not_nonempty_iff] at hne
    haveI : IsEmpty {e : MarkedCurve.Iso A A // isoBad A e = f} := hne
    infer_instance

theorem stableCriterion (hm : stableRange g m) (hno : ∀ K, ¬ unstableRational A K) :
    IsStable (markedRelation g m) A := by
  haveI : Finite (MarkedCurve.Aut A) := finiteIso A hm hno
  exact Finite.of_surjective (autToMarkedAut g m A) (autToMarkedAut_surjective g m A)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
