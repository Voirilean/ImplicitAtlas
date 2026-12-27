import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.CurveIsomorphismClasses.Basic
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Stable

/-!
# Stabilizing marked domains by extra marks

This file proves the curve-theoretic facts needed for the Deligne--Mumford step of
Gromov compactness (McDuff--Salamon, Theorem 5.3.1):

* a nodal marked curve in the stable range with no unstable rational component is stable;
* adding marks to every unstable rational component kills all instability;
* a curve with at most `M` unstable components admits a stable marking with at most `3 * M`
  additional marks.

The hard analytic input is `finite_fixing` (finiteness of the biholomorphisms of a compact
connected Riemann surface fixing a finite set with `2 g + |S| > 2`).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks

/-! ### Smoothness into open subsets -/

section OpenSmooth

variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- A smooth self-map of `N` that preserves an open set is smooth as a self-map of the
open set. -/
theorem contMDiff_into_opens (U : TopologicalSpace.Opens N) (f : N → N)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (h : ∀ x ∈ U, f x ∈ U) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : U => (⟨f x, h x x.2⟩ : U)) := by
  intro x
  set g : U → U := fun z => ⟨f z, h z z.2⟩ with hg
  rw [contMDiffAt_iff]
  constructor
  · exact ((hf.continuous.comp continuous_subtype_val).subtype_mk
      (fun z : U => h z z.2)).continuousAt
  · rw [show Set.range (𝓘(ℂ, ℂ) : ℂ → ℂ) = Set.univ by simp [modelWithCornersSelf]]
    rw [contDiffWithinAt_univ]
    have hx0 := (contMDiffAt_iff.mp (hf x.1)).2
    rw [show Set.range (𝓘(ℂ, ℂ) : ℂ → ℂ) = Set.univ by simp [modelWithCornersSelf]] at hx0
    rw [contDiffWithinAt_univ] at hx0
    have hev := Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℂ) U (x := x)
    have hcenter : (extChartAt 𝓘(ℂ, ℂ) x) x = chartAt ℂ (x.1) (x.1) := by
      simp only [extChartAt]
      rfl
    have hF : (fun t : ℂ => (extChartAt 𝓘(ℂ, ℂ) (g x) (g ((extChartAt 𝓘(ℂ, ℂ) x).symm t)) : ℂ))
        =ᶠ[𝓝 ((extChartAt 𝓘(ℂ, ℂ) x) x)]
        (fun t : ℂ => (extChartAt 𝓘(ℂ, ℂ) (f x.1) (f ((extChartAt 𝓘(ℂ, ℂ) x.1).symm t)) : ℂ)) := by
      rw [hcenter]
      filter_upwards [hev] with t ht
      have hz' : (((chartAt ℂ x).symm t : U) : N) = (chartAt ℂ (x.1)).symm t := by
        simpa [Function.comp_apply] using ht.symm
      simp [extChartAt]
      simp only [hg]
      simp only [hz']
      rfl
    exact hx0.congr_of_eventuallyEq hF

/-- Restriction of a diffeomorphism to a preserved open subset. -/
def diffeoRestrict (f : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N) (U : TopologicalSpace.Opens N)
    (hf : ∀ x ∈ U, f x ∈ U) (hfs : ∀ x ∈ U, f.symm x ∈ U) :
    U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U where
  toFun := fun x => ⟨f x, hf x x.2⟩
  invFun := fun x => ⟨f.symm x, hfs x x.2⟩
  left_inv := fun x => by
    apply Subtype.ext
    exact f.symm_apply_apply x.1
  right_inv := fun x => by
    apply Subtype.ext
    exact f.apply_symm_apply x.1
  contMDiff_toFun := contMDiff_into_opens U f f.contMDiff hf
  contMDiff_invFun := contMDiff_into_opens U f.symm f.symm.contMDiff hfs

end OpenSmooth

/-! ### The finite special set of a component -/

section CurveMarks

variable {g m : ℕ} (A : MarkedCurve g m)

theorem specialOn_subset_bad (K : ConnectedComponents A.curve.N) :
    specialOn A K ⊆ bad A := fun _ hx => hx.2

theorem specialOn_finite (K : ConnectedComponents A.curve.N) : (specialOn A K).Finite :=
  (finite_bad A).subset (specialOn_subset_bad A K)

/-- In the presence of at least one mark, every component of the normalization contains a
special point: if a component avoided all nodes and marks, connectedness of `C` forces it to
be the whole normalization. -/
theorem specialOn_nonempty_of_pos (hm : 0 < m) (K : ConnectedComponents A.curve.N) :
    (specialOn A K).Nonempty := by
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hbranch : ∀ x ∈ E A K, x ∉ A.curve.branchPoints := by
    intro x hx hb
    exact Set.eq_empty_iff_forall_not_mem.mp hne x ⟨hx, Or.inl hb⟩
  have hmarks : ∀ x ∈ E A K, A.curve.ν x ∉ Set.range A.mark := by
    intro x hx hm'
    exact Set.eq_empty_iff_forall_not_mem.mp hne x ⟨hx, Or.inr hm'⟩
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
  have hE : E A K = Set.univ := by
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      have hx' : A.curve.ν x ∈ A.curve.ν '' E A K := by rw [himguniv]; exact Set.mem_univ _
      obtain ⟨y, hy, hyx⟩ := hx'
      by_contra hx
      exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
  let i : Fin m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := A.curve.ν_surjective (A.mark i)
  have hxE : x ∈ E A K := by rw [hE]; exact Set.mem_univ x
  exact Set.eq_empty_iff_forall_not_mem.mp hne x ⟨hxE, Or.inr ⟨i, hx.symm⟩⟩

end CurveMarks

/-! ### Componentwise finiteness of automorphisms -/

section FixBad

variable {g m : ℕ} (A : MarkedCurve g m)

/-- The normalization component `K` as an open subset. -/
def compOpen (K : ConnectedComponents A.curve.N) : TopologicalSpace.Opens A.curve.N :=
  ⟨ConnectedComponents.mk ⁻¹' {K}, by
    simpa [E] using (isClopen_E A K).2⟩

theorem compOpen_coe (K : ConnectedComponents A.curve.N) :
    (compOpen A K : Set A.curve.N) = E A K := by
  ext x
  simp [compOpen, E]

theorem compOpen_compactSpace [CompactSpace A.curve.N] (K : ConnectedComponents A.curve.N) :
    CompactSpace (compOpen A K) := by
  have hE : IsCompact (E A K) := (isClopen_E A K).1.isCompact
  exact isCompact_iff_compactSpace.mp hE

theorem compOpen_connectedSpace (K : ConnectedComponents A.curve.N) :
    ConnectedSpace (compOpen A K) := by
  obtain ⟨x, hx⟩ := E_nonempty A K
  have h : IsConnected (E A K) := by
    rw [E_eq_component A K hx]
    exact isConnected_connectedComponent
  have h' : IsConnected (E A K) := h
  exact isConnected_iff_connectedSpace.1 (by
    show IsConnected (compOpen A K : Set A.curve.N)
    rw [compOpen_coe A K]
    exact h')

/-- The finite set of special points lying on a component. -/
def specialSet (K : ConnectedComponents A.curve.N) : Set (compOpen A K) :=
  {x | (x : A.curve.N) ∈ specialOn A K}

theorem specialSet_finite (K : ConnectedComponents A.curve.N) : (specialSet A K).Finite :=
  (specialOn_finite A K).preimage Subtype.val_injective.injOn

theorem specialSet_ncard (K : ConnectedComponents A.curve.N) :
    (specialSet A K).ncard = (specialOn A K).ncard := by
  have himg : Subtype.val '' specialSet A K = specialOn A K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxE : x ∈ E A K := hx.1
      exact ⟨⟨x, by show x ∈ (compOpen A K : Set A.curve.N); rw [compOpen_coe A K]; exact hxE⟩, hx, rfl⟩
  have h1 : (Subtype.val '' specialSet A K).ncard = (specialSet A K).ncard :=
    Set.ncard_image_of_injOn (f := Subtype.val) Subtype.val_injective.injOn
  rw [himg] at h1
  exact h1.symm

theorem component_condition (hm : 0 < m) (K : ConnectedComponents A.curve.N)
    (h : ¬ unstableRational A K) :
    2 < 2 * A.curve.componentGenus K + (specialOn A K).ncard := by
  have hfin := specialOn_finite A K
  have hne := specialOn_nonempty_of_pos A hm K
  have hpos : 0 < (specialOn A K).ncard := by
    rw [Set.ncard_pos hfin]
    exact hne
  unfold unstableRational at h
  by_cases hg : A.curve.componentGenus K = 0
  · have hle : ¬ (specialOn A K).ncard ≤ 2 := fun hle => h ⟨hg, hfin, hle⟩
    omega
  · have hg1 : 1 ≤ A.curve.componentGenus K := Nat.one_le_iff_ne_zero.mpr hg
    omega

/-- Finitely many automorphisms of a component fixing its special points pointwise. -/
theorem finite_component_stabilizer (hm : 0 < m) (K : ConnectedComponents A.curve.N)
    (hK : ¬ unstableRational A K)
    [CompactSpace (compOpen A K)] [ConnectedSpace (compOpen A K)] :
    Set.Finite {e : (compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen A K) |
      ∀ s ∈ (specialSet_finite A K).toFinset, e s = s} := by
  have hcond := component_condition A hm K hK
  have hcard : (specialSet_finite A K).toFinset.card = (specialOn A K).ncard := by
    rw [← specialSet_ncard A K]
    exact (Set.ncard_eq_toFinset_card _ (specialSet_finite A K)).symm
  refine finite_fixing (compOpen A K) (specialSet_finite A K).toFinset ?_
  have hfr : Module.finrank ℚ (VFC.HQ 1 (compOpen A K)) / 2 = A.curve.componentGenus K := rfl
  rw [hfr, hcard]
  exact hcond

end FixBad

/-! ### Diffeomorphisms fixing the bad set -/

section FixBadFinite

variable {g m : ℕ} (A : MarkedCurve g m)

theorem symm_fix_of_fix {M : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N}
    (hM : ∀ x ∈ bad A, M x = x) : ∀ x ∈ bad A, M.symm x = x := by
  intro x hx
  have h := congrArg M.symm (hM x hx)
  simpa using h.symm

theorem mapsTo_compOpen (hm : 0 < m) (K : ConnectedComponents A.curve.N)
    {M : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N}
    (hM : ∀ x ∈ bad A, M x = x) :
    ∀ x ∈ compOpen A K, M x ∈ compOpen A K := by
  intro x hx
  obtain ⟨s, hs⟩ := specialOn_nonempty_of_pos A hm K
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

/-- The set of ambient diffeomorphisms of the normalization fixing every bad point. -/
def FixBad (A : MarkedCurve g m) : Set (A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N) :=
  {M | ∀ x ∈ bad A, M x = x}

theorem fixBad_finite (hm : 0 < m) (hno : ∀ K, ¬ unstableRational A K) :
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
    exact (finite_component_stabilizer A hm K (hno K)).to_subtype
  let toTuple : FixBad A → (∀ K, FK K) := fun M K =>
    ⟨diffeoRestrict M.1 (compOpen A K)
        (mapsTo_compOpen A hm K M.2)
        (mapsTo_compOpen A hm K (symm_fix_of_fix A M.2)),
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

end FixBadFinite

/-! ### Finiteness of the automorphism group from componentwise finiteness -/

section StableCriterion

variable {g m : ℕ} (A : MarkedCurve g m)

theorem iso_lift_mapsTo_bad (e : MarkedCurve.Iso A A) :
    Set.MapsTo e.lift (bad A) (bad A) := by
  intro x hx
  rcases hx with h | ⟨i, hi⟩
  · left
    obtain ⟨y, hne, hxy⟩ := h
    refine ⟨e.lift y, fun h' => hne (e.lift.toEquiv.injective h'), ?_⟩
    calc A.curve.ν (e.lift x) = e.hom (A.curve.ν x) := (e.hom_ν x).symm
      _ = e.hom (A.curve.ν y) := by rw [hxy]
      _ = A.curve.ν (e.lift y) := e.hom_ν y
  · right
    have hi' : A.mark i = A.curve.ν x := hi
    have hfix : e.hom (A.curve.ν x) = A.curve.ν x := by
      rw [← hi']
      exact e.hom_mark i
    refine ⟨i, ?_⟩
    calc A.mark i = A.curve.ν x := hi'
      _ = e.hom (A.curve.ν x) := hfix.symm
      _ = A.curve.ν (e.lift x) := e.hom_ν x

theorem finite_of_finite_fibers {α β : Type*} [Finite β] (f : α → β)
    (hf : ∀ b, Finite {a : α // f a = b}) : Finite α := by
  classical
  haveI : ∀ b : β, Fintype {a : α // f a = b} := fun b => Fintype.ofFinite _
  haveI : Fintype β := Fintype.ofFinite β
  let g : α → Σ b : β, {a : α // f a = b} := fun a => ⟨f a, a, rfl⟩
  have hg : Function.Injective g := by
    intro x y h
    exact congrArg (fun p : Σ b : β, {a : α // f a = b} => (p.2 : α)) h
  exact Finite.of_injective g hg

/-- The restriction of the lift of a marked automorphism to the finite bad set. -/
def isoBad (e : MarkedCurve.Iso A A) : (bad A) → (bad A) :=
  fun x => ⟨e.lift x.1, iso_lift_mapsTo_bad A e (x := x.1) x.2⟩

theorem finite_iso_of_noUnstable (hm : 0 < m) (hno : ∀ K, ¬ unstableRational A K) :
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
    haveI : Finite (FixBad A) := (fixBad_finite A hm hno).to_subtype
    exact Finite.of_injective Φ hΦ
  · rw [not_nonempty_iff] at hne
    haveI : IsEmpty {e : MarkedCurve.Iso A A // isoBad A e = f} := hne
    infer_instance

theorem stable_of_noUnstable (hm : 0 < m) (hno : ∀ K, ¬ unstableRational A K) :
    IsStable (markedRelation g m) A := by
  haveI : Finite (MarkedCurve.Aut A) := finite_iso_of_noUnstable A hm hno
  exact Finite.of_surjective (autToMarkedAut g m A) (autToMarkedAut_surjective g m A)

end StableCriterion

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
