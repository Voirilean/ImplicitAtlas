import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Incidence
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Stability
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Stable

/-!
# Unstable Component Detection for Minimal Stabilizers (`UnstableComp`)

Removing one mark `j₀` from a minimal stabilizer `stab : Stabilizer a` leaves the component `K`
containing `z₀` (with `ν z₀ = stab.y j₀`) either:
1. an unstable rational component (`g(K) = 0`, `|specialOn A' K| ≤ 2`), or
2. a genus-1 curve with no other special points (`g(K) = 1`, `specialOn A' K = ∅`,
   `E A' K = univ`, and `¬ IsStable A'`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Removing `j₀` from a minimal stabilizer leaves the component `K` of `z₀` either an
unstable rational component (`g(K) = 0, |specialOn A' K| ≤ 2`) or a genus-1 curve with
no other special points (`g(K) = 1, specialOn A' K = ∅, E A' K = univ`). -/
theorem unstable_component_of_minimal {a : ThickenedMap J β α} (stab : Stabilizer a)
    (j₀ : Fin stab.ℓ) (z₀ : a.domain.curve.N) (hz₀ : a.domain.curve.ν z₀ = stab.y j₀) :
    let m := stab.ℓ - 1
    let hℓ : m + 1 = stab.ℓ := by have := j₀.isLt; omega
    let emb : Fin m ↪ Fin stab.ℓ :=
      ⟨fun j => ((j₀.cast hℓ.symm).succAbove j).cast hℓ, fun _ _ h =>
        (j₀.cast hℓ.symm).succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
    let y' : Fin m → a.domain.curve.C := fun j => stab.y (emb j)
    ∃ hy' : legalMarks a.domain.curve.ν (Sum.elim a.domain.mark y' ∘ finSumFinEquiv.symm),
      let A' := addMarks a.domain m y' hy'
      let K : ConnectedComponents A'.curve.N := ConnectedComponents.mk z₀
      (A'.curve.componentGenus K = 0 ∧ (specialOn A' K).ncard ≤ 2) ∨
      (A'.curve.componentGenus K = 1 ∧ specialOn A' K = ∅ ∧ E A' K = Set.univ ∧
        ¬ IsStable (markedRelation g (n + m)) A') := by
  classical
  set m := stab.ℓ - 1 with hm_def
  have hℓ : m + 1 = stab.ℓ := by have := j₀.isLt; omega
  let emb : Fin m ↪ Fin stab.ℓ :=
    ⟨fun j => ((j₀.cast hℓ.symm).succAbove j).cast hℓ, fun _ _ h =>
      (j₀.cast hℓ.symm).succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let y' : Fin m → a.domain.curve.C := fun j => stab.y (emb j)
  have hy' : legalMarks a.domain.curve.ν (Sum.elim a.domain.mark y' ∘ finSumFinEquiv.symm) := by
    let incl : Fin (n + m) ↪ Fin (n + stab.ℓ) :=
      finSumFinEquiv.symm.toEmbedding.trans
        ((Function.Embedding.refl (Fin n)).sumMap emb |>.trans finSumFinEquiv.toEmbedding)
    have hcomp : Sum.elim a.domain.mark y' ∘ finSumFinEquiv.symm =
        (Sum.elim a.domain.mark stab.y ∘ finSumFinEquiv.symm) ∘ incl := by
      funext idx
      induction idx using Fin.addCases with
      | left l =>
        simp [incl, Function.Embedding.sumMap, ← finSumFinEquiv_apply_left]
      | right r =>
        simp [incl, y', Function.Embedding.sumMap, ← finSumFinEquiv_apply_right]
    rw [hcomp]
    exact ⟨stab.legal.1.comp incl.injective, fun idx => stab.legal.2 (incl idx)⟩
  refine ⟨hy', ?_⟩
  set A' := addMarks a.domain m y' hy'
  set A_full := addMarks a.domain stab.ℓ stab.y stab.legal
  set K : ConnectedComponents A'.curve.N := ConnectedComponents.mk z₀
  have hnot_stab : ¬ IsStable (markedRelation g (n + m)) A' := by
    intro hs
    have hmin := stab.minimal m y' ⟨fun j => stab.hits (emb j), hy', hs⟩
    omega
  have hno_other : ∀ K₁ : ConnectedComponents A'.curve.N, K₁ ≠ K → ¬ unstableRational A' K₁ := by
    intro K₁ hne
    have hspec : specialOn A' K₁ = specialOn A_full K₁ := by
      ext z
      refine and_congr_right fun hzK₁ => or_congr_right ?_
      constructor
      · rintro ⟨idx, hidx⟩
        induction idx using Fin.addCases with
        | left l =>
          refine ⟨Fin.castAdd stab.ℓ l, ?_⟩
          have h1 : A'.mark (Fin.castAdd m l) = a.domain.mark l := by
            rw [← finSumFinEquiv_apply_left]; simp [A', addMarks]
          have h2 : A_full.mark (Fin.castAdd stab.ℓ l) = a.domain.mark l := by
            rw [← finSumFinEquiv_apply_left]; simp [A_full, addMarks]
          rwa [h2, ← h1]
        | right r =>
          refine ⟨Fin.natAdd n (emb r), ?_⟩
          have h1 : A'.mark (Fin.natAdd n r) = y' r := by
            rw [← finSumFinEquiv_apply_right]; simp [A', addMarks]
          have h2 : A_full.mark (Fin.natAdd n (emb r)) = stab.y (emb r) := by
            rw [← finSumFinEquiv_apply_right]; simp [A_full, addMarks]
          rw [h2]; exact h1.symm.trans hidx
      · rintro ⟨idx, hidx⟩
        induction idx using Fin.addCases with
        | left l =>
          refine ⟨Fin.castAdd m l, ?_⟩
          have h1 : A'.mark (Fin.castAdd m l) = a.domain.mark l := by
            rw [← finSumFinEquiv_apply_left]; simp [A', addMarks]
          have h2 : A_full.mark (Fin.castAdd stab.ℓ l) = a.domain.mark l := by
            rw [← finSumFinEquiv_apply_left]; simp [A_full, addMarks]
          rwa [h1, ← h2]
        | right r =>
          have hr_ne : r ≠ j₀ := by
            intro hr
            have h2 : A_full.mark (Fin.natAdd n r) = stab.y j₀ := by
              rw [hr, ← finSumFinEquiv_apply_right]; simp [A_full, addMarks]
            rw [h2, ← hz₀] at hidx
            have hzz : z = z₀ := by
              by_contra hzz
              exact stab.legal.2 (Fin.natAdd n j₀) (by
                have : (Sum.elim a.domain.mark stab.y ∘ finSumFinEquiv.symm)
                    (Fin.natAdd n j₀) = stab.y j₀ := by
                  rw [← finSumFinEquiv_apply_right]; simp
                rw [this]
                exact ⟨z₀, z, Ne.symm hzz, hz₀, hidx.symm.trans hz₀⟩)
            exact hne (by rw [← hzK₁, hzz])
          have hr_ne' : r.cast hℓ.symm ≠ j₀.cast hℓ.symm := fun h =>
            hr_ne (Fin.ext (by simpa using congrArg Fin.val h))
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hr_ne'
          have hemb_j' : emb j' = r := Fin.ext (by simpa [emb] using congrArg Fin.val hj')
          refine ⟨Fin.natAdd n j', ?_⟩
          have h1 : A'.mark (Fin.natAdd n j') = stab.y r := by
            rw [← finSumFinEquiv_apply_right]; simp [A', addMarks, y', hemb_j']
          have h2 : A_full.mark (Fin.natAdd n r) = stab.y r := by
            rw [← finSumFinEquiv_apply_right]; simp [A_full, addMarks]
          rwa [h1, ← h2]
    intro hunst
    exact noUnstableRational_of_isStable g (n + stab.ℓ) A_full stab.stable K₁
      ⟨hunst.1, hspec ▸ hunst.2.1, hspec ▸ hunst.2.2⟩
  by_cases hpos : 0 < n + m
  · left
    have hex : ∃ K₁, unstableRational A' K₁ := by
      by_contra hno; push_neg at hno
      exact hnot_stab (stable_of_noUnstable A' hpos hno)
    obtain ⟨K₁, hK₁⟩ := hex
    have heq : K₁ = K := by_contra fun hne => hno_other K₁ hne hK₁
    subst heq
    exact ⟨hK₁.1, hK₁.2.2⟩
  · by_cases hemp : specialOn A' K = ∅
    · have hE : E A' K = Set.univ := by
        have hbranch : ∀ x ∈ E A' K, x ∉ A'.curve.branchPoints := fun x hx hb =>
          Set.eq_empty_iff_forall_not_mem.mp hemp x ⟨hx, Or.inl hb⟩
        have hpre : A'.curve.ν ⁻¹' (A'.curve.ν '' E A' K) = E A' K := by
          ext x; constructor
          · rintro ⟨y, hy, hyx⟩; by_contra hx
            exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
          · exact fun hx => ⟨x, hx, rfl⟩
        have hopen : IsOpen (A'.curve.ν '' E A' K) :=
          (Topology.IsQuotientMap.isOpen_preimage A'.curve.isQuotientMap).mp
            (by rw [hpre]; exact (isClopen_E A' K).2)
        have hclosed : IsClosed (A'.curve.ν '' E A' K) := by
          haveI := A'.curve.t2Space_C
          exact ((isClopen_E A' K).1.isCompact.image A'.curve.isQuotientMap.continuous).isClosed
        haveI := A'.curve.connected
        have himg : A'.curve.ν '' E A' K = Set.univ :=
          IsClopen.eq_univ ⟨hclosed, hopen⟩ ((E_nonempty A' K).image A'.curve.ν)
        ext x; refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
        obtain ⟨y, hy, hyx⟩ : A'.curve.ν x ∈ A'.curve.ν '' E A' K := himg ▸ mem_univ _
        by_contra hx; exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
      by_cases hg0 : A'.curve.componentGenus K = 0
      · left; exact ⟨hg0, by rw [hemp]; simp⟩
      · by_cases hg1 : A'.curve.componentGenus K = 1
        · right; exact ⟨hg1, hemp, hE, hnot_stab⟩
        · exfalso
          haveI : CompactSpace (compOpen A' K) := compOpen_compactSpace A' K
          haveI : ConnectedSpace (compOpen A' K) := compOpen_connectedSpace A' K
          have hfin := finite_fixing (compOpen A' K) ∅ (by
            have hfr : Module.finrank ℚ (VFC.HQ 1 (compOpen A' K)) / 2 =
                A'.curve.componentGenus K := rfl
            rw [hfr, Finset.card_empty]; omega)
          have hA_fin : Finite (MarkedCurve.Aut A') := by
            let toComp : MarkedCurve.Aut A' →
                ↑{e : (compOpen A' K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen A' K) |
                  ∀ s ∈ (∅ : Finset (compOpen A' K)), e s = s} := fun e =>
              ⟨diffeoRestrict e.lift (compOpen A' K)
                (fun x _ => by show e.lift x ∈ (compOpen A' K : Set A'.curve.N); rw [compOpen_coe, hE]; trivial)
                (fun x _ => by show e.lift.symm x ∈ (compOpen A' K : Set A'.curve.N); rw [compOpen_coe, hE]; trivial),
               fun _ h => absurd h (Finset.not_mem_empty _)⟩
            have hinj : Function.Injective toComp := fun e₁ e₂ h => by
              apply MarkedCurve.Iso.ext; intro x
              have hx : x ∈ (compOpen A' K : Set A'.curve.N) := by rw [compOpen_coe, hE]; trivial
              exact congrArg (fun f => ((f.1 ⟨x, hx⟩ : compOpen A' K) : A'.curve.N)) h
            haveI := hfin.to_subtype
            exact Finite.of_injective toComp hinj
          exact hnot_stab (Finite.of_surjective (autToMarkedAut g (n + m) A')
            (autToMarkedAut_surjective g (n + m) A'))
    · left
      by_contra hnot
      have hK_not : ¬ unstableRational A' K := fun h => hnot ⟨h.1, h.2.2⟩
      have hne_all : ∀ K₁ : ConnectedComponents A'.curve.N, (specialOn A' K₁).Nonempty := by
        intro K₁
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        have hbranch : ∀ x ∈ E A' K₁, x ∉ A'.curve.branchPoints := fun x hx hb =>
          Set.eq_empty_iff_forall_not_mem.mp he x ⟨hx, Or.inl hb⟩
        have hpre : A'.curve.ν ⁻¹' (A'.curve.ν '' E A' K₁) = E A' K₁ := by
          ext x; constructor
          · rintro ⟨y, hy, hyx⟩; by_contra hx
            exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
          · exact fun hx => ⟨x, hx, rfl⟩
        have hopen : IsOpen (A'.curve.ν '' E A' K₁) :=
          (Topology.IsQuotientMap.isOpen_preimage A'.curve.isQuotientMap).mp
            (by rw [hpre]; exact (isClopen_E A' K₁).2)
        have hclosed : IsClosed (A'.curve.ν '' E A' K₁) := by
          haveI := A'.curve.t2Space_C
          exact ((isClopen_E A' K₁).1.isCompact.image A'.curve.isQuotientMap.continuous).isClosed
        haveI := A'.curve.connected
        have himg : A'.curve.ν '' E A' K₁ = Set.univ :=
          IsClopen.eq_univ ⟨hclosed, hopen⟩ ((E_nonempty A' K₁).image A'.curve.ν)
        have hE1 : E A' K₁ = Set.univ := by
          ext x; refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
          obtain ⟨y, hy, hyx⟩ : A'.curve.ν x ∈ A'.curve.ν '' E A' K₁ := himg ▸ mem_univ _
          by_contra hx; exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
        have hKK₁ : K = K₁ := by
          have : z₀ ∈ E A' K₁ := hE1 ▸ mem_univ _
          exact this
        exact hemp (hKK₁ ▸ he)
      have hno_all : ∀ K₁, ¬ unstableRational A' K₁ := fun K₁ =>
        if h : K₁ = K then h ▸ hK_not else hno_other K₁ h
      haveI : LocallyConnectedSpace A'.curve.N := ChartedSpace.locallyConnectedSpace ℂ A'.curve.N
      haveI : Finite (ConnectedComponents A'.curve.N) := finite_connectedComponents A'.curve.N
      have hfixBad : Finite (FixBad A') := by
        let FK (K₁ : ConnectedComponents A'.curve.N) :=
          {e : (compOpen A' K₁) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen A' K₁) //
            ∀ s ∈ (specialSet_finite A' K₁).toFinset, e s = s}
        have hFK : ∀ K₁, Finite (FK K₁) := fun K₁ => by
          haveI : CompactSpace (compOpen A' K₁) := compOpen_compactSpace A' K₁
          haveI : ConnectedSpace (compOpen A' K₁) := compOpen_connectedSpace A' K₁
          have hfin_s := specialOn_finite A' K₁
          have hpos_s : 0 < (specialOn A' K₁).ncard := (Set.ncard_pos hfin_s).2 (hne_all K₁)
          have hcond : 2 < 2 * A'.curve.componentGenus K₁ + (specialOn A' K₁).ncard := by
            by_cases hg0 : A'.curve.componentGenus K₁ = 0
            · have : ¬ (specialOn A' K₁).ncard ≤ 2 := fun hle => hno_all K₁ ⟨hg0, hfin_s, hle⟩
              omega
            · omega
          have hcard : (specialSet_finite A' K₁).toFinset.card = (specialOn A' K₁).ncard := by
            rw [← specialSet_ncard A' K₁]
            exact (Set.ncard_eq_toFinset_card _ (specialSet_finite A' K₁)).symm
          exact (finite_fixing (compOpen A' K₁) (specialSet_finite A' K₁).toFinset (by
            have hfr : Module.finrank ℚ (VFC.HQ 1 (compOpen A' K₁)) / 2 =
                A'.curve.componentGenus K₁ := rfl
            rw [hfr, hcard]; exact hcond)).to_subtype
        have hmaps : ∀ K₁ (M : A'.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A'.curve.N),
            (∀ x ∈ bad A', M x = x) → ∀ x ∈ compOpen A' K₁, M x ∈ compOpen A' K₁ := by
          intro K₁ M hM x hx
          obtain ⟨s, hs⟩ := hne_all K₁
          have hsE : s ∈ (compOpen A' K₁ : Set A'.curve.N) := hs.1
          have hEeq : (compOpen A' K₁ : Set A'.curve.N) = connectedComponent s := by
            rw [compOpen_coe]; exact E_eq_component A' K₁ hs.1
          have hsub := ((isConnected_connectedComponent (x := s)).isPreconnected.image M
            M.continuous.continuousOn).subset_connectedComponent ⟨s, by rw [← hEeq]; exact hsE, rfl⟩
          rw [hM s (specialOn_subset_bad A' K₁ hs), ← hEeq] at hsub
          exact hsub ⟨x, hx, rfl⟩
        let toTuple : FixBad A' → ∀ K₁, FK K₁ := fun M K₁ =>
          ⟨diffeoRestrict M.1 (compOpen A' K₁) (hmaps K₁ M.1 M.2)
            (hmaps K₁ M.1.symm (symm_fix_of_fix A' M.2)),
           fun s hs => Subtype.ext (M.2 s.1 (specialOn_subset_bad A' K₁
             ((Set.Finite.mem_toFinset (specialSet_finite A' K₁)).mp hs)))⟩
        have hinj : Function.Injective toTuple := fun M N hMN => by
          apply Subtype.ext; apply Diffeomorph.ext; intro x
          exact congrArg (fun f : ∀ K₁, FK K₁ =>
            ((f (ConnectedComponents.mk x)).1 ⟨x, rfl⟩ : A'.curve.N)) hMN
        exact Finite.of_injective toTuple hinj
      haveI : Finite (bad A') := (finite_bad A').to_subtype
      haveI : Fintype (bad A') := Fintype.ofFinite _
      haveI : Finite (MarkedCurve.Aut A') := by
        refine finite_of_finite_fibers (isoBad A') fun f => ?_
        by_cases hne : Nonempty {e : MarkedCurve.Iso A' A' // isoBad A' e = f}
        · let e₀ := Classical.choice hne
          let Φ : {e : MarkedCurve.Iso A' A' // isoBad A' e = f} → FixBad A' := fun e =>
            ⟨e.1.lift.trans e₀.1.lift.symm, fun x hx => by
              have hval : e.1.lift x = e₀.1.lift x := congrArg Subtype.val
                (e.2.trans e₀.2.symm ▸ rfl : isoBad A' e.1 ⟨x, hx⟩ = isoBad A' e₀.1 ⟨x, hx⟩)
              change e₀.1.lift.symm (e.1.lift x) = x; rw [hval, e₀.1.lift.symm_apply_apply]⟩
          have hΦ : Function.Injective Φ := fun e₁ e₂ h => by
            apply Subtype.ext; apply MarkedCurve.Iso.ext; intro x
            have hM := congrArg (fun F : FixBad A' => e₀.1.lift (F.1 x)) h
            simpa [Φ, Diffeomorph.coe_trans, Diffeomorph.apply_symm_apply] using hM
          haveI := hfixBad
          exact Finite.of_injective Φ hΦ
        · exact Finite.of_injective
            (f := fun x : {e : MarkedCurve.Aut A' // isoBad A' e = f} =>
              (False.elim (hne ⟨x⟩) : Empty))
            (fun x => (hne ⟨x⟩).elim)
      exact hnot_stab (Finite.of_surjective (autToMarkedAut g (n + m) A')
        (autToMarkedAut_surjective g (n + m) A'))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
