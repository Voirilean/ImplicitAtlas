import ImplicitAtlas.Specs.Full.GW.GromovConcentration
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic
import Batteries.Tactic.OpenPrivate

/-!
# Adding extra legal marks and extracting convergent marked subsequences

Helper infrastructure for `NoLoss/Step/Bubble.lean`:
- Adding `r` legal marks to an already-stable marked curve preserves stability (`isStable_addMarks`).
- Combining `ExtraMarks a₀ ℓ` with `r` additional legal marks (`combine_extraMarks`).
- Extracting a convergent marked subsequence `S'` in `StableClasses g (n + (ℓ + r))` together with
  the continuous forgetful map `π : PointedClasses g (n + (ℓ + r)) → PointedClasses g (n + ℓ)`.
- Selecting 3 well-separated points in `ℂ` avoiding a central hole and any finite set of existing
  marks, with explicit stereographic chordal separation `> 1 / 2`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

open private stableRange_of_isStable exists_forget_last_r from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X}
  {J : TameJ M} {β : H₂ X} {g n : ℕ} {a : ℕ → StableMap J β g n}

/-! ### Section 1: Stability and combining extra marks -/

/-- Adding `r` legal marks to an already-stable marked curve preserves stability, because any
automorphism of the curve with more marks restricts injectively to an automorphism of the original
marked curve. -/
theorem isStable_addMarks {m r : ℕ} (C : MarkedCurve g m)
    (hC : IsStable (markedRelation g m) C)
    (z : Fin r → C.curve.C)
    (hz : legalMarks C.curve.ν (Sum.elim C.mark z ∘ finSumFinEquiv.symm)) :
    IsStable (markedRelation g (m + r)) (addMarks C r z hz) := by
  let f : automorphismGroup (markedRelation g (m + r)) (addMarks C r z hz) →
      automorphismGroup (markedRelation g m) C := fun σ =>
    ⟨σ.val,
      by
        obtain ⟨e, he⟩ := iso_mem_iff.mp σ.property.1
        exact iso_mem_iff.mpr ⟨⟨e.lift, e.hom, e.hom_ν, fun i => by
          have hm := e.hom_mark (finSumFinEquiv (Sum.inl i))
          simpa [addMarks] using hm⟩, he⟩,
      fun i => by
        have h := σ.property.2 (finSumFinEquiv (Sum.inl i))
        change σ.val ((addMarks C r z hz).mark (finSumFinEquiv (Sum.inl i))) =
          (addMarks C r z hz).mark (finSumFinEquiv (Sum.inl i)) at h
        simpa [addMarks] using h⟩
  haveI : Finite (automorphismGroup (markedRelation g m) C) := hC
  exact Finite.of_injective f fun σ τ h =>
    Subtype.ext (congrArg (fun x : automorphismGroup (markedRelation g m) C => x.val) h)

private lemma eq_rec_markedCurve {g a b : ℕ} (h : a = b)
    (A : MarkedCurve g a) (B : MarkedCurve g b)
    (hC : A.curve = B.curve)
    (hmark : ∀ i : Fin b, cast (congrArg (fun C : NodalCurve => C.C) hC)
      (A.mark (Fin.cast h.symm i)) = B.mark i) :
    (h ▸ A : MarkedCurve g b) = B := by
  subst h
  cases A with
  | mk cA mA lA =>
    cases B with
    | mk cB mB lB =>
      dsimp only at hC hmark
      subst hC
      have hm : mA = mB := funext fun i => hmark i
      subst hm
      rfl

/-- Combine `L : ExtraMarks a₀ ℓ` with `r` new legal marks `z` into `ExtraMarks a₀ (ℓ + r)`. -/
theorem combine_extraMarks {ℓ r : ℕ} {a₀ : StableMap J β g n}
    (L : ExtraMarks a₀ ℓ)
    (z : Fin r → a₀.domain.curve.C)
    (hz : legalMarks a₀.domain.curve.ν
      (Sum.elim L.curve.val.mark z ∘ finSumFinEquiv.symm)) :
    ∃ L' : ExtraMarks a₀ (ℓ + r),
      ∀ (h_eq : n + (ℓ + r) = (n + ℓ) + r),
        (h_eq ▸ L'.curve : StableMarked g ((n + ℓ) + r)) =
          ⟨addMarks L.curve.val r z hz,
            isStable_addMarks L.curve.val L.curve.property z hz⟩ := by
  let hst := isStable_addMarks L.curve.val L.curve.property z hz
  let y' : Fin (ℓ + r) → a₀.domain.curve.C :=
    Sum.elim L.y z ∘ (finSumFinEquiv (m := ℓ) (n := r)).symm
  have h_assoc : n + (ℓ + r) = (n + ℓ) + r := (Nat.add_assoc n ℓ r).symm
  have hmark_eq : ∀ i : Fin ((n + ℓ) + r),
      (addMarks a₀.domain (ℓ + r) y' (by
        have h1 : ∀ j : Fin (n + (ℓ + r)),
            (Sum.elim a₀.domain.mark y' ∘ (finSumFinEquiv (m := n) (n := ℓ + r)).symm) j =
            (Sum.elim L.curve.val.mark z ∘ (finSumFinEquiv (m := n + ℓ) (n := r)).symm)
              (Fin.cast h_assoc j) := by
          intro j
          obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ + r)).surjective j
          rcases u with p | qr
          · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
            have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inl p)) =
                finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl p))) := by
              ext; simp [finSumFinEquiv]
            rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
            change a₀.domain.mark p = (Sum.elim a₀.domain.mark L.y ∘
              (finSumFinEquiv (m := n) (n := ℓ)).symm) (finSumFinEquiv (Sum.inl p))
            rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          · obtain ⟨v, rfl⟩ := (finSumFinEquiv (m := ℓ) (n := r)).surjective qr
            rcases v with q | s
            · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
              change (Sum.elim L.y z ∘ (finSumFinEquiv (m := ℓ) (n := r)).symm)
                (finSumFinEquiv (Sum.inl q)) = _
              rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
              have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl q)))) =
                  finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr q))) := by
                ext; simp [finSumFinEquiv]
              rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
              change L.y q = (Sum.elim a₀.domain.mark L.y ∘
                (finSumFinEquiv (m := n) (n := ℓ)).symm) (finSumFinEquiv (Sum.inr q))
              rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
            · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
              change (Sum.elim L.y z ∘ (finSumFinEquiv (m := ℓ) (n := r)).symm)
                (finSumFinEquiv (Sum.inr s)) = _
              rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
              have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr s)))) =
                  finSumFinEquiv (Sum.inr s) := by
                ext; simp [finSumFinEquiv]; omega
              rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        refine ⟨fun i₁ i₂ h => ?_, fun i => ?_⟩
        · rw [h1 i₁, h1 i₂] at h
          exact Fin.cast_injective h_assoc (hz.1 h)
        · rw [h1 i]
          exact hz.2 (Fin.cast h_assoc i))).mark (Fin.cast h_assoc.symm i) =
      (addMarks L.curve.val r z hz).mark i := by
    intro i
    obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n + ℓ) (n := r)).surjective i
    rcases u with pq | s
    · obtain ⟨v, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective pq
      rcases v with p | q
      · have hcast : Fin.cast h_assoc.symm
            (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl p)))) =
            finSumFinEquiv (Sum.inl p) := by
          ext; simp [finSumFinEquiv]
        simp only [addMarks, hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        change a₀.domain.mark p = (Sum.elim a₀.domain.mark L.y ∘
          (finSumFinEquiv (m := n) (n := ℓ)).symm) (finSumFinEquiv (Sum.inl p))
        rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      · have hcast : Fin.cast h_assoc.symm
            (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr q)))) =
            finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl q))) := by
          ext; simp [finSumFinEquiv]
        simp only [addMarks, hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          Sum.elim_inl]
        change (Sum.elim L.y z ∘ (finSumFinEquiv (m := ℓ) (n := r)).symm)
          (finSumFinEquiv (Sum.inl q)) =
          (Sum.elim a₀.domain.mark L.y ∘ (finSumFinEquiv (m := n) (n := ℓ)).symm)
            (finSumFinEquiv (Sum.inr q))
        rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
          Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    · have hcast : Fin.cast h_assoc.symm (finSumFinEquiv (Sum.inr s)) =
          finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr s))) := by
        ext; simp [finSumFinEquiv]; omega
      simp only [addMarks, hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      change (Sum.elim L.y z ∘ (finSumFinEquiv (m := ℓ) (n := r)).symm)
        (finSumFinEquiv (Sum.inr s)) = z s
      rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  have hy' : legalMarks a₀.domain.curve.ν
      (Sum.elim a₀.domain.mark y' ∘ (finSumFinEquiv (m := n) (n := ℓ + r)).symm) := by
    have h1 : ∀ j : Fin (n + (ℓ + r)),
        (Sum.elim a₀.domain.mark y' ∘ (finSumFinEquiv (m := n) (n := ℓ + r)).symm) j =
        (Sum.elim L.curve.val.mark z ∘ (finSumFinEquiv (m := n + ℓ) (n := r)).symm)
          (Fin.cast h_assoc j) := by
      intro j
      have h2 := hmark_eq (Fin.cast h_assoc j)
      simpa [addMarks] using h2
    refine ⟨fun i₁ i₂ h => ?_, fun i => ?_⟩
    · rw [h1 i₁, h1 i₂] at h
      exact Fin.cast_injective h_assoc (hz.1 h)
    · rw [h1 i]
      exact hz.2 (Fin.cast h_assoc i)
  have hmc_eq : (h_assoc ▸ addMarks a₀.domain (ℓ + r) y' hy' : MarkedCurve g ((n + ℓ) + r)) =
      addMarks L.curve.val r z hz :=
    eq_rec_markedCurve h_assoc (addMarks a₀.domain (ℓ + r) y' hy') (addMarks L.curve.val r z hz) rfl
      (fun i => hmark_eq i)
  have hst' : IsStable (markedRelation g (n + (ℓ + r))) (addMarks a₀.domain (ℓ + r) y' hy') := by
    have hgen : ∀ (k : ℕ) (hk : n + (ℓ + r) = k) (A : MarkedCurve g (n + (ℓ + r))),
        IsStable (markedRelation g k) (hk ▸ A) → IsStable (markedRelation g (n + (ℓ + r))) A := by
      intro k hk A h
      subst hk; exact h
    exact hgen ((n + ℓ) + r) h_assoc (addMarks a₀.domain (ℓ + r) y' hy') (hmc_eq ▸ hst)
  let L' : ExtraMarks a₀ (ℓ + r) := ⟨y', hy', hst'⟩
  refine ⟨L', fun h_eq => ?_⟩
  apply Subtype.ext
  have hgen : ∀ (k : ℕ) (hk : n + (ℓ + r) = k) (A : StableMarked g (n + (ℓ + r))),
      (hk ▸ A : StableMarked g k).val = (hk ▸ A.val : MarkedCurve g k) := by
    intro k hk A; subst hk; rfl
  rw [hgen ((n + ℓ) + r) h_eq L'.curve]
  exact hmc_eq

/-! ### Section 2: Extracting a convergent marked sequence with forgetful map -/

def castPointed {g a b : ℕ} (h : a = b) :
    DM.PointedClasses g a → DM.PointedClasses g b :=
  h ▸ id

lemma castPointed_continuous {g a b : ℕ} (h : a = b) :
    letI := D.curves.points g a
    letI := D.curves.points g b
    Continuous (castPointed (g := g) h) := by
  subst h
  letI := D.curves.points g a
  exact continuous_id

lemma castPointed_intoUniversal {g a b : ℕ} (h : a = b)
    (A : DM.StableMarked g a) (x : A.val.curve.C)
    (hC : (h ▸ A : DM.StableMarked g b).val.curve = A.val.curve) :
    castPointed h (intoUniversal A x) =
      intoUniversal (h ▸ A) (cast (congrArg (fun C : NodalCurve => C.C) hC.symm) x) := by
  subst h
  rfl

private lemma tendsto_of_cast {D : CurveMetrics} {g a b : ℕ} (h : a = b)
    (c : ℕ → StableMarked g a) (L : StableMarked g a)
    (hc : letI := D.curves g b
      Tendsto (fun k => DMcoarsePoint (markedRelation g b) (h ▸ c k)) atTop
        (𝓝 (DMcoarsePoint (markedRelation g b) (h ▸ L)))) :
    letI := D.curves g a
    Tendsto (fun k => DMcoarsePoint (markedRelation g a) (c k)) atTop
      (𝓝 (DMcoarsePoint (markedRelation g a) L)) := by
  subst h
  exact hc

/-- Given a marked sequence `S₀`, a subsequence `φ`, and `r` legal extra marks `z k` on each
`(S₀.L (φ k)).curve`, extract a further subsequence `θ` such that the curves with `r` added marks
converge in `StableClasses g (n + (S₀.ℓ + r))`, yielding `S' : Bubbling.Marked D a` (with
`S'.ℓ = S₀.ℓ + r` and `S'.idx = S₀.idx ∘ φ ∘ θ`) and the continuous forgetful map
`π : PointedClasses g (n + (S₀.ℓ + r)) → PointedClasses g (n + S₀.ℓ)`. -/
theorem exists_marked_of_extraMarks
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (S₀ : Bubbling.Marked D a) (r : ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (z : ∀ k, Fin r → (a (S₀.idx (φ k))).domain.curve.C)
    (hz : ∀ k, legalMarks (a (S₀.idx (φ k))).domain.curve.ν
      (Sum.elim (S₀.L (φ k)).curve.val.mark (z k) ∘ finSumFinEquiv.symm)) :
    ∃ (θ : ℕ → ℕ) (hθ : StrictMono θ)
      (L' : ∀ k, ExtraMarks (a (S₀.idx (φ (θ k)))) (S₀.ℓ + r))
      (C' : StableMarked g (n + (S₀.ℓ + r)))
      (hconv : letI := D.curves.curves g (n + (S₀.ℓ + r))
        Tendsto (fun k => DMcoarsePoint (markedRelation g (n + (S₀.ℓ + r))) (L' k).curve)
          atTop (𝓝 (DMcoarsePoint (markedRelation g (n + (S₀.ℓ + r))) C')))
      (π : DM.PointedClasses g (n + (S₀.ℓ + r)) → DM.PointedClasses g (n + S₀.ℓ)),
      (letI := D.curves.points g (n + (S₀.ℓ + r)); letI := D.curves.points g (n + S₀.ℓ);
        Continuous π) ∧
      (∀ k (x : (a (S₀.idx (φ (θ k)))).domain.curve.C),
        π (intoUniversal (L' k).curve x) =
          intoUniversal (S₀.L (φ (θ k))).curve x) ∧
      (∀ k (j : Fin r),
        (L' k).curve.val.mark
          (Fin.cast (Nat.add_assoc n S₀.ℓ r) (finSumFinEquiv (Sum.inr j))) =
          z (θ k) j) := by
  classical
  let m : ℕ := n + S₀.ℓ
  have hm : stableRange g m := stableRange_of_isStable S₀.C.val S₀.C.property
  have hmr : stableRange g (m + r) := by unfold stableRange at hm ⊢; omega
  obtain ⟨⟨A, hA⟩, hFib⟩ := hDM
  have hDM_cf : (∃ A : CurveCharts, ∀ g k (h : stableRange g k),
      atlasComparison D.curves (A g k h) ∧ lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves :=
    ⟨⟨A, fun g k hk => ⟨(hA g k hk).2.1, (hA g k hk).2.2.1⟩⟩, hFib⟩
  have hForget := (ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.proved
    D.curves hDM_cf hReord).1
  have hatlas_mr : atlasComparison D.curves (A g (m + r) hmr) := (hA g (m + r) hmr).2.1
  have hL'_ex : ∀ k, ∃ L' : ExtraMarks (a (S₀.idx (φ k))) (S₀.ℓ + r),
      ∀ (h_eq : n + (S₀.ℓ + r) = (n + S₀.ℓ) + r),
        (h_eq ▸ L'.curve : StableMarked g ((n + S₀.ℓ) + r)) =
          ⟨addMarks (S₀.L (φ k)).curve.val r (z k) (hz k),
            isStable_addMarks (S₀.L (φ k)).curve.val (S₀.L (φ k)).curve.property (z k) (hz k)⟩ :=
    fun k => combine_extraMarks (S₀.L (φ k)) (z k) (hz k)
  choose L' hL' using hL'_ex
  have h_assoc : n + (S₀.ℓ + r) = m + r := (Nat.add_assoc n S₀.ℓ r).symm
  letI : MetricSpace (StableClasses g (m + r)) := D.curves.curves g (m + r)
  haveI : CompactSpace (StableClasses g (m + r)) := hatlas_mr.1
  let seq : ℕ → StableClasses g (m + r) := fun k =>
    DMcoarsePoint (markedRelation g (m + r)) (h_assoc ▸ (L' k).curve)
  obtain ⟨x_lim, -, θ, hθ, hconv_mr⟩ := isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (seq k))
  obtain ⟨C_lim, hC_lim⟩ := Quotient.exists_rep x_lim
  have hC_lim_eq : DMcoarsePoint (markedRelation g (m + r)) C_lim = x_lim := hC_lim
  let C_cast : StableMarked g (n + (S₀.ℓ + r)) := h_assoc.symm ▸ C_lim
  have hC_back : (h_assoc ▸ C_cast : StableMarked g (m + r)) = C_lim := by
    have hgen : ∀ (a₁ b₁ : ℕ) (h : a₁ = b₁) (x : StableMarked g b₁),
        (h ▸ (h.symm ▸ x : StableMarked g a₁) : StableMarked g b₁) = x := by
      rintro _ _ rfl _; rfl
    exact hgen (n + (S₀.ℓ + r)) (m + r) h_assoc C_lim
  have hconv : letI := D.curves.curves g (n + (S₀.ℓ + r))
      Tendsto (fun k => DMcoarsePoint (markedRelation g (n + (S₀.ℓ + r))) (L' (θ k)).curve)
        atTop (𝓝 (DMcoarsePoint (markedRelation g (n + (S₀.ℓ + r))) C_cast)) :=
    tendsto_of_cast h_assoc (fun k => (L' (θ k)).curve) C_cast (by
      rw [hC_back, hC_lim_eq]
      exact hconv_mr)
  obtain ⟨F, hFc, hF_eq⟩ := exists_forget_last_r D.curves hForget g m hm r
  let π : PointedClasses g (n + (S₀.ℓ + r)) → PointedClasses g (n + S₀.ℓ) :=
    F ∘ castPointed h_assoc
  have hπ_cont : letI := D.curves.points g (n + (S₀.ℓ + r)); letI := D.curves.points g (n + S₀.ℓ);
      Continuous π := by
    letI := D.curves.points g (n + (S₀.ℓ + r))
    letI := D.curves.points g (m + r)
    letI := D.curves.points g m
    exact hFc.comp (castPointed_continuous (D := D) h_assoc)
  have hπ_eq : ∀ k (x : (a (S₀.idx (φ (θ k)))).domain.curve.C),
      π (intoUniversal (L' (θ k)).curve x) = intoUniversal (S₀.L (φ (θ k))).curve x := by
    intro k x
    have hcast_eq := hL' (θ k) h_assoc
    show F (castPointed h_assoc (intoUniversal (L' (θ k)).curve x)) =
      intoUniversal (S₀.L (φ (θ k))).curve x
    have hP : (h_assoc ▸ (L' (θ k)).curve : StableMarked g (m + r)).val.curve =
        (a (S₀.idx (φ (θ k)))).domain.curve := by
      rw [hcast_eq]; rfl
    rw [castPointed_intoUniversal h_assoc (L' (θ k)).curve x hP]
    have hgen : ∀ (P Q : StableMarked g (m + r)) (hPQ : P = Q)
        (u : (a (S₀.idx (φ (θ k)))).domain.curve.C)
        (hP : P.val.curve = (a (S₀.idx (φ (θ k)))).domain.curve)
        (hQ : Q.val.curve = (a (S₀.idx (φ (θ k)))).domain.curve),
        intoUniversal P (cast (congrArg (fun C : NodalCurve => C.C) hP.symm) u) =
        intoUniversal Q (cast (congrArg (fun C : NodalCurve => C.C) hQ.symm) u) := by
      intro P Q hPQ u hP hQ; subst hPQ; rfl
    have hstep := hgen (h_assoc ▸ (L' (θ k)).curve)
      ⟨addMarks (S₀.L (φ (θ k))).curve.val r (z (θ k)) (hz (θ k)),
        isStable_addMarks _ (S₀.L (φ (θ k))).curve.property _ _⟩
      hcast_eq x hP rfl
    rw [hstep]
    simpa only [cast_eq] using hF_eq (S₀.L (φ (θ k))).curve (z (θ k)) (hz (θ k))
      (isStable_addMarks _ (S₀.L (φ (θ k))).curve.property _ _) x
  have hmark_new : ∀ k (j : Fin r),
      (L' (θ k)).curve.val.mark
        (Fin.cast (Nat.add_assoc n S₀.ℓ r) (finSumFinEquiv (Sum.inr j))) =
        z (θ k) j := by
    intro k j
    have hcast_eq := congrArg Subtype.val (hL' (θ k) h_assoc)
    have hgen : ∀ (b : ℕ) (hb : n + (S₀.ℓ + r) = b)
        (A : MarkedCurve g (n + (S₀.ℓ + r))) (B : MarkedCurve g b)
        (hAB : (hb ▸ A : MarkedCurve g b) = B) (i : Fin b),
        A.mark (Fin.cast hb.symm i) =
          cast (congrArg (fun C : NodalCurve => C.C) (by subst hb; exact congrArg MarkedCurve.curve hAB.symm)) (B.mark i) := by
      intro b hb A B hAB i
      subst hb; subst hAB; rfl
    have h1 : (h_assoc ▸ (L' (θ k)).curve.val : MarkedCurve g (m + r)) =
        addMarks (S₀.L (φ (θ k))).curve.val r (z (θ k)) (hz (θ k)) := by
      have hval : ∀ (b : ℕ) (hb : n + (S₀.ℓ + r) = b) (X : StableMarked g (n + (S₀.ℓ + r))),
          (hb ▸ X : StableMarked g b).val = (hb ▸ X.val : MarkedCurve g b) := by
        intro b hb X; subst hb; rfl
      rw [← hval (m + r) h_assoc (L' (θ k)).curve]
      exact hcast_eq
    have h2 := hgen (m + r) h_assoc (L' (θ k)).curve.val
      (addMarks (S₀.L (φ (θ k))).curve.val r (z (θ k)) (hz (θ k))) h1
      (finSumFinEquiv (Sum.inr j))
    rw [h2]
    simp only [cast_eq, addMarks, Function.comp_apply]
    rw [Equiv.symm_apply_apply, Sum.elim_inr]
  exact ⟨θ, hθ, fun k => L' (θ k), C_cast, hconv, π, hπ_cont, hπ_eq, hmark_new⟩

/-! ### Section 3: Selecting 3 well-separated points avoiding a hole and a finite set -/

/-- Any open ball of positive radius in `ℂ` is infinite, hence contains a point outside any finite
set `F`. -/
lemma exists_mem_ball_not_mem_finset (u : ℂ) {ε : ℝ} (hε : 0 < ε) (F : Finset ℂ) :
    ∃ w ∈ Metric.ball u ε, w ∉ F := by
  have hinf : (Metric.ball u ε).Infinite := by
    have hinj : Function.Injective (fun k : ℕ => u + ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)) := by
      intro k₁ k₂ h
      have h1 : ((ε / ((k₁ : ℝ) + 2) : ℝ) : ℂ) = ((ε / ((k₂ : ℝ) + 2) : ℝ) : ℂ) :=
        add_left_cancel h
      have h2 : ε / ((k₁ : ℝ) + 2) = ε / ((k₂ : ℝ) + 2) := Complex.ofReal_injective h1
      have hne1 : (k₁ : ℝ) + 2 ≠ 0 := by positivity
      have hne2 : (k₂ : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne1, hne2] at h2
      rcases h2 with h2 | h0
      · exact h2.symm
      · exact absurd h0 hε.ne'
    refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_self hε hk2
  obtain ⟨w, hw_ball, hw_notF⟩ := (hinf.diff F.finite_toSet).nonempty
  exact ⟨w, hw_ball, hw_notF⟩

/-- Among the four points `0, 1/2, i/2, -1/2` in `ℂ`, at least three lie at distance
`> ε_hole + r_k / 10` from `-c_ctr / r_k` (in unscaled coordinates, `‖c_ctr + r_k * α i‖ > ε_hole + r_k / 10`),
whenever `20 * ε_hole < ‖c_ctr‖ + r_k`. -/
lemma exists_three_avoiding_hole (c_ctr : ℂ) {r_k ε_hole : ℝ}
    (hr : 0 < r_k) (_hε : 0 ≤ ε_hole) (hgap : 20 * ε_hole < ‖c_ctr‖ + r_k) :
    ∃ α : Fin 3 → ℂ,
      (∀ i, ‖α i‖ ≤ 1 / 2) ∧
      (∀ i j, i ≠ j → 1 / 2 ≤ ‖α i - α j‖) ∧
      (∀ i, ε_hole + r_k / 10 < ‖c_ctr + r_k * α i‖) := by
  let pts : Fin 4 → ℂ := ![0, (1 / 2 : ℂ), (1 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ)]
  have hpts_norm : ∀ i : Fin 4, ‖pts i‖ ≤ 1 / 2 := by
    intro i
    fin_cases i <;> simp [pts, Complex.norm_I]
  have hpts_sep : ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖pts i - pts j‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), Complex.norm_eq_abs, Complex.sq_abs,
        Complex.normSq_apply]
      simp [pts]
      norm_num
  have hgood_all : ∃ j₀ : Fin 4, ∀ i : Fin 4, i ≠ j₀ →
      ε_hole + r_k / 10 < ‖c_ctr + (r_k : ℂ) * pts i‖ := by
    by_cases hc : r_k ≤ ‖c_ctr‖
    · refine ⟨0, fun i _ => ?_⟩
      have h1 : ‖c_ctr‖ - ‖(r_k : ℂ) * pts i‖ ≤ ‖c_ctr + (r_k : ℂ) * pts i‖ := by
        have htri := norm_sub_le (c_ctr + (r_k : ℂ) * pts i) ((r_k : ℂ) * pts i)
        simpa using htri
      have h2 : ‖(r_k : ℂ) * pts i‖ ≤ r_k / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        nlinarith [hpts_norm i]
      linarith
    · push_neg at hc
      have hr_big : 10 * ε_hole < r_k := by linarith
      by_contra hall
      push_neg at hall
      -- Every `j₀` has some `i ≠ j₀` that is bad; so there are two distinct bad indices.
      obtain ⟨i₁, -, hi₁⟩ := hall 0
      obtain ⟨i₂, hi₂_ne, hi₂⟩ := hall i₁
      have hdiff : ‖(r_k : ℂ) * (pts i₂ - pts i₁)‖ =
          ‖(c_ctr + (r_k : ℂ) * pts i₂) - (c_ctr + (r_k : ℂ) * pts i₁)‖ := by
        congr 1; ring
      have hle : ‖(r_k : ℂ) * (pts i₂ - pts i₁)‖ ≤
          ‖c_ctr + (r_k : ℂ) * pts i₂‖ + ‖c_ctr + (r_k : ℂ) * pts i₁‖ := by
        rw [hdiff]
        exact norm_sub_le _ _
      have hge : r_k / 2 ≤ ‖(r_k : ℂ) * (pts i₂ - pts i₁)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        nlinarith [hpts_sep i₂ i₁ hi₂_ne]
      linarith
  obtain ⟨j₀, hj₀⟩ := hgood_all
  let emb : Fin 3 → Fin 4 := j₀.succAbove
  refine ⟨fun i => pts (emb i), fun i => hpts_norm (emb i),
    fun i j hij => hpts_sep (emb i) (emb j) (fun h => hij (j₀.succAbove_right_injective h)),
    fun i => hj₀ (emb i) (j₀.succAbove_ne i)⟩

/-- Perturb the 3 points from `exists_three_avoiding_hole` to avoid a finite set `F ⊆ ℂ` while
keeping `ε_hole < ‖c_ctr + r_k * α' i‖`, `‖α' i‖ ≤ 3 / 5`, and pairwise stereographic chordal
distance `> 1 / 2`. -/
lemma exists_three_marks_avoiding (c_ctr : ℂ) {r_k ε_hole : ℝ}
    (hr : 0 < r_k) (hε : 0 ≤ ε_hole) (hgap : 20 * ε_hole < ‖c_ctr‖ + r_k) (F : Finset ℂ) :
    ∃ α : Fin 3 → ℂ,
      (∀ i, ‖α i‖ < 3 / 5) ∧
      (∀ i, ε_hole < ‖c_ctr + (r_k : ℂ) * α i‖) ∧
      (∀ i, c_ctr + (r_k : ℂ) * α i ∉ F) ∧
      (∀ i j, i ≠ j → (1 / 2 : ℝ) < ‖st (α i) - st (α j)‖) := by
  obtain ⟨α₀, hnorm, hsep, hhole⟩ := exists_three_avoiding_hole c_ctr hr hε hgap
  let F_rescaled : Finset ℂ := F.image (fun z => (z - c_ctr) / (r_k : ℂ))
  have hex : ∀ i : Fin 3, ∃ w ∈ Metric.ball (α₀ i) (1 / 20 : ℝ), w ∉ F_rescaled :=
    fun i => exists_mem_ball_not_mem_finset (α₀ i) (by norm_num) F_rescaled
  choose α hα_ball hα_notF using hex
  have hα_dist : ∀ i, ‖α i - α₀ i‖ < 1 / 20 := fun i => by
    simpa [Metric.mem_ball, dist_eq_norm] using hα_ball i
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro i
    have htri : ‖α i‖ ≤ ‖α i - α₀ i‖ + ‖α₀ i‖ := by
      simpa using norm_add_le (α i - α₀ i) (α₀ i)
    linarith [hα_dist i, hnorm i]
  · intro i
    have htri : ‖c_ctr + (r_k : ℂ) * α₀ i‖ - ‖(r_k : ℂ) * (α i - α₀ i)‖ ≤
        ‖c_ctr + (r_k : ℂ) * α i‖ := by
      have h1 : c_ctr + (r_k : ℂ) * α₀ i =
          (c_ctr + (r_k : ℂ) * α i) - (r_k : ℂ) * (α i - α₀ i) := by ring
      have h2 := norm_sub_le (c_ctr + (r_k : ℂ) * α i) ((r_k : ℂ) * (α i - α₀ i))
      rw [← h1] at h2
      linarith
    have hmul : ‖(r_k : ℂ) * (α i - α₀ i)‖ < r_k / 20 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [hα_dist i]
    linarith [hhole i]
  · intro i hmem
    apply hα_notF i
    rw [Finset.mem_image]
    refine ⟨c_ctr + (r_k : ℂ) * α i, hmem, ?_⟩
    have hr_ne : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hr_ne]
  · intro i j hij
    have hdiff_ge : (2 / 5 : ℝ) < ‖α i - α j‖ := by
      have htri : ‖α₀ i - α₀ j‖ ≤ ‖α i - α j‖ + ‖α i - α₀ i‖ + ‖α j - α₀ j‖ := by
        have h1 : α₀ i - α₀ j = (α i - α j) + (α₀ i - α i) + (α j - α₀ j) := by ring
        rw [h1]
        have h2 := norm_add_le ((α i - α j) + (α₀ i - α i)) (α j - α₀ j)
        have h3 := norm_add_le (α i - α j) (α₀ i - α i)
        rw [norm_sub_rev (α₀ i) (α i)] at h3
        linarith
      linarith [hsep i j hij, hα_dist i, hα_dist j]
    have hni : ‖α i‖ < 3 / 5 := by
      have htri : ‖α i‖ ≤ ‖α i - α₀ i‖ + ‖α₀ i‖ := by
        simpa using norm_add_le (α i - α₀ i) (α₀ i)
      linarith [hα_dist i, hnorm i]
    have hnj : ‖α j‖ < 3 / 5 := by
      have htri : ‖α j‖ ≤ ‖α j - α₀ j‖ + ‖α₀ j‖ := by
        simpa using norm_add_le (α j - α₀ j) (α₀ j)
      linarith [hα_dist j, hnorm j]
    rw [st_dist, ← Real.sqrt_mul (by positivity)]
    have hden_le : Real.sqrt ((1 + ‖α i‖ ^ 2) * (1 + ‖α j‖ ^ 2)) ≤ 34 / 25 := by
      have h1 : (1 + ‖α i‖ ^ 2) * (1 + ‖α j‖ ^ 2) ≤ (34 / 25 : ℝ) ^ 2 := by
        have hi2 : 1 + ‖α i‖ ^ 2 ≤ 34 / 25 := by nlinarith [norm_nonneg (α i)]
        have hj2 : 1 + ‖α j‖ ^ 2 ≤ 34 / 25 := by nlinarith [norm_nonneg (α j)]
        nlinarith
      calc Real.sqrt ((1 + ‖α i‖ ^ 2) * (1 + ‖α j‖ ^ 2))
          ≤ Real.sqrt ((34 / 25 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 34 / 25 := Real.sqrt_sq (by positivity)
    have hden_pos : 0 < Real.sqrt ((1 + ‖α i‖ ^ 2) * (1 + ‖α j‖ ^ 2)) := by positivity
    rw [lt_div_iff₀ hden_pos]
    linarith

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
end
