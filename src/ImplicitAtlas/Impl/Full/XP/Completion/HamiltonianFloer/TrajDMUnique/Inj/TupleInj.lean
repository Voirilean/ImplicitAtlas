import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.PairedCriterion

/-!
# Injectivity of the Canonical Cross-Ratio Tuple

Proves `point_eq_of_tripleMap_eq` and `canonicalCrossRatioTuple_injective` on
`DM.PointedClasses 0 n` for all `n ≥ 3`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

/-- On a single stable genus-0 curve `M` (`n ≥ 3`), two points `x, y ∈ M.val.curve.C` with the
same `tripleMap M.val t`-image for every `t : MarkTriple n` must be equal. -/
lemma point_eq_of_tripleMap_eq {n : ℕ} (M : DM.StableMarked 0 n)
    {x y : M.val.curve.C} (h : ∀ t : MarkTriple n, tripleMap M.val t x = tripleMap M.val t y) :
    x = y := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  by_contra hne
  have hstep : ∀ (k : ℕ) (a b : M.val.curve.N),
      M.val.curve.ν a = x → M.val.curve.ν b = y →
      (∀ (ha : a ∈ M.val.curve.branchPoints), ConnectedComponents.mk b ∈ side hgen ha →
        (side hgen ha).ncard ≤ k) → False := by
    intro k
    induction k with
    | zero =>
      intro a b haν hbν hle
      obtain ⟨t, ht⟩ := exists_triple_with_median M (ConnectedComponents.mk a)
      have heq := h t
      rw [← haν, ← hbν] at heq
      unfold tripleMap at heq
      rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν, threeMarkLift_of_mem M.val _ _ _ ht.symm] at heq
      by_cases habK : ConnectedComponents.mk b = tripleMedian M.val t
      · rw [threeMarkLift_of_mem M.val _ _ _ habK] at heq
        have hab := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        exact hne (haν.symm.trans ((congrArg M.val.curve.ν hab).trans hbν))
      · rw [threeMarkLift_of_ne M.val _ _ _ habK] at heq
        have ha_eq : a = dir hgen (Ne.symm habK) :=
          congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        have ha_br : a ∈ M.val.curve.branchPoints := ha_eq ▸ dir_mem_branchPoints hgen (Ne.symm habK)
        have hb_in : ConnectedComponents.mk b ∈ side hgen ha_br := by
          have := mem_side_dir hgen (Ne.symm habK)
          convert this using 2
        haveI : Finite (ConnectedComponents M.val.curve.N) := finite_connectedComponents_N M.val.curve
        have hpos : 0 < (side hgen ha_br).ncard :=
          (Set.ncard_pos (Set.toFinite _)).2 ⟨ConnectedComponents.mk b, hb_in⟩
        have h0 := hle ha_br hb_in
        omega
    | succ m ih =>
      intro a b haν hbν hle
      obtain ⟨t, ht⟩ := exists_triple_with_median M (ConnectedComponents.mk a)
      have heq := h t
      rw [← haν, ← hbν] at heq
      unfold tripleMap at heq
      rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν, threeMarkLift_of_mem M.val _ _ _ ht.symm] at heq
      by_cases habK : ConnectedComponents.mk b = tripleMedian M.val t
      · rw [threeMarkLift_of_mem M.val _ _ _ habK] at heq
        have hab := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        exact hne (haν.symm.trans ((congrArg M.val.curve.ν hab).trans hbν))
      · rw [threeMarkLift_of_ne M.val _ _ _ habK] at heq
        have ha_eq : a = dir hgen (Ne.symm habK) :=
          congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        have ha_br : a ∈ M.val.curve.branchPoints := ha_eq ▸ dir_mem_branchPoints hgen (Ne.symm habK)
        have hb_in : ConnectedComponents.mk b ∈ side hgen ha_br := by
          have := mem_side_dir hgen (Ne.symm habK)
          convert this using 2
        refine ih (M.val.curve.partner a) b ((M.val.curve.ν_partner a).trans haν) hbν ?_
        intro hpa_br hb_in'
        have hsp : side hgen hpa_br = (side hgen ha_br)ᶜ := by
          have := side_partner hgen ha_br
          convert this using 2
        rw [hsp] at hb_in'
        exact False.elim (hb_in' hb_in)
  obtain ⟨a, haν⟩ := M.val.curve.ν_surjective x
  obtain ⟨b, hbν⟩ := M.val.curve.ν_surjective y
  haveI : Finite (ConnectedComponents M.val.curve.N) := finite_connectedComponents_N M.val.curve
  exact hstep (Nat.card (ConnectedComponents M.val.curve.N)) a b haν hbν fun ha _ => by
    have : (side hgen ha).ncard ≤ (Set.univ : Set (ConnectedComponents M.val.curve.N)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [Set.ncard_univ] at this

private lemma canonicalCrossRatioTuple_mk {n : ℕ} (hn : 3 ≤ n)
    (M : DM.StableMarked 0 n) (z : M.val.curve.C) :
    canonicalCrossRatioTuple threeMarkMapExistsUnique n hn
        (Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation 0 n)) ⟨M, z⟩) =
      (fun t => tripleMap M.val t z, fun q => tripleMap M.val q.1 (M.val.mark q.2)) := by
  ext t
  · change canonicalThreeMarkMap threeMarkMapExistsUnique hn M t z = tripleMap M.val t z
    rw [canonicalThreeMarkMap_eq hn M t]
  · change canonicalThreeMarkMap threeMarkMapExistsUnique hn M t.1 (M.val.mark t.2) =
      tripleMap M.val t.1 (M.val.mark t.2)
    rw [canonicalThreeMarkMap_eq hn M t.1]

/-- For every `n ≥ 3`, `canonicalCrossRatioTuple threeMarkMapExistsUnique n hn` is injective on
`DM.PointedClasses 0 n`. -/
theorem canonicalCrossRatioTuple_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (canonicalCrossRatioTuple threeMarkMapExistsUnique n hn) := by
  intro p₁ p₂ hp
  induction p₁ using Quotient.inductionOn with
  | h q₁ =>
    induction p₂ using Quotient.inductionOn with
    | h q₂ =>
      rcases q₁ with ⟨M₁, z₁⟩
      rcases q₂ with ⟨M₂, z₂⟩
      rw [canonicalCrossRatioTuple_mk hn, canonicalCrossRatioTuple_mk hn, Prod.mk.injEq] at hp
      have hpt : ∀ t : MarkTriple n, tripleMap M₁.val t z₁ = tripleMap M₂.val t z₂ :=
        fun t => congrFun hp.1 t
      have hmk : ∀ (t : MarkTriple n) (l : Fin n),
          tripleMap M₁.val t (M₁.val.mark l) = tripleMap M₂.val t (M₂.val.mark l) :=
        fun t l => congrFun hp.2 (t, l)
      have hmed_iff : ∀ t t' : MarkTriple n,
          tripleMedian M₁.val t' = tripleMedian M₁.val t ↔
            tripleMedian M₂.val t' = tripleMedian M₂.val t := by
        intro t t'
        rw [tripleMedian_eq_iff M₁ t t', tripleMedian_eq_iff M₂ t t']
        simp only [hmk]
      have hindep : ∀ (t t' : MarkTriple n)
          (ht : tripleMedian M₁.val t' = tripleMedian M₁.val t)
          (x : M₁.val.curve.N) (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩)).1 =
            ((tripleChart M₂.val t').symm (tripleChart M₁.val t' ⟨x, ht.symm ▸ hx⟩)).1 := by
        intro t t' ht x hx
        have ht2 : tripleMedian M₂.val t' = tripleMedian M₂.val t := (hmed_iff t t').1 ht
        let cast₁ : (⟨compSet M₁.val.curve (tripleMedian M₁.val t), (isClopen_compSet M₁.val.curve _).2⟩ :
            TopologicalSpace.Opens M₁.val.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
            (⟨compSet M₁.val.curve (tripleMedian M₁.val t'), (isClopen_compSet M₁.val.curve _).2⟩ :
            TopologicalSpace.Opens M₁.val.curve.N) :=
          { toFun := fun u => ⟨u.1, ht.symm ▸ u.2⟩
            invFun := fun u => ⟨u.1, ht ▸ u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            contMDiff_toFun := contMDiff_to_opens contMDiff_subtype_val
            contMDiff_invFun := contMDiff_to_opens contMDiff_subtype_val }
        let cast₂ : (⟨compSet M₂.val.curve (tripleMedian M₂.val t), (isClopen_compSet M₂.val.curve _).2⟩ :
            TopologicalSpace.Opens M₂.val.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
            (⟨compSet M₂.val.curve (tripleMedian M₂.val t'), (isClopen_compSet M₂.val.curve _).2⟩ :
            TopologicalSpace.Opens M₂.val.curve.N) :=
          { toFun := fun u => ⟨u.1, ht2.symm ▸ u.2⟩
            invFun := fun u => ⟨u.1, ht2 ▸ u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            contMDiff_toFun := contMDiff_to_opens contMDiff_subtype_val
            contMDiff_invFun := contMDiff_to_opens contMDiff_subtype_val }
        let φ₁ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
          (tripleChart M₁.val t).symm.trans (cast₁.trans (tripleChart M₁.val t'))
        let φ₂ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
          (tripleChart M₂.val t).symm.trans (cast₂.trans (tripleChart M₂.val t'))
        have hgen₁ : M₁.val.curve.arithmeticGenus = 0 := by simpa using M₁.val.genus_eq
        have hgen₂ : M₂.val.curve.arithmeticGenus = 0 := by simpa using M₂.val.genus_eq
        have hphi : ∀ (s : AN.RiemannSphere), φ₁ s = φ₂ s := by
          have hfix := riemannSphere_aut_fix_three (φ₁.symm.trans φ₂)
            (OnePoint.some 0) (OnePoint.some 1) OnePoint.infty
            (fun h => zero_ne_one (OnePoint.coe_injective h))
            (OnePoint.coe_ne_infty 1) (OnePoint.coe_ne_infty 0)
          have hact₁ : ∀ m : Fin n, φ₁ (tripleMap M₁.val t (M₁.val.mark m)) =
              tripleMap M₁.val t' (M₁.val.mark m) := fun m => by
            rw [tripleMap_mark_eq M₁.val t m, tripleMap_mark_eq M₁.val t' m]
            show tripleChart M₁.val t' (cast₁ ((tripleChart M₁.val t).symm (tripleChart M₁.val t _))) = _
            rw [(tripleChart M₁.val t).symm_apply_apply]
            congr 1; apply Subtype.ext
            change specialPointOn hgen₁ (tripleMedian M₁.val t) _ =
              specialPointOn hgen₁ (tripleMedian M₁.val t') _
            rw [ht]
          have hact₂ : ∀ m : Fin n, φ₂ (tripleMap M₂.val t (M₂.val.mark m)) =
              tripleMap M₂.val t' (M₂.val.mark m) := fun m => by
            rw [tripleMap_mark_eq M₂.val t m, tripleMap_mark_eq M₂.val t' m]
            show tripleChart M₂.val t' (cast₂ ((tripleChart M₂.val t).symm (tripleChart M₂.val t _))) = _
            rw [(tripleChart M₂.val t).symm_apply_apply]
            congr 1; apply Subtype.ext
            change specialPointOn hgen₂ (tripleMedian M₂.val t) _ =
              specialPointOn hgen₂ (tripleMedian M₂.val t') _
            rw [ht2]
          have hfix0 : (φ₁.symm.trans φ₂) (OnePoint.some 0) = OnePoint.some 0 := by
            have h1 : φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.1)) = OnePoint.some 0 := by
              rw [hact₁ t'.1.1]; exact threeMarkMap_mark_i M₁.val t'.2.1 t'.2.2.1 t'.2.2.2
            have h2 : φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.1)) = OnePoint.some 0 := by
              rw [hact₂ t'.1.1]; exact threeMarkMap_mark_i M₂.val t'.2.1 t'.2.2.1 t'.2.2.2
            change φ₂ (φ₁.symm (OnePoint.some 0)) = OnePoint.some 0
            calc φ₂ (φ₁.symm (OnePoint.some 0))
                = φ₂ (φ₁.symm (φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.1)))) := by rw [h1]
              _ = φ₂ (tripleMap M₁.val t (M₁.val.mark t'.1.1)) := by rw [φ₁.symm_apply_apply]
              _ = φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.1)) := by rw [hmk t t'.1.1]
              _ = OnePoint.some 0 := h2
          have hfix1 : (φ₁.symm.trans φ₂) (OnePoint.some 1) = OnePoint.some 1 := by
            have h1 : φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.1)) = OnePoint.some 1 := by
              rw [hact₁ t'.1.2.1]; exact threeMarkMap_mark_j M₁.val t'.2.1 t'.2.2.1 t'.2.2.2
            have h2 : φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.1)) = OnePoint.some 1 := by
              rw [hact₂ t'.1.2.1]; exact threeMarkMap_mark_j M₂.val t'.2.1 t'.2.2.1 t'.2.2.2
            change φ₂ (φ₁.symm (OnePoint.some 1)) = OnePoint.some 1
            calc φ₂ (φ₁.symm (OnePoint.some 1))
                = φ₂ (φ₁.symm (φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.1)))) := by rw [h1]
              _ = φ₂ (tripleMap M₁.val t (M₁.val.mark t'.1.2.1)) := by rw [φ₁.symm_apply_apply]
              _ = φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.1)) := by rw [hmk t t'.1.2.1]
              _ = OnePoint.some 1 := h2
          have hfixInf : (φ₁.symm.trans φ₂) OnePoint.infty = OnePoint.infty := by
            have h1 : φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.2)) = OnePoint.infty := by
              rw [hact₁ t'.1.2.2]; exact threeMarkMap_mark_k M₁.val t'.2.1 t'.2.2.1 t'.2.2.2
            have h2 : φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.2)) = OnePoint.infty := by
              rw [hact₂ t'.1.2.2]; exact threeMarkMap_mark_k M₂.val t'.2.1 t'.2.2.1 t'.2.2.2
            change φ₂ (φ₁.symm OnePoint.infty) = OnePoint.infty
            calc φ₂ (φ₁.symm OnePoint.infty)
                = φ₂ (φ₁.symm (φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.2)))) := by rw [h1]
              _ = φ₂ (tripleMap M₁.val t (M₁.val.mark t'.1.2.2)) := by rw [φ₁.symm_apply_apply]
              _ = φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.2)) := by rw [hmk t t'.1.2.2]
              _ = OnePoint.infty := h2
          intro s
          have := hfix hfix0 hfix1 hfixInf (φ₁ s)
          change φ₂ (φ₁.symm (φ₁ s)) = φ₁ s at this
          rw [φ₁.symm_apply_apply] at this
          exact this.symm
        have hval := hphi (tripleChart M₁.val t ⟨x, hx⟩)
        change tripleChart M₁.val t' (cast₁ ((tripleChart M₁.val t).symm (tripleChart M₁.val t ⟨x, hx⟩))) =
          tripleChart M₂.val t' (cast₂ ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩))) at hval
        rw [(tripleChart M₁.val t).symm_apply_apply] at hval
        have hinv := congrArg (tripleChart M₂.val t').symm hval
        rw [(tripleChart M₂.val t').symm_apply_apply] at hinv
        exact (congrArg Subtype.val hinv).symm
      let pick₁ : ConnectedComponents M₁.val.curve.N → MarkTriple n :=
        fun K => Classical.choose (exists_triple_with_median M₁ K)
      have hpick₁ : ∀ K, tripleMedian M₁.val (pick₁ K) = K :=
        fun K => Classical.choose_spec (exists_triple_with_median M₁ K)
      let pick₂ : ConnectedComponents M₂.val.curve.N → MarkTriple n :=
        fun K => Classical.choose (exists_triple_with_median M₂ K)
      have hpick₂ : ∀ K, tripleMedian M₂.val (pick₂ K) = K :=
        fun K => Classical.choose_spec (exists_triple_with_median M₂ K)
      let fwd : M₁.val.curve.N → M₂.val.curve.N := fun x =>
        let t := pick₁ (ConnectedComponents.mk x)
        ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, (hpick₁ _).symm⟩)).1
      let bwd : M₂.val.curve.N → M₁.val.curve.N := fun y =>
        let t := pick₂ (ConnectedComponents.mk y)
        ((tripleChart M₁.val t).symm (tripleChart M₂.val t ⟨y, (hpick₂ _).symm⟩)).1
      have hfwd_eq : ∀ (t : MarkTriple n) (x : M₁.val.curve.N)
          (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          fwd x = ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩)).1 := by
        intro t x hx
        have ht : tripleMedian M₁.val (pick₁ (ConnectedComponents.mk x)) = tripleMedian M₁.val t :=
          (hpick₁ _).trans hx
        exact (hindep t (pick₁ (ConnectedComponents.mk x)) ht x hx).symm
      have hfwd_comp : ∀ (t : MarkTriple n) (x : M₁.val.curve.N)
          (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          ConnectedComponents.mk (fwd x) = tripleMedian M₂.val t := by
        intro t x hx
        rw [hfwd_eq t x hx]
        exact ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩)).2
      have hfwd_chart : ∀ (t : MarkTriple n) (x : M₁.val.curve.N)
          (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          tripleChart M₂.val t ⟨fwd x, hfwd_comp t x hx⟩ = tripleChart M₁.val t ⟨x, hx⟩ := by
        intro t x hx
        have hsub : (⟨fwd x, hfwd_comp t x hx⟩ :
            (⟨compSet M₂.val.curve (tripleMedian M₂.val t), (isClopen_compSet M₂.val.curve _).2⟩ :
              TopologicalSpace.Opens M₂.val.curve.N)) =
            (tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩) :=
          Subtype.ext (hfwd_eq t x hx)
        rw [hsub, (tripleChart M₂.val t).apply_symm_apply]
      have hleft : Function.LeftInverse bwd fwd := by
        intro x
        set t := pick₁ (ConnectedComponents.mk x)
        have hx : ConnectedComponents.mk x = tripleMedian M₁.val t := (hpick₁ _).symm
        set t' := pick₂ (ConnectedComponents.mk (fwd x))
        have ht2 : tripleMedian M₂.val t' = tripleMedian M₂.val t :=
          (hpick₂ _).trans (hfwd_comp t x hx)
        have ht1 : tripleMedian M₁.val t' = tripleMedian M₁.val t := (hmed_iff t t').2 ht2
        have hy : ConnectedComponents.mk (fwd x) = tripleMedian M₂.val t' := (hpick₂ _).symm
        have h1 := hfwd_chart t' x (hx.trans ht1.symm)
        have hsub : (⟨fwd x, hfwd_comp t' x (hx.trans ht1.symm)⟩ :
            (⟨compSet M₂.val.curve (tripleMedian M₂.val t'), (isClopen_compSet M₂.val.curve _).2⟩ :
              TopologicalSpace.Opens M₂.val.curve.N)) = ⟨fwd x, hy⟩ := rfl
        show ((tripleChart M₁.val t').symm (tripleChart M₂.val t' ⟨fwd x, hy⟩)).1 = x
        rw [← hsub, h1, (tripleChart M₁.val t').symm_apply_apply]
      have hright : Function.RightInverse bwd fwd := by
        intro y
        set t := pick₂ (ConnectedComponents.mk y)
        have hy : ConnectedComponents.mk y = tripleMedian M₂.val t := (hpick₂ _).symm
        have hbx : ConnectedComponents.mk (bwd y) = tripleMedian M₁.val t :=
          ((tripleChart M₁.val t).symm (tripleChart M₂.val t ⟨y, hy⟩)).2
        rw [hfwd_eq t (bwd y) hbx]
        have hsub : (⟨bwd y, hbx⟩ :
            (⟨compSet M₁.val.curve (tripleMedian M₁.val t), (isClopen_compSet M₁.val.curve _).2⟩ :
              TopologicalSpace.Opens M₁.val.curve.N)) =
            (tripleChart M₁.val t).symm (tripleChart M₂.val t ⟨y, hy⟩) := rfl
        rw [hsub, (tripleChart M₁.val t).apply_symm_apply, (tripleChart M₂.val t).symm_apply_apply]
      have hfwd_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω fwd := by
        intro x
        set t := pick₁ (ConnectedComponents.mk x)
        have hopen : IsOpen (compSet M₁.val.curve (tripleMedian M₁.val t)) :=
          (isClopen_compSet M₁.val.curve _).2
        have hx : x ∈ compSet M₁.val.curve (tripleMedian M₁.val t) := (hpick₁ _).symm
        have hloc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun u : (⟨compSet M₁.val.curve (tripleMedian M₁.val t), hopen⟩ :
              TopologicalSpace.Opens M₁.val.curve.N) => fwd u.1) ⟨x, hx⟩ := by
          have heq : (fun u : (⟨compSet M₁.val.curve (tripleMedian M₁.val t), hopen⟩ :
              TopologicalSpace.Opens M₁.val.curve.N) => fwd u.1) =
              fun u => ((tripleChart M₂.val t).symm (tripleChart M₁.val t u)).1 :=
            funext fun u => hfwd_eq t u.1 u.2
          rw [heq]
          exact (contMDiff_subtype_val.comp
            ((tripleChart M₂.val t).symm.contMDiff.comp (tripleChart M₁.val t).contMDiff)) ⟨x, hx⟩
        exact contMDiffAt_subtype_iff.1 hloc
      have hbwd_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω bwd := by
        intro y
        set t := pick₂ (ConnectedComponents.mk y)
        have hopen : IsOpen (compSet M₂.val.curve (tripleMedian M₂.val t)) :=
          (isClopen_compSet M₂.val.curve _).2
        have hy : y ∈ compSet M₂.val.curve (tripleMedian M₂.val t) := (hpick₂ _).symm
        have hloc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun u : (⟨compSet M₂.val.curve (tripleMedian M₂.val t), hopen⟩ :
              TopologicalSpace.Opens M₂.val.curve.N) => bwd u.1) ⟨y, hy⟩ := by
          have heq : (fun u : (⟨compSet M₂.val.curve (tripleMedian M₂.val t), hopen⟩ :
              TopologicalSpace.Opens M₂.val.curve.N) => bwd u.1) =
              fun u => ((tripleChart M₁.val t).symm (tripleChart M₂.val t u)).1 := by
            funext u
            set z := ((tripleChart M₁.val t).symm (tripleChart M₂.val t u)).1
            have hz : ConnectedComponents.mk z = tripleMedian M₁.val t :=
              ((tripleChart M₁.val t).symm (tripleChart M₂.val t u)).2
            have hfz : fwd z = u.1 := by
              rw [hfwd_eq t z hz]
              have hsub : (⟨z, hz⟩ : _) = (tripleChart M₁.val t).symm (tripleChart M₂.val t u) := rfl
              rw [hsub, (tripleChart M₁.val t).apply_symm_apply, (tripleChart M₂.val t).symm_apply_apply]
            have := hleft z
            rwa [hfz] at this
          rw [heq]
          exact (contMDiff_subtype_val.comp
            ((tripleChart M₁.val t).symm.contMDiff.comp (tripleChart M₂.val t).contMDiff)) ⟨y, hy⟩
        exact contMDiffAt_subtype_iff.1 hloc
      let L : M₁.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M₂.val.curve.N :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          contMDiff_toFun := hfwd_hol
          contMDiff_invFun := hbwd_hol }
      have hL_paired : ∀ a b : M₁.val.curve.N,
          M₁.val.curve.Paired a b ↔ M₂.val.curve.Paired (L a) (L b) := by
        intro a b
        set t₁ := pick₁ (ConnectedComponents.mk a)
        set t₂ := pick₁ (ConnectedComponents.mk b)
        have ha : ConnectedComponents.mk a = tripleMedian M₁.val t₁ := (hpick₁ _).symm
        have hb : ConnectedComponents.mk b = tripleMedian M₁.val t₂ := (hpick₁ _).symm
        have hLa : ConnectedComponents.mk (L a) = tripleMedian M₂.val t₁ := hfwd_comp t₁ a ha
        have hLb : ConnectedComponents.mk (L b) = tripleMedian M₂.val t₂ := hfwd_comp t₂ b hb
        have h1 := paired_iff_mark_fibres_compl M₁ t₁ t₂ ⟨a, ha⟩ ⟨b, hb⟩
        have h2 := paired_iff_mark_fibres_compl M₂ t₁ t₂ ⟨L a, hLa⟩ ⟨L b, hLb⟩
        rw [h1, h2]
        have hca : tripleChart M₂.val t₁ ⟨L a, hLa⟩ = tripleChart M₁.val t₁ ⟨a, ha⟩ :=
          hfwd_chart t₁ a ha
        have hcb : tripleChart M₂.val t₂ ⟨L b, hLb⟩ = tripleChart M₁.val t₂ ⟨b, hb⟩ :=
          hfwd_chart t₂ b hb
        simp only [ne_eq, hca, hcb, hmk, hmed_iff t₂ t₁]
      have hL_ν : ∀ a b : M₁.val.curve.N, M₁.val.curve.ν a = M₁.val.curve.ν b ↔
          M₂.val.curve.ν (L a) = M₂.val.curve.ν (L b) := by
        intro a b
        constructor
        · intro h
          by_cases hab : a = b
          · rw [hab]
          · exact ((hL_paired a b).1 ⟨hab, h⟩).2
        · intro h
          by_cases hab : a = b
          · rw [hab]
          · exact ((hL_paired a b).2 ⟨fun h' => hab (L.toEquiv.injective h'), h⟩).2
      have hL_mark : ∀ l : Fin n,
          L (smoothLift (M₁.val.mark_not_mem_nodes l)) =
            smoothLift (M₂.val.mark_not_mem_nodes l) := by
        intro l
        set p₁ := smoothLift (M₁.val.mark_not_mem_nodes l)
        set t := pick₁ (ConnectedComponents.mk p₁)
        have hp₁ : ConnectedComponents.mk p₁ = tripleMedian M₁.val t := (hpick₁ _).symm
        have hp₂ : ConnectedComponents.mk (smoothLift (M₂.val.mark_not_mem_nodes l)) =
            tripleMedian M₂.val t := by
          rw [mark_on_median_iff M₂ t l]
          have h1 := (mark_on_median_iff M₁ t l).1 hp₁
          intro l' hl'
          rw [← hmk t l', ← hmk t l]
          exact h1 l' hl'
        have hgen₁ : M₁.val.curve.arithmeticGenus = 0 := by simpa using M₁.val.genus_eq
        have hgen₂ : M₂.val.curve.arithmeticGenus = 0 := by simpa using M₂.val.genus_eq
        have hch1 : tripleChart M₁.val t ⟨p₁, hp₁⟩ = tripleMap M₁.val t (M₁.val.mark l) := by
          rw [tripleMap_mark_eq M₁.val t l]
          congr 1; exact Subtype.ext (specialPointOn_of_eq hgen₁ hp₁).symm
        have hch2 : tripleChart M₂.val t ⟨smoothLift (M₂.val.mark_not_mem_nodes l), hp₂⟩ =
            tripleMap M₂.val t (M₂.val.mark l) := by
          rw [tripleMap_mark_eq M₂.val t l]
          congr 1; exact Subtype.ext (specialPointOn_of_eq hgen₂ hp₂).symm
        have heq := hfwd_chart t p₁ hp₁
        rw [hch1, hmk t l, ← hch2] at heq
        exact congrArg Subtype.val ((tripleChart M₂.val t).toEquiv.injective heq)
      let s₁ := Function.surjInv M₁.val.curve.ν_surjective
      let s₂ := Function.surjInv M₂.val.curve.ν_surjective
      have hs₁ : ∀ c, M₁.val.curve.ν (s₁ c) = c := Function.surjInv_eq M₁.val.curve.ν_surjective
      have hs₂ : ∀ c, M₂.val.curve.ν (s₂ c) = c := Function.surjInv_eq M₂.val.curve.ν_surjective
      let e : MarkedCurve.Iso M₁.val M₂.val :=
        { lift := L
          hom :=
            { toFun := fun c => M₂.val.curve.ν (L (s₁ c))
              invFun := fun c => M₁.val.curve.ν (L.symm (s₂ c))
              left_inv := fun c => by
                change M₁.val.curve.ν (L.symm (s₂ (M₂.val.curve.ν (L (s₁ c))))) = c
                have h1 : M₂.val.curve.ν (L (L.symm (s₂ (M₂.val.curve.ν (L (s₁ c)))))) =
                    M₂.val.curve.ν (L (s₁ c)) := by
                  rw [L.apply_symm_apply, hs₂]
                exact ((hL_ν _ _).2 h1).trans (hs₁ c)
              right_inv := fun c => by
                change M₂.val.curve.ν (L (s₁ (M₁.val.curve.ν (L.symm (s₂ c))))) = c
                have h1 : M₁.val.curve.ν (s₁ (M₁.val.curve.ν (L.symm (s₂ c)))) =
                    M₁.val.curve.ν (L.symm (s₂ c)) := hs₁ _
                have h2 := (hL_ν _ _).1 h1
                rwa [L.apply_symm_apply, hs₂] at h2 }
          hom_ν := fun a => by
            change M₂.val.curve.ν (L (s₁ (M₁.val.curve.ν a))) = M₂.val.curve.ν (L a)
            exact (hL_ν _ _).1 (hs₁ (M₁.val.curve.ν a))
          hom_mark := fun l => by
            change M₂.val.curve.ν (L (s₁ (M₁.val.mark l))) = M₂.val.mark l
            rw [← smoothLift_ν (M₁.val.mark_not_mem_nodes l),
              (hL_ν _ _).1 (hs₁ _), hL_mark l, smoothLift_ν] }
      have hez : e.hom z₁ = z₂ := by
        refine point_eq_of_tripleMap_eq M₂ fun t => ?_
        rw [tripleMap_iso_invariant e t z₁]
        exact hpt t
      exact Quotient.sound ⟨e.hom, (DM.iso_mem_iff).2 ⟨e, rfl⟩, e.hom_mark, hez⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj
