import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence

/-!
# Gromov basis, part 3: nearby points have nearby bases (`XT3_GWGB_NEAR`)

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), Definition 9.1.3, p. 95 and footnote 30:
if `y` lies in a small forgotten ball around `x`, some basic neighborhood of `y` is
contained in the given ball around `x`.

The marking witnessing `y` is completed to a rigidification of the domain of `y`,
and the extra labels are then forgotten one at a time.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Near

open private stableRange_of_rigid exists_stabilization exists_delta_of_continuous_prod
  graphClose_image_of_uniform exists_eta_forbidding_unstable addMarks_snoc_eq_addMark
  dropAux_mark_eq dropLastExtra from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- Any family of legal marks extending a stable one is stable. -/
private lemma stable_extension {c : StableMap J β g n} {ℓ : ℕ} (L₀ : ExtraMarks c ℓ) :
    ∀ (k : ℕ) (y : Fin (ℓ + k) → c.domain.curve.C)
      (hy : legalMarks c.domain.curve.ν (Sum.elim c.domain.mark y ∘ finSumFinEquiv.symm)),
      (∀ j, y (Fin.castAdd k j) = L₀.y j) →
      IsStable (markedRelation g (n + (ℓ + k))) (addMarks c.domain (ℓ + k) y hy) := by
  intro k
  induction k with
  | zero =>
    intro y hy h
    have e : y = L₀.y := funext fun j => h j
    subst e
    exact L₀.stable
  | succ k ih =>
    intro y hy h
    let y' : Fin (ℓ + k) → c.domain.curve.C := fun i => y i.castSucc
    have heq : Sum.elim c.domain.mark y' ∘ finSumFinEquiv.symm =
        fun i : Fin (n + (ℓ + k)) =>
          (Sum.elim c.domain.mark y ∘ finSumFinEquiv.symm) i.castSucc := by
      funext i
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ + k)).surjective i
      cases z with
      | inl a =>
        have hc : (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin (ℓ + k))).castSucc =
            finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin (ℓ + k + 1)) := by ext; simp
        have e1 : (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin (ℓ + k + 1))) :
            Fin n ⊕ Fin (ℓ + k + 1)) = Sum.inl a := Equiv.symm_apply_apply _ _
        show _ = Sum.elim c.domain.mark y (finSumFinEquiv.symm _)
        rw [hc]
        refine Eq.trans ?_ (congrArg (Sum.elim c.domain.mark y) e1).symm
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      | inr b =>
        have hc : (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin (ℓ + k))).castSucc =
            finSumFinEquiv (Sum.inr b.castSucc : Fin n ⊕ Fin (ℓ + k + 1)) := by ext; simp
        have e1 : (finSumFinEquiv.symm
            (finSumFinEquiv (Sum.inr b.castSucc : Fin n ⊕ Fin (ℓ + k + 1))) :
            Fin n ⊕ Fin (ℓ + k + 1)) = Sum.inr b.castSucc := Equiv.symm_apply_apply _ _
        show _ = Sum.elim c.domain.mark y (finSumFinEquiv.symm _)
        rw [hc]
        refine Eq.trans ?_ (congrArg (Sum.elim c.domain.mark y) e1).symm
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        rfl
    have hy' : legalMarks c.domain.curve.ν
        (Sum.elim c.domain.mark y' ∘ finSumFinEquiv.symm) := by
      rw [heq]
      exact ⟨hy.1.comp (Fin.castSucc_injective _), fun i => hy.2 i.castSucc⟩
    have hst := ih y' hy' (fun j => h j)
    let z : c.domain.curve.C := y (Fin.last (ℓ + k))
    have hlast : (Sum.elim c.domain.mark y ∘ finSumFinEquiv.symm)
        (finSumFinEquiv (Sum.inr (Fin.last (ℓ + k)) : Fin n ⊕ Fin (ℓ + k + 1))) = z := by
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
    have hz : z ∉ c.domain.curve.nodes := by
      intro hnode
      obtain ⟨u, v, hne, hu, hv⟩ := hnode
      exact hy.2 (finSumFinEquiv (Sum.inr (Fin.last (ℓ + k)) : Fin n ⊕ Fin (ℓ + k + 1)))
        ⟨u, v, hne, hu.trans hlast.symm, hv.trans hlast.symm⟩
    have hzm : z ∉ Set.range (addMarks c.domain (ℓ + k) y' hy').mark := by
      rintro ⟨i, hi⟩
      have h1 : (Sum.elim c.domain.mark y ∘ finSumFinEquiv.symm) i.castSucc =
          (Sum.elim c.domain.mark y ∘ finSumFinEquiv.symm)
            (finSumFinEquiv (Sum.inr (Fin.last (ℓ + k)) : Fin n ⊕ Fin (ℓ + k + 1))) := by
        have h2 : (Sum.elim c.domain.mark y' ∘ finSumFinEquiv.symm) i = z := hi
        rw [heq] at h2
        exact h2.trans hlast.symm
      have h3 := congrArg Fin.val (hy.1 h1)
      have h4 := i.isLt
      simp at h3
      omega
    have aux : ∀ (w : Fin (ℓ + k + 1) → c.domain.curve.C)
        (hw : legalMarks c.domain.curve.ν (Sum.elim c.domain.mark w ∘ finSumFinEquiv.symm)),
        w = Fin.snoc (α := fun _ => c.domain.curve.C) y' z →
        IsStable (markedRelation g (n + (ℓ + k + 1))) (addMarks c.domain (ℓ + k + 1) w hw) := by
      intro w hw e
      subst e
      rw [addMarks_snoc_eq_addMark hst z hz hzm hw]
      exact stable_addMark ⟨_, hst⟩ z hz hzm
    exact aux y hy (Fin.snoc_init_self (α := fun _ => c.domain.curve.C) y).symm

/-- A stable marking of `b` can be completed to a rigidification of its domain. -/
private lemma exists_rig_extending {b : StableMap J β g n} {ℓ : ℕ} (L : ExtraMarks b ℓ) :
    ∃ (r : ℕ) (y : Fin (ℓ + r) → b.domain.curve.C)
      (hy : legalMarks b.domain.curve.ν (Sum.elim b.domain.mark y ∘ finSumFinEquiv.symm)),
      Subsingleton (automorphismGroup (markedRelation g (n + (ℓ + r)))
        (addMarks b.domain (ℓ + r) y hy)) ∧
      ∀ j, y (Fin.castAdd r j) = L.y j := by
  obtain ⟨τ⟩ := ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.rigidificationExistence g (n + ℓ)
    L.curve.val
  let y : Fin (ℓ + τ.ℓ) → b.domain.curve.C := Fin.append L.y τ.y
  have hmarks : ∀ i : Fin (n + ℓ + τ.ℓ),
      (addMarks L.curve.val τ.ℓ τ.y τ.hy).mark i =
        (Sum.elim b.domain.mark y ∘ finSumFinEquiv.symm) (Fin.cast (Nat.add_assoc n ℓ τ.ℓ) i) := by
    intro i
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n + ℓ) (n := τ.ℓ)).surjective i
    cases z with
    | inl p =>
      obtain ⟨q, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective p
      cases q with
      | inl a =>
        have hc : Fin.cast (Nat.add_assoc n ℓ τ.ℓ)
            (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin ℓ)) :
              Fin (n + ℓ) ⊕ Fin τ.ℓ)) =
            finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin (ℓ + τ.ℓ)) := by ext; simp
        rw [hc]
        simp [addMarks, ExtraMarks.curve]
      | inr j =>
        have hc : Fin.cast (Nat.add_assoc n ℓ τ.ℓ)
            (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin ℓ)) :
              Fin (n + ℓ) ⊕ Fin τ.ℓ)) =
            finSumFinEquiv (Sum.inr (Fin.castAdd τ.ℓ j) : Fin n ⊕ Fin (ℓ + τ.ℓ)) := by ext; simp
        rw [hc]
        simp [addMarks, ExtraMarks.curve, y, Fin.append_left]
    | inr t =>
      have hc : Fin.cast (Nat.add_assoc n ℓ τ.ℓ)
          (finSumFinEquiv (Sum.inr t : Fin (n + ℓ) ⊕ Fin τ.ℓ)) =
          finSumFinEquiv (Sum.inr (Fin.natAdd ℓ t) : Fin n ⊕ Fin (ℓ + τ.ℓ)) := by
        ext; simp [Nat.add_assoc]
      rw [hc]
      simp [addMarks, y, Fin.append_right]
  have hback : ∀ i : Fin (n + (ℓ + τ.ℓ)),
      (Sum.elim b.domain.mark y ∘ finSumFinEquiv.symm) i =
        (addMarks L.curve.val τ.ℓ τ.y τ.hy).mark (Fin.cast (Nat.add_assoc n ℓ τ.ℓ).symm i) := by
    intro i
    rw [hmarks]
    congr 1
  have hy : legalMarks b.domain.curve.ν (Sum.elim b.domain.mark y ∘ finSumFinEquiv.symm) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [hback i, hback j] at hij
      have h := (addMarks L.curve.val τ.ℓ τ.y τ.hy).legal.1 hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · rw [hback i]
      exact (addMarks L.curve.val τ.ℓ τ.y τ.hy).legal.2 _
  refine ⟨τ.ℓ, y, hy, ?_, fun j => Fin.append_left L.y τ.y j⟩
  haveI := τ.rigid
  refine ⟨fun σ₁ σ₂ => ?_⟩
  have hproj : ∀ σ : automorphismGroup (markedRelation g (n + (ℓ + τ.ℓ)))
      (addMarks b.domain (ℓ + τ.ℓ) y hy),
      ∃ σ' : automorphismGroup (markedRelation g (n + ℓ + τ.ℓ))
        (addMarks L.curve.val τ.ℓ τ.y τ.hy), σ'.val = σ.val := by
    intro σ
    obtain ⟨φ, hφ⟩ := iso_mem_iff.mp σ.property.1
    have hm : ∀ i : Fin (n + ℓ + τ.ℓ), σ.val ((addMarks L.curve.val τ.ℓ τ.y τ.hy).mark i) =
        (addMarks L.curve.val τ.ℓ τ.y τ.hy).mark i := fun i => by
      rw [hmarks i]
      exact σ.property.2 (Fin.cast (Nat.add_assoc n ℓ τ.ℓ) i)
    refine ⟨⟨σ.val, ⟨⟨⟨φ.lift, σ.val, fun z => by rw [← hφ]; exact φ.hom_ν z, hm⟩, rfl⟩, hm⟩⟩,
      rfl⟩
  obtain ⟨τ₁, hτ₁⟩ := hproj σ₁
  obtain ⟨τ₂, hτ₂⟩ := hproj σ₂
  exact Subtype.ext (hτ₁.symm.trans ((congrArg Subtype.val (Subsingleton.elim τ₁ τ₂)).trans hτ₂))

/-- Composite of the one-label forgetful maps down to the labels of the centre. -/
private lemma forget_tower (M : ClosedSymplectic E X) (D : GraphMetrics X) (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (ρ : DM.Rigidification a.domain) {η : ℝ}
    (hforbid : letI := D.product g (n + ρ.ℓ)
      ∀ (c : StableMap J β g n) (K : ConnectedComponents c.domain.curve.N),
        DM.unstableRational c.domain K →
        ∀ (q₀ : PointedClasses g (n + ρ.ℓ)),
          ¬ (∀ z : c.domain.curve.N, ConnectedComponents.mk z = K →
              ∃ v : a.domain.curve.C,
                dist (c.u (c.domain.curve.ν z), q₀)
                  (a.u v, intoUniversal (rigidCentre a ρ).curve v) < η)) :
    ∀ k : ℕ, ∃ H : PointedClasses g (n + (ρ.ℓ + k)) → PointedClasses g (n + ρ.ℓ),
      (letI := D.curves.points g (n + (ρ.ℓ + k))
       letI := D.curves.points g (n + ρ.ℓ)
       Continuous H) ∧
      (∀ (c : StableMap J β g n) (L₀ : ExtraMarks c ρ.ℓ) (L₁ : ExtraMarks c (ρ.ℓ + k)),
        (∀ j, L₁.y (Fin.castAdd k j) = L₀.y j) →
        ∀ w, H (intoUniversal L₁.curve w) = intoUniversal L₀.curve w) ∧
      (∀ (c : StableMap J β g n) (L' : ExtraMarks c (ρ.ℓ + k)),
        (letI := D.product g (n + ρ.ℓ)
         graphClose ((Prod.map id H) '' L'.image) (rigidCentre a ρ).image η) →
        ∃ L'' : ExtraMarks c ρ.ℓ, L''.image = (Prod.map id H) '' L'.image) := by
  have hsr0 : stableRange g (n + ρ.ℓ) := stableRange_of_rigid _ ρ.rigid
  obtain ⟨⟨A, hA⟩, hcf⟩ := hDM
  have hDM' : ((∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      DM.atlasComparison D.curves (A g k h) ∧ DM.lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves) :=
    ⟨⟨A, fun g k h => ⟨(hA g k h).2.1, (hA g k h).2.2.1⟩⟩, hcf⟩
  intro k
  induction k with
  | zero =>
    refine ⟨id, ?_, ?_, ?_⟩
    · exact @continuous_id _ (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
    · intro c L₀ L₁ h w
      have e : L₁.y = L₀.y := funext fun j => h j
      obtain ⟨y₁, l₁, s₁⟩ := L₁
      obtain ⟨y₀, l₀, s₀⟩ := L₀
      dsimp only at e
      subst e
      rfl
    · intro c L' _
      refine ⟨L', ?_⟩
      rw [Prod.map_id]
      exact (Set.image_id _).symm
  | succ k ih =>
    obtain ⟨H, hHc, hHid, hHdrop⟩ := ih
    have hsr : stableRange g (n + (ρ.ℓ + k)) := by unfold stableRange at hsr0 ⊢; omega
    obtain ⟨G, hGc, hGeval⟩ :=
      (ChoiceForget.proved D.curves hDM' hReord).1 g (n + (ρ.ℓ + k)) hsr
    have hforget : ∀ (c : StableMap J β g n) (L : ExtraMarks c (ρ.ℓ + k + 1))
        (hs : IsStable (markedRelation g (n + (ρ.ℓ + k)))
          (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L.curve.val)) (w : c.domain.curve.C),
        G (intoUniversal L.curve w) = intoUniversal (dropLastExtra L hs).curve w := by
      intro c L hs w
      let e_iso : MarkedCurve.Iso (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L.curve.val)
          (dropLastExtra L hs).curve.val :=
        { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) c.domain.curve.N ω
          hom := Equiv.refl c.domain.curve.C
          hom_ν := fun _ => rfl
          hom_mark := fun i => (congrFun (dropAux_mark_eq L) i).symm }
      let s₀ : Stabilization (n := n + (ρ.ℓ + k)) (r := 1) L.curve.val :=
        { range_ok := hsr
          target := (dropLastExtra L hs).curve
          contract := id
          contracts := Contraction.iso e_iso }
      exact hGeval L.curve s₀ w
    refine ⟨H ∘ G, ?_, ?_, ?_⟩
    · have : letI := D.curves.points g (n + (ρ.ℓ + k) + 1)
             letI := D.curves.points g (n + ρ.ℓ)
             Continuous (H ∘ G) := by
        letI := D.curves.points g (n + (ρ.ℓ + k) + 1)
        letI := D.curves.points g (n + (ρ.ℓ + k))
        letI := D.curves.points g (n + ρ.ℓ)
        exact hHc.comp hGc
      exact this
    · intro c L₀ L₁ h w
      have hleg : legalMarks c.domain.curve.ν
          (Sum.elim c.domain.mark (fun j : Fin (ρ.ℓ + k) => L₁.y j.castSucc) ∘
            finSumFinEquiv.symm) := by
        exact Eq.mpr (congrArg (legalMarks c.domain.curve.ν) (dropAux_mark_eq L₁))
          (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L₁.curve.val).legal
      have hs : IsStable (markedRelation g (n + (ρ.ℓ + k)))
          (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L₁.curve.val) := by
        have heq : addMarks c.domain (ρ.ℓ + k) (fun j => L₁.y j.castSucc) hleg =
            dropAux (n := n + (ρ.ℓ + k)) (r := 1) L₁.curve.val :=
          ChoiceForget.Remark.markedCurve_ext rfl (heq_of_eq (dropAux_mark_eq L₁))
        rw [← heq]
        exact stable_extension L₀ k _ hleg (fun j => h j)
      show H (G (intoUniversal L₁.curve w)) = _
      rw [hforget c L₁ hs w]
      exact hHid c L₀ (dropLastExtra L₁ hs) (fun j => h j) w
    · intro c L' hclose
      letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
      obtain ⟨s⟩ := exists_stabilization hsr (hA g (n + (ρ.ℓ + k)) hsr).2.2.1 L'.curve
      have hst_drop : IsStable (markedRelation g (n + (ρ.ℓ + k)))
          (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L'.curve.val) := by
        by_contra hns
        have hE := (singleForgetReduction g (n + (ρ.ℓ + k)) hsr L'.curve s).2 hns
        have hK_drop : unstableRational (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L'.curve.val)
            (ConnectedComponents.mk (lastLift L'.curve)) := by
          have hsc_step : ∃ B₁ p₁,
              ContractsOne (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L'.curve.val) B₁ p₁ := by
            generalize hp_eq : s.contract = p
            have hc : Contraction (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L'.curve.val)
                s.target.val p :=
              hp_eq ▸ s.contracts
            cases hc with
            | iso e =>
              exact absurd (IsStable.congr _ (markedIso_symm (markedIso_iff_nonemptyIso.mpr ⟨e⟩))
                s.target.property) hns
            | step hp _ => exact ⟨_, _, hp⟩
          obtain ⟨_, _, hp⟩ := hsc_step
          obtain ⟨-, -, K, hK, -⟩ := hp
          have hlast_eq : ConnectedComponents.mk (lastLift L'.curve) = K := by
            by_contra hne
            have hsub : specialOn L'.curve.val K ⊆
                specialOn (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L'.curve.val) K := by
              intro w hw
              rcases ImplicitAtlas.Full.DM.Impl.ForgetReduction.special_dropAux
                  L'.curve.val K (lastLift L'.curve) (lastLift_ν L'.curve) w hw with h | h
              · exact absurd (h ▸ hw.1) hne
              · exact h
            exact noUnstableRational_of_isStable g (n + (ρ.ℓ + k) + 1) L'.curve.val
              L'.curve.property K
              ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩
          rwa [hlast_eq]
        have hK_dom : unstableRational c.domain (ConnectedComponents.mk (lastLift L'.curve)) := by
          have hsub : specialOn c.domain (ConnectedComponents.mk (lastLift L'.curve)) ⊆
              specialOn (dropAux (n := n + (ρ.ℓ + k)) (r := 1) L'.curve.val)
                (ConnectedComponents.mk (lastLift L'.curve)) := by
            rintro w ⟨hwK, hbr | ⟨i, hi⟩⟩
            · exact ⟨hwK, Or.inl hbr⟩
            · refine ⟨hwK, Or.inr ⟨Fin.castAdd (ρ.ℓ + k) i, ?_⟩⟩
              change L'.curve.val.mark (Fin.castAdd 1 (Fin.castAdd (ρ.ℓ + k) i)) = c.domain.curve.ν w
              have h : Fin.castAdd 1 (Fin.castAdd (ρ.ℓ + k) i) =
                  finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin (ρ.ℓ + k + 1)) := by ext; simp
              rw [h]
              change Sum.elim c.domain.mark L'.y
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin (ρ.ℓ + k + 1)))) =
                c.domain.curve.ν w
              simpa using hi
          exact ⟨hK_drop.1, hK_drop.2.1.subset hsub,
            (Set.ncard_le_ncard hsub hK_drop.2.1).trans hK_drop.2.2⟩
        let q₀ : PointedClasses g (n + ρ.ℓ) :=
          H (G (intoUniversal L'.curve (c.domain.curve.ν (lastLift L'.curve))))
        refine hforbid c (ConnectedComponents.mk (lastLift L'.curve)) hK_dom q₀ fun z hzK => ?_
        have hz_br : z ∈ lastBranch L'.curve := ConnectedComponents.coe_eq_coe'.mp hzK
        have hsc_eq : s.contract (c.domain.curve.ν z) =
            s.contract (c.domain.curve.ν (lastLift L'.curve)) :=
          (hE.1 _ _).2 (Or.inr ⟨⟨z, hz_br, rfl⟩,
            ⟨lastLift L'.curve, mem_connectedComponent, rfl⟩⟩)
        have hG_eq : G (intoUniversal L'.curve (c.domain.curve.ν z)) =
            G (intoUniversal L'.curve (c.domain.curve.ν (lastLift L'.curve))) := by
          rw [hGeval L'.curve s, hsc_eq, ← hGeval L'.curve s]
        have hmem : (c.u (c.domain.curve.ν z), q₀) ∈ (Prod.map id (H ∘ G)) '' L'.image :=
          ⟨(c.u (c.domain.curve.ν z), intoUniversal L'.curve (c.domain.curve.ν z)),
            ⟨c.domain.curve.ν z, rfl⟩, Prod.ext rfl (congrArg H hG_eq)⟩
        obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hclose.1 _ hmem
        exact ⟨v, hv⟩
      let L₁ : ExtraMarks c (ρ.ℓ + k) := dropLastExtra L' hst_drop
      have hL₁ : L₁.image = (Prod.map id G) '' L'.image := by
        have hu : ∀ w : c.domain.curve.C,
            intoUniversal L₁.curve w = G (intoUniversal L'.curve w) :=
          fun w => (hforget c L' hst_drop w).symm
        ext p
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨(c.u w, intoUniversal L'.curve w), ⟨w, rfl⟩, Prod.ext rfl (hu w).symm⟩
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨w, Prod.ext rfl (hu w)⟩
      have himg : (Prod.map id H) '' L₁.image = (Prod.map id (H ∘ G)) '' L'.image := by
        rw [hL₁, Set.image_image]
        rfl
      obtain ⟨L'', hL''⟩ := hHdrop c L₁ (by rw [himg]; exact hclose)
      exact ⟨L'', hL''.trans himg⟩

/-- **Main theorem (`XT3_GWGB_NEAR`)**: the Gromov neighborhood bases refine at nearby points. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      DM.nearRefines (gromovBasis (J := J) (β := β) (g := g) (n := n) D) := by
  intro E X _ _ _ _ M D hDM hReord J β g n x U hU
  obtain ⟨a, ha, ρ, ε, hε, rfl⟩ := hU
  obtain ⟨η, hη, hηε, hforbid⟩ := exists_eta_forbidding_unstable M D hDM.2 J a ρ hε
  refine ⟨forgottenBall D a ρ (η/2), ⟨a, ha, ρ, η/2, half_pos hη, rfl⟩, ?_⟩
  rintro y ⟨b, hby, L, hL⟩
  obtain ⟨r, z, hz, hrig, hzL⟩ := exists_rig_extending L
  let σ : DM.Rigidification b.domain := ⟨ρ.ℓ + r, z, hz, hrig⟩
  obtain ⟨H, hHc, hHid, hHdrop⟩ := forget_tower M D hDM hReord a ρ hforbid r
  have hsr : stableRange g (n + ρ.ℓ) := stableRange_of_rigid _ ρ.rigid
  have hsr' : stableRange g (n + (ρ.ℓ + r)) := by unfold stableRange at hsr ⊢; omega
  obtain ⟨⟨A, hA⟩, -⟩ := hDM
  obtain ⟨δ, hδ, huc⟩ := exists_delta_of_continuous_prod M D
    (hA g (n + (ρ.ℓ + r)) hsr').2.1.2.2.1 H hHc (half_pos hη)
  refine ⟨forgottenBall D b σ δ, ⟨b, hby, σ, δ, hδ, rfl⟩, ?_⟩
  rintro _ ⟨c, rfl, L', hL'⟩
  letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
  letI : MetricSpace (X × PointedClasses g (n + (ρ.ℓ + r))) := D.product g (n + (ρ.ℓ + r))
  have h1 : graphClose ((Prod.map id H) '' L'.image)
      ((Prod.map id H) '' (rigidCentre b σ).image) (η/2) :=
    graphClose_image_of_uniform huc hL'
  have h2 : (Prod.map id H) '' (rigidCentre b σ).image = L.image := by
    have hu : ∀ w : b.domain.curve.C,
        H (intoUniversal (rigidCentre b σ).curve w) = intoUniversal L.curve w :=
      fun w => hHid b L (rigidCentre b σ) hzL w
    ext p
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, Prod.ext rfl (hu w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(b.u w, intoUniversal (rigidCentre b σ).curve w), ⟨w, rfl⟩, Prod.ext rfl (hu w)⟩
  rw [h2] at h1
  have hL2 : graphClose L.image (rigidCentre a ρ).image (η/2) := hL
  have h3 : graphClose ((Prod.map id H) '' L'.image) (rigidCentre a ρ).image η := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := h1.1 p hp
      obtain ⟨s, hs, hqs⟩ := hL2.1 q hq
      exact ⟨s, hs, lt_of_le_of_lt (dist_triangle p q s) (by linarith)⟩
    · obtain ⟨q, hq, hpq⟩ := hL2.2 p hp
      obtain ⟨s, hs, hqs⟩ := h1.2 q hq
      exact ⟨s, hs, lt_of_le_of_lt (dist_triangle p q s) (by linarith)⟩
  obtain ⟨L'', hL''⟩ := hHdrop c L' h3
  refine ⟨c, rfl, L'', ?_⟩
  show graphClose L''.image (rigidCentre a ρ).image ε
  rw [hL'']
  exact ⟨fun p hp => let ⟨q, hq, hlt⟩ := h3.1 p hp; ⟨q, hq, lt_of_lt_of_le hlt hηε⟩,
    fun q hq => let ⟨p, hp, hlt⟩ := h3.2 q hq; ⟨p, hp, lt_of_lt_of_le hlt hηε⟩⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Near
end
