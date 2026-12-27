import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic

/-!
# Gromov compactness assembly: forgetting auxiliary marks implies Gromov ball convergence

Given graph convergence of the combined `(n + S.ℓ + ρ.ℓ)`-marked curves, a contraction `p`
realizing the restricted `(n + ρ.ℓ)`-marked curve onto `rigidCentre b ρ`, and `T.u = b.u ∘ p`,
we apply the continuous forgetful map `F` from `GromovSeparated.exists_forgetful` on the compact
product space `X × PointedClasses g ((n + S.ℓ) + ρ.ℓ)`. Uniform continuity pushes `graphClose`
forward to `forgottenBall D b ρ ε`.
-/

noncomputable section

open Filter Set
open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyForget.Basic

private lemma graphClose_image_of_uniform {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {f : Y → Z} {δ η : ℝ} (hf : ∀ p q : Y, dist p q < δ → dist (f p) (f q) < η)
    {A B : Set Y} (hAB : graphClose A B δ) :
    graphClose (f '' A) (f '' B) η := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hlt⟩ := hAB.1 p hp
    exact ⟨f q, ⟨q, hq, rfl⟩, hf p q hlt⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hlt⟩ := hAB.2 q hq
    exact ⟨f p, ⟨p, hp, rfl⟩, hf q p hlt⟩

theorem proved
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X) (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (J : TameJ M) (β : H₂ X) (g n : ℕ)
      (a : ℕ → StableMap J β g n)
      (S : Bubbling.Marked D a) (T : Bubbling.LimitMap S)
      (b : StableMap J β g n) (ρ : DM.Rigidification b.domain)
        (p : S.C.val.curve.C → b.domain.curve.C)
        (w : Fin ρ.ℓ → S.C.val.curve.C)
        (hw : legalMarks S.C.val.curve.ν (Sum.elim S.C.val.mark w ∘ finSumFinEquiv.symm))
        (hCw : DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
          (DM.addMarks S.C.val ρ.ℓ w hw))
        (φ : ℕ → ℕ)
        (M_marks : ∀ k, ExtraMarks (a (S.idx (T.ψ (φ k)))) ρ.ℓ)
        (hz : ∀ k, legalMarks (a (S.idx (T.ψ (φ k)))).domain.curve.ν
          (Sum.elim (S.L (T.ψ (φ k))).curve.val.mark (M_marks k).y ∘ finSumFinEquiv.symm))
        (hLz : ∀ k, DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
          (DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k)))
        (hRange : DM.stableRange g (n + ρ.ℓ))
        (hφ : StrictMono φ)
        (hu : ∀ z, T.u z = b.u (p z))
        (hp : DM.Contraction
          (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks
            (DM.addMarks S.C.val ρ.ℓ w hw)
            (finSumFinEquiv.symm.toEmbedding.trans
              ((Function.Embedding.sumMap (Fin.castAddEmb S.ℓ)
                (Function.Embedding.refl (Fin ρ.ℓ))).trans
                finSumFinEquiv.toEmbedding)))
          (rigidCentre b ρ).curve.val p)
        (hclose : letI := D.product g ((n + S.ℓ) + ρ.ℓ)
         ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
           graphClose
             (graph (a (S.idx (T.ψ (φ k)))).u
               (intoUniversal
                 ⟨DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k), hLz k⟩))
             (graph T.u (intoUniversal ⟨DM.addMarks S.C.val ρ.ℓ w hw, hCw⟩)) ε) :
        ∀ ε : ℝ, 0 < ε → ∀ k, ∃ m, k ≤ m ∧ (a m).classOf ∈ forgottenBall D b ρ ε := by
  obtain ⟨⟨At, hAt⟩, hcf⟩ := hDM
  have hFR := ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.proved D.curves
    ⟨⟨At, fun g k h => ⟨(hAt g k h).2.1, (hAt g k h).2.2.1⟩⟩, hcf⟩ hReord
  have hlsc : ∀ g k, DM.stableRange g k → DM.lastSectionComparison D.curves g k :=
    fun g k h => (hAt g k h).2.2.1
  let ι : Fin (n + ρ.ℓ) ↪ Fin ((n + S.ℓ) + ρ.ℓ) :=
    finSumFinEquiv.symm.toEmbedding.trans
      ((Function.Embedding.sumMap (Fin.castAddEmb S.ℓ)
        (Function.Embedding.refl (Fin ρ.ℓ))).trans
        finSumFinEquiv.toEmbedding)
  obtain ⟨F, hF⟩ := exists_forgetful (D := D.curves) hFR.1 hFR.2 hlsc hRange ι
  let Cw : DM.StableMarked g ((n + S.ℓ) + ρ.ℓ) := ⟨DM.addMarks S.C.val ρ.ℓ w hw, hCw⟩
  let A : ℕ → DM.StableMarked g ((n + S.ℓ) + ρ.ℓ) := fun j =>
    ⟨DM.addMarks (S.L (T.ψ (φ j))).curve.val ρ.ℓ (M_marks j).y (hz j), hLz j⟩
  -- 1. Identify `F` on `Cw` via uniqueness of stabilizations.
  have hFCw : ∀ z : S.C.val.curve.C,
      F (intoUniversal Cw z) = intoUniversal (rigidCentre b ρ).curve (p z) := by
    obtain ⟨T0, t0, ht0, hFt0⟩ := hF.2 Cw
    obtain ⟨e, he⟩ := iso_of_contractions ht0 hp (Y := PUnit)
      (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      (noConst_of_stable T0 _) (noConst_of_stable (rigidCentre b ρ).curve _)
      (fun _ => rfl)
    intro z
    rw [hFt0 z, intoUniversal_iso T0 (rigidCentre b ρ).curve e (t0 z), he z]
  have hp_surj : Function.Surjective p := (contraction_isQuotientMap hp).surjective
  have himg_Cw : Prod.map id F '' graph T.u (intoUniversal Cw) = (rigidCentre b ρ).image := by
    ext q
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨p z, Prod.ext (hu z).symm (hFCw z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hp_surj y
      exact ⟨(T.u z, intoUniversal Cw z), ⟨z, rfl⟩, Prod.ext (hu z) (hFCw z)⟩
  -- 2. Identify `F` on each `A j` via mark-preserving isomorphism to `(M_marks j).curve`.
  have hFA : ∀ j (z : (a (S.idx (T.ψ (φ j)))).domain.curve.C),
      F (intoUniversal (A j) z) = intoUniversal (M_marks j).curve z := by
    intro j z
    have hmarks : ∀ i : Fin (n + ρ.ℓ),
        (restrictMarks (A j).val ι).mark i = (M_marks j).curve.val.mark i := by
      intro i
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      rcases s with r | r
      · simp [restrictMarks, ι, A, ExtraMarks.curve, DM.addMarks, Function.Embedding.sumMap]
        exact congrArg (Sum.elim (a (S.idx (T.ψ (φ j)))).domain.mark (S.L (T.ψ (φ j))).y)
          (finSumFinEquiv_symm_apply_castAdd r)
      · simp [restrictMarks, ι, A, ExtraMarks.curve, DM.addMarks, Function.Embedding.sumMap]
    exact realizes_of_iso hF (A j) (M_marks j).curve
      (identIso (X := restrictMarks (A j).val ι) (M_marks j).curve.val.legal hmarks) z
  have himg_A : ∀ j,
      Prod.map id F '' graph (a (S.idx (T.ψ (φ j)))).u (intoUniversal (A j)) =
        (M_marks j).image := by
    intro j
    ext q
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, Prod.ext rfl (hFA j z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨((a (S.idx (T.ψ (φ j)))).u z, intoUniversal (A j) z), ⟨z, rfl⟩,
        Prod.ext rfl (hFA j z)⟩
  -- 3. Uniform continuity of `Prod.map id F` on compact `X × PointedClasses g ((n + S.ℓ) + ρ.ℓ)`.
  have hRange' : DM.stableRange g ((n + S.ℓ) + ρ.ℓ) := by
    unfold DM.stableRange at hRange ⊢
    omega
  have hcont_prod :
      @Continuous (X × DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ))
        (X × DM.PointedClasses g (n + ρ.ℓ))
        (D.product g ((n + S.ℓ) + ρ.ℓ)).toUniformSpace.toTopologicalSpace
        (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
        (Prod.map id F) := by
    letI := D.curves.points g ((n + S.ℓ) + ρ.ℓ)
    letI := D.curves.points g (n + ρ.ℓ)
    have h1 : graphMetricTopology (D.product g ((n + S.ℓ) + ρ.ℓ)) =
        (inferInstance : TopologicalSpace (X × DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ))) :=
      D.compatible g ((n + S.ℓ) + ρ.ℓ)
    have h2 : graphMetricTopology (D.product g (n + ρ.ℓ)) =
        (inferInstance : TopologicalSpace (X × DM.PointedClasses g (n + ρ.ℓ))) :=
      D.compatible g (n + ρ.ℓ)
    change @Continuous _ _ (graphMetricTopology (D.product g ((n + S.ℓ) + ρ.ℓ)))
      (graphMetricTopology (D.product g (n + ρ.ℓ))) (Prod.map id F)
    rw [h1, h2]
    exact continuous_id.prodMap hF.1
  have hcomp_prod :
      @CompactSpace (X × DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ))
        (D.product g ((n + S.ℓ) + ρ.ℓ)).toUniformSpace.toTopologicalSpace := by
    letI : CompactSpace X := M.compact
    letI := D.curves.curves g ((n + S.ℓ) + ρ.ℓ)
    letI := D.curves.points g ((n + S.ℓ) + ρ.ℓ)
    haveI : CompactSpace (DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ)) :=
      (hAt g ((n + S.ℓ) + ρ.ℓ) hRange').2.1.2.2.1
    have h1 : graphMetricTopology (D.product g ((n + S.ℓ) + ρ.ℓ)) =
        (inferInstance : TopologicalSpace (X × DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ))) :=
      D.compatible g ((n + S.ℓ) + ρ.ℓ)
    change @CompactSpace _ (graphMetricTopology (D.product g ((n + S.ℓ) + ρ.ℓ)))
    rw [h1]
    infer_instance
  -- 4. Conclude membership in `forgottenBall D b ρ ε`.
  intro ε hε k
  have huc :
      letI := D.product g ((n + S.ℓ) + ρ.ℓ)
      letI := D.product g (n + ρ.ℓ)
      ∃ δ : ℝ, 0 < δ ∧ ∀ p q : X × DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ),
        dist p q < δ → dist (Prod.map id F p) (Prod.map id F q) < ε := by
    letI := D.product g ((n + S.ℓ) + ρ.ℓ)
    letI := D.product g (n + ρ.ℓ)
    haveI := hcomp_prod
    exact Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hcont_prod) ε hε
  obtain ⟨δ, hδ, hunif⟩ := huc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hclose δ hδ)
  let j := max k N
  have hmono : StrictMono (fun r => S.idx (T.ψ (φ r))) :=
    S.mono.comp (T.ψmono.comp hφ)
  refine ⟨S.idx (T.ψ (φ j)), (le_max_left k N).trans (hmono.id_le j), a (S.idx (T.ψ (φ j))), rfl,
    M_marks j, ?_⟩
  letI := D.product g ((n + S.ℓ) + ρ.ℓ)
  letI := D.product g (n + ρ.ℓ)
  have hgc := graphClose_image_of_uniform hunif (hN j (le_max_right k N))
  rw [himg_A j, himg_Cw] at hgc
  exact hgc

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyForget.Basic
