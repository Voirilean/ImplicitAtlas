import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Specs.Full.DM.SingleForgetReduction

/-!
# Möbius automorphism moving the last mark on an unstable rational branch (Pardon, Def. 9.1.1)

Let `B : StableMarked g (k+1)` be a stable marked curve such that the connected component
`K := ConnectedComponents.mk (lastLift B)` carrying the last mark becomes unstable rational
after forgetting that mark (`dropAux B`).  By stability of `B`, the component `K` has genus `0`
and carries exactly two other special points in `dropAux B`.

For any smooth point `w` distinct from the retained marks whose normalization preimage lies in
`lastBranch B`, uniformizing `K` to the Riemann sphere and applying a scaling fixing the two
retained special points yields a biholomorphic automorphism of `K` sending the preimage of `w`
to `lastLift B`.  Extending by the identity to the remaining components and descending across
`ν` produces a marked isomorphism `remarkCurve B.val ![w] hy ≃ B.val`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Mobius

/-- A marked curve with the last mark replaced by `w` has `w` as its last mark. -/
private theorem remarkCurve_last {g k : ℕ} (B : MarkedCurve g (k+1)) (w : B.curve.C)
    (hy : legalMarks B.curve.ν (newLabels (n := k) (ℓ := 1) (r := 1) B ![w])) :
    (remarkCurve (n := k) (ℓ := 1) (r := 1) B ![w] hy).mark (Fin.last k) = w := by
  change Sum.elim (dropAux (n := k) (r := 1) B).mark ![w]
    (finSumFinEquiv.symm (Fin.natAdd k (0 : Fin 1))) = w
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- A marked curve with the last mark replaced by `w` keeps the first `k` marks unchanged. -/
private theorem remarkCurve_castSucc {g k : ℕ} (B : MarkedCurve g (k+1)) (w : B.curve.C)
    (hy : legalMarks B.curve.ν (newLabels (n := k) (ℓ := 1) (r := 1) B ![w])) (i : Fin k) :
    (remarkCurve (n := k) (ℓ := 1) (r := 1) B ![w] hy).mark i.castSucc =
      B.mark (Fin.castAdd 1 i) := by
  change Sum.elim (dropAux (n := k) (r := 1) B).mark ![w]
    (finSumFinEquiv.symm (Fin.castAdd 1 i)) = B.mark (Fin.castAdd 1 i)
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- Descent of a biholomorphic automorphism of the normalization that fixes all branch points
and all retained mark preimages, while sending a preimage `xw` of `w` to `lastLift B`. -/
def isoOfMoveLast {g k : ℕ} (B : StableMarked g (k+1)) (w : B.val.curve.C)
    (hy : legalMarks B.val.curve.ν (newLabels (n := k) (ℓ := 1) (r := 1) B.val ![w]))
    (xw : B.val.curve.N) (hνw : B.val.curve.ν xw = w)
    (F : B.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B.val.curve.N)
    (hF : ∀ x, x ∈ B.val.curve.branchPoints ∨
      B.val.curve.ν x ∈ Set.range (dropAux (n := k) (r := 1) B.val).mark → F x = x)
    (hmove : F xw = lastLift B) :
    MarkedCurve.Iso (remarkCurve (n := k) (ℓ := 1) (r := 1) B.val ![w] hy) B.val :=
  have hb : ∀ x ∈ B.val.curve.branchPoints, F x = x := fun x hx => hF x (Or.inl hx)
  have hb' : ∀ x ∈ B.val.curve.branchPoints, F.symm x = x := fun x hx => by
    conv_lhs => rw [← hb x hx]
    exact F.symm_apply_apply x
  let s : B.val.curve.C → B.val.curve.N := Function.surjInv B.val.curve.ν_surjective
  have hs : ∀ c, B.val.curve.ν (s c) = c := Function.surjInv_eq B.val.curve.ν_surjective
  have hν : ∀ a, B.val.curve.ν (F (s (B.val.curve.ν a))) = B.val.curve.ν (F a) := fun a =>
    ν_eq_of_fix B.val.curve F hb (hs _)
  { lift := F
    hom :=
      { toFun := fun c => B.val.curve.ν (F (s c))
        invFun := fun c => B.val.curve.ν (F.symm (s c))
        left_inv := fun c => by
          show B.val.curve.ν (F.symm (s (B.val.curve.ν (F (s c))))) = c
          rw [ν_eq_of_fix B.val.curve F.symm hb' (hs (B.val.curve.ν (F (s c)))),
            F.symm_apply_apply, hs]
        right_inv := fun c => by
          show B.val.curve.ν (F (s (B.val.curve.ν (F.symm (s c))))) = c
          rw [hν, F.apply_symm_apply, hs] }
    hom_ν := hν
    hom_mark := fun i => by
      induction i using Fin.lastCases with
      | last =>
        rw [remarkCurve_last]
        show B.val.curve.ν (F (s w)) = B.val.mark (Fin.last k)
        rw [← hνw, hν, hmove, lastLift_ν]
      | cast j =>
        rw [remarkCurve_castSucc]
        obtain ⟨m, hm⟩ := B.val.curve.ν_surjective (B.val.mark (Fin.castAdd 1 j))
        show B.val.curve.ν (F (s (B.val.mark (Fin.castAdd 1 j)))) = B.val.mark j.castSucc
        have hcast : Fin.castAdd 1 j = j.castSucc := rfl
        rw [← hm, hν, hF m (Or.inr ⟨j, hm.symm⟩), hm, hcast] }

/-- If `K` is unstable rational in `dropAux B` while `B` is stable, then `specialOn (dropAux B) K`
has cardinality exactly `2`. -/
private theorem specialOn_dropAux_ncard_eq_two {g k : ℕ} (B : StableMarked g (k+1))
    (hK : unstableRational (dropAux (n := k) (r := 1) B.val)
            (ConnectedComponents.mk (lastLift B))) :
    (specialOn (dropAux (n := k) (r := 1) B.val)
      (ConnectedComponents.mk (lastLift B))).ncard = 2 := by
  set K := ConnectedComponents.mk (lastLift B)
  set A := dropAux (n := k) (r := 1) B.val
  have hsub : specialOn B.val K ⊆ insert (lastLift B) (specialOn A K) := by
    intro z hz
    rcases hz.2 with hbr | ⟨i, hi⟩
    · exact Or.inr ⟨hz.1, Or.inl hbr⟩
    · induction i using Fin.lastCases with
      | last =>
        left
        by_contra hne
        have hnode : B.val.mark (Fin.last k) ∈ B.val.curve.nodes :=
          ⟨z, lastLift B, hne, hi.symm, lastLift_ν B⟩
        exact B.val.mark_not_mem_nodes (Fin.last k) hnode
      | cast j =>
        exact Or.inr ⟨hz.1, Or.inr ⟨j, hi⟩⟩
  have hfin_ins : (insert (lastLift B) (specialOn A K)).Finite := hK.2.1.insert _
  have hfinB : (specialOn B.val K).Finite := hfin_ins.subset hsub
  have hnot : ¬ unstableRational B.val K :=
    noUnstableRational_of_isStable g (k+1) B.val B.property K
  have hgt : 2 < (specialOn B.val K).ncard := by
    by_contra hle
    exact hnot ⟨hK.1, hfinB, Nat.le_of_not_lt hle⟩
  have hle1 : (specialOn B.val K).ncard ≤ (insert (lastLift B) (specialOn A K)).ncard :=
    Set.ncard_le_ncard hsub hfin_ins
  have hle2 : (insert (lastLift B) (specialOn A K)).ncard ≤ (specialOn A K).ncard + 1 :=
    Set.ncard_insert_le _ _
  have hle3 : (specialOn A K).ncard ≤ 2 := hK.2.2
  show (specialOn A K).ncard = 2
  omega

/-- Moving the last mark to any smooth point `w` on the same unstable rational branch yields
an isomorphic marked curve. -/
def Statement : Prop :=
  ∀ (g k : ℕ) (B : StableMarked g (k+1))
    (_hK : unstableRational (dropAux (n := k) (r := 1) B.val)
            (ConnectedComponents.mk (lastLift B)))
    (w : B.val.curve.C)
    (hy : legalMarks B.val.curve.ν (newLabels (n := k) (ℓ := 1) (r := 1) B.val ![w]))
    (_hw : ∃ x : B.val.curve.N, B.val.curve.ν x = w ∧ x ∈ lastBranch B),
    Nonempty (MarkedCurve.Iso
      (remarkCurve (n := k) (ℓ := 1) (r := 1) B.val ![w] hy) B.val)

theorem proved : Statement := by
  intro g k B hK w hy hw
  classical
  -- Trivial case: `w` is already the last mark.
  by_cases hweq : w = B.val.mark (Fin.last k)
  · refine ⟨isoOfMoveLast B w hy (lastLift B) ((lastLift_ν B).trans hweq.symm)
      (Diffeomorph.refl _ _ _) (fun _ _ => rfl) rfl⟩
  -- Non-trivial case: construct a Möbius automorphism on the rational branch `K`.
  obtain ⟨xw, hνw, hxw_branch⟩ := hw
  set K : ConnectedComponents B.val.curve.N := ConnectedComponents.mk (lastLift B)
  set A : MarkedCurve g k := dropAux (n := k) (r := 1) B.val
  have hlast_mem : lastLift B ∈ E A K := rfl
  have hE_eq : E A K = lastBranch B := E_eq_component A K hlast_mem
  have hxw_mem : xw ∈ E A K := hE_eq.symm ▸ hxw_branch
  have := locallyConnected A
  let U : TopologicalSpace.Opens B.val.curve.N := ⟨E A K, (isClopen_E A K).2⟩
  have hU_closed : IsClosed (U : Set B.val.curve.N) := (isClopen_E A K).1
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU_closed.isCompact
  haveI : ConnectedSpace U := by
    have hconn : IsConnected (E A K) := by
      rw [hE_eq]
      exact isConnected_connectedComponent
    exact isConnected_iff_connectedSpace.1 hconn
  have hg : Module.finrank ℚ (VFC.HQ 1 U) / 2 = 0 := hK.1
  obtain ⟨φ⟩ := ImplicitAtlas.Full.DM.Impl.Uniformization.genusZeroUniformization U hg
  -- The two retained special points on `U`.
  let S : Set U := Subtype.val ⁻¹' specialOn A K
  have hSf : S.Finite := hK.2.1.preimage Subtype.val_injective.injOn
  have hS_img : Subtype.val '' S = specialOn A K := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx, rfl⟩
  have hS_card : S.ncard = 2 := by
    have hinj : Set.ncard (Subtype.val '' S) = S.ncard :=
      Set.ncard_image_of_injective S Subtype.val_injective
    rw [← hinj, hS_img]
    exact specialOn_dropAux_ncard_eq_two B hK
  obtain ⟨s₁, s₂, hs₁₂, hS_eq⟩ := Set.ncard_eq_two.mp hS_card
  -- Normalize `φ s₁ ↦ ∞` and `φ s₂ ↦ 0`.
  have hpq : φ s₁ ≠ φ s₂ := fun h => hs₁₂ (φ.toEquiv.injective h)
  obtain ⟨ψ, hp, hq⟩ := exists_normalize (φ s₁) (φ s₂) hpq
  -- Neither `lastLift B` nor `xw` lies in `specialOn A K`.
  have hlast_not_S : (⟨lastLift B, hlast_mem⟩ : U) ∉ S := by
    intro h
    rcases h.2 with hbr | ⟨j, hj⟩
    · have hnode : B.val.mark (Fin.last k) ∈ B.val.curve.nodes := by
        obtain ⟨y, hne, heq⟩ := hbr
        exact ⟨lastLift B, y, hne, lastLift_ν B, heq.symm.trans (lastLift_ν B)⟩
      exact B.val.mark_not_mem_nodes (Fin.last k) hnode
    · have heq : B.val.mark (Fin.castAdd 1 j) = B.val.mark (Fin.last k) :=
        hj.trans (lastLift_ν B)
      have hidx : Fin.castAdd 1 j = Fin.last k := B.val.legal.1 heq
      have hlt : (Fin.castAdd 1 j : ℕ) < k := j.isLt
      have hlast_val : (Fin.last k : ℕ) = k := rfl
      omega
  have hxw_not_S : (⟨xw, hxw_mem⟩ : U) ∉ S := by
    intro h
    let R := remarkCurve (n := k) (ℓ := 1) (r := 1) B.val ![w] hy
    rcases h.2 with hbr | ⟨j, hj⟩
    · have hnode : R.mark (Fin.last k) ∈ R.curve.nodes := by
        rw [remarkCurve_last]
        obtain ⟨y, hne, heq⟩ := hbr
        exact ⟨xw, y, hne, hνw, heq.symm.trans hνw⟩
      exact R.mark_not_mem_nodes (Fin.last k) hnode
    · have heq : R.mark j.castSucc = R.mark (Fin.last k) := by
        rw [remarkCurve_castSucc, remarkCurve_last]
        exact hj.trans hνw
      have hidx : j.castSucc = Fin.last k := R.legal.1 heq
      have hlt : (j.castSucc : ℕ) < k := j.isLt
      have hlast_val : (Fin.last k : ℕ) = k := rfl
      omega
  -- Coordinates of `xw` and `lastLift B` in `ℂ \ {0}`.
  let uw : U := ⟨xw, hxw_mem⟩
  let ul : U := ⟨lastLift B, hlast_mem⟩
  have hcoords : ∀ u : U, u ∉ S → ∃ z : ℂ, z ≠ 0 ∧ ψ (φ u) = OnePoint.some z := by
    intro u hu
    have hne1 : u ≠ s₁ := fun h => hu (h ▸ hS_eq.symm ▸ Set.mem_insert s₁ {s₂})
    have hne2 : u ≠ s₂ := fun h => hu (h ▸ hS_eq.symm ▸ Set.mem_insert_of_mem s₁ rfl)
    have hni : ψ (φ u) ≠ OnePoint.infty := by
      intro h
      exact hne1 (φ.toEquiv.injective (ψ.toEquiv.injective (h.trans hp.symm)))
    have hn0 : ψ (φ u) ≠ OnePoint.some 0 := by
      intro h
      exact hne2 (φ.toEquiv.injective (ψ.toEquiv.injective (h.trans hq.symm)))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hni
    exact ⟨z, fun hz0 => hn0 (hz.symm.trans (by rw [hz0])), hz.symm⟩
  obtain ⟨zw, hzw0, hzw⟩ := hcoords uw hxw_not_S
  obtain ⟨zl, hzl0, hzl⟩ := hcoords ul hlast_not_S
  let c : ℂ := zl * zw⁻¹
  have hc : c ≠ 0 := mul_ne_zero hzl0 (inv_ne_zero hzw0)
  -- Conjugated scaling on `U`, extended by identity to `B.val.curve.N`.
  let τ : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U :=
    φ.trans (ψ.trans ((scaleDiffeo c hc).trans (ψ.symm.trans φ.symm)))
  have hτ_apply : ∀ u : U, τ u = φ.symm (ψ.symm (scaleDiffeo c hc (ψ (φ u)))) :=
    fun _ => rfl
  have hτ_fix : ∀ u : U, u ∈ S → τ u = u := by
    intro u hu
    rw [hS_eq] at hu
    have hsc : scaleDiffeo c hc (ψ (φ u)) = ψ (φ u) := by
      rcases hu with rfl | h
      · rw [hp]; rfl
      · rw [Set.mem_singleton_iff.1 h, hq]
        show OnePoint.some (c * 0) = OnePoint.some 0
        rw [mul_zero]
    rw [hτ_apply, hsc, ψ.symm_apply_apply, φ.symm_apply_apply]
  have hτ_move : τ uw = ul := by
    rw [hτ_apply, hzw]
    have hsc : scaleDiffeo c hc (OnePoint.some zw) = OnePoint.some zl := by
      show OnePoint.some (zl * zw⁻¹ * zw) = OnePoint.some zl
      rw [inv_mul_cancel_right₀ hzw0]
    rw [hsc, ← hzl, ψ.symm_apply_apply, φ.symm_apply_apply]
  let F : B.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B.val.curve.N :=
    extendDiffeo U hU_closed τ
  have hF_fix : ∀ x, x ∈ B.val.curve.branchPoints ∨
      B.val.curve.ν x ∈ Set.range A.mark → F x = x := by
    intro x hx
    show extendMap U τ x = x
    by_cases hxU : x ∈ U
    · rw [extendMap_of_mem U τ hxU, hτ_fix ⟨x, hxU⟩ ⟨hxU, hx⟩]
    · exact extendMap_of_not_mem U τ hxU
  have hF_move : F xw = lastLift B := by
    show extendMap U τ xw = lastLift B
    rw [extendMap_of_mem U τ hxw_mem]
    exact congrArg Subtype.val hτ_move
  exact ⟨isoOfMoveLast B w hy xw hνw F hF_fix hF_move⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Mobius
