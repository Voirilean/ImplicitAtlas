import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.CompactDiff

/-!
# [FH93] Triviality of end-fixed unitary gauge transformations on Floer orientation lines

Proves `FloerUnitaryGaugeTrivial` (Pardon arXiv:1309.2370v6 §C.13.2; [FH93, Theorem 2]):
for any smooth end-constant modelled Floer datum `m` and any end-fixed smooth unitary gauge
transformation `G : FloerEndFixedUnitaryGauge m`, the straight-line compact perturbation
comparison between `m.op` and `conjugated m.op G.e G.f` agrees with the canonical conjugation
orientation comparison.

## Proof outline
- When `Subsingleton T.E`, `G.e = refl` and `G.f = refl`, so both comparisons reduce to the
  identity on `m.orientation`.
- When `Nontrivial T.E`, `ComplexPartner.exists_partnerPackage` constructs a `ℂ`-linear Fredholm
  partner `B : m.W →L[ℝ] m.Y` and continuous complex structures `(cW, cY)` intertwining `B`, `G.e`,
  and `G.f`. `CompactDiff` shows that `conj B G.e G.f - B`, `(G.f - id) ∘ (B - m.op)`, and
  `(B - m.op) ∘ (G.e⁻¹ - id)` are compact via core-multiplier compactness (`SpatialCompact`).
  Finally, `RotationSign.gauge_sign_of_complex_partner` applies the `SO(2)` direct-sum rotation
  path on `m.op ⊕ B` to conclude sign `+1`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

private theorem subsingleton_case
    (h : FamilyDet.PathLifting) (gComp : FamilyDet.CompactAnalysis)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} [Subsingleton T.E]
    (m : FloerModelledDatum T p q k δ) (G : FloerEndFixedUnitaryGauge m)
    (c₀ : Conjugation m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y))
    (c₁ : Conjugation m.op G.e G.f)
    (hk : IsCompactOperator
      (fun w => ((⟨conjugated m.op G.e G.f, c₁.fredholm⟩ : FamilyDet.Locus m.W m.Y).val -
        (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y), c₀.fredholm⟩ : FamilyDet.Locus m.W m.Y).val) w)) :
    (c₀.orientation m.op (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y) m.fredholm).trans
      ((FamilyDet.compactComparison h gComp
        ⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y), c₀.fredholm⟩
        ⟨conjugated m.op G.e G.f, c₁.fredholm⟩ hk).trans
        (c₁.orientation m.op G.e G.f m.fredholm).symm) =
      LinearEquiv.refl ℤ m.orientation := by
  have he : G.e = ContinuousLinearEquiv.refl ℝ m.W := by
    ext w
    obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep (G.e w)
    have hw : m.src.rel w (fun y => G.g y (ξ y)) := G.src_rep w ξ hξ
    have heq : (fun y => G.g y (ξ y)) = ξ := funext fun y => Subsingleton.elim _ _
    rw [heq] at hw
    exact m.src.rel_injective hξ hw
  have hf : G.f = ContinuousLinearEquiv.refl ℝ m.Y := by
    ext y
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep (G.f y)
    have hy : m.tgt.rel y (fun z => (G.g z : T.E →L[ℝ] T.E).comp (η z)) := G.tgt_rep y η hη
    have heq : (fun z => (G.g z : T.E →L[ℝ] T.E).comp (η z)) = η :=
      funext fun z => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
    rw [heq] at hy
    exact m.tgt.rel_injective hη hy
  have hstep : ∀ (e' : m.W ≃L[ℝ] m.W) (f' : m.Y ≃L[ℝ] m.Y)
      (he' : e' = ContinuousLinearEquiv.refl ℝ m.W)
      (hf' : f' = ContinuousLinearEquiv.refl ℝ m.Y)
      (c₁' : Conjugation m.op e' f')
      (hk' : IsCompactOperator
        (fun w => ((⟨conjugated m.op e' f', c₁'.fredholm⟩ : FamilyDet.Locus m.W m.Y).val -
          (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
            (ContinuousLinearEquiv.refl ℝ m.Y), c₀.fredholm⟩ : FamilyDet.Locus m.W m.Y).val) w)),
      (c₀.orientation m.op (ContinuousLinearEquiv.refl ℝ m.W)
        (ContinuousLinearEquiv.refl ℝ m.Y) m.fredholm).trans
        ((FamilyDet.compactComparison h gComp
          ⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
            (ContinuousLinearEquiv.refl ℝ m.Y), c₀.fredholm⟩
          ⟨conjugated m.op e' f', c₁'.fredholm⟩ hk').trans
          (c₁'.orientation m.op e' f' m.fredholm).symm) =
        LinearEquiv.refl ℤ m.orientation := by
    rintro _ _ rfl rfl c₁' hk'
    have hc_eq : c₁'.orientation m.op (ContinuousLinearEquiv.refl ℝ m.W)
        (ContinuousLinearEquiv.refl ℝ m.Y) m.fredholm =
        c₀.orientation m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y) m.fredholm :=
      conjugation_orientation_eq c₁' c₀ m.fredholm
    rw [hc_eq]
    obtain ⟨_, _, _, h₀, g₀, hLaws₀⟩ := determinantFamilyAnalysis
    set a : FamilyDet.Locus m.W m.Y :=
      ⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y),
        c₀.fredholm⟩
    have hcomp_refl : FamilyDet.compactComparison h gComp a a hk' = LinearEquiv.refl ℤ (fredholmOrientation a.val) := by
      have hp_const : straightPath gComp a a hk' = Path.refl a := by
        apply Path.ext
        funext t
        apply Subtype.ext
        change straight a.val a.val t = a.val
        unfold straight
        rw [sub_self, smul_zero, add_zero]
      unfold FamilyDet.compactComparison
      rw [hp_const]
      have htr : pathTransport h (Path.refl a) = pathTransport h₀ (Path.refl a) :=
        carries_unique (pathTransport_spec h _) (pathTransport_spec h₀ _)
      rw [htr]
      have hidem : pathTransport h₀ (Path.refl a) =
          (pathTransport h₀ (Path.refl a)).trans (pathTransport h₀ (Path.refl a)) := by
        have h1 := (hLaws₀ a a (Path.refl a)).1 a (Path.refl a)
        have hp : (Path.refl a).trans (Path.refl a) = Path.refl a :=
          Path.ext (funext fun t => by
            by_cases ht : (t : ℝ) ≤ 1 / 2
            · simp [Path.trans_apply, dif_pos ht]
            · simp [Path.trans_apply, dif_neg ht])
        rwa [hp] at h1
      apply LinearEquiv.ext; intro x
      have hx := LinearEquiv.congr_fun hidem ((pathTransport h₀ (Path.refl a)).symm x)
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hx
      exact hx.symm
    rw [hcomp_refl, LinearEquiv.refl_trans, LinearEquiv.self_trans_symm]
  exact hstep G.e G.f he hf c₁ hk

/-- **Main theorem (`XT3_FA2_HOFER_LOCAL_FH93_GAUGE`)**: every end-fixed smooth unitary gauge
transformation on a smooth end-constant Floer datum acts with trivial sign (`+1`) on the
Fredholm determinant orientation line. -/
theorem proved :
    ∀ (h : FamilyDet.PathLifting) (gComp : FamilyDet.CompactAnalysis),
      FloerUnitaryGaugeTrivial h gComp := by
  intro h gComp T p q k δ m G c₀ c₁ hk
  by_cases hne : Nontrivial T.E
  · haveI := hne
    obtain ⟨pkg⟩ := exists_partnerPackage m G
    exact gauge_sign_of_complex_partner h gComp pkg.cW pkg.cY m.op pkg.B
      m.fredholm pkg.hB_fred pkg.hB_J G.e G.f pkg.he_J pkg.hf_J c₀ c₁ hk
      (compact_conj_B_sub_B pkg)
      (compact_f_sub_id_comp_B_sub_op pkg)
      (compact_B_sub_op_comp_e_inv_sub_id pkg)
  · haveI : Subsingleton T.E := not_nontrivial_iff_subsingleton.mp hne
    exact subsingleton_case h gComp m G c₀ c₁ hk

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
