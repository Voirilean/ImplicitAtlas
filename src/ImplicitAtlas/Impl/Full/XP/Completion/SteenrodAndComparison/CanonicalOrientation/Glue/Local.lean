import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-! Two local facts on point homology: a local diffeomorphism acts as its derivative, and a
relative class restricted in a coordinate chart is translation invariant. -/

noncomputable section
open CategoryTheory TopologicalSpace Metric Filter Asymptotics
open scoped Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HA.Impl.LocalCross (mapsTo_punctured)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (linear_punctured)

variable (R : Type) [CommRing R]

/-- The map on relative homology of a map of pairs. -/
def relH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ) :
    (HA.singularPair R A).homology n →ₗ[R] (HA.singularPair R B).homology n :=
  (HomologicalComplex.homologyMap (HA.pairMap R A B f hf) n).hom

theorem relH_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set X) (B : Set Y) (C' : Set Z) (f : C(X, Y)) (g : C(Y, Z)) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g B C') (n : ℕ) (a : (HA.singularPair R A).homology n) :
    relH R A C' (g.comp f) (hg.comp hf) n a = relH R B C' g hg n (relH R A B f hf n a) := by
  have h := congrArg (fun m => HomologicalComplex.homologyMap m n)
    (HA.pairMap_comp R A B C' f g hf hg)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact (congrArg (fun m => m.hom a) h).symm

theorem relH_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (f g : C(X, Y)) (h : ∀ v, f v = g v) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ)
    (a : (HA.singularPair R A).homology n) : relH R A B f hf n a = relH R A B g hg n a := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

theorem relH_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) (n : ℕ) (H : C(X × unitInterval, Y)) (f g : C(X, Y)) (h0 : ∀ z, f z = H (z, 0))
    (h1 : ∀ z, g z = H (z, 1)) (hH : ∀ z ∈ A, ∀ t, H (z, t) ∈ B) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g A B) (a : (HA.singularPair R A).homology n) :
    relH R A B f hf n a = relH R A B g hg n a :=
  congrArg (fun m => m.hom a) (PairStalks.pairMap_homotopy R A B n H f g h0 h1 hH hf hg)

/-- A map of punctured pairs with invertible derivative acts on point homology as its
derivative. -/
theorem pointMap_eq_derivative {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (exc : HA.PointExcision R) (Ω : Set F)
    (hΩ : IsOpen Ω) (h0 : (0 : F) ∈ Ω) (h : C(Ω, G)) (g : F → G) (heq : ∀ t : Ω, h t = g t.val)
    (g0 : g 0 = 0) (L : F ≃L[ℝ] G) (hd : HasFDerivAt g (L : F →L[ℝ] G) 0) (n : ℕ)
    (mh : Set.MapsTo h {(⟨0, h0⟩ : Ω)}ᶜ {(0 : G)}ᶜ) (γ : HA.pointH R (⟨0, h0⟩ : Ω) n) :
    HA.pointMap R (⟨0, h0⟩ : Ω) (0 : G) n h mh γ =
      HA.pointMap R (0 : F) (0 : G) n ⟨L, L.continuous⟩ (linear_punctured L)
        (HA.pointInclusion R Ω 0 h0 n γ) := by
  set M := ‖(L.symm : G →L[ℝ] F)‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  have hc : (0 : ℝ) < 1 / (2 * M) := by positivity
  have h1 := hd.isLittleO.def hc
  simp only [g0, sub_zero] at h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hΩ.mem_nhds h0))
  have hsmall : ∀ t ∈ ball (0 : F) δ, t ≠ 0 → ∀ s : unitInterval,
      (1 - (s : ℝ)) • g t + (s : ℝ) • L t ≠ 0 := by
    intro t ht ht0 s hz
    have h3 : ‖g t - L t‖ ≤ 1 / (2 * M) * ‖t‖ := (h2 t ht).1
    have h4 : ‖t‖ ≤ M * ‖L t‖ := by
      have h5 := (L.symm : G →L[ℝ] F).le_opNorm (L t)
      rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (norm_nonneg _))
    have h6 : ‖g t - L t‖ ≤ ‖L t‖ / 2 := by
      refine h3.trans ?_
      have h7 : 1 / (2 * M) * ‖t‖ ≤ 1 / (2 * M) * (M * ‖L t‖) :=
        mul_le_mul_of_nonneg_left h4 hc.le
      refine h7.trans (le_of_eq ?_)
      field_simp
      ring
    have h8 : L t = -((1 - (s : ℝ)) • (g t - L t)) := by
      have h9 : (1 - (s : ℝ)) • g t + (s : ℝ) • L t =
          (1 - (s : ℝ)) • (g t - L t) + L t := by
        rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
        abel
      rw [h9] at hz
      exact eq_neg_of_add_eq_zero_right hz
    have h10 : ‖L t‖ ≤ ‖L t‖ / 2 := by
      have h11 : ‖(1 - (s : ℝ)) • (g t - L t)‖ ≤ ‖g t - L t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ s.2.1)
      calc ‖L t‖ = ‖(1 - (s : ℝ)) • (g t - L t)‖ := by rw [← norm_neg (_ • _), ← h8]
        _ ≤ ‖L t‖ / 2 := h11.trans h6
    have h12 : L t = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (L t)])
    exact ht0 (L.injective (h12.trans (map_zero L).symm))
  let B' : Set Ω := Subtype.val ⁻¹' ball (0 : F) δ
  have hB' : IsOpen B' := isOpen_ball.preimage continuous_subtype_val
  have h0B : (⟨0, h0⟩ : Ω) ∈ B' := mem_ball_self hδ
  obtain ⟨γ', rfl⟩ := (exc Ω B' hB' ⟨0, h0⟩ h0B n).2 γ
  let p : B' := ⟨⟨0, h0⟩, h0B⟩
  let i1 : C(B', Ω) := ⟨Subtype.val, continuous_subtype_val⟩
  let i0 : C(Ω, F) := ⟨Subtype.val, continuous_subtype_val⟩
  have mi1 := mapsTo_punctured i1 Subtype.val_injective p ⟨0, h0⟩ rfl
  have mi0 := mapsTo_punctured i0 Subtype.val_injective (⟨0, h0⟩ : Ω) 0 rfl
  let Lm : C(F, G) := ⟨L, L.continuous⟩
  have mL : Set.MapsTo Lm {(0 : F)}ᶜ {(0 : G)}ᶜ := linear_punctured L
  show relH R _ _ h mh n (relH R {p}ᶜ _ i1 mi1 n γ') =
    relH R _ _ Lm mL n (relH R _ _ i0 mi0 n (relH R {p}ᶜ _ i1 mi1 n γ'))
  rw [← relH_comp R _ _ _ i1 h mi1 mh, ← relH_comp R _ _ _ i1 i0 mi1 mi0,
    ← relH_comp R _ _ _ (i0.comp i1) Lm (mi0.comp mi1) mL]
  have hcont : Continuous fun w : B' × unitInterval =>
      (1 - (w.2 : ℝ)) • h w.1.val + (w.2 : ℝ) • L w.1.val.val := by
    have hs : Continuous fun w : B' × unitInterval => (w.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub hs).smul
      (h.continuous.comp (continuous_subtype_val.comp continuous_fst))).add
      (hs.smul (L.continuous.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))))
  refine relH_homotopy R _ _ n ⟨_, hcont⟩ _ _ (fun z => ?_) (fun z => ?_) (fun z hz s => ?_)
    _ _ γ'
  · show h z.val = (1 - ((0 : unitInterval) : ℝ)) • h z.val + ((0 : unitInterval) : ℝ) • L z.val.val
    simp
  · show L z.val.val =
      (1 - ((1 : unitInterval) : ℝ)) • h z.val + ((1 : unitInterval) : ℝ) • L z.val.val
    simp
  · show (1 - (s : ℝ)) • h z.val + (s : ℝ) • L z.val.val ∈ ({(0 : G)}ᶜ : Set G)
    have hz0 : z.val.val ≠ 0 := fun e => hz (Subtype.ext (Subtype.ext e))
    rw [heq]
    exact hsmall z.val.val z.2 hz0 s

/-- In a coordinate chart, the restrictions of one relative class to nearby points are
translates of one point class. -/
theorem translate_class {Y V : Type} [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (κ : PartialHomeomorph Y V) (K : Set Y) (u0 : V)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : ball u0 ρ ⊆ κ.target) (hKρ : ∀ q ∈ ball u0 ρ, κ.symm q ∈ K)
    (n : ℕ) (Γ : (HA.singularPair R Kᶜ).homology n) (hu0 : u0 ∈ ball u0 (ρ / 2)) :
    ∃ β : HA.pointH R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) n,
      ∀ w, dist w u0 < ρ / 4 → ∀ σ : C(ball u0 (ρ / 2), Y),
        (∀ q, σ q = κ.symm (q.val + (w - u0))) →
        ∀ (hσ : Set.MapsTo σ {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {κ.symm w}ᶜ)
          (hK : Set.MapsTo (ContinuousMap.id Y) Kᶜ {κ.symm w}ᶜ),
          HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) (κ.symm w) n σ hσ β =
            relH R Kᶜ {κ.symm w}ᶜ (ContinuousMap.id Y) hK n Γ := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  set K1 : Set V := closedBall u0 (ρ / 4) with hK1
  have hK1D : K1 ⊆ ball u0 (ρ / 2) := closedBall_subset_ball (by linarith)
  have hDρ : ball u0 (ρ / 2) ⊆ ball u0 ρ := ball_subset_ball (by linarith)
  have hK1t : K1 ⊆ κ.target := hK1D.trans (hDρ.trans hball)
  set K1' : Set Y := κ.symm '' K1 with hK1'
  have hK1c : IsClosed K1' :=
    ((isCompact_closedBall u0 (ρ / 4)).image_of_continuousOn
      (κ.continuousOn_symm.mono hK1t)).isClosed
  set U : Set Y := κ.symm '' ball u0 (ρ / 2) with hU
  have hUo : IsOpen U :=
    κ.symm.isOpen_image_of_subset_source isOpen_ball (hDρ.trans hball)
  have hK1U : K1' ⊆ U := Set.image_subset _ hK1D
  have hK1K : K1' ⊆ K := by
    rintro _ ⟨q, hq, rfl⟩
    exact hKρ q (hDρ (hK1D hq))
  have mK : Set.MapsTo (ContinuousMap.id Y) Kᶜ K1'ᶜ := fun y hy hy1 => hy (hK1K hy1)
  have mi : Set.MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U)
      (Subtype.val ⁻¹' K1'ᶜ : Set U) K1'ᶜ := fun _ h => h
  obtain ⟨Γ1, hΓ1⟩ := (ImplicitAtlas.Full.GA.Impl.ReliefStalk.compactExcision (R := R) Y U hUo K1'
    hK1c hK1U n mi).2 (relH R Kᶜ K1'ᶜ (ContinuousMap.id Y) mK n Γ)
  have hΓ1' : relH R _ K1'ᶜ (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U) mi n Γ1 =
      relH R Kᶜ K1'ᶜ (ContinuousMap.id Y) mK n Γ := hΓ1
  have hUs : ∀ u : U, u.val ∈ κ.source ∧ κ u.val ∈ ball u0 (ρ / 2) := by
    rintro ⟨_, q, hq, rfl⟩
    have hqt := hball (hDρ hq)
    refine ⟨κ.map_target hqt, ?_⟩
    rw [κ.right_inv hqt]
    exact hq
  let g : C(U, ball u0 (ρ / 2)) := ⟨fun u => ⟨κ u.val, (hUs u).2⟩,
    Continuous.subtype_mk (κ.continuousOn.comp_continuous continuous_subtype_val
      fun u => (hUs u).1) _⟩
  let KD : Set (ball u0 (ρ / 2)) := Subtype.val ⁻¹' K1
  have mg : Set.MapsTo g (Subtype.val ⁻¹' K1'ᶜ : Set U) KDᶜ := by
    intro u hu hk
    exact hu ⟨κ u.val, hk, κ.left_inv (hUs u).1⟩
  have huK : u0 ∈ K1 := mem_closedBall_self (by linarith)
  have mid : Set.MapsTo (ContinuousMap.id (ball u0 (ρ / 2))) KDᶜ {⟨u0, hu0⟩}ᶜ := by
    intro y hy hy1
    have h : y = ⟨u0, hu0⟩ := hy1
    exact hy (by rw [h]; exact huK)
  set Γ2 := relH R _ KDᶜ g mg n Γ1 with hΓ2
  refine ⟨relH R KDᶜ {⟨u0, hu0⟩}ᶜ (ContinuousMap.id _) mid n Γ2, ?_⟩
  intro w hw σ hσq hσ hK
  have hwK : w ∈ K1 := le_of_lt hw
  have hwt : w ∈ κ.target := hK1t hwK
  have hmove : ∀ (q : ball u0 (ρ / 2)) (s : unitInterval),
      q.val + (s : ℝ) • (w - u0) ∈ ball u0 ρ := by
    intro q s
    have hq : dist q.val u0 < ρ / 2 := q.2
    rw [mem_ball, dist_eq_norm]
    have h1 : q.val + (s : ℝ) • (w - u0) - u0 = (q.val - u0) + (s : ℝ) • (w - u0) := by abel
    have h2 : ‖(s : ℝ) • (w - u0)‖ ≤ ‖w - u0‖ := by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
    rw [dist_eq_norm] at hq hw
    rw [h1]
    calc ‖(q.val - u0) + (s : ℝ) • (w - u0)‖ ≤ ‖q.val - u0‖ + ‖(s : ℝ) • (w - u0)‖ :=
          norm_add_le _ _
      _ < ρ := by linarith
  have hne : ∀ (q : ball u0 (ρ / 2)), q ∈ KDᶜ → ∀ s : unitInterval,
      κ.symm (q.val + (s : ℝ) • (w - u0)) ≠ κ.symm w := by
    intro q hq s e
    have h1 := κ.symm.injOn (hball (hmove q s)) hwt e
    refine hq ?_
    have h2 : q.val - u0 = (1 - (s : ℝ)) • (w - u0) := by
      rw [sub_smul, one_smul]
      have h3 : q.val = w - (s : ℝ) • (w - u0) := eq_sub_of_add_eq h1
      rw [h3]
      abel
    show q.val ∈ K1
    rw [hK1, mem_closedBall, dist_eq_norm, h2, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
    rw [dist_eq_norm] at hw
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ s.2.1)).trans hw.le
  have hcont : Continuous fun p : ball u0 (ρ / 2) × unitInterval =>
      κ.symm (p.1.val + (p.2 : ℝ) • (w - u0)) :=
    κ.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const))
      fun p => hball (hmove p.1 p.2)
  let f0 : C(ball u0 (ρ / 2), Y) := ⟨fun q => κ.symm q.val,
    κ.continuousOn_symm.comp_continuous continuous_subtype_val fun q => hball (hDρ q.2)⟩
  have mf0 : Set.MapsTo f0 KDᶜ {κ.symm w}ᶜ := fun q hq => by
    have h := hne q hq 0
    simpa using h
  have mσ : Set.MapsTo σ KDᶜ {κ.symm w}ᶜ := fun q hq => by
    have h := hne q hq 1
    simpa [hσq] using h
  have mw : Set.MapsTo (ContinuousMap.id Y) K1'ᶜ {κ.symm w}ᶜ := by
    intro y hy hy1
    have h : y = κ.symm w := hy1
    exact hy ⟨w, hwK, h.symm⟩
  show relH R {⟨u0, hu0⟩}ᶜ {κ.symm w}ᶜ σ hσ n
    (relH R KDᶜ {⟨u0, hu0⟩}ᶜ (ContinuousMap.id _) mid n Γ2) = _
  rw [← relH_comp R _ _ _ (ContinuousMap.id _) σ mid hσ,
    relH_congr R KDᶜ {κ.symm w}ᶜ (σ.comp (ContinuousMap.id _)) σ (fun _ => rfl) _ mσ,
    ← relH_homotopy R KDᶜ {κ.symm w}ᶜ n ⟨_, hcont⟩ f0 σ
      (fun q => by show κ.symm q.val = κ.symm (q.val + ((0 : unitInterval) : ℝ) • (w - u0)); simp)
      (fun q => by rw [hσq]; show _ = κ.symm (q.val + ((1 : unitInterval) : ℝ) • (w - u0)); simp)
      (fun q hq s => hne q hq s) mf0 mσ,
    hΓ2, ← relH_comp R _ _ _ g f0 mg mf0,
    relH_congr R _ {κ.symm w}ᶜ (f0.comp g)
      ((ContinuousMap.id Y).comp (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U))
      (fun u => κ.left_inv (hUs u).1) _ (mw.comp mi),
    relH_comp R _ _ _ _ _ mi mw, hΓ1', ← relH_comp R _ _ _ _ _ mK mw]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
end
