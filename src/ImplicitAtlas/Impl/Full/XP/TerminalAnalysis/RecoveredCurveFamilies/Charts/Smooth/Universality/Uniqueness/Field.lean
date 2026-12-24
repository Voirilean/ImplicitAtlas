import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Flow

/-!
# No holomorphic vector fields on a node-free stable curve

A holomorphic vector field on the normalization of a node-free stable curve which vanishes at the
marks is zero: otherwise its flow gives infinitely many automorphisms (Arbarello–Cornalba–Griffiths,
Ch. XI, §3; Deligne–Mumford 1969, Lemma 1.4).
-/

noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniq

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

variable {g n : ℕ}

theorem field_eq_zero (Γ : MarkedCurve g n) (hnodes : Γ.curve.nodes = ∅)
    (hstab : ImplicitAtlas.Full.DM.IsStable (markedRelation g n) Γ)
    (X : Γ.curve.N → ℂ)
    (hX : ∀ (ψ : ℂ → Γ.curve.N) (κ : Γ.curve.N → ℂ) (U : Set ℂ), IsOpen U → IsOpen (ψ '' U) →
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ U → ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω κ (ψ '' U) →
      (∀ w ∈ U, κ (ψ w) = w) →
      DifferentiableOn ℂ (fun w => (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ (ψ w) (X (ψ w)))) U)
    (hmarks : ∀ (a : Γ.curve.N) (i : Fin n), Γ.curve.ν a = Γ.mark i → X a = 0) :
    ∀ a, X a = 0 := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨A⟩ := exists_holoAtlas Γ.curve.N
  have ho : ∀ j, IsOpen (A.ψ j '' ball (0 : ℂ) 4) := fun j =>
    A.openImage j _ isOpen_ball subset_rfl
  have hψd : ∀ j, ∀ w ∈ ball (0 : ℂ) 4, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w :=
    fun j w hw => ((A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt le_top
  have hκd : ∀ j, ∀ w ∈ ball (0 : ℂ) 4,
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) := fun j w hw =>
    ((A.κ_smooth j).contMDiffAt ((ho j).mem_nhds (mem_image_of_mem _ hw))).mdifferentiableAt le_top
  have hLK : ∀ j, ∀ w ∈ ball (0 : ℂ) 4, ∀ v : ℂ,
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) v)) = v := by
    intro j w hw v
    have hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) (A.κ j (A.ψ j w)) := by
      rw [A.κψ j w hw]; exact hψd j w hw
    have h := mfderiv_comp (A.ψ j w) hψ (hκd j w hw)
    have he : (A.ψ j ∘ A.κ j) =ᶠ[𝓝 (A.ψ j w)] id := by
      filter_upwards [(ho j).mem_nhds (mem_image_of_mem _ hw)] with q hq
      obtain ⟨z, hz, e⟩ := hq
      simp [← e, A.κψ j z hz]
    rw [he.mfderiv_eq, mfderiv_id] at h
    have h2 := DFunLike.congr_fun h v
    rw [A.κψ j w hw] at h2
    exact h2.symm
  obtain ⟨V, hV⟩ : ∃ V : A.J → ℂ → ℂ, ∀ j w,
      V j w = (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) (X (A.ψ j w))) :=
    ⟨_, fun _ _ => rfl⟩
  have diff4 : ∀ j, DifferentiableOn ℂ (V j) (ball 0 4) := by
    intro j
    have h := hX (A.ψ j) (A.κ j) (ball 0 4) isOpen_ball (ho j) (A.ψ_smooth j) (A.κ_smooth j)
      (A.κψ j)
    exact h.congr fun w _ => hV j w
  have h74 : ball (0 : ℂ) (7 / 4) ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hcl : closedBall (0 : ℂ) (7 / 4) ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have hbd : ∀ j, ∃ C : ℝ, ∀ w ∈ closedBall (0 : ℂ) (7 / 4), ‖V j w‖ ≤ C := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn ((diff4 j).continuousOn.mono hcl)
  choose Cj hCj using hbd
  have hinj : Function.Injective Γ.curve.ν := by
    intro a b hab
    by_contra h
    have hm : Γ.curve.ν a ∈ Γ.curve.nodes := ⟨a, b, h, rfl, hab.symm⟩
    rw [hnodes] at hm
    exact hm
  have hfin : (Γ.curve.ν ⁻¹' range Γ.mark).Finite := (finite_range Γ.mark).preimage hinj.injOn
  have hsol : ∀ j, ∀ w ∈ ball (0 : ℂ) 4,
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (V j w)) = X (A.ψ j w) := by
    intro j w hw
    rw [hV]
    exact hLK j w hw _
  let AF : AtlasField A.toDiscAtlas hfin.toFinset :=
    { V := V
      C := ∑ j, |Cj j|
      diff := fun j => (diff4 j).mono h74
      bound := fun j w hw => le_trans (hCj j w (ball_subset_closedBall hw))
        (le_trans (le_abs_self _)
          (Finset.single_le_sum (f := fun j => |Cj j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)))
      ne := by
        obtain ⟨j, w, hw, hpw⟩ := A.cover p
        have hw4 : w ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hw
        refine ⟨j, w, ball_subset_closedBall hw, fun h0 => hp ?_⟩
        have h := hsol j w hw4
        rw [h0, map_zero] at h
        rw [← hpw]
        exact h.symm
      fixed := fun j w _ hS => by
        obtain ⟨i, hi⟩ := hfin.mem_toFinset.mp hS
        have h0 : X (A.ψ j w) = 0 := hmarks _ i hi.symm
        rw [hV, h0]
        exact map_zero _
      compat := fun i j z w hz hw he => by
        have hz4 := h74 hz
        have hw4 := h74 hw
        have hκj : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ i z) := by
          rw [he]; exact hκd j w hw4
        have hc := mfderiv_comp z hκj (hψd i z hz4)
        have h1 := DFunLike.congr_fun hc (V i z)
        have h2 : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j ∘ A.ψ i) z (V i z))
            = deriv (fun u => A.κ j (A.ψ i u)) z * V i z := by
          rw [mfderiv_eq_fderiv]
          have : (V i z) = (V i z) • (1 : ℂ) := by simp
          change fderiv ℂ (A.κ j ∘ A.ψ i) z (V i z) = _
          conv_lhs => rw [this]
          rw [map_smul, fderiv_deriv, smul_eq_mul, mul_comm]
          rfl
        rw [← h2]
        refine Eq.trans ?_ h1.symm
        show V j w = mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ i z)
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ i) z (V i z))
        have h3 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ i) z (V i z) = X (A.ψ i z) := hsol i z hz4
        rw [h3, hV, ← he] }
  obtain ⟨Φ, _, hΦ, hΦt, h0, hadd, hfix, t0, x0, hmove⟩ := flow_of_field A AF
  let lft : ℂ → (Γ.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.curve.N) := fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hΦ t
      contMDiff_invFun := hΦ (-t) }
  let νe : Γ.curve.N ≃ Γ.curve.C := Equiv.ofBijective Γ.curve.ν ⟨hinj, Γ.curve.ν_surjective⟩
  have hνs : ∀ a, νe.symm (Γ.curve.ν a) = a := fun a => νe.symm_apply_apply a
  let hm : ℂ → Equiv.Perm Γ.curve.C := fun t => νe.symm.trans ((lft t).toEquiv.trans νe)
  have hmap : ∀ t a, hm t (Γ.curve.ν a) = Γ.curve.ν (Φ t a) := by
    intro t a
    show Γ.curve.ν (Φ t (νe.symm (Γ.curve.ν a))) = Γ.curve.ν (Φ t a)
    rw [hνs]
  have hmk : ∀ t i, hm t (Γ.mark i) = Γ.mark i := by
    intro t i
    obtain ⟨a, ha⟩ := Γ.curve.ν_surjective (Γ.mark i)
    have h2 : Φ t a = a := hfix t a (hfin.mem_toFinset.mpr ⟨i, ha.symm⟩)
    rw [← ha, hmap, h2]
  let ee : ℂ → MarkedCurve.Iso Γ Γ := fun t =>
    { lift := lft t, hom := hm t, hom_ν := hmap t, hom_mark := hmk t }
  haveI : Finite (automorphismGroup (markedRelation g n) Γ) := hstab
  let m : ℂ → automorphismGroup (markedRelation g n) Γ := fun t =>
    ⟨hm t, ⟨⟨ee t, rfl⟩, hmk t⟩⟩
  have hrange : (range fun t => Φ t x0).Finite := by
    refine (finite_range fun f : automorphismGroup (markedRelation g n) Γ =>
      νe.symm (f.val (Γ.curve.ν x0))).subset ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨m t, ?_⟩
    show νe.symm (hm t (Γ.curve.ν x0)) = Φ t x0
    rw [hmap, hνs]
  have hpre : IsPreconnected (range fun t => Φ t x0) := isPreconnected_range (hΦt x0).continuous
  exact hpre.infinite_of_nontrivial ⟨Φ t0 x0, ⟨t0, rfl⟩, x0, ⟨0, h0 x0⟩, hmove⟩ hrange

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniq
