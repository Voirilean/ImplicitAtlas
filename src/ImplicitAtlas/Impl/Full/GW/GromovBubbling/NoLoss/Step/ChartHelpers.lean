import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
import Batteries.Tactic.OpenPrivate

/-!
# Chart, Rigidification, and Measure Helpers for the Bubbling Step

Supporting lemmas for `Bubble.lean`:
1. `exists_rigid_extension`: rigidifies any `S : Bubbling.Marked D a` on a subsequence while
   returning the forgetful map `π` and exact preservation of all existing marks.
2. `exists_smooth_coords_holo`: smooth-point coordinates `(Φ, τ)` with holomorphic inverse `τ`.
3. `mu_image_le_of_min_radius_disc`: 2-omitted-mark disc version of `mu_image_le_of_min_radius`.
4. `surfaceEnergy_finite_eq_zero`, `localEnergyMeasure`, and `isConnected_annulus`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius

open private stableRange_of_isStable exists_forget_last_r from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X} {J : TameJ M}
  {β : H₂ X} {g n : ℕ} {a : ℕ → StableMap J β g n}

private lemma eq_rec_symm_eq_rec {α : ℕ → Type*} {a b : ℕ} (h : a = b) (x : α b) :
    (h ▸ (h.symm ▸ x : α a) : α b) = x := by
  subst h; rfl

private lemma rigid_of_cast {a b : ℕ} (h : a = b) (C : StableMarked g a)
    (hR : Subsingleton (automorphismGroup (markedRelation g b) (h ▸ C : StableMarked g b).val)) :
    Subsingleton (automorphismGroup (markedRelation g a) C.val) := by
  subst h; exact hR

private lemma tendsto_of_cast {a b : ℕ} (h : a = b)
    (L : ℕ → StableMarked g a) (C : StableMarked g a)
    (hconv : letI := D.curves.curves g b
      Tendsto (fun k => DMcoarsePoint (markedRelation g b) (h ▸ L k)) atTop
        (𝓝 (DMcoarsePoint (markedRelation g b) (h ▸ C)))) :
    letI := D.curves.curves g a
    Tendsto (fun k => DMcoarsePoint (markedRelation g a) (L k)) atTop
      (𝓝 (DMcoarsePoint (markedRelation g a) C)) := by
  subst h; exact hconv

/-! ### Section 1: Rigidification preserving marks and returning the forgetful map -/

/-- Rigidify any marked sequence `S : Bubbling.Marked D a` on a subsequence `φ`, returning the
rigidified extra-marks sequence `L'`, rigid limit curve `C'`, forgetful map `π`, and exact
preservation of all existing marks of `S`. -/
theorem exists_rigid_extension
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (S : Bubbling.Marked D a) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (r : ℕ)
      (L' : ∀ k, ExtraMarks (a (S.idx (φ k))) (S.ℓ + r))
      (C' : StableMarked g (n + (S.ℓ + r)))
      (_ : letI := D.curves.curves g (n + (S.ℓ + r));
        Tendsto (fun k => DMcoarsePoint (markedRelation g (n + (S.ℓ + r))) (L' k).curve)
          atTop (𝓝 (DMcoarsePoint (markedRelation g (n + (S.ℓ + r))) C')))
      (π : PointedClasses g (n + (S.ℓ + r)) → PointedClasses g (n + S.ℓ)),
      Subsingleton (automorphismGroup (markedRelation g (n + (S.ℓ + r))) C'.val) ∧
      (letI := D.curves.points g (n + (S.ℓ + r)); letI := D.curves.points g (n + S.ℓ);
        Continuous π) ∧
      (∀ k (x : (a (S.idx (φ k))).domain.curve.C),
        π (intoUniversal (L' k).curve x) = intoUniversal (S.L (φ k)).curve x) ∧
      (∀ k (i : Fin (n + S.ℓ)),
        (L' k).curve.val.mark (Fin.cast (Nat.add_assoc n S.ℓ r) (Fin.castAdd r i)) =
          (S.L (φ k)).curve.val.mark i) := by
  classical
  let m : ℕ := n + S.ℓ
  have hm : stableRange g m := stableRange_of_isStable S.C.val S.C.property
  obtain ⟨⟨A, hA⟩, hFib⟩ := hDM
  have hDM_cf : (∃ A : CurveCharts, ∀ g k (h : stableRange g k),
      atlasComparison D.curves (A g k h) ∧ lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves :=
    ⟨⟨A, fun g k hk => ⟨(hA g k hk).2.1, (hA g k hk).2.2.1⟩⟩, hFib⟩
  have hForget := (ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.proved
    D.curves hDM_cf hReord).1
  have hrcc : rigidCurveComparison D.curves g m := (hA g m hm).2.2.2
  obtain ⟨ρ⟩ := hrcc.1 S.C
  let r : ℕ := ρ.ℓ
  let C' : StableMarked g (m + r) := ⟨addMarks S.C.val r ρ.y ρ.hy, ρ.stable⟩
  have hmr : stableRange g (m + r) := by unfold stableRange at hm ⊢; omega
  have hatlas_mr : atlasComparison D.curves (A g (m + r) hmr) := (hA g (m + r) hmr).2.1
  have hball_mem : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ∃ (B : StableMarked g (m + r))
        (hs : IsStable (markedRelation g m) (dropAux (n := m) (r := r) B.val)),
        DMcoarsePoint (markedRelation g m) ⟨_, hs⟩ =
          DMcoarsePoint (markedRelation g m) (S.L k).curve ∧
        (letI := D.curves.points g (m + r);
          Metric.hausdorffDist (pointedImage B) (pointedImage C') < 1 / ((j : ℝ) + 1)) := by
    intro j
    let ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let V : Set (StableClasses g m) :=
      {y | ∃ B : StableMarked g (m + r),
        ∃ hs : IsStable (markedRelation g m) (dropAux (n := m) (r := r) B.val),
          DMcoarsePoint (markedRelation g m) ⟨_, hs⟩ = y ∧
          (letI := D.curves.points g (m + r);
            Metric.hausdorffDist (pointedImage B) (pointedImage C') < ε)}
    have hV_ball : V ∈ rigidCurveBalls D.curves S.C ρ := ⟨ε, hε, rfl⟩
    letI : MetricSpace (StableClasses g m) := D.curves.curves g m
    have hV_int : DMcoarsePoint (markedRelation g m) S.C ∈ interior V :=
      (hrcc.2.1 S.C ρ V).mpr ⟨V, hV_ball, Subset.rfl⟩
    exact Filter.eventually_atTop.mp (S.conv (mem_interior_iff_mem_nhds.mp hV_int))
  choose N hN using hball_mem
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j prev => max (prev + 1) (N (j + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_left _ _)
  have hφ_ge : ∀ j, N j ≤ φ j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hstep : ∀ j, ∃ (B : StableMarked g (m + r))
      (hs : IsStable (markedRelation g m) (dropAux (n := m) (r := r) B.val)),
      DMcoarsePoint (markedRelation g m) ⟨_, hs⟩ =
        DMcoarsePoint (markedRelation g m) (S.L (φ j)).curve ∧
      (letI := D.curves.points g (m + r);
        Metric.hausdorffDist (pointedImage B) (pointedImage C') < 1 / ((j : ℝ) + 1)) :=
    fun j => hN j (φ j) (hφ_ge j)
  choose B hs hB_eq hB_dist using hstep
  have hL'_ex : ∀ j, ∃ L' : ExtraMarks (a (S.idx (φ j))) (S.ℓ + r),
      ∀ (h_eq : n + (S.ℓ + r) = (n + S.ℓ) + r),
        DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) (h_eq ▸ L'.curve) =
          DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) (B j) ∧
        ∃ (z : Fin r → (a (S.idx (φ j))).domain.curve.C)
          (hz : legalMarks (a (S.idx (φ j))).domain.curve.ν
            (Sum.elim (S.L (φ j)).curve.val.mark z ∘ finSumFinEquiv.symm))
          (hst : IsStable (markedRelation g ((n + S.ℓ) + r))
            (addMarks (S.L (φ j)).curve.val r z hz)),
          (h_eq ▸ L'.curve : StableMarked g ((n + S.ℓ) + r)) =
            ⟨addMarks (S.L (φ j)).curve.val r z hz, hst⟩ := by
    intro j
    obtain ⟨e₀, he₀_iso, he₀_mark⟩ := Quotient.exact (hB_eq j)
    obtain ⟨e, he⟩ := iso_mem_iff.mp he₀_iso
    have he_mark : ∀ i : Fin m, e.hom ((B j).val.mark (Fin.castAdd r i)) = (S.L (φ j)).curve.val.mark i := by
      intro i; rw [he]; exact he₀_mark i
    let z : Fin r → (a (S.idx (φ j))).domain.curve.C := fun k =>
      e.hom ((B j).val.mark (finSumFinEquiv (Sum.inr k)))
    have hmark_B : ∀ i : Fin (m + r),
        (Sum.elim (S.L (φ j)).curve.val.mark z ∘ (finSumFinEquiv (m := m) (n := r)).symm) i =
          e.hom ((B j).val.mark i) := by
      intro i
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := m) (n := r)).surjective i
      rcases u with p | q
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact (he_mark p).symm
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    have hz : legalMarks (a (S.idx (φ j))).domain.curve.ν
        (Sum.elim (S.L (φ j)).curve.val.mark z ∘ finSumFinEquiv.symm) := by
      refine ⟨fun i₁ i₂ h => ?_, fun i => ?_⟩
      · rw [hmark_B i₁, hmark_B i₂] at h
        exact (B j).val.legal.1 (e.hom.injective h)
      · rw [hmark_B i]
        rintro ⟨u, v, huv, hu, hv⟩
        refine (B j).val.legal.2 i ⟨e.lift.symm u, e.lift.symm v,
          fun h => huv (e.lift.symm.injective h), ?_, ?_⟩
        · apply e.hom.injective
          exact (e.hom_ν (e.lift.symm u)).trans (by rw [e.lift.apply_symm_apply]; exact hu)
        · apply e.hom.injective
          exact (e.hom_ν (e.lift.symm v)).trans (by rw [e.lift.apply_symm_apply]; exact hv)
    let e' : MarkedCurve.Iso (B j).val (addMarks (S.L (φ j)).curve.val r z hz) :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun i => (hmark_B i).symm }
    have hst : IsStable (markedRelation g (m + r)) (addMarks (S.L (φ j)).curve.val r z hz) :=
      isStable_addMarks _ (S.L (φ j)).curve.property z hz
    obtain ⟨L', hL'⟩ := combine_extraMarks (S.L (φ j)) z hz
    refine ⟨L', fun h_eq => ⟨?_, z, hz, hst, hL' h_eq⟩⟩
    rw [hL' h_eq]
    have hB_to : DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) (B j) =
        DMcoarsePoint (markedRelation g ((n + S.ℓ) + r)) ⟨addMarks (S.L (φ j)).curve.val r z hz, hst⟩ :=
      Quotient.sound ⟨e'.hom, iso_mem_iff.mpr ⟨e', rfl⟩, e'.hom_mark⟩
    exact hB_to.symm
  choose L' hL' using hL'_ex
  have hB_conv : letI := D.curves.curves g (m + r)
      Tendsto (fun j => DMcoarsePoint (markedRelation g (m + r)) (B j)) atTop
        (𝓝 (DMcoarsePoint (markedRelation g (m + r)) C')) := by
    letI : MetricSpace (StableClasses g (m + r)) := D.curves.curves g (m + r)
    letI : MetricSpace (PointedClasses g (m + r)) := D.curves.points g (m + r)
    haveI : CompactSpace (PointedClasses g (m + r)) := hatlas_mr.2.2.1
    have hproj_cont : Continuous (UniversalCurve.coarseProjQuot (markedRelation g (m + r))) :=
      hatlas_mr.2.2.2.2.1
    haveI : ConnectedSpace C'.val.curve.C := C'.val.curve.connected
    obtain ⟨z₀⟩ := (inferInstance : Nonempty C'.val.curve.C)
    have hpt_ex : ∀ j, ∃ w : (B j).val.curve.C,
        dist (intoUniversal (B j) w) (intoUniversal C' z₀) < 1 / ((j : ℝ) + 1) := by
      intro j
      haveI : ConnectedSpace (B j).val.curve.C := (B j).val.curve.connected
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (B j).val.curve.C)
      have hneB : (pointedImage (B j)).Nonempty := ⟨intoUniversal (B j) w₀, w₀, rfl⟩
      have hneC : (pointedImage C').Nonempty := ⟨intoUniversal C' z₀, z₀, rfl⟩
      have hgc := (graphClose_iff (hatlas_mr.2.2.2.2.2.2.2 (B j)).1
        (hatlas_mr.2.2.2.2.2.2.2 C').1 hneB hneC).mpr (hB_dist j)
      obtain ⟨y, ⟨w, rfl⟩, hdw⟩ := hgc.2 (intoUniversal C' z₀) ⟨z₀, rfl⟩
      exact ⟨w, by rwa [dist_comm]⟩
    choose w hw using hpt_ex
    have hw_tend : Tendsto (fun j => intoUniversal (B j) (w j)) atTop (𝓝 (intoUniversal C' z₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun j hj => ?_⟩
      have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      exact lt_of_lt_of_le (hw j) (hle.trans hK.le)
    exact (hproj_cont.tendsto (intoUniversal C' z₀)).comp hw_tend
  have h_assoc : n + (S.ℓ + r) = (n + S.ℓ) + r := (Nat.add_assoc n S.ℓ r).symm
  let C'_cast : StableMarked g (n + (S.ℓ + r)) := h_assoc.symm ▸ C'
  have hC'_back : (h_assoc ▸ C'_cast : StableMarked g ((n + S.ℓ) + r)) = C' :=
    eq_rec_symm_eq_rec h_assoc C'
  have hconv : letI := D.curves.curves g (n + (S.ℓ + r))
      Tendsto (fun k => DMcoarsePoint (markedRelation g (n + (S.ℓ + r))) (L' k).curve)
        atTop (𝓝 (DMcoarsePoint (markedRelation g (n + (S.ℓ + r))) C'_cast)) :=
    tendsto_of_cast h_assoc (fun j => (L' j).curve) C'_cast (by
      rw [hC'_back]
      exact hB_conv.congr (fun j => ((hL' j h_assoc).1).symm))
  have hrig : Subsingleton (automorphismGroup (markedRelation g (n + (S.ℓ + r))) C'_cast.val) :=
    rigid_of_cast h_assoc C'_cast (by rw [hC'_back]; exact ρ.rigid)
  obtain ⟨F, hFc, hF_eq⟩ := exists_forget_last_r D.curves hForget g m hm r
  let π : PointedClasses g (n + (S.ℓ + r)) → PointedClasses g (n + S.ℓ) :=
    F ∘ castPointed h_assoc
  have hπ_cont : letI := D.curves.points g (n + (S.ℓ + r)); letI := D.curves.points g (n + S.ℓ);
      Continuous π := by
    letI := D.curves.points g (n + (S.ℓ + r))
    letI := D.curves.points g ((n + S.ℓ) + r)
    letI := D.curves.points g (n + S.ℓ)
    exact hFc.comp (castPointed_continuous (D := D) h_assoc)
  have hπ_eq : ∀ k (x : (a (S.idx (φ k))).domain.curve.C),
      π (intoUniversal (L' k).curve x) = intoUniversal (S.L (φ k)).curve x := by
    intro k x
    obtain ⟨z_pts, hz_pts, hst_pts, hcast_eq⟩ := (hL' k h_assoc).2
    show F (castPointed h_assoc (intoUniversal (L' k).curve x)) =
      intoUniversal (S.L (φ k)).curve x
    have hP : (h_assoc ▸ (L' k).curve : StableMarked g (m + r)).val.curve =
        (a (S.idx (φ k))).domain.curve := by
      rw [hcast_eq]; rfl
    rw [castPointed_intoUniversal h_assoc (L' k).curve x hP]
    have hgen : ∀ (P Q : StableMarked g (m + r)) (hPQ : P = Q)
        (u : (a (S.idx (φ k))).domain.curve.C)
        (hP : P.val.curve = (a (S.idx (φ k))).domain.curve)
        (hQ : Q.val.curve = (a (S.idx (φ k))).domain.curve),
        intoUniversal P (cast (congrArg (fun C : NodalCurve => C.C) hP.symm) u) =
        intoUniversal Q (cast (congrArg (fun C : NodalCurve => C.C) hQ.symm) u) := by
      intro P Q hPQ u hP hQ; subst hPQ; rfl
    have hstep_u := hgen (h_assoc ▸ (L' k).curve)
      ⟨addMarks (S.L (φ k)).curve.val r z_pts hz_pts, hst_pts⟩ hcast_eq x hP rfl
    rw [hstep_u]
    simpa only [cast_eq] using hF_eq (S.L (φ k)).curve z_pts hz_pts hst_pts x
  have hmark_pres : ∀ k (i : Fin (n + S.ℓ)),
      (L' k).curve.val.mark (Fin.cast (Nat.add_assoc n S.ℓ r) (Fin.castAdd r i)) =
        (S.L (φ k)).curve.val.mark i := by
    intro k i
    obtain ⟨z_pts, hz_pts, hst_pts, hcast_eq⟩ := (hL' k h_assoc).2
    have hgen : ∀ (b : ℕ) (hb : n + (S.ℓ + r) = b)
        (A : MarkedCurve g (n + (S.ℓ + r))) (B : MarkedCurve g b)
        (hAB : (hb ▸ A : MarkedCurve g b) = B) (j : Fin b),
        A.mark (Fin.cast hb.symm j) =
          cast (congrArg (fun C : NodalCurve => C.C) (by subst hb; exact congrArg MarkedCurve.curve hAB.symm)) (B.mark j) := by
      intro b hb A B hAB j; subst hb; subst hAB; rfl
    have h1 : (h_assoc ▸ (L' k).curve.val : MarkedCurve g (m + r)) =
        addMarks (S.L (φ k)).curve.val r z_pts hz_pts := by
      have hval : ∀ (b : ℕ) (hb : n + (S.ℓ + r) = b) (X : StableMarked g (n + (S.ℓ + r))),
          (hb ▸ X : StableMarked g b).val = (hb ▸ X.val : MarkedCurve g b) := by
        intro b hb X; subst hb; rfl
      rw [← hval (m + r) h_assoc (L' k).curve]
      exact congrArg Subtype.val hcast_eq
    have h2 := hgen (m + r) h_assoc (L' k).curve.val
      (addMarks (S.L (φ k)).curve.val r z_pts hz_pts) h1 (Fin.castAdd r i)
    rw [h2]
    simp only [cast_eq, addMarks, Function.comp_apply]
    have hcast_eq_fin : Fin.castAdd r i = finSumFinEquiv (Sum.inl i) := rfl
    rw [hcast_eq_fin, Equiv.symm_apply_apply, Sum.elim_inl]
  exact ⟨φ, hφ_mono, r, L', C'_cast, hconv, π, hrig, hπ_cont, hπ_eq, hmark_pres⟩

/-! ### Section 2: Smooth-point holomorphic coordinates with holomorphic inverse `τ` -/

/-- Smooth-point fibre coordinates `(Φ, τ)` on `P` near `c ∈ NodalSmooth P`, upgraded with
holomorphicity of the inverse coordinate `τ` on `W` and the left-inverse identity `τ (Φ b t) = t`. -/
theorem exists_smooth_coords_holo {m : ℕ} (P : CurvePatch g m) (c : P.T) (hc : c ∈ NodalSmooth P) :
    ∃ (Φ : P.B → ℂ → P.T) (τ : P.T → ℂ) (W : Set P.T) (B0 : Set P.B) (r : ℝ),
      0 < r ∧ IsOpen W ∧ c ∈ W ∧ IsOpen B0 ∧ P.F.proj c ∈ B0 ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ) ω τ W ∧ τ c = 0 ∧
      ContinuousAt (fun q : P.B × ℂ => Φ q.1 q.2) (P.F.proj c, 0) ∧ Φ (P.F.proj c) 0 = c ∧
      (∀ y ∈ W, Φ (P.F.proj y) (τ y) = y) ∧
      ∀ b ∈ B0, (∀ t ∈ Metric.ball (0 : ℂ) r,
          P.F.proj (Φ b t) = b ∧ Φ b t ∈ NodalSmooth P ∧ Φ b t ∈ W ∧ τ (Φ b t) = t) ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω (Φ b) (Metric.ball 0 r) ∧
        Set.InjOn (Φ b) (Metric.ball 0 r) := by
  classical
  set χT := chartAt (TotalModel g m) c with hχT
  set χB := chartAt (BaseModel g m) (P.F.proj c) with hχB
  set w0 : TotalModel g m := χT c with hw0
  set F : TotalModel g m → BaseModel g m := fun w => χB (P.F.proj (χT.symm w)) with hF
  have hw0t : w0 ∈ χT.target := mem_chart_target _ c
  have hχ0 : χT.symm w0 = c := χT.left_inv (mem_chart_source _ c)
  have hFa : AnalyticAt ℂ F w0 := by
    have h1 := P.hol c
    rw [contMDiffAt_iff] at h1
    have h2 := h1.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, Set.range_id] at h2
    exact (contDiffWithinAt_univ.1 h2).analyticAt
  have hsurj : Function.Surjective (fderiv ℂ F w0) := by
    have hd : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj c :=
      (P.geom.projection c).mdifferentiableAt (by decide)
    have h1 : mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj c = fderiv ℝ F w0 := by
      rw [mfderiv, if_pos hd]
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        Set.range_id, fderivWithin_univ]
      rfl
    have h2 : Function.Surjective (fderiv ℝ F w0) := h1 ▸ hc
    rwa [hFa.differentiableAt.fderiv_restrictScalars ℝ] at h2
  set A : TotalModel g m →L[ℂ] BaseModel g m := fderiv ℂ F w0 with hA
  have hker : Module.finrank ℂ (LinearMap.ker (A : TotalModel g m →ₗ[ℂ] BaseModel g m)) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A : TotalModel g m →ₗ[ℂ] BaseModel g m)
    have hr : LinearMap.range (A : TotalModel g m →ₗ[ℂ] BaseModel g m) = ⊤ :=
      LinearMap.range_eq_top.2 hsurj
    rw [hr, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hvne (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  set L : TotalModel g m →L[ℂ] BaseModel g m × ℂ :=
    A.prod (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i) with hL
  have hLinj : Function.Injective (L : TotalModel g m →ₗ[ℂ] BaseModel g m × ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : A u = 0 := congrArg Prod.fst hu
    have h2 : u i = 0 := congrArg Prod.snd hu
    obtain ⟨l, hl⟩ := hspan ⟨u, h1⟩
    have h3 : l • v = u := congrArg Subtype.val hl
    have h4 : l * v i = 0 := by rw [← h2, ← h3]; rfl
    have h5 : l = 0 := (mul_eq_zero.1 h4).resolve_right hi
    rw [← h3, h5, zero_smul]
  have hdim : Module.finrank ℂ (TotalModel g m) = Module.finrank ℂ (BaseModel g m × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
  set Le : TotalModel g m ≃L[ℂ] BaseModel g m × ℂ :=
    (LinearEquiv.ofBijective (L : TotalModel g m →ₗ[ℂ] BaseModel g m × ℂ)
      ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hLinj⟩).toContinuousLinearEquiv with hLe
  set G : TotalModel g m → BaseModel g m × ℂ := fun w => (F w, w i) with hG
  have hGa : AnalyticAt ℂ G w0 :=
    hFa.prod ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt w0)
  have hGd : HasFDerivAt G (Le : TotalModel g m →L[ℂ] BaseModel g m × ℂ) w0 :=
    hFa.differentiableAt.hasFDerivAt.prod
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).hasFDerivAt
  obtain ⟨e, hwe, hec, hbi⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.exists_biholo hGa Le hGd
  set t0 : ℂ := w0 i with ht0
  set u0 : BaseModel g m := χB (P.F.proj c) with hu0
  have he0 : e w0 = (u0, t0) := by
    rw [hec]; simp only [hG, hF, hχ0, ← hu0, ← ht0]
  have hp0 : (u0, t0) ∈ e.target := he0 ▸ e.map_source hwe
  have hes0 : e.symm (u0, t0) = w0 := by rw [← he0, e.left_inv hwe]
  set Ω : Set (BaseModel g m × ℂ) := e.target ∩ e.symm ⁻¹' (χT.target ∩ χT.symm ⁻¹'
    (NodalSmooth P ∩ P.F.proj ⁻¹' χB.source)) with hΩ
  have hΩo : IsOpen Ω :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (χT.continuousOn_symm.isOpen_inter_preimage χT.open_target
        ((isOpen_nodalSmooth P).inter (χB.open_source.preimage P.F.proj_continuous)))
  have hΩ0 : (u0, t0) ∈ Ω := by
    refine ⟨hp0, ?_⟩
    show e.symm (u0, t0) ∈ χT.target ∩ χT.symm ⁻¹' _
    rw [hes0]
    refine ⟨hw0t, ?_⟩
    show χT.symm w0 ∈ NodalSmooth P ∩ P.F.proj ⁻¹' χB.source
    rw [hχ0]
    exact ⟨hc, mem_chart_source _ _⟩
  obtain ⟨V, I, hVo, hIo, hV0, hI0, hVI⟩ := isOpen_prod_iff.1 hΩo u0 t0 hΩ0
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hIo t0 hI0
  have hmem : ∀ u ∈ V, ∀ t ∈ Metric.ball (0 : ℂ) r, (u, t + t0) ∈ Ω := by
    intro u hu t ht
    refine hVI ⟨hu, hrI ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ht ⊢
    rw [sub_zero] at ht
    rwa [add_sub_cancel_right]
  set Φ : P.B → ℂ → P.T := fun b t => χT.symm (e.symm (χB b, t + t0)) with hΦ
  set τ : P.T → ℂ := fun y => (e (χT y)).2 - t0 with hτ
  set B0 : Set P.B := χB.source ∩ χB ⁻¹' V with hB0
  have hB0o : IsOpen B0 := χB.continuousOn.isOpen_inter_preimage χB.open_source hVo
  have hcB0 : P.F.proj c ∈ B0 := ⟨mem_chart_source _ _, hV0⟩
  set W : Set P.T := (χT.source ∩ χT ⁻¹' e.source) ∩ P.F.proj ⁻¹' B0 with hW
  have hWo : IsOpen W :=
    (χT.continuousOn.isOpen_inter_preimage χT.open_source e.open_source).inter
      (hB0o.preimage P.F.proj_continuous)
  have hcW : c ∈ W := ⟨⟨mem_chart_source _ c, hwe⟩, hcB0⟩
  have hτc : τ c = 0 := by simp only [hτ, ← hw0, he0, sub_self]
  have hΦc : Φ (P.F.proj c) 0 = c := by simp only [hΦ, ← hu0, zero_add, hes0, hχ0]
  have hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ) ω τ W := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g m) ω χT y :=
      contMDiffOn_chart.contMDiffAt (χT.open_source.mem_nhds hy.1.1)
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m × ℂ) ω e (χT y) :=
      (hbi.fwd (χT y) hy.1.2).contDiffAt.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℂ, BaseModel g m × ℂ) 𝓘(ℂ, ℂ) ω (fun q : BaseModel g m × ℂ => q.2 - t0)
        (e (χT y)) :=
      (contDiffAt_snd.sub contDiffAt_const).contMDiffAt
    exact (h3.comp y (h2.comp y h1)).contMDiffWithinAt
  refine ⟨Φ, τ, W, B0, r, hr, hWo, hcW, hB0o, hcB0, hτ_hol, hτc, ?_, hΦc, ?_, ?_⟩
  · have h1 : ContinuousAt (fun q : P.B × ℂ => (χB q.1, q.2 + t0)) (P.F.proj c, 0) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (P.F.proj c, (0 : ℂ)))
          (χB.continuousAt (mem_chart_source _ (P.F.proj c))) continuousAt_fst).prod
        (continuousAt_snd.add continuousAt_const)
    have h2 : ContinuousAt e.symm (χB (P.F.proj c), 0 + t0) := by
      rw [zero_add]; exact e.continuousAt_symm hp0
    have h3 : ContinuousAt χT.symm (e.symm (χB (P.F.proj c), 0 + t0)) := by
      rw [zero_add, ← hu0, hes0]; exact χT.continuousAt_symm hw0t
    exact h3.comp (f := fun q : P.B × ℂ => e.symm (χB q.1, q.2 + t0))
      (h2.comp (f := fun q : P.B × ℂ => (χB q.1, q.2 + t0)) h1)
  · intro y hy
    have h1 : e (χT y) = (χB (P.F.proj y), (χT y) i) := by
      rw [hec]; simp only [hG, hF, χT.left_inv hy.1.1]
    have h2 : (χB (P.F.proj y), τ y + t0) = e (χT y) := by
      simp only [hτ, sub_add_cancel, h1]
    simp only [hΦ, h2, e.left_inv hy.1.2, χT.left_inv hy.1.1]
  · intro b hb
    have hΩb : ∀ t ∈ Metric.ball (0 : ℂ) r, (χB b, t + t0) ∈ Ω := hmem _ hb.2
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · have h := hΩb t ht
      have h1 : (χT.symm (e.symm (χB b, t + t0))) ∈ NodalSmooth P := h.2.2.1
      have h2 : P.F.proj (χT.symm (e.symm (χB b, t + t0))) ∈ χB.source := h.2.2.2
      have h3 : χB (P.F.proj (χT.symm (e.symm (χB b, t + t0)))) = χB b := by
        have h4 := e.right_inv h.1
        rw [hec] at h4
        exact congrArg Prod.fst h4
      have hproj : P.F.proj (Φ b t) = b := χB.injOn h2 hb.1 h3
      have hmemW : Φ b t ∈ W := by
        refine ⟨⟨χT.map_target h.2.1, ?_⟩, ?_⟩
        · show χT (χT.symm (e.symm (χB b, t + t0))) ∈ e.source
          rw [χT.right_inv h.2.1]
          exact e.map_target h.1
        · show P.F.proj (Φ b t) ∈ B0
          rw [hproj]; exact hb
      have hτΦ : τ (Φ b t) = t := by
        show (e (χT (χT.symm (e.symm (χB b, t + t0))))).2 - t0 = t
        rw [χT.right_inv h.2.1, e.right_inv h.1]
        simp
      exact ⟨hproj, h1, hmemW, hτΦ⟩
    · intro t ht
      have h := hΩb t ht
      have h1 : AnalyticAt ℂ (fun s : ℂ => e.symm (χB b, s + t0)) t :=
        (hbi.inv _ h.1).comp (f := fun s : ℂ => (χB b, s + t0))
          (analyticAt_const.prod (analyticAt_id.add analyticAt_const))
      have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g m) ω χT.symm
          (e.symm (χB b, t + t0)) :=
        contMDiffOn_chart_symm.contMDiffAt (χT.open_target.mem_nhds h.2.1)
      exact (h2.comp t h1.contDiffAt.contMDiffAt).contMDiffWithinAt
    · intro s hs t ht hst
      have h1 := χT.symm.injOn (hΩb s hs).2.1 (hΩb t ht).2.1 hst
      have h2 := e.symm.injOn (hΩb s hs).1 (hΩb t ht).1 h1
      exact add_right_cancel (congrArg Prod.snd h2)

/-! ### Section 3: Disc version of the Courant–Lebesgue energy bound (2 omitted marks) -/

/-- Disc version of `MinRadius.mu_image_le_of_min_radius`: for an injective holomorphic map
`f : ℂ → ℂ` on `Metric.ball 0 r'` omitting TWO well-separated marks `c_ctr + r_k * α₁` and
`c_ctr + r_k * α₂`, `μ (f '' Metric.ball 0 δ) ≤ max M (E_tot - M)`. -/
theorem mu_image_le_of_min_radius_disc {μ : Measure ℂ} {R₀ M E_tot : ℝ}
    (_hR₀ : 0 < R₀) (hM : 0 < M) (hME : M ≤ E_tot)
    (hμ_tot : μ Set.univ ≤ ENNReal.ofReal E_tot)
    {c_ctr : ℂ} (hc_ctr : ‖c_ctr‖ ≤ R₀ / 8)
    {r_k : ℝ} (hr_k : 0 < r_k) (hr_small : r_k ≤ R₀ / 40)
    (hcap : ENNReal.ofReal M ≤ μ (Metric.ball c_ctr r_k))
    (hmin : ∀ c' ∈ Metric.closedBall (0 : ℂ) (R₀ / 4),
      μ (Metric.ball c' ((7 / 8 : ℝ) * r_k)) < ENNReal.ofReal M)
    {α₁ α₂ : ℂ} (hsep : (1 / 2 : ℝ) < ‖st α₁ - st α₂‖)
    {r' δ : ℝ} (hδ : 0 < δ) (hδr : δ < r')
    (hη : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r' / δ)) < 1 / 4000)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r'))
    (hinj : Set.InjOn f (Metric.ball 0 r'))
    (homit₁ : c_ctr + (r_k : ℂ) * α₁ ∉ f '' Metric.ball 0 r')
    (homit₂ : c_ctr + (r_k : ℂ) * α₂ ∉ f '' Metric.ball 0 r') :
    μ (f '' Metric.ball 0 δ) ≤ max (ENNReal.ofReal M) (ENNReal.ofReal (E_tot - M)) := by
  let h : ℂ → ℂ := fun w => (f w - c_ctr) / (r_k : ℂ)
  have hr_ne : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_k.ne'
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 r') :=
    (hf.sub (differentiableOn_const c_ctr)).div_const (r_k : ℂ)
  have hh_inj : Set.InjOn h (Metric.ball 0 r') := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : f w₁ - c_ctr = f w₂ - c_ctr := by
      have := congrArg (· * (r_k : ℂ)) heq
      simpa [h, div_mul_cancel₀ _ hr_ne] using this
    exact hinj hw₁ hw₂ (sub_left_inj.mp h1)
  have hh_omit : ∀ α : ℂ, c_ctr + (r_k : ℂ) * α ∉ f '' Metric.ball 0 r' →
      α ∉ h '' Metric.ball 0 r' := by
    rintro α homit ⟨w, hw, heq⟩
    apply homit
    refine ⟨w, hw, ?_⟩
    have h1 : f w - c_ctr = (r_k : ℂ) * α := by
      have := congrArg (· * (r_k : ℂ)) heq
      simp only [h] at this
      rw [div_mul_cancel₀ _ hr_ne] at this
      rw [this, mul_comm]
    linear_combination h1
  have hdiam_le := chordal_diam_disc_le hδ hδr hh_diff hh_inj
    (hh_omit α₁ homit₁) (hh_omit α₂ homit₂) (by linarith) (by linarith)
  have hdiam : ∀ w₁ ∈ Metric.ball (0 : ℂ) δ, ∀ w₂ ∈ Metric.ball (0 : ℂ) δ,
      ‖st (h w₁) - st (h w₂)‖ < 1 / 1000 := fun w₁ hw₁ w₂ hw₂ =>
    lt_of_le_of_lt (hdiam_le w₁ hw₁ w₂ hw₂) (by linarith)
  by_cases hnear : ∃ w₀ ∈ Metric.ball (0 : ℂ) δ, ‖h w₀‖ < 4
  · obtain ⟨w₀, hw₀, hw₀_lt⟩ := hnear
    have hf₀_norm : ‖f w₀‖ ≤ R₀ / 4 := by
      have hfw : f w₀ = c_ctr + (r_k : ℂ) * h w₀ := by
        simp only [h]; field_simp [hr_ne]
      have htri : ‖f w₀‖ ≤ ‖c_ctr‖ + ‖(r_k : ℂ) * h w₀‖ := by
        rw [hfw]; exact norm_add_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_k.le] at htri
      nlinarith
    have hf₀_mem : f w₀ ∈ Metric.closedBall (0 : ℂ) (R₀ / 4) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hf₀_norm
    have hsub : f '' Metric.ball 0 δ ⊆ Metric.ball (f w₀) ((7 / 8 : ℝ) * r_k) := by
      rintro _ ⟨w, hw, rfl⟩
      have hch : ‖st (h w₀) - st (h w)‖ < 1 / 1000 := hdiam w₀ hw₀ w hw
      have hdiff_h : ‖h w₀ - h w‖ < 1 / 2 := norm_sub_lt_half_of_st_dist hw₀_lt hch
      rw [Metric.mem_ball, dist_eq_norm]
      have hfeq : f w - f w₀ = -(r_k : ℂ) * (h w₀ - h w) := by
        simp only [h]; field_simp [hr_ne]; ring
      rw [hfeq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_k.le]
      nlinarith
    exact ((measure_mono hsub).trans (hmin (f w₀) hf₀_mem).le).trans (le_max_left _ _)
  · push_neg at hnear
    have hdisj : Disjoint (f '' Metric.ball 0 δ) (Metric.ball c_ctr r_k) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hmem
      rw [Metric.mem_ball, dist_eq_norm] at hmem
      have hge := hnear w hw
      have hnorm : ‖h w‖ = ‖f w - c_ctr‖ / r_k := by
        simp only [h, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_k.le]
      rw [hnorm, le_div_iff₀ hr_k] at hge
      linarith
    have hsum : μ (f '' Metric.ball 0 δ) + μ (Metric.ball c_ctr r_k) ≤ ENNReal.ofReal E_tot := by
      rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
      exact (measure_mono (Set.subset_univ _)).trans hμ_tot
    have hsum' : μ (f '' Metric.ball 0 δ) + ENNReal.ofReal M ≤ ENNReal.ofReal E_tot :=
      (add_le_add_left hcap _).trans hsum
    have hle_sub : μ (f '' Metric.ball 0 δ) ≤ ENNReal.ofReal (E_tot - M) := by
      have heq : ENNReal.ofReal E_tot = ENNReal.ofReal (E_tot - M) + ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hME) hM.le, sub_add_cancel]
      rw [heq] at hsum'
      exact WithTop.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum'
    exact hle_sub.trans (le_max_right _ _)

/-! ### Section 4: Surface energy of finite sets, localEnergy measure, and annulus connectedness -/

/-- A finite subset of a normalizing surface has zero `surfaceEnergy`. -/
lemma surfaceEnergy_finite_eq_zero (S : AN.NormalizingSurface) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, CR J f z)
    {F : Set S.carrier} (hF : F.Finite) :
    surfaceEnergy J S f F = 0 := by
  refine le_antisymm ?_ (zero_le _)
  have hle := surfaceEnergy_le_sum J S hf hcr (ι := Empty)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    hF (by intro x hx; exact Or.inr hx)
  simpa using hle

/-- The Borel measure on `ℂ` given by `localEnergy J v` restricted to an open set `U`. -/
def localEnergyMeasure (v : ℂ → X) (U : Set ℂ) : Measure ℂ :=
  (volume.withDensity (fun w => ENNReal.ofReal (energyDensity J v w))).restrict U

lemma localEnergyMeasure_apply (v : ℂ → X) {U : Set ℂ} (hU : MeasurableSet U) (s : Set ℂ) :
    localEnergyMeasure (J := J) v U s = localEnergy J v (s ∩ U) := by
  unfold localEnergyMeasure localEnergy
  rw [Measure.restrict_apply' hU, withDensity_apply' _ (s ∩ U)]

lemma localEnergyMeasure_univ (v : ℂ → X) {U : Set ℂ} (hU : MeasurableSet U) :
    localEnergyMeasure (J := J) v U Set.univ = localEnergy J v U := by
  rw [localEnergyMeasure_apply v hU, Set.univ_inter]

lemma localEnergyMeasure_singleton (v : ℂ → X) (U : Set ℂ) (x : ℂ) :
    localEnergyMeasure (J := J) v U {x} = 0 := by
  unfold localEnergyMeasure
  have h1 : (volume.withDensity (fun w => ENNReal.ofReal (energyDensity J v w))) {x} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton x)]
    simp [Measure.restrict_singleton]
  exact le_antisymm ((Measure.restrict_le_self {x}).trans h1.le) (zero_le _)

/-- Any nonempty annulus `annulus c r` (with `0 ≤ c`, `0 < r`) is connected. -/
lemma isConnected_annulus {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hne : (annulus c r).Nonempty) :
    IsConnected (annulus c r) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hlt : c / r < r := hz₀.1.trans hz₀.2
  let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hΦ_cont : Continuous Φ :=
    Complex.continuous_ofReal.comp continuous_fst |>.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hrect : IsConnected (Set.Ioo (c / r) r ×ˢ (Set.univ : Set ℝ)) :=
    (isConnected_Ioo hlt).prod isConnected_univ
  have himg : Φ '' (Set.Ioo (c / r) r ×ˢ (Set.univ : Set ℝ)) = annulus c r := by
    ext w
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, _⟩, rfl⟩
      have hρ_pos : 0 < ρ := lt_of_le_of_lt (div_nonneg hc hr.le) hρ.1
      have hn : ‖Φ (ρ, θ)‖ = ρ := by
        simp [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
      exact ⟨hn.symm ▸ hρ.1, hn.symm ▸ hρ.2⟩
    · intro hw
      refine ⟨(‖w‖, Complex.arg w), ⟨hw, Set.mem_univ _⟩, ?_⟩
      simp [Φ, Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I]
  rw [← himg]
  exact hrect.image Φ hΦ_cont.continuousOn

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers
end
