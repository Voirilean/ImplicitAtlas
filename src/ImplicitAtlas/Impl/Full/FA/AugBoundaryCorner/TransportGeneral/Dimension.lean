import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Transport
import ImplicitAtlas.Impl.Full.XP.Completion.PCPurityEuclid.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
An atlas identified with a subatlas of a reference atlas has the same virtual dimension: the two
local projection models at a regular point give open embeddings of one space into Euclidean spaces
of the two dimensions, and local homology distinguishes these.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem euclid_point_free (n : ℕ) :
    Nonempty (HA.pointH ℚ (0 : EuclideanSpace ℝ (Fin n)) n ≃ₗ[ℚ] ℚ) := by
  by_cases hn : n = 0
  · subst hn
    exact ImplicitAtlas.Full.VA.PartialPurity.pointH_zero_of_subsingleton ℚ _
  · haveI : NeZero n := ⟨hn⟩
    obtain ⟨i⟩ := ImplicitAtlas.Full.XP.LocalModels.euclidean_point_iso ℚ
      (n := n) (0 : EuclideanSpace ℝ (Fin n))
    exact ⟨i.toLinearEquiv⟩

theorem euclid_point_vanish (n q : ℕ) (h : q ≠ n) :
    Subsingleton (HA.pointH ℚ (0 : EuclideanSpace ℝ (Fin n)) q) := by
  have h0 := ImplicitAtlas.Impl.Full.XP.Completion.PCPurityEuclid.proved n q h
  haveI : Subsingleton (HA.pointH ℚ (0 : Fin n → ℝ) q) := by
    refine ⟨fun a b => ?_⟩
    have z : 𝟙 (HA.pointH ℚ (0 : Fin n → ℝ) q) = 0 := h0.eq_of_src _ _
    have za := ConcreteCategory.congr_hom z a
    have zb := ConcreteCategory.congr_hom z b
    exact za.trans zb.symm
  have e := HA.pointHomeomorph ℚ (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
    (0 : EuclideanSpace ℝ (Fin n)) q
  have z : (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
    map_zero (EuclideanSpace.equiv (Fin n) ℝ)
  rw [z] at e
  exact e.toEquiv.subsingleton

/-- A nonempty space has open embeddings into Euclidean spaces of one dimension only. -/
theorem eq_of_openEmbeddings {W : Type} [TopologicalSpace W] [Nonempty W] {n n' : ℕ}
    (g : C(W, EuclideanSpace ℝ (Fin n))) (hg : IsOpenEmbedding g)
    (g' : C(W, EuclideanSpace ℝ (Fin n'))) (hg' : IsOpenEmbedding g') : n = n' := by
  by_contra hne
  obtain ⟨w⟩ := ‹Nonempty W›
  have key : ∀ (m : ℕ) (k : C(W, EuclideanSpace ℝ (Fin m))), IsOpenEmbedding k →
      Nonempty (HA.pointH ℚ w n ≃ₗ[ℚ]
        HA.pointH ℚ (0 : EuclideanSpace ℝ (Fin m)) n) := by
    intro m k hk
    have hm : Set.MapsTo k {w}ᶜ {k w}ᶜ := fun _ hv he => hv (hk.injective he)
    have h1 := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℚ k hk w (k w) rfl n hm
    have t := HA.pointHomeomorph ℚ (Homeomorph.addRight (-(k w))) (k w) n
    have z : (Homeomorph.addRight (-(k w))) (k w) = (0 : EuclideanSpace ℝ (Fin m)) :=
      add_neg_cancel (k w)
    rw [z] at t
    exact ⟨(LinearEquiv.ofBijective _ h1).trans t⟩
  obtain ⟨a⟩ := key n g hg
  obtain ⟨b⟩ := key n' g' hg'
  obtain ⟨c⟩ := euclid_point_free n
  haveI := euclid_point_vanish n' n hne
  haveI : Subsingleton (HA.pointH ℚ w n) := b.toEquiv.subsingleton
  haveI : Subsingleton ℚ := (a.trans c).symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The local projection model at a point gives, inside every open set near the point, an open set
with an open embedding into the Euclidean space of the expected dimension. -/
theorem exists_open_chart {ι : Type} [DecidableEq ι] {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) (d : ℤ) (I : Finset ι) (y : C.space I)
    (h : GA.LocalProjection C d I I y) :
    ∃ n : ℕ, (n : ℤ) = d + (GA.dimE L I : ℤ) ∧ ∃ S : Set (C.space I), IsOpen S ∧ y ∈ S ∧
      ∀ V : Set (C.space I), IsOpen V → V.Nonempty → V ⊆ S →
        ∃ T : Set (C.space I), IsOpen T ∧ T.Nonempty ∧ T ⊆ V ∧
          ∃ g : C(T, EuclideanSpace ℝ (Fin n)), IsOpenEmbedding g := by
  have hsub : Subsingleton (GA.E L (I \ I)) :=
    ⟨fun a b => funext fun x => absurd x.2 (by simp)⟩
  rcases h with ⟨m, hm, e, hy, _⟩ | ⟨m, hm, e, hy, _, _⟩
  · refine ⟨m, hm, e.source, e.open_source, hy, fun V hV hne hsubV => ?_⟩
    have hc : Continuous fun t : V => (e t.1).1 :=
      continuous_fst.comp (e.continuousOn.comp_continuous continuous_subtype_val
        fun t => hsubV t.2)
    refine ⟨V, hV, hne, Set.Subset.rfl, ⟨_, hc⟩, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc ?_ ?_
    · intro a b hab
      apply Subtype.ext
      exact e.injOn (hsubV a.2) (hsubV b.2) (Prod.ext hab (Subsingleton.elim _ _))
    · intro O hO
      have hW : IsOpen (Subtype.val '' O) := hV.isOpenMap_subtype_val O hO
      have hWs : Subtype.val '' O ⊆ e.source := by
        rintro _ ⟨t, _, rfl⟩
        exact hsubV t.2
      have himg := e.isOpen_image_of_subset_source hW hWs
      have : (fun t : V => (e t.1).1) '' O =
          (fun v : VFC.Rn m => (v, (0 : GA.E L (I \ I)))) ⁻¹' (e '' (Subtype.val '' O)) := by
        ext v
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.1, ⟨t, ht, rfl⟩, Prod.ext rfl (Subsingleton.elim _ _)⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
          exact ⟨t, ht, congrArg Prod.fst hv⟩
      change IsOpen ((fun t : V => (e t.1).1) '' O)
      rw [this]
      exact himg.preimage (continuous_id.prod_mk continuous_const)
  · have hmn : ((m + 1 : ℕ) : ℤ) = d + (GA.dimE L I : ℤ) := by
      push_cast
      exact hm
    refine ⟨m + 1, hmn, e.source, e.open_source, hy, fun V hV hne hsubV => ?_⟩
    let P : Set ((Set.Ici (0 : ℝ) × VFC.Rn m) × GA.E L (I \ I)) := {p | 0 < p.1.1.val}
    have hP : IsOpen P := isOpen_lt continuous_const
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    let T : Set (C.space I) := V ∩ e ⁻¹' P
    have hT : IsOpen T := by
      have h1 := e.continuousOn.isOpen_inter_preimage e.open_source hP
      have h2 : T = V ∩ (e.source ∩ e ⁻¹' P) := by
        ext z
        exact ⟨fun hz => ⟨hz.1, hsubV hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
      rw [h2]
      exact hV.inter h1
    have hTne : T.Nonempty := by
      obtain ⟨v, hv⟩ := hne
      have himg := e.isOpen_image_of_subset_source hV hsubV
      set p := e v with hp
      let γ : ℝ → (Set.Ici (0 : ℝ) × VFC.Rn m) × GA.E L (I \ I) := fun s =>
        ((⟨p.1.1.val + |s|, add_nonneg p.1.1.2 (abs_nonneg s)⟩, p.1.2), p.2)
      have hγ : Continuous γ :=
        ((((continuous_const.add continuous_abs).subtype_mk _).prod_mk
          continuous_const).prod_mk continuous_const)
      have h0 : γ 0 = p := by
        refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
        show p.1.1.val + |(0 : ℝ)| = p.1.1.val
        rw [abs_zero, add_zero]
      have hnb : γ ⁻¹' (e '' V) ∈ 𝓝 (0 : ℝ) := by
        refine (himg.preimage hγ).mem_nhds ?_
        show γ 0 ∈ e '' V
        rw [h0]
        exact ⟨v, hv, rfl⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnb
      have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
        linarith
      obtain ⟨z, hz, hez⟩ := hball hmem
      refine ⟨z, hz, ?_⟩
      show 0 < (e z).1.1.val
      rw [hez]
      show 0 < p.1.1.val + |ε / 2|
      have : 0 < |ε / 2| := abs_pos.2 (by positivity)
      exact add_pos_of_nonneg_of_pos p.1.1.2 this
    have hTs : T ⊆ e.source := fun z hz => hsubV hz.1
    have hec : Continuous fun t : T => e t.1 :=
      e.continuousOn.comp_continuous continuous_subtype_val fun t => hTs t.2
    let G : T → ℝ × VFC.Rn m := fun t => ((e t.1).1.1.val, (e t.1).1.2)
    have hG : Continuous G :=
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp hec))).prod_mk
        (continuous_snd.comp (continuous_fst.comp hec))
    have hGo : IsOpenEmbedding G := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap hG ?_ ?_
      · intro a b hab
        apply Subtype.ext
        refine e.injOn (hTs a.2) (hTs b.2) (Prod.ext (Prod.ext (Subtype.ext ?_) ?_)
          (Subsingleton.elim _ _))
        · have h1 := congrArg Prod.fst hab
          exact h1
        · have h2 := congrArg Prod.snd hab
          exact h2
      · intro O hO
        have hW : IsOpen (Subtype.val '' O) := hT.isOpenMap_subtype_val O hO
        have hWs : Subtype.val '' O ⊆ e.source := by
          rintro _ ⟨t, _, rfl⟩
          exact hTs t.2
        have himg := e.isOpen_image_of_subset_source hW hWs
        let H : Set (ℝ × VFC.Rn m) := {p | 0 < p.1}
        have hH : IsOpen H := isOpen_lt continuous_const continuous_fst
        let J : H → (Set.Ici (0 : ℝ) × VFC.Rn m) × GA.E L (I \ I) := fun p =>
          ((⟨p.1.1, Set.mem_Ici.2 (le_of_lt (show (0 : ℝ) < p.1.1 from p.2))⟩, p.1.2), 0)
        have hJ : Continuous J :=
          (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
            (continuous_snd.comp continuous_subtype_val)).prod_mk continuous_const
        have : G '' O = Subtype.val '' (J ⁻¹' (e '' (Subtype.val '' O))) := by
          ext p
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hpos : 0 < (e t.1).1.1.val := t.2.2
            exact ⟨⟨G t, hpos⟩, ⟨t.1, ⟨t, ht, rfl⟩,
              Prod.ext (Prod.ext (Subtype.ext rfl) rfl) (Subsingleton.elim _ _)⟩, rfl⟩
          · rintro ⟨q, ⟨_, ⟨t, ht, rfl⟩, hq⟩, rfl⟩
            refine ⟨t, ht, ?_⟩
            have h1 := congrArg (fun r => (r.1.1.val, r.1.2)) hq
            exact h1
        rw [this]
        exact hH.isOpenMap_subtype_val _ (himg.preimage hJ)
    have hrank : Module.finrank ℝ (ℝ × VFC.Rn m) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, add_comm]
    let Φ := (ContinuousLinearEquiv.ofFinrankEq hrank).toHomeomorph
    refine ⟨T, hT, hTne, Set.inter_subset_left, ⟨fun t => Φ (G t), Φ.continuous.comp hG⟩, ?_⟩
    exact Φ.isOpenEmbedding.comp hGo

/-- The atlas and its reference have the same virtual dimension. -/
theorem reference_dim {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {ι μ : Type} [DecidableEq ι]
    [DecidableEq μ] {d d' : ℤ} (A : GA.Atlas X ι d) (pA : GA.Atlas Z μ d') (f : ι → μ)
    (h : ∀ I : Finset ι, A.charts.space I ≃ₜ pA.charts.space (I.image f)) (r : X → Z → Prop)
    (hr : IsRestriction A.toPre pA.toPre f r h) (x : X) : d = d' := by
  obtain ⟨I, y, hy, _⟩ := A.covering x
  have hA := (A.lifts I I (Finset.Subset.refl I) y y ((A.compatible.1 I y y).2 rfl) hy).2.1
  have hy' : h I y ∈ pA.charts.reg (I.image f) := (hr.2.2.2.2.2.1 I y).1 hy
  have hB := (pA.lifts (I.image f) (I.image f) (Finset.Subset.refl _) (h I y) (h I y)
    ((pA.compatible.1 _ _ _).2 rfl) hy').2.1
  obtain ⟨n, hn, S, hS, hyS, hAc⟩ := exists_open_chart A.charts d I y hA
  obtain ⟨n', hn', S', hS', hyS', hBc⟩ :=
    exists_open_chart pA.charts d' (I.image f) (h I y) hB
  obtain ⟨T, hT, hTne, hTsub, g, hg⟩ := hAc (S ∩ h I ⁻¹' S')
    (hS.inter (hS'.preimage (h I).continuous)) ⟨y, hyS, hyS'⟩ Set.inter_subset_left
  obtain ⟨T', hT', hT'ne, hT'sub, g', hg'⟩ := hBc (h I '' T) ((h I).isOpenMap _ hT)
    (hTne.image _) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hTsub ht).2)
  haveI : Nonempty T' := hT'ne.to_subtype
  have hk : ∀ w : T', (h I).symm w.1 ∈ T := by
    intro w
    obtain ⟨t, ht, htw⟩ := hT'sub w.2
    rw [← htw, Homeomorph.symm_apply_apply]
    exact ht
  let k : C(T', T) := ⟨fun w => ⟨(h I).symm w.1, hk w⟩,
    ((h I).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hko : IsOpenEmbedding k := by
    refine (IsOpenEmbedding.of_comp_iff k (hT.isOpenEmbedding_subtypeVal)).1 ?_
    exact (h I).symm.isOpenEmbedding.comp hT'.isOpenEmbedding_subtypeVal
  have e : n' = n := eq_of_openEmbeddings g' hg' (g.comp k) (hg.comp hko)
  have hdim : GA.dimE pA.lab (I.image f) = GA.dimE A.lab I := by
    unfold GA.dimE
    rw [Finset.sum_image hr.1.injOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    let rk : IndexLabel → ℕ := fun l => by
      letI := l.normed
      letI := l.normedSpace
      exact Module.finrank ℝ l.E
    exact congrArg rk (hr.2.1 a)
  rw [hdim] at hn'
  omega

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

end
