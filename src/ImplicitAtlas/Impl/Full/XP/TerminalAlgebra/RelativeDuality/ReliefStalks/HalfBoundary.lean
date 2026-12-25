import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Relative
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof

/-!
# Local homology at a boundary point of the half-space, in all degrees

The half-space `H = {y : ℝ^n | 0 ≤ y 0}` and the punctured half-space
`H ∖ {x}` (for a boundary point `x` with `x 0 = 0`) are both star-shaped about
the interior point `e₀ = (1, 0, …, 0)`.  Chain-level acyclicity therefore gives
the vanishing of `H_k(H, H ∖ {x}; R)` for all `k`, via the chain-level relative
vanishing lemma of the local-models development and the transfer from chains on
the subtype to chains supported in `H`.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Full.XP.ReliefStalks

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.XP.LocalModels

variable {R : Type} [CommRing R]

/-! ## Transfer of supported chains along an injective map -/

lemma push_eq_mapDomain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : ℕ)
    (f : C(X,Y)) (c : singularChain R X q) :
    push R q f c = Finsupp.mapDomain (fun σ : C(Pt q, X) => f.comp σ)
      (c : C(Pt q, X) →₀ R) := by
  refine chain_induction R q
    (P := fun c => push R q f c = Finsupp.mapDomain (fun σ : C(Pt q, X) => f.comp σ)
      (c : C(Pt q, X) →₀ R)) ?_ ?_ ?_ c
  · simp only [map_zero]
    exact (Finsupp.mapDomain_zero (f := fun σ : C(Pt q, X) => f.comp σ)).symm
  · intro x y hx hy
    simp only [map_add, hx, hy]
    exact (Finsupp.mapDomain_add (f := fun σ : C(Pt q, X) => f.comp σ)
      (v₁ := (x : C(Pt q, X) →₀ R)) (v₂ := (y : C(Pt q, X) →₀ R))).symm
  · intro σ a
    rw [push_single]
    exact (Finsupp.mapDomain_single (f := fun σ : C(Pt q, X) => f.comp σ)
      (a := σ) (b := a)).symm

lemma push_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : ℕ)
    {f : C(X,Y)} (hf : Function.Injective f) : Function.Injective (push R q f) := by
  intro c c' h
  have hg : Function.Injective (fun σ : C(Pt q, X) => f.comp σ) := by
    intro σ τ hστ
    ext u
    exact hf (congrArg (fun g : C(Pt q, Y) => g u) hστ)
  have h1 : Finsupp.mapDomain (fun σ : C(Pt q, X) => f.comp σ) (c : C(Pt q, X) →₀ R) =
      Finsupp.mapDomain (fun σ : C(Pt q, X) => f.comp σ) (c' : C(Pt q, X) →₀ R) := by
    rw [← push_eq_mapDomain, ← push_eq_mapDomain]
    exact h
  exact Finsupp.mapDomain_injective hg h1

lemma push_mem_supp_image {X : Type} [TopologicalSpace X] (H : Set X) (Z : Set ↥H) (q : ℕ)
    (c : singularChain R ↥H q) (hc : c ∈ supp R Z q) :
    push R q (incl H) c ∈ supp R (Subtype.val '' Z) q := by
  have hle : supp R Z q ≤ (supp R (Subtype.val '' Z) q).comap (push R q (incl H)) := by
    refine supp_le_of_single R _ (fun σ hσ => ?_)
    rw [Submodule.mem_comap, push_single]
    refine single_mem_supp R ?_ 1
    rintro y ⟨u, rfl⟩
    exact ⟨σ u, hσ ⟨u, rfl⟩, rfl⟩
  exact hle hc

/-! ## Relative homology vanishing from chain-level conditions -/

lemma subsingleton_singularPair_homology_zero {W : Type} [TopologicalSpace W] (Z : Set W)
    (h : ∀ c : singularChain R W 0,
      ∃ t : singularChain R W 1, ∃ a ∈ supp R Z 0, c = bd R 0 t + a) :
    Subsingleton ↥((singularPair R Z).homology 0) := by
  have hzero : ∀ x : ↥((singularPair R Z).homology 0), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((singularPair R Z).homologyπ 0)).mp
      (inferInstance : Epi ((singularPair R Z).homologyπ 0)) x
    rw [← hz]
    obtain ⟨c, hc⟩ := proj_surjective R Z 0 ((singularPair R Z).iCycles 0 z)
    obtain ⟨t, a, ha, hca⟩ := h c
    have h1 : ((singularPairProj R Z).f 0) (bd R 0 t) =
        ((singularPairProj R Z).f 0) c := by
      have h2 : ((singularPairProj R Z).f 0) a = 0 :=
        (proj_eq_zero R Z 0 a).mpr ha
      rw [hca, map_add, h2, add_zero]
    have hx' : (singularPair R Z).d 1 0 ((singularPairProj R Z).f 1 t) =
        (singularPair R Z).iCycles 0 z := by
      have hpd : (singularPair R Z).d 1 0 ((singularPairProj R Z).f 1 t) =
          ((singularPairProj R Z).f 0) (bd R 0 t) := proj_d R Z 0 t
      rw [hpd]
      exact h1.trans hc
    have hz0 : (singularPair R Z).homologyπ 0 z = 0 :=
      (homologyπ_eq_zero (singularPair R Z) 0 z).mpr
        ⟨(singularPairProj R Z).f 1 t, hx'⟩
    exact hz0
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

lemma subsingleton_singularPair_homology_succ {W : Type} [TopologicalSpace W] (Z : Set W)
    (k' : ℕ)
    (h : ∀ c : singularChain R W (k'+1), bd R k' c ∈ supp R Z k' →
      ∃ t : singularChain R W (k'+2), ∃ a ∈ supp R Z (k'+1),
        c = bd R (k'+1) t + a) :
    Subsingleton ↥((singularPair R Z).homology (k'+1)) := by
  have hzero : ∀ x : ↥((singularPair R Z).homology (k'+1)), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ :=
      (ModuleCat.epi_iff_surjective ((singularPair R Z).homologyπ (k'+1))).mp
        (inferInstance : Epi ((singularPair R Z).homologyπ (k'+1))) x
    rw [← hz]
    obtain ⟨c, hc⟩ := proj_surjective R Z (k'+1) ((singularPair R Z).iCycles (k'+1) z)
    have hdx : (singularPair R Z).d (k'+1) k' ((singularPair R Z).iCycles (k'+1) z) = 0 :=
      congrArg (fun g : (singularPair R Z).cycles (k'+1) ⟶ (singularPair R Z).X k' => g z)
        ((singularPair R Z).iCycles_d (k'+1) k')
    have hbd : bd R k' c ∈ supp R Z k' := by
      refine (proj_eq_zero R Z k' (bd R k' c)).mp ?_
      rw [show ((singularPairProj R Z).f k') (bd R k' c) =
          (singularPair R Z).d (k'+1) k' ((singularPairProj R Z).f (k'+1) c) from
        (proj_d R Z k' c).symm]
      rw [hc]
      exact hdx
    obtain ⟨t, a, ha, hca⟩ := h c hbd
    have h1 : ((singularPairProj R Z).f (k'+1)) (bd R (k'+1) t) =
        ((singularPairProj R Z).f (k'+1)) c := by
      have h2 : ((singularPairProj R Z).f (k'+1)) a = 0 :=
        (proj_eq_zero R Z (k'+1) a).mpr ha
      rw [hca, map_add, h2, add_zero]
    have hx' : (singularPair R Z).d (k'+2) (k'+1) ((singularPairProj R Z).f (k'+2) t) =
        (singularPair R Z).iCycles (k'+1) z := by
      have hpd : (singularPair R Z).d (k'+2) (k'+1) ((singularPairProj R Z).f (k'+2) t) =
          ((singularPairProj R Z).f (k'+1)) (bd R (k'+1) t) :=
        proj_d R Z (k'+1) t
      rw [hpd]
      exact h1.trans hc
    have hz0 : (singularPair R Z).homologyπ (k'+1) z = 0 :=
      (homologyπ_eq_zero (singularPair R Z) (k'+1) z).mpr
        ⟨(singularPairProj R Z).f (k'+2) t, hx'⟩
    exact hz0
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-! ## The half-space and its punctured subset -/

def hsSet (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y 0}

lemma mem_hsSet {n : ℕ} [NeZero n] {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ hsSet n ↔ 0 ≤ y 0 := Iff.rfl

def hsBase (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single (0 : Fin n) (1 : ℝ))

lemma hsBase_coord (n : ℕ) [NeZero n] : (hsBase n) 0 = 1 := by
  simp [hsBase]

lemma hsBase_mem (n : ℕ) [NeZero n] : hsBase n ∈ hsSet n := by
  rw [mem_hsSet, hsBase_coord]
  norm_num

lemma convex_hsSet (n : ℕ) [NeZero n] : Convex ℝ (hsSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_hsSet] at hx hy ⊢
  have hcoord : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  rw [hcoord]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma starConvex_hsSet (n : ℕ) [NeZero n] : StarConvex ℝ (hsBase n) (hsSet n) :=
  (convex_hsSet n).starConvex (hsBase_mem n)

lemma starConvex_punctured (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (hx0 : x 0 = 0) : StarConvex ℝ (hsBase n) (hsSet n \ {x}) := by
  intro y hy
  obtain ⟨hyH, hyx⟩ := hy
  intro a b ha hb hab
  constructor
  · rw [mem_hsSet] at hyH ⊢
    have hcoord : (a • hsBase n + b • y) 0 = a * (hsBase n) 0 + b * y 0 := by simp
    rw [hcoord, hsBase_coord]
    nlinarith
  · intro hxe
    have hxe' : a • hsBase n + b • y = x := Set.mem_singleton_iff.mp hxe
    have h0 : (a • hsBase n + b • y) 0 = 0 := by rw [hxe', hx0]
    have hcoord : (a • hsBase n + b • y) 0 = a * (hsBase n) 0 + b * y 0 := by simp
    rw [hcoord, hsBase_coord] at h0
    have hy0 : (0 : ℝ) ≤ y 0 := by rwa [mem_hsSet] at hyH
    have ha0 : a = 0 := by nlinarith
    have hb1 : b = 1 := by linarith
    have hyx' : y = x := by
      have e : a • hsBase n + b • y = y := by rw [ha0, hb1]; simp
      exact e.symm.trans hxe'
    exact hyx (by rw [hyx']; simp)

/-! ## Ambient chain-level relative vanishing -/

lemma halfspace_rel_acyclic (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (hx0 : x 0 = 0) :
    (∀ c ∈ InSet R (hsSet n) 0, ∃ t ∈ InSet R (hsSet n) 1,
      ∃ a ∈ InSet R (hsSet n \ {x}) 0, c = bd R 0 t + a) ∧
    (∀ k' : ℕ, ∀ c : singularChain R (EuclideanSpace ℝ (Fin n)) (k'+1),
      c ∈ InSet R (hsSet n) (k'+1) →
      bd R k' c ∈ InSet R (hsSet n \ {x}) k' →
      ∃ t ∈ InSet R (hsSet n) (k'+2), ∃ a ∈ InSet R (hsSet n \ {x}) (k'+1),
        c = bd R (k'+1) t + a) := by
  have hne : (hsSet n \ {x}).Nonempty := by
    refine ⟨hsBase n, hsBase_mem n, ?_⟩
    intro hmem
    have : (hsBase n) 0 = x 0 := by rw [hmem]
    rw [hsBase_coord, hx0] at this
    exact one_ne_zero this
  refine rel_boundary_of_acyclic R (hsSet n) (hsSet n \ {x}) (hsBase n)
    (starConvex_hsSet n) hne Set.diff_subset ?_ ?_
  · intro u hu hu0
    exact acyclic_red R (starConvex_punctured n x hx0) 0 u hu hu0
  · intro m _ u hu hred
    exact acyclic_red R (starConvex_punctured n x hx0) m u hu hred

/-! ## Comparison of `InSet` and `supp` -/

lemma InSet_to_supp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} {q : ℕ} {c : singularChain R E q} (h : c ∈ InSet R Y q) : c ∈ supp R Y q := by
  rw [mem_InSet] at h
  unfold supp
  rw [Finsupp.mem_supported]
  exact h

lemma supp_to_InSet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} {q : ℕ} {c : singularChain R E q} (h : c ∈ supp R Y q) : c ∈ InSet R Y q := by
  rw [mem_InSet]
  unfold supp at h
  rw [Finsupp.mem_supported] at h
  exact h

lemma supp_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}
    (h : A ⊆ B) (q : ℕ) : supp R A q ≤ supp R B q :=
  Finsupp.supported_mono (M := R) (R := R) (fun _ hσ => hσ.trans h)

/-! ## Vanishing of local homology at a boundary point of the half-space -/

lemma halfspace_boundary_vanish_all (n : ℕ) [NeZero n] (x : EuclideanHalfSpace n)
    (hx : x.1 0 = 0) : ∀ k : ℕ, Subsingleton ↥(pointH R x k) := by
  intro k
  have hamb := halfspace_rel_acyclic (R := R) n x.1 hx
  have hZ : Subtype.val '' ({(x : EuclideanHalfSpace n)}ᶜ : Set (EuclideanHalfSpace n)) =
      hsSet n \ {x.1} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_hsSet.mpr z.2, ?_⟩
      intro hzy
      exact hz (Subtype.ext hzy)
    · rintro ⟨hy, hyx⟩
      exact ⟨⟨y, mem_hsSet.mp hy⟩, fun h => hyx (congrArg Subtype.val h), rfl⟩
  have hpre_eq : (Subtype.val ⁻¹' (hsSet n \ {x.1}) : Set (EuclideanHalfSpace n)) =
      {(x : EuclideanHalfSpace n)}ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_diff, Set.mem_singleton_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨-, hyx⟩ hyx'
      exact hyx (congrArg Subtype.val hyx')
    · intro hyx
      exact ⟨y.2, fun h => hyx (Subtype.ext h)⟩
  cases k with
  | zero =>
    apply subsingleton_singularPair_homology_zero (R := R) ({(x : EuclideanHalfSpace n)}ᶜ)
    intro c
    have hcH_mem : push R 0 (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n)) c ∈
        InSet R (hsSet n) 0 :=
      supp_to_InSet (push_mem_supp R (hsSet n) 0 c)
    obtain ⟨t', ht', a', ha', heq⟩ := hamb.1 _ hcH_mem
    have ht'_s : t' ∈ supp R (hsSet n) 1 := InSet_to_supp ht'
    have ha'_s : a' ∈ supp R (hsSet n \ {x.1}) 0 := InSet_to_supp ha'
    have ha'_H : a' ∈ supp R (hsSet n) 0 :=
      supp_mono Set.diff_subset 0 ha'_s
    obtain ⟨t, ht⟩ := supp_le_range R (hsSet n) 1 ht'_s
    obtain ⟨a, ha⟩ := supp_le_range R (hsSet n) 0 ha'_H
    refine ⟨t, a, ?_, ?_⟩
    · have hpre : a ∈ supp R (Subtype.val ⁻¹' (hsSet n \ {x.1})) 0 :=
        supp_reflect R (hsSet n) (hsSet n \ {x.1}) 0 a (by rw [ha]; exact ha'_s)
      rw [show ({(x : EuclideanHalfSpace n)}ᶜ : Set (EuclideanHalfSpace n)) =
        Subtype.val ⁻¹' (hsSet n \ {x.1}) from hpre_eq.symm]
      exact hpre
    · apply push_injective 0 (f := ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n))
        (fun a b h => Subtype.ext h)
      set fH : C(↥(hsSet n), EuclideanSpace ℝ (Fin n)) :=
        ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n)
      have hstep1 : push R 0 fH (bd R 0 t) = bd R 0 t' :=
        (push_bd R 0 fH t).symm.trans (congrArg (bd R 0) ht)
      have hstep2 : push R 0 fH (bd R 0 t + a) = bd R 0 t' + a' := by
        rw [map_add]
        exact congrArg₂ (fun x y => x + y) hstep1 ha
      exact heq.trans hstep2.symm
  | succ k' =>
    apply subsingleton_singularPair_homology_succ (R := R) ({(x : EuclideanHalfSpace n)}ᶜ) k'
    intro c hbc
    have hcH_mem : push R (k'+1) (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n)) c ∈
        InSet R (hsSet n) (k'+1) :=
      supp_to_InSet (push_mem_supp R (hsSet n) (k'+1) c)
    have hbdH : bd R k' (push R (k'+1) (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n)) c) ∈
        InSet R (hsSet n \ {x.1}) k' := by
      rw [push_bd]
      have h := push_mem_supp_image (R := R) (hsSet n) ({(x : EuclideanHalfSpace n)}ᶜ) k'
        (bd R k' c) hbc
      have hsub : Subtype.val '' ({(x : EuclideanHalfSpace n)}ᶜ : Set (EuclideanHalfSpace n)) ⊆
          hsSet n \ {x.1} := by rw [hZ]
      exact supp_to_InSet (supp_mono hsub k' h)
    obtain ⟨t', ht', a', ha', heq⟩ := hamb.2 k' _ hcH_mem hbdH
    have ht'_s : t' ∈ supp R (hsSet n) (k'+2) := InSet_to_supp ht'
    have ha'_s : a' ∈ supp R (hsSet n \ {x.1}) (k'+1) :=
      InSet_to_supp ha'
    have ha'_H : a' ∈ supp R (hsSet n) (k'+1) :=
      supp_mono Set.diff_subset (k'+1) ha'_s
    obtain ⟨t, ht⟩ := supp_le_range R (hsSet n) (k'+2) ht'_s
    obtain ⟨a, ha⟩ := supp_le_range R (hsSet n) (k'+1) ha'_H
    refine ⟨t, a, ?_, ?_⟩
    · have hpre : a ∈ supp R (Subtype.val ⁻¹' (hsSet n \ {x.1})) (k'+1) :=
        supp_reflect R (hsSet n) (hsSet n \ {x.1}) (k'+1) a (by rw [ha]; exact ha'_s)
      rw [show ({(x : EuclideanHalfSpace n)}ᶜ : Set (EuclideanHalfSpace n)) =
        Subtype.val ⁻¹' (hsSet n \ {x.1}) from hpre_eq.symm]
      exact hpre
    · apply push_injective (k'+1) (f := ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n))
        (fun a b h => Subtype.ext h)
      set fH : C(↥(hsSet n), EuclideanSpace ℝ (Fin n)) :=
        ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (hsSet n)
      have hstep1 : push R (k'+1) fH (bd R (k'+1) t) = bd R (k'+1) t' :=
        (push_bd R (k'+1) fH t).symm.trans (congrArg (bd R (k'+1)) ht)
      have hstep2 : push R (k'+1) fH (bd R (k'+1) t + a) = bd R (k'+1) t' + a' := by
        rw [map_add]
        exact congrArg₂ (fun x y => x + y) hstep1 ha
      exact heq.trans hstep2.symm

end ImplicitAtlas.Full.XP.ReliefStalks
