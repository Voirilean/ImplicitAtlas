import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismOnePoint
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismAlternating

/-! Pardon A.4.1: any two refinement maps of open covers induce the same map on Čech
cohomology.  The homotopy formula for the general prism operator follows from the one-point
formula by a telescoping sum over the indices occurring in the tuple. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement.RefinementIndependence

open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismAlternating

variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem res_res' (F : OpenModule R X) {U₁ U₂ U₃ : Opens X} (h : U₂ ≤ U₁) (k : U₃ ≤ U₂)
    (x : F.obj U₁) :
    (F.res U₂ U₃ k).hom ((F.res U₁ U₂ h).hom x) = (F.res U₁ U₃ (k.trans h)).hom x :=
  F.res_res_apply h k x

private theorem res_congr' (F : OpenModule R X) {V : OpenCechCover X} {n : ℕ}
    (z : CechCochains F V n) {u u' : Fin (n + 1) → V.ι} (h : u = u') {U : Opens X}
    (h₁ : U ≤ cechPatch V u) (h₂ : U ≤ cechPatch V u') :
    (F.res _ U h₁).hom (z u) = (F.res _ U h₂).hom (z u') := by
  subst h; rfl

/-- The value of a pulled-back cochain on `t` only depends on the values of the refinement map
on the entries of `t`. -/
private theorem cechMap_congr (F : OpenModule R X) {V W : OpenCechCover X}
    (e e' : CoverRefinement V W) {n : ℕ} (z : CechCochains F V n) (t : Fin (n + 1) → W.ι)
    (h : ∀ k, e.toFun (t k) = e'.toFun (t k)) :
    cechMap (𝟙 F.diagram) e n z t = cechMap (𝟙 F.diagram) e' n z t := by
  have h1 : ∀ e : CoverRefinement V W, cechMap (𝟙 F.diagram) e n z t =
      (F.res (cechPatch V (e.toFun ∘ t)) (cechPatch W t) (cechPatch_refine e t)).hom
        (z (e.toFun ∘ t)) := fun _ => rfl
  rw [h1, h1]
  exact res_congr' F z (funext h) _ _

/-- The refinement map equal to `g` on `A` and to `f` elsewhere. -/
private def switched {V W : OpenCechCover X} (f g : CoverRefinement V W) (A : Finset W.ι) :
    CoverRefinement V W where
  toFun β := if β ∈ A then g.toFun β else f.toFun β
  le β := by
    dsimp only
    split_ifs
    · exact g.le β
    · exact f.le β

private theorem switched_mem {V W : OpenCechCover X} (f g : CoverRefinement V W)
    {A : Finset W.ι} {x : W.ι} (h : x ∈ A) : (switched f g A).toFun x = g.toFun x :=
  if_pos h

private theorem switched_not_mem {V W : OpenCechCover X} (f g : CoverRefinement V W)
    {A : Finset W.ι} {x : W.ι} (h : x ∉ A) : (switched f g A).toFun x = f.toFun x :=
  if_neg h

private theorem stepF_lt {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W)
    {β x : W.ι} (h : x < β) : (stepF f g β).toFun x = g.toFun x := by
  rcases stepF_mem f g β x with e | e
  · by_cases hne : f.toFun x = g.toFun x
    · rw [e, hne]
    · have e' : (stepF f g β).toFun x = g.toFun x := if_pos ⟨hne, h⟩
      exact e'
  · exact e

private theorem stepF_ge {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W)
    {β x : W.ι} (h : ¬ x < β) : (stepF f g β).toFun x = f.toFun x :=
  if_neg fun h' => h h'.2

private theorem telescope {ι M : Type*} [LinearOrder ι] [AddCommGroup M] (Ψ : Finset ι → M)
    (T : Finset ι) :
    ∑ β ∈ T, (Ψ (T.filter (fun x => x ≤ β)) - Ψ (T.filter (fun x => x < β))) = Ψ T - Ψ ∅ := by
  induction T using Finset.induction_on_max with
  | h0 => simp
  | step a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have h1 : (insert a s).filter (fun x => x ≤ a) = insert a s := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hlt x hx).le
    have h2 : (insert a s).filter (fun x => x < a) = s := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hx
      · exact fun hx => ⟨Or.inr hx, hlt x hx⟩
    have h3 : ∑ β ∈ s, (Ψ ((insert a s).filter (fun x => x ≤ β)) -
          Ψ ((insert a s).filter (fun x => x < β))) =
        ∑ β ∈ s, (Ψ (s.filter (fun x => x ≤ β)) - Ψ (s.filter (fun x => x < β))) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have e1 : (insert a s).filter (fun x => x ≤ β) = s.filter (fun x => x ≤ β) := by
        rw [Finset.filter_insert, if_neg (not_le.mpr (hlt β hβ))]
      have e2 : (insert a s).filter (fun x => x < β) = s.filter (fun x => x < β) := by
        rw [Finset.filter_insert, if_neg (not_lt.mpr (hlt β hβ).le)]
      rw [e1, e2]
    rw [Finset.sum_insert has, h1, h2, h3, ih]
    abel

/-- A sum over the positions of a tuple is a sum over any set containing its entries. -/
private theorem sum_positions {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {n : ℕ}
    (s : Fin n → ι) (T : Finset ι) (hs : ∀ k, s k ∈ T) (φ : ι → M)
    (h0 : ∀ β, (∀ k, s k ≠ β) → φ β = 0) (h1 : ¬ Function.Injective s → ∀ β, φ β = 0) :
    ∑ k, φ (s k) = ∑ β ∈ T, φ β := by
  by_cases hi : Function.Injective s
  · rw [← Finset.sum_image (s := Finset.univ) (g := s) (f := φ) (fun a _ b _ hab => hi hab)]
    refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact hs k
    · exact h0 x fun k hk => hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
  · rw [Finset.sum_eq_zero fun k _ => h1 hi _, Finset.sum_eq_zero fun β _ => h1 hi β]

/-- The homotopy formula for the general prism operator. -/
theorem prismGeneral_d (F : OpenModule R X) {V W : OpenCechCover X} [LinearOrder W.ι]
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1))
    (hz : z ∈ cechCocycles F V (p + 1)) :
    cechD F W p (prismGeneral F f g p z) =
      cechMap (𝟙 F.diagram) g (p + 1) z - cechMap (𝟙 F.diagram) f (p + 1) z := by
  funext t
  rw [Pi.sub_apply]
  set h : W.ι → CechCochains F W p :=
    fun β => prismOnePoint F (stepF f g β) (stepG f g β) β p z with hh
  have hB : ∀ β, h β ∈ cechAlt F W p ∧
      (∀ s : Fin (p + 1) → W.ι, (∀ j, s j ≠ β) → h β s = 0) ∧
      cechD F W p (h β) = cechMap (𝟙 F.diagram) (stepG f g β) (p + 1) z
        - cechMap (𝟙 F.diagram) (stepF f g β) (p + 1) z := fun β => by
    obtain ⟨h1, h2, h3⟩ := onePoint_prism F (stepF f g β) (stepG f g β) β
      (fun γ hγ => (stepG_toFun_off f g β γ hγ).symm) p z hz.1
    exact ⟨h1, h2, h3 hz⟩
  set T : Finset W.ι := Finset.univ.image t with hT
  have htT : ∀ k, t k ∈ T := fun k => Finset.mem_image_of_mem t (Finset.mem_univ k)
  set H : CechCochains F W p := ∑ β ∈ T, if f.toFun β ≠ g.toFun β then h β else 0 with hH
  have hface : ∀ i : Fin (p + 2),
      prismGeneral F f g p z (t ∘ i.succAbove) = H (t ∘ i.succAbove) := by
    intro i
    have e1 : H (t ∘ i.succAbove) =
        ∑ β ∈ T, if f.toFun β ≠ g.toFun β then h β (t ∘ i.succAbove) else 0 := by
      rw [hH, Finset.sum_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs <;> rfl
    rw [prismGeneral_apply, e1]
    refine sum_positions (t ∘ i.succAbove) T (fun k => htT _)
      (fun β => if f.toFun β ≠ g.toFun β then h β (t ∘ i.succAbove) else 0) ?_ ?_
    · intro β hβ
      dsimp only
      rw [(hB β).2.1 _ hβ, ite_self]
    · intro hni β
      dsimp only
      rw [(hB β).1.1 _ hni, ite_self]
  have hD : cechD F W p (prismGeneral F f g p z) t = cechD F W p H t := by
    have hL : ∀ c : CechCochains F W p, cechD F W p c t =
        ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          (F.res (cechPatch W (t ∘ i.succAbove)) (cechPatch W t)
            (cechPatch_le_comp W t i.succAbove)).hom (c (t ∘ i.succAbove)) := fun _ => rfl
    rw [hL, hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hface i]
  set Ψ : Finset W.ι → F.obj (cechPatch W t) :=
    fun A => cechMap (𝟙 F.diagram) (switched f g A) (p + 1) z t with hΨ
  have hterm : ∀ β ∈ T, cechD F W p (if f.toFun β ≠ g.toFun β then h β else 0) t =
      Ψ (T.filter (fun x => x ≤ β)) - Ψ (T.filter (fun x => x < β)) := by
    intro β _
    have hF : cechMap (𝟙 F.diagram) (stepF f g β) (p + 1) z t =
        Ψ (T.filter (fun x => x < β)) := by
      refine cechMap_congr F (stepF f g β) (switched f g (T.filter (fun x => x < β))) z t
        fun k => ?_
      by_cases hlt : t k < β
      · rw [stepF_lt f g hlt, switched_mem f g (Finset.mem_filter.mpr ⟨htT k, hlt⟩)]
      · rw [stepF_ge f g hlt,
          switched_not_mem f g (x := t k) (A := T.filter (fun x => x < β))
            (fun h' => hlt (Finset.mem_filter.mp h').2)]
    have hG : cechMap (𝟙 F.diagram) (stepG f g β) (p + 1) z t =
        Ψ (T.filter (fun x => x ≤ β)) := by
      refine cechMap_congr F (stepG f g β) (switched f g (T.filter (fun x => x ≤ β))) z t
        fun k => ?_
      rcases lt_trichotomy (t k) β with hlt | heq | hgt
      · rw [stepG_toFun_off f g β (t k) hlt.ne, stepF_lt f g hlt,
          switched_mem f g (Finset.mem_filter.mpr ⟨htT k, hlt.le⟩)]
      · rw [switched_mem f g (Finset.mem_filter.mpr ⟨htT k, heq.le⟩), heq]
        exact stepG_toFun_self f g β
      · rw [stepG_toFun_off f g β (t k) hgt.ne', stepF_ge f g hgt.le.not_lt,
          switched_not_mem f g (x := t k) (A := T.filter (fun x => x ≤ β))
            (fun h' => absurd (Finset.mem_filter.mp h').2 (not_le.mpr hgt))]
    by_cases hc : f.toFun β ≠ g.toFun β
    · rw [if_pos hc, (hB β).2.2, Pi.sub_apply, hF, hG]
    · rw [if_neg hc, map_zero, Pi.zero_apply, ← hF, ← hG, eq_comm, sub_eq_zero]
      refine cechMap_congr F (stepG f g β) (stepF f g β) z t fun k => ?_
      by_cases hk : t k = β
      · rw [hk, stepG_toFun_self, stepF_ge f g (lt_irrefl β)]
        exact (not_not.mp hc).symm
      · exact stepG_toFun_off f g β (t k) hk
  have hsum : cechD F W p H t =
      ∑ β ∈ T, cechD F W p (if f.toFun β ≠ g.toFun β then h β else 0) t := by
    rw [hH, map_sum, Finset.sum_apply]
  have hg : Ψ T = cechMap (𝟙 F.diagram) g (p + 1) z t :=
    cechMap_congr F (switched f g T) g z t fun k => switched_mem f g (htT k)
  have hf : Ψ ∅ = cechMap (𝟙 F.diagram) f (p + 1) z t :=
    cechMap_congr F (switched f g ∅) f z t fun k =>
      switched_not_mem f g (Finset.not_mem_empty _)
  rw [hD, hsum, Finset.sum_congr rfl hterm, telescope Ψ T, hg, hf]

/-- Two refinement maps induce cohomologous pull-backs of alternating cocycles in positive
degree. -/
theorem refinement_independence_aux (F : OpenModule R X) {V W : OpenCechCover X}
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1))
    (hz : z ∈ cechCocycles F V (p + 1)) :
    ∃ c ∈ cechAlt F W p, cechD F W p c =
      cechMap (𝟙 F.diagram) f (p + 1) z - cechMap (𝟙 F.diagram) g (p + 1) z := by
  letI : LinearOrder W.ι := linearOrderOfSTO (WellOrderingRel : W.ι → W.ι → Prop)
  refine ⟨-prismGeneral F f g p z, neg_mem (prismGeneral_alt F f g p z hz.1), ?_⟩
  rw [map_neg, prismGeneral_d F f g p z hz, neg_sub]

/-- Remark A.4.1: the maps on Čech cohomology do not depend on the refinement map. -/
theorem refinement_independence (F : OpenModule R X) : RefinementIndependenceStatement F := by
  intro V W f g p z hz
  cases p with
  | succ p =>
    obtain ⟨c, hc, hd⟩ := refinement_independence_aux F f g p z hz
    exact Submodule.mem_map.mpr ⟨c, hc, hd⟩
  | zero =>
    refine (Submodule.mem_bot R).mpr ?_
    funext t
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    set u : Fin 2 → V.ι := ![f.toFun (t 0), g.toFun (t 0)] with hu
    have hle : cechPatch W t ≤ cechPatch V u := by
      intro x hx i
      fin_cases i
      · exact f.le (t 0) (hx 0)
      · exact g.le (t 0) (hx 0)
    have h0 : cechD F V 0 z u = 0 := by
      rw [show cechD F V 0 z = 0 from LinearMap.mem_ker.mp hz.2]; rfl
    have h0' : (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
        (F.res (cechPatch V (u ∘ i.succAbove)) (cechPatch V u)
          (cechPatch_le_comp V u i.succAbove)).hom (z (u ∘ i.succAbove))) = 0 := h0
    have h1 := congrArg (F.res (cechPatch V u) (cechPatch W t) hle).hom h0'
    rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, res_res', res_res', map_zero] at h1
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h1
    have eg : u ∘ (0 : Fin 2).succAbove = g.toFun ∘ t := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rfl
    have ef : u ∘ (1 : Fin 2).succAbove = f.toFun ∘ t := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rfl
    have hg : cechMap (𝟙 F.diagram) g 0 z t =
        (F.res (cechPatch V (g.toFun ∘ t)) (cechPatch W t) (cechPatch_refine g t)).hom
          (z (g.toFun ∘ t)) := rfl
    have hf : cechMap (𝟙 F.diagram) f 0 z t =
        (F.res (cechPatch V (f.toFun ∘ t)) (cechPatch W t) (cechPatch_refine f t)).hom
          (z (f.toFun ∘ t)) := rfl
    rw [hf, hg, ← res_congr' F z eg (hle.trans (cechPatch_le_comp V u _)),
      ← res_congr' F z ef (hle.trans (cechPatch_le_comp V u _))]
    exact (add_neg_eq_zero.mp h1).symm

end ImplicitAtlas.Full.HA.FiniteFiberRefinement.RefinementIndependence
