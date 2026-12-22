import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

/-!
# Almost-everywhere quotient of the Sobolev sections and its Banach structure

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): (B.1.6), pp. 137–138, and B.4, p. 142
("the spaces `W^{k,2}(C̃, u^*TX)` are Banach spaces; their norms, defined with a finite atlas and a
cutoff, are well defined up to commensurability").

This module continues `NormalizedSobolev` (EL cards).  There `sobolevSections` is the set of
families of local expressions, `sobolevNorm` is the sum of the chart norms on the cores,
`SameSectionAE` is the almost-everywhere relation on **all** chart targets, `NormalizedClasses`
is the quotient and `SectionBanachExists` is the *specification* of a Banach structure on the
quotient.  Here that specification is analysed.

## Contents

1. Norms depend only on almost-everywhere classes (proved): `chartSobolevNorm_congr_ae`,
   `sobolevNorm_congr_ae`.
2. The operations on the quotient (defined, not assumed): `classZero`, `classAdd`, `classSMul`,
   `classNorm`, with the computation rules on `sectionClass` representatives
   (`classAdd_sectionClass`, ...), under the hypothesis `SobolevSectionsLinear`.
   `SectionBanachFacts` collects the five analytic statements (linearity, completeness, definiteness
   of the norm, triangle inequality, homogeneity) which are the content of Pardon's remark.
3. The identification theorems: *any* normed structure on the quotient which `RealizesSectionNorm`
   has exactly the operations of item 2 (`realizes_add_eq`, ...), so the structure is unique.
4. The assembly (proved): `sectionBanachExists_of_facts` builds the group, the module and the
   norm on the quotient from the five facts and proves completeness from
   `SobolevSectionsComplete`.
5. The right-hand side of the linearized operator, with **no node matching**: the quotient classes of
   `W^{k-1,p}(C̃, Ω^{0,1} ⊗ u^*TX)` times the finite dimensional quotient `E / E'`, with the sum norm
   (`FibreModelBanach`, `fibreModelBanach_spec`).
6. `SectionBanachAnalysis`: the parameterless transparent `Prop`, quantified over all raw surfaces
   `Surf`, finite atlases `A`, finite rank real fibres `ι`, all orders `k` and all `1 < p < ∞`;
   `sectionBanachAnalysis_spec` derives `SectionBanachExists` from it.

## Scope

*   `SectionBanachFacts` is **not** proved here.  Its five parts are analytic statements about
    weak derivatives and Jacobians of the smooth chart changes (see `notes/EL05SB.tex` for the
    quantifiers and the reduction to the literature).  No assumption is added to the environment and nothing is a structure field:
    they enter only as the hypothesis `SectionBanachAnalysis` of the final theorem.
*   Everything that does not need analysis is proved: the norm on classes is well defined, the
    operations descend to the quotient, and the Banach structure is assembled from the facts.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory
open scoped ENNReal

/-! ### 1. The norms depend only on almost-everywhere classes -/

/-- Iterated weak derivatives depend on the function only through its almost-everywhere class. -/
theorem chartWeakDerivWord_congr (U : Set PlaneCoord) (w : List PlaneCoord)
    {f f' : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] f') (g : PlaneCoord → ℝ) :
    chartWeakDerivWord U w f g ↔ chartWeakDerivWord U w f' g := by
  induction w generalizing g with
  | nil =>
    exact ⟨fun h => (hf.symm.trans h : f' =ᵐ[volume.restrict U] g),
      fun h => (hf.trans h : f =ᵐ[volume.restrict U] g)⟩
  | cons v w ih =>
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, (ih h).1 h1, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, (ih h).2 h1, h2⟩

theorem hasChartWeakJet_congr {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (G : ℕ × ℕ → PlaneCoord → ℝ) :
    HasChartWeakJet U k p f G ↔ HasChartWeakJet U k p f' G := by
  unfold HasChartWeakJet
  refine forall₂_congr fun ab _ => ?_
  unfold chartWeakDerivMulti
  exact and_congr (chartWeakDerivWord_congr U _ hf _) Iff.rfl

/-- The chart norm of a function depends only on its almost-everywhere class on `U`
(no uniqueness of weak derivatives is needed: the sets of jets coincide). -/
theorem chartSobolevNorm_congr_ae {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞}
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevNorm U k p f = chartSobolevNorm U k p g := by
  have hpow : chartSobolevNormPow U k p f = chartSobolevNormPow U k p g := by
    unfold chartSobolevNormPow
    refine iInf_congr fun G => ?_
    exact iInf_congr_Prop (hasChartWeakJet_congr h G) (fun _ => rfl)
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow]

section Classes

variable {Surf A ι : Type*}

theorem sameSectionAE_add (S : ChartSystem Surf A) {s s' t t' : SectionFamily A ι}
    (hs : SameSectionAE S s s') (ht : SameSectionAE S t t') :
    SameSectionAE S (s + t) (s' + t') :=
  fun a => (hs a).add (ht a)

theorem sameSectionAE_smul (S : ChartSystem Surf A) (c : ℝ) {s s' : SectionFamily A ι}
    (hs : SameSectionAE S s s') : SameSectionAE S (c • s) (c • s') :=
  fun a => (hs a).const_smul c

/-- The norm `sobolevNorm` (a sum of chart norms on the cores) is constant on almost-everywhere
classes of the local expressions on the full chart targets. -/
theorem sobolevNorm_congr_ae [Fintype A] [Fintype ι] (S : ChartSystem Surf A) {s t : SectionFamily A ι}
    (h : SameSectionAE S s t) (k : ℕ) (p : ℝ≥0∞) :
    sobolevNorm S k p s = sobolevNorm S k p t := by
  unfold sobolevNorm
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold chartSobolevNormVec
  refine Finset.sum_congr rfl fun i _ => chartSobolevNorm_congr_ae ?_
  have hsub : S.core a ⊆ (S.chart a).target :=
    subset_closure.trans (S.relCompact_core a).2
  exact (ae_restrict_of_ae_restrict_of_subset hsub (h a)).mono fun x hx => by simp [hx]

end Classes

/-! ### 2. The analytic facts and the concrete operations on the quotient -/

section Facts

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)

/-- **Statement** (to be proved).  The norm `sobolevNorm` on the Sobolev sections is definite on the
quotient: it vanishes exactly on the sections whose local expressions vanish almost everywhere on
*all chart targets* (not only on the cores).  The direction `←` is elementary
(`sobolevNorm_congr_ae`); the direction `→` uses the cover of the surface by cores and the
invariance of null sets under the smooth chart changes. -/
def SectionNormDefinite [Fintype A] : Prop :=
  ∀ s ∈ sobolevSections S T k p, sobolevNorm S k p s = 0 ↔ SameSectionAE S s 0

/-- **Statement** (to be proved).  The triangle inequality for `sobolevNorm` on sections: Minkowski
for each chart norm (the sum of two jets is a jet of the sum) and for the finite sums. -/
def SectionNormTriangle [Fintype A] : Prop :=
  ∀ s ∈ sobolevSections S T k p, ∀ t ∈ sobolevSections S T k p,
    sobolevNorm S k p (s + t) ≤ sobolevNorm S k p s + sobolevNorm S k p t

/-- **Statement** (to be proved).  Absolute homogeneity of `sobolevNorm` on sections. -/
def SectionNormHomogeneous [Fintype A] : Prop :=
  ∀ (c : ℝ), ∀ s ∈ sobolevSections S T k p, sobolevNorm S k p (c • s) = |c| * sobolevNorm S k p s

/-- The five analytic facts about the Sobolev sections of order `(k, p)` of one bundle which
together say that the almost-everywhere quotient is a Banach space: linearity of the set of
sections (`SobolevSectionsLinear`), completeness for the real exponent `p.toReal`
(`SobolevSectionsComplete`), definiteness, triangle inequality and homogeneity of the norm. -/
def SectionBanachFacts [Fintype A] : Prop :=
  SobolevSectionsLinear S T k p ∧ SobolevSectionsComplete S T k p.toReal ∧
    SectionNormDefinite S T k p ∧ SectionNormTriangle S T k p ∧ SectionNormHomogeneous S T k p

variable {S T k p}

/-- The Sobolev sections as a real submodule of the families of local expressions, once they are
known to be closed under the vector space operations. -/
def sectionSubmodule (hL : SobolevSectionsLinear S T k p) : Submodule ℝ (SectionFamily A ι) where
  carrier := sobolevSections S T k p
  add_mem' := fun {s t} hs ht => hL.2.1 s hs t ht
  zero_mem' := hL.1
  smul_mem' := fun c s hs => hL.2.2 c s hs

/-- The zero section, as a representative. -/
def sectionZero (hL : SobolevSectionsLinear S T k p) : ↥(sobolevSections S T k p) :=
  ⟨0, hL.1⟩

/-- The sum of two representatives. -/
def sectionAdd (hL : SobolevSectionsLinear S T k p) (s t : ↥(sobolevSections S T k p)) :
    ↥(sobolevSections S T k p) :=
  ⟨s.val + t.val, hL.2.1 s.val s.property t.val t.property⟩

/-- A real multiple of a representative. -/
def sectionSMul (hL : SobolevSectionsLinear S T k p) (c : ℝ) (s : ↥(sobolevSections S T k p)) :
    ↥(sobolevSections S T k p) :=
  ⟨c • s.val, hL.2.2 c s.val s.property⟩

/-- The zero of the quotient: the class of the zero section. -/
def classZero (hL : SobolevSectionsLinear S T k p) : NormalizedClasses S T k p :=
  sectionClass S T k p (sectionZero hL)

/-- The sum on the quotient, induced from the sum of representatives. -/
def classAdd (hL : SobolevSectionsLinear S T k p) :
    NormalizedClasses S T k p → NormalizedClasses S T k p → NormalizedClasses S T k p :=
  Quotient.map₂ (sectionAdd hL) fun _ _ hs _ _ ht => sameSectionAE_add S hs ht

/-- The real scalar multiplication on the quotient. -/
def classSMul (hL : SobolevSectionsLinear S T k p) (c : ℝ) :
    NormalizedClasses S T k p → NormalizedClasses S T k p :=
  Quotient.map (sectionSMul hL c) fun _ _ hs => sameSectionAE_smul S c hs

/-- The norm on the quotient: the value of `sobolevNorm` on any representative. -/
def classNorm [Fintype A] : NormalizedClasses S T k p → ℝ :=
  Quotient.lift (fun s => sobolevNorm S k p s.val) fun _ _ h => sobolevNorm_congr_ae S h k p

theorem classAdd_sectionClass (hL : SobolevSectionsLinear S T k p) (s t : ↥(sobolevSections S T k p)) :
    classAdd hL (sectionClass S T k p s) (sectionClass S T k p t) =
      sectionClass S T k p (sectionAdd hL s t) := rfl

theorem classSMul_sectionClass (hL : SobolevSectionsLinear S T k p) (c : ℝ)
    (s : ↥(sobolevSections S T k p)) :
    classSMul hL c (sectionClass S T k p s) = sectionClass S T k p (sectionSMul hL c s) := rfl

theorem classNorm_sectionClass [Fintype A] (s : ↥(sobolevSections S T k p)) :
    classNorm (sectionClass S T k p s) = sobolevNorm S k p s.val := rfl

/-- Every class has a representative. -/
theorem exists_sectionClass (a : NormalizedClasses S T k p) :
    ∃ s : ↥(sobolevSections S T k p), sectionClass S T k p s = a :=
  Quotient.inductionOn a fun s => ⟨s, rfl⟩

theorem sectionClass_congr {s t : ↥(sobolevSections S T k p)} (h : s.val = t.val) :
    sectionClass S T k p s = sectionClass S T k p t :=
  congrArg _ (Subtype.ext h)


/-! ### 3. The group, the module and the norm on the quotient -/

/-- The surjection from the submodule of Sobolev sections onto the quotient. -/
def sectionToClass (hL : SobolevSectionsLinear S T k p) :
    ↥(sectionSubmodule hL) → NormalizedClasses S T k p :=
  fun s => sectionClass S T k p (⟨s.1, s.2⟩ : ↥(sobolevSections S T k p))

theorem sectionToClass_surjective (hL : SobolevSectionsLinear S T k p) :
    Function.Surjective (sectionToClass hL) := fun a => by
  obtain ⟨s, rfl⟩ := exists_sectionClass a
  exact ⟨⟨s.1, s.2⟩, rfl⟩

/-- The additive group of the quotient, transported along the surjection from the submodule of
Sobolev sections. -/
def classAddCommGroup (hL : SobolevSectionsLinear S T k p) :
    AddCommGroup (NormalizedClasses S T k p) :=
  letI : Zero (NormalizedClasses S T k p) := ⟨classZero hL⟩
  letI : Add (NormalizedClasses S T k p) := ⟨classAdd hL⟩
  letI : Neg (NormalizedClasses S T k p) := ⟨classSMul hL (-1)⟩
  letI : Sub (NormalizedClasses S T k p) := ⟨fun a b => classAdd hL a (classSMul hL (-1) b)⟩
  letI : SMul ℕ (NormalizedClasses S T k p) := ⟨fun n a => classSMul hL (n : ℝ) a⟩
  letI : SMul ℤ (NormalizedClasses S T k p) := ⟨fun n a => classSMul hL (n : ℝ) a⟩
  Function.Surjective.addCommGroup
    (fun s : ↥(sectionSubmodule hL) => sectionClass S T k p (⟨s.1, s.2⟩ : ↥(sobolevSections S T k p)))
    (fun a => by
      obtain ⟨s, rfl⟩ := exists_sectionClass a
      exact ⟨⟨s.1, s.2⟩, rfl⟩)
    rfl (fun _ _ => rfl)
    (fun x => sectionClass_congr (by simp [sectionSMul]))
    (fun x y => sectionClass_congr (by simp [sectionSMul, sectionAdd, sub_eq_add_neg]))
    (fun x n => sectionClass_congr (by simp [sectionSMul, Nat.cast_smul_eq_nsmul]))
    (fun x n => sectionClass_congr (by simp [sectionSMul, Int.cast_smul_eq_zsmul]))


/-- The real module structure of the quotient. -/
def classModule (hL : SobolevSectionsLinear S T k p) :
    @Module ℝ (NormalizedClasses S T k p) _ (classAddCommGroup hL).toAddCommMonoid :=
  letI := classAddCommGroup hL
  letI : SMul ℝ (NormalizedClasses S T k p) := ⟨classSMul hL⟩
  Function.Surjective.module ℝ
    ({ toFun := sectionToClass hL
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : ↥(sectionSubmodule hL) →+ NormalizedClasses S T k p)
    (sectionToClass_surjective hL) (fun _ _ => rfl)

/-- The norm on the quotient, as a normed additive group; this uses the three norm facts. -/
def classNormedAddCommGroup [Fintype A] (hL : SobolevSectionsLinear S T k p)
    (hD : SectionNormDefinite S T k p) (hT : SectionNormTriangle S T k p)
    (hH : SectionNormHomogeneous S T k p) : NormedAddCommGroup (NormalizedClasses S T k p) :=
  letI := classAddCommGroup hL
  AddGroupNorm.toNormedAddCommGroup
    { toFun := classNorm
      map_zero' := by
        have h := hH 0 0 hL.1
        simpa using h
      add_le' := fun a b => by
        refine Quotient.inductionOn₂ a b fun s t => ?_
        exact hT s.1 s.2 t.1 t.2
      neg' := fun a => by
        refine Quotient.inductionOn a fun s => ?_
        show sobolevNorm S k p ((-1 : ℝ) • s.1) = sobolevNorm S k p s.1
        rw [hH (-1) s.1 s.2]
        simp
      eq_zero_of_map_eq_zero' := fun a => by
        refine Quotient.inductionOn a fun s hs => ?_
        exact Quotient.sound ((hD s.1 s.2).1 hs) }

/-- The normed space structure over `classNormedAddCommGroup`. -/
def classNormedSpace [Fintype A] (hL : SobolevSectionsLinear S T k p)
    (hD : SectionNormDefinite S T k p) (hT : SectionNormTriangle S T k p)
    (hH : SectionNormHomogeneous S T k p) :
    @NormedSpace ℝ (NormalizedClasses S T k p) _
      (classNormedAddCommGroup hL hD hT hH).toSeminormedAddCommGroup :=
  letI := classAddCommGroup hL
  letI := classModule hL
  @NormedSpace.mk ℝ (NormalizedClasses S T k p) _
    (classNormedAddCommGroup hL hD hT hH).toSeminormedAddCommGroup (classModule hL)
    (fun c a => by
      refine le_of_eq ?_
      refine Quotient.inductionOn a fun s => ?_
      show sobolevNorm S k p (c • s.1) = ‖c‖ * sobolevNorm S k p s.1
      rw [hH c s.1 s.2, Real.norm_eq_abs])


/-! ### 4. Identification of every realization, and the assembly of the Banach structure -/

section Identification

variable [Fintype A] [NormedAddCommGroup (NormalizedClasses S T k p)]
  [NormedSpace ℝ (NormalizedClasses S T k p)]

/-- Any normed structure which `RealizesSectionNorm` has the addition of the quotient induced from
the representatives. -/
theorem realizes_add_eq (hL : SobolevSectionsLinear S T k p) (hR : RealizesSectionNorm S T k p)
    (a b : NormalizedClasses S T k p) : a + b = classAdd hL a b := by
  obtain ⟨s, rfl⟩ := exists_sectionClass a
  obtain ⟨t, rfl⟩ := exists_sectionClass b
  exact hR.2.2.1 s t (sectionAdd hL s t) rfl

/-- ... the scalar multiplication induced from the representatives. -/
theorem realizes_smul_eq (hL : SobolevSectionsLinear S T k p) (hR : RealizesSectionNorm S T k p)
    (c : ℝ) (a : NormalizedClasses S T k p) : c • a = classSMul hL c a := by
  obtain ⟨s, rfl⟩ := exists_sectionClass a
  exact hR.2.2.2 c s (sectionSMul hL c s) rfl

/-- ... the zero of the quotient: the class of the zero section. -/
theorem realizes_zero_eq (hL : SobolevSectionsLinear S T k p) (hR : RealizesSectionNorm S T k p) :
    (0 : NormalizedClasses S T k p) = classZero hL := by
  have h := hR.2.2.1 (sectionZero hL) (sectionZero hL) (sectionZero hL)
    (by simp [sectionZero])
  exact (add_right_eq_self.mp h).symm

/-- ... the negation. -/
theorem realizes_neg_eq (hL : SobolevSectionsLinear S T k p) (hR : RealizesSectionNorm S T k p)
    (a : NormalizedClasses S T k p) : -a = classSMul hL (-1) a := by
  rw [← realizes_smul_eq hL hR, neg_one_smul]

/-- ... the norm: the value of `sobolevNorm` on any representative. -/
theorem realizes_norm_eq (hR : RealizesSectionNorm S T k p) (a : NormalizedClasses S T k p) :
    ‖a‖ = classNorm a := by
  obtain ⟨s, rfl⟩ := exists_sectionClass a
  exact hR.2.1 s

end Identification

section Assembly

variable [Fintype A]

/-- **The Banach structure from the five analytic facts.**  The quotient of the Sobolev sections by
almost-everywhere equality of the local expressions on the chart targets is a real Banach space
with the norm `sobolevNorm`.  Everything but the five facts is proved: the group, module and norm
structures are transported from the submodule of sections, and the completeness of the quotient is
the completeness of the sections (`SobolevSectionsComplete`). -/
theorem sectionBanachExists_of_facts (h : SectionBanachFacts S T k p) (hp : IsSobolevExponent p) :
    SectionBanachExists S T k p := by
  obtain ⟨hL, hC, hD, hT, hH⟩ := h
  have hpp : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp.2.ne
  have h1 : (1 : ℝ) < p.toReal := by
    have := ENNReal.toReal_strict_mono hp.2.ne hp.1
    simpa using this
  refine ⟨classNormedAddCommGroup hL hD hT hH, ?_⟩
  letI := classNormedAddCommGroup hL hD hT hH
  refine ⟨classNormedSpace hL hD hT hH, ?_⟩
  letI := classNormedSpace hL hD hT hH
  refine ⟨?_, fun s => rfl, fun s t u hstu => ?_, fun c s t hct => ?_⟩
  · apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    choose r hr using fun n => exists_sectionClass (u n)
    rw [Metric.cauchySeq_iff] at hu
    have hdist : ∀ s t : ↥(sobolevSections S T k p),
        dist (sectionClass S T k p s) (sectionClass S T k p t) = sobolevNorm S k p (s.val - t.val) := by
      intro s t
      rw [dist_eq_norm]
      show sobolevNorm S k p (s.val + (-1 : ℝ) • t.val) = _
      rw [neg_one_smul, ← sub_eq_add_neg]
    have hC' := hC h1
    simp only [hpp] at hC'
    obtain ⟨s', hs', hlim⟩ := hC' (fun n => (r n).val) (fun n => (r n).property) (by
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m n hm hn => ?_⟩
      have := hN m hm n hn
      rw [← hr m, ← hr n, hdist] at this
      exact this)
    refine ⟨sectionClass S T k p ⟨s', hs'⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [← hr n, hdist]
    exact hN n hn
  · exact sectionClass_congr (S := S) (T := T) (k := k) (p := p)
      (s := sectionAdd hL s t) (t := u) hstu
  · exact sectionClass_congr (S := S) (T := T) (k := k) (p := p)
      (s := sectionSMul hL c s) (t := t) hct

end Assembly

end Facts

/-! ### 5. The right-hand side: sections of `W^{k-1,p}` times the finite dimensional `E / E'` -/

section Fibre

variable {Surf A κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype A]
  (S : ChartSystem Surf A) (F : BundleCocycle S κ) (k : ℕ) (p : ℝ≥0∞)
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (E' : Submodule ℝ E)

/-- The a.e. classes of the fibre `W^{k-1,p}(C̃, Ω^{0,1} ⊗ u^*TX) ⊕ E / E'` of `fibreModel`: the
quotient `NormalizedClasses` of order `k - 1` times `E / E'`.  **No matching** condition at the
nodes (or anywhere) is imposed: the right-hand side has no point values. -/
abbrev FibreClasses : Type _ := NormalizedClasses S F (k - 1) p × (E ⧸ E')

/-- The direct sum norm `‖a ⊕ b‖ = ‖a‖ + ‖b‖` on the classes (Pardon B.5, p. 144), for a chosen
norm on the first summand. -/
def fibreClassNorm [NormedAddCommGroup (NormalizedClasses S F (k - 1) p)]
    (x : FibreClasses S F k p E E') : ℝ :=
  ‖x.1‖ + ‖x.2‖

/-- **Completeness of the right-hand side.**  There is a Banach structure on the sections of order
`k - 1` realizing `sobolevNorm`, such that the sum norm `‖a‖ + ‖b‖` on
`NormalizedClasses ... × (E / E')` restricts to `fibreModelNorm` on all representatives, and every
sequence which is Cauchy for the sum norm converges for the sum norm.  Nothing about nodes enters. -/
def FibreModelBanach : Prop :=
  ∃ n : NormedAddCommGroup (NormalizedClasses S F (k - 1) p),
    letI := n
    ∃ m : NormedSpace ℝ (NormalizedClasses S F (k - 1) p),
      letI := m
      RealizesSectionNorm S F (k - 1) p ∧
      (∀ (s : ↥(sobolevSections S F (k - 1) p)) (e : E ⧸ E'),
        fibreClassNorm S F k p E E' (sectionClass S F (k - 1) p s, e) =
          fibreModelNorm S k p E E' (s.val, e)) ∧
      ∀ u : ℕ → FibreClasses S F k p E E',
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
          fibreClassNorm S F k p E E' (u i - u j) < ε) →
        ∃ v : FibreClasses S F k p E E', ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i →
          fibreClassNorm S F k p E E' (u i - v) < ε

/-- The right-hand side is complete as soon as the sections of order `k - 1` are: a sequence which
is Cauchy for the sum norm has Cauchy components, which converge (the second because `E / E'` is
finite dimensional), and the sum norm of the difference is the sum of the two distances. -/
theorem fibreModelBanach_of_banach [FiniteDimensional ℝ E]
    (hB : SectionBanachExists S F (k - 1) p) : FibreModelBanach S F k p E E' := by
  obtain ⟨n, m, hR⟩ := hB
  refine ⟨n, m, hR, fun s e => ?_, ?_⟩
  · show ‖sectionClass S F (k - 1) p s‖ + ‖e‖ = sobolevNorm S (k - 1) p s.val + ‖e‖
    rw [hR.2.1 s]
  letI := n
  letI := m
  haveI : CompleteSpace (NormalizedClasses S F (k - 1) p) := hR.1
  haveI : IsClosed (E' : Set E) := Submodule.closed_of_finiteDimensional E'
  haveI : CompleteSpace (E ⧸ E') := FiniteDimensional.complete ℝ (E ⧸ E')
  intro u hu
  have hfst : CauchySeq fun i => (u i).1 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i j hi hj
    rw [dist_eq_norm]
    unfold fibreClassNorm at h
    exact lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) h
  have hsnd : CauchySeq fun i => (u i).2 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i j hi hj
    rw [dist_eq_norm]
    unfold fibreClassNorm at h
    exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hfst
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hsnd
  refine ⟨(a, b), fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at ha hb
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun i hi => ?_⟩
  have e1 := h₁ i (le_trans (le_max_left _ _) hi)
  have e2 := h₂ i (le_trans (le_max_right _ _) hi)
  rw [dist_eq_norm] at e1 e2
  have h3 := add_lt_add e1 e2
  rw [add_halves] at h3
  exact h3

end Fibre

/-! ### 6. The parameterless analysis statement -/

/-- **The analysis of the Banach structure on the normalized sections** (Pardon (B.1.6), B.4,
pp. 137–138, 142).  For every raw compact Hausdorff surface `Surf` with a finite atlas `A`
(a `ChartSystem`) whose chart changes and transition matrices are smooth
(`SmoothNormalizedAtlas`), every real vector bundle of finite rank `ι` given by a cocycle `T`, every
order `k : ℕ` and every exponent `1 < p < ∞`: the five analytic facts `SectionBanachFacts` hold for
`W^{k,p}(C̃, T)`, namely that the Sobolev sections are a vector space, that they are complete, and
that the norm `sobolevNorm` is definite on almost-everywhere classes, subadditive and homogeneous.

The statement is a transparent `Prop`, to be proved by later cards from the local analysis
(`LocalChartAnalysis`) and the invariance of null sets under smooth diffeomorphisms; it is
not an added assumption of the environment and not a structure field, and it is used only as the hypothesis of
`sectionBanachAnalysis_spec`.  The type variables are in `Type` (raw surfaces). -/
def SectionBanachAnalysis : Prop :=
  ∀ {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
    [Fintype A] [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p →
      SectionBanachFacts S T k p

/-- The Banach structure on the quotient exists, as specified by `SectionBanachExists`, from the
analysis. -/
theorem sectionBanachAnalysis_spec {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf]
    [T2Space Surf] [Fintype A] [Fintype ι] [DecidableEq ι] (h : SectionBanachAnalysis) :
    ∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι), SmoothNormalizedAtlas S T →
      ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → SectionBanachExists S T k p :=
  fun S T hS k p hp => sectionBanachExists_of_facts (h S T hS k p hp) hp

/-- The right-hand side of the linearized operator, the sections of order `k - 1` of the bundle
`F` of `(0,1)`-forms with values in `u^*TX` plus the finite dimensional `E / E'`, is a Banach
space for the sum norm, with no matching at the nodes. -/
theorem fibreModelBanach_spec {Surf A κ : Type} [TopologicalSpace Surf] [CompactSpace Surf]
    [T2Space Surf] [Fintype A] [Fintype κ] [DecidableEq κ] (h : SectionBanachAnalysis)
    (S : ChartSystem Surf A) (F : BundleCocycle S κ) (hF : SmoothNormalizedAtlas S F) (k : ℕ)
    (p : ℝ≥0∞) (hp : IsSobolevExponent p) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (E' : Submodule ℝ E) : FibreModelBanach S F k p E E' :=
  fibreModelBanach_of_banach S F k p E E' (sectionBanachAnalysis_spec h S F hF (k - 1) p hp)

end ImplicitAtlas.Full.EL
end
