/-
Algebraic lemmas for the assembly of XT3_FLOER_AUG_SIGNED_BDRY_CLASS: flags supported on a set
of strata, the residue of a sum of supported cochains, and lifting a cone cocycle along a pair of
quasi-isomorphisms.
-/
import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

/-! ## Cochains supported on a set of strata -/

section Supp

variable {S : Type} [PartialOrder S] [Fintype S] (G : Diagram R S)

/-- The span of the flags whose vertices all satisfy `U`. -/
noncomputable def Supp (U : S → Prop) (q : ℤ) : Submodule R (flagSum G q) :=
  ⨆ (p : ℕ) (σ : BarFlag S p) (_ : ∀ i, U (σ i)),
    LinearMap.range ((flagSumIn G p q) ∘ₗ (flagIn G p (q + (p : ℤ)) σ))

theorem mem_supp (U : S → Prop) (q : ℤ) (p : ℕ) (σ : BarFlag S p) (h : ∀ i, U (σ i))
    (x : (flagValue G σ).X (q + (p : ℤ))) :
    flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) ∈ Supp G U q :=
  Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem σ
    (Submodule.mem_iSup_of_mem h ⟨x, rfl⟩))

theorem supp_le {U : S → Prop} {q : ℤ} {N : Submodule R (flagSum G q)}
    (h : ∀ (p : ℕ) (σ : BarFlag S p), (∀ i, U (σ i)) → ∀ x : (flagValue G σ).X (q + (p : ℤ)),
      flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) ∈ N) : Supp G U q ≤ N := by
  refine iSup_le fun p => iSup_le fun σ => iSup_le fun hσ => ?_
  rintro _ ⟨x, rfl⟩
  exact h p σ hσ x

/-- Induction on the generators of the flag sum. -/
theorem flagSum_induction {q : ℤ} {motive : flagSum G q → Prop} (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (gen : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue G σ).X (q + (p : ℤ))),
      motive (flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x))) (z : flagSum G q) : motive z := by
  induction z using DirectSum.induction_on with
  | H_zero => exact zero
  | H_basic p y =>
    induction y using DirectSum.induction_on with
    | H_zero =>
      rw [map_zero]
      exact zero
    | H_basic σ x => exact gen p σ x
    | H_plus a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
  | H_plus a b ha hb => exact add _ _ ha hb

end Supp

/-! ## Restriction to a subposet -/

section Incl

variable {V T : Type} [PartialOrder V] [Fintype V] [PartialOrder T] [Fintype T]
  (F : Diagram R V)

theorem inclSum_gen (e : T ↪o V) (q : ℤ) (p : ℕ) (τ : BarFlag T p)
    (x : (flagValue (restrictDiagram F e) τ).X (q + (p : ℤ))) :
    inclSum F e q (flagSumIn (restrictDiagram F e) p q
        (flagIn (restrictDiagram F e) p (q + (p : ℤ)) τ x)) =
      flagSumIn F p q (flagIn F p (q + (p : ℤ)) (τ.trans e) x) := by
  simp only [inclSum, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

theorem inclSum_reindex (e : T ↪o V) (q : ℤ) :
    inclSum F e q = AugmentedFlow.reindexSum (e : T → V) e.strictMono F q := by
  refine DirectSum.linearMap_ext R fun p => ?_
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
  change inclSum F e q (flagSumIn (restrictDiagram F e) p q
      (flagIn (restrictDiagram F e) p (q + (p : ℤ)) σ x)) =
    AugmentedFlow.reindexSum (e : T → V) e.strictMono F q
      (flagSumIn (AugmentedFlow.comapDiagram (e : T → V) e.strictMono F) p q
        (flagIn (AugmentedFlow.comapDiagram (e : T → V) e.strictMono F) p (q + (p : ℤ)) σ x))
  rw [inclSum_gen, AugmentedFlow.reindexSum_in, AugmentedFlow.reindexColumn_in]
  rfl

theorem inclSum_flagD (e : T ↪o V) (q : ℤ) (x : flagSum (restrictDiagram F e) q) :
    inclSum F e (q + 1) (flagD (restrictDiagram F e) q x) = flagD F q (inclSum F e q x) := by
  rw [inclSum_reindex, inclSum_reindex]
  exact (AugmentedFlow.reindexSum_comm (e : T → V) e.strictMono F q x).symm

theorem supp_le_map_incl (e : T ↪o V) (U : V → Prop) (U' : T → Prop)
    (h : ∀ a, U a → ∃ t, e t = a ∧ U' t) (q : ℤ) :
    Supp F U q ≤ (Supp (restrictDiagram F e) U' q).map (inclSum F e q) := by
  refine supp_le F fun p σ hσ x => ?_
  have key : ∃ τ : BarFlag T p, τ.trans e = σ ∧ ∀ i, U' (τ i) := by
    choose τ hτ hU using fun i => h (σ i) (hσ i)
    refine ⟨OrderEmbedding.ofStrictMono τ (fun i j hij => e.lt_iff_lt.1 ?_), ?_, hU⟩
    · rw [hτ, hτ]
      exact σ.strictMono hij
    · exact DFunLike.ext _ _ fun i => hτ i
  obtain ⟨τ, rfl, hU⟩ := key
  rw [← inclSum_gen F e q p τ x]
  exact Submodule.mem_map_of_mem (mem_supp (restrictDiagram F e) U' q p τ hU x)

variable (P : V → Prop) (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a)

theorem resInr_gen_in (q : ℤ) (p : ℕ) (τ : BarFlag {a // P a} p)
    (x : (flagValue (restrictDiagram F (inP P)) τ).X (q + (p : ℤ))) :
    resInr F P hP q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) (τ.trans (inP P)) x)) =
      flagSumIn (restrictDiagram F (inP P)) p q
        (flagIn (restrictDiagram F (inP P)) p (q + (p : ℤ)) τ x) := by
  have h : P ((τ.trans (inP P)) (Fin.last p)) := (τ (Fin.last p)).2
  simp only [resInr, flagSumIn, flagIn, DirectSum.toModule_lof]
  rw [dif_pos h]
  rfl

theorem resInr_gen_out (q : ℤ) (p : ℕ) (σ : BarFlag V p) (x : (flagValue F σ).X (q + (p : ℤ)))
    (h : ¬ P (σ (Fin.last p))) :
    resInr F P hP q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ x)) = 0 := by
  simp only [resInr, flagSumIn, flagIn, DirectSum.toModule_lof]
  rw [dif_neg h]
  rfl

theorem resInr_incl (q : ℤ) (z : flagSum (restrictDiagram F (inP P)) q) :
    resInr F P hP q (inclSum F (inP P) q z) = z := by
  refine flagSum_induction (restrictDiagram F (inP P))
    (motive := fun z => resInr F P hP q (inclSum F (inP P) q z) = z) ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add] at ha hb ⊢
    rw [ha, hb]
  · intro p σ x
    exact (congrArg (resInr F P hP q) (inclSum_gen F (inP P) q p σ x)).trans
      (resInr_gen_in F P hP q p σ x)

theorem inclSum_inP_injective (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (q : ℤ) :
    Function.Injective (inclSum F (inP P) q) :=
  Function.LeftInverse.injective (resInr_incl F P hP q)

/-- A cochain supported on `U` restricts to the frontier of `P` if `U ∩ P` lies in it. -/
theorem resInr_supp (U : V → Prop) (q : ℤ) (h : ∀ a, U a → P a → Frontier P a)
    (z : flagSum F q) (hz : z ∈ Supp F U q) :
    resInr F P hP q z ∈
      LinearMap.range (inclSum (restrictDiagram F (inP P)) (frontierInP P) q) := by
  refine supp_le F (N := (LinearMap.range
    (inclSum (restrictDiagram F (inP P)) (frontierInP P) q)).comap (resInr F P hP q))
    (fun p σ hσ x => ?_) hz
  rw [Submodule.mem_comap]
  by_cases hl : P (σ (Fin.last p))
  · have hall : ∀ i, P (σ i) := fun i => hP (σ.monotone (Fin.le_last i)) hl
    have key : ∃ τ : BarFlag {a // P a} p, τ.trans (inP P) = σ :=
      ⟨OrderEmbedding.ofStrictMono (fun i => ⟨σ i, hall i⟩) (fun _ _ hij => σ.strictMono hij),
        DFunLike.ext _ _ fun _ => rfl⟩
    obtain ⟨τ, rfl⟩ := key
    rw [resInr_gen_in]
    have hle : Supp (restrictDiagram F (inP P)) (fun a => Frontier P a.1) q ≤
        LinearMap.range (inclSum (restrictDiagram F (inP P)) (frontierInP P) q) := by
      refine le_trans (supp_le_map_incl (restrictDiagram F (inP P)) (frontierInP P)
        (fun a => Frontier P a.1) (fun _ => True) (fun a ha => ⟨⟨a.1, ha⟩, rfl, trivial⟩) q) ?_
      exact LinearMap.map_le_range
    exact hle (mem_supp (restrictDiagram F (inP P)) (fun a => Frontier P a.1) q p τ
      (fun i => h _ (hσ i) (τ i).2) x)
  · rw [resInr_gen_out F P hP q p σ x hl]
    exact zero_mem _

end Incl

/-! ## The residue of a sum of cochains supported below distinct strata -/

section ResidueSum

variable {V : Type} [PartialOrder V] [Fintype V] (F : Diagram R V)

theorem residue_sum {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → flagSum F (0 + 1)) (σ : ι → V)
    (hf : ∀ i, f i ∈ Supp F (fun a => a ≤ σ i) (0 + 1)) (hinj : Function.Injective σ)
    (s : V) (hsep : ∀ i, σ i ≠ s → ∀ a, a ≤ σ i → a ≤ s → Frontier (fun x => x ≤ s) a)
    (κ₀ : flagSum F (0 + 1)) (i₀ : ι) (hs : σ i₀ = s) (hres : ResidueZero F s (κ₀ - c i₀ • f i₀)) :
    ResidueZero F s (∑ i, c i • f i - κ₀) := by
  obtain ⟨a, b, hab⟩ := hres
  have hr : ∀ i ∈ Finset.univ.erase i₀, ∃ z, inclSum (restrictDiagram F (inP (fun x => x ≤ s)))
      (frontierInP (fun x => x ≤ s)) (0 + 1) z =
        resInr F (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1) (f i) := by
    intro i hi
    have hne : σ i ≠ s := fun h => (Finset.ne_of_mem_erase hi) (hinj (h.trans hs.symm))
    exact resInr_supp F (fun x => x ≤ s) _ (fun a => a ≤ σ i) (0 + 1) (hsep i hne) _ (hf i)
  choose! z hz using hr
  refine ⟨∑ i ∈ Finset.univ.erase i₀, c i • z i - a, -b, ?_⟩
  have hsum : resInr F (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1)
      (∑ i ∈ Finset.univ.erase i₀, c i • f i) =
      inclSum (restrictDiagram F (inP (fun x => x ≤ s))) (frontierInP (fun x => x ≤ s)) (0 + 1)
        (∑ i ∈ Finset.univ.erase i₀, c i • z i) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, map_zsmul, hz i hi]
  have hsplit : ∑ i, c i • f i - κ₀ =
      ∑ i ∈ Finset.univ.erase i₀, c i • f i - (κ₀ - c i₀ • f i₀) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => c i • f i) (Finset.mem_univ i₀)]
    abel
  rw [hsplit, map_sub, hab, hsum, map_sub, map_neg]
  abel

end ResidueSum

/-! ## Diagram maps with injective components -/

section Injective

variable {S : Type} [PartialOrder S] [Fintype S] {F G : Diagram R S}

theorem flagSumMap_injective (u : DiagramHom F G) (q : ℤ)
    (h : ∀ (a b : S) (hab : a ≤ b) (n : ℤ), Function.Injective ((u.app a b hab).f n)) :
    Function.Injective (flagSumMap u q) := by
  intro x y hxy
  refine total_ext F q fun m => DFinsupp.ext fun σ => ?_
  have e := congrArg (fun z : flagSum G q => z m σ) hxy
  simp only [flagSumMap_component, flagColumnMap_apply] at e
  exact h _ _ _ _ e

/-- The vertex inclusions are natural in the diagram. -/
theorem vertexIncl_totalMap (u : DiagramHom F G) (s : S) :
    vertexIncl F s ≫ totalMap u = u.app s s le_rfl ≫ vertexIncl G s := by
  ext q : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have cast_nat : ∀ (i j : ℤ) (e : i = j) (y : (F.obj s s le_rfl).X i),
      ((u.app s s le_rfl).f j).hom (castX (F.obj s s le_rfl) e y) =
        castX (G.obj s s le_rfl) e (((u.app s s le_rfl).f i).hom y) := by
    intro i j e y
    subst e
    rfl
  change flagSumMap u q (vertexInclAux F s q x) =
    vertexInclAux G s q (((u.app s s le_rfl).f q).hom x)
  unfold vertexInclAux
  simp only [LinearMap.comp_apply]
  rw [flagSumMap_in, flagColumnMap_in]
  exact congrArg (fun y => flagSumIn G 0 q (flagIn G 0 (q + ((0 : ℕ) : ℤ)) (vertexFlag s) y))
    (cast_nat _ _ _ x)

end Injective

/-! ## Lifting cone cocycles along quasi-isomorphisms -/

section ConeLift

variable {C1 C2 D1 D2 : ComplexOf R}

theorem cone_lift (vb : C1 ⟶ C2) (α : D1 ⟶ D2) (bT : C1 ⟶ D1) (rT : C2 ⟶ D2)
    (sq : bT ≫ α = vb ≫ rT) (hb : isQuasiIso bT) (hr : isQuasiIso rT)
    (μ : D1.X 1) (x : D2.X 0) (hμ : (D1.d 1 2).hom μ = 0)
    (hx : (D2.d 0 1).hom x = (α.f 1).hom μ) :
    ∃ W : (HA.cone vb).cycles 0, ∃ (b : D1.X 0) (r : D2.X (-1)),
      (bT.f 1).hom (((HA.cone vb).iCycles 0).hom W).1 = -μ - (D1.d 0 1).hom b ∧
      (rT.f 0).hom (((HA.cone vb).iCycles 0).hom W).2 =
        x + (α.f 0).hom b + (D2.d (-1) 0).hom r := by
  have h1 : (D1.d 1 2).hom (-μ) = 0 := by rw [map_neg, hμ, neg_zero]
  obtain ⟨w1, b, hw1, e1⟩ := coneExact_of_quasiIso bT hb 0 1 2 3 (by omega) (by omega) (by omega)
    0 (-μ) (map_zero _) (by rw [map_zero]; exact h1.symm)
  have e1' : (bT.f 1).hom w1 = -μ - (D1.d 0 1).hom b := eq_sub_of_add_eq e1.symm
  have sq1 : ∀ (n : ℤ) (y : C1.X n), (α.f n).hom ((bT.f n).hom y) =
      (rT.f n).hom ((vb.f n).hom y) := fun n y =>
    congrArg (fun φ : C1 ⟶ D2 => (φ.f n).hom y) sq
  have hα : ∀ (i j : ℤ) (y : D1.X i), (D2.d i j).hom ((α.f i).hom y) =
      (α.f j).hom ((D1.d i j).hom y) := fun i j y =>
    congrArg (fun g : D1.X i ⟶ D2.X j => g.hom y) (α.comm i j)
  have hvb : (C2.d 1 2).hom ((vb.f 1).hom w1) = 0 := by
    have e := congrArg (fun g : C1.X 1 ⟶ C2.X 2 => g.hom w1) (vb.comm 1 2)
    change (C2.d 1 2).hom ((vb.f 1).hom w1) = (vb.f 2).hom ((C1.d 1 2).hom w1) at e
    rw [e, hw1, map_zero]
  have h2 : (rT.f 1).hom ((vb.f 1).hom w1) = (D2.d 0 1).hom (-(x + (α.f 0).hom b)) := by
    rw [← sq1, e1', map_neg (D2.d 0 1).hom, map_add (D2.d 0 1).hom, hx, hα 0 1,
      map_sub, map_neg]
    abel
  obtain ⟨a, r, ha, e2⟩ := coneExact_of_quasiIso rT hr (-1) 0 1 2 (by omega) (by omega)
    (by omega) ((vb.f 1).hom w1) (-(x + (α.f 0).hom b)) hvb h2
  have hz : ((HA.cone vb).d 0 1).hom ((w1, -a) : ↥(C1.X (0 + 1)) × ↥(C2.X 0)) = 0 := by
    change (HA.cone vb).d 0 (0 + 1) ((w1, -a) : ↥(C1.X (0 + 1)) × ↥(C2.X 0)) = 0
    rw [HA.cone_d]
    refine (HA.coneD_apply vb 0 w1 (-a)).trans (Prod.ext ?_ ?_)
    · change HA.shiftSign R 1 • (C1.d 1 2).hom w1 = 0
      rw [hw1, smul_zero]
    · change (vb.f 1).hom w1 + (C2.d 0 1).hom (-a) = 0
      rw [map_neg, ha, add_neg_cancel]
  refine ⟨cyc (C := HA.cone vb) 0 1 (by omega) ((w1, -a) : ↥(C1.X (0 + 1)) × ↥(C2.X 0)) hz,
    b, r, ?_, ?_⟩
  · rw [iCycles_cyc]
    exact e1'
  · rw [iCycles_cyc]
    change (rT.f 0).hom (-a) = _
    have e3 : (rT.f 0).hom a = -(x + (α.f 0).hom b) - (D2.d (-1) 0).hom r :=
      eq_sub_of_add_eq e2.symm
    rw [map_neg, e3]
    abel

end ConeLift

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
end
