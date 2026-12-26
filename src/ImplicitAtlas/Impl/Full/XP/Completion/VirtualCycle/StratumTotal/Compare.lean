import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Points
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Sheaf
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology

/-! Cyclicity of the degree zero cohomology of the stratified complex at a point, from its
filtration by strata (Pardon, proof of Theorem 6.2.6). -/

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PureGluingProof ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

section Cyc
variable {R : Type} [CommRing R]

/-- The degree zero cohomology of a cochain complex is cyclic. -/
def CycAt (C : ComplexOf R) : Prop :=
  ∃ g : C.X 0, C.d 0 1 g = 0 ∧ ∀ z : C.X 0, C.d 0 1 z = 0 →
    ∃ r : R, ∃ t : C.X (-1), z = r • g + C.d (-1) 0 t

theorem hom_d {A B : ComplexOf R} (u : A ⟶ B) (i j : ℤ) (a : A.X i) :
    B.d i j (u.f i a) = u.f j (A.d i j a) :=
  ConcreteCategory.congr_hom (u.comm i j) a

theorem cycAt_of_ses_left {A B C : ComplexOf R} (u : A ⟶ B) (v : B ⟶ C)
    (inj : ∀ i, Function.Injective (u.f i)) (ex : ∀ i, Function.Exact (u.f i) (v.f i))
    (surj : ∀ i, Function.Surjective (v.f i)) (hA0 : AcyclicAt A 0) (hA1 : AcyclicAt A 1)
    (hC : CycAt C) : CycAt B := by
  obtain ⟨gC, hgC, hgen⟩ := hC
  have vu : ∀ (i : ℤ) (a : A.X i), v.f i (u.f i a) = 0 := fun i a => (ex i).apply_apply_eq_zero a
  have dd : ∀ (i j k : ℤ) (b : B.X i), B.d j k (B.d i j b) = 0 := fun i j k b =>
    ConcreteCategory.congr_hom (B.d_comp_d i j k) b
  obtain ⟨g1, hg1⟩ := surj 0 gC
  have hvd : v.f 1 (B.d 0 1 g1) = 0 := by rw [← hom_d v, hg1, hgC]
  obtain ⟨a, ha⟩ := (ex 1 _).1 hvd
  have hda : A.d 1 2 a = 0 := by
    apply inj 2
    rw [← hom_d u, ha, map_zero]
    exact dd 0 1 2 g1
  have h1 : ∃ a0 : A.X 0, A.d 0 1 a0 = a := hA1 a hda
  obtain ⟨a0, ha0⟩ := h1
  have hg : B.d 0 1 (g1 - u.f 0 a0) = 0 := by
    rw [map_sub, hom_d u, ha0, ha, sub_self]
  refine ⟨g1 - u.f 0 a0, hg, fun z hz => ?_⟩
  have hvz : C.d 0 1 (v.f 0 z) = 0 := by rw [hom_d v, hz, map_zero]
  obtain ⟨r, t, ht⟩ := hgen _ hvz
  obtain ⟨t1, ht1⟩ := surj (-1) t
  have hvg : v.f 0 (g1 - u.f 0 a0) = gC := by rw [map_sub, hg1, vu, sub_zero]
  have hw : v.f 0 (z - r • (g1 - u.f 0 a0) - B.d (-1) 0 t1) = 0 := by
    rw [map_sub, map_sub, map_smul, hvg, ← hom_d v, ht1, ht]
    abel
  obtain ⟨b, hb⟩ := (ex 0 _).1 hw
  have hdb : A.d 0 1 b = 0 := by
    apply inj 1
    rw [← hom_d u, hb, map_sub, map_sub, map_smul, hz, hg, smul_zero, sub_zero, dd (-1) 0 1,
      sub_zero, map_zero]
  have h0 : ∃ s : A.X (-1), A.d (-1) 0 s = b := hA0 b hdb
  obtain ⟨s, hs⟩ := h0
  refine ⟨r, t1 + u.f (-1) s, ?_⟩
  rw [map_add, hom_d u, hs, hb]
  abel

theorem cycAt_of_ses_right {A B C : ComplexOf R} (u : A ⟶ B) (v : B ⟶ C)
    (inj : ∀ i, Function.Injective (u.f i)) (ex : ∀ i, Function.Exact (u.f i) (v.f i))
    (surj : ∀ i, Function.Surjective (v.f i)) (hC0 : AcyclicAt C 0) (hA : CycAt A) :
    CycAt B := by
  obtain ⟨gA, hgA, hgen⟩ := hA
  have dd : ∀ (i j k : ℤ) (b : B.X i), B.d j k (B.d i j b) = 0 := fun i j k b =>
    ConcreteCategory.congr_hom (B.d_comp_d i j k) b
  refine ⟨u.f 0 gA, by rw [hom_d u, hgA, map_zero], fun z hz => ?_⟩
  have hvz : C.d 0 1 (v.f 0 z) = 0 := by rw [hom_d v, hz, map_zero]
  have h1 : ∃ t : C.X (-1), C.d (-1) 0 t = v.f 0 z := hC0 _ hvz
  obtain ⟨t, ht⟩ := h1
  obtain ⟨t1, ht1⟩ := surj (-1) t
  have hw : v.f 0 (z - B.d (-1) 0 t1) = 0 := by
    rw [map_sub, ← hom_d v, ht1, ht, sub_self]
  obtain ⟨a, ha⟩ := (ex 0 _).1 hw
  have hda : A.d 0 1 a = 0 := by
    apply inj 1
    rw [← hom_d u, ha, map_sub, hz, dd (-1) 0 1, sub_zero, map_zero]
  obtain ⟨r, s, hs⟩ := hgen a hda
  refine ⟨r, t1 + u.f (-1) s, ?_⟩
  have e : z = u.f 0 a + B.d (-1) 0 t1 := by
    rw [ha]
    abel
  rw [e, hs, map_add, map_smul, map_add, hom_d u]
  abel

theorem gen_of_cycAt {C : ComplexOf R} (h : CycAt C) : ∃ g : C.homology 0, Gen (R := R) g := by
  obtain ⟨g, hg, hgen⟩ := h
  obtain ⟨c, hc⟩ := exists_cycle (R := R) (C := C) 0 g hg
  refine ⟨C.homologyπ 0 c, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := homologyπ_surjective (R := R) (C := C) 0 x
  obtain ⟨r, t, ht⟩ := hgen (C.iCycles 0 z) (d_iCycles_apply (R := R) (C := C) 0 1 z)
  refine ⟨r, ?_⟩
  have h0 : C.homologyπ 0 (z - r • c) = 0 := by
    refine (homologyπ_eq_zero_iff (R := R) (C := C) 0 _).2 ?_
    have key : ∃ t' : C.X (-1), C.d (-1) 0 t' = C.iCycles 0 (z - r • c) := by
      refine ⟨t, ?_⟩
      rw [map_sub, map_smul, hc, ht]
      exact (add_sub_cancel_left _ _).symm
    exact key
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0.symm

theorem cycAt_of_gen {C : ComplexOf R} (g : C.homology 0) (hg : Gen (R := R) g) : CycAt C := by
  obtain ⟨c, rfl⟩ := homologyπ_surjective (R := R) (C := C) 0 g
  refine ⟨C.iCycles 0 c, d_iCycles_apply (R := R) (C := C) 0 1 c, fun z hz => ?_⟩
  obtain ⟨c', hc'⟩ := exists_cycle (R := R) (C := C) 0 z hz
  obtain ⟨r, hr⟩ := hg (C.homologyπ 0 c')
  have h0 : C.homologyπ 0 (c' - r • c) = 0 := by rw [map_sub, map_smul, hr, sub_self]
  have h1 : ∃ t : C.X (-1), C.d (-1) 0 t = C.iCycles 0 (c' - r • c) :=
    (homologyπ_eq_zero_iff (R := R) (C := C) 0 _).1 h0
  obtain ⟨t, ht⟩ := h1
  refine ⟨r, t, ?_⟩
  rw [ht, map_sub, map_smul, hc']
  abel

/-- A filtered sheaf whose only graded piece with nonzero `H⁰` has cyclic `H⁰` has cyclic `H⁰`. -/
theorem cycAt_filtration {X : Type} [TopologicalSpace X] {F : KComplex R X} {n : ℕ}
    (P : KFiltration F n) (K : KSet X) (j0 : Fin n)
    (h0 : ∀ j, j ≠ j0 → AcyclicAt ((P.graded j).obj K) 0)
    (h1 : ∀ j, AcyclicAt ((P.graded j).obj K) 1)
    (hc : CycAt ((P.graded j0).obj K)) : CycAt (F.obj K) := by
  have key : ∀ j : Fin (n+1), AcyclicAt ((P.stage j).obj K) 1 ∧
      (j.val ≤ j0.val → AcyclicAt ((P.stage j).obj K) 0) ∧
      (j0.val < j.val → CycAt ((P.stage j).obj K)) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      refine ⟨fun z _ => ?_, fun _ z _ => ?_, fun h => absurd h (by simp)⟩
      · haveI := P.start K 1
        exact ⟨0, Subsingleton.elim _ _⟩
      · haveI := P.start K 0
        exact ⟨0, Subsingleton.elim _ _⟩
    | succ j ih =>
      have inj := fun i => (P.exactStep j K i).1
      have ex := fun i => (P.exactStep j K i).2.1
      have surj := fun i => (P.exactStep j K i).2.2
      rw [Fin.coe_castSucc] at ih
      refine ⟨acyclicAt_of_ses ((P.inc j).app K) ((P.proj j).app K) inj ex surj 1 ih.1 (h1 j),
        fun hj => ?_, fun hj => ?_⟩
      · rw [Fin.val_succ] at hj
        have hne : j ≠ j0 := fun e => by
          rw [e] at hj
          omega
        exact acyclicAt_of_ses ((P.inc j).app K) ((P.proj j).app K) inj ex surj 0
          (ih.2.1 (by omega)) (h0 j hne)
      · rw [Fin.val_succ] at hj
        by_cases e : j = j0
        · subst e
          exact cycAt_of_ses_left ((P.inc j).app K) ((P.proj j).app K) inj ex surj
            (ih.2.1 le_rfl) ih.1 hc
        · have hlt : j0.val < j.val := by
            have : j.val ≠ j0.val := fun h => e (Fin.ext h)
            omega
          exact cycAt_of_ses_right ((P.inc j).app K) ((P.proj j).app K) inj ex surj (h0 j e)
            (ih.2.2 hlt)
  have e := (key (Fin.last n)).2.2 j0.isLt
  rwa [P.finish] at e

theorem acyclicAt_of_subsingleton {C : ComplexOf R} (q : ℤ)
    (hs : Subsingleton (C.homology q)) : AcyclicAt C q :=
  haveI := hs
  ex_of_subsingleton (C := C) q

end Cyc

section Stratum
variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
variable (hA : CoboundaryAnticommute SA)

theorem preK_point (t : S) (y : X) (hy : y ∈ closedStratum SA.baseStrata t) :
    preK (isClosed_closedStratum SA.baseStrata t) (⟨{y}, isCompact_singleton⟩ : KSet X) =
      ⟨{⟨y, hy⟩}, isCompact_singleton⟩ := by
  refine Subtype.ext (Set.ext fun z => ?_)
  show z.val ∈ ({y} : Set X) ↔ z ∈ ({⟨y, hy⟩} : Set ↥(closedStratum SA.baseStrata t))
  rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]

/-- The graded pieces other than the stratum of `y` have no degree zero cohomology at `y`. -/
theorem graded_acyclic0 (hlo : GA.LocallyOrientable SA.atlas) (y : X) (s : S)
    (hs : s ≠ SA.baseStrata.level y) :
    AcyclicAt ((gradedK SA hv R h s).obj ⟨{y}, isCompact_singleton⟩) 0 := by
  by_cases hy : y ∈ closedStratum SA.baseStrata s
  · have hlt : SA.baseStrata.level y < s := lt_of_le_of_ne hy (fun e => hs e.symm)
    have hbd : (⟨y, hy⟩ : ↥(closedStratum SA.baseStrata s)) ∈
        (closedAtlas SA hv s).boundary := by
      change SA.chartLevel ∅ (SA.atlas.base y) < s
      rw [SA.agree.2.1]
      exact hlt
    have hsub := rel_boundary (closedAtlas SA hv s) h
      (closed_orientable SA hv hlo s) ⟨y, hy⟩ hbd
    show AcyclicAt ((virtualRel (closedAtlas SA hv s) R h).obj
      (preK (isClosed_closedStratum SA.baseStrata s) ⟨{y}, isCompact_singleton⟩)) 0
    rw [preK_point SA s y hy]
    exact acyclicAt_of_subsingleton 0 hsub
  · exact acyclicAt_pushK_empty (isClosed_closedStratum SA.baseStrata s)
      (virtualRel (closedAtlas SA hv s) R h)
      (pureK_virtualRel_closed SA hv R h hlo s).1 _ (fun z hz => hy (by
        have e : z.val = y := hz
        rw [← e]
        exact z.2)) 0

theorem graded_acyclic1 (hlo : GA.LocallyOrientable SA.atlas) (y : X) (s : S) :
    AcyclicAt ((gradedK SA hv R h s).obj ⟨{y}, isCompact_singleton⟩) 1 := by
  exact acyclicAt_of_subsingleton 1 ((pureK_gradedK SA hv R h hlo s).2.1 y 1 one_ne_zero)

theorem graded_cyc (hlo : GA.LocallyOrientable SA.atlas) (y : X) :
    CycAt ((gradedK SA hv R h (SA.baseStrata.level y)).obj ⟨{y}, isCompact_singleton⟩) := by
  have hy : y ∈ closedStratum SA.baseStrata (SA.baseStrata.level y) :=
    show SA.baseStrata.level y ≤ SA.baseStrata.level y from le_rfl
  have hint : (⟨y, hy⟩ : ↥(closedStratum SA.baseStrata (SA.baseStrata.level y))) ∉
      (closedAtlas SA hv (SA.baseStrata.level y)).boundary := by
    change ¬ SA.chartLevel ∅ (SA.atlas.base y) < SA.baseStrata.level y
    rw [SA.agree.2.1]
    exact lt_irrefl _
  obtain ⟨e⟩ := rel_interior (closedAtlas SA hv (SA.baseStrata.level y)) h
    (closed_orientable SA hv hlo _) ⟨y, hy⟩ hint
  show CycAt ((virtualRel (closedAtlas SA hv (SA.baseStrata.level y)) R h).obj
    (preK (isClosed_closedStratum SA.baseStrata (SA.baseStrata.level y))
      ⟨{y}, isCompact_singleton⟩))
  rw [preK_point SA _ y hy]
  refine cycAt_of_gen (e 1) (fun b => ⟨e.symm b, ?_⟩)
  rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

/-- **`H⁰_vir({y}, S; A)` is cyclic.** -/
theorem stratumK_cyc (hlo : GA.LocallyOrientable SA.atlas) (y : X) :
    ∃ g : ((stratumK SA hv R h hA).obj ⟨{y}, isCompact_singleton⟩).homology 0,
      Gen (R := R) g := by
  have hrlt : rank (SA.baseStrata.level y) < Fintype.card S := rank_lt _
  have hj0lt : Fintype.card S - 1 - rank (SA.baseStrata.level y) < Fintype.card S := by omega
  let j0 : Fin (Fintype.card S) := ⟨Fintype.card S - 1 - rank (SA.baseStrata.level y), hj0lt⟩
  have hs : ∀ j : Fin (Fintype.card S), Fintype.card S - 1 - j.val < Fintype.card S := fun j => by
    have := j.isLt
    omega
  have hsr : ∀ j : Fin (Fintype.card S),
      atRank ⟨Fintype.card S - 1 - j.val, hs j⟩ = SA.baseStrata.level y → j = j0 := by
    intro j hj
    have h1 : rank (atRank (S := S) ⟨Fintype.card S - 1 - j.val, hs j⟩) =
        Fintype.card S - 1 - j.val := rank_atRank _
    rw [hj] at h1
    refine Fin.ext ?_
    show j.val = Fintype.card S - 1 - rank (SA.baseStrata.level y)
    have := j.isLt
    omega
  have hj0 : atRank (S := S) ⟨Fintype.card S - 1 - j0.val, hs j0⟩ = SA.baseStrata.level y := by
    refine rank_injective ?_
    rw [rank_atRank]
    show Fintype.card S - 1 - (Fintype.card S - 1 - rank (SA.baseStrata.level y)) =
      rank (SA.baseStrata.level y)
    omega
  have hc : CycAt ((gradedK SA hv R h (atRank ⟨Fintype.card S - 1 - j0.val, hs j0⟩)).obj
      ⟨{y}, isCompact_singleton⟩) := by
    rw [hj0]
    exact graded_cyc SA hv R h hlo y
  have htop : CycAt ((stageK SA hv R h hA (Fintype.card S)).obj ⟨{y}, isCompact_singleton⟩) :=
    cycAt_filtration (stratumFiltration SA hv R h hA) ⟨{y}, isCompact_singleton⟩ j0
      (fun j hj => graded_acyclic0 SA hv R h hlo y
        (atRank ⟨Fintype.card S - 1 - j.val, hs j⟩) (fun e => hj (hsr j e)))
      (fun j => graded_acyclic1 SA hv R h hlo y
        (atRank ⟨Fintype.card S - 1 - j.val, hs j⟩)) hc
  obtain ⟨g, hg⟩ := gen_of_cycAt htop
  have hb := stageTop_iso SA hv R h hA ⟨{y}, isCompact_singleton⟩ 0
  exact ⟨HomologicalComplex.homologyMap
      ((stageTop SA hv R h hA).app ⟨{y}, isCompact_singleton⟩) 0 g,
    gen_map (HomologicalComplex.homologyMap
      ((stageTop SA hv R h hA).app ⟨{y}, isCompact_singleton⟩) 0).hom hb.2 hg⟩

end Stratum

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
