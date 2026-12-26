import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration
import ImplicitAtlas.Impl.Full.MC.SignedMorseDifferential.Rigid
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Homology

/-!
# The cell filtration of the singular chains by the ascending sets of the flow
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

/-- The standard frame at index `k`. -/
def frame (hMS : IsMorseSmale F) (k : ℕ) : Frame F k := (exists_frame hMS k).some

theorem cl_zero_mono {Y : Type} [TopologicalSpace Y] {A B : Set Y} (h : A ⊆ B) {n : ℕ}
    {c : singularChain ℤ Y n} (hc : Rel ℤ A n c) (h0 : cl ℤ A n c = 0) : cl ℤ B n c = 0 := by
  obtain ⟨q, hq⟩ := (cl_eq_zero_iff hc).mp h0
  exact (cl_eq_zero_iff (rel_mono h hc)).mpr ⟨q, supp_mono h _ hq⟩

namespace Frame

variable {k : ℕ} (Φ : Frame F k)

theorem openM (hMS : IsMorseSmale F) : IsOpen Φ.Mset :=
  (isOpen_level hMS k).union (isOpen_iUnion fun p => Φ.openB hMS p)

theorem compress (hMS : IsMorseSmale F) (n : ℕ) {z : singularChain ℤ X n}
    (hz : z ∈ supp ℤ (level F (k+1)) n) :
    ∃ T : ℝ, 0 ≤ T ∧ push ℤ n (dmapC F T) z ∈ supp ℤ Φ.Mset n := by
  haveI := M.hausdorff
  obtain ⟨C, hCA, hCc, hC⟩ := compact_supp (R := ℤ) hz
  set V : ℕ → Set X := fun m => dflow F m ⁻¹' Φ.Mset with hV
  have hmono : Monotone V := by
    intro m m' h x hx
    have e : dflow F (m' : ℝ) x = dflow F ((m' : ℝ) - m) (dflow F m x) := by
      rw [← dflow_add, sub_add_cancel]
    show dflow F (m' : ℝ) x ∈ Φ.Mset
    rw [e]
    exact Φ.M_flow hMS (sub_nonneg.mpr (Nat.cast_le.mpr h)) hx
  have hcov : C ⊆ ⋃ m, V m := by
    intro x hx
    obtain ⟨p, hp, hlt, hu⟩ := hCA hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · refine mem_iUnion.mpr ⟨0, Or.inl ?_⟩
      exact level_flow ⟨p, hp, h, hu⟩ _
    · have h1 := (mem_unstable_iff F p x).mp hu
      have h2 : ∀ᶠ t in atTop, dflow F t x ∈ (Φ.std ⟨p, hp, h⟩).B :=
        h1 ((Φ.openB hMS _).mem_nhds (Φ.std ⟨p, hp, h⟩).mem_B)
      obtain ⟨m, hm⟩ := (tendsto_natCast_atTop_atTop.eventually h2).exists
      exact mem_iUnion.mpr ⟨m, Φ.B_sub_M _ hm⟩
  obtain ⟨m, hm⟩ := hCc.elim_directed_cover V
    (fun m => (Φ.openM hMS).preimage (dmapC F m).continuous) hcov hmono.directed_le
  exact ⟨m, Nat.cast_nonneg m, push_supp (dmapC F m) (A := C) (B := Φ.Mset) (fun x hx => hm hx) hC⟩

theorem reduceM (hMS : IsMorseSmale F) (n : ℕ) {z : singularChain ℤ X n}
    (hz : z ∈ supp ℤ (level F (k+1)) n) (hr : Rel ℤ (level F k) n z) :
    ∃ c : singularChain ℤ Φ.Mset n, Rel ℤ Φ.lowA n c ∧
      Bnd (level F (k+1)) (level F k) n (z - push ℤ n (incl Φ.Mset) c) := by
  obtain ⟨T, hT, h⟩ := Φ.compress hMS n hz
  obtain ⟨c, hc⟩ := lift_val h
  refine ⟨c, ?_, ?_⟩
  · refine (rel_val (Z := Φ.Mset) (level F k) n c).mpr ?_
    rw [hc]
    exact (pm_cl (R := ℤ) (A := level F k) (B := level F k) (dmapC F T)
      (fun x hx => level_flow hx T) hr).1
  · rw [hc]
    exact flow_bnd (Z := level F (k+1)) (A := level F k) (fun t _ x hx => level_flow hx t)
      (fun t _ x hx => level_flow hx t) hT n z hz hr

theorem of_local (hMS : IsMorseSmale F) (n : ℕ) {z : singularChain ℤ X n}
    {c : singularChain ℤ Φ.Mset n} (hc : Rel ℤ Φ.lowA n c) (h0 : cl ℤ Φ.lowA n c = 0)
    (h : Bnd (level F (k+1)) (level F k) n (z - push ℤ n (incl Φ.Mset) c)) :
    Bnd (level F (k+1)) (level F k) n z := by
  have h1 : Bnd Φ.Mset (level F k) n (push ℤ n (incl Φ.Mset) c) :=
    (bnd_val (Z := Φ.Mset) (A := level F k) n c hc).mp h0
  have h2 := h.add (h1.mono (Φ.M_sub hMS) Subset.rfl)
  rwa [sub_add_cancel] at h2

include Φ in
theorem gen_off (hMS : IsMorseSmale F) (n : ℕ) (hn : n ≠ k) {z : singularChain ℤ X n}
    (hz : z ∈ supp ℤ (level F (k+1)) n) (hr : Rel ℤ (level F k) n z) :
    Bnd (level F (k+1)) (level F k) n z := by
  obtain ⟨c, hcr, hb⟩ := Φ.reduceM hMS n hz hr
  refine Φ.of_local hMS n hcr (Φ.local_inj hMS n c hcr fun p => ?_) hb
  have hzero : ∀ x : (singularPair ℤ ({0}ᶜ : Set (Fin k → ℝ))).homology n, x = 0 := by
    intro x
    obtain ⟨d, hd, rfl⟩ := cl_surj (R := ℤ) ({0}ᶜ : Set (Fin k → ℝ)) n x
    exact local_vanish k (Module.finrank_fin_fun ℝ) n hn d hd
  have h1 := hzero (Φ.E_ hMS p n (cl ℤ (Φ.closedK p)ᶜ n c))
  exact (Φ.E_ hMS p n).injective (by rw [h1, map_zero])

/-- The cell of `p` as a chain of `X`. -/
def cellX (hMS : IsMorseSmale F) (p : CritIdx F k) : singularChain ℤ X k :=
  push ℤ k (incl Φ.Mset) (Φ.cellM hMS p)

theorem cellX_mem (hMS : IsMorseSmale F) (p : CritIdx F k) :
    Φ.cellX hMS p ∈ supp ℤ (level F (k+1)) k :=
  supp_mono (Φ.M_sub hMS) _ (push_val_mem Φ.Mset k _)

theorem lin_eq (hMS : IsMorseSmale F) [Fintype (CritIdx F k)] (a : CritIdx F k →₀ ℤ) :
    Finsupp.linearCombination ℤ (Φ.cellX hMS) a =
      push ℤ k (incl Φ.Mset) (∑ p, a p • Φ.cellM hMS p) := by
  have h : Finsupp.linearCombination ℤ (Φ.cellX hMS) a = ∑ p, a p • Φ.cellX hMS p := by
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype a (fun i c => c • Φ.cellX hMS i) (fun i => zero_smul ℤ _)
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_zsmul]
  rfl

theorem sum_rel (hMS : IsMorseSmale F) [Fintype (CritIdx F k)] (a : CritIdx F k → ℤ) :
    Rel ℤ Φ.lowA k (∑ p, a p • Φ.cellM hMS p) :=
  (cl_sum (A := Φ.lowA) Finset.univ (fun p => a p • Φ.cellM hMS p)
    (fun p _ => rel_smul (a p) (Φ.cellM_rel hMS p))).1

theorem sum_local (hMS : IsMorseSmale F) [Fintype (CritIdx F k)] (a : CritIdx F k → ℤ)
    (p' : CritIdx F k) :
    cl ℤ (Φ.closedK p')ᶜ k (∑ p, a p • Φ.cellM hMS p) =
      a p' • cl ℤ (Φ.closedK p')ᶜ k (Φ.cellM hMS p') := by
  have hr : ∀ p, Rel ℤ (Φ.closedK p')ᶜ k (Φ.cellM hMS p) := fun p =>
    rel_mono (Φ.lowA_sub hMS p') (Φ.cellM_rel hMS p)
  rw [(cl_sum (A := (Φ.closedK p')ᶜ) Finset.univ (fun p => a p • Φ.cellM hMS p)
    (fun p _ => rel_smul (a p) (hr p))).2]
  rw [Finset.sum_eq_single p']
  · exact (cl_smul (a p') (hr p')).trans (int_smul_eq_zsmul _ _ _)
  · intro p _ hp
    rw [cl_smul (a p) (hr p), Φ.cellM_other hMS p p' (Ne.symm hp)]
    exact (int_smul_eq_zsmul _ _ _).trans (smul_zero _)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem gen_on (hMS : IsMorseSmale F) {z : singularChain ℤ X k}
    (hz : z ∈ supp ℤ (level F (k+1)) k) (hr : Rel ℤ (level F k) k z) :
    ∃ a : CritIdx F k →₀ ℤ,
      Bnd (level F (k+1)) (level F k) k (z - Finsupp.linearCombination ℤ (Φ.cellX hMS) a) := by
  haveI := critIdx_finite hMS k
  haveI := Fintype.ofFinite (CritIdx F k)
  obtain ⟨c, hcr, hb⟩ := Φ.reduceM hMS k hz hr
  have hg : ∀ p, ∃ r : ℤ, r • Φ.E_ hMS p k (cl ℤ (Φ.closedK p)ᶜ k (Φ.cellM hMS p)) =
      Φ.E_ hMS p k (cl ℤ (Φ.closedK p)ᶜ k c) := fun p => (Φ.cellM_gen hMS p).surjective _
  choose a ha using hg
  refine ⟨Finsupp.equivFunOnFinite.symm a, ?_⟩
  set s := ∑ p, a p • Φ.cellM hMS p with hs
  have hsr : Rel ℤ Φ.lowA k s := Φ.sum_rel hMS a
  have hd : Rel ℤ Φ.lowA k (c - s) := by
    have := rel_add hcr (rel_smul (-1 : ℤ) hsr)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have h0 : cl ℤ Φ.lowA k (c - s) = 0 := by
    refine Φ.local_inj hMS k (c - s) hd fun p => ?_
    have h1 : Rel ℤ (Φ.closedK p)ᶜ k (c - s) := rel_mono (Φ.lowA_sub hMS p) hd
    have h2 := cl_add h1 (rel_mono (Φ.lowA_sub hMS p) hsr)
    rw [sub_add_cancel] at h2
    have h3 : cl ℤ (Φ.closedK p)ᶜ k c = cl ℤ (Φ.closedK p)ᶜ k s := by
      refine (Φ.E_ hMS p k).injective ?_
      rw [hs, Φ.sum_local hMS a p, map_zsmul]
      exact (ha p).symm
    rw [h3] at h2
    exact (self_eq_add_left.mp h2)
  refine Φ.of_local hMS k hd h0 ?_
  have e : z - Finsupp.linearCombination ℤ (Φ.cellX hMS) (Finsupp.equivFunOnFinite.symm a) -
      push ℤ k (incl Φ.Mset) (c - s) = z - push ℤ k (incl Φ.Mset) c := by
    rw [Φ.lin_eq hMS, map_sub]
    have : ∑ p, (Finsupp.equivFunOnFinite.symm a) p • Φ.cellM hMS p = s := rfl
    rw [this]
    abel
  rw [e]
  exact hb

theorem indep (hMS : IsMorseSmale F) (a : CritIdx F k →₀ ℤ)
    (h : Bnd (level F (k+1)) (level F k) k (Finsupp.linearCombination ℤ (Φ.cellX hMS) a)) :
    a = 0 := by
  haveI := critIdx_finite hMS k
  haveI := Fintype.ofFinite (CritIdx F k)
  set s := ∑ p, a p • Φ.cellM hMS p with hs
  have hsr : Rel ℤ Φ.lowA k s := Φ.sum_rel hMS a
  have hlin : Finsupp.linearCombination ℤ (Φ.cellX hMS) a = push ℤ k (incl Φ.Mset) s :=
    Φ.lin_eq hMS a
  rw [hlin] at h
  obtain ⟨b, hb, w, hw, he⟩ := h
  obtain ⟨T, hT, hTb⟩ := Φ.compress hMS (k+1) hb
  have hf : Bnd Φ.Mset (level F k) k
      (push ℤ k (incl Φ.Mset) s - push ℤ k (dmapC F T) (push ℤ k (incl Φ.Mset) s)) :=
    flow_bnd (Z := Φ.Mset) (A := level F k) (fun t ht x hx => Φ.M_flow hMS ht hx)
      (fun t _ x hx => level_flow hx t) hT k _ (push_val_mem Φ.Mset k s)
      ((rel_val (Z := Φ.Mset) (level F k) k s).mp hsr)
  have hg : Bnd Φ.Mset (level F k) k
      (push ℤ k (dmapC F T) (push ℤ k (incl Φ.Mset) s)) := by
    refine ⟨push ℤ (k+1) (dmapC F T) b, hTb, push ℤ k (dmapC F T) w,
      push_supp (dmapC F T) (A := level F k) (B := level F k) (fun x hx => level_flow hx T) hw, ?_⟩
    rw [he, map_add, push_bd]
  have htot := hf.add hg
  rw [sub_add_cancel] at htot
  have h0 : cl ℤ Φ.lowA k s = 0 := (bnd_val (Z := Φ.Mset) (A := level F k) k s hsr).mpr htot
  refine Finsupp.ext fun p => ?_
  have h1 := cl_zero_mono (Φ.lowA_sub hMS p) hsr h0
  rw [hs, Φ.sum_local hMS a p] at h1
  have h2 := congrArg (Φ.E_ hMS p k) h1
  rw [map_zsmul, map_zero] at h2
  have h3 := (Φ.cellM_gen hMS p).injective (a₁ := a p) (a₂ := 0) (by
    show a p • _ = (0 : ℤ) • _
    rw [zero_smul]
    exact h2)
  rw [h3, Finsupp.zero_apply]

end Frame

/-! ## The filtration -/

section Filtration

variable {I A : Type} (lab : I → X × A) (e : I ≃ ↥(criticalLocus E f))
  (hlab : ∀ i, (lab i).1 = (e i).val)

/-- The critical points of index `k` through the labelling. -/
def idx (k : ℕ) : {i : I // vertexIndex E f lab i = (k : ℤ)} ≃ CritIdx F k where
  toFun i := ⟨(lab i.1).1, by rw [hlab]; exact (e i.1).2, by
    have h := i.2
    unfold vertexIndex at h
    exact_mod_cast h⟩
  invFun p := ⟨e.symm ⟨p.1, p.2.1⟩, by
    unfold vertexIndex
    rw [hlab, e.apply_symm_apply]
    exact_mod_cast p.2.2⟩
  left_inv i := by
    refine Subtype.ext ?_
    show e.symm _ = i.1
    rw [e.symm_apply_eq]
    exact Subtype.ext (hlab i.1)
  right_inv p := by
    refine Subtype.ext ?_
    show (lab (e.symm ⟨p.1, p.2.1⟩)).1 = p.1
    rw [hlab, e.apply_symm_apply]

theorem supp_empty (n : ℕ) : supp ℤ (∅ : Set X) n = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  have h := (Finsupp.mem_supported ℤ (show C(Pt n, X) →₀ ℤ from x)).mp hx
  have h0 : (show C(Pt n, X) →₀ ℤ from x).support = ∅ := by
    refine Finset.eq_empty_of_forall_not_mem fun σ hσ => ?_
    obtain ⟨t⟩ := pt_nonempty n
    exact (h hσ) ⟨t, rfl⟩
  exact Finsupp.support_eq_empty.mp h0

theorem supp_univ_top (n : ℕ) : supp ℤ (univ : Set X) n = ⊤ := by
  refine (Submodule.eq_top_iff').mpr fun x => ?_
  exact (Finsupp.mem_supported ℤ (show C(Pt n, X) →₀ ℤ from x)).mpr fun σ _ => subset_univ _

variable [FiniteDimensional ℝ E]

/-- The cell filtration of the singular chains of `X`. -/
def filtration (hMS : IsMorseSmale F) :
    CellFiltration (Comparison.chains X ℤ) (vertexIndex E f lab) where
  top := Module.finrank ℝ E
  F k n := supp ℤ (level F k) n
  mono k n := supp_mono (level_mono (Nat.le_succ k)) n
  bot n := by
    show supp ℤ (level F 0) n = ⊥
    rw [level_zero]
    exact supp_empty n
  full n := by
    show supp ℤ (level F (Module.finrank ℝ E + 1)) n = ⊤
    rw [level_top hMS (fun p hp => index_le hMS hp)]
    exact supp_univ_top n
  d_mem k n x hx := bd_mem_supp ℤ hx
  cell k p := (frame hMS k).cellX hMS (idx lab e hlab k p)
  cell_mem k p := (frame hMS k).cellX_mem hMS _
  cell_cycle k p := by
    set Φ := frame hMS (k+1) with hΦ
    set q := idx (F := F) lab e hlab (k+1) p
    have h := (rel_succ _ _ _).mp (Φ.cellM_rel hMS q)
    have h2 : bd ℤ k (Φ.cellX hMS q) = push ℤ k (incl Φ.Mset) (bd ℤ k (Φ.cellM hMS q)) :=
      push_bd ℤ k (incl Φ.Mset) (Φ.cellM hMS q)
    show bd ℤ k (Φ.cellX hMS q) ∈ supp ℤ (level F (k+1)) k
    rw [h2]
    exact push_supp (incl Φ.Mset) (A := Φ.lowA) (B := level F (k+1)) (fun y hy => hy) h
  generate k n z hz hd := by
    have hr : Rel ℤ (level F k) n z := by
      cases n with
      | zero => exact rel_zero _ _
      | succ m => exact (rel_succ _ _ _).mpr hd
    by_cases hn : n = k
    · subst hn
      obtain ⟨a, b, hb, w, hw, he⟩ := (frame hMS n).gen_on hMS hz hr
      refine ⟨Finsupp.equivMapDomain (idx lab e hlab n).symm a, b, hb, w, hw,
        fun h => absurd rfl h, ?_⟩
      have hlin : Finsupp.linearCombination ℤ
          (fun p => (frame hMS n).cellX hMS (idx lab e hlab n p))
          (Finsupp.equivMapDomain (idx lab e hlab n).symm a) =
          Finsupp.linearCombination ℤ ((frame hMS n).cellX hMS) a := by
        rw [Finsupp.linearCombination_equivMapDomain]
        congr 2
        funext p
        show (frame hMS n).cellX hMS (idx lab e hlab n ((idx lab e hlab n).symm p)) = _
        rw [Equiv.apply_symm_apply]
      show z = Finsupp.linearCombination ℤ
          (fun p => (frame hMS n).cellX hMS (idx lab e hlab n p))
          (Finsupp.equivMapDomain (idx lab e hlab n).symm a) + bd ℤ n b + w
      rw [hlin, add_assoc, ← he]
      abel
    · obtain ⟨b, hb, w, hw, he⟩ := (frame hMS k).gen_off hMS n hn hz hr
      refine ⟨0, b, hb, w, hw, fun _ => rfl, ?_⟩
      rw [map_zero, zero_add]
      exact he
  independent k a b hb w hw h := by
    have h1 : Finsupp.linearCombination ℤ ((frame hMS k).cellX hMS)
        (Finsupp.equivMapDomain (idx lab e hlab k) a) =
        Finsupp.linearCombination ℤ
          (fun p => (frame hMS k).cellX hMS (idx lab e hlab k p)) a := by
      rw [Finsupp.linearCombination_equivMapDomain]
      rfl
    have h2 := (frame hMS k).indep hMS (Finsupp.equivMapDomain (idx lab e hlab k) a)
      ⟨b, hb, w, hw, h1.trans h⟩
    refine Finsupp.ext fun p => ?_
    have h3 := DFunLike.congr_fun h2 (idx lab e hlab k p)
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at h3
    exact h3

end Filtration

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
