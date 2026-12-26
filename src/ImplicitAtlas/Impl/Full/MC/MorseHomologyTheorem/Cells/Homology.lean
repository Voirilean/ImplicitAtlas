import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Cell

/-!
# The relative homology of consecutive levels of the descending flow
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

/-! ## Boundaries in a pair of subspaces -/

section Pair

variable {X : Type} [TopologicalSpace X]

/-- `z` is a boundary of the pair `(Y, A)`. -/
def Bnd (Y A : Set X) (n : ℕ) (z : singularChain ℤ X n) : Prop :=
  ∃ b ∈ supp ℤ Y (n+1), ∃ w ∈ supp ℤ A n, z = bd ℤ n b + w

theorem Bnd.zero (Y A : Set X) (n : ℕ) : Bnd Y A n 0 :=
  ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by rw [map_zero, add_zero]⟩

theorem Bnd.add {Y A : Set X} {n : ℕ} {z z' : singularChain ℤ X n} (h : Bnd Y A n z)
    (h' : Bnd Y A n z') : Bnd Y A n (z + z') := by
  obtain ⟨b, hb, w, hw, rfl⟩ := h
  obtain ⟨b', hb', w', hw', rfl⟩ := h'
  refine ⟨b + b', Submodule.add_mem _ hb hb', w + w', Submodule.add_mem _ hw hw', ?_⟩
  rw [map_add]
  abel

theorem Bnd.mono {Y Y' A A' : Set X} (hY : Y ⊆ Y') (hA : A ⊆ A') {n : ℕ}
    {z : singularChain ℤ X n} (h : Bnd Y A n z) : Bnd Y' A' n z := by
  obtain ⟨b, hb, w, hw, rfl⟩ := h
  exact ⟨b, supp_mono hY _ hb, w, supp_mono hA _ hw, rfl⟩

theorem push_val_mem (Z : Set X) (n : ℕ) (c : singularChain ℤ Z n) :
    push ℤ n (incl Z) c ∈ supp ℤ Z n := push_mem_supp ℤ Z n c

theorem lift_val {Z : Set X} {n : ℕ} {z : singularChain ℤ X n} (hz : z ∈ supp ℤ Z n) :
    ∃ z' : singularChain ℤ Z n, push ℤ n (incl Z) z' = z := supp_le_range ℤ Z n hz

theorem push_incl_injective (Z : Set X) (n : ℕ) : Function.Injective (push ℤ n (incl Z)) :=
  push_inj (incl Z) Subtype.val_injective n

theorem rel_val {Z : Set X} (A : Set X) (n : ℕ) (z' : singularChain ℤ Z n) :
    Rel ℤ (Subtype.val ⁻¹' A : Set Z) n z' ↔ Rel ℤ A n (push ℤ n (incl Z) z') := by
  cases n with
  | zero => exact iff_of_true (rel_zero _ _) (rel_zero _ _)
  | succ n =>
    rw [rel_succ, rel_succ, push_bd]
    constructor
    · intro h
      exact push_supp (incl Z) (A := (Subtype.val ⁻¹' A : Set Z)) (B := A) (fun _ h => h) h
    · intro h
      exact supp_reflect ℤ Z A n _ h

theorem bnd_val {Z A : Set X} (n : ℕ) (z' : singularChain ℤ Z n)
    (hz : Rel ℤ (Subtype.val ⁻¹' A : Set Z) n z') :
    cl ℤ (Subtype.val ⁻¹' A : Set Z) n z' = 0 ↔ Bnd Z A n (push ℤ n (incl Z) z') := by
  rw [cl_eq_zero_iff hz]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨push ℤ (n+1) (incl Z) q, push_val_mem Z _ q, push ℤ n (incl Z) (z' - bd ℤ n q),
      push_supp (incl Z) (A := (Subtype.val ⁻¹' A : Set Z)) (B := A) (fun _ h => h) hq, ?_⟩
    rw [map_sub, push_bd]
    abel
  · rintro ⟨b, hb, w, hw, he⟩
    obtain ⟨b', rfl⟩ := lift_val hb
    refine ⟨b', supp_reflect ℤ Z A n _ ?_⟩
    have : push ℤ n (incl Z) (z' - bd ℤ n b') = w := by
      rw [map_sub, he, push_bd]
      abel
    rw [this]
    exact hw

theorem pm_self_id (A : Set X) (h : MapsTo (ContinuousMap.id X) A A) (n : ℕ)
    (x : (singularPair ℤ A).homology n) : pm A A (ContinuousMap.id X) h n x = x := by
  obtain ⟨c, hc, rfl⟩ := cl_surj (R := ℤ) A n x
  rw [(pm_cl (R := ℤ) (ContinuousMap.id X) h hc).2, push_id]

end Pair

theorem supp_preimage {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z))
    (hg : Function.Injective g) (A : Set Z) (n : ℕ) (c : singularChain ℤ Y n)
    (h : push ℤ n g c ∈ supp ℤ A n) : c ∈ supp ℤ (g ⁻¹' A) n := by
  have hinj : Function.Injective fun τ : C(Pt n, Y) => g.comp τ := fun a b hab =>
    ContinuousMap.ext fun t => hg (DFunLike.congr_fun hab t)
  refine (Finsupp.mem_supported ℤ _).mpr fun σ hσ => ?_
  have h1 : (Finsupp.mapDomain (fun τ : C(Pt n, Y) => g.comp τ) c) (g.comp σ) =
      (show C(Pt n, Y) →₀ ℤ from c) σ := Finsupp.mapDomain_apply hinj _ σ
  have h2 : g.comp σ ∈ (show C(Pt n, Z) →₀ ℤ from push ℤ n g c).support := by
    rw [push_eq_mapDomain, Finsupp.mem_support_iff]
    erw [h1]
    exact Finsupp.mem_support_iff.mp hσ
  have h3 := (Finsupp.mem_supported ℤ _).mp h h2
  rintro _ ⟨t, rfl⟩
  exact h3 ⟨t, rfl⟩

/-! ## Flows and boundaries -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

/-- The time `T` map of the descending flow. -/
def dmapC (F : GradientFlow J f) (T : ℝ) : C(X, X) :=
  ⟨dflow F T, (continuous_dflow F).comp (continuous_const.prod_mk continuous_id)⟩

theorem flow_bnd {Z A : Set X} (hZ : ∀ t, 0 ≤ t → ∀ x ∈ Z, dflow F t x ∈ Z)
    (hA : ∀ t, 0 ≤ t → ∀ x ∈ A, dflow F t x ∈ A) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (z : singularChain ℤ X n) (hz : z ∈ supp ℤ Z n) (hr : Rel ℤ A n z) :
    Bnd Z A n (z - push ℤ n (dmapC F T) z) := by
  obtain ⟨z', rfl⟩ := lift_val hz
  have hr' := (rel_val A n z').mpr hr
  set P : Set Z := Subtype.val ⁻¹' A with hP
  let H : C(Z × unitInterval, Z) :=
    ⟨fun y => ⟨dflow F (y.2.1 * T) y.1.1, hZ _ (mul_nonneg y.2.2.1 hT) _ y.1.2⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_dflow F).comp
        (((continuous_subtype_val.comp continuous_snd).mul continuous_const).prod_mk
          (continuous_subtype_val.comp continuous_fst))⟩
  let g : C(Z, Z) := ⟨fun y => ⟨dflow F T y.1, hZ T hT _ y.2⟩,
    ((dmapC F T).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hid : MapsTo (ContinuousMap.id Z) P P := fun _ h => h
  have hg : MapsTo g P P := fun y hy => hA T hT _ hy
  have key := pm_homotopy (X := Z) (Y := Z) P P n H (ContinuousMap.id Z) g
    (fun y => Subtype.ext (by
      show y.1 = dflow F (((0 : unitInterval) : ℝ) * T) y.1
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, dflow_zero]))
    (fun y => Subtype.ext (by
      show dflow F T y.1 = dflow F (((1 : unitInterval) : ℝ) * T) y.1
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul]))
    (fun y hy s => hA _ (mul_nonneg s.2.1 hT) _ hy) hid hg (cl ℤ P n z')
  obtain ⟨hgr, hge⟩ := pm_cl (R := ℤ) g hg hr'
  rw [pm_self_id, hge] at key
  have hsub : Rel ℤ P n (z' - push ℤ n g z') := by
    have := rel_add hr' (rel_smul (-1 : ℤ) hgr)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have h0 : cl ℤ P n (z' - push ℤ n g z') = 0 := by
    have h1 := cl_add hsub hgr
    rw [sub_add_cancel, ← key] at h1
    exact (self_eq_add_left.mp h1)
  have hb := (bnd_val (Z := Z) (A := A) n _ hsub).mp h0
  have e : push ℤ n (incl Z) (push ℤ n g z') = push ℤ n (dmapC F T) (push ℤ n (incl Z) z') := by
    rw [← push_comp, ← push_comp]
    rfl
  rwa [map_sub, e] at hb

/-! ## The frame at a given index -/

/-- The critical points of index `k`. -/
abbrev CritIdx (F : GradientFlow J f) (k : ℕ) : Type :=
  {p : X // p ∈ criticalLocus E f ∧ morseIndex E f p = k}

/-- Separated standard neighbourhoods of the critical points of index `k`. -/
structure Frame (F : GradientFlow J f) (k : ℕ) where
  W : CritIdx F k → Set X
  disj : ∀ p p', p ≠ p' → Disjoint (W p) (W p')
  sub : ∀ p, W p ⊆ level F (k+1)
  off : ∀ p p', p ≠ p' → Disjoint (W p) (unstable F p'.1)
  std : ∀ p, Std F p.1 k (Module.finrank ℝ E - k) (W p)
  q : AffineBasis (Fin (k+1)) ℝ (Fin k → ℝ)
  hq : ∀ i, 0 < q.coord i 0

theorem critIdx_finite (hMS : IsMorseSmale F) (k : ℕ) : Finite (CritIdx F k) := by
  have h := basics F hMS
  have : {p : X | p ∈ criticalLocus E f ∧ morseIndex E f p = k}.Finite :=
    h.hfin.subset fun p hp => hp.1
  exact this.to_subtype

theorem exists_frame (hMS : IsMorseSmale F) (k : ℕ) : Nonempty (Frame F k) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.finite
  have hB := basics F hMS
  obtain ⟨U, hU, hUd⟩ := hB.hfin.t2_separation
  haveI := critIdx_finite hMS k
  let W : CritIdx F k → Set X := fun p =>
    U p.1 ∩ level F (k+1) ∩ ⋂ p' : {p' : CritIdx F k // p' ≠ p},
      (closure (unstable F p'.1.1))ᶜ
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    ((hU p.1).2.inter (isOpen_level hMS _)).inter
      (isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl)
  have hpW : ∀ p : CritIdx F k, p.1 ∈ W p := by
    intro p
    have hpu := crit_unstable hB p.2.1
    refine ⟨⟨(hU p.1).1, p.1, p.2.1, by rw [p.2.2]; omega, hpu⟩, mem_iInter.mpr fun p' h => ?_⟩
    obtain ⟨C, hC, hCe⟩ := closed_ascending hMS p'.1.2.1
    rw [p'.1.2.2] at hCe
    have hsub : unstable F p'.1.1 ⊆ C := fun x hx => (hCe.symm.subset hx).1
    have h1 : p.1 ∈ C ∩ level F (k+1) :=
      ⟨closure_minimal hsub hC h, p.1, p.2.1, by rw [p.2.2]; omega, hpu⟩
    rw [hCe] at h1
    exact p'.2 (Subtype.ext (unstable_unique hB h1 hpu))
  have hWc : ∀ p : CritIdx F k, closure (W p) ∩ criticalLocus E f ⊆ {p.1} := by
    rintro p y ⟨hy, hyc⟩
    by_contra hne
    have hne' : p.1 ≠ y := fun h => hne h.symm
    have hdis : Disjoint (U y) (U p.1) := hUd hyc p.2.1 hne'.symm
    have hy' : y ∈ closure (U p.1) :=
      closure_mono (inter_subset_left.trans inter_subset_left) hy
    exact Set.disjoint_left.mp (hdis.closure_right (hU y).2) (hU y).1 hy'
  have hstd : ∀ p : CritIdx F k, Nonempty (Std F p.1 k (Module.finrank ℝ E - k) (W p)) := by
    intro p
    have hle := index_le hMS p.2.1
    rw [p.2.2] at hle
    exact exists_std hMS p.2.1 k _ p.2.2 (by omega) (W p) (hWo p) (hpW p) (hWc p)
  obtain ⟨q, -, hq⟩ := exists_basis_around (E := Fin k → ℝ) (n := k) (Module.finrank_fin_fun ℝ)
    0 1 one_pos
  refine ⟨⟨W, fun p p' h => ?_, fun p => inter_subset_left.trans inter_subset_right,
    fun p p' h => ?_, fun p => (hstd p).some, q, fun i => by rw [hq i]; positivity⟩⟩
  · exact (hUd p.2.1 p'.2.1 fun e => h (Subtype.ext e)).mono
      (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  · refine Set.disjoint_left.mpr fun x hx hu => ?_
    have := mem_iInter.mp hx.2 ⟨p', h.symm⟩
    exact this (subset_closure hu)

namespace Frame

variable {k : ℕ} (Φ : Frame F k)

/-- The union of the lower level and the standard neighbourhoods. -/
def Mset : Set X := level F k ∪ ⋃ p, (Φ.std p).B

theorem B_sub_M (p : CritIdx F k) : (Φ.std p).B ⊆ Φ.Mset :=
  (subset_iUnion (fun p => (Φ.std p).B) p).trans subset_union_right

theorem B_split (p : CritIdx F k) {y : X} (hy : y ∈ (Φ.std p).B) :
    y ∈ unstable F p.1 ∨ y ∈ level F k := by
  have hW := (Φ.std p).B_sub hy
  obtain ⟨p', hp', hlt, hu⟩ := Φ.sub p hW
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
  · exact Or.inr ⟨p', hp', h, hu⟩
  · by_cases hne : p = ⟨p', hp', h⟩
    · subst hne
      exact Or.inl hu
    · exact absurd hu (Set.disjoint_left.mp (Φ.off p ⟨p', hp', h⟩ hne) hW)

theorem M_sub (hMS : IsMorseSmale F) : Φ.Mset ⊆ level F (k+1) := by
  refine union_subset (level_mono (Nat.le_succ k)) (iUnion_subset fun p => ?_)
  exact (Φ.std p).B_sub.trans (Φ.sub p)

theorem M_flow (hMS : IsMorseSmale F) {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ Φ.Mset) :
    dflow F t x ∈ Φ.Mset := by
  rcases hx with hx | hx
  · exact Or.inl (level_flow hx t)
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  rcases Φ.B_split p hp with h | h
  · exact Φ.B_sub_M p ((Φ.std p).B_flow hMS hp h ht)
  · exact Or.inl (level_flow h t)

theorem ascending_M (hMS : IsMorseSmale F) (p : CritIdx F k) {y : X} (hy : y ∈ Φ.Mset)
    (hu : y ∈ unstable F p.1) : y ∈ (Φ.std p).B := by
  haveI := M.hausdorff
  have hB := basics F hMS
  rcases hy with hy | hy
  · exact absurd hy (not_mem_level hB hu (le_of_eq p.2.2.symm))
  obtain ⟨p', hp'⟩ := mem_iUnion.mp hy
  by_cases h : p' = p
  · exact h ▸ hp'
  · exact absurd hu (Set.disjoint_left.mp (Φ.off p' p h) ((Φ.std p').B_sub hp'))

/-- A point of `M` outside every ascending set lies in the lower level. -/
theorem level_iff (hMS : IsMorseSmale F) {y : X} (hy : y ∈ Φ.Mset) :
    y ∈ level F k ↔ ∀ p : CritIdx F k, y ∉ unstable F p.1 := by
  haveI := M.hausdorff
  have hB := basics F hMS
  constructor
  · intro h p hu
    exact not_mem_level hB hu (le_of_eq p.2.2.symm) h
  · intro h
    rcases hy with hy | hy
    · exact hy
    obtain ⟨p, hp⟩ := mem_iUnion.mp hy
    exact (Φ.B_split p hp).resolve_left (h p)

/-! ### The local isomorphisms -/

def closedK (p : CritIdx F k) : Set Φ.Mset := Subtype.val ⁻¹' unstable F p.1

def lowA : Set Φ.Mset := Subtype.val ⁻¹' level F k

theorem closedK_closed (hMS : IsMorseSmale F) (p : CritIdx F k) : IsClosed (Φ.closedK p) := by
  obtain ⟨C, hC, hCe⟩ := closed_ascending hMS p.2.1
  rw [p.2.2] at hCe
  have e : Φ.closedK p = Subtype.val ⁻¹' C := by
    ext y
    constructor
    · intro h
      exact (hCe.symm.subset h).1
    · intro h
      exact hCe.subset ⟨h, Φ.M_sub hMS y.2⟩
  rw [e]
  exact hC.preimage continuous_subtype_val

theorem iUnion_closedK (hMS : IsMorseSmale F) : (⋃ p, Φ.closedK p)ᶜ = Φ.lowA := by
  ext y
  rw [mem_compl_iff, mem_iUnion, not_exists]
  exact (Φ.level_iff hMS y.2).symm

theorem lowA_sub (hMS : IsMorseSmale F) (p : CritIdx F k) : Φ.lowA ⊆ (Φ.closedK p)ᶜ := by
  rw [← Φ.iUnion_closedK hMS]
  exact compl_subset_compl.mpr (subset_iUnion (fun p => Φ.closedK p) p)

def inclB (p : CritIdx F k) : C((Φ.std p).B, Φ.Mset) :=
  ⟨Set.inclusion (Φ.B_sub_M p), continuous_inclusion _⟩

def offB (p : CritIdx F k) : Set (Φ.std p).B := Subtype.val ⁻¹' (unstable F p.1)ᶜ

/-- The transverse coordinate. -/
def Gmap (p : CritIdx F k) : C((Φ.std p).B, Fin k → ℝ) :=
  ⟨fun y => ((Φ.std p).C.e y.1).1,
    continuous_fst.comp ((Φ.std p).C.e.continuousOn.comp_continuous continuous_subtype_val
      fun y => y.2.1)⟩

theorem Gmap_maps (p : CritIdx F k) : MapsTo (Φ.Gmap p) (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) := by
  intro y hy h
  exact hy (((Φ.std p).C.unst y.1 y.2.1).mpr h)

theorem inclB_maps (p : CritIdx F k) : MapsTo (Φ.inclB p) (Φ.offB p) (Φ.closedK p)ᶜ :=
  fun _ hy => hy

theorem openB (hMS : IsMorseSmale F) (p : CritIdx F k) : IsOpen (Φ.std p).B :=
  (Φ.std p).B_open (basics F hMS).smooth.continuous

theorem inclB_emb (hMS : IsMorseSmale F) (p : CritIdx F k) :
    Topology.IsOpenEmbedding (Φ.inclB p) := by
  refine ⟨Topology.IsEmbedding.inclusion (Φ.B_sub_M p), ?_⟩
  have e : range (Φ.inclB p) = Subtype.val ⁻¹' (Φ.std p).B := range_inclusion (Φ.B_sub_M p)
  rw [e]
  exact (Φ.openB hMS p).preimage continuous_subtype_val

theorem inclB_bij (hMS : IsMorseSmale F) (p : CritIdx F k) (n : ℕ) :
    Function.Bijective (pm (R := ℤ) (Φ.offB p) (Φ.closedK p)ᶜ (Φ.inclB p) (Φ.inclB_maps p) n) := by
  refine emb_bij (Φ.inclB p) (Φ.inclB_emb hMS p) (Φ.closedK p) (Φ.closedK_closed hMS p) ?_
    (Φ.offB p) rfl (Φ.inclB_maps p) n
  intro y hy
  exact ⟨⟨y.1, Φ.ascending_M hMS p y.2 hy⟩, rfl⟩

theorem Gmap_bij (hMS : IsMorseSmale F) (p : CritIdx F k) (n : ℕ) :
    Function.Bijective (pm (R := ℤ) (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) (Φ.Gmap p)
      (Φ.Gmap_maps p) n) := by
  set S := Φ.std p with hS
  set D : Set (Fin k → ℝ) := ball 0 S.ρ with hD
  have hGD : ∀ y : S.B, (S.C.e y.1).1 ∈ D := fun y => y.2.2.1
  have hmem : ∀ z : Model k (Module.finrank ℝ E - k), z.1 ∈ D → z.2 ∈ S.Kset →
      z ∈ S.C.e.target ∧ S.C.e.symm z ∈ S.B := by
    intro z h1 h2
    have hz : ‖z‖ ≤ S.ρ := by
      rw [Prod.norm_def]
      exact max_le (mem_ball_zero_iff.mp h1).le h2.1.le
    have ht := (S.box z hz).1
    refine ⟨ht, S.C.e.map_target ht, ?_⟩
    rw [mem_preimage, S.C.e.right_inv ht]
    exact ⟨h1, h2⟩
  let G' : C(S.B, D) := ⟨fun y => ⟨(S.C.e y.1).1, hGD y⟩, (Φ.Gmap p).continuous.subtype_mk _⟩
  have hsB : ∀ a : D, ((a.1, 0) : Model k (Module.finrank ℝ E - k)) ∈ S.C.e.target ∧
      S.C.e.symm (a.1, 0) ∈ S.B := fun a => hmem _ a.2 S.Kset_zero
  let s : C(D, S.B) := ⟨fun a => ⟨S.C.e.symm (a.1, 0), (hsB a).2⟩, by
    refine Continuous.subtype_mk ?_ _
    exact S.C.e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prod_mk continuous_const) fun a => (hsB a).1⟩
  set Q : Set D := Subtype.val ⁻¹' ({0}ᶜ : Set (Fin k → ℝ)) with hQ
  have hG' : MapsTo G' (Φ.offB p) Q := fun y hy => Φ.Gmap_maps p hy
  have hs : MapsTo s Q (Φ.offB p) := by
    intro a ha hu
    have h1 := (S.C.unst _ (hsB a).2.1).mp hu
    rw [S.C.e.right_inv (hsB a).1] at h1
    exact ha h1
  have hH : ∀ (y : S.B) (t : unitInterval),
      S.C.e.symm ((S.C.e y.1).1, t.1 • (S.C.e y.1).2) ∈ S.B ∧
      ((S.C.e y.1).1, t.1 • (S.C.e y.1).2) ∈ S.C.e.target := fun y t => by
    have h := hmem ((S.C.e y.1).1, t.1 • (S.C.e y.1).2) (hGD y) (S.Kset_star y.2.2.2 t.2)
    exact ⟨h.2, h.1⟩
  let H : C(S.B × unitInterval, S.B) :=
    ⟨fun y => ⟨S.C.e.symm ((S.C.e y.1.1).1, y.2.1 • (S.C.e y.1.1).2),
      (hH y.1 y.2).1⟩, by
      refine Continuous.subtype_mk ?_ _
      have he : Continuous fun y : S.B × unitInterval => S.C.e y.1.1 :=
        S.C.e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
          fun y => y.1.2.1
      exact S.C.e.continuousOn_symm.comp_continuous
        ((continuous_fst.comp he).prod_mk
          ((continuous_subtype_val.comp continuous_snd).smul (continuous_snd.comp he)))
        fun y => (hH y.1 y.2).2⟩
  have hGs : G'.comp s = ContinuousMap.id D := by
    refine ContinuousMap.ext fun a => Subtype.ext ?_
    show (S.C.e (S.C.e.symm (a.1, 0))).1 = a.1
    rw [S.C.e.right_inv (hsB a).1]
  have h1 : ∀ x, pm (R := ℤ) (Φ.offB p) Q G' hG' n (pm Q (Φ.offB p) s hs n x) = x := by
    intro x
    rw [pm_comp]
    refine Eq.trans (pm_congr (R := ℤ) _ (ContinuousMap.id D) _ (fun _ h => h) hGs n x) ?_
    exact pm_self_id Q _ n x
  have h2 : ∀ x, pm (R := ℤ) Q (Φ.offB p) s hs n (pm (Φ.offB p) Q G' hG' n x) = x := by
    intro x
    rw [pm_comp]
    have h := pm_homotopy (X := S.B) (Y := S.B) (Φ.offB p) (Φ.offB p) n H (s.comp G')
      (ContinuousMap.id S.B) (fun y => by
        refine Subtype.ext ?_
        show S.C.e.symm ((S.C.e y.1).1, 0) =
          S.C.e.symm ((S.C.e y.1).1, ((0 : unitInterval) : ℝ) • (S.C.e y.1).2)
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul])
      (fun y => by
        refine Subtype.ext ?_
        show y.1 = S.C.e.symm ((S.C.e y.1).1, ((1 : unitInterval) : ℝ) • (S.C.e y.1).2)
        rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul, Prod.mk.eta,
          S.C.e.left_inv y.2.1])
      (fun y hy t hu => by
        have h3 := (S.C.unst _ (hH y t).1.1).mp hu
        rw [S.C.e.right_inv (hH y t).2] at h3
        exact hy ((S.C.unst y.1 y.2.1).mpr h3))
      (hs.comp hG') (fun _ h => h) x
    rw [h]
    exact pm_self_id (Φ.offB p) _ n x
  have hbij : Function.Bijective (pm (R := ℤ) (Φ.offB p) Q G' hG' n) :=
    Function.bijective_iff_has_inverse.mpr ⟨_, h2, h1⟩
  have hDo : Topology.IsOpenEmbedding (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl D) :=
    isOpen_ball.isOpenEmbedding_subtypeVal
  have hi : MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl D) Q ({0}ᶜ : Set (Fin k → ℝ)) :=
    fun _ h => h
  have hbij2 : Function.Bijective (pm (R := ℤ) Q ({0}ᶜ : Set (Fin k → ℝ))
      (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl D) hi n) := by
    refine emb_bij _ hDo {0} isClosed_singleton ?_ Q rfl hi n
    intro x hx
    rw [mem_singleton_iff] at hx
    exact ⟨⟨x, by rw [hx]; exact mem_ball_self S.ρ_pos⟩, rfl⟩
  have key : (pm (R := ℤ) (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) (Φ.Gmap p) (Φ.Gmap_maps p) n :
      _ → _) = (pm Q ({0}ᶜ : Set (Fin k → ℝ))
        (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl D) hi n) ∘ (pm (Φ.offB p) Q G' hG' n) := by
    funext x
    rw [Function.comp_apply, pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _
  rw [key]
  exact hbij2.comp hbij

/-- The local component at `p` of the relative homology of `(M, U_k)`. -/
def E_ (hMS : IsMorseSmale F) (p : CritIdx F k) (n : ℕ) :
    (singularPair ℤ (Φ.closedK p)ᶜ).homology n ≃+
      (singularPair ℤ ({0}ᶜ : Set (Fin k → ℝ))).homology n :=
  (AddEquiv.ofBijective (pm (R := ℤ) (Φ.offB p) (Φ.closedK p)ᶜ (Φ.inclB p) (Φ.inclB_maps p) n)
    (Φ.inclB_bij hMS p n)).symm.trans
  (AddEquiv.ofBijective (pm (R := ℤ) (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) (Φ.Gmap p)
    (Φ.Gmap_maps p) n) (Φ.Gmap_bij hMS p n))

theorem E_incl (hMS : IsMorseSmale F) (p : CritIdx F k) (n : ℕ)
    (x : (singularPair ℤ (Φ.offB p)).homology n) :
    Φ.E_ hMS p n (pm (Φ.offB p) (Φ.closedK p)ᶜ (Φ.inclB p) (Φ.inclB_maps p) n x) =
      pm (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) (Φ.Gmap p) (Φ.Gmap_maps p) n x := by
  have h1 : (AddEquiv.ofBijective (pm (R := ℤ) (Φ.offB p) (Φ.closedK p)ᶜ (Φ.inclB p)
      (Φ.inclB_maps p) n) (Φ.inclB_bij hMS p n)).symm
      (pm (Φ.offB p) (Φ.closedK p)ᶜ (Φ.inclB p) (Φ.inclB_maps p) n x) = x :=
    (AddEquiv.ofBijective (pm (R := ℤ) (Φ.offB p) (Φ.closedK p)ᶜ (Φ.inclB p)
      (Φ.inclB_maps p) n) (Φ.inclB_bij hMS p n)).symm_apply_apply x
  exact congrArg (pm (R := ℤ) (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) (Φ.Gmap p)
    (Φ.Gmap_maps p) n) h1

/-- A relative cycle of `(M, U_k)` all of whose local components vanish is a boundary. -/
theorem local_inj (hMS : IsMorseSmale F) (n : ℕ) (z : singularChain ℤ Φ.Mset n)
    (hz : Rel ℤ Φ.lowA n z) (h : ∀ p, cl ℤ (Φ.closedK p)ᶜ n z = 0) : cl ℤ Φ.lowA n z = 0 := by
  classical
  haveI := M.hausdorff
  haveI := critIdx_finite hMS k
  haveI := Fintype.ofFinite (CritIdx F k)
  have hA := Φ.iUnion_closedK hMS
  obtain ⟨w, hw, hwr, htot, hloc⟩ := finite_closed Φ.closedK (Φ.closedK_closed hMS)
    (fun p => (Subtype.val ⁻¹' (Φ.std p).B : Set Φ.Mset))
    (fun p => (Φ.openB hMS p).preimage continuous_subtype_val)
    (fun p p' hne => ((Φ.disj p p' hne).mono (Φ.std p).B_sub (Φ.std p').B_sub).preimage _)
    (fun p y hy => Φ.ascending_M hMS p y.2 hy) n z (by rw [hA]; exact hz)
  rw [hA] at hwr htot
  rw [htot]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h1 : cl ℤ (Φ.closedK p)ᶜ n (w p) = 0 := (hloc p).2.trans (h p)
  have h2 : w p ∈ supp ℤ (Φ.inclB p '' univ) n := by
    have e : Φ.inclB p '' univ = Subtype.val ⁻¹' (Φ.std p).B := by
      rw [image_univ]; exact range_inclusion (Φ.B_sub_M p)
    rw [e]; exact hw p
  obtain ⟨c, -, hc⟩ := lift_supp (R := ℤ) (Φ.inclB p) (Φ.inclB_emb hMS p).isEmbedding univ n _ h2
  have hcr : Rel ℤ (Φ.offB p) n c := by
    cases n with
    | zero => exact rel_zero _ _
    | succ j =>
      have h3 := (rel_succ _ _ _).mp (hwr p)
      rw [← hc, push_bd] at h3
      rw [rel_succ]
      have h9 := supp_preimage (Φ.inclB p) (Φ.inclB_emb hMS p).injective Φ.lowA j (bd ℤ j c) h3
      have h10 : (Φ.inclB p) ⁻¹' Φ.lowA ⊆ Φ.offB p := by
        intro y hy
        have hy' : (y : X) ∈ level F k := hy
        show (y : X) ∉ unstable F p.1
        intro hu
        exact not_mem_level (basics F hMS) hu (le_of_eq p.2.2.symm) hy'
      exact supp_mono h10 _ h9
  obtain ⟨hr', he'⟩ := pm_cl (R := ℤ) (Φ.inclB p) (Φ.inclB_maps p) hcr
  rw [hc] at he'
  rw [h1] at he'
  have h7 : cl ℤ (Φ.offB p) n c = 0 :=
    (Φ.inclB_bij hMS p n).injective (by rw [he', map_zero])
  obtain ⟨b, hb⟩ := (cl_eq_zero_iff hcr).mp h7
  rw [cl_eq_zero_iff (hwr p)]
  refine ⟨push ℤ (n+1) (Φ.inclB p) b, ?_⟩
  have h8 : push ℤ n (Φ.inclB p) (c - bd ℤ n b) ∈ supp ℤ Φ.lowA n := by
    refine push_supp (Φ.inclB p) (A := Φ.offB p) (B := Φ.lowA) (fun y hy => ?_) hb
    exact (Φ.B_split p y.2).resolve_left hy
  rwa [map_sub, hc, ← push_bd] at h8

/-! ### The cells -/

theorem cellPt_M (hMS : IsMorseSmale F) (p : CritIdx F k) (x : Fin k → ℝ) :
    (Φ.std p).cellPt Φ.q x ∈ Φ.Mset := by
  by_cases h : (Φ.std p).cellPt Φ.q x = p.1
  · rw [h]
    exact Φ.B_sub_M p (Φ.std p).mem_B
  · have := stable_sub_level hMS p.2.1 ((Φ.std p).cellPt_stable Φ.q Φ.hq x) h
    rw [p.2.2] at this
    exact Or.inl this

theorem cellPt_low (hMS : IsMorseSmale F) (p : CritIdx F k) {x : Fin k → ℝ}
    (h : (Φ.std p).cellPt Φ.q x ≠ p.1) : (Φ.std p).cellPt Φ.q x ∈ level F k := by
  have := stable_sub_level hMS p.2.1 ((Φ.std p).cellPt_stable Φ.q Φ.hq x) h
  rwa [p.2.2] at this

theorem cellPt_off (hMS : IsMorseSmale F) (p p' : CritIdx F k) {x : Fin k → ℝ}
    (h : (Φ.std p).cellPt Φ.q x ∈ unstable F p'.1) : p' = p ∧ x = 0 := by
  haveI := M.hausdorff
  have hB := basics F hMS
  by_cases h1 : (Φ.std p).cellPt Φ.q x = p.1
  · refine ⟨?_, ((Φ.std p).cellPt_eq_iff Φ.q Φ.hq x).mp h1⟩
    refine Subtype.ext (unstable_unique hB h ?_)
    rw [h1]
    exact crit_unstable hB p.2.1
  · exact absurd (Φ.cellPt_low hMS p h1) (not_mem_level hB h (le_of_eq p'.2.2.symm))

def thetaM (hMS : IsMorseSmale F) (p : CritIdx F k) : C(Fin k → ℝ, Φ.Mset) :=
  ⟨fun x => ⟨(Φ.std p).cellPt Φ.q x, Φ.cellPt_M hMS p x⟩,
    ((Φ.std p).cellPt_cont Φ.q Φ.hq).subtype_mk _⟩

/-- The descending cell of `p` as a chain of `M`. -/
def cellM (hMS : IsMorseSmale F) (p : CritIdx F k) : singularChain ℤ Φ.Mset k :=
  push ℤ k (Φ.thetaM hMS p) (single ℤ (affE Φ.q) 1)

theorem cellM_rel (hMS : IsMorseSmale F) (p : CritIdx F k) : Rel ℤ Φ.lowA k (Φ.cellM hMS p) := by
  have key : ∀ (m : ℕ) (b : AffineBasis (Fin (m+1)) ℝ (Fin k → ℝ)) (A : Set Φ.Mset),
      (∀ x : Fin k → ℝ, (∃ i, b.coord i x = 0) → (∀ i, 0 ≤ b.coord i x) →
        Φ.thetaM hMS p x ∈ A) → Rel ℤ A m (push ℤ m (Φ.thetaM hMS p) (single ℤ (affE b) 1)) := by
    intro m b A h
    cases m with
    | zero => exact rel_zero _ _
    | succ j =>
      rw [rel_succ, push_bd, bd_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [push_single]
      refine single_mem_supp ℤ ?_ 1
      rw [affE_comp_coface]
      rintro _ ⟨u, rfl⟩
      refine h _ ⟨i, face_coord b i u⟩ fun l => ?_
      rw [← affE_comp_coface]
      exact simplex_coord_nonneg b (coface j i u) l
  refine key k Φ.q Φ.lowA fun x ⟨i, hi⟩ hx => ?_
  have hg : gauge Φ.q x = 1 := gauge_eq_one_of_face Φ.q Φ.hq hx hi
  refine Φ.cellPt_low hMS p fun h => ?_
  have h1 := (Φ.std p).cellPt_level Φ.q Φ.hq hg
  rw [h] at h1
  exact (Φ.std p).c_lt.ne' h1

theorem cellM_other (hMS : IsMorseSmale F) (p p' : CritIdx F k) (h : p' ≠ p) :
    cl ℤ (Φ.closedK p')ᶜ k (Φ.cellM hMS p) = 0 := by
  have h1 : Φ.cellM hMS p ∈ supp ℤ (Φ.closedK p')ᶜ k := by
    refine push_supp (Φ.thetaM hMS p) (A := univ) (B := (Φ.closedK p')ᶜ) (fun x _ hu => ?_) ?_
    · exact h (Φ.cellPt_off hMS p p' hu).1
    · exact (Finsupp.mem_supported ℤ _).mpr fun _ _ => subset_univ _
  rw [cl_eq_zero_iff (rel_of_supp h1)]
  exact ⟨0, by rw [map_zero, sub_zero]; exact h1⟩

theorem cellM_gen (hMS : IsMorseSmale F) (p : CritIdx F k) :
    IsGen (Φ.E_ hMS p k (cl ℤ (Φ.closedK p)ᶜ k (Φ.cellM hMS p))) := by
  set S := Φ.std p with hS
  have hfr : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
  obtain ⟨hrel, hgen⟩ := local_gen Φ.q 0 Φ.hq
  have h0B : Φ.thetaM hMS p 0 ∈ (Subtype.val ⁻¹' S.B : Set Φ.Mset) := by
    show S.cellPt Φ.q 0 ∈ S.B
    rw [(S.cellPt_eq_iff Φ.q Φ.hq 0).mpr rfl]
    exact S.mem_B
  set Wd : Set (Fin k → ℝ) := (fun x => S.cellPt Φ.q x) ⁻¹' S.B ∩ {x | gauge Φ.q x < 1} with hWd
  have hWo : IsOpen Wd := ((Φ.openB hMS p).preimage (S.cellPt_cont Φ.q Φ.hq)).inter
    (isOpen_lt (gauge_cont Φ.q) continuous_const)
  have h0W : (0 : Fin k → ℝ) ∈ Wd := by
    refine ⟨h0B, ?_⟩
    show gauge Φ.q 0 < 1
    rw [gauge_zero Φ.q Φ.hq]; exact one_pos
  set j := ImplicitAtlas.Full.HA.Impl.LocalExcision.incl Wd with hj
  set Q : Set Wd := Subtype.val ⁻¹' ({0}ᶜ : Set (Fin k → ℝ)) with hQ
  have hjm : MapsTo j Q ({0}ᶜ : Set (Fin k → ℝ)) := fun _ h => h
  have hjb : Function.Bijective (pm (R := ℤ) Q ({0}ᶜ : Set (Fin k → ℝ)) j hjm k) := by
    refine emb_bij j hWo.isOpenEmbedding_subtypeVal {0} isClosed_singleton ?_ Q rfl hjm k
    intro x hx
    rw [mem_singleton_iff] at hx
    exact ⟨⟨x, hx ▸ h0W⟩, rfl⟩
  obtain ⟨u, hu⟩ := hjb.surjective (cl ℤ ({0}ᶜ : Set (Fin k → ℝ)) k (single ℤ (affE Φ.q) 1))
  obtain ⟨w0, hw0, rfl⟩ := cl_surj (R := ℤ) Q k u
  obtain ⟨hjr, hje⟩ := pm_cl (R := ℤ) j hjm hw0
  rw [hje] at hu
  have hsub : Rel ℤ ({0}ᶜ : Set (Fin k → ℝ)) k (single ℤ (affE Φ.q) 1 - push ℤ k j w0) := by
    have := rel_add hrel (rel_smul (-1 : ℤ) hjr)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have h0 : cl ℤ ({0}ᶜ : Set (Fin k → ℝ)) k (single ℤ (affE Φ.q) 1 - push ℤ k j w0) = 0 := by
    have h1 := cl_add hsub hjr
    rw [sub_add_cancel, hu] at h1
    exact self_eq_add_left.mp h1
  obtain ⟨r, hr⟩ := (cl_eq_zero_iff hsub).mp h0
  have hθW : ∀ x : Wd, S.cellPt Φ.q x.1 ∈ S.B := fun x => x.2.1
  let θW : C(Wd, S.B) := ⟨fun x => ⟨S.cellPt Φ.q x.1, hθW x⟩,
    ((S.cellPt_cont Φ.q Φ.hq).comp continuous_subtype_val).subtype_mk _⟩
  have hθm : MapsTo θW Q (Φ.offB p) := by
    intro x hx hu'
    exact hx (Φ.cellPt_off hMS p p hu').2
  obtain ⟨hθr, hθe⟩ := pm_cl (R := ℤ) θW hθm hw0
  obtain ⟨hir, hie⟩ := pm_cl (R := ℤ) (Φ.inclB p) (Φ.inclB_maps p) hθr
  have hcomp : push ℤ k (Φ.inclB p) (push ℤ k θW w0) =
      push ℤ k (Φ.thetaM hMS p) (push ℤ k j w0) := by
    rw [← push_comp, ← push_comp]
    rfl
  have hcell : cl ℤ (Φ.closedK p)ᶜ k (Φ.cellM hMS p) =
      cl ℤ (Φ.closedK p)ᶜ k (push ℤ k (Φ.inclB p) (push ℤ k θW w0)) := by
    have hcr : Rel ℤ (Φ.closedK p)ᶜ k (Φ.cellM hMS p) :=
      rel_mono (Φ.lowA_sub hMS p) (Φ.cellM_rel hMS p)
    have hd : Rel ℤ (Φ.closedK p)ᶜ k
        (Φ.cellM hMS p - push ℤ k (Φ.inclB p) (push ℤ k θW w0)) := by
      have := rel_add hcr (rel_smul (-1 : ℤ) hir)
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    have hz : cl ℤ (Φ.closedK p)ᶜ k
        (Φ.cellM hMS p - push ℤ k (Φ.inclB p) (push ℤ k θW w0)) = 0 := by
      rw [cl_eq_zero_iff hd]
      refine ⟨push ℤ (k+1) (Φ.thetaM hMS p) r, ?_⟩
      have h2 : push ℤ k (Φ.thetaM hMS p)
          (single ℤ (affE Φ.q) 1 - push ℤ k j w0 - bd ℤ k r) ∈ supp ℤ (Φ.closedK p)ᶜ k := by
        refine push_supp (Φ.thetaM hMS p) (A := ({0}ᶜ : Set (Fin k → ℝ))) (B := (Φ.closedK p)ᶜ)
          (fun x hx hu' => ?_) hr
        exact hx (Φ.cellPt_off hMS p p hu').2
      rw [map_sub, map_sub, ← push_bd, ← hcomp] at h2
      exact h2
    have h1 := cl_add hd hir
    rw [sub_add_cancel, hz, zero_add] at h1
    exact h1
  rw [hcell, ← hie, E_incl, ← hθe]
  have hfwd : MapsTo (S.star.homeo Φ.q Φ.hq) ({0}ᶜ : Set (Fin k → ℝ)) ({0}ᶜ : Set (Fin k → ℝ)) := by
    intro x hx h
    apply hx
    have h' : S.star.fwd Φ.q x = 0 := h
    have h1 := congrArg (S.star.bwd Φ.q) h'
    rw [S.star.bwd_fwd Φ.q Φ.hq, Star.bwd, smul_zero] at h1
    exact h1
  let h : C(Fin k → ℝ, Fin k → ℝ) := ⟨S.star.homeo Φ.q Φ.hq, (S.star.homeo Φ.q Φ.hq).continuous⟩
  have hhb : Function.Bijective (pm (R := ℤ) ({0}ᶜ : Set (Fin k → ℝ)) ({0}ᶜ : Set (Fin k → ℝ))
      h hfwd k) := by
    refine homeo_bij (R := ℤ) (S.star.homeo Φ.q Φ.hq) _ _ (fun x => ?_) hfwd k
    refine ⟨fun hx => hfwd hx, fun hx h0 => hx ?_⟩
    rw [mem_singleton_iff] at h0 ⊢
    show S.star.fwd Φ.q x = 0
    rw [h0, S.star.fwd_zero Φ.q Φ.hq]
  have hG : pm (Φ.offB p) ({0}ᶜ : Set (Fin k → ℝ)) (Φ.Gmap p) (Φ.Gmap_maps p) k
      (pm Q (Φ.offB p) θW hθm k (cl ℤ Q k w0)) =
      pm ({0}ᶜ : Set (Fin k → ℝ)) ({0}ᶜ : Set (Fin k → ℝ)) h hfwd k
        (cl ℤ ({0}ᶜ : Set (Fin k → ℝ)) k (single ℤ (affE Φ.q) 1)) := by
    rw [← hu, ← hje, pm_comp, pm_comp]
    refine pm_congr _ _ _ _ (ContinuousMap.ext fun x => ?_) _ _
    show (S.C.e (S.cellPt Φ.q x.1)).1 = S.star.fwd Φ.q x.1
    rw [S.e_cellPt Φ.q Φ.hq, clamp_of_le Φ.q (le_of_lt x.2.2)]
  rw [hG]
  exact hgen.map (AddMonoidHom.mk'
    (fun x => pm (R := ℤ) ({0}ᶜ : Set (Fin k → ℝ)) ({0}ᶜ : Set (Fin k → ℝ)) h hfwd k x)
    (fun a b => map_add _ a b)) hhb

end Frame

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
