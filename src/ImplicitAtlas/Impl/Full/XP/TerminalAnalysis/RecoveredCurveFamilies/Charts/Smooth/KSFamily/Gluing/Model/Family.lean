import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Charts
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

/-!
# The differential geometry of the warped product family

The total space `B × N` with the warped atlas is a complex manifold, the projection is a
holomorphic submersion, the marks are holomorphic sections and every fibre is its own
normalization.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

lemma manifold_of_transition {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace X] [ChartedSpace E X] {n : WithTop ℕ∞}
    (h : ∀ e ∈ atlas E X, ∀ e' ∈ atlas E X, ∀ z ∈ e.target, e.symm z ∈ e'.source →
      ContDiffAt 𝕜 n (fun w => e' (e.symm w)) z) : IsManifold 𝓘(𝕜, E) n X := by
  refine isManifold_of_contDiffOn 𝓘(𝕜, E) n X fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  intro z hz
  exact (h e he e' he' z hz.1 hz.2).contDiffWithinAt

/-- A holomorphic map is real differentiable with the same derivative. -/
lemma mfderiv_real {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) (v : E) :
    (show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) =
      (show E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x v) := by
  have h1 := h.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
    exact h.restrictScalars ℝ
  rw [h2.mfderiv]
  rfl

/-- The arithmetic genus of a connected node-free curve. -/
lemma genus_smooth (Γ : NodalCurve) [ConnectedSpace Γ.N] (h : Γ.nodes = ∅) :
    Γ.arithmeticGenus = ((Module.finrank ℚ (VFC.HQ 1 Γ.N) / 2 : ℕ) : ℤ) := by
  have hsub : Subsingleton (ConnectedComponents Γ.N) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  obtain ⟨x0⟩ : Nonempty Γ.N := inferInstance
  haveI : Unique (ConnectedComponents Γ.N) :=
    { default := ConnectedComponents.mk x0, uniq := fun a => Subsingleton.elim _ _ }
  have hu : (ConnectedComponents.mk ⁻¹' {(default : ConnectedComponents Γ.N)} : Set Γ.N) = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim (α := ConnectedComponents Γ.N) _ _
  have hg : Γ.componentGenus default = Module.finrank ℚ (VFC.HQ 1 Γ.N) / 2 :=
    congrArg (· / 2) (ImplicitAtlas.Full.WT.finrank_HQ_congr
      ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ Γ.N)))
  have h0 : Γ.numNodes = 0 := by
    unfold NodalCurve.numNodes
    rw [h, ncard_empty]
  have h1 : Γ.numComponents = 1 := Nat.card_unique
  unfold NodalCurve.arithmeticGenus
  rw [finsum_unique, hg, h0, h1]
  push_cast
  ring

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N] {m : ℕ} (S : Setup N m)

namespace Setup

lemma fst_mem (k : N ⊕ Fin m) (q : (Fin m → ℂ) × ℂ) (h : L m q ∈ (S.Th k).target) :
    q.1 ∈ S.B := by
  have hz : (L m).toHomeomorph.symm (L m q) = q := (L m).symm_apply_apply _
  have h' : (L m).toHomeomorph.symm (L m q) ∈ (S.th k).target := h
  rw [hz] at h'
  cases k with
  | inl x =>
    have := h'.1
    simpa only [cB, Opens.partialHomeomorphSubtypeCoe_target, SetLike.mem_coe] using this
  | inr i => exact h'.1.1

lemma tot_trans : ∀ e ∈ atlas (Fin (m + 1) → ℂ) (Tot S), ∀ e' ∈ atlas (Fin (m + 1) → ℂ) (Tot S),
    ∀ z ∈ e.target, e.symm z ∈ e'.source → ContDiffAt ℂ ω (fun w => e' (e.symm w)) z := by
  rintro e ⟨k, rfl⟩ e' ⟨k', rfl⟩ z hz hy
  obtain ⟨q, rfl⟩ : ∃ q, z = L m q := ⟨(L m).symm z, ((L m).apply_symm_apply z).symm⟩
  have hq : q.1 ∈ S.B := S.fst_mem k q hz
  have hw : q.2 ∈ (S.psi ⟨q.1, hq⟩ k).target := (S.mem_Th_target k ⟨q.1, hq⟩ q.2).1 hz
  have hs : S.cB.symm q.1 = ⟨q.1, hq⟩ := Subtype.ext (S.cB_symm hq)
  have hy' : (S.psi ⟨q.1, hq⟩ k).symm q.2 ∈ (S.psi ⟨q.1, hq⟩ k').source := by
    have e : (S.Th k).symm (L m q) =
        (show Tot S from (⟨q.1, hq⟩, (S.psi ⟨q.1, hq⟩ k).symm q.2)) :=
      (S.Th_symm k hq q.2).trans (by rw [hs])
    rw [e] at hy
    exact (S.mem_Th_source k' _ _).1 hy
  exact S.transition k k' (s := ⟨q.1, hq⟩) hw hy'

instance : IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω (Tot S) := manifold_of_transition S.tot_trans

instance : IsManifold 𝓘(ℝ, Fin (m + 1) → ℂ) ∞ (Tot S) :=
  manifold_of_transition fun e he e' he' z hz hy =>
    ((S.tot_trans e he e' he' z hz hy).restrict_scalars ℝ).of_le le_top

/-- The fibre over `s`: `N` with the warped complex structure. -/
def Fib (S : Setup N m) (_ : S.B) : Type := N

variable (s : S.B)

instance : TopologicalSpace (Fib S s) := inferInstanceAs (TopologicalSpace N)
instance : T2Space (Fib S s) := inferInstanceAs (T2Space N)
instance : CompactSpace (Fib S s) := inferInstanceAs (CompactSpace N)
instance [ConnectedSpace N] : ConnectedSpace (Fib S s) := inferInstanceAs (ConnectedSpace N)

instance : ChartedSpace ℂ (Fib S s) where
  atlas := range (S.psi s)
  chartAt y := S.psi s (S.idx y)
  mem_chart_source y := S.mem_psi_idx s y
  chart_mem_atlas _ := mem_range_self _

lemma cB_symm' : S.cB.symm s.1 = s := Subtype.ext (S.cB_symm s.2)

lemma Th_symm' (k : N ⊕ Fin m) (w : ℂ) :
    (S.Th k).symm (L m (s.1, w)) = (show Tot S from (s, (S.psi s k).symm w)) := by
  rw [S.Th_symm k s.2 w, S.cB_symm' s]

lemma fib_trans : ∀ e ∈ atlas ℂ (Fib S s), ∀ e' ∈ atlas ℂ (Fib S s),
    ∀ z ∈ e.target, e.symm z ∈ e'.source → ContDiffAt ℂ ω (fun w => e' (e.symm w)) z := by
  rintro e ⟨k, rfl⟩ e' ⟨k', rfl⟩ w hw hy
  have h := S.transition k k' (s := s) hw hy
  have h1 : ContDiffAt ℂ ω (fun v : ℂ => L m (s.1, v)) w :=
    (L m).contDiff.contDiffAt.comp w (contDiffAt_const.prod contDiffAt_id)
  have h2 : ContDiffAt ℂ ω (fun v : ℂ =>
      ((L m).symm (S.Th k' ((S.Th k).symm (L m (s.1, v))))).2) w :=
    ((L m).symm.contDiff.contDiffAt.comp w (ContDiffAt.comp
      (g := fun z => S.Th k' ((S.Th k).symm z)) (f := fun v : ℂ => L m (s.1, v)) w h h1)).snd
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  show S.psi s k' ((S.psi s k).symm v) =
    ((L m).symm (S.Th k' ((S.Th k).symm (L m (s.1, v))))).2
  rw [S.Th_symm' s k v, S.Th_apply k' s, (L m).symm_apply_apply]

instance : IsManifold 𝓘(ℂ, ℂ) ω (Fib S s) := manifold_of_transition (S.fib_trans s)

instance : IsManifold 𝓘(ℝ, ℂ) ∞ (Fib S s) :=
  manifold_of_transition fun e he e' he' z hz hy =>
    ((S.fib_trans s e he e' he' z hz hy).restrict_scalars ℝ).of_le le_top

/-! ### Smoothness of the structure maps, over `ℂ` and over `ℝ` -/

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {n : WithTop ℕ∞}

lemma contDiff_L : ContDiff 𝕜 n (L m) :=
  ((L m).toContinuousLinearMap.restrictScalars 𝕜).contDiff

lemma contDiff_Lsymm : ContDiff 𝕜 n (L m).symm :=
  ((L m).symm.toContinuousLinearMap.restrictScalars 𝕜).contDiff

variable [IsManifold 𝓘(𝕜, Fin (m + 1) → ℂ) n (Tot S)] [IsManifold 𝓘(𝕜, Fin m → ℂ) n S.B]

lemma Th_mem_max (k : N ⊕ Fin m) :
    S.Th k ∈ IsManifold.maximalAtlas 𝓘(𝕜, Fin (m + 1) → ℂ) n (Tot S) :=
  IsManifold.subset_maximalAtlas (mem_range_self k)

lemma Th_contMDiffAt (k : N ⊕ Fin m) {c : Tot S} (h : c ∈ (S.Th k).source) :
    ContMDiffAt 𝓘(𝕜, Fin (m + 1) → ℂ) 𝓘(𝕜, Fin (m + 1) → ℂ) n (S.Th k) c :=
  (contMDiffOn_of_mem_maximalAtlas (S.Th_mem_max k)).contMDiffAt ((S.Th k).open_source.mem_nhds h)

lemma Th_symm_contMDiffAt (k : N ⊕ Fin m) {z : Fin (m + 1) → ℂ} (h : z ∈ (S.Th k).target) :
    ContMDiffAt 𝓘(𝕜, Fin (m + 1) → ℂ) 𝓘(𝕜, Fin (m + 1) → ℂ) n (S.Th k).symm z :=
  (contMDiffOn_symm_of_mem_maximalAtlas (S.Th_mem_max k)).contMDiffAt
    ((S.Th k).open_target.mem_nhds h)

lemma contMDiff_base :
    ContMDiff 𝓘(𝕜, Fin (m + 1) → ℂ) 𝓘(𝕜, Fin m → ℂ) n (fun c : Tot S => (c.1.1 : Fin m → ℂ)) := by
  intro c
  have e : (fun c : Tot S => (c.1.1 : Fin m → ℂ)) =
      fun c => ((L m).symm (S.Th (S.idx c.2) c)).1 := by
    funext c'
    show _ = ((L m).symm (S.Th (S.idx c'.2) (show Tot S from (c'.1, c'.2)))).1
    rw [S.Th_apply, (L m).symm_apply_apply]
  have e' : (fun c' : Tot S => (c'.1.1 : Fin m → ℂ)) =
      fun c' => ((L m).symm (S.Th (S.idx c.2) c')).1 := by
    funext c'
    show _ = ((L m).symm (S.Th (S.idx c.2) (show Tot S from (c'.1, c'.2)))).1
    rw [S.Th_apply, (L m).symm_apply_apply]
  rw [e']
  have hc : c ∈ (S.Th (S.idx c.2)).source := (S.mem_Th_source _ c.1 c.2).2 (S.mem_psi_idx _ _)
  have h1 : ContDiff 𝕜 n (fun z : Fin (m + 1) → ℂ => ((L m).symm z).1) := contDiff_Lsymm.fst
  exact h1.contMDiff.contMDiffAt.comp c (S.Th_contMDiffAt _ hc)

lemma contMDiff_proj :
    ContMDiff 𝓘(𝕜, Fin (m + 1) → ℂ) 𝓘(𝕜, Fin m → ℂ) n (fun c : Tot S => (c.1 : S.B)) := fun c =>
  contMDiffWithinAt_univ.1 ((contMDiffWithinAt_opens_iff S.B _ univ c).2 (S.contMDiff_base c))

lemma contMDiff_mark (q : N) (hq : q ∈ S.O) :
    ContMDiff 𝓘(𝕜, Fin m → ℂ) 𝓘(𝕜, Fin (m + 1) → ℂ) n
      (fun s : S.B => (show Tot S from (s, q))) := by
  intro s
  have hs : q ∈ (S.psi s (.inl q)).source := ⟨mem_chart_source ℂ q, hq⟩
  have e : (fun s : S.B => (show Tot S from (s, q))) =
      fun s : S.B => (S.Th (.inl q)).symm (L m (s.1, chartAt ℂ q q)) := by
    funext t
    rw [S.Th_symm' t]
    show (show Tot S from (t, q)) = (t, (chartAt ℂ q).symm (chartAt ℂ q q))
    rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
  rw [e]
  have ht : L m (s.1, chartAt ℂ q q) ∈ (S.Th (.inl q)).target :=
    (S.mem_Th_target _ s _).2 ((S.psi s (.inl q)).map_source hs)
  have h1 : ContDiff 𝕜 n (fun t : Fin m → ℂ => L m (t, chartAt ℂ q q)) :=
    contDiff_L.comp (contDiff_id.prod contDiff_const)
  have h2 : ContMDiffAt 𝓘(𝕜, Fin m → ℂ) 𝓘(𝕜, Fin (m + 1) → ℂ) n
      (fun t : S.B => L m (t.1, chartAt ℂ q q)) s :=
    h1.contMDiff.contMDiffAt.comp s (contMDiff_subtype_val (I := 𝓘(𝕜, Fin m → ℂ))).contMDiffAt
  exact ContMDiffAt.comp (g := (S.Th (.inl q)).symm)
    (f := fun t : S.B => L m (t.1, chartAt ℂ q q)) s (S.Th_symm_contMDiffAt _ ht) h2

variable [IsManifold 𝓘(𝕜, ℂ) n (Fib S s)]

lemma psi_contMDiffAt (k : N ⊕ Fin m) {z : Fib S s} (h : z ∈ (S.psi s k).source) :
    ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n (M := Fib S s) (S.psi s k) z := by
  have hm : (S.psi s k : PartialHomeomorph (Fib S s) ℂ) ∈
      IsManifold.maximalAtlas 𝓘(𝕜, ℂ) n (Fib S s) :=
    IsManifold.subset_maximalAtlas (mem_range_self k)
  exact (contMDiffOn_of_mem_maximalAtlas hm).contMDiffAt ((S.psi s k).open_source.mem_nhds h)

lemma psi_symm_contMDiffAt (k : N ⊕ Fin m) {w : ℂ} (h : w ∈ (S.psi s k).target) :
    ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n (M' := Fib S s) (S.psi s k).symm w := by
  have hm : (S.psi s k : PartialHomeomorph (Fib S s) ℂ) ∈
      IsManifold.maximalAtlas 𝓘(𝕜, ℂ) n (Fib S s) :=
    IsManifold.subset_maximalAtlas (mem_range_self k)
  exact (contMDiffOn_symm_of_mem_maximalAtlas hm).contMDiffAt ((S.psi s k).open_target.mem_nhds h)

lemma contMDiff_nu : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, Fin (m + 1) → ℂ) n
    (fun z : Fib S s => (show Tot S from (s, z))) := by
  intro z
  set k := S.idx z with hk
  have hz : z ∈ (S.psi s k).source := S.mem_psi_idx s z
  have e : (fun z : Fib S s => (show Tot S from (s, z))) =ᶠ[𝓝 z]
      fun z : Fib S s => (S.Th k).symm (L m (s.1, S.psi s k z)) := by
    have ho : IsOpen ((S.psi s k).source : Set (Fib S s)) := (S.psi s k).open_source
    filter_upwards [ho.mem_nhds hz] with z' hz'
    rw [S.Th_symm' s]
    show (show Tot S from (s, z')) = (s, (S.psi s k).symm (S.psi s k z'))
    rw [(S.psi s k).left_inv hz']
  refine ContMDiffAt.congr_of_eventuallyEq ?_ e
  have ht : L m (s.1, S.psi s k z) ∈ (S.Th k).target :=
    (S.mem_Th_target _ s _).2 ((S.psi s k).map_source hz)
  have h1 : ContDiff 𝕜 n (fun w : ℂ => L m (s.1, w)) :=
    contDiff_L.comp (contDiff_const.prod contDiff_id)
  have h2 : ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, Fin (m + 1) → ℂ) n
      (fun z : Fib S s => L m (s.1, S.psi s k z)) z :=
    h1.contMDiff.contMDiffAt.comp z (S.psi_contMDiffAt s k hz)
  exact ContMDiffAt.comp (g := (S.Th k).symm)
    (f := fun z : Fib S s => L m (s.1, S.psi s k z)) z (S.Th_symm_contMDiffAt _ ht) h2

/-- The fibre coordinate near `z0`. -/
def retr (z0 : Fib S s) (c : Tot S) : Fib S s :=
  (S.psi s (S.idx z0)).symm ((L m).symm (S.Th (S.idx z0) c)).2

lemma retr_nu (z0 : Fib S s) {z : Fib S s} (h : z ∈ (S.psi s (S.idx z0)).source) :
    S.retr s z0 (show Tot S from (s, z)) = z := by
  unfold retr
  rw [S.Th_apply, (L m).symm_apply_apply]
  exact (S.psi s _).left_inv h

lemma contMDiffAt_retr (z0 : Fib S s) :
    ContMDiffAt 𝓘(𝕜, Fin (m + 1) → ℂ) 𝓘(𝕜, ℂ) n (S.retr s z0) (show Tot S from (s, z0)) := by
  have hz : z0 ∈ (S.psi s (S.idx z0)).source := S.mem_psi_idx s z0
  have hc : (show Tot S from (s, z0)) ∈ (S.Th (S.idx z0)).source :=
    (S.mem_Th_source _ s z0).2 hz
  have h1 : ContDiff 𝕜 n (fun z : Fin (m + 1) → ℂ => ((L m).symm z).2) := contDiff_Lsymm.snd
  have h2 : ContMDiffAt 𝓘(𝕜, Fin (m + 1) → ℂ) 𝓘(𝕜, ℂ) n
      (fun c => ((L m).symm (S.Th (S.idx z0) c)).2) (show Tot S from (s, z0)) :=
    h1.contMDiff.contMDiffAt.comp _ (S.Th_contMDiffAt _ hc)
  have e : ((L m).symm (S.Th (S.idx z0) (show Tot S from (s, z0)))).2 =
      S.psi s (S.idx z0) z0 := by
    rw [S.Th_apply, (L m).symm_apply_apply]
  have h3 := S.psi_symm_contMDiffAt (𝕜 := 𝕜) (n := n) s (S.idx z0)
    ((S.psi s _).map_source hz)
  rw [← e] at h3
  exact ContMDiffAt.comp (M' := ℂ) (M'' := Fib S s) (g := (S.psi s (S.idx z0)).symm)
    (f := fun c => ((L m).symm (S.Th (S.idx z0) c)).2) (show Tot S from (s, z0)) h3 h2

end Smooth

/-! ### Real derivatives -/

/-- The projection to the base. -/
def pr (c : Tot S) : S.B := c.1

/-- The fibre inclusion. -/
def nu (z : Fib S s) : Tot S := (s, z)

lemma mdiff_nu_real (z : Fib S s) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (S.nu s) z :=
  (S.contMDiff_nu (𝕜 := ℝ) (n := ∞) s z).mdifferentiableAt (by simp)

lemma mdiff_pr_real (c : Tot S) :
    MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr c :=
  (S.contMDiff_proj (𝕜 := ℝ) (n := ∞) c).mdifferentiableAt (by simp)

/-- The projection is a submersion. -/
lemma pr_surj (c : Tot S) :
    Function.Surjective (mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr c) := by
  set k := S.idx c.2 with hk
  set w := S.psi c.1 k c.2 with hw
  have hys : c.2 ∈ (S.psi c.1 k).source := S.mem_psi_idx _ _
  set σ : S.B → Tot S := fun t => (S.Th k).symm (L m (t.1, w)) with hσ
  have hσc : σ c.1 = c := by
    show (S.Th k).symm (L m (c.1.1, w)) = c
    rw [S.Th_symm' c.1]
    show (show Tot S from (c.1, (S.psi c.1 k).symm w)) = c
    rw [hw, (S.psi c.1 k).left_inv hys]
    rfl
  have hid : ∀ t : S.B, S.pr (σ t) = t := fun t => by
    show S.pr ((S.Th k).symm (L m (t.1, w))) = t
    rw [S.Th_symm' t]
    rfl
  have ht : L m (c.1.1, w) ∈ (S.Th k).target :=
    (S.mem_Th_target _ c.1 _).2 ((S.psi c.1 k).map_source hys)
  have hσd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) σ c.1 := by
    have h1 : ContDiff ℝ ∞ (fun t : Fin m → ℂ => L m (t, w)) :=
      contDiff_L.comp (contDiff_id.prod contDiff_const)
    have h2 : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞
        (fun t : S.B => L m (t.1, w)) c.1 :=
      h1.contMDiff.contMDiffAt.comp c.1
        (contMDiff_subtype_val (I := 𝓘(ℝ, Fin m → ℂ))).contMDiffAt
    exact (ContMDiffAt.comp (g := (S.Th k).symm) (f := fun t : S.B => L m (t.1, w)) c.1
      (S.Th_symm_contMDiffAt _ ht) h2).mdifferentiableAt (by simp)
  have hprd : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr (σ c.1) :=
    S.mdiff_pr_real _
  have h := mfderiv_comp c.1 hprd hσd
  have e : S.pr ∘ σ = id := funext hid
  rw [e, mfderiv_id] at h
  intro v
  refine ⟨show Fin (m + 1) → ℂ from mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) σ c.1 v, ?_⟩
  have h' := DFunLike.congr_fun h v
  rw [hσc] at h'
  exact h'.symm

/-- The fibre inclusion is vertical. -/
lemma pr_nu (z : Fib S s) (v : ℂ) :
    (show Fin m → ℂ from mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr (S.nu s z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (S.nu s) z v)) = 0 := by
  have h := mfderiv_comp z (S.mdiff_pr_real (S.nu s z)) (S.mdiff_nu_real s z)
  have e : S.pr ∘ S.nu s = fun _ => s := rfl
  rw [e, mfderiv_const] at h
  exact (DFunLike.congr_fun h v).symm

lemma mdiff_retr (z0 : Fib S s) :
    MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ) (S.retr s z0) (S.nu s z0) :=
  (S.contMDiffAt_retr (𝕜 := ℝ) (n := ∞) s z0).mdifferentiableAt (by simp)

lemma nu_injective_deriv (z : Fib S s) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (S.nu s) z) := by
  have h := mfderiv_comp z (S.mdiff_retr s z) (S.mdiff_nu_real s z)
  have e : S.retr s z ∘ S.nu s =ᶠ[𝓝 z] id := by
    have ho : IsOpen ((S.psi s (S.idx z)).source : Set (Fib S s)) := (S.psi s _).open_source
    filter_upwards [ho.mem_nhds (S.mem_psi_idx s z)] with z' hz'
    exact S.retr_nu s z hz'
  rw [e.mfderiv_eq, mfderiv_id] at h
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  exact ha.trans ((congrArg (mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ) (S.retr s z) (S.nu s z))
    hab).trans hb.symm)

/-- Vertical vectors are tangent to the fibre. -/
lemma nu_spans (z : Fib S s) (v : Fin (m + 1) → ℂ)
    (hv : (show Fin m → ℂ from
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr (S.nu s z) v) = 0) :
    ∃ w : ℂ, (show Fin (m + 1) → ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (S.nu s) z w) = v := by
  set k := S.idx z with hk
  set θ := S.Th k with hθ
  set c : Tot S := S.nu s z with hc
  have hzs : z ∈ (S.psi s k).source := S.mem_psi_idx s z
  have hcs : c ∈ θ.source := (S.mem_Th_source _ s z).2 hzs
  have hθc : θ c = L m (s.1, S.psi s k z) := S.Th_apply k s z
  set A : (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ) := fun x => L m (s.1, ((L m).symm x).2) with hA
  have hAθ : A (θ c) = θ c := by
    rw [hA]
    show L m (s.1, ((L m).symm (θ c)).2) = θ c
    rw [hθc, (L m).symm_apply_apply]
  refine ⟨show ℂ from mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ) (S.retr s z) c v, ?_⟩
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) c (g := S.nu s) (f := S.retr s z)
    (by
      have e : S.retr s z c = z := S.retr_nu s z hzs
      rw [e]
      exact S.mdiff_nu_real s z) (S.mdiff_retr s z)
  have hr : S.retr s z c = z := S.retr_nu s z hzs
  rw [hr] at h1
  have hθd : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) θ c :=
    (S.Th_contMDiffAt (𝕜 := ℝ) (n := ∞) k hcs).mdifferentiableAt (by simp)
  have hθsd : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) θ.symm (θ c) :=
    (S.Th_symm_contMDiffAt (𝕜 := ℝ) (n := ∞) k (θ.map_source hcs)).mdifferentiableAt (by simp)
  set A' : (Fin (m + 1) → ℂ) →L[ℝ] (Fin (m + 1) → ℂ) :=
    ((L m).toContinuousLinearMap.restrictScalars ℝ).comp
      ((ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ).comp
        ((ContinuousLinearMap.snd ℝ (Fin m → ℂ) ℂ).comp
          ((L m).symm.toContinuousLinearMap.restrictScalars ℝ))) with hA'
  have hAd : HasFDerivAt A A' (θ c) := by
    have e : A = fun x => A' x + L m (s.1, 0) := by
      funext x
      show L m (s.1, ((L m).symm x).2) = L m (0, ((L m).symm x).2) + L m (s.1, 0)
      rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    rw [e]
    exact A'.hasFDerivAt.add_const _
  have hAm : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) A (θ c) :=
    hAd.differentiableAt.mdifferentiableAt
  have e1 : S.nu s ∘ S.retr s z = θ.symm ∘ A ∘ θ := by
    funext c'
    show (show Tot S from (s, (S.psi s k).symm ((L m).symm (θ c')).2)) =
      θ.symm (L m (s.1, ((L m).symm (θ c')).2))
    rw [hθ, S.Th_symm' s]
  have e2 : θ.symm ∘ θ =ᶠ[𝓝 c] id := by
    filter_upwards [θ.open_source.mem_nhds hcs] with c' hc'
    exact θ.left_inv hc'
  have hθsd' : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) θ.symm (A (θ c)) := by
    rw [hAθ]
    exact hθsd
  have h2 := mfderiv_comp c hθsd hθd
  rw [e2.mfderiv_eq, mfderiv_id] at h2
  have h3 := mfderiv_comp c (g := θ.symm) (f := A ∘ θ) (I' := 𝓘(ℝ, Fin (m + 1) → ℂ))
    hθsd' (hAm.comp c hθd)
  have h4 := mfderiv_comp c hAm hθd
  rw [h4] at h3
  have h5 : mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) A (θ c) = A' := by
    rw [mfderiv_eq_fderiv]
    exact hAd.fderiv
  set u : Fin (m + 1) → ℂ :=
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) θ c v with hu
  have hu1 : ((L m).symm u).1 = 0 := by
    have hb : (fun c' : Tot S => ((S.pr c').1 : Fin m → ℂ)) =
        (fun x => ((L m).symm x).1) ∘ θ := by
      funext c'
      show c'.1.1 = ((L m).symm (θ (show Tot S from (c'.1, c'.2)))).1
      rw [hθ, S.Th_apply, (L m).symm_apply_apply]
    have hl : HasFDerivAt (fun x : Fin (m + 1) → ℂ => ((L m).symm x).1)
        ((ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).comp
          ((L m).symm.toContinuousLinearMap.restrictScalars ℝ)) (θ c) :=
      ((ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).comp
          ((L m).symm.toContinuousLinearMap.restrictScalars ℝ)).hasFDerivAt
    have h6 := mfderiv_comp c (g := fun x => ((L m).symm x).1) (f := θ)
      (I' := 𝓘(ℝ, Fin (m + 1) → ℂ)) hl.differentiableAt.mdifferentiableAt hθd
    rw [← hb, mfderiv_opens_cod S.B S.pr c (S.mdiff_pr_real c), mfderiv_eq_fderiv,
      hl.fderiv] at h6
    have h7 := DFunLike.congr_fun h6 v
    exact h7.symm.trans hv
  have hAu : A' u = u := by
    show L m (0, ((L m).symm u).2) = u
    conv_rhs => rw [← (L m).apply_symm_apply u]
    exact congrArg (L m) (Prod.ext hu1.symm rfl)
  have h8 := DFunLike.congr_fun h1 v
  have h9 := DFunLike.congr_fun h3 v
  have h10 := DFunLike.congr_fun h2 v
  rw [e1] at h8
  rw [h5] at h9
  refine h8.symm.trans (h9.trans ?_)
  have key : ∀ y, y = θ c → (show Fin (m + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) θ.symm y (A' u)) = v := by
    intro y hy
    subst hy
    rw [hAu]
    exact h10.symm
  exact key _ hAθ

/-! ### The vertical complex structure -/

lemma pr_I (c : Tot S) (v : Fin (m + 1) → ℂ)
    (hv : (show Fin m → ℂ from
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr c v) = 0) :
    (show Fin m → ℂ from
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin m → ℂ) S.pr c (Complex.I • v)) = 0 := by
  have h : MDifferentiableAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin m → ℂ) S.pr c :=
    (S.contMDiff_proj (𝕜 := ℂ) (n := ω) c).mdifferentiableAt le_top
  rw [mfderiv_real h] at hv ⊢
  have e := (mfderiv 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin m → ℂ) S.pr c).map_smul Complex.I v
  refine e.trans ?_
  have e' : Complex.I • (show Fin m → ℂ from
      mfderiv 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin m → ℂ) S.pr c v) = 0 := by
    rw [hv, smul_zero]
  exact e'

lemma nu_I (z : Fib S s) (v : ℂ) :
    (show Fin (m + 1) → ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (S.nu s) z (Complex.I * v)) =
    Complex.I • (show Fin (m + 1) → ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (S.nu s) z v) := by
  have h : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) (S.nu s) z :=
    (S.contMDiff_nu (𝕜 := ℂ) (n := ω) s z).mdifferentiableAt le_top
  rw [mfderiv_real h, mfderiv_real h]
  exact (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) (S.nu s) z).map_smul Complex.I v

/-- Multiplication by `i` on the tangent bundle. -/
def Jbundle (p : TangentBundle 𝓘(ℝ, Fin (m + 1) → ℂ) (Tot S)) :
    TangentBundle 𝓘(ℝ, Fin (m + 1) → ℂ) (Tot S) :=
  ⟨p.proj, Complex.I • (show Fin (m + 1) → ℂ from p.snd)⟩

lemma contMDiff_Jbundle : ContMDiff (𝓘(ℝ, Fin (m + 1) → ℂ)).tangent
    (𝓘(ℝ, Fin (m + 1) → ℂ)).tangent ∞ S.Jbundle := by
  intro p0
  rw [contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiff_proj (IB := 𝓘(ℝ, Fin (m + 1) → ℂ))
    (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) : Tot S → Type)).contMDiffAt, ?_⟩
  have hid := ((contMDiffAt_totalSpace (IB := 𝓘(ℝ, Fin (m + 1) → ℂ))
    (IM := (𝓘(ℝ, Fin (m + 1) → ℂ)).tangent) (n := ∞)
    (fun p : TangentBundle 𝓘(ℝ, Fin (m + 1) → ℂ) (Tot S) => p) p0).1
    (contMDiffAt_id (x := p0))).2
  set J : (Fin (m + 1) → ℂ) →L[ℝ] (Fin (m + 1) → ℂ) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Fin (m + 1) → ℂ)).restrictScalars ℝ with hJ
  refine (J.contMDiff.contMDiffAt.comp p0 hid).congr_of_eventuallyEq ?_
  have ho : ∀ᶠ p : TangentBundle 𝓘(ℝ, Fin (m + 1) → ℂ) (Tot S) in 𝓝 p0,
      p.proj ∈ (S.Th (S.idx p0.proj.2)).source := by
    have h0 : p0.proj ∈ (S.Th (S.idx p0.proj.2)).source :=
      (S.mem_Th_source _ p0.proj.1 p0.proj.2).2 (S.mem_psi_idx _ _)
    exact (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      ((S.Th _).open_source.mem_nhds h0)
  filter_upwards [ho] with p hp
  set c := p.proj with hc
  set k0 := S.idx p0.proj.2 with hk0
  set k1 := S.idx c.2 with hk1
  have hc1 : c ∈ (S.Th k1).source := (S.mem_Th_source _ c.1 c.2).2 (S.mem_psi_idx _ _)
  set f : (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ) := fun x => S.Th k0 ((S.Th k1).symm x) with hf
  have key : ∀ v : Fin (m + 1) → ℂ,
      (trivializationAt (Fin (m + 1) → ℂ)
        (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) : Tot S → Type) p0.proj ⟨c, v⟩).2 =
      (show Fin (m + 1) → ℂ from fderiv ℝ f (S.Th k1 c) v) := by
    intro v
    have h : (trivializationAt (Fin (m + 1) → ℂ)
        (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) : Tot S → Type) p0.proj ⟨c, v⟩).2 =
        (show Fin (m + 1) → ℂ from fderivWithin ℝ f (range (𝓘(ℝ, Fin (m + 1) → ℂ)))
          (S.Th k1 c) v) := rfl
    rw [h, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hz : S.Th k1 c ∈ (S.Th k1).target := (S.Th k1).map_source hc1
  have hy : (S.Th k1).symm (S.Th k1 c) ∈ (S.Th k0).source := by
    rw [(S.Th k1).left_inv hc1]
    exact hp
  have ht := S.tot_trans (S.Th k1) (mem_range_self _) (S.Th k0) (mem_range_self _) _ hz hy
  have hd : fderiv ℝ f (S.Th k1 c) = (fderiv ℂ f (S.Th k1 c)).restrictScalars ℝ :=
    ((ht.differentiableAt le_top).hasFDerivAt.restrictScalars ℝ).fderiv
  show (trivializationAt (Fin (m + 1) → ℂ)
      (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) : Tot S → Type) p0.proj
        ⟨c, Complex.I • (show Fin (m + 1) → ℂ from p.snd)⟩).2 =
    Complex.I • (trivializationAt (Fin (m + 1) → ℂ)
      (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) : Tot S → Type) p0.proj ⟨c, p.snd⟩).2
  rw [key, key, hd]
  exact (fderiv ℂ f (S.Th k1 c)).map_smul Complex.I _

end Setup

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
