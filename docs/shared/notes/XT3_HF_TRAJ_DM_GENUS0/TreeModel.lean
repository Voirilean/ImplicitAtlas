import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.CrossRatio

/-!
# Explicit algebraic tree-plumbing total space `TotalSpace D`

Given a rooted stable `n`-labeled tree datum `D : RootedTreeData n` (`n ≥ 3`):
* Base `Base D` is an explicit open polydisk in `BaseModel 0 n = Fin (n - 3) → ℂ`.
* Total space `TotalSpace D` is the closed subset of `Base D × (D.V → RiemannSphere)` cut out
  by the homogeneous edge equations `EdgeRel (edgeAttach D b e) (tCoord D b e) (z (parent e)) (z e.1)`.
* Properness, `T2Space`, and `SecondCountableTopology` follow immediately from closedness in
  `Base D × (D.V → RiemannSphere)` and compactness of `D.V → RiemannSphere`.
* Explicit rational propagation gives an open cover by charts `{U_{root}^inf, U_v, U_e}` into
  `TotalModel 0 n` with holomorphic (`ContDiffOn ℂ ω`) transitions, equipping `TotalSpace D`
  with `ChartedSpace (TotalModel 0 n)` and `IsManifold 𝓘(ℂ, TotalModel 0 n) ω`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0

/-! ### Rooted stable genus-0 tree datum -/

/-- A rooted stable `n`-labeled tree with normalized center coordinates and polydisk radii. -/
structure RootedTreeData (n : ℕ) where
  hn : stableRange 0 n
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  root : V
  parent : {v : V // v ≠ root} → V
  depth : V → ℕ
  depth_root : depth root = 0
  depth_parent : ∀ e : {v : V // v ≠ root}, depth (parent e) < depth e.1
  markVertex : Fin n → V
  markVertex_zero : markVertex ⟨0, by unfold stableRange at hn; omega⟩ = root
  p0 : ∀ v : V, {e : {w : V // w ≠ root} // parent e = v} ⊕ {i : Fin n // i.val ≠ 0 ∧ markVertex i = v}
  p1 : ∀ v : V, {e : {w : V // w ≠ root} // parent e = v} ⊕ {i : Fin n // i.val ≠ 0 ∧ markVertex i = v}
  p0_ne_p1 : ∀ v : V, p0 v ≠ p1 v
  paramEquiv :
    ((Σ v : V, {b : {e : {w : V // w ≠ root} // parent e = v} ⊕
        {i : Fin n // i.val ≠ 0 ∧ markVertex i = v} // b ≠ p0 v ∧ b ≠ p1 v}) ⊕
      {v : V // v ≠ root}) ≃ Fin (3 * 0 + n - 3)
  a0 : ∀ v : V,
    {b : {e : {w : V // w ≠ root} // parent e = v} ⊕
      {i : Fin n // i.val ≠ 0 ∧ markVertex i = v} // b ≠ p0 v ∧ b ≠ p1 v} → ℂ
  M : ℝ
  ρ : ℝ
  ε : ℝ
  hM : 2 ≤ M
  hρ_pos : 0 < ρ
  hρ_le : ρ ≤ 1 / 8
  hε_pos : 0 < ε
  hε_mul : ε * (M + 3) < ρ / 2
  ha0_norm : ∀ (v : V) (b : {e : {w : V // w ≠ root} // parent e = v} ⊕
      {i : Fin n // i.val ≠ 0 ∧ markVertex i = v}),
    ‖if h0 : b = p0 v then (0 : ℂ) else if h1 : b = p1 v then 1 else a0 v ⟨b, h0, h1⟩‖ ≤ M - 2
  ha0_sep : ∀ (v : V) (b₁ b₂ : {e : {w : V // w ≠ root} // parent e = v} ⊕
      {i : Fin n // i.val ≠ 0 ∧ markVertex i = v}),
    b₁ ≠ b₂ →
    8 * ρ ≤ ‖(if h0 : b₁ = p0 v then (0 : ℂ) else if h1 : b₁ = p1 v then 1 else a0 v ⟨b₁, h0, h1⟩) -
             (if h0 : b₂ = p0 v then (0 : ℂ) else if h1 : b₂ = p1 v then 1 else a0 v ⟨b₂, h0, h1⟩)‖

attribute [instance] RootedTreeData.fintypeV RootedTreeData.decEqV

namespace RootedTreeData

variable {n : ℕ} (D : RootedTreeData n)

/-- Edges of the rooted tree, indexed by non-root vertices `e = (parent e → e.1)`. -/
abbrev Edge := {v : D.V // v ≠ D.root}

/-- Non-parent branches incident to vertex `v`: child edges plus non-zero marks on `v`. -/
abbrev Branch (v : D.V) :=
  {e : D.Edge // D.parent e = v} ⊕ {i : Fin n // i.val ≠ 0 ∧ D.markVertex i = v}

/-- Free (non-fixed) branches on vertex `v`. -/
abbrev FreeBranch (v : D.V) := {b : D.Branch v // b ≠ D.p0 v ∧ b ≠ D.p1 v}

/-- The distinguished zero mark `0 ∈ Fin n`. -/
def mark0 : Fin n := ⟨0, by have := D.hn; unfold stableRange at this; omega⟩

/-- Center attachment coordinate of branch `b` on vertex `v`. -/
def attach0 (v : D.V) (b : D.Branch v) : ℂ :=
  if h0 : b = D.p0 v then 0 else if h1 : b = D.p1 v then 1 else D.a0 v ⟨b, h0, h1⟩

/-- Open polydisk `BaseOpen D ⊆ BaseModel 0 n`. -/
def baseSet : Set (BaseModel 0 n) :=
  {x | (∀ (v : D.V) (k : D.FreeBranch v), ‖x (D.paramEquiv (.inl ⟨v, k⟩)) - D.a0 v k‖ < D.ρ / 2) ∧
       (∀ e : D.Edge, ‖x (D.paramEquiv (.inr e))‖ < D.ε)}

theorem isOpen_baseSet : IsOpen D.baseSet := by
  have heq : D.baseSet =
      (⋂ p : (Σ v : D.V, D.FreeBranch v),
        {x : BaseModel 0 n | ‖x (D.paramEquiv (.inl p)) - D.a0 p.1 p.2‖ < D.ρ / 2}) ∩
      (⋂ e : D.Edge, {x : BaseModel 0 n | ‖x (D.paramEquiv (.inr e))‖ < D.ε}) := by
    ext x
    simp only [baseSet, mem_setOf_eq, mem_inter_iff, mem_iInter, Sigma.forall]
  rw [heq]
  refine (isOpen_iInter_of_finite fun p => ?_).inter (isOpen_iInter_of_finite fun e => ?_)
  · exact isOpen_lt ((continuous_apply _).sub continuous_const).norm continuous_const
  · exact isOpen_lt (continuous_apply _).norm continuous_const

/-- The base open set as a `TopologicalSpace.Opens (BaseModel 0 n)`. -/
def baseOpens : TopologicalSpace.Opens (BaseModel 0 n) := ⟨D.baseSet, D.isOpen_baseSet⟩

/-- The base complex manifold `Base D` (an open polydisk in `BaseModel 0 n`). -/
abbrev Base := ↥D.baseOpens

/-- Center base point `b0 : Base D` (all `t_e = 0`, all `a_{v,k} = a0 v k`). -/
def b0 : D.Base :=
  ⟨fun i => match D.paramEquiv.symm i with
      | .inl ⟨v, k⟩ => D.a0 v k
      | .inr _ => 0,
   ⟨fun v k => by
      simp only [Equiv.symm_apply_apply, sub_self, norm_zero]
      linarith only [D.hρ_pos],
    fun e => by
      simp only [Equiv.symm_apply_apply, norm_zero]
      exact D.hε_pos⟩⟩

/-- Attachment coordinate of branch `br` on vertex `v` at base parameter `b : Base D`. -/
def attachCoord (b : D.Base) (v : D.V) (br : D.Branch v) : ℂ :=
  if h0 : br = D.p0 v then 0
  else if h1 : br = D.p1 v then 1
  else b.1 (D.paramEquiv (.inl ⟨v, ⟨br, h0, h1⟩⟩))

/-- Parent attachment coordinate `a_e(b)` for edge `e : Edge D`. -/
def edgeAttach (b : D.Base) (e : D.Edge) : ℂ :=
  D.attachCoord b (D.parent e) (.inl ⟨e, rfl⟩)

/-- Plumbing parameter `t_e(b)` for edge `e : Edge D`. -/
def tCoord (b : D.Base) (e : D.Edge) : ℂ :=
  b.1 (D.paramEquiv (.inr e))

theorem attachCoord_sub_attach0_lt (b : D.Base) (v : D.V) (br : D.Branch v) :
    ‖D.attachCoord b v br - D.attach0 v br‖ < D.ρ / 2 := by
  unfold attachCoord attach0
  split_ifs with h0 h1
  · simp only [sub_self, norm_zero]; linarith only [D.hρ_pos]
  · simp only [sub_self, norm_zero]; linarith only [D.hρ_pos]
  · exact b.2.1 v ⟨br, h0, h1⟩

theorem attachCoord_inl (b : D.Base) {v : D.V} {e : D.Edge} (hep : D.parent e = v) :
    D.attachCoord b v (.inl ⟨e, hep⟩) = D.edgeAttach b e := by
  cases hep; rfl

theorem norm_attachCoord_lt (b : D.Base) (v : D.V) (br : D.Branch v) :
    ‖D.attachCoord b v br‖ < D.M - 1 := by
  have h1 := D.attachCoord_sub_attach0_lt b v br
  have h2 : ‖D.attach0 v br‖ ≤ D.M - 2 := D.ha0_norm v br
  have htri : ‖D.attachCoord b v br‖ ≤ ‖D.attachCoord b v br - D.attach0 v br‖ + ‖D.attach0 v br‖ := by
    simpa [sub_add_cancel] using norm_add_le (D.attachCoord b v br - D.attach0 v br) (D.attach0 v br)
  linarith only [htri, h1, h2, D.hρ_le]

theorem sep_attachCoord_gt (b : D.Base) (v : D.V) {br₁ br₂ : D.Branch v} (hne : br₁ ≠ br₂) :
    6 * D.ρ < ‖D.attachCoord b v br₁ - D.attachCoord b v br₂‖ := by
  have h1 := D.attachCoord_sub_attach0_lt b v br₁
  have h2 := D.attachCoord_sub_attach0_lt b v br₂
  have hsep : 8 * D.ρ ≤ ‖D.attach0 v br₁ - D.attach0 v br₂‖ := D.ha0_sep v br₁ br₂ hne
  have htri : ‖D.attach0 v br₁ - D.attach0 v br₂‖ ≤
      ‖D.attachCoord b v br₁ - D.attachCoord b v br₂‖ +
      ‖D.attachCoord b v br₁ - D.attach0 v br₁‖ +
      ‖D.attachCoord b v br₂ - D.attach0 v br₂‖ := by
    have heq : D.attach0 v br₁ - D.attach0 v br₂ =
        (D.attachCoord b v br₁ - D.attachCoord b v br₂) -
        (D.attachCoord b v br₁ - D.attach0 v br₁) +
        (D.attachCoord b v br₂ - D.attach0 v br₂) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  linarith only [htri, h1, h2, hsep, D.hρ_pos]

theorem norm_tCoord_lt (b : D.Base) (e : D.Edge) : ‖D.tCoord b e‖ < D.ε :=
  b.2.2 e

theorem attachCoord_contDiff (v : D.V) (br : D.Branch v) :
    ContDiff ℂ ω (fun x : BaseModel 0 n =>
      if h0 : br = D.p0 v then (0 : ℂ)
      else if h1 : br = D.p1 v then 1
      else x (D.paramEquiv (.inl ⟨v, ⟨br, h0, h1⟩⟩))) := by
  split_ifs
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _

/-! ### Distinguished marks on branches (bottom-up recursion) -/

/-- Bottom-up depth bound: `maxDepth - depth v`. -/
def maxDepth : ℕ :=
  Finset.univ.sup D.depth

theorem depth_le_maxDepth (v : D.V) : D.depth v ≤ D.maxDepth :=
  Finset.le_sup (f := D.depth) (Finset.mem_univ v)

/-- Distinguished mark `distMark D v br : Fin n` inside branch `br` of vertex `v`. -/
def distMark (v : D.V) (br : D.Branch v) : Fin n :=
  match br with
  | .inr ⟨i, _⟩ => i
  | .inl ⟨e, he⟩ => let _ := he; distMark e.1 (D.p0 e.1)
termination_by D.maxDepth - D.depth v
decreasing_by
  have h1 : D.depth v < D.depth e.1 := he ▸ D.depth_parent e
  have h2 : D.depth e.1 ≤ D.maxDepth := D.depth_le_maxDepth e.1
  omega

/-- Distinguished mark `m0 v := distMark D v (p0 v)`. -/
def m0 (v : D.V) : Fin n := D.distMark v (D.p0 v)

/-- Distinguished mark `m1 v := distMark D v (p1 v)`. -/
def m1 (v : D.V) : Fin n := D.distMark v (D.p1 v)

theorem distMark_ne_zero (v : D.V) (br : D.Branch v) : (D.distMark v br).val ≠ 0 := by
  match br with
  | .inr ⟨i, hi, _⟩ => simp only [distMark]; exact hi
  | .inl ⟨e, he⟩ =>
    simp only [distMark]
    exact distMark_ne_zero e.1 (D.p0 e.1)
termination_by D.maxDepth - D.depth v
decreasing_by
  have h1 : D.depth v < D.depth e.1 := he ▸ D.depth_parent e
  have h2 : D.depth e.1 ≤ D.maxDepth := D.depth_le_maxDepth e.1
  omega

/-! ### Ancestor relation and explicit total space `TotalSpace D` -/

/-- `u` is an ancestor of `v` (including `u = v`), defined by walking `parent` upward. -/
def isAnc (u v : D.V) : Prop :=
  if u = v then True
  else if h : v ≠ D.root then isAnc u (D.parent ⟨v, h⟩)
  else False
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, h⟩

instance decIsAnc (u v : D.V) : Decidable (D.isAnc u v) := by
  unfold isAnc
  split_ifs with h1 h2
  · exact isTrue trivial
  · exact decIsAnc u (D.parent ⟨v, h2⟩)
  · exact isFalse id
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, h2⟩

theorem isAnc_refl (v : D.V) : D.isAnc v v := by
  unfold isAnc; simp

theorem isAnc_root (v : D.V) : D.isAnc D.root v := by
  unfold isAnc
  by_cases h1 : D.root = v
  · rw [if_pos h1]; trivial
  · have h2 : v ≠ D.root := Ne.symm h1
    rw [if_neg h1, dif_pos h2]
    exact isAnc_root (D.parent ⟨v, h2⟩)
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, h2⟩

theorem isAnc_parent_of_ne {u v : D.V} (h : D.isAnc u v) (hne : u ≠ v) :
    ∃ hv : v ≠ D.root, D.isAnc u (D.parent ⟨v, hv⟩) := by
  unfold isAnc at h
  rw [if_neg hne] at h
  split_ifs at h with hv
  · exact ⟨hv, h⟩

theorem depth_le_of_isAnc {u v : D.V} (h : D.isAnc u v) : D.depth u ≤ D.depth v := by
  by_cases huv : u = v
  · rw [huv]
  · obtain ⟨hv, hpar⟩ := D.isAnc_parent_of_ne h huv
    have h1 := depth_le_of_isAnc hpar
    have h2 : D.depth (D.parent ⟨v, hv⟩) < D.depth v := D.depth_parent ⟨v, hv⟩
    omega
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, hv⟩

theorem isAnc_antisymm {u v : D.V} (h1 : D.isAnc u v) (h2 : D.isAnc v u) : u = v := by
  by_contra hne
  obtain ⟨hv, hpar⟩ := D.isAnc_parent_of_ne h1 hne
  have d1 := D.depth_le_of_isAnc hpar
  have d2 := D.depth_le_of_isAnc h2
  have d3 : D.depth (D.parent ⟨v, hv⟩) < D.depth v := D.depth_parent ⟨v, hv⟩
  omega

theorem isAnc_trans {u v w : D.V} (h1 : D.isAnc u v) (h2 : D.isAnc v w) : D.isAnc u w := by
  by_cases hvw : v = w
  · exact hvw ▸ h1
  · obtain ⟨hw, hpar⟩ := D.isAnc_parent_of_ne h2 hvw
    have hrec := isAnc_trans h1 hpar
    unfold isAnc
    by_cases huw : u = w
    · rw [if_pos huw]; trivial
    · rw [if_neg huw, dif_pos hw]; exact hrec
termination_by D.depth w
decreasing_by exact D.depth_parent ⟨w, hw⟩

theorem isAnc_edge_parent (e : D.Edge) : D.isAnc (D.parent e) e.1 := by
  unfold isAnc
  by_cases h1 : D.parent e = e.1
  · rw [if_pos h1]; trivial
  · rw [if_neg h1, dif_pos e.2]; exact D.isAnc_refl _

/-- The explicit algebraic total space `TotalSpace D ⊆ Base D × (D.V → RiemannSphere)`. -/
def TotalSpace : Type :=
  { p : D.Base × (D.V → RiemannSphere) //
    ∀ e : D.Edge, EdgeRel (D.edgeAttach p.1 e) (D.tCoord p.1 e) (p.2 (D.parent e)) (p.2 e.1) }

instance : TopologicalSpace D.TotalSpace := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T2Space D.TotalSpace := inferInstanceAs (T2Space (Subtype _))
instance instSecondCountableTopologyRiemannSphere : SecondCountableTopology RiemannSphere := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  let c₁ : PartialHomeomorph RiemannSphere ℂ := chartAt ℂ (OnePoint.some (0 : ℂ))
  let c₂ : PartialHomeomorph RiemannSphere ℂ := chartAt ℂ (OnePoint.infty : RiemannSphere)
  let mkSet (c : PartialHomeomorph RiemannSphere ℂ) (b : Set ℂ) : Set RiemannSphere :=
    c.source ∩ c ⁻¹' (b ∩ c.target)
  let s : Set (Set RiemannSphere) := (mkSet c₁ '' B) ∪ (mkSet c₂ '' B)
  have hs_cnt : s.Countable := (hB_cnt.image _).union (hB_cnt.image _)
  have hs_open : ∀ c : PartialHomeomorph RiemannSphere ℂ, ∀ b ∈ B, IsOpen (mkSet c b) :=
    fun c b hb => c.continuousOn.isOpen_inter_preimage c.open_source
      ((hB_basis.isOpen hb).inter c.open_target)
  have hs_basis : TopologicalSpace.IsTopologicalBasis s := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact hs_open c₁ b hb
      · exact hs_open c₂ b hb
    · intro x W hxW hW
      have hcov : ∀ c : PartialHomeomorph RiemannSphere ℂ, x ∈ c.source →
          ∃ b ∈ B, x ∈ mkSet c b ∧ mkSet c b ⊆ W := by
        intro c hxc
        have hopen : IsOpen (c.target ∩ c.symm ⁻¹' W) :=
          c.symm.continuousOn.isOpen_inter_preimage c.open_target hW
        have hmem : c x ∈ c.target ∩ c.symm ⁻¹' W :=
          ⟨c.map_source hxc, by simp [c.left_inv hxc, hxW]⟩
        obtain ⟨b, hbB, hxb, hbsub⟩ := hB_basis.exists_subset_of_mem_open hmem hopen
        refine ⟨b, hbB, ⟨hxc, hxb, c.map_source hxc⟩, fun y hy => ?_⟩
        have hcy : c y ∈ c.symm ⁻¹' W := (hbsub hy.2.1).2
        simpa [c.left_inv hy.1] using hcy
      by_cases hx : x = OnePoint.infty
      · obtain ⟨b, hbB, hxb, hbsub⟩ := hcov c₂ (hx ▸ mem_chart_source ℂ (OnePoint.infty : RiemannSphere))
        exact ⟨mkSet c₂ b, Or.inr ⟨b, hbB, rfl⟩, hxb, hbsub⟩
      · have hxc₁ : x ∈ c₁.source := by
          have h1 : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
          have heq : chartAt ℂ x = c₁ := by
            dsimp only [c₁]
            rw [ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise.chartAt_of_ne hx,
              ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise.chartAt_of_ne (OnePoint.coe_ne_infty (0 : ℂ))]
          rwa [heq] at h1
        obtain ⟨b, hbB, hxb, hbsub⟩ := hcov c₁ hxc₁
        exact ⟨mkSet c₁ b, Or.inl ⟨b, hbB, rfl⟩, hxb, hbsub⟩
  exact ⟨⟨s, hs_cnt, hs_basis.eq_generateFrom⟩⟩

instance : SecondCountableTopology D.TotalSpace := by
  haveI : SecondCountableTopology D.Base := inferInstance
  haveI : SecondCountableTopology (D.V → RiemannSphere) := inferInstance
  haveI : SecondCountableTopology (D.Base × (D.V → RiemannSphere)) := inferInstance
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Projection `TotalSpace D → Base D`. -/
def totalProj (p : D.TotalSpace) : D.Base := p.1.1

theorem continuous_totalProj : Continuous D.totalProj :=
  continuous_fst.comp continuous_subtype_val

theorem isClosed_totalSpace :
    IsClosed {p : D.Base × (D.V → RiemannSphere) |
      ∀ e : D.Edge, EdgeRel (D.edgeAttach p.1 e) (D.tCoord p.1 e) (p.2 (D.parent e)) (p.2 e.1)} := by
  have heq : {p : D.Base × (D.V → RiemannSphere) |
      ∀ e : D.Edge, EdgeRel (D.edgeAttach p.1 e) (D.tCoord p.1 e) (p.2 (D.parent e)) (p.2 e.1)} =
      ⋂ e : D.Edge, (fun p : D.Base × (D.V → RiemannSphere) =>
        (D.edgeAttach p.1 e, D.tCoord p.1 e, p.2 (D.parent e), p.2 e.1)) ⁻¹'
        {q : ℂ × ℂ × RiemannSphere × RiemannSphere | EdgeRel q.1 q.2.1 q.2.2.1 q.2.2.2} := by
    ext p; simp
  rw [heq]
  refine isClosed_iInter fun e => isClosed_edgeRel.preimage ?_
  have h1 : Continuous (fun p : D.Base × (D.V → RiemannSphere) => D.edgeAttach p.1 e) :=
    ((D.attachCoord_contDiff (D.parent e) (.inl ⟨e, rfl⟩)).continuous.comp continuous_subtype_val).comp
      continuous_fst
  have h2 : Continuous (fun p : D.Base × (D.V → RiemannSphere) => D.tCoord p.1 e) :=
    ((continuous_apply _).comp continuous_subtype_val).comp continuous_fst
  have h3 : Continuous (fun p : D.Base × (D.V → RiemannSphere) => p.2 (D.parent e)) :=
    (continuous_apply _).comp continuous_snd
  have h4 : Continuous (fun p : D.Base × (D.V → RiemannSphere) => p.2 e.1) :=
    (continuous_apply _).comp continuous_snd
  exact h1.prod_mk (h2.prod_mk (h3.prod_mk h4))

/-- Properness of `totalProj : TotalSpace D → Base D`. -/
theorem proper_totalProj (K : Set D.Base) (hK : IsCompact K) :
    IsCompact (D.totalProj ⁻¹' K) := by
  have hprod : IsCompact (K ×ˢ (univ : Set (D.V → RiemannSphere))) :=
    hK.prod isCompact_univ
  have hcl : IsClosed ({p : D.Base × (D.V → RiemannSphere) |
      ∀ e : D.Edge, EdgeRel (D.edgeAttach p.1 e) (D.tCoord p.1 e) (p.2 (D.parent e)) (p.2 e.1)} ∩
      (K ×ˢ (univ : Set (D.V → RiemannSphere)))) :=
    D.isClosed_totalSpace.inter (hK.isClosed.prod isClosed_univ)
  have hcomp : IsCompact ({p : D.Base × (D.V → RiemannSphere) |
      ∀ e : D.Edge, EdgeRel (D.edgeAttach p.1 e) (D.tCoord p.1 e) (p.2 (D.parent e)) (p.2 e.1)} ∩
      (K ×ˢ (univ : Set (D.V → RiemannSphere)))) :=
    hprod.of_isClosed_subset hcl inter_subset_right
  have himg : Subtype.val '' (D.totalProj ⁻¹' K) =
      {p : D.Base × (D.V → RiemannSphere) |
        ∀ e : D.Edge, EdgeRel (D.edgeAttach p.1 e) (D.tCoord p.1 e) (p.2 (D.parent e)) (p.2 e.1)} ∩
      (K ×ˢ (univ : Set (D.V → RiemannSphere))) := by
    ext p
    constructor
    · rintro ⟨⟨p, hp⟩, hK', rfl⟩
      exact ⟨hp, hK', mem_univ _⟩
    · rintro ⟨hp, hK', _⟩
      exact ⟨⟨p, hp⟩, hK', rfl⟩
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert hcomp using 1

/-! ### Rational propagation and coordinate bounds -/

/-- Propagate a finite coordinate `w : ℂ` on vertex `v` UP to all ancestors `u` of `v`. -/
def propUp (b : D.Base) (v : D.V) (w : ℂ) (u : D.V) : Option ℂ :=
  if u = v then some w
  else if h : v ≠ D.root then
    propUp b (D.parent ⟨v, h⟩) (D.edgeAttach b ⟨v, h⟩ + D.tCoord b ⟨v, h⟩ * w) u
  else none
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, h⟩

theorem propUp_self (b : D.Base) (v : D.V) (w : ℂ) : D.propUp b v w v = some w := by
  unfold propUp; simp

theorem propUp_isSome_iff (b : D.Base) (v : D.V) (w : ℂ) (u : D.V) :
    (D.propUp b v w u).isSome ↔ D.isAnc u v := by
  unfold propUp isAnc
  split_ifs with h1 h2
  · simp
  · exact propUp_isSome_iff b (D.parent ⟨v, h2⟩) _ u
  · simp
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, h2⟩

/-- Norm and disk-localization bounds for `propUp`: if `‖w‖ < M + 3`, every strict ancestor
value `z_u` lies strictly inside the disk of radius `ρ / 2` around the child edge leading to `v`! -/
theorem propUp_bounds (b : D.Base) (v : D.V) (w : ℂ) (hw : ‖w‖ < D.M + 3) (u : D.V) (z : ℂ)
    (hz : D.propUp b v w u = some z) :
    ‖z‖ < D.M + 3 ∧
      (u ≠ v → ∃ e : D.Edge, D.parent e = u ∧ D.isAnc e.1 v ∧ ‖z - D.edgeAttach b e‖ < D.ρ / 2) := by
  unfold propUp at hz
  split_ifs at hz with h1 h2
  · subst h1
    cases hz
    exact ⟨hw, fun h => absurd rfl h⟩
  · let e₀ : D.Edge := ⟨v, h2⟩
    let w' := D.edgeAttach b e₀ + D.tCoord b e₀ * w
    have hw'_sub : ‖w' - D.edgeAttach b e₀‖ < D.ρ / 2 := by
      have heq : w' - D.edgeAttach b e₀ = D.tCoord b e₀ * w := by ring
      rw [heq, norm_mul]
      have h1' := D.norm_tCoord_lt b e₀
      have hmul : ‖D.tCoord b e₀‖ * ‖w‖ < D.ε * (D.M + 3) := by
        nlinarith [norm_nonneg (D.tCoord b e₀), norm_nonneg w, D.hε_pos]
      exact hmul.trans D.hε_mul
    have hw'_norm : ‖w'‖ < D.M + 3 := by
      have htri : ‖w'‖ ≤ ‖w' - D.edgeAttach b e₀‖ + ‖D.edgeAttach b e₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w' - D.edgeAttach b e₀) (D.edgeAttach b e₀)
      have ha : ‖D.edgeAttach b e₀‖ < D.M - 1 := D.norm_attachCoord_lt b (D.parent e₀) (.inl ⟨e₀, rfl⟩)
      linarith only [htri, hw'_sub, ha, D.hρ_le]
    obtain ⟨hzn, hze⟩ := propUp_bounds b (D.parent e₀) w' hw'_norm u z hz
    refine ⟨hzn, fun huv => ?_⟩
    by_cases hup : u = D.parent e₀
    · subst hup
      rw [D.propUp_self] at hz
      cases hz
      exact ⟨e₀, rfl, D.isAnc_refl v, hw'_sub⟩
    · obtain ⟨e, heu, heanc, hed⟩ := hze hup
      exact ⟨e, heu, D.isAnc_trans heanc (D.isAnc_edge_parent e₀), hed⟩
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, h2⟩

theorem propUp_edge (b : D.Base) (v : D.V) (w : ℂ) (e : D.Edge) (z : ℂ)
    (hz : D.propUp b v w e.1 = some z) :
    D.propUp b v w (D.parent e) = some (D.edgeAttach b e + D.tCoord b e * z) := by
  by_cases h1 : e.1 = v
  · subst h1
    rw [D.propUp_self] at hz
    cases hz
    have hne : D.parent e ≠ e.1 := fun h => by
      have := D.depth_parent e; rw [h] at this; omega
    unfold propUp
    rw [if_neg hne, dif_pos e.2]
    have hpe : (⟨e.1, e.2⟩ : D.Edge) = e := Subtype.ext rfl
    rw [D.propUp_self]
  · unfold propUp at hz
    rw [if_neg h1] at hz
    by_cases hv : v ≠ D.root
    · rw [dif_pos hv] at hz
      have hne_p : D.parent e ≠ v := by
        intro hpv
        have hanc := (D.propUp_isSome_iff b (D.parent ⟨v, hv⟩) _ e.1).mp (by rw [hz]; rfl)
        have d1 := D.depth_le_of_isAnc hanc
        have d2 : D.depth (D.parent ⟨v, hv⟩) < D.depth v := D.depth_parent ⟨v, hv⟩
        have d3 : D.depth (D.parent e) < D.depth e.1 := D.depth_parent e
        rw [hpv] at d3
        omega
      unfold propUp
      rw [if_neg hne_p, dif_pos hv]
      exact propUp_edge b (D.parent ⟨v, hv⟩) _ e z hz
    · rw [dif_neg hv] at hz; cases hz
termination_by D.depth v
decreasing_by exact D.depth_parent ⟨v, hv⟩

/-- Downward step along an edge `e`: from parent coordinate `zp` compute child coordinate `z_c`
with `1 / z_c = t_e / (zp - a_e)`. -/
def stepDown (a t : ℂ) (zp : RiemannSphere) : RiemannSphere :=
  proj ((homRep zp).1 - a * (homRep zp).2) (t * (homRep zp).2)

/-- Near-infinity predicate `NearInf M z`: either `z = ∞` or `‖z‖ > M + 2` (i.e., `‖1/z‖ < 1/(M+2)`). -/
def NearInf (M : ℝ) (z : RiemannSphere) : Prop :=
  RiemannSphere.inv z ≠ OnePoint.infty ∧ ‖RiemannSphere.toC (RiemannSphere.inv z)‖ < 1 / (M + 2)

theorem nearInf_infty {M : ℝ} (hM : 2 ≤ M) : NearInf M OnePoint.infty := by
  refine ⟨by rw [RiemannSphere.inv_infty]; exact OnePoint.coe_ne_infty 0, ?_⟩
  rw [RiemannSphere.inv_infty, RiemannSphere.toC_coe, norm_zero]
  positivity

theorem nearInf_proj_one {M : ℝ} {y : ℂ} (hy : ‖y‖ < 1 / (M + 2)) :
    NearInf M (proj 1 y) := by
  refine ⟨?_, ?_⟩
  · rw [inv_proj (Or.inl one_ne_zero), proj_ne_zero_right one_ne_zero]
    exact OnePoint.coe_ne_infty _
  · rw [toC_inv_proj one_ne_zero, div_one]; exact hy

theorem stepDown_of_coe {a t z : ℂ} :
    stepDown a t (OnePoint.some z) = proj (z - a) t := by
  simp [stepDown]

theorem stepDown_of_nearInf {a t : ℂ} {zp : RiemannSphere}
    (ha : ‖a‖ < D.M - 1) (ht : ‖t‖ < D.ε) (hz : NearInf D.M zp) :
    NearInf D.M (stepDown a t zp) ∧ EdgeRel a t zp (stepDown a t zp) := by
  obtain ⟨hinv_ne, hinv_lt⟩ := hz
  set y := RiemannSphere.toC (RiemannSphere.inv zp) with hydef
  have hzp : zp = proj 1 y := by
    have h1 : RiemannSphere.inv zp = OnePoint.some y := by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hinv_ne
      have hwy : w = y := by rw [hydef, ← hw]; rfl
      rw [← hwy, hw]
    have h2 := congrArg RiemannSphere.inv h1
    rw [RiemannSphere.inv_inv] at h2
    rw [h2]
    by_cases hy0 : y = 0
    · rw [hy0, proj_zero_right, RiemannSphere.inv_coe, if_pos rfl]
    · rw [RiemannSphere.inv_coe, if_neg hy0, proj_ne_zero_right hy0, one_div]
  have hMpos : 0 < D.M + 2 := by linarith only [D.hM]
  have hay_lt : ‖a * y‖ < (D.M - 1) / (D.M + 2) := by
    rw [norm_mul]
    have hM1 : 0 < D.M - 1 := by linarith only [D.hM]
    have hmul : ‖a‖ * ‖y‖ < (D.M - 1) * (1 / (D.M + 2)) := by
      nlinarith [norm_nonneg a, norm_nonneg y]
    rwa [mul_one_div] at hmul
  have hdenom_ne : 1 - a * y ≠ 0 := by
    have hlt1 : ‖a * y‖ < 1 := hay_lt.trans ((div_lt_one hMpos).mpr (by linarith only [D.hM]))
    intro h0
    have : ‖a * y‖ = 1 := by rw [show a * y = 1 by linear_combination -h0, norm_one]
    linarith only [this, hlt1]
  have hstep : stepDown a t zp = proj (1 - a * y) (t * y) := by
    unfold stepDown
    by_cases hy0 : y = 0
    · have hinf : zp = OnePoint.infty := by rw [hzp, hy0, proj_zero_right]
      rw [hinf, hy0]; simp [proj]
    · have hcoe : zp = OnePoint.some (1 / y) := by rw [hzp, proj_ne_zero_right hy0]
      rw [hcoe, homRep_coe]
      have h1 : (1 / y - a * 1) = y⁻¹ * (1 - a * y) := by field_simp [hy0]; ring
      have h2 : t * 1 = y⁻¹ * (t * y) := by field_simp [hy0]
      rw [h1, h2, proj_smul (inv_ne_zero hy0)]
  have hnorm_den : 3 / (D.M + 2) < ‖1 - a * y‖ := by
    have hrev : 1 - ‖a * y‖ ≤ ‖1 - a * y‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (a * y)
    have hcalc : 1 - (D.M - 1) / (D.M + 2) = 3 / (D.M + 2) := by field_simp; ring
    linarith only [hrev, hay_lt, hcalc]
  have hratio : ‖(t * y) / (1 - a * y)‖ < 1 / (D.M + 2) := by
    rw [norm_div, norm_mul]
    have hden_pos : 0 < ‖1 - a * y‖ := (by positivity : (0 : ℝ) < 3 / (D.M + 2)).trans hnorm_den
    rw [div_lt_iff₀ hden_pos]
    have hpos1 : (0 : ℝ) < 1 / (D.M + 2) := by positivity
    have hrhs : 3 / (D.M + 2) * (1 / (D.M + 2)) < 1 / (D.M + 2) * ‖1 - a * y‖ := by
      have := mul_lt_mul_of_pos_left hnorm_den hpos1
      linarith only [this]
    have hε_small : D.ε * (D.M + 2) < 3 := by
      nlinarith [D.hε_mul, D.hρ_le, D.hM, D.hε_pos]
    have h1 : ‖t‖ * ‖y‖ < 3 / (D.M + 2) * (1 / (D.M + 2)) := by
      have ht3 : ‖t‖ < 3 / (D.M + 2) := (lt_div_iff₀ hMpos).mpr (by nlinarith [ht, hε_small, D.hM])
      nlinarith [norm_nonneg t, norm_nonneg y, hinv_lt, ht3, hpos1]
    linarith only [h1, hrhs]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    have heq : proj (1 - a * y) (t * y) = proj 1 ((t * y) / (1 - a * y)) := by
      conv_rhs => rw [← proj_smul hdenom_ne]
      rw [mul_one, mul_div_cancel₀ _ hdenom_ne]
    rw [heq]
    exact nearInf_proj_one hratio
  · rw [hstep, hzp]
    rw [edgeRel_proj (U := (1, y)) (V := (1 - a * y, t * y)) (Or.inl one_ne_zero) (Or.inl hdenom_ne)]
    ring

theorem stepDown_of_sep {a t z : ℂ} (ht : ‖t‖ < D.ε) (hsep : D.ρ / 2 < ‖z - a‖) :
    NearInf D.M (stepDown a t (OnePoint.some z)) ∧ EdgeRel a t (OnePoint.some z) (stepDown a t (OnePoint.some z)) := by
  have hne : z - a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsep; linarith only [hsep, D.hρ_pos]
  have hstep : stepDown a t (OnePoint.some z) = proj (z - a) t := stepDown_of_coe
  have hratio : ‖t / (z - a)‖ < 1 / (D.M + 2) := by
    rw [norm_div]
    have hpos : 0 < ‖z - a‖ := (by linarith only [D.hρ_pos] : (0 : ℝ) < D.ρ / 2).trans hsep
    have hMpos : 0 < D.M + 2 := by linarith only [D.hM]
    have hpos1 : (0 : ℝ) < 1 / (D.M + 2) := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : D.ε < 1 / (D.M + 2) * (D.ρ / 2) := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hMpos]
      nlinarith [D.hε_mul, D.hε_pos]
    have h2 : 1 / (D.M + 2) * (D.ρ / 2) < 1 / (D.M + 2) * ‖z - a‖ :=
      mul_lt_mul_of_pos_left hsep hpos1
    linarith only [ht, h1, h2]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    have heq : proj (z - a) t = proj 1 (t / (z - a)) := by
      conv_rhs => rw [← proj_smul hne]
      rw [mul_one, mul_div_cancel₀ _ hne]
    rw [heq]
    exact nearInf_proj_one hratio
  · rw [hstep]
    have h1 : OnePoint.some z = proj z 1 := by rw [proj_ne_zero_right one_ne_zero, div_one]
    rw [h1, edgeRel_proj (U := (z, 1)) (V := (z - a, t)) (Or.inr one_ne_zero) (Or.inl hne)]
    ring

/-! ### Propagation constructors for vertex, root-infinity, and edge charts -/

/-- Complete propagation from a finite coordinate `w₀ : ℂ` on vertex `v₀` across the entire tree. -/
def propVertex (b : D.Base) (v₀ : D.V) (w₀ : ℂ) (u : D.V) : RiemannSphere :=
  match D.propUp b v₀ w₀ u with
  | some z => OnePoint.some z
  | none =>
    if h : u ≠ D.root then
      let e : D.Edge := ⟨u, h⟩
      stepDown (D.edgeAttach b e) (D.tCoord b e) (propVertex b v₀ w₀ (D.parent e))
    else OnePoint.infty
termination_by D.depth u
decreasing_by exact D.depth_parent ⟨u, h⟩

/-- Complete propagation from `y₀ = 1 / z_{root}` near `0` (for the `U_{root}^inf` chart). -/
def propRootInf (b : D.Base) (y₀ : ℂ) (u : D.V) : RiemannSphere :=
  if h : u ≠ D.root then
    let e : D.Edge := ⟨u, h⟩
    stepDown (D.edgeAttach b e) (D.tCoord b e) (propRootInf b y₀ (D.parent e))
  else proj 1 y₀
termination_by D.depth u
decreasing_by exact D.depth_parent ⟨u, h⟩

/-- Complete propagation for an edge chart `e₀ = (u₀ → v₀)` with `z_{u₀} = a_{e₀} + x`, `1/z_{v₀} = y`. -/
def propEdge (b : D.Base) (e₀ : D.Edge) (x y : ℂ) (u : D.V) : RiemannSphere :=
  if u = e₀.1 then proj 1 y
  else if D.isAnc e₀.1 u then
    if h : u ≠ D.root then
      let e : D.Edge := ⟨u, h⟩
      stepDown (D.edgeAttach b e) (D.tCoord b e) (propEdge b e₀ x y (D.parent e))
    else OnePoint.infty
  else D.propVertex b (D.parent e₀) (D.edgeAttach b e₀ + x) u
termination_by D.depth u
decreasing_by exact D.depth_parent ⟨u, h⟩

/-! ### Uniqueness and validity of propagation -/

theorem edgeRel_unique_left_of_coe {a t v : ℂ} {zu : RiemannSphere}
    (h : EdgeRel a t zu (OnePoint.some v)) : zu = OnePoint.some (a + t * v) := by
  induction zu using OnePoint.rec with
  | infty => exact (edgeRel_infty_coe a t v |>.mp h).elim
  | coe u =>
    have hu := (edgeRel_coe_coe a t u v).mp h
    apply congrArg OnePoint.some
    linear_combination hu

theorem edgeRel_unique_right {a t : ℂ} {zp zv : RiemannSphere}
    (hzp : zp ≠ OnePoint.some a) (h : EdgeRel a t zp zv) :
    zv = stepDown a t zp := by
  induction zp using OnePoint.rec with
  | infty =>
    induction zv using OnePoint.rec with
    | infty => simp [stepDown, proj]
    | coe v => exact (edgeRel_infty_coe a t v |>.mp h).elim
  | coe z =>
    rw [stepDown_of_coe]
    by_cases ht : t = 0
    · subst ht
      rcases (edgeRel_zero_iff a _ _).mp h with h1 | h2
      · exact absurd h1 hzp
      · rw [h2, proj_zero_right]
    · rw [edgeRel_ne_zero_iff ht] at h
      induction zv using OnePoint.rec with
      | infty => exact absurd h (OnePoint.coe_ne_infty z)
      | coe v =>
        have hv : z = a + t * v := OnePoint.coe_injective h
        rw [proj_ne_zero_right ht]
        apply congrArg OnePoint.some
        field_simp [ht]
        linear_combination -hv

theorem nearInf_ne_coe {M : ℝ} {z : RiemannSphere} {a : ℂ} (hM : 2 ≤ M)
    (ha : ‖a‖ < M - 1) (hz : NearInf M z) : z ≠ OnePoint.some a := by
  intro heq
  subst heq
  by_cases ha0 : a = 0
  · subst ha0
    exact hz.1 (by rw [RiemannSphere.inv_coe, if_pos rfl])
  · have hinv := hz.2
    rw [RiemannSphere.inv_coe, if_neg ha0, RiemannSphere.toC_coe, norm_inv] at hinv
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hMpos : 0 < M + 2 := by linarith only [hM]
    rw [one_div, inv_lt_inv₀ ha_pos hMpos] at hinv
    linarith only [ha, hinv]

theorem propVertex_spec (b : D.Base) (v₀ : D.V) (w₀ : ℂ) (hw₀ : ‖w₀‖ < D.M + 3)
    (hsep : ∀ e : D.Edge, D.parent e = v₀ → D.ρ / 2 < ‖w₀ - D.edgeAttach b e‖) :
    (∀ u : D.V, (∀ z, D.propUp b v₀ w₀ u = some z → D.propVertex b v₀ w₀ u = OnePoint.some z) ∧
      (D.propUp b v₀ w₀ u = none → NearInf D.M (D.propVertex b v₀ w₀ u))) ∧
    (∀ e : D.Edge, EdgeRel (D.edgeAttach b e) (D.tCoord b e)
      (D.propVertex b v₀ w₀ (D.parent e)) (D.propVertex b v₀ w₀ e.1)) := by
  have hmain : ∀ d (u : D.V), D.depth u = d →
      ((∀ z, D.propUp b v₀ w₀ u = some z → D.propVertex b v₀ w₀ u = OnePoint.some z) ∧
       (D.propUp b v₀ w₀ u = none → NearInf D.M (D.propVertex b v₀ w₀ u))) ∧
      (∀ (hu : u ≠ D.root), EdgeRel (D.edgeAttach b ⟨u, hu⟩) (D.tCoord b ⟨u, hu⟩)
        (D.propVertex b v₀ w₀ (D.parent ⟨u, hu⟩)) (D.propVertex b v₀ w₀ u)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hdu
      have hval : ∀ z, D.propUp b v₀ w₀ u = some z → D.propVertex b v₀ w₀ u = OnePoint.some z := by
        intro z hz
        unfold propVertex; rw [hz]
      by_cases hup : (D.propUp b v₀ w₀ u).isSome
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hup
        refine ⟨⟨hval, fun hn => by rw [hz] at hn; cases hn⟩, fun hu => ?_⟩
        let e : D.Edge := ⟨u, hu⟩
        have hpar := D.propUp_edge b v₀ w₀ e z hz
        rw [hval z hz]
        have hpar_val : D.propVertex b v₀ w₀ (D.parent e) =
            OnePoint.some (D.edgeAttach b e + D.tCoord b e * z) := by
          unfold propVertex; rw [hpar]
        rw [hpar_val, edgeRel_coe_coe]
        ring
      · have hnone : D.propUp b v₀ w₀ u = none := Option.not_isSome_iff_eq_none.mp hup
        have hu : u ≠ D.root := by
          intro hr
          have := (D.propUp_isSome_iff b v₀ w₀ D.root).mpr (D.isAnc_root v₀)
          rw [← hr, hnone] at this
          simp at this
        let e : D.Edge := ⟨u, hu⟩
        have hpar_d : D.depth (D.parent e) < d := hdu ▸ D.depth_parent e
        obtain ⟨⟨hp_some, hp_none⟩, _⟩ := ih (D.depth (D.parent e)) hpar_d (D.parent e) rfl
        have hstep_eq : D.propVertex b v₀ w₀ u =
            stepDown (D.edgeAttach b e) (D.tCoord b e) (D.propVertex b v₀ w₀ (D.parent e)) := by
          conv_lhs => unfold propVertex
          rw [hnone, dif_pos hu]
        have hne_pair : NearInf D.M (D.propVertex b v₀ w₀ u) ∧
            EdgeRel (D.edgeAttach b e) (D.tCoord b e)
              (D.propVertex b v₀ w₀ (D.parent e)) (D.propVertex b v₀ w₀ u) := by
          rw [hstep_eq]
          cases hpu : D.propUp b v₀ w₀ (D.parent e) with
          | none =>
            exact D.stepDown_of_nearInf (D.norm_attachCoord_lt b _ _) (D.norm_tCoord_lt b e)
              (hp_none hpu)
          | some zp =>
            rw [hp_some zp hpu]
            refine D.stepDown_of_sep (D.norm_tCoord_lt b e) ?_
            obtain ⟨_, hanc_e⟩ := D.propUp_bounds b v₀ w₀ hw₀ (D.parent e) zp hpu
            by_cases hpv : D.parent e = v₀
            · rw [hpv, D.propUp_self] at hpu
              cases hpu
              exact hsep e hpv
            · obtain ⟨e', he'p, he'anc, he'd⟩ := hanc_e hpv
              have he_ne : e ≠ e' := by
                intro heq
                subst heq
                have := (D.propUp_isSome_iff b v₀ w₀ e.1).mpr he'anc
                rw [show e.1 = u from rfl, hnone] at this
                simp at this
              have hbr_ne : (Sum.inl ⟨e, rfl⟩ : D.Branch (D.parent e)) ≠ Sum.inl ⟨e', he'p⟩ := by
                intro h; apply he_ne
                cases h; rfl
              have h6 := D.sep_attachCoord_gt b (D.parent e) hbr_ne
              have htri : ‖D.edgeAttach b e - D.edgeAttach b e'‖ ≤
                  ‖zp - D.edgeAttach b e‖ + ‖zp - D.edgeAttach b e'‖ := by
                have hsub := norm_sub_le_norm_sub_add_norm_sub (D.edgeAttach b e) zp (D.edgeAttach b e')
                rwa [norm_sub_rev (D.edgeAttach b e) zp] at hsub
              have he'a := D.attachCoord_inl b he'p
              rw [he'a] at h6
              have h6' : 6 * D.ρ < ‖D.edgeAttach b e - D.edgeAttach b e'‖ := h6
              linarith only [htri, h6', he'd, D.hρ_pos]
        refine ⟨⟨hval, fun _ => hne_pair.1⟩, fun hu' => ?_⟩
        exact hne_pair.2
  exact ⟨fun u => (hmain _ u rfl).1, fun e => (hmain _ e.1 rfl).2 e.2⟩

theorem propVertex_self (b : D.Base) (v₀ : D.V) (w₀ : ℂ) :
    D.propVertex b v₀ w₀ v₀ = OnePoint.some w₀ := by
  unfold propVertex; rw [D.propUp_self]

theorem eq_propVertex (p : D.TotalSpace) (v₀ : D.V) (w₀ : ℂ) (hw₀ : ‖w₀‖ < D.M + 3)
    (hsep : ∀ e : D.Edge, D.parent e = v₀ → D.ρ / 2 < ‖w₀ - D.edgeAttach p.1.1 e‖)
    (hv₀ : p.1.2 v₀ = OnePoint.some w₀) :
    p.1.2 = D.propVertex p.1.1 v₀ w₀ := by
  have hspec := D.propVertex_spec p.1.1 v₀ w₀ hw₀ hsep
  -- Step 1: agreement on all ancestors of `v₀`.
  have hup : ∀ d (v : D.V), D.depth v = d → ∀ (w : ℂ), p.1.2 v = OnePoint.some w →
      ∀ u z, D.propUp p.1.1 v w u = some z → p.1.2 u = OnePoint.some z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hdv w hw u z hz
      unfold propUp at hz
      split_ifs at hz with h1 h2
      · subst h1; cases hz; exact hw
      · let e : D.Edge := ⟨v, h2⟩
        have hpar_eq : p.1.2 (D.parent e) = OnePoint.some (D.edgeAttach p.1.1 e + D.tCoord p.1.1 e * w) :=
          edgeRel_unique_left_of_coe (hw ▸ p.2 e)
        exact ih (D.depth (D.parent e)) (hdv ▸ D.depth_parent e) (D.parent e) rfl _ hpar_eq u z hz
  have hgen : ∀ d (u : D.V), D.depth u = d → p.1.2 u = D.propVertex p.1.1 v₀ w₀ u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hdu
      cases hpu : D.propUp p.1.1 v₀ w₀ u with
      | some z =>
        rw [(hspec.1 u).1 z hpu]
        exact hup _ v₀ rfl w₀ hv₀ u z hpu
      | none =>
        have hu : u ≠ D.root := by
          intro hr
          have := (D.propUp_isSome_iff p.1.1 v₀ w₀ D.root).mpr (D.isAnc_root v₀)
          rw [hr] at hpu; rw [hpu] at this
          simp at this
        let e : D.Edge := ⟨u, hu⟩
        have hpar_eq := ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl
        have hpar_ne : D.propVertex p.1.1 v₀ w₀ (D.parent e) ≠ OnePoint.some (D.edgeAttach p.1.1 e) := by
          cases hpp : D.propUp p.1.1 v₀ w₀ (D.parent e) with
          | none =>
            exact nearInf_ne_coe D.hM (D.norm_attachCoord_lt p.1.1 _ _) ((hspec.1 (D.parent e)).2 hpp)
          | some zp =>
            rw [(hspec.1 (D.parent e)).1 zp hpp]
            intro heq
            have hzp := OnePoint.coe_injective heq
            obtain ⟨_, hanc_e⟩ := D.propUp_bounds p.1.1 v₀ w₀ hw₀ (D.parent e) zp hpp
            by_cases hpv : D.parent e = v₀
            · rw [hpv, D.propUp_self] at hpp; cases hpp
              have hs := hsep e hpv
              rw [hzp, sub_self, norm_zero] at hs
              linarith only [hs, D.hρ_pos]
            · obtain ⟨e', he'p, he'anc, he'd⟩ := hanc_e hpv
              have he_ne : e ≠ e' := by
                intro h; subst h
                have := (D.propUp_isSome_iff p.1.1 v₀ w₀ e.1).mpr he'anc
                rw [show e.1 = u from rfl, hpu] at this; simp at this
              have hbr_ne : (Sum.inl ⟨e, rfl⟩ : D.Branch (D.parent e)) ≠ Sum.inl ⟨e', he'p⟩ := by
                intro h; apply he_ne; cases h; rfl
              have h6 := D.sep_attachCoord_gt p.1.1 (D.parent e) hbr_ne
              rw [D.attachCoord_inl p.1.1 he'p] at h6
              have h6' : 6 * D.ρ < ‖D.edgeAttach p.1.1 e - D.edgeAttach p.1.1 e'‖ := h6
              rw [← hzp] at h6'
              linarith only [h6', he'd, D.hρ_pos]
        have hstep : D.propVertex p.1.1 v₀ w₀ u =
            stepDown (D.edgeAttach p.1.1 e) (D.tCoord p.1.1 e) (D.propVertex p.1.1 v₀ w₀ (D.parent e)) := by
          conv_lhs => unfold propVertex
          rw [hpu, dif_pos hu]
        rw [hstep]
        exact edgeRel_unique_right (hpar_eq.symm ▸ hpar_ne) (p.2 e) |>.trans (by rw [hpar_eq])
  exact funext fun u => hgen _ u rfl

theorem propRootInf_spec (b : D.Base) (y₀ : ℂ) (hy₀ : ‖y₀‖ < 1 / (D.M + 2)) :
    (∀ u : D.V, NearInf D.M (D.propRootInf b y₀ u)) ∧
    D.propRootInf b y₀ D.root = proj 1 y₀ ∧
    (∀ e : D.Edge, EdgeRel (D.edgeAttach b e) (D.tCoord b e)
      (D.propRootInf b y₀ (D.parent e)) (D.propRootInf b y₀ e.1)) := by
  have hmain : ∀ d (u : D.V), D.depth u = d → NearInf D.M (D.propRootInf b y₀ u) ∧
      ∀ (hu : u ≠ D.root), EdgeRel (D.edgeAttach b ⟨u, hu⟩) (D.tCoord b ⟨u, hu⟩)
        (D.propRootInf b y₀ (D.parent ⟨u, hu⟩)) (D.propRootInf b y₀ u) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hdu
      by_cases hu : u ≠ D.root
      · let e : D.Edge := ⟨u, hu⟩
        have hp := (ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl).1
        have hst : D.propRootInf b y₀ u =
            stepDown (D.edgeAttach b e) (D.tCoord b e) (D.propRootInf b y₀ (D.parent e)) := by
          conv_lhs => unfold propRootInf
          rw [dif_pos hu]
        rw [hst]
        have h2 := D.stepDown_of_nearInf (D.norm_attachCoord_lt b (D.parent e) (.inl ⟨e, rfl⟩))
          (D.norm_tCoord_lt b e) hp
        exact ⟨h2.1, fun _ => h2.2⟩
      · push_neg at hu; subst hu
        have hr : D.propRootInf b y₀ D.root = proj 1 y₀ := by unfold propRootInf; simp
        rw [hr]
        exact ⟨nearInf_proj_one hy₀, fun h => absurd rfl h⟩
  exact ⟨fun u => (hmain _ u rfl).1, by unfold propRootInf; simp, fun e => (hmain _ e.1 rfl).2 e.2⟩

theorem eq_propRootInf (p : D.TotalSpace) (y₀ : ℂ) (hy₀ : ‖y₀‖ < 1 / (D.M + 2))
    (hroot : p.1.2 D.root = proj 1 y₀) :
    p.1.2 = D.propRootInf p.1.1 y₀ := by
  have hspec := D.propRootInf_spec p.1.1 y₀ hy₀
  have hgen : ∀ d (u : D.V), D.depth u = d → p.1.2 u = D.propRootInf p.1.1 y₀ u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hdu
      by_cases hu : u ≠ D.root
      · let e : D.Edge := ⟨u, hu⟩
        have hpar := ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl
        have hne : D.propRootInf p.1.1 y₀ (D.parent e) ≠ OnePoint.some (D.edgeAttach p.1.1 e) :=
          nearInf_ne_coe D.hM (D.norm_attachCoord_lt p.1.1 _ _) (hspec.1 (D.parent e))
        have hst : D.propRootInf p.1.1 y₀ u =
            stepDown (D.edgeAttach p.1.1 e) (D.tCoord p.1.1 e) (D.propRootInf p.1.1 y₀ (D.parent e)) := by
          conv_lhs => unfold propRootInf
          rw [dif_pos hu]
        rw [hst]
        exact (edgeRel_unique_right (hpar.symm ▸ hne) (p.2 e)).trans (by rw [hpar])
      · push_neg at hu; subst hu
        rw [hroot, hspec.2.1]
  exact funext fun u => hgen _ u rfl

theorem propEdge_spec (b : D.Base) (e₀ : D.Edge) (x y : ℂ)
    (hx : ‖x‖ < 2 * D.ρ) (hy : ‖y‖ < 1 / (D.M + 2)) (hxy : D.tCoord b e₀ = x * y) :
    (∀ u : D.V, D.isAnc e₀.1 u → NearInf D.M (D.propEdge b e₀ x y u)) ∧
    (∀ u : D.V, ¬ D.isAnc e₀.1 u →
      D.propUp b (D.parent e₀) (D.edgeAttach b e₀ + x) u = none →
      NearInf D.M (D.propEdge b e₀ x y u)) ∧
    D.propEdge b e₀ x y (D.parent e₀) = OnePoint.some (D.edgeAttach b e₀ + x) ∧
    D.propEdge b e₀ x y e₀.1 = proj 1 y ∧
    (∀ e : D.Edge, EdgeRel (D.edgeAttach b e) (D.tCoord b e)
      (D.propEdge b e₀ x y (D.parent e)) (D.propEdge b e₀ x y e.1)) := by
  let w₀ := D.edgeAttach b e₀ + x
  have hw₀ : ‖w₀‖ < D.M + 3 := by
    have ha : ‖D.edgeAttach b e₀‖ < D.M - 1 := D.norm_attachCoord_lt b (D.parent e₀) (.inl ⟨e₀, rfl⟩)
    have htri : ‖w₀‖ ≤ ‖D.edgeAttach b e₀‖ + ‖x‖ := norm_add_le (D.edgeAttach b e₀) x
    linarith only [htri, ha, hx, D.hρ_le]
  have hnot_anc_par : ¬ D.isAnc e₀.1 (D.parent e₀) := by
    intro h
    have d1 := D.depth_le_of_isAnc h
    have d2 := D.depth_parent e₀
    omega
  have hpar_val : D.propEdge b e₀ x y (D.parent e₀) = OnePoint.some w₀ := by
    unfold propEdge
    have hne : D.parent e₀ ≠ e₀.1 := fun h => hnot_anc_par (h ▸ D.isAnc_refl _)
    rw [if_neg hne, if_neg hnot_anc_par, D.propVertex_self]
  have hchild_val : D.propEdge b e₀ x y e₀.1 = proj 1 y := by
    unfold propEdge; simp
  have hsep_other : ∀ e : D.Edge, D.parent e = D.parent e₀ → e ≠ e₀ →
      D.ρ / 2 < ‖w₀ - D.edgeAttach b e‖ := by
    intro e hep hne
    have hbr : (Sum.inl ⟨e₀, rfl⟩ : D.Branch (D.parent e₀)) ≠ Sum.inl ⟨e, hep⟩ := by
      intro h; apply hne; cases h; rfl
    have h6 := D.sep_attachCoord_gt b (D.parent e₀) hbr
    rw [D.attachCoord_inl b hep] at h6
    have h6' : 6 * D.ρ < ‖D.edgeAttach b e₀ - D.edgeAttach b e‖ := h6
    have htri : ‖D.edgeAttach b e₀ - D.edgeAttach b e‖ ≤ ‖w₀ - D.edgeAttach b e‖ + ‖x‖ := by
      have : D.edgeAttach b e₀ - D.edgeAttach b e = (w₀ - D.edgeAttach b e) - x := by
        dsimp only [w₀]; ring
      rw [this]; exact norm_sub_le _ _
    linarith only [htri, h6', hx, D.hρ_pos]
  have hmain : ∀ d (u : D.V), D.depth u = d →
      (D.isAnc e₀.1 u → NearInf D.M (D.propEdge b e₀ x y u)) ∧
      (¬ D.isAnc e₀.1 u →
        (∀ z, D.propUp b (D.parent e₀) w₀ u = some z → D.propEdge b e₀ x y u = OnePoint.some z) ∧
        (D.propUp b (D.parent e₀) w₀ u = none → NearInf D.M (D.propEdge b e₀ x y u))) ∧
      (∀ (hu : u ≠ D.root), EdgeRel (D.edgeAttach b ⟨u, hu⟩) (D.tCoord b ⟨u, hu⟩)
        (D.propEdge b e₀ x y (D.parent ⟨u, hu⟩)) (D.propEdge b e₀ x y u)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hdu
      by_cases hue : u = e₀.1
      · subst hue
        refine ⟨fun _ => hchild_val ▸ nearInf_proj_one hy, fun h => absurd (D.isAnc_refl _) h, fun hu => ?_⟩
        have heq : (⟨e₀.1, hu⟩ : D.Edge) = e₀ := Subtype.ext rfl
        rw [heq, hpar_val, hchild_val, hxy]
        have h1 : OnePoint.some w₀ = proj w₀ 1 := by rw [proj_ne_zero_right one_ne_zero, div_one]
        rw [h1, edgeRel_proj (U := (w₀, 1)) (V := (1, y)) (Or.inr one_ne_zero) (Or.inl one_ne_zero)]
        dsimp only [w₀]; ring
      · by_cases hanc : D.isAnc e₀.1 u
        · obtain ⟨hu, hpar_anc⟩ := D.isAnc_parent_of_ne hanc (Ne.symm hue)
          let e : D.Edge := ⟨u, hu⟩
          have hp_near := (ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl).1 hpar_anc
          have hst : D.propEdge b e₀ x y u =
              stepDown (D.edgeAttach b e) (D.tCoord b e) (D.propEdge b e₀ x y (D.parent e)) := by
            conv_lhs => unfold propEdge
            rw [if_neg hue, if_pos hanc, dif_pos hu]
          have h2 := D.stepDown_of_nearInf (D.norm_attachCoord_lt b (D.parent e) (.inl ⟨e, rfl⟩))
            (D.norm_tCoord_lt b e) hp_near
          exact ⟨fun _ => hst ▸ h2.1, fun h => absurd hanc h, fun _ => hst ▸ h2.2⟩
        · have hpe_eq : D.propEdge b e₀ x y u = D.propVertex b (D.parent e₀) w₀ u := by
            unfold propEdge; rw [if_neg hue, if_neg hanc]
          have hval : ∀ z, D.propUp b (D.parent e₀) w₀ u = some z →
              D.propEdge b e₀ x y u = OnePoint.some z := by
            intro z hz; rw [hpe_eq]; unfold propVertex; rw [hz]
          by_cases hup : (D.propUp b (D.parent e₀) w₀ u).isSome
          · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hup
            refine ⟨fun h => absurd h hanc, fun _ => ⟨hval, fun hn => by rw [hz] at hn; cases hn⟩, fun hu => ?_⟩
            let e : D.Edge := ⟨u, hu⟩
            have hpar := D.propUp_edge b (D.parent e₀) w₀ e z hz
            have hpar_not_anc : ¬ D.isAnc e₀.1 (D.parent e) := by
              intro ha; exact hanc (D.isAnc_trans ha (D.isAnc_edge_parent e))
            have hpar_val' : D.propEdge b e₀ x y (D.parent e) =
                OnePoint.some (D.edgeAttach b e + D.tCoord b e * z) := by
              have hne_p : D.parent e ≠ e₀.1 := fun h => hpar_not_anc (h ▸ D.isAnc_refl _)
              unfold propEdge; rw [if_neg hne_p, if_neg hpar_not_anc]
              unfold propVertex; rw [hpar]
            rw [hval z hz, hpar_val', edgeRel_coe_coe]; ring
          · have hnone : D.propUp b (D.parent e₀) w₀ u = none := Option.not_isSome_iff_eq_none.mp hup
            have hu : u ≠ D.root := by
              intro hr
              have := (D.propUp_isSome_iff b (D.parent e₀) w₀ D.root).mpr (D.isAnc_root _)
              rw [← hr, hnone] at this; simp at this
            let e : D.Edge := ⟨u, hu⟩
            have hpar_not_anc : ¬ D.isAnc e₀.1 (D.parent e) :=
              fun ha => hanc (D.isAnc_trans ha (D.isAnc_edge_parent e))
            have hp_ih := (ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl).2.1 hpar_not_anc
            have hpar_pe : D.propEdge b e₀ x y (D.parent e) = D.propVertex b (D.parent e₀) w₀ (D.parent e) := by
              have hne_p : D.parent e ≠ e₀.1 := fun h => hpar_not_anc (h ▸ D.isAnc_refl _)
              unfold propEdge; rw [if_neg hne_p, if_neg hpar_not_anc]
            have hst : D.propEdge b e₀ x y u =
                stepDown (D.edgeAttach b e) (D.tCoord b e) (D.propEdge b e₀ x y (D.parent e)) := by
              rw [hpe_eq, hpar_pe]
              conv_lhs => unfold propVertex
              rw [hnone, dif_pos hu]
            have hpair : NearInf D.M (D.propEdge b e₀ x y u) ∧
                EdgeRel (D.edgeAttach b e) (D.tCoord b e)
                  (D.propEdge b e₀ x y (D.parent e)) (D.propEdge b e₀ x y u) := by
              rw [hst]
              cases hpu : D.propUp b (D.parent e₀) w₀ (D.parent e) with
              | none =>
                exact D.stepDown_of_nearInf (D.norm_attachCoord_lt b _ _) (D.norm_tCoord_lt b e)
                  (hp_ih.2 hpu)
              | some zp =>
                rw [hp_ih.1 zp hpu]
                refine D.stepDown_of_sep (D.norm_tCoord_lt b e) ?_
                obtain ⟨_, hanc_e⟩ := D.propUp_bounds b (D.parent e₀) w₀ hw₀ (D.parent e) zp hpu
                by_cases hpv : D.parent e = D.parent e₀
                · rw [hpv, D.propUp_self] at hpu; cases hpu
                  exact hsep_other e hpv (fun h => hue (congrArg Subtype.val h))
                · obtain ⟨e', he'p, he'anc, he'd⟩ := hanc_e hpv
                  have he_ne : e ≠ e' := by
                    intro h; subst h
                    have := (D.propUp_isSome_iff b (D.parent e₀) w₀ e.1).mpr he'anc
                    rw [show e.1 = u from rfl, hnone] at this; simp at this
                  have hbr_ne : (Sum.inl ⟨e, rfl⟩ : D.Branch (D.parent e)) ≠ Sum.inl ⟨e', he'p⟩ := by
                    intro h; apply he_ne; cases h; rfl
                  have h6 := D.sep_attachCoord_gt b (D.parent e) hbr_ne
                  rw [D.attachCoord_inl b he'p] at h6
                  have h6' : 6 * D.ρ < ‖D.edgeAttach b e - D.edgeAttach b e'‖ := h6
                  have htri : ‖D.edgeAttach b e - D.edgeAttach b e'‖ ≤
                      ‖zp - D.edgeAttach b e‖ + ‖zp - D.edgeAttach b e'‖ := by
                    have hsub := norm_sub_le_norm_sub_add_norm_sub (D.edgeAttach b e) zp (D.edgeAttach b e')
                    rwa [norm_sub_rev (D.edgeAttach b e) zp] at hsub
                  linarith only [htri, h6', he'd, D.hρ_pos]
            exact ⟨fun h => absurd h hanc, fun _ => ⟨hval, fun _ => hpair.1⟩, fun _ => hpair.2⟩
  exact ⟨fun u => (hmain _ u rfl).1, fun u hna hn => ((hmain _ u rfl).2.1 hna).2 hn,
    hpar_val, hchild_val, fun e => (hmain _ e.1 rfl).2.2 e.2⟩

theorem eq_propEdge (p : D.TotalSpace) (e₀ : D.Edge) (x y : ℂ)
    (hx : ‖x‖ < 2 * D.ρ) (hy : ‖y‖ < 1 / (D.M + 2))
    (hu₀ : p.1.2 (D.parent e₀) = OnePoint.some (D.edgeAttach p.1.1 e₀ + x))
    (hv₀ : p.1.2 e₀.1 = proj 1 y) :
    D.tCoord p.1.1 e₀ = x * y ∧ p.1.2 = D.propEdge p.1.1 e₀ x y := by
  have hxy : D.tCoord p.1.1 e₀ = x * y := by
    have hr := p.2 e₀
    rw [hu₀, hv₀] at hr
    have h1 : OnePoint.some (D.edgeAttach p.1.1 e₀ + x) = proj (D.edgeAttach p.1.1 e₀ + x) 1 := by
      rw [proj_ne_zero_right one_ne_zero, div_one]
    rw [h1, edgeRel_proj (U := (D.edgeAttach p.1.1 e₀ + x, 1)) (V := (1, y))
      (Or.inr one_ne_zero) (Or.inl one_ne_zero)] at hr
    linear_combination -hr
  refine ⟨hxy, ?_⟩
  have hspec := D.propEdge_spec p.1.1 e₀ x y hx hy hxy
  let w₀ := D.edgeAttach p.1.1 e₀ + x
  have hw₀ : ‖w₀‖ < D.M + 3 := by
    have ha : ‖D.edgeAttach p.1.1 e₀‖ < D.M - 1 :=
      D.norm_attachCoord_lt p.1.1 (D.parent e₀) (.inl ⟨e₀, rfl⟩)
    have htri : ‖w₀‖ ≤ ‖D.edgeAttach p.1.1 e₀‖ + ‖x‖ := norm_add_le (D.edgeAttach p.1.1 e₀) x
    linarith only [htri, ha, hx, D.hρ_le]
  have hup : ∀ d (v : D.V), D.depth v = d → ∀ (w : ℂ), p.1.2 v = OnePoint.some w →
      ∀ u z, D.propUp p.1.1 v w u = some z → p.1.2 u = OnePoint.some z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hdv w hw u z hz
      unfold propUp at hz
      split_ifs at hz with h1 h2
      · subst h1; cases hz; exact hw
      · let e : D.Edge := ⟨v, h2⟩
        have hpar_eq : p.1.2 (D.parent e) = OnePoint.some (D.edgeAttach p.1.1 e + D.tCoord p.1.1 e * w) :=
          edgeRel_unique_left_of_coe (hw ▸ p.2 e)
        exact ih (D.depth (D.parent e)) (hdv ▸ D.depth_parent e) (D.parent e) rfl _ hpar_eq u z hz
  have hgen : ∀ d (u : D.V), D.depth u = d → p.1.2 u = D.propEdge p.1.1 e₀ x y u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hdu
      by_cases hue : u = e₀.1
      · subst hue; rw [hv₀, hspec.2.2.2.1]
      · by_cases hanc : D.isAnc e₀.1 u
        · obtain ⟨hu, hpar_anc⟩ := D.isAnc_parent_of_ne hanc (Ne.symm hue)
          let e : D.Edge := ⟨u, hu⟩
          have hpar := ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl
          have hne : D.propEdge p.1.1 e₀ x y (D.parent e) ≠ OnePoint.some (D.edgeAttach p.1.1 e) :=
            nearInf_ne_coe D.hM (D.norm_attachCoord_lt p.1.1 _ _) (hspec.1 (D.parent e) hpar_anc)
          have hst : D.propEdge p.1.1 e₀ x y u =
              stepDown (D.edgeAttach p.1.1 e) (D.tCoord p.1.1 e) (D.propEdge p.1.1 e₀ x y (D.parent e)) := by
            conv_lhs => unfold propEdge
            rw [if_neg hue, if_pos hanc, dif_pos hu]
          rw [hst]
          exact (edgeRel_unique_right (hpar.symm ▸ hne) (p.2 e)).trans (by rw [hpar])
        · cases hpu : D.propUp p.1.1 (D.parent e₀) w₀ u with
          | some z =>
            have hval : D.propEdge p.1.1 e₀ x y u = OnePoint.some z := by
              unfold propEdge; rw [if_neg hue, if_neg hanc]; unfold propVertex; rw [hpu]
            rw [hval]
            exact hup _ (D.parent e₀) rfl w₀ hu₀ u z hpu
          | none =>
            have hu : u ≠ D.root := by
              intro hr
              have := (D.propUp_isSome_iff p.1.1 (D.parent e₀) w₀ D.root).mpr (D.isAnc_root _)
              rw [hr] at hpu; rw [hpu] at this; simp at this
            let e : D.Edge := ⟨u, hu⟩
            have hpar := ih (D.depth (D.parent e)) (hdu ▸ D.depth_parent e) (D.parent e) rfl
            have hpar_not_anc : ¬ D.isAnc e₀.1 (D.parent e) :=
              fun ha => hanc (D.isAnc_trans ha (D.isAnc_edge_parent e))
            have hpar_pe : D.propEdge p.1.1 e₀ x y (D.parent e) =
                D.propVertex p.1.1 (D.parent e₀) w₀ (D.parent e) := by
              have hne_p : D.parent e ≠ e₀.1 := fun h => hpar_not_anc (h ▸ D.isAnc_refl _)
              unfold propEdge; rw [if_neg hne_p, if_neg hpar_not_anc]
            have hne : D.propEdge p.1.1 e₀ x y (D.parent e) ≠ OnePoint.some (D.edgeAttach p.1.1 e) := by
              cases hpp : D.propUp p.1.1 (D.parent e₀) w₀ (D.parent e) with
              | none =>
                exact nearInf_ne_coe D.hM (D.norm_attachCoord_lt p.1.1 _ _)
                  (hspec.2.1 (D.parent e) hpar_not_anc hpp)
              | some zp =>
                rw [hpar_pe]; unfold propVertex; rw [hpp]
                intro heq; have hzp := OnePoint.coe_injective heq
                obtain ⟨_, hanc_e⟩ := D.propUp_bounds p.1.1 (D.parent e₀) w₀ hw₀ (D.parent e) zp hpp
                by_cases hpv : D.parent e = D.parent e₀
                · rw [hpv, D.propUp_self] at hpp; cases hpp
                  have hbr : (Sum.inl ⟨e₀, rfl⟩ : D.Branch (D.parent e₀)) ≠ Sum.inl ⟨e, hpv⟩ := by
                    intro h
                    have hsub : (⟨e₀, rfl⟩ : {e' : D.Edge // D.parent e' = D.parent e₀}) = ⟨e, hpv⟩ :=
                      Sum.inl.inj h
                    exact hue (congrArg (fun x => x.1.1) hsub).symm
                  have h6 := D.sep_attachCoord_gt p.1.1 (D.parent e₀) hbr
                  rw [D.attachCoord_inl p.1.1 hpv] at h6
                  have h6' : 6 * D.ρ < ‖D.edgeAttach p.1.1 e₀ - D.edgeAttach p.1.1 e‖ := h6
                  have htri : ‖D.edgeAttach p.1.1 e₀ - D.edgeAttach p.1.1 e‖ ≤ ‖x‖ := by
                    have : D.edgeAttach p.1.1 e₀ - D.edgeAttach p.1.1 e = -x := by
                      dsimp only [w₀] at hzp; linear_combination hzp
                    rw [this, norm_neg]
                  linarith only [htri, h6', hx, D.hρ_pos]
                · obtain ⟨e', he'p, he'anc, he'd⟩ := hanc_e hpv
                  have he_ne : e ≠ e' := by
                    intro h; subst h
                    have := (D.propUp_isSome_iff p.1.1 (D.parent e₀) w₀ e.1).mpr he'anc
                    rw [show e.1 = u from rfl, hpu] at this; simp at this
                  have hbr_ne : (Sum.inl ⟨e, rfl⟩ : D.Branch (D.parent e)) ≠ Sum.inl ⟨e', he'p⟩ := by
                    intro h; apply he_ne; cases h; rfl
                  have h6 := D.sep_attachCoord_gt p.1.1 (D.parent e) hbr_ne
                  rw [D.attachCoord_inl p.1.1 he'p] at h6
                  have h6' : 6 * D.ρ < ‖D.edgeAttach p.1.1 e - D.edgeAttach p.1.1 e'‖ := h6
                  rw [← hzp] at h6'
                  linarith only [h6', he'd, D.hρ_pos]
            have hst : D.propEdge p.1.1 e₀ x y u =
                stepDown (D.edgeAttach p.1.1 e) (D.tCoord p.1.1 e) (D.propEdge p.1.1 e₀ x y (D.parent e)) := by
              conv_lhs => unfold propEdge
              rw [if_neg hue, if_neg hanc, hpar_pe]
              conv_lhs => unfold propVertex
              rw [hpu, dif_pos hu]
            rw [hst]
            exact (edgeRel_unique_right (hpar.symm ▸ hne) (p.2 e)).trans (by rw [hpar])
  exact funext fun u => hgen _ u rfl

end RootedTreeData

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0
