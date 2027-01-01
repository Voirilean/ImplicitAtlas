import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Normal
import ImplicitAtlas.Specs.Full.HF.StableTrajectories

/-! Stability of a Floer trajectory (Pardon, arXiv:1309.2370v6, Def. 10.2.2): finiteness of the
automorphism group forbids constant components with at most two special points and pieces
consisting of a single trivial cylinder. -/

noncomputable section

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF

section Tree

variable {k : ℕ} (T : FloerCylinderTree k)

/-- The points of the normalization lying on a node or a marked point. -/
def NodePre (x : T.Preimage) : Prop :=
  (∃ m s, x = T.bubbleNode m s) ∨ (∃ i, x = T.negPoint i) ∨ (∃ i, x = T.posPoint i)

/-- The special points of a branch. -/
def specialOn (c : T.Branch) : Set RiemannSphere := {x | NodePre T (c, x)}

theorem nodePre_of_glueRel {x y : T.Preimage} (h : T.GlueRel x y) :
    NodePre T x ∧ NodePre T y := by
  rcases h with ⟨m, hx, hy⟩ | ⟨i, hi, hx, hy⟩
  · exact ⟨Or.inl ⟨m, 0, hx⟩, Or.inl ⟨m, 1, hy⟩⟩
  · exact ⟨Or.inr (Or.inr ⟨i, hx⟩), Or.inr (Or.inl ⟨⟨i.val + 1, hi⟩, hy⟩)⟩

theorem nodePre_of_sameNode {x y : T.Preimage} (h : SameNode T x y) :
    NodePre T x ∧ NodePre T y :=
  h.elim (nodePre_of_glueRel T) fun h' => (nodePre_of_glueRel T h').symm

theorem specialOn_finite (c : T.Branch) : (specialOn T c).Finite := by
  refine Set.Finite.subset (((Set.finite_range
    (fun p : Fin T.nBubble × Fin 2 => (T.bubbleNode p.1 p.2).2)).union
      (Set.finite_range T.negEnd)).union (Set.finite_range T.posEnd)) ?_
  rintro x (⟨m, s, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
  · exact Or.inl (Or.inl ⟨(m, s), (congrArg Prod.snd h).symm⟩)
  · exact Or.inl (Or.inr ⟨i, (congrArg Prod.snd h).symm⟩)
  · exact Or.inr ⟨i, (congrArg Prod.snd h).symm⟩

/-- A main branch with at most two special points carries no bubble node. -/
theorem no_bubble_on_main (i : Fin k) (h2 : (specialOn T (T.main i)).ncard ≤ 2)
    (m : Fin T.nBubble) (s : Fin 2) : (T.bubbleNode m s).1 ≠ T.main i := by
  intro h
  set z := (T.bubbleNode m s).2 with hz
  have hb : (T.main i, z) = T.bubbleNode m s := by rw [← h]
  have hsub : ({T.negEnd i, T.posEnd i, z} : Set RiemannSphere) ⊆ specialOn T (T.main i) := by
    rintro x (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inl ⟨m, s, hb⟩
  have h1 : z ≠ T.negEnd i := fun e => (T.ends_ne_bubbleNode i m s).1 (by rw [← e]; exact hb)
  have h3 : z ≠ T.posEnd i := fun e => (T.ends_ne_bubbleNode i m s).2 (by rw [← e]; exact hb)
  have hcard : ({T.negEnd i, T.posEnd i, z} : Set RiemannSphere).ncard = 3 := by
    rw [ncard_insert_of_not_mem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨T.negEnd_ne_posEnd i, h1.symm⟩) (toFinite _),
      ncard_pair h3.symm]
  have := ncard_le_ncard hsub (specialOn_finite T _)
  omega

theorem exists_adj_of_walk {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (h : u ≠ v) : ∃ d, G.Adj u d := by
  cases w with
  | nil => exact absurd rfl h
  | cons h _ => exact ⟨_, h⟩

/-- A piece whose main branch has at most two special points consists of that branch only. -/
theorem piece_eq_main (i : Fin k) (h2 : (specialOn T (T.main i)).ncard ≤ 2)
    (c : T.Branch) (hc : T.pieceOf c = i) : c = T.main i := by
  by_contra hne
  have hconn := T.piece_connected i
  have hm : T.main i ∈ {c | T.pieceOf c = i} := T.main_piece i
  have huv : (⟨T.main i, hm⟩ : ({c | T.pieceOf c = i} : Set T.Branch)) ≠ ⟨c, hc⟩ :=
    fun e => hne (congrArg Subtype.val e).symm
  obtain ⟨w⟩ := hconn.preconnected ⟨T.main i, hm⟩ ⟨c, hc⟩
  obtain ⟨⟨d, hd⟩, had⟩ := exists_adj_of_walk w huv
  have had' : (nodeAdjacency T.bubbleNode).Adj (T.main i) d := had
  rw [nodeAdjacency, SimpleGraph.fromRel_adj] at had'
  rcases had'.2 with ⟨m, h0, -⟩ | ⟨m, -, h1⟩
  · exact no_bubble_on_main T i h2 m 0 h0
  · exact no_bubble_on_main T i h2 m 1 h1

end Tree

section Aut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  (a : FloerTrajectory σ γm γp k)

/-- An automorphism given by Möbius maps fixing all special points. -/
def autOfMob (mob : a.tree.Branch → SphereAut) (shift : Fin k → ℝ)
    (fix : ∀ c x, NodePre a.tree (c, x) → mob c x = x)
    (hcyl : ∀ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
        a.tree.cylinder i c (mob c x) =
          ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + shift i))
    (hline : ∀ (i : Fin k) (s : ℝ), a.line.line i s = a.line.line i (s + shift i))
    (hmap : ∀ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
        a.building.map i c (mob c x) = a.building.map i c x) :
    FloerTrajectory.Iso a a where
  branch := Equiv.refl _
  mob := fun c => (mob c).toEquiv
  shift := shift
  piece_eq := fun _ => rfl
  main_eq := fun _ => rfl
  mob_holomorphic := fun c => (mob c).contMDiff.mdifferentiable le_top
  mob_symm_holomorphic := fun c => (mob c).symm.contMDiff.mdifferentiable le_top
  negEnd_eq := fun i => fix _ _ (Or.inr (Or.inl ⟨i, rfl⟩))
  posEnd_eq := fun i => fix _ _ (Or.inr (Or.inr ⟨i, rfl⟩))
  glue := fun x y h => by
    have h' := nodePre_of_sameNode a.tree h
    have ex : preimageMap (Equiv.refl _) (fun c => (mob c).toEquiv) x = x :=
      Prod.ext rfl (fix _ _ h'.1)
    have ey : preimageMap (Equiv.refl _) (fun c => (mob c).toEquiv) y = y :=
      Prod.ext rfl (fix _ _ h'.2)
    rw [ex, ey]
    exact h
  glue_symm := fun x y h => by
    have h' := nodePre_of_sameNode a.tree h
    have key : ∀ z : a.tree.Preimage,
        NodePre a.tree (preimageMap (Equiv.refl _) (fun c => (mob c).toEquiv) z) →
          preimageMap (Equiv.refl _) (fun c => (mob c).toEquiv) z = z := fun z hz =>
      Prod.ext rfl ((mob z.1).injective (fix z.1 (mob z.1 z.2) hz))
    rw [key x h'.1, key y h'.2] at h
    exact h
  cylinder_eq := fun i c hc x hx => hcyl i c hc x hx
  line_rel := fun i s => hline i s
  vertex_rel := fun _ => rfl
  map_eq := fun i c hc x hx => hmap i c hc x hx
  orbit_rel := fun _ => HEq.rfl

/-- A stable trajectory has no one-parameter family of automorphisms. -/
theorem no_aut_family (hstab : Finite (FloerTrajectory.Aut a))
    (F : ℝ → FloerTrajectory.Iso a a) (c : a.tree.Branch)
    (hF : Function.Injective fun τ => ((F τ).mob c : RiemannSphere → RiemannSphere)) :
    False := by
  haveI := hstab
  have hinj : Function.Injective (F : ℝ → FloerTrajectory.Aut a) := fun x y h =>
    hF (congrArg (fun e : FloerTrajectory.Iso a a => (e.mob c : RiemannSphere → RiemannSphere)) h)
  haveI : Finite ℝ := Finite.of_injective _ hinj
  exact not_finite ℝ

/-- A bubble branch with at most two special points is not constant. -/
theorem bubble_nonconstant (hstab : Finite (FloerTrajectory.Aut a)) (c : a.tree.Branch)
    (hm : c ≠ a.tree.main (a.tree.pieceOf c)) (h2 : (specialOn a.tree c).ncard ≤ 2)
    (p : M) (hp : ∀ x, a.building.map (a.tree.pieceOf c) c x = p) : False := by
  obtain ⟨α, hα, hfix⟩ := exists_flow (specialOn a.tree c) (specialOn_finite _ _) h2
  obtain ⟨q, hq⟩ := cylinder_bubble_const a.tree _ c rfl hm
  set mob : ℝ → a.tree.Branch → SphereAut := fun τ d =>
    if d = c then α τ else Diffeomorph.refl _ _ _ with hmob
  have hc' : ∀ τ, mob τ c = α τ := fun τ => by simp [hmob]
  have hne : ∀ τ d, d ≠ c → mob τ d = Diffeomorph.refl _ _ _ := fun τ d hd => by simp [hmob, hd]
  have fix : ∀ τ d x, NodePre a.tree (d, x) → mob τ d x = x := by
    intro τ d x hx
    by_cases hd : d = c
    · subst hd
      rw [hc']
      exact hfix τ x hx
    · rw [hne τ d hd]
      rfl
  have hcyl : ∀ τ (i : Fin k) (d : a.tree.Branch), a.tree.pieceOf d = i →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i d,
        a.tree.cylinder i d (mob τ d x) =
          ((a.tree.cylinder i d x).1, (a.tree.cylinder i d x).2 + (0 : ℝ)) := by
    intro τ i d hd x _
    rw [add_zero]
    by_cases hdc : d = c
    · subst hdc
      subst hd
      rw [hq, hq]
    · rw [hne τ d hdc]
      rfl
  have hmap : ∀ τ (i : Fin k) (d : a.tree.Branch), a.tree.pieceOf d = i →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i d,
        a.building.map i d (mob τ d x) = a.building.map i d x := by
    intro τ i d hd x _
    by_cases hdc : d = c
    · subst hdc
      subst hd
      rw [hp, hp]
    · rw [hne τ d hdc]
      rfl
  refine no_aut_family a hstab
    (fun τ => autOfMob a (mob τ) (fun _ => 0) (fix τ) (hcyl τ)
      (fun i s => by rw [add_zero]) (hmap τ)) c ?_
  intro s t hst
  refine hα ?_
  change ⇑(mob s c) = ⇑(mob t c) at hst
  rwa [hc', hc'] at hst

/-- A piece with no bubbles is not a trivial cylinder over a constant flow line. -/
theorem main_nontrivial (hstab : Finite (FloerTrajectory.Aut a)) (i : Fin k)
    (h2 : (specialOn a.tree (a.tree.main i)).ncard ≤ 2)
    (hline : ∀ s s', a.line.line i s = a.line.line i s')
    (hmap : ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i),
      ∀ y ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i),
        (a.tree.cylinder i (a.tree.main i) x).1 = (a.tree.cylinder i (a.tree.main i) y).1 →
          a.building.map i (a.tree.main i) x = a.building.map i (a.tree.main i) y) :
    False := by
  obtain ⟨α, hα, hfix⟩ := exists_main_flow a.tree i
  set mob : ℝ → a.tree.Branch → SphereAut := fun τ d =>
    if d = a.tree.main i then α τ else Diffeomorph.refl _ _ _ with hmob
  have hc' : ∀ τ, mob τ (a.tree.main i) = α τ := fun τ => by simp [hmob]
  have hne : ∀ τ d, d ≠ a.tree.main i → mob τ d = Diffeomorph.refl _ _ _ := fun τ d hd => by
    simp [hmob, hd]
  set shift : ℝ → Fin k → ℝ := fun τ => Pi.single i τ with hshift
  have fix : ∀ τ d x, NodePre a.tree (d, x) → mob τ d x = x := by
    intro τ d x hx
    by_cases hd : d = a.tree.main i
    · subst hd
      rw [hc']
      rcases hx with ⟨m, s, h⟩ | ⟨j, h⟩ | ⟨j, h⟩
      · exact absurd (congrArg Prod.fst h).symm (no_bubble_on_main a.tree i h2 m s)
      · obtain rfl : i = j := a.tree.main_injective (congrArg Prod.fst h)
        rw [show x = a.tree.negEnd i from congrArg Prod.snd h]
        exact (hfix τ).1
      · obtain rfl : i = j := a.tree.main_injective (congrArg Prod.fst h)
        rw [show x = a.tree.posEnd i from congrArg Prod.snd h]
        exact (hfix τ).2.1
    · rw [hne τ d hd]
      rfl
  have hdom : ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i),
      x ≠ a.tree.negEnd i ∧ x ≠ a.tree.posEnd i := by
    intro x hx
    rw [cylinderDomain, if_pos rfl] at hx
    exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
  have hother : ∀ (j : Fin k) (d : a.tree.Branch), a.tree.pieceOf d = j →
      d ≠ a.tree.main i → j ≠ i := by
    intro j d hd hdm hji
    exact hdm (piece_eq_main a.tree i h2 d (hd.trans hji))
  have hcyl : ∀ τ (j : Fin k) (d : a.tree.Branch), a.tree.pieceOf d = j →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd j d,
        a.tree.cylinder j d (mob τ d x) =
          ((a.tree.cylinder j d x).1, (a.tree.cylinder j d x).2 + shift τ j) := by
    intro τ j d hd x hx
    by_cases hdm : d = a.tree.main i
    · subst hdm
      obtain rfl : i = j := (a.tree.main_piece i).symm.trans hd
      have h := hdom x hx
      rw [hc', ((hfix τ).2.2 x h.1 h.2).2.2]
      simp [hshift]
    · rw [hne τ d hdm]
      have : shift τ j = 0 := by simp [hshift, hother j d hd hdm]
      rw [this, add_zero]
      rfl
  have hline' : ∀ τ (j : Fin k) (s : ℝ), a.line.line j s = a.line.line j (s + shift τ j) := by
    intro τ j s
    by_cases hj : j = i
    · subst hj
      exact hline _ _
    · have : shift τ j = 0 := by simp [hshift, hj]
      rw [this, add_zero]
  have hmap' : ∀ τ (j : Fin k) (d : a.tree.Branch), a.tree.pieceOf d = j →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd j d,
        a.building.map j d (mob τ d x) = a.building.map j d x := by
    intro τ j d hd x hx
    by_cases hdm : d = a.tree.main i
    · subst hdm
      obtain rfl : i = j := (a.tree.main_piece i).symm.trans hd
      have h := hdom x hx
      have h' := (hfix τ).2.2 x h.1 h.2
      rw [hc']
      refine hmap _ ?_ x hx ?_
      · rw [cylinderDomain, if_pos rfl]
        rintro (e | e)
        · exact h'.1 e
        · exact h'.2.1 e
      · rw [h'.2.2]
    · rw [hne τ d hdm]
      rfl
  refine no_aut_family a hstab
    (fun τ => autOfMob a (mob τ) (shift τ) (fix τ) (hcyl τ) (hline' τ) (hmap' τ))
    (a.tree.main i) ?_
  intro s t hst
  refine hα ?_
  change ⇑(mob s (a.tree.main i)) = ⇑(mob t (a.tree.main i)) at hst
  rwa [hc', hc'] at hst

end Aut

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
