import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Basic

/-!
# XT3_FLOER_DESCENT: descent of `H⁰`-diagrams along trivial Kan fibrations

Pardon Lemma 7.7.5 in the form used for Lemmas 7.8.1–7.8.3.  A `Comparison π K H` identifies an
`H⁰`-diagram `K` on the source of `π` with the pullback of an `H⁰`-diagram `H` on the simplicial
base.  Two comparisons out of the same `K` into diagrams which send degenerate loops to the
identity differ by a unique isomorphism, and a diagram `K` whose loops over degenerate edges are
trivial descends.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.DescentAlgebra

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule

universe uT uZ uS uM

variable {S : Type uS} [Ring S] {G : GradedRingStr S}

/-! ## Loops -/

section Loop

variable {Z : SemiBase.{uT}}
  (obj : Z.cell 0 → DgModule.{uS, uM} S G)
  (edge : ∀ e : Z.cell 1, ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e)))

/-- The two ways of saying that the loop `e` acts as the identity. -/
lemma loop_iff (e : Z.cell 1) (h : Z.vertex e = Z.lastVertex e) {v : Z.cell 0}
    (h1 : Z.vertex e = v) (h2 : Z.lastVertex e = v) :
    ChainHomotopic (edgeBetween obj edge e h1 h2) (ChainMap.id (obj v)) ↔
      ChainHomotopic ((ChainMap.cast (congrArg obj h.symm)).comp (edge e))
        (ChainMap.id (obj (Z.vertex e))) := by
  subst h1
  have : edgeBetween obj edge e rfl h2 = (ChainMap.cast (congrArg obj h.symm)).comp (edge e) := by
    unfold edgeBetween
    exact congrArg _ (ChainMap.comp_id _)
  rw [this]

end Loop

section Degenerate

variable {X : SimpBase.{uZ}}

/-- `H` sends the degenerate loop at every vertex to the identity. -/
def DegTrivial (H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G) : Prop :=
  ∀ v : X.cell 0, ChainHomotopic
    (edgeBetween H.obj H.edge (degLoop X v) (vertex_degLoop X v) (lastVertex_degLoop X v))
    (ChainMap.id (H.obj v))

lemma degTrivial_of_degenerateEdgesTrivial {X : SimpBase.{0}}
    {H : H0Diagram X.toSemiBase S G} (hH : DegenerateEdgesTrivial H) : DegTrivial H := by
  intro v
  have h : X.toSemiBase.vertex (degLoop X v) = X.toSemiBase.lastVertex (degLoop X v) :=
    (vertex_degLoop X v).trans (lastVertex_degLoop X v).symm
  exact (loop_iff H.obj H.edge _ h _ _).mpr (hH _ h (isDegenerate_degLoop X v))

lemma degenerateEdgesTrivial_of_degTrivial {X : SimpBase.{0}}
    {H : H0Diagram X.toSemiBase S G} (hH : DegTrivial H) : DegenerateEdgesTrivial H := by
  intro e h he
  obtain ⟨v, rfl⟩ := eq_degLoop_of_isDegenerate X he
  exact (loop_iff H.obj H.edge _ h (vertex_degLoop X v) (lastVertex_degLoop X v)).mp (hH v)

end Degenerate

/-! ## Comparisons -/

section Comparison

variable {T : SemiBase.{uT}} {X : SimpBase.{uZ}}

/-- An identification of `K` with the pullback of `H` along `π`, in `H⁰`. -/
structure Comparison (π : SemiMap T X.toSemiBase) (K : H0Diagram.{uS, uT, uM} T S G)
    (H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G) where
  iso : ∀ w : T.cell 0, H0Iso (K.obj w) (H.obj (π.app 0 w))
  comm : ∀ e : T.cell 1,
    ChainHomotopic ((iso (T.lastVertex e)).toFun.comp (K.edge e))
      ((edgeBetween H.obj H.edge (π.app 1 e) (app_vertex π e).symm
        (app_lastVertex π e).symm).comp (iso (T.vertex e)).toFun)

variable {π : SemiMap T X.toSemiBase} {K : H0Diagram.{uS, uT, uM} T S G}
  {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G}

/-- The component of a comparison at `w`, with a prescribed image vertex. -/
def Comparison.isoAt (c : Comparison π K H) (w : T.cell 0) {v : X.cell 0} (h : π.app 0 w = v) :
    H0Iso (K.obj w) (H.obj v) := by
  subst h
  exact c.iso w

lemma Comparison.comm_at (c : Comparison π K H) (e : T.cell 1) {a b : T.cell 0}
    (p : T.vertex e = a) (q : T.lastVertex e = b) {e' : X.cell 1} (he : π.app 1 e = e')
    {va vb : X.cell 0} (p' : X.toSemiBase.vertex e' = va) (q' : X.toSemiBase.lastVertex e' = vb)
    (ha : π.app 0 a = va) (hb : π.app 0 b = vb) :
    ChainHomotopic ((c.isoAt b hb).toFun.comp (edgeBetween K.obj K.edge e p q))
      ((edgeBetween H.obj H.edge e' p' q').comp (c.isoAt a ha).toFun) := by
  subst p q he ha hb
  rw [edgeBetween_rfl]
  exact c.comm e

/-- **Uniqueness** (Lemma 7.7.5 (7.7.6)–(7.7.8), and the canonical isomorphisms of Lemmas
7.8.1–7.8.3): two comparisons out of the same `K` differ by a unique isomorphism in `H⁰`. -/
theorem exists_unique_iso (hπ : boundaryLifting π)
    {HA HB : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (hA : DegTrivial HA) (hB : DegTrivial HB)
    (A : Comparison π K HA) (B : Comparison π K HB) :
    ∃ φ : H0DiagramIso HA HB,
      (∀ w : T.cell 0, ChainHomotopic
        ((φ.vertexIso (π.app 0 w)).toFun.comp (A.iso w).toFun) (B.iso w).toFun) ∧
      (∀ ψ : H0DiagramIso HA HB,
        (∀ w : T.cell 0, ChainHomotopic
          ((ψ.vertexIso (π.app 0 w)).toFun.comp (A.iso w).toFun) (B.iso w).toFun) →
        H0DiagramIso.Equiv φ ψ) := by
  choose l hl using fun v : X.cell 0 => lift0 hπ v
  let a : ∀ v : X.cell 0, H0Iso (K.obj (l v)) (HA.obj v) := fun v => A.isoAt (l v) (hl v)
  let b : ∀ v : X.cell 0, H0Iso (K.obj (l v)) (HB.obj v) := fun v => B.isoAt (l v) (hl v)
  let f : ∀ v : X.cell 0, H0Iso (HA.obj v) (HB.obj v) := fun v => (a v).symm.trans (b v)
  have key : ∀ (w : T.cell 0) (v : X.cell 0) (h : π.app 0 w = v),
      ChainHomotopic ((f v).toFun.comp (A.isoAt w h).toFun) (B.isoAt w h).toFun := by
    intro w v h
    obtain ⟨g, hg, hg1, hg2⟩ := lift1 hπ (degLoop X v) (l v) w
      ((hl v).trans (vertex_degLoop X v).symm) (h.trans (lastVertex_degLoop X v).symm)
    set k := edgeBetween K.obj K.edge g hg1 hg2 with hk
    have transport : ∀ {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (_ : DegTrivial H)
        (c : Comparison π K H),
        ChainHomotopic ((c.isoAt w h).toFun.comp k) (c.isoAt (l v) (hl v)).toFun := by
      intro H hH c
      have h1 := c.comm_at g hg1 hg2 hg (vertex_degLoop X v) (lastVertex_degLoop X v) (hl v) h
      have h2 := chainHomotopic_comp_right (hH v) (c.isoAt (l v) (hl v)).toFun
      rw [ChainMap.id_comp] at h2
      exact chainHomotopic_trans h1 h2
    have i1 : ChainHomotopic ((A.isoAt w h).toFun.comp (k.comp (a v).invFun)) (ChainMap.id _) := by
      rw [← ChainMap.comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_right (transport hA A) (a v).invFun)
        (a v).right_inv
    have i2 : ChainHomotopic (k.comp (a v).invFun) (A.isoAt w h).invFun := by
      have := homotopic_of_toFun_comp (A.isoAt w h) i1
      rwa [ChainMap.comp_id] at this
    have i3 : ChainHomotopic (f v).toFun
        ((B.isoAt w h).toFun.comp (A.isoAt w h).invFun) := by
      show ChainHomotopic ((b v).toFun.comp (a v).invFun) _
      refine chainHomotopic_trans
        (chainHomotopic_comp_right (chainHomotopic_symm (transport hB B)) (a v).invFun) ?_
      rw [ChainMap.comp_assoc]
      exact chainHomotopic_comp_left _ i2
    refine chainHomotopic_trans (chainHomotopic_comp_right i3 (A.isoAt w h).toFun) ?_
    rw [ChainMap.comp_assoc]
    have := chainHomotopic_comp_left (B.isoAt w h).toFun (A.isoAt w h).left_inv
    rwa [ChainMap.comp_id] at this
  refine ⟨{ vertexIso := f, edge_comm := fun e => ?_ }, fun w => key w _ rfl, fun ψ hψ v => ?_⟩
  · obtain ⟨L, hL, hL1, hL2⟩ := lift1 hπ e (l (X.toSemiBase.vertex e))
      (l (X.toSemiBase.lastVertex e)) (hl _) (hl _)
    set va := X.toSemiBase.vertex e with hva
    set vb := X.toSemiBase.lastVertex e with hvb
    set k := edgeBetween K.obj K.edge L hL1 hL2 with hk
    set d := edgeBetween HA.obj HA.edge e (rfl : X.toSemiBase.vertex e = va)
      (rfl : X.toSemiBase.lastVertex e = vb) with hd
    set d' := edgeBetween HB.obj HB.edge e (rfl : X.toSemiBase.vertex e = va)
      (rfl : X.toSemiBase.lastVertex e = vb) with hd'
    have eA : HA.edge e = d := (edgeBetween_rfl HA.obj HA.edge e).symm
    have eB : HB.edge e = d' := (edgeBetween_rfl HB.obj HB.edge e).symm
    show ChainHomotopic ((f vb).toFun.comp (HA.edge e)) ((HB.edge e).comp (f va).toFun)
    rw [eA, eB]
    have hAc : ChainHomotopic ((a vb).toFun.comp k) (d.comp (a va).toFun) :=
      A.comm_at L hL1 hL2 hL rfl rfl (hl va) (hl vb)
    have hBc : ChainHomotopic ((b vb).toFun.comp k) (d'.comp (b va).toFun) :=
      B.comm_at L hL1 hL2 hL rfl rfl (hl va) (hl vb)
    have s1 : ChainHomotopic d (((a vb).toFun.comp k).comp (a va).invFun) :=
      homotopic_of_comp_toFun (a va) (chainHomotopic_symm hAc)
    show ChainHomotopic (((b vb).toFun.comp (a vb).invFun).comp d)
      (d'.comp ((b va).toFun.comp (a va).invFun))
    refine chainHomotopic_trans (chainHomotopic_comp_left _ s1) ?_
    have s2 : ((b vb).toFun.comp (a vb).invFun).comp
          (((a vb).toFun.comp k).comp (a va).invFun) =
        (b vb).toFun.comp (((a vb).invFun.comp (a vb).toFun).comp (k.comp (a va).invFun)) := by
      simp only [ChainMap.comp_assoc]
    rw [s2]
    have s3 := chainHomotopic_comp_left (b vb).toFun
      (chainHomotopic_comp_right (a vb).left_inv (k.comp (a va).invFun))
    rw [ChainMap.id_comp] at s3
    refine chainHomotopic_trans s3 ?_
    rw [← ChainMap.comp_assoc, ← ChainMap.comp_assoc]
    exact chainHomotopic_comp_right hBc (a va).invFun
  · have hψ' : ∀ (w : T.cell 0) (v : X.cell 0) (h : π.app 0 w = v),
        ChainHomotopic ((ψ.vertexIso v).toFun.comp (A.isoAt w h).toFun) (B.isoAt w h).toFun := by
      intro w v h
      subst h
      exact hψ w
    exact chainHomotopic_symm (homotopic_of_comp_toFun (a v) (hψ' (l v) v (hl v)))

/-- A diagram `K` whose loops over degenerate loops are trivial only admits comparisons with
diagrams which send degenerate loops to the identity. -/
theorem degTrivial_of_comparison (hπ : boundaryLifting π)
    (hloop : ∀ (k : T.cell 1) (w : T.cell 0) (p : T.vertex k = w) (q : T.lastVertex k = w),
      (∃ v, π.app 1 k = degLoop X v) →
        ChainHomotopic (edgeBetween K.obj K.edge k p q) (ChainMap.id (K.obj w)))
    (c : Comparison π K H) : DegTrivial H := by
  intro v
  obtain ⟨w, hw⟩ := lift0 hπ v
  obtain ⟨k, hk, hk1, hk2⟩ := lift1 hπ (degLoop X v) w w
    (hw.trans (vertex_degLoop X v).symm) (hw.trans (lastVertex_degLoop X v).symm)
  have h1 := c.comm_at k hk1 hk2 hk (vertex_degLoop X v) (lastVertex_degLoop X v) hw hw
  have h2 := chainHomotopic_comp_left (c.isoAt w hw).toFun (hloop k w hk1 hk2 ⟨v, hk⟩)
  rw [ChainMap.comp_id] at h2
  have h3 := homotopic_of_comp_toFun (c.isoAt w hw)
    (chainHomotopic_trans (chainHomotopic_symm h1) h2)
  exact chainHomotopic_trans h3 (c.isoAt w hw).right_inv

/-- **Existence** (Lemma 7.7.5): a diagram on the source of a trivial Kan fibration whose loops
over degenerate loops are trivial descends. -/
theorem exists_descent (hπ : boundaryLifting π)
    (hloop : ∀ (k : T.cell 1) (w : T.cell 0) (p : T.vertex k = w) (q : T.lastVertex k = w),
      (∃ v, π.app 1 k = degLoop X v) →
        ChainHomotopic (edgeBetween K.obj K.edge k p q) (ChainMap.id (K.obj w))) :
    ∃ H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G, Nonempty (Comparison π K H) := by
  choose l hl using fun v : X.cell 0 => lift0 hπ v
  have hlift : ∀ e : X.cell 1, ∃ L : T.cell 1, π.app 1 L = e ∧
      T.vertex L = l (X.toSemiBase.vertex e) ∧ T.lastVertex L = l (X.toSemiBase.lastVertex e) :=
    fun e => lift1 hπ e _ _ (hl _) (hl _)
  choose L hL hL1 hL2 using hlift
  let obj : X.cell 0 → DgModule.{uS, uM} S G := fun v => K.obj (l v)
  let edge : ∀ e : X.toSemiBase.cell 1,
      ChainMap (obj (X.toSemiBase.vertex e)) (obj (X.toSemiBase.lastVertex e)) :=
    fun e => edgeBetween K.obj K.edge (L e) (hL1 e) (hL2 e)
  have hedge : ∀ (e : X.cell 1) (va vb : X.cell 0) (p : X.toSemiBase.vertex e = va)
      (q : X.toSemiBase.lastVertex e = vb),
      edgeBetween (Z := X.toSemiBase) obj edge e p q =
        edgeBetween K.obj K.edge (L e) (p ▸ hL1 e) (q ▸ hL2 e) := by
    intro e va vb p q
    subst p q
    exact edgeBetween_rfl (Z := X.toSemiBase) obj edge e
  have htri : ∀ τ : X.cell 2,
      ChainHomotopic (longPath (Z := X.toSemiBase) obj edge τ)
        (shortPath (Z := X.toSemiBase) obj edge τ) := by
    intro τ
    obtain ⟨σ, -, hfaces⟩ := lift2 hπ τ (fun i => L (face2 (Z := X.toSemiBase) τ i))
      (fun j => l (X.toSemiBase.vertexAt τ j)) (fun i => hL _)
      (fun i j => by
        have h0 := vertexAt_face2 (Z := X.toSemiBase) τ i 0
        have h1 := vertexAt_face2 (Z := X.toSemiBase) τ i 1
        fin_cases j
        · exact (hL1 _).trans (congrArg l h0)
        · exact (hL2 _).trans (congrArg l h1))
      (fun j => hl _)
    unfold longPath shortPath
    rw [hedge, hedge, hedge]
    exact triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) _ _ _ _ _ _
  refine ⟨{ obj := obj, edge := edge,
            homotopic := fun τ => (homotopic_field_iff (Z := X.toSemiBase) obj edge τ).mpr (htri τ) },
    ?_⟩
  have back : ∀ (w1 w2 : T.cell 0) (v : X.cell 0) (_ : π.app 0 w1 = v) (_ : π.app 0 w2 = v)
      (g g' : T.cell 1) (_ : π.app 1 g = degLoop X v) (_ : π.app 1 g' = degLoop X v)
      (p : T.vertex g = w1) (q : T.lastVertex g = w2) (p' : T.vertex g' = w2)
      (q' : T.lastVertex g' = w1),
      ChainHomotopic
        ((edgeBetween K.obj K.edge g' p' q').comp (edgeBetween K.obj K.edge g p q))
        (ChainMap.id (K.obj w1)) := by
    intro w1 w2 v h1 h2 g g' hg hg' p q p' q'
    obtain ⟨k, hk, hk1, hk2⟩ := lift1 hπ (degLoop X v) w1 w1
      (h1.trans (vertex_degLoop X v).symm) (h1.trans (lastVertex_degLoop X v).symm)
    obtain ⟨σ, -, hfaces⟩ := lift2 hπ (degPoint X v) ![g', k, g] ![w1, w2, w1]
      (fun i => by
        rw [face2_degPoint]
        fin_cases i
        · exact hg'
        · exact hk
        · exact hg)
      (fun i j => by
        fin_cases i <;> fin_cases j
        · exact p'
        · exact q'
        · exact hk1
        · exact hk2
        · exact p
        · exact q)
      (fun j => by
        rw [vertexAt_degPoint]
        fin_cases j
        · exact h1
        · exact h2
        · exact h1)
    exact chainHomotopic_trans
      (triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) p q p' q' hk1 hk2)
      (hloop k w1 hk1 hk2 ⟨v, hk⟩)
  have hg : ∀ w : T.cell 0, ∃ g : T.cell 1, π.app 1 g = degLoop X (π.app 0 w) ∧
      T.vertex g = w ∧ T.lastVertex g = l (π.app 0 w) := fun w =>
    lift1 hπ _ _ _ (vertex_degLoop X _).symm ((hl _).trans (lastVertex_degLoop X _).symm)
  have hg' : ∀ w : T.cell 0, ∃ g : T.cell 1, π.app 1 g = degLoop X (π.app 0 w) ∧
      T.vertex g = l (π.app 0 w) ∧ T.lastVertex g = w := fun w =>
    lift1 hπ _ _ _ ((hl _).trans (vertex_degLoop X _).symm) (lastVertex_degLoop X _).symm
  choose g hgπ hg1 hg2 using hg
  choose g' hgπ' hg1' hg2' using hg'
  let iso : ∀ w : T.cell 0, H0Iso (K.obj w) (obj (π.app 0 w)) := fun w =>
    { toFun := edgeBetween K.obj K.edge (g w) (hg1 w) (hg2 w)
      invFun := edgeBetween K.obj K.edge (g' w) (hg1' w) (hg2' w)
      left_inv := back w (l (π.app 0 w)) (π.app 0 w) rfl (hl _) (g w) (g' w) (hgπ w) (hgπ' w)
        _ _ _ _
      right_inv := back (l (π.app 0 w)) w (π.app 0 w) (hl _) rfl (g' w) (g w) (hgπ' w) (hgπ w)
        _ _ _ _ }
  refine ⟨{ iso := iso, comm := fun e => ?_ }⟩
  set w1 := T.vertex e with hw1
  set w2 := T.lastVertex e with hw2
  obtain ⟨d, hd, hd1, hd2⟩ := lift1 hπ (π.app 1 e) w1 (l (π.app 0 w2))
    (app_vertex π e) ((hl _).trans (app_lastVertex π e))
  have tA : ChainHomotopic
      ((edgeBetween K.obj K.edge (g w2) (hg1 w2) (hg2 w2)).comp
        (edgeBetween K.obj K.edge e (hw1.symm) (hw2.symm)))
      (edgeBetween K.obj K.edge d hd1 hd2) := by
    obtain ⟨σ, -, hfaces⟩ := lift2 hπ (degTop X (π.app 1 e)) ![g w2, d, e]
      ![w1, w2, l (π.app 0 w2)]
      (fun i => by
        fin_cases i
        · exact (hgπ w2).trans ((congrArg (degLoop X) (app_lastVertex π e)).trans
            (face2_degTop_zero X _).symm)
        · exact hd.trans (face2_degTop_one X _).symm
        · exact (face2_degTop_two X _).symm)
      (fun i j => by
        fin_cases i <;> fin_cases j
        · exact hg1 w2
        · exact hg2 w2
        · exact hd1
        · exact hd2
        · exact hw1.symm
        · exact hw2.symm)
      (fun j => by
        have v2 := fun (i : Fin 3) (k : Fin 2) =>
          vertexAt_face2 (Z := X.toSemiBase) (degTop X (π.app 1 e)) i k
        fin_cases j
        · have h := v2 2 0
          rw [face2_degTop_two] at h
          exact (app_vertex π e).trans h
        · have h := v2 2 1
          rw [face2_degTop_two] at h
          exact (app_lastVertex π e).trans h
        · have h := v2 1 1
          rw [face2_degTop_one] at h
          exact (hl _).trans ((app_lastVertex π e).trans h))
    exact triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) _ _ _ _ _ _
  have tB : ChainHomotopic
      ((edgeBetween K.obj K.edge (L (π.app 1 e))
          ((hL1 _).trans (congrArg l (app_vertex π e).symm))
          ((hL2 _).trans (congrArg l (app_lastVertex π e).symm))).comp
        (edgeBetween K.obj K.edge (g w1) (hg1 w1) (hg2 w1)))
      (edgeBetween K.obj K.edge d hd1 hd2) := by
    obtain ⟨σ, -, hfaces⟩ := lift2 hπ (degBot X (π.app 1 e)) ![L (π.app 1 e), d, g w1]
      ![w1, l (π.app 0 w1), l (π.app 0 w2)]
      (fun i => by
        fin_cases i
        · exact (hL _).trans (face2_degBot_zero X _).symm
        · exact hd.trans (face2_degBot_one X _).symm
        · exact (hgπ w1).trans ((congrArg (degLoop X) (app_vertex π e)).trans
            (face2_degBot_two X _).symm))
      (fun i j => by
        fin_cases i <;> fin_cases j
        · exact (hL1 _).trans (congrArg l (app_vertex π e).symm)
        · exact (hL2 _).trans (congrArg l (app_lastVertex π e).symm)
        · exact hd1
        · exact hd2
        · exact hg1 w1
        · exact hg2 w1)
      (fun j => by
        have v2 := fun (i : Fin 3) (k : Fin 2) =>
          vertexAt_face2 (Z := X.toSemiBase) (degBot X (π.app 1 e)) i k
        fin_cases j
        · have h := v2 1 0
          rw [face2_degBot_one] at h
          exact (app_vertex π e).trans h
        · have h := v2 0 0
          rw [face2_degBot_zero] at h
          exact (hl _).trans ((app_vertex π e).trans h)
        · have h := v2 1 1
          rw [face2_degBot_one] at h
          exact (hl _).trans ((app_lastVertex π e).trans h))
    exact triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) _ _ _ _ _ _
  show ChainHomotopic ((edgeBetween K.obj K.edge (g w2) (hg1 w2) (hg2 w2)).comp (K.edge e))
    ((edgeBetween (Z := X.toSemiBase) obj edge (π.app 1 e) (app_vertex π e).symm
      (app_lastVertex π e).symm).comp (edgeBetween K.obj K.edge (g w1) (hg1 w1) (hg2 w1)))
  have he : K.edge e = edgeBetween K.obj K.edge e hw1.symm hw2.symm := by
    exact (edgeBetween_rfl K.obj K.edge e).symm
  rw [he, hedge]
  exact chainHomotopic_trans tA (chainHomotopic_symm tB)

end Comparison

end ImplicitAtlas.Full.FA.DescentAlgebra
end
