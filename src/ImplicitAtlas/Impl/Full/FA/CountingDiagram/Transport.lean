import ImplicitAtlas.Specs.Full.FA.BoundaryLifting
import ImplicitAtlas.Specs.Full.FA.NovikovNerve

/-!
# Pulling a differential graded nerve diagram back along a semisimplicial map

For `s : Z• → T•`, a diagram `D` on `T•` and graded modules `obj z ≅ D.obj (s z)`, the maps
`obj (σ 0) → obj (σ n)` obtained from `D.map (s σ)` satisfy (7.6.1) on `Z•`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CountingDiagram

universe u v w

variable {Z : SemiBase.{0}} {T : SemiBase.{u}} {S : Type} [Ring S] {G : GradedRingStr S}

/-- Transport of a vertex module along an equality of vertices. -/
def objCongr {ι : Type w} (obj : ι → GradedModule.{0, v} S G) {v w : ι} (h : v = w) :
    (obj v).carrier ≃ₗ[S] (obj w).carrier := by
  subst h
  exact LinearEquiv.refl S _

theorem objCongr_heq {ι : Type w} (obj : ι → GradedModule.{0, v} S G) {v w : ι} (h : v = w)
    (x : (obj v).carrier) : HEq (objCongr obj h x) x := by
  subst h
  rfl

theorem objCongr_mem_iff {ι : Type w} (obj : ι → GradedModule.{0, v} S G) {v w : ι} (h : v = w)
    (k : ℤ) (x : (obj v).carrier) : x ∈ (obj v).piece k ↔ objCongr obj h x ∈ (obj w).piece k := by
  subst h
  rfl

theorem map_heq {Y : SemiBase.{w}} (obj : Y.cell 0 → GradedModule.{0, v} S G)
    (map : ∀ {n : ℕ} (σ : Y.cell n),
      GradedModule.Hom (obj (Y.vertex σ)) (obj (Y.lastVertex σ)) (1 - (n : ℤ)))
    {n : ℕ} {σ τ : Y.cell n} (h : σ = τ) {x : (obj (Y.vertex σ)).carrier}
    {y : (obj (Y.vertex τ)).carrier} (hxy : HEq x y) :
    HEq ((map σ).toLinearMap x) ((map τ).toLinearMap y) := by
  subst h
  cases hxy
  rfl

variable (s : SemiMap Z T) (obj : Z.cell 0 → GradedModule.{0, 0} S G)
  (D : DgNerveDiagram T S G)
  (φ : ∀ z : Z.cell 0, (obj z).carrier ≃ₗ[S] (D.obj (s.app 0 z)).carrier)

theorem equiv_heq {z w : Z.cell 0} (h : z = w) {x : (obj z).carrier} {y : (obj w).carrier}
    (hxy : HEq x y) : HEq (φ z x) (φ w y) := by
  subst h
  cases hxy
  rfl

/-- The identification over the `i`-th vertex of a simplex. -/
def vertexIso {n : ℕ} (σ : Z.cell n) (i : Fin (n + 1)) :
    (obj (Z.vertexAt σ i)).carrier ≃ₗ[S] (D.obj (T.vertexAt (s.app n σ) i)).carrier :=
  (φ (Z.vertexAt σ i)).trans (objCongr D.obj (s.comm σ _ _))

theorem vertexIso_heq {n : ℕ} (σ : Z.cell n) (i : Fin (n + 1))
    (x : (obj (Z.vertexAt σ i)).carrier) :
    HEq (vertexIso s obj D φ σ i x) (φ (Z.vertexAt σ i) x) :=
  objCongr_heq _ _ _

variable (map : ∀ {n : ℕ} (σ : Z.cell n),
    GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
  (hφ : ∀ {n : ℕ} (σ : Z.cell n) (x : (obj (Z.vertex σ)).carrier),
    HEq (φ (Z.lastVertex σ) ((map σ).toLinearMap x))
      ((D.map (s.app n σ)).toLinearMap
        (objCongr D.obj (s.comm σ _ _) (φ (Z.vertex σ) x))))

include hφ

theorem faceEdge_intertwine {n m : ℕ} (σ : Z.cell n) (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) {i j : Fin (n + 1)} (hi : f 0 = i) (hj : f (Fin.last m) = j)
    (x : (obj (Z.vertexAt σ i)).carrier) :
    vertexIso s obj D φ σ j (faceEdge obj (fun {_} τ => map τ) σ f hf hi hj x) =
      faceEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) f hf hi hj (vertexIso s obj D φ σ i x) := by
  have e2 : Z.vertex (Z.face σ f hf) = Z.vertexAt σ i :=
    (Z.vertex_face σ f hf).trans (congrArg (Z.vertexAt σ) hi)
  have e1 : Z.lastVertex (Z.face σ f hf) = Z.vertexAt σ j :=
    (Z.lastVertex_face σ f hf).trans (congrArg (Z.vertexAt σ) hj)
  apply eq_of_heq
  refine (vertexIso_heq s obj D φ σ j _).trans ?_
  unfold faceEdge vertexCast
  refine (equiv_heq s obj D φ e1.symm (cast_heq _ _)).trans ?_
  refine (hφ (Z.face σ f hf) _).trans ?_
  refine HEq.trans ?_ (cast_heq _ _).symm
  refine map_heq D.obj (fun {_} τ => D.map τ) (s.comm σ f hf) ?_
  refine (objCongr_heq _ _ _).trans ?_
  refine (equiv_heq s obj D φ e2 (cast_heq _ _)).trans ?_
  exact (vertexIso_heq s obj D φ σ i x).symm.trans (cast_heq _ _).symm

theorem skipEdge_intertwine {n : ℕ} (σ : Z.cell n) (k : ℕ) (x : (obj (Z.vertex σ)).carrier) :
    vertexIso s obj D φ σ (Fin.last n) (skipEdge obj (fun {_} τ => map τ) σ k x) =
      skipEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) k (vertexIso s obj D φ σ 0 x) := by
  cases n with
  | zero => exact map_zero (vertexIso s obj D φ σ (Fin.last 0))
  | succ m =>
    simp only [skipEdge]
    split
    · exact faceEdge_intertwine s obj D φ map hφ σ _ _ _ _ x
    · exact map_zero (vertexIso s obj D φ σ (Fin.last (m + 1)))

/-- (7.6.1) transports along the identifications. -/
theorem dgRelation_of_intertwine {n : ℕ} (σ : Z.cell n) :
    DgRelation obj (fun {_} τ => map τ) σ := by
  intro x
  apply (vertexIso s obj D φ σ (Fin.last n)).injective
  have left : ∀ k : ℕ, vertexIso s obj D φ σ (Fin.last n)
      (rightEdge obj (fun {_} τ => map τ) σ k (leftEdge obj (fun {_} τ => map τ) σ k x)) =
      rightEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) k
        (leftEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) k (vertexIso s obj D φ σ 0 x)) := by
    intro k
    unfold rightEdge leftEdge
    exact (faceEdge_intertwine s obj D φ map hφ σ _ _ _ _ _).trans
      (congrArg _ (faceEdge_intertwine s obj D φ map hφ σ _ _ _ _ _))
  have hleft : ∀ k : ℕ, vertexIso s obj D φ σ (Fin.last n)
      ((-1 : ℤ) ^ k •
        rightEdge obj (fun {_} τ => map τ) σ k (leftEdge obj (fun {_} τ => map τ) σ k x)) =
      (-1 : ℤ) ^ k • rightEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) k
        (leftEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) k (vertexIso s obj D φ σ 0 x)) :=
    fun k => (map_zsmul (vertexIso s obj D φ σ (Fin.last n)) _ _).trans (congrArg _ (left k))
  have hskip : ∀ k : ℕ, vertexIso s obj D φ σ (Fin.last n)
      ((-1 : ℤ) ^ k • skipEdge obj (fun {_} τ => map τ) σ k x) =
      (-1 : ℤ) ^ k • skipEdge D.obj (fun {_} τ => D.map τ) (s.app n σ) k
        (vertexIso s obj D φ σ 0 x) :=
    fun k => (map_zsmul (vertexIso s obj D φ σ (Fin.last n)) _ _).trans
      (congrArg _ (skipEdge_intertwine s obj D φ map hφ σ k x))
  refine (map_sum (vertexIso s obj D φ σ (Fin.last n)) _ _).trans ?_
  refine (Finset.sum_congr rfl fun k _ => hleft k).trans ?_
  refine (D.relation (s.app n σ) (vertexIso s obj D φ σ 0 x)).trans ?_
  refine Eq.trans ?_ (map_sum (vertexIso s obj D φ σ (Fin.last n)) _ _).symm
  exact (Finset.sum_congr rfl fun k _ => hskip k).symm

omit map hφ

/-- The pulled-back diagram, with vertex modules `obj`. -/
def comapDiagram
    (hφp : ∀ (z : Z.cell 0) (k : ℤ) (x : (obj z).carrier),
      x ∈ (obj z).piece k ↔ φ z x ∈ (D.obj (s.app 0 z)).piece k) :
    DgNerveDiagram Z S G :=
  let map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)) :=
    fun {n} σ =>
      { toLinearMap := (φ (Z.lastVertex σ)).symm.toLinearMap ∘ₗ
          (objCongr D.obj (s.comm σ _ _).symm).toLinearMap ∘ₗ (D.map (s.app n σ)).toLinearMap ∘ₗ
          (objCongr D.obj (s.comm σ _ _)).toLinearMap ∘ₗ (φ (Z.vertex σ)).toLinearMap
        homogeneous := by
          intro i x hx
          refine (hφp _ _ _).mpr ?_
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          exact (objCongr_mem_iff _ _ _ _).mp
            ((D.map (s.app n σ)).homogeneous
              ((objCongr_mem_iff _ _ _ _).mp ((hφp _ _ _).mp hx))) }
  { obj := obj
    map := fun {_} σ => map σ
    relation := fun {_} σ =>
      dgRelation_of_intertwine s obj D φ (fun {_} τ => map τ)
        (fun {_} τ x => by
          show HEq (φ _ ((φ _).symm _)) _
          rw [LinearEquiv.apply_symm_apply]
          exact objCongr_heq _ _ _) σ }

theorem comapDiagram_intertwine
    (hφp : ∀ (z : Z.cell 0) (k : ℤ) (x : (obj z).carrier),
      x ∈ (obj z).piece k ↔ φ z x ∈ (D.obj (s.app 0 z)).piece k)
    {n : ℕ} (σ : Z.cell n) (x : (obj (Z.vertex σ)).carrier) :
    HEq (φ (Z.lastVertex σ) (((comapDiagram s obj D φ hφp).map σ).toLinearMap x))
      ((D.map (s.app n σ)).toLinearMap
        (objCongr D.obj (s.comm σ _ _) (φ (Z.vertex σ) x))) := by
  show HEq (φ _ ((φ _).symm _)) _
  rw [LinearEquiv.apply_symm_apply]
  exact objCongr_heq _ _ _

end ImplicitAtlas.Full.FA.CountingDiagram
end
