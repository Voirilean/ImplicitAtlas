import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Basic

/-!
# XT3_FLOER_DESCENT: basic bookkeeping

Pardon, *Implicit atlases and integral virtual fundamental classes*, §7.7–7.8.

* cancellation and congruence for chain homotopy;
* edge maps of an `H⁰`-diagram between prescribed endpoints (`edgeBetween`);
* the three faces of a `2`-simplex and the `H⁰` triangle relation in that language;
* liftings of `0`-, `1`- and `2`-simplices along a map with the boundary lifting property;
* the degenerate simplices of a simplicial set used in Lemma 7.7.5.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.DescentAlgebra

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule

universe uT uZ uS uM

variable {S : Type uS} [Ring S] {G : GradedRingStr S}

/-! ## Chain homotopy bookkeeping -/

section HomCancel

variable {A B C : DgModule.{uS, uM} S G}

lemma homotopic_comp {f f' : ChainMap A B} {g g' : ChainMap B C}
    (hg : ChainHomotopic g g') (hf : ChainHomotopic f f') :
    ChainHomotopic (g.comp f) (g'.comp f') :=
  chainHomotopic_trans (chainHomotopic_comp_right hg f) (chainHomotopic_comp_left g' hf)

/-- `f ∘ e ≃ g` implies `f ≃ g ∘ e⁻¹`. -/
lemma homotopic_of_comp_toFun (e : H0Iso A B) {f : ChainMap B C} {g : ChainMap A C}
    (h : ChainHomotopic (f.comp e.toFun) g) : ChainHomotopic f (g.comp e.invFun) := by
  have h1 : ChainHomotopic ((f.comp e.toFun).comp e.invFun) (g.comp e.invFun) :=
    chainHomotopic_comp_right h e.invFun
  have h2 : ChainHomotopic (f.comp (e.toFun.comp e.invFun)) (f.comp (ChainMap.id B)) :=
    chainHomotopic_comp_left f e.right_inv
  rw [ChainMap.comp_id, ← ChainMap.comp_assoc] at h2
  exact chainHomotopic_trans (chainHomotopic_symm h2) h1

/-- `e ∘ f ≃ g` implies `f ≃ e⁻¹ ∘ g`. -/
lemma homotopic_of_toFun_comp (e : H0Iso B C) {f : ChainMap A B} {g : ChainMap A C}
    (h : ChainHomotopic (e.toFun.comp f) g) : ChainHomotopic f (e.invFun.comp g) := by
  have h1 : ChainHomotopic (e.invFun.comp (e.toFun.comp f)) (e.invFun.comp g) :=
    chainHomotopic_comp_left e.invFun h
  have h2 : ChainHomotopic ((e.invFun.comp e.toFun).comp f) ((ChainMap.id B).comp f) :=
    chainHomotopic_comp_right e.left_inv f
  rw [ChainMap.id_comp, ChainMap.comp_assoc] at h2
  exact chainHomotopic_trans (chainHomotopic_symm h2) h1

/-- An endomorphism `k` which is a homotopy equivalence and homotopy idempotent is homotopic to the
identity. -/
lemma homotopic_id_of_idem (e : H0Iso A A) (h : ChainHomotopic (e.toFun.comp e.toFun) e.toFun) :
    ChainHomotopic e.toFun (ChainMap.id A) :=
  chainHomotopic_trans (homotopic_of_toFun_comp e h) e.left_inv

end HomCancel

/-! ## Edge maps between prescribed endpoints -/

section Edges

variable {Z : SemiBase.{uT}}

/-- An edge map of a diagram, regarded as a map between prescribed endpoints. -/
def edgeBetween (obj : Z.cell 0 → DgModule.{uS, uM} S G)
    (edge : ∀ e : Z.cell 1, ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e)))
    (e : Z.cell 1) {a b : Z.cell 0} (h1 : Z.vertex e = a) (h2 : Z.lastVertex e = b) :
    ChainMap (obj a) (obj b) :=
  (ChainMap.cast (congrArg obj h2)).comp ((edge e).comp (ChainMap.cast (congrArg obj h1.symm)))

variable (obj : Z.cell 0 → DgModule.{uS, uM} S G)
  (edge : ∀ e : Z.cell 1, ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e)))

lemma edgeBetween_apply (e : Z.cell 1) {a b : Z.cell 0} (h1 : Z.vertex e = a)
    (h2 : Z.lastVertex e = b) (x : (obj a).toGradedModule.carrier) :
    (edgeBetween obj edge e h1 h2).toHom.toLinearMap x =
      cast (congrArg (fun u => (obj u).toGradedModule.carrier) h2)
        ((edge e).toHom.toLinearMap
          (cast (congrArg (fun u => (obj u).toGradedModule.carrier) h1.symm) x)) := by
  subst h1; subst h2; rfl

lemma edgeBetween_rfl (e : Z.cell 1) : edgeBetween obj edge e rfl rfl = edge e := by
  apply ChainMap.ext
  intro x
  rfl

lemma edgeBetween_congr {e e' : Z.cell 1} (h : e = e') {a b : Z.cell 0} (h1 : Z.vertex e = a)
    (h2 : Z.lastVertex e = b) (h1' : Z.vertex e' = a) (h2' : Z.lastVertex e' = b) :
    edgeBetween obj edge e h1 h2 = edgeBetween obj edge e' h1' h2' := by
  subst h; rfl

end Edges

/-! ## Faces of a `2`-simplex -/

section Triangle

variable {Z : SemiBase.{uT}}

/-- The face of a `2`-simplex omitting the vertex `i`. -/
def face2 (τ : Z.cell 2) (i : Fin 3) : Z.cell 1 :=
  Z.face τ (Fin.succAbove i) (Fin.strictMono_succAbove i)

lemma vertexAt_face2 (τ : Z.cell 2) (i : Fin 3) (j : Fin 2) :
    Z.vertexAt (face2 τ i) j = Z.vertexAt τ (i.succAbove j) := by
  show Z.face (Z.face τ (Fin.succAbove i) (Fin.strictMono_succAbove i)) (fun _ => j)
      (strictMono_fin_one _) = Z.face τ (fun _ => i.succAbove j) (strictMono_fin_one _)
  rw [Z.face_comp]
  rfl

lemma vertex_face2_zero (τ : Z.cell 2) : Z.vertex (face2 τ 0) = Z.vertexAt τ 1 :=
  vertexAt_face2 τ 0 0

lemma lastVertex_face2_zero (τ : Z.cell 2) : Z.lastVertex (face2 τ 0) = Z.lastVertex τ :=
  vertexAt_face2 τ 0 1

lemma vertex_face2_one (τ : Z.cell 2) : Z.vertex (face2 τ 1) = Z.vertex τ :=
  vertexAt_face2 τ 1 0

lemma lastVertex_face2_one (τ : Z.cell 2) : Z.lastVertex (face2 τ 1) = Z.lastVertex τ :=
  vertexAt_face2 τ 1 1

lemma vertex_face2_two (τ : Z.cell 2) : Z.vertex (face2 τ 2) = Z.vertex τ :=
  vertexAt_face2 τ 2 0

lemma lastVertex_face2_two (τ : Z.cell 2) : Z.lastVertex (face2 τ 2) = Z.vertexAt τ 1 :=
  vertexAt_face2 τ 2 1

variable (obj : Z.cell 0 → DgModule.{uS, uM} S G)
  (edge : ∀ e : Z.cell 1, ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e)))

/-- The composite `f_{12} ∘ f_{01}` of the edges of `τ`. -/
def longPath (τ : Z.cell 2) : ChainMap (obj (Z.vertex τ)) (obj (Z.lastVertex τ)) :=
  (edgeBetween obj edge (face2 τ 0) (vertex_face2_zero τ) (lastVertex_face2_zero τ)).comp
    (edgeBetween obj edge (face2 τ 2) (vertex_face2_two τ) (lastVertex_face2_two τ))

/-- The edge `f_{02}` of `τ`. -/
def shortPath (τ : Z.cell 2) : ChainMap (obj (Z.vertex τ)) (obj (Z.lastVertex τ)) :=
  edgeBetween obj edge (face2 τ 1) (vertex_face2_one τ) (lastVertex_face2_one τ)

lemma rightEdge_leftEdge_eq (τ : Z.cell 2) (x : (obj (Z.vertex τ)).toGradedModule.carrier) :
    rightEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1
        (leftEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x) =
      (longPath obj edge τ).toHom.toLinearMap x := by
  have f01 : Z.face τ (intervalEmb 0 (clampFin 2 1)) (intervalEmb_strictMono _ _) = face2 τ 2 := by
    unfold face2; congr 1; exact funext fun i => by fin_cases i <;> rfl
  have f12 : Z.face τ (intervalEmb (clampFin 2 1) (Fin.last 2)) (intervalEmb_strictMono _ _) =
      face2 τ 0 := by
    unfold face2; congr 1; exact funext fun i => by fin_cases i <;> rfl
  have hL : ∀ y : (obj (Z.vertex τ)).toGradedModule.carrier,
      leftEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 y =
        cast (congrArg (fun u => (obj u).toGradedModule.carrier) (lastVertex_face2_two τ))
          ((edge (face2 τ 2)).toHom.toLinearMap
            (cast (congrArg (fun u => (obj u).toGradedModule.carrier)
              (vertex_face2_two τ).symm) y)) := fun y =>
    faceEdge_eq_of_face_eq (fun v => (obj v).toGradedModule) (chMapData obj edge) τ _ _ _ _
      (face2 τ 2) f01 (vertex_face2_two τ).symm (lastVertex_face2_two τ) y
  have hR : ∀ y : (obj (Z.vertexAt τ 1)).toGradedModule.carrier,
      rightEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 y =
        cast (congrArg (fun u => (obj u).toGradedModule.carrier) (lastVertex_face2_zero τ))
          ((edge (face2 τ 0)).toHom.toLinearMap
            (cast (congrArg (fun u => (obj u).toGradedModule.carrier)
              (vertex_face2_zero τ).symm) y)) := fun y =>
    faceEdge_eq_of_face_eq (fun v => (obj v).toGradedModule) (chMapData obj edge) τ _ _ _ _
      (face2 τ 0) f12 (vertex_face2_zero τ).symm (lastVertex_face2_zero τ) y
  refine (congrArg _ (hL x)).trans ((hR _).trans ?_)
  show _ = (edgeBetween obj edge (face2 τ 0) (vertex_face2_zero τ)
      (lastVertex_face2_zero τ)).toHom.toLinearMap
    ((edgeBetween obj edge (face2 τ 2) (vertex_face2_two τ)
      (lastVertex_face2_two τ)).toHom.toLinearMap x)
  rw [edgeBetween_apply, edgeBetween_apply]

lemma skipEdge_eq (τ : Z.cell 2) (x : (obj (Z.vertex τ)).toGradedModule.carrier) :
    skipEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x =
      (shortPath obj edge τ).toHom.toLinearMap x := by
  have f02 : Z.face τ (Fin.succAbove (⟨1, by omega⟩ : Fin 3)) (Fin.strictMono_succAbove _) =
      face2 τ 1 := rfl
  dsimp only [skipEdge]
  rw [dif_pos (show 1 ≤ 1 ∧ 1 < 1 + 1 by omega), shortPath, edgeBetween_apply]
  exact faceEdge_eq_of_face_eq (fun v => (obj v).toGradedModule) (chMapData obj edge) τ _ _ _ _
    (face2 τ 1) f02 (vertex_face2_one τ).symm (lastVertex_face2_one τ) x

/-- The `H⁰` triangle relation at `τ` in terms of `longPath` and `shortPath`. -/
lemma homotopic_field_iff (τ : Z.cell 2) :
    (∃ h : (obj (Z.vertex τ)).toGradedModule.carrier →ₗ[S]
        (obj (Z.lastVertex τ)).toGradedModule.carrier,
      GradedModule.IsHomogeneousMap (obj (Z.vertex τ)).toGradedModule
        (obj (Z.lastVertex τ)).toGradedModule (-1) h ∧
      ∀ x, rightEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1
            (leftEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x) -
          skipEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x =
        (obj (Z.lastVertex τ)).d.toLinearMap (h x) + h ((obj (Z.vertex τ)).d.toLinearMap x)) ↔
      ChainHomotopic (longPath obj edge τ) (shortPath obj edge τ) := by
  unfold ChainHomotopic
  simp only [rightEdge_leftEdge_eq obj edge τ, skipEdge_eq obj edge τ]

/-- The triangle relation of an `H⁰`-diagram for a `2`-simplex with prescribed faces and
vertices. -/
lemma triangle (K : H0Diagram.{uS, uT, uM} Z S G) (σ : Z.cell 2) {d0 d1 d2 : Z.cell 1}
    (h0 : face2 σ 0 = d0) (h1 : face2 σ 1 = d1) (h2 : face2 σ 2 = d2)
    {a b c : Z.cell 0} (p2 : Z.vertex d2 = a) (q2 : Z.lastVertex d2 = b) (p0 : Z.vertex d0 = b)
    (q0 : Z.lastVertex d0 = c) (p1 : Z.vertex d1 = a) (q1 : Z.lastVertex d1 = c) :
    ChainHomotopic ((edgeBetween K.obj K.edge d0 p0 q0).comp (edgeBetween K.obj K.edge d2 p2 q2))
      (edgeBetween K.obj K.edge d1 p1 q1) := by
  subst h0 h1 h2
  have ha : Z.vertex σ = a := (vertex_face2_two σ).symm.trans p2
  have hc : Z.lastVertex σ = c := (lastVertex_face2_zero σ).symm.trans q0
  have hb : Z.vertexAt σ 1 = b := (lastVertex_face2_two σ).symm.trans q2
  subst ha hb hc
  exact (homotopic_field_iff K.obj K.edge σ).mp (K.homotopic σ)

end Triangle

/-! ## Lifting `0`-, `1`- and `2`-simplices -/

section Lifting

variable {T : SemiBase.{uT}} {Z : SemiBase.{uZ}} {π : SemiMap T Z}

lemma face_eq_vertexAt (Y : SemiBase.{uT}) {n : ℕ} (σ : Y.cell n) (f : Fin 1 → Fin (n + 1))
    (hf : StrictMono f) : Y.face σ f hf = Y.vertexAt σ (f 0) := by
  unfold SemiBase.vertexAt
  congr 1
  exact funext fun i => by rw [Fin.eq_zero i]

lemma app_vertexAt (π : SemiMap T Z) {n : ℕ} (τ : T.cell n) (i : Fin (n + 1)) :
    π.app 0 (T.vertexAt τ i) = Z.vertexAt (π.app n τ) i :=
  π.comm τ _ _

lemma app_vertex (π : SemiMap T Z) {n : ℕ} (τ : T.cell n) :
    π.app 0 (T.vertex τ) = Z.vertex (π.app n τ) :=
  π.comm τ _ _

lemma app_lastVertex (π : SemiMap T Z) {n : ℕ} (τ : T.cell n) :
    π.app 0 (T.lastVertex τ) = Z.lastVertex (π.app n τ) :=
  π.comm τ _ _

lemma lift0 (hπ : boundaryLifting π) (v : Z.cell 0) : ∃ a : T.cell 0, π.app 0 a = v := by
  obtain ⟨τ, hτ, -⟩ := hπ 0 v
    { part := fun m h => absurd h (by omega)
      part_app := fun m h => absurd h (by omega)
      part_face := fun h _ _ => absurd h (by omega) }
  exact ⟨τ, hτ⟩

lemma lift1 (hπ : boundaryLifting π) (e : Z.cell 1) (a b : T.cell 0)
    (ha : π.app 0 a = Z.vertex e) (hb : π.app 0 b = Z.lastVertex e) :
    ∃ τ : T.cell 1, π.app 1 τ = e ∧ T.vertex τ = a ∧ T.lastVertex τ = b := by
  obtain ⟨τ, hτ, hfaces⟩ := hπ 1 e
    { part := fun m h f _ =>
        match m, h with
        | 0, _ => ![a, b] (f 0)
        | _ + 1, h => absurd h (by omega)
      part_app := fun m h f hf => by
        obtain rfl : m = 0 := by omega
        rw [face_eq_vertexAt Z e f hf]
        show π.app 0 (![a, b] (f 0)) = Z.vertexAt e (f 0)
        generalize f 0 = i
        fin_cases i
        · exact ha
        · exact hb
      part_face := fun {m k} h hk hmk => absurd hmk (by omega) }
  refine ⟨τ, hτ, ?_, ?_⟩
  · exact hfaces 0 (by omega) (fun _ => 0) (strictMono_fin_one _)
  · exact hfaces 0 (by omega) (fun _ => Fin.last 1) (strictMono_fin_one _)

/-- The codimension-one face of `Δ²` containing the two vertices `x < y`. -/
def faceIdx (x y : Fin 3) : Fin 3 := if x = 1 then 0 else if y = 1 then 2 else 1

lemma succAbove_faceIdx :
    ∀ x y : Fin 3, x < y → ∀ j : Fin 2, (faceIdx x y).succAbove j = ![x, y] j := by
  decide

lemma faceIdx_succAbove : ∀ i : Fin 3, faceIdx (i.succAbove 0) (i.succAbove 1) = i := by
  decide

lemma lift2 (hπ : boundaryLifting π) (σ : Z.cell 2) (d : Fin 3 → T.cell 1) (a : Fin 3 → T.cell 0)
    (hd : ∀ i, π.app 1 (d i) = face2 σ i)
    (hda : ∀ i j, T.vertexAt (d i) j = a (i.succAbove j))
    (ha : ∀ i, π.app 0 (a i) = Z.vertexAt σ i) :
    ∃ τ : T.cell 2, π.app 2 τ = σ ∧ ∀ i, face2 τ i = d i := by
  have hidx : ∀ f : Fin 2 → Fin 3, StrictMono f →
      Fin.succAbove (faceIdx (f 0) (f 1)) = f := fun f hf => by
    funext j
    rw [succAbove_faceIdx (f 0) (f 1) (hf (by decide : (0 : Fin 2) < 1)) j]
    fin_cases j <;> rfl
  obtain ⟨τ, hτ, hfaces⟩ := hπ 2 σ
    { part := fun m h f _ =>
        match m, h, f with
        | 0, _, f => a (f 0)
        | 1, _, f => d (faceIdx (f 0) (f 1))
        | _ + 2, h, _ => absurd h (by omega)
      part_app := fun m h f hf => by
        have hm : m = 0 ∨ m = 1 := by omega
        rcases hm with rfl | rfl
        · rw [face_eq_vertexAt Z σ f hf]
          exact ha (f 0)
        · show π.app 1 (d (faceIdx (f 0) (f 1))) = Z.face σ f hf
          rw [hd]
          unfold face2
          congr 1
          exact hidx f hf
      part_face := fun {m k} h hk hmk f hf g hg => by
        obtain rfl : k = 1 := by omega
        obtain rfl : m = 0 := by omega
        show T.face (d (faceIdx (f 0) (f 1))) g hg = a (f (g 0))
        rw [face_eq_vertexAt T _ g hg, hda, hidx f hf] }
  refine ⟨τ, hτ, fun i => ?_⟩
  have h := hfaces 1 (by omega) (Fin.succAbove i) (Fin.strictMono_succAbove i)
  refine h.trans ?_
  show d (faceIdx (i.succAbove 0) (i.succAbove 1)) = d i
  rw [faceIdx_succAbove]

end Lifting

/-! ## Degenerate simplices of a simplicial set -/

section Degenerate

variable (X : SimpBase.{uZ})

/-- The degenerate loop at `v`. -/
def degLoop (v : X.cell 0) : X.cell 1 := degenerateSimplex X v 1

lemma isDegenerate_degLoop (v : X.cell 0) : IsDegenerate X (degLoop X v) :=
  ⟨0, by omega, fun _ => 0, monotone_const, fun j => ⟨0, (Fin.eq_zero j).symm⟩, v, rfl⟩

lemma vertex_degLoop (v : X.cell 0) : X.toSemiBase.vertex (degLoop X v) = v :=
  degenerateSimplex_vertex X v 1

lemma lastVertex_degLoop (v : X.cell 0) : X.toSemiBase.lastVertex (degLoop X v) = v :=
  degenerateSimplex_lastVertex X v 1

lemma eq_degLoop_of_isDegenerate {e : X.cell 1} (he : IsDegenerate X e) :
    ∃ v : X.cell 0, e = degLoop X v := by
  obtain ⟨m, hm, s, hs, -, v, rfl⟩ := he
  obtain rfl : m = 0 := by omega
  refine ⟨v, ?_⟩
  unfold degLoop degenerateSimplex
  congr 1
  exact funext fun i => Fin.eq_zero _

lemma face_map {n k m : ℕ} (σ : X.cell m) (g : Fin (k + 1) → Fin (m + 1)) (hg : Monotone g)
    (f : Fin (n + 1) → Fin (k + 1)) (hf : StrictMono f) (h : Fin (n + 1) → Fin (m + 1))
    (hh : Monotone h) (e : ∀ i, g (f i) = h i) :
    X.toSemiBase.face (X.map σ g hg) f hf = X.map σ h hh := by
  show X.map (X.map σ g hg) f hf.monotone = X.map σ h hh
  rw [X.map_comp]
  congr 1
  exact funext e

/-- The degenerate `2`-simplex `s₁ e` (vertices `0, 1, 1`). -/
def degTop (e : X.cell 1) : X.cell 2 :=
  X.map e ![0, 1, 1] (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact Fin.zero_le _ | exact absurd h (by decide))

/-- The degenerate `2`-simplex `s₀ e` (vertices `0, 0, 1`). -/
def degBot (e : X.cell 1) : X.cell 2 :=
  X.map e ![0, 0, 1] (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact Fin.zero_le _ | exact absurd h (by decide))

/-- The degenerate `2`-simplex at `v`. -/
def degPoint (v : X.cell 0) : X.cell 2 := degenerateSimplex X v 2

lemma face2_degTop_zero (e : X.cell 1) :
    face2 (Z := X.toSemiBase) (degTop X e) 0 = degLoop X (X.toSemiBase.lastVertex e) := by
  refine (face_map X e _ _ _ _ (fun _ => 1) monotone_const (fun i => by fin_cases i <;> rfl)).trans
    ?_
  show _ = X.map (X.map e (fun _ => Fin.last 1) _) (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

lemma face2_degTop_one (e : X.cell 1) : face2 (Z := X.toSemiBase) (degTop X e) 1 = e := by
  refine (face_map X e _ _ _ _ id monotone_id (fun i => by fin_cases i <;> rfl)).trans ?_
  exact X.map_id e

lemma face2_degTop_two (e : X.cell 1) : face2 (Z := X.toSemiBase) (degTop X e) 2 = e := by
  refine (face_map X e _ _ _ _ id monotone_id (fun i => by fin_cases i <;> rfl)).trans ?_
  exact X.map_id e

lemma face2_degBot_zero (e : X.cell 1) : face2 (Z := X.toSemiBase) (degBot X e) 0 = e := by
  refine (face_map X e _ _ _ _ id monotone_id (fun i => by fin_cases i <;> rfl)).trans ?_
  exact X.map_id e

lemma face2_degBot_one (e : X.cell 1) : face2 (Z := X.toSemiBase) (degBot X e) 1 = e := by
  refine (face_map X e _ _ _ _ id monotone_id (fun i => by fin_cases i <;> rfl)).trans ?_
  exact X.map_id e

lemma face2_degBot_two (e : X.cell 1) :
    face2 (Z := X.toSemiBase) (degBot X e) 2 = degLoop X (X.toSemiBase.vertex e) := by
  refine (face_map X e _ _ _ _ (fun _ => 0) monotone_const (fun i => by fin_cases i <;> rfl)).trans
    ?_
  show _ = X.map (X.map e (fun _ => 0) _) (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

lemma face2_degPoint (v : X.cell 0) (i : Fin 3) :
    face2 (Z := X.toSemiBase) (degPoint X v) i = degLoop X v := by
  refine (face_map X v _ _ _ _ (fun _ => 0) monotone_const (fun _ => rfl)).trans ?_
  rfl

lemma vertexAt_degPoint (v : X.cell 0) (i : Fin 3) :
    X.toSemiBase.vertexAt (degPoint X v) i = v := by
  have h : X.toSemiBase.vertexAt (degPoint X v) i = X.map v id monotone_id := by
    refine face_map X v _ _ _ _ id monotone_id (fun j => ?_)
    exact (Fin.eq_zero j).symm
  rw [h]
  exact X.map_id v

end Degenerate

end ImplicitAtlas.Full.FA.DescentAlgebra
end
