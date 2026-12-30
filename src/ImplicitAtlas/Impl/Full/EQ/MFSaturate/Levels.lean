import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces

/-!
# Index structure for the saturation of an MF-set (Pardon §8.7, after Def. 8.7.6)

Members are added in rounds.  A member is a *key* (an original index, or the shape of an added
cell) together with a witness.  The underlying cell depends only on the key, so passing from one
round to a later one, or to the union of all rounds, preserves cells definitionally.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSat

/-- A cell on a subset of a Euclidean space with strata `Fin card`.  Shapes form a small type and
represent every PL manifold with cells up to isomorphism. -/
structure Shape where
  amb : ℕ
  pts : Set (Euc amb)
  card : ℕ
  order : PartialOrder (Fin card)
  strat : pts → Fin card
  dim : Fin card → ℕ
  top : Fin card

/-- The cell data of a shape. -/
def Shape.cell (h : Shape) : PLCellsData where
  amb := h.amb
  space := h.pts
  emb := Subtype.val
  S := Fin h.card
  order := h.order
  strat := h.strat
  dim := h.dim
  top := h.top

variable {I : Type}

/-- An original index or the shape of an added cell. -/
abbrev Key (I : Type) := I ⊕ Shape

/-- The cell attached to a key. -/
def keyObj (Y : MFSet I) : Key I → PLCellsData := Sum.elim Y.obj Shape.cell

/-- One face of a member whose cell is `keyObj Y k`. -/
structure Datum (Y : MFSet I) (Mem : Key I → Type) (k : Key I) where
  key : Key I
  mem : Mem key
  incl : (keyObj Y key).space → (keyObj Y k).space
  parent : (keyObj Y key).S → (keyObj Y k).S

variable {Y : MFSet I}

/-- Relabel the witness of a face. -/
def Datum.map {Mem Mem' : Key I → Type} {k : Key I} (f : ∀ k, Mem k → Mem' k)
    (d : Datum Y Mem k) : Datum Y Mem' k :=
  ⟨d.key, f _ d.mem, d.incl, d.parent⟩

/-- A face of a face. -/
def Datum.comp {Mem : Key I → Type} {k : Key I} (d : Datum Y Mem k) (d' : Datum Y Mem d.key) :
    Datum Y Mem k :=
  ⟨d'.key, d'.mem, fun x => d.incl (d'.incl x), fun t => d.parent (d'.parent t)⟩

/-- A family of members over the keys together with their faces. -/
structure Level (Y : MFSet I) where
  Mem : Key I → Type
  face : (j : Σ k, Mem k) → (s : (keyObj Y j.1).S) → Datum Y Mem j.1

/-- The index type of a level. -/
abbrev Level.Idx (L : Level Y) : Type := Σ k, L.Mem k

/-- The face data of a level. -/
def Level.toFaceIndex (L : Level Y) : FaceIndex L.Idx where
  obj j := keyObj Y j.1
  child j s := ⟨(L.face j s).key, (L.face j s).mem⟩
  incl j s := (L.face j s).incl
  parentFace j s := (L.face j s).parent

/-- New members over a key: a shape which is a PL manifold with cells, together with a valid
strict filling of its faces by members of `L`. -/
def Code (L : Level Y) : Key I → Type
  | .inl _ => Empty
  | .inr h =>
    {F : BoundaryFilling L.toFaceIndex h.cell // h.cell.IsPLCells ∧ F.Valid ∧ F.Strict}

/-- The faces of a new member: the filling in positive codimension, the member itself
otherwise. -/
def newFace (L : Level Y) (h : Shape) (c : Code L (.inr h)) (s : h.cell.S) :
    Datum Y (fun k => L.Mem k ⊕ Code L k) (.inr h) :=
  if hs : h.cell.dim s < h.cell.topDim then
    ⟨(c.1.idx s hs).1, Sum.inl (c.1.idx s hs).2, c.1.incl s hs, c.1.parentFace s hs⟩
  else ⟨.inr h, Sum.inr c, fun x => x, fun t => t⟩

/-- The faces of an added member, over an arbitrary key. -/
def codeFace (L : Level Y) : (k : Key I) → Code L k → (s : (keyObj Y k).S) →
    Datum Y (fun k => L.Mem k ⊕ Code L k) k
  | .inl _, c, _ => Empty.elim c
  | .inr h, c, s => newFace L h c s

/-- Add all fillings of members of `L`.  The case split is on the witness first, so that the faces
of an old member are computed without knowing its key. -/
def Level.next (L : Level Y) : Level Y where
  Mem k := L.Mem k ⊕ Code L k
  face j s :=
    Sum.elim (β := Code L j.1)
      (fun w => (L.face ⟨j.1, w⟩ s).map (fun _ => Sum.inl))
      (fun c => codeFace L j.1 c s) j.2

/-- The original MF-set as a level. -/
def base (Y : MFSet I) : Level Y where
  Mem := Sum.elim (fun _ => Unit) (fun _ => Empty)
  face j s :=
    match j, s with
    | ⟨.inl i, _⟩, s => ⟨.inl (Y.child i s), (), Y.incl i s, Y.parentFace i s⟩
    | ⟨.inr _, w⟩, _ => Empty.elim w

/-- The `n`-th round. -/
def level (Y : MFSet I) : ℕ → Level Y
  | 0 => base Y
  | n + 1 => (level Y n).next

/-- The members which first appear in round `n`. -/
def New (Y : MFSet I) : ℕ → Key I → Type
  | 0, k => (base Y).Mem k
  | n + 1, k => Code (level Y n) k

/-- The first appearance of a member of round `n`. -/
def toNew : (n : ℕ) → (k : Key I) → (level Y n).Mem k → Σ m, New Y m k
  | 0, _, w => ⟨0, w⟩
  | n + 1, k, w =>
    Sum.elim (β := Code (level Y n) k) (fun w' => toNew n k w') (fun c => ⟨n + 1, c⟩) w

/-- A member appearing first in round `n`, as a member of round `n`. -/
def ofNew : (n : ℕ) → (k : Key I) → New Y n k → (level Y n).Mem k
  | 0, _, x => x
  | _ + 1, _, x => Sum.inr x

theorem toNew_ofNew (n : ℕ) (k : Key I) (x : New Y n k) : toNew n k (ofNew n k x) = ⟨n, x⟩ := by
  cases n <;> rfl

/-- The union of all rounds, without repetitions. -/
def omega (Y : MFSet I) : Level Y where
  Mem k := Σ n, New Y n k
  face j s := ((level Y j.2.1).face ⟨j.1, ofNew j.2.1 j.1 j.2.2⟩ s).map (toNew j.2.1)

/-- A relabelling of witnesses which commutes with taking faces. -/
def IsEmb {L L' : Level Y} (f : ∀ k, L.Mem k → L'.Mem k) : Prop :=
  ∀ (k : Key I) (w : L.Mem k) (s : (keyObj Y k).S),
    L'.face ⟨k, f k w⟩ s = (L.face ⟨k, w⟩ s).map f

theorem isEmb_toNew : (n : ℕ) → IsEmb (L := level Y n) (L' := omega Y) (toNew n)
  | 0 => fun _ _ _ => rfl
  | n + 1 => fun k w s =>
    match w, s with
    | Sum.inl w, s => isEmb_toNew n k w s
    | Sum.inr _, _ => rfl

theorem exists_lift {m N : ℕ} (h : m ≤ N) (k : Key I) (x : New Y m k) :
    ∃ w : (level Y N).Mem k, toNew N k w = ⟨m, x⟩ := by
  induction h with
  | refl => exact ⟨ofNew m k x, toNew_ofNew m k x⟩
  | step _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨Sum.inl w, hw⟩

theorem toNew_fst_le : (n : ℕ) → (k : Key I) → (w : (level Y n).Mem k) → (toNew n k w).1 ≤ n
  | 0, _, _ => le_refl 0
  | n + 1, k, w =>
    match w with
    | Sum.inl w => Nat.le_succ_of_le (toNew_fst_le n k w)
    | Sum.inr _ => le_refl _

theorem toNew_injective : (n : ℕ) → (k : Key I) → Function.Injective (toNew (Y := Y) n k)
  | 0, k => fun a b h => by
    have h' : (⟨0, a⟩ : Σ m, New Y m k) = ⟨0, b⟩ := h
    exact sigma_mk_injective (β := fun m => New Y m k) h'
  | n + 1, k => fun a b h =>
    match a, b, h with
    | Sum.inl a, Sum.inl b, h => congrArg Sum.inl (toNew_injective n k h)
    | Sum.inl a, Sum.inr b, h => by
      have h1 := toNew_fst_le n k a
      have h2 : (toNew n k a).1 = n + 1 := congrArg Sigma.fst h
      omega
    | Sum.inr a, Sum.inl b, h => by
      have h1 := toNew_fst_le n k b
      have h2 : n + 1 = (toNew n k b).1 := congrArg Sigma.fst h
      omega
    | Sum.inr a, Sum.inr b, h => by
      have h' : (⟨n + 1, a⟩ : Σ m, New Y m k) = ⟨n + 1, b⟩ := h
      exact congrArg Sum.inr (sigma_mk_injective (β := fun m => New Y m k) h')

end ImplicitAtlas.Full.EQ.MFSat
