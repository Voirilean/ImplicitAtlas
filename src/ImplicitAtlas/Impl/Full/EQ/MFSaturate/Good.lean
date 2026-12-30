import ImplicitAtlas.Impl.Full.EQ.MFSaturate.Levels
import ImplicitAtlas.Impl.Full.EQ.MFSaturate.Geometry

/-!
# Validity and strictness of the faces of every level
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSat

variable {I : Type} {Y : MFSet I}

/-- Two faces agree when their members agree and the identifications agree after transport. -/
theorem datum_eq {Mem : Key I → Type} {k a b : Key I} {ma : Mem a} {mb : Mem b}
    {f : (keyObj Y a).space → (keyObj Y k).space} {f' : (keyObj Y b).space → (keyObj Y k).space}
    {g : (keyObj Y a).S → (keyObj Y k).S} {g' : (keyObj Y b).S → (keyObj Y k).S}
    (e : (⟨a, ma⟩ : Σ k, Mem k) = ⟨b, mb⟩)
    (hf : ∀ x, f x = f' (cast (congrArg (fun j : Σ k, Mem k => (keyObj Y j.1).space) e) x))
    (hg : ∀ t, g t = g' (cast (congrArg (fun j : Σ k, Mem k => (keyObj Y j.1).S) e) t)) :
    (⟨a, ma, f, g⟩ : Datum Y Mem k) = ⟨b, mb, f', g'⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq h
  obtain rfl : f = f' := funext hf
  obtain rfl : g = g' := funext hg
  rfl

/-- Every member of the level is a PL manifold with cells whose faces are identified with members,
strictly transitively. -/
structure Good (L : Level Y) : Prop where
  cells : ∀ (k : Key I), L.Mem k → (keyObj Y k).IsPLCells
  ident : ∀ (k : Key I) (w : L.Mem k) (s : (keyObj Y k).S),
    IsFaceIdentification (keyObj Y k) (keyObj Y (L.face ⟨k, w⟩ s).key) s
      (L.face ⟨k, w⟩ s).incl (L.face ⟨k, w⟩ s).parent
  max : ∀ (k : Key I) (w : L.Mem k) (s : (keyObj Y k).S), IsMax s →
    L.face ⟨k, w⟩ s = ⟨k, w, fun x => x, fun t => t⟩
  comp : ∀ (k : Key I) (w : L.Mem k) (s : (keyObj Y k).S)
    (t : (keyObj Y (L.face ⟨k, w⟩ s).key).S),
    L.face ⟨k, w⟩ ((L.face ⟨k, w⟩ s).parent t) =
      (L.face ⟨k, w⟩ s).comp (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t)

theorem Good.strict {L : Level Y} (hL : Good L) : strictFaces L.toFaceIndex := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨k, w⟩ s hs
    have H : ∀ d : Datum Y L.Mem k, d = ⟨k, w, fun x => x, fun t => t⟩ →
        ∃ h : (⟨d.key, d.mem⟩ : L.Idx) = ⟨k, w⟩,
          (∀ x, d.incl x = cast (congrArg L.toFaceIndex.cell h) x) ∧
          (∀ t, d.parent t = cast (congrArg L.toFaceIndex.face h) t) := by
      rintro d rfl
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    exact H _ (hL.max k w s hs)
  · rintro ⟨k, w⟩ s t
    have H : ∀ d : Datum Y L.Mem k,
        d = (L.face ⟨k, w⟩ s).comp (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t) →
        (⟨(L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).key,
          (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).mem⟩ : L.Idx) =
          ⟨d.key, d.mem⟩ := by
      rintro d rfl
      rfl
    exact H _ (hL.comp k w s t)
  · rintro ⟨k, w⟩ s t
    have H : ∀ d : Datum Y L.Mem k,
        d = (L.face ⟨k, w⟩ s).comp (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t) →
        ∀ (h : (⟨(L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).key,
          (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).mem⟩ : L.Idx) =
          ⟨d.key, d.mem⟩) x,
          (L.face ⟨k, w⟩ s).incl
              ((L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).incl x) =
            d.incl (cast (congrArg L.toFaceIndex.cell h) x) := by
      rintro d rfl h x
      rfl
    exact H _ (hL.comp k w s t)
  · rintro ⟨k, w⟩ s t
    have H : ∀ d : Datum Y L.Mem k,
        d = (L.face ⟨k, w⟩ s).comp (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t) →
        ∀ (h : (⟨(L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).key,
          (L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).mem⟩ : L.Idx) =
          ⟨d.key, d.mem⟩) u,
          (L.face ⟨k, w⟩ s).parent
              ((L.face ⟨(L.face ⟨k, w⟩ s).key, (L.face ⟨k, w⟩ s).mem⟩ t).parent u) =
            d.parent (cast (congrArg L.toFaceIndex.face h) u) := by
      rintro d rfl h u
      rfl
    exact H _ (hL.comp k w s t)

theorem good_base : Good (base Y) where
  cells k w := by
    cases k with
    | inl i => exact Y.valid.1 i
    | inr h => exact Empty.elim w
  ident k w s := by
    cases k with
    | inl i => exact Y.valid.2 i s
    | inr h => exact Empty.elim w
  max k w s hs := by
    cases k with
    | inl i =>
      obtain ⟨h, h1, h2⟩ := Y.strict.1 i s hs
      have e : (⟨.inl (Y.child i s), ()⟩ : (base Y).Idx) = ⟨.inl i, ()⟩ :=
        congrArg (fun i => (⟨.inl i, ()⟩ : (base Y).Idx)) h
      exact datum_eq e h1 h2
    | inr h => exact Empty.elim w
  comp k w s t := by
    cases k with
    | inl i =>
      have e : (⟨.inl (Y.child (Y.child i s) t), ()⟩ : (base Y).Idx) =
          ⟨.inl (Y.child i (Y.parentFace i s t)), ()⟩ :=
        congrArg (fun i => (⟨.inl i, ()⟩ : (base Y).Idx)) (Y.strict.2.1 i s t)
      refine (datum_eq e ?_ ?_).symm
      · exact Y.strict.2.2.1 i s t (Y.strict.2.1 i s t)
      · exact Y.strict.2.2.2 i s t (Y.strict.2.1 i s t)
    | inr h => exact Empty.elim w

theorem next_face_new {L : Level Y} {h : Shape} (c : Code L (.inr h)) (s : h.cell.S)
    (hs : h.cell.dim s < h.cell.topDim) :
    L.next.face ⟨.inr h, Sum.inr c⟩ s =
      ⟨(c.1.idx s hs).1, Sum.inl (c.1.idx s hs).2, c.1.incl s hs, c.1.parentFace s hs⟩ :=
  dif_pos hs

theorem next_face_top {L : Level Y} {h : Shape} (c : Code L (.inr h)) (s : h.cell.S)
    (hs : ¬h.cell.dim s < h.cell.topDim) :
    L.next.face ⟨.inr h, Sum.inr c⟩ s = ⟨.inr h, Sum.inr c, fun x => x, fun t => t⟩ :=
  dif_neg hs

theorem good_next {L : Level Y} (hL : Good L) : Good L.next where
  cells k w :=
    match k, w with
    | k, Sum.inl w => hL.cells k w
    | .inl _, Sum.inr c => Empty.elim c
    | .inr _, Sum.inr c => c.2.1
  ident k w s :=
    match k, w, s with
    | k, Sum.inl w, s => hL.ident k w s
    | .inl _, Sum.inr c, _ => Empty.elim c
    | .inr h, Sum.inr c, s => by
      by_cases hs : h.cell.dim s < h.cell.topDim
      · rw [next_face_new c s hs]
        exact c.2.2.1 s hs
      · rw [next_face_top c s hs]
        have htop : s = h.cell.top := by
          by_contra hne
          exact hs (dim_lt_topDim c.2.1 hne)
        subst htop
        exact isFaceIdentification_top c.2.1
  max k w s :=
    match k, w, s with
    | k, Sum.inl w, s => fun hs => congrArg (Datum.map (fun _ => Sum.inl)) (hL.max k w s hs)
    | .inl _, Sum.inr c, _ => Empty.elim c
    | .inr h, Sum.inr c, s => fun hs => by
      have htop : s = h.cell.top := hs.eq_of_le (c.2.1.2.2.2.1 s)
      exact next_face_top c s (by rw [htop]; exact lt_irrefl _)
  comp k w s :=
    match k, w, s with
    | k, Sum.inl w, s => fun t => congrArg (Datum.map (fun _ => Sum.inl)) (hL.comp k w s t)
    | .inl _, Sum.inr c, _ => Empty.elim c
    | .inr h, Sum.inr c, s => by
      by_cases hs : h.cell.dim s < h.cell.topDim
      · rw [next_face_new c s hs]
        intro t
        obtain ⟨h', e, hi, hp⟩ := c.2.2.2 s hs t
        refine (next_face_new c _ h').trans ?_
        exact datum_eq (congrArg (fun j : L.Idx => (⟨j.1, Sum.inl j.2⟩ : L.next.Idx)) e) hi hp
      · rw [next_face_top c s hs]
        intro t
        rfl

/-- Faces of a level covered by good levels are good. -/
theorem good_of_cover (L' : Level Y)
    (h : ∀ (k : Key I) (w' : L'.Mem k), ∃ (L : Level Y) (f : ∀ k, L.Mem k → L'.Mem k),
      Good L ∧ IsEmb f ∧ ∃ w, f k w = w') : Good L' where
  cells k w' := by
    obtain ⟨L, f, hL, -, w, -⟩ := h k w'
    exact hL.cells k w
  ident k w' s := by
    obtain ⟨L, f, hL, hf, w, rfl⟩ := h k w'
    rw [hf k w s]
    exact hL.ident k w s
  max k w' s hs := by
    obtain ⟨L, f, hL, hf, w, rfl⟩ := h k w'
    rw [hf k w s, hL.max k w s hs]
    rfl
  comp k w' s := by
    obtain ⟨L, f, hL, hf, w, rfl⟩ := h k w'
    rw [hf k w s]
    intro t
    exact (hf k w _).trans ((congrArg (Datum.map f) (hL.comp k w s t)).trans
      (congrArg (((L.face ⟨k, w⟩ s).map f).comp) (hf _ _ _).symm))

theorem good_level : ∀ n, Good (level Y n)
  | 0 => good_base
  | n + 1 => good_next (good_level n)

theorem good_omega : Good (omega Y) :=
  good_of_cover _ fun k w' =>
    ⟨level Y w'.1, toNew w'.1, good_level _, isEmb_toNew _, ofNew w'.1 k w'.2, toNew_ofNew _ _ _⟩

end ImplicitAtlas.Full.EQ.MFSat
