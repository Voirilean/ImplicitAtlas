import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Geometry.Main

/-! # Pardon §7.1, (7.1.2) and (7.1.6): inner faces inside one block

An inner face of the source word `a → b` followed by the block decomposition `c : b → d`.
On each target block the componentwise map `g` (the face component on the actual factors) is
either an equality transport (the block does not contain the changed slot), or it is exactly
the local face map of the corresponding block word, and `elemStep_compose` finishes. -/
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

/-- Transport a componentwise tensor map along a change of word length. -/
theorem tensorFamMap_transport {n n' : ℕ} (e : n = n') {X Y : Fin n → C} {X' Y' : Fin n' → C}
    (hX : ∀ k : Fin n, X k = X' (k.cast e)) (hY : ∀ k : Fin n, Y k = Y' (k.cast e))
    (f : ∀ k, X k ⟶ Y k) (f' : ∀ k : Fin n', X' k ⟶ Y' k)
    (hf : ∀ k : Fin n, f k ≫ eqToHom (hY k) = eqToHom (hX k) ≫ f' (k.cast e))
    (tX : tensorFam n X = tensorFam n' X') (tY : tensorFam n Y = tensorFam n' Y') :
    tensorFamMap n f ≫ eqToHom tY = eqToHom tX ≫ tensorFamMap n' f' := by
  subst e
  have ex : X = X' := funext hX
  have ey : Y = Y' := funext hY
  exact tensorFamMap_congr ex ey f f' hf

theorem tensorFam_transport_eq {n n' : ℕ} (e : n = n') {X : Fin n → C} {X' : Fin n' → C}
    (hX : ∀ k : Fin n, X k = X' (k.cast e)) : tensorFam n X = tensorFam n' X' := by
  subst e
  exact congrArg (tensorFam n) (funext hX)

namespace FModule
variable {c : Coarsens a b} {h : c.IsFace}

theorem faceComponent_slot (p : c.FacePosition h) :
    W.faceComponent p p.slot = W.toFModuleData.faceMap p.datum := by
  unfold faceComponent
  rw [dif_pos rfl]

theorem faceComponent_ne (p : c.FacePosition h) (j : Fin b.m) (hj : j ≠ p.slot) :
    W.faceComponent p j = eqToHom (congrArg W.obj (p.other j hj).symm) := by
  unfold faceComponent
  rw [dif_neg hj]

theorem faceComponent_of_eq (p : c.FacePosition h) (j : Fin b.m) (hj : j = p.slot) :
    W.faceComponent p j =
      eqToHom (congrArg (fun j : Fin b.m => W.obj (a.factor (j.cast h.1))) hj) ≫
        W.toFModuleData.faceMap p.datum ≫
        eqToHom (congrArg (fun j : Fin b.m => W.obj (b.factor j)) hj.symm) := by
  subst hj
  rw [faceComponent_slot]
  simp

/-- A face map only depends on the local index, up to equality transport at both ends. -/
theorem eqToHom_faceMap_eqToHom {T T' X X' : FlowTriple P} (hT : T = T') (hX : X = X')
    (d : FaceDatum T X) (d' : FaceDatum T' X') (hk : d.k.val = d'.k.val)
    {U V : C} (p : U = W.obj X) (q : W.obj T = V) (p' : U = W.obj X') (q' : W.obj T' = V) :
    eqToHom p ≫ W.toFModuleData.faceMap d ≫ eqToHom q =
      eqToHom p' ≫ W.toFModuleData.faceMap d' ≫ eqToHom q' := by
  subst hT hX
  obtain ⟨k, h0, hn, o⟩ := d
  obtain ⟨k', h0', hn', o'⟩ := d'
  have hkk : k = k' := Fin.ext hk
  subst hkk
  rfl

end FModule

theorem FModule.face_block_compose (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (h : (e.trans c).cut = c.cut)
    (g : ∀ n, W.blockEntry a n ⟶ W.blockEntry b n)
    (hg : ∀ j : Fin b.m, g j.val =
      eqToHom (W.blockEntry_at a (j.cast he.1)) ≫ W.faceComponent (e.facePosition he) j ≫
      eqToHom (W.blockEntry_at b j).symm)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i) :
    (eqToHom (congrArg (fun p => parts (W.blockEntry a) p i.val) h) ≫
      tensorFamMap (c.width i)
        (X := fun k => W.blockEntry a (c.cut i.val + k.val))
        (Y := fun k => W.blockEntry b (c.cut i.val + k.val))
        (fun k => g (c.cut i.val + k.val))) ≫
      (eqToHom (W.block_tensor c i B) ≫ W.compose B.word) =
    eqToHom (W.block_tensor (e.trans c) i A) ≫ W.compose A.word := by
  rcases Coarsens.face_block_cases e he c i B A with ⟨hAB, hne⟩ | ⟨x, hx, hslot, hkk⟩
  · -- The block is untouched: every component is an equality transport.
    have hk : ∀ k : Fin (c.width i),
        W.blockEntry a (c.cut i.val + k.val) = W.blockEntry b (c.cut i.val + k.val) := by
      intro k
      exact ((W.blockEntry_at a ((c.sourceIndex i k).cast he.1)).trans
        (congrArg W.obj ((e.facePosition he).other (c.sourceIndex i k) (hne k)).symm)).trans
        (W.blockEntry_at b (c.sourceIndex i k)).symm
    have hM : ∀ k : Fin (c.width i), g (c.cut i.val + k.val) = eqToHom (hk k) := by
      intro k
      have := hg (c.sourceIndex i k)
      rw [FModule.faceComponent_ne W (e.facePosition he) _ (hne k)] at this
      refine this.trans ?_
      simp
    have hMt : tensorFamMap (c.width i)
        (X := fun k => W.blockEntry a (c.cut i.val + k.val))
        (Y := fun k => W.blockEntry b (c.cut i.val + k.val))
        (fun k => g (c.cut i.val + k.val)) =
        eqToHom (congrArg (tensorFam (c.width i)) (funext hk)) := by
      rw [← tensorFamMap_eqToHom hk]
      rw [show (fun k : Fin (c.width i) => g (c.cut i.val + k.val)) =
        fun k => eqToHom (hk k) from funext hM]
    have comp : ∀ {u v : FlowFactors (d.factor i)} (huv : u = v),
        eqToHom (congrArg W.tensorFactors huv) ≫ W.compose v = W.compose u := by
      intro u v huv
      subst huv
      simp
    rw [← comp hAB, hMt]
    simp only [Category.assoc]
    repeat erw [eqToHom_trans_assoc]
  · -- The block contains the changed slot: it is the local face map of `x`.
    have hm : B.word.m = A.word.m := hx.1
    have hX : ∀ k : Fin (c.width i),
        W.blockEntry a (c.cut i.val + k.val) =
          W.obj (A.word.factor ((k.cast B.size.symm).cast hm)) := by
      intro k
      rw [A.factors]
      have hv : ((e.trans c).sourceIndex i
          (((k.cast B.size.symm).cast hm).cast A.size)).val = c.cut i.val + k.val := by
        show (e.trans c).cut i.val + k.val = _
        rw [congrFun h i.val]
      rw [← hv]
      exact W.blockEntry_at a _
    have hY : ∀ k : Fin (c.width i),
        W.blockEntry b (c.cut i.val + k.val) = W.obj (B.word.factor (k.cast B.size.symm)) := by
      intro k
      rw [B.factors]
      exact W.blockEntry_at b (c.sourceIndex i k)
    have hT : b.factor (e.facePosition he).slot = B.word.factor (x.facePosition hx).slot := by
      rw [B.factors]
      exact congrArg b.factor (Fin.ext hslot.symm)
    have hXX : a.factor ((e.facePosition he).slot.cast he.1) =
        A.word.factor ((x.facePosition hx).slot.cast hm) := by
      rw [A.factors]
      refine congrArg a.factor (Fin.ext ?_)
      show (e.facePosition he).slot.val = (e.trans c).cut i.val + (x.facePosition hx).slot.val
      rw [congrFun h i.val]
      exact hslot.symm
    have hf : ∀ k : Fin (c.width i),
        g (c.sourceIndex i k).val ≫ eqToHom (hY k) =
          eqToHom (hX k) ≫ W.faceComponent (x.facePosition hx) (k.cast B.size.symm) := by
      intro k
      rw [hg (c.sourceIndex i k)]
      by_cases hs : k.cast B.size.symm = (x.facePosition hx).slot
      · have hJ : c.sourceIndex i k = (e.facePosition he).slot := by
          apply Fin.ext
          have : k.val = (x.facePosition hx).slot.val := congrArg Fin.val hs
          show c.cut i.val + k.val = _
          rw [this]
          exact hslot
        rw [FModule.faceComponent_of_eq W (e.facePosition he) _ hJ,
          FModule.faceComponent_of_eq W (x.facePosition hx) _ hs]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        exact FModule.eqToHom_faceMap_eqToHom W hT hXX _ _ hkk.symm _ _ _ _
      · have hJ : c.sourceIndex i k ≠ (e.facePosition he).slot := by
          intro hJ
          apply hs
          apply Fin.ext
          have h1 : c.cut i.val + k.val = (e.facePosition he).slot.val := congrArg Fin.val hJ
          show k.val = _
          omega
        rw [FModule.faceComponent_ne W (e.facePosition he) _ hJ,
          FModule.faceComponent_ne W (x.facePosition hx) _ hs]
        simp
    have tl : tensorFamMap (c.width i)
        (X := fun k => W.blockEntry a (c.cut i.val + k.val))
        (Y := fun k => W.blockEntry b (c.cut i.val + k.val))
        (fun k => g (c.cut i.val + k.val)) ≫ eqToHom (W.block_tensor c i B) =
        eqToHom (tensorFam_transport_eq B.size.symm
          (X' := fun j => W.obj (A.word.factor (j.cast hm))) hX) ≫
        tensorFamMap B.word.m
          (X := fun j => W.obj (A.word.factor (j.cast hm)))
          (Y := fun j => W.obj (B.word.factor j))
          (W.faceComponent (x.facePosition hx)) :=
      tensorFamMap_transport B.size.symm
        (X' := fun j => W.obj (A.word.factor (j.cast hm)))
        (Y' := fun j => W.obj (B.word.factor j)) hX hY _ _ hf _ _
    have step : (eqToHom (congrArg (fun p => parts (W.blockEntry a) p i.val) h) ≫
        tensorFamMap (c.width i)
          (X := fun k => W.blockEntry a (c.cut i.val + k.val))
          (Y := fun k => W.blockEntry b (c.cut i.val + k.val))
          (fun k => g (c.cut i.val + k.val))) ≫ eqToHom (W.block_tensor c i B) =
        eqToHom (W.block_tensor (e.trans c) i A) ≫ W.elemStep x (Or.inr hx) := by
      rw [Category.assoc, tl, FModule.elemStep_face W _ (x.facePosition hx), FModule.faceStep]
      simp only [← Category.assoc, eqToHom_trans]
    rw [← W.elemStep_compose x (Or.inr hx)]
    have := congrArg (fun f => f ≫ W.compose B.word) step
    simpa only [Category.assoc] using this

end ImplicitAtlas.Full.FA
end
