import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# Surjectivity of the universal projection at a smooth unmarked point (Pardon Def. 9.1.1 (a))

The point is added as the last mark of the same curve.  Forgetting it gives back the
original curve, so the stabilization does not contract any component.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint

open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

variable {g n : ℕ}

theorem snoc_injective_of_not_mem {α : Type} {l : Fin n → α} {x : α}
    (h : Function.Injective l) (hx : x ∉ Set.range l) :
    Function.Injective (Fin.snoc (α := fun _ => α) l x) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact (hx ⟨j, hij.symm⟩).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact (hx ⟨i, hij⟩).elim
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      rw [h hij]

/-- The curve of `Γ` with `x` as an additional last mark. -/
def addMark (Γ : StableMarked g n) (x : Γ.val.curve.C) (hx : x ∉ Γ.val.curve.nodes)
    (hxm : x ∉ Set.range Γ.val.mark) : MarkedCurve g (n+1) where
  curve := Γ.val.curve
  mark := Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x
  legal := by
    refine ⟨snoc_injective_of_not_mem Γ.val.legal.1 hxm, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact hx
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact Γ.val.legal.2 i
  genus_eq := Γ.val.genus_eq

/-- Stability is inherited: an automorphism fixing the enlarged marking fixes the old one. -/
theorem stable_addMark (Γ : StableMarked g n) (x : Γ.val.curve.C) (hx : x ∉ Γ.val.curve.nodes)
    (hxm : x ∉ Set.range Γ.val.mark) :
    IsStable (markedRelation g (n+1)) (addMark Γ x hx hxm) := by
  let f : automorphismGroup (markedRelation g (n+1)) (addMark Γ x hx hxm) →
      automorphismGroup (markedRelation g n) Γ.val := fun e => by
    let u := (iso_mem_iff.mp e.property.1).choose
    have hu : u.hom = e.val := (iso_mem_iff.mp e.property.1).choose_spec
    have hm : ∀ i, (e.val : Equiv.Perm Γ.val.curve.C) (Γ.val.mark i) = Γ.val.mark i := by
      intro i
      have h := e.property.2 i.castSucc
      change (e.val : Equiv.Perm Γ.val.curve.C)
          (Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x i.castSucc) =
        Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x i.castSucc at h
      rwa [Fin.snoc_castSucc] at h
    exact ⟨e.val, ⟨⟨⟨u.lift, e.val, by
      intro a
      exact (congrArg (fun f : Equiv.Perm Γ.val.curve.C => f (Γ.val.curve.ν a)) hu).symm.trans
        (u.hom_ν a), hm⟩, rfl⟩, hm⟩⟩
  letI : Finite (automorphismGroup (markedRelation g n) Γ.val) := Γ.property
  exact Finite.of_injective f (fun a b hab => Subtype.ext
    (congrArg (fun w : automorphismGroup (markedRelation g n) Γ.val => w.val) hab))

/-- A smooth unmarked point is the image of the forgotten mark. -/
theorem smoothPoint_lift (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n)
    (x : Γ.val.curve.C) (hx : x ∉ Γ.val.curve.nodes) (hxm : x ∉ Set.range Γ.val.mark) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, x⟩ := by
  let A : StableMarked g (n+1) := ⟨addMark Γ x hx hxm, stable_addMark Γ x hx hxm⟩
  let e : MarkedCurve.Iso (dropAux (n := n) (r := 1) A.val) Γ.val :=
    { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) Γ.val.curve.N ω
      hom := Equiv.refl Γ.val.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun i => by
        change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x i.castSucc = Γ.val.mark i
        rw [Fin.snoc_castSucc] }
  let s : Stabilization (n := n) (r := 1) A.val :=
    ⟨hg, Γ, ⇑(Equiv.refl Γ.val.curve.C), Contraction.iso e⟩
  refine ⟨A, s, ?_⟩
  have hlast : (A.val.mark (Fin.last n) : Γ.val.curve.C) = x := by
    change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x (Fin.last n) = x
    rw [Fin.snoc_last]
  change (⟨Γ, Equiv.refl Γ.val.curve.C (A.val.mark (Fin.last n))⟩ :
    UniversalCurve (markedRelation g n)) = ⟨Γ, x⟩
  rw [hlast]
  rfl

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
