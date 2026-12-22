import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Slice.Main

/-! Pardon (7.1.1), (7.1.6): a multiplication entirely inside the prefix. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {n : ℕ} {X : Fin (n+2) → FlowTriple P} {Y : Fin (n+1) → FlowTriple P}
    {k : Fin n} (p : Slice X Y k.castSucc)

def Slice.prefix (p : Slice X Y k.castSucc) :
    Slice (fun i => X i.castSucc) (fun i => Y i.castSucc) k where
  before i h := p.before i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)
  after i h := p.after i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)
  datum := p.datum

private theorem dec_yes {a : Prop} (d : Decidable a) (h : a) : d = isTrue h := by
  cases d with
  | isTrue _ => rfl
  | isFalse e => exact (e h).elim

private theorem dec_no {a : Prop} (d : Decidable a) (h : ¬ a) : d = isFalse h := by
  cases d with
  | isFalse _ => rfl
  | isTrue e => exact (h e).elim

section
variable {m : ℕ} {A : Fin (m+1) → FlowTriple P} {B : Fin m → FlowTriple P}
    {l : Fin m} (r : Slice A B l) (W : FModule C P)

theorem entry_before (i : Fin m) (h : i < l) :
    HEq (r.entry W i) (eqToHom (congrArg W.obj (r.before i h).symm)) := by
  simp only [Slice.entry, dec_yes (i.decLt l) h]
  exact cast_heq _ _

theorem entry_after (i : Fin m) (h : l < i) :
    HEq (r.entry W i) (eqToHom (congrArg W.obj (r.after i h).symm)) := by
  simp only [Slice.entry, dec_no (i.decLt l) (not_lt.mpr h.le),
    dec_no (instDecidableEqFin m i l) (ne_of_gt h)]
  exact HEq.trans (cast_heq _ _) (cast_heq _ _)

theorem entry_at :
    HEq (r.entry W l) (W.toFModuleData.prodMap r.datum) := by
  simp only [Slice.entry, dec_no (l.decLt l) (lt_irrefl l),
    dec_yes (instDecidableEqFin m l l) rfl]
  exact HEq.trans (cast_heq _ _) (cast_heq _ _)

end

theorem entry_prefix (W : FModule C P) (i : Fin n) :
    HEq (p.entry W i.castSucc) (p.prefix.entry W i) := by
  rcases lt_trichotomy i k with h | h | h
  · exact (entry_before p W _ (Fin.castSucc_lt_castSucc_iff.mpr h)).trans
      (entry_before p.prefix W i h).symm
  · subst i
    exact (entry_at p W).trans (entry_at p.prefix W).symm
  · exact (entry_after p W _ (Fin.castSucc_lt_castSucc_iff.mpr h)).trans
      (entry_after p.prefix W i h).symm

/-- Split the componentwise map after identifying the source word.
The prefix and last entries can have propositionally equal sources. -/
private theorem map_suffix {A B : Fin (n+1) → C} {D : Fin n → C} {L : C}
    (pref : (fun i : Fin n => A i.castSucc) = D) (last : A (Fin.last n) = L)
    (f : ∀ i, A i ⟶ B i) (g : ∀ i : Fin n, D i ⟶ B i.castSucc)
    (t : L ⟶ B (Fin.last n)) (h : ∀ i : Fin n, HEq (f i.castSucc) (g i))
    (u : HEq (f (Fin.last n)) t)
    (e : tensorFam (n+1) A = tensorFam n D ⊗ L) :
    eqToHom e.symm ≫ tensorFamMap (n+1) f =
      tensorFamMap n (X := D) (Y := fun i => B i.castSucc) g ⊗ t := by
  subst D L
  have hg : (fun i : Fin n => f i.castSucc) = g := funext fun i => eq_of_heq (h i)
  subst g
  have ht := eq_of_heq u
  subst t
  exact Category.id_comp _

/-- A product strictly before the last position acts on the prefix,
leaving only equality transport on the final factor. -/
theorem contract_suffix (W : FModule C P) {n : ℕ}
    {X : Fin (n+2) → FlowTriple P} {Y : Fin (n+1) → FlowTriple P}
    {k : Fin n} (p : Slice X Y k.castSucc) :
    ∃ q : Slice (fun j => X j.castSucc) (fun j => Y j.castSucc) k,
      ∃ e : X (Fin.last (n+1)) = Y (Fin.last n),
        p.contract W = q.contract W ⊗ eqToHom (congrArg W.obj e) := by
  have hk := Fin.castSucc_lt_last k
  refine ⟨p.prefix, (p.after _ hk).symm, ?_⟩
  let A := fun i => W.obj (X i)
  have pref : (fun i : Fin n => pairFam A k.castSucc i.castSucc) =
      pairFam (fun i => A i.castSucc) k := by
    funext i
    simp [pairFam, Fin.succ_castSucc]
  have last : pairFam A k.castSucc (Fin.last n) = A (Fin.last (n+1)) := by
    simp [pairFam, not_lt.mpr hk.le, ne_of_gt hk]
  have h := map_suffix (A := pairFam A k.castSucc) (B := fun i => W.obj (Y i))
    pref last (p.entry W) (p.prefix.entry W) _ (entry_prefix p W)
      (entry_after p W _ hk) (pairFam_castSucc n A k)
  unfold Slice.contract
  rw [tensorPair, Fin.lastCases_castSucc, Category.assoc, h,
    ← MonoidalCategory.tensor_comp, Category.id_comp]

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
