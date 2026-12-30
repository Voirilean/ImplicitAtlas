import ImplicitAtlas.Specs.Full.FA.BoundaryLifting

/-!
# Semisimplicial sections of maps with the boundary lifting property (Pardon Prop. 7.5.5)

A map `π : T• → Z•` with `boundaryLifting π` has a semisimplicial section `s : Z• → T•`.  The
section is built dimension by dimension: the faces of `σ` have already been lifted compatibly, so
they form the boundary data of a lift of `σ`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CountingDiagram

universe u v

variable {T : SemiBase.{u}} {Z : SemiBase.{v}} (π : SemiMap T Z)

/-- A section of `π` on the simplices of dimension `< N`, compatible with all faces. -/
structure SectionBelow (N : ℕ) where
  /-- the lift of a simplex of dimension `< N` -/
  s : ∀ m, m < N → Z.cell m → T.cell m
  /-- it lies over the given simplex -/
  app_s : ∀ (m) (h : m < N) (σ : Z.cell m), π.app m (s m h σ) = σ
  /-- it commutes with faces -/
  face_s : ∀ {m k : ℕ} (hm : m < N) (hk : k < N) (σ : Z.cell k) (f : Fin (m + 1) → Fin (k + 1))
    (hf : StrictMono f), T.face (s k hk σ) f hf = s m hm (Z.face σ f hf)

namespace SectionBelow

variable {π} {N : ℕ} (S : SectionBelow π N)

/-- The lifts of the proper faces of a simplex of dimension `N`. -/
def boundary {m : ℕ} (e : m = N) (σ : Z.cell m) : LiftBoundary π σ where
  part k h f hf := S.s k (by omega) (Z.face σ f hf)
  part_app k h f hf := S.app_s _ _ _
  part_face h hk hmk f hf g hg := by
    rw [S.face_s (by omega) (by omega)]
    exact congrArg (S.s _ _) (Z.face_comp σ f hf g hg)

/-- A chosen lift of a simplex of dimension `N`. -/
def top (hπ : boundaryLifting π) {m : ℕ} (e : m = N) (σ : Z.cell m) : T.cell m :=
  Classical.choose (hπ m σ (S.boundary e σ))

theorem top_app (hπ : boundaryLifting π) {m : ℕ} (e : m = N) (σ : Z.cell m) :
    π.app m (S.top hπ e σ) = σ :=
  (Classical.choose_spec (hπ m σ (S.boundary e σ))).1

theorem top_face (hπ : boundaryLifting π) {m : ℕ} (e : m = N) (σ : Z.cell m) (k : ℕ)
    (h : k + 1 ≤ m) (f : Fin (k + 1) → Fin (m + 1)) (hf : StrictMono f) :
    T.face (S.top hπ e σ) f hf = S.s k (by omega) (Z.face σ f hf) :=
  (Classical.choose_spec (hπ m σ (S.boundary e σ))).2 k h f hf

/-- Extension of a partial section by one dimension. -/
def extend (hπ : boundaryLifting π) : SectionBelow π (N + 1) where
  s m h σ := if h' : m < N then S.s m h' σ else S.top hπ (show m = N by omega) σ
  app_s m h σ := by
    dsimp only
    split
    · exact S.app_s _ _ _
    · exact S.top_app hπ _ σ
  face_s {m k} hm hk σ f hf := by
    have hmk : m ≤ k := strictMono_fin_le hf
    dsimp only
    by_cases h' : k < N
    · rw [dif_pos h', dif_pos (lt_of_le_of_lt hmk h')]
      exact S.face_s _ _ σ f hf
    · rw [dif_neg h']
      by_cases hm' : m < N
      · rw [dif_pos hm']
        exact S.top_face hπ _ σ m (by omega) f hf
      · rw [dif_neg hm']
        have e : m = k := by omega
        subst e
        have hid : f = id := by
          funext i
          exact le_antisymm (hf.le_id i) (hf.id_le i)
        subst hid
        rw [T.face_id, Z.face_id]

theorem extend_s_of_lt (hπ : boundaryLifting π) {m : ℕ} (h' : m < N) (h : m < N + 1)
    (σ : Z.cell m) : (S.extend hπ).s m h σ = S.s m h' σ :=
  dif_pos h'

end SectionBelow

variable (hπ : boundaryLifting π)

/-- The partial sections obtained by repeated extension. -/
def sectionBelow : ∀ N, SectionBelow π N
  | 0 =>
    { s := fun m h => absurd h (Nat.not_lt_zero m)
      app_s := fun m h => absurd h (Nat.not_lt_zero m)
      face_s := fun hm => absurd hm (Nat.not_lt_zero _) }
  | N + 1 => (sectionBelow N).extend hπ

theorem sectionBelow_s {m N : ℕ} (h : m < N) (σ : Z.cell m) :
    (sectionBelow π hπ N).s m h σ =
      (sectionBelow π hπ (m + 1)).s m (Nat.lt_succ_self m) σ := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h' : m < N
    · rw [← ih h']
      exact (sectionBelow π hπ N).extend_s_of_lt hπ h' h σ
    · have e : N = m := by omega
      subst e
      rfl

include hπ in
/-- A map of semisimplicial sets with the boundary lifting property has a semisimplicial
section. -/
theorem exists_semiSection :
    ∃ s : SemiMap Z T, ∀ (n : ℕ) (σ : Z.cell n), π.app n (s.app n σ) = σ := by
  refine ⟨{ app := fun n σ => (sectionBelow π hπ (n + 1)).s n (Nat.lt_succ_self n) σ
            comm := ?_ }, ?_⟩
  · intro n m σ f hf
    have hnm : n ≤ m := strictMono_fin_le hf
    show (sectionBelow π hπ (n + 1)).s n _ (Z.face σ f hf) =
      T.face ((sectionBelow π hπ (m + 1)).s m _ σ) f hf
    rw [(sectionBelow π hπ (m + 1)).face_s (Nat.lt_succ_of_le hnm),
      sectionBelow_s π hπ (Nat.lt_succ_of_le hnm)]
  · intro n σ
    exact (sectionBelow π hπ (n + 1)).app_s n (Nat.lt_succ_self n) σ

end ImplicitAtlas.Full.FA.CountingDiagram
end
