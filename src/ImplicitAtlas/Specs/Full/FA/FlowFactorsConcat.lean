import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder

/-! Pardon, §7.1, (7.1.1) and (7.1.3)–(7.1.6).
Join two choices at their common labelled endpoint. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors
namespace Join

variable {l r : ℕ} {X : Type*}

def paste (f : Fin (l+1) → X) (g : Fin (r+1) → X) (i : Fin (l+r+1)) : X :=
  if h : i.val ≤ l then f ⟨i.val, by omega⟩ else g ⟨i.val-l, by omega⟩

theorem pasteL (f : Fin (l+1) → X) (g : Fin (r+1) → X)
    (i : Fin (l+r+1)) (j : Fin (l+1)) (e : i.val = j.val) :
    paste f g i = f j := by
  unfold paste
  rw [dif_pos (show i.val ≤ l by omega)]
  exact congrArg f (Fin.ext e)

theorem pasteR (f : Fin (l+1) → X) (g : Fin (r+1) → X)
    (match_pt : f (Fin.last l) = g 0)
    (i : Fin (l+r+1)) (j : Fin (r+1)) (e : i.val = l + j.val) :
    paste f g i = g j := by
  unfold paste
  split
  · have hj : j = 0 := Fin.ext (by simp; omega)
    rw [hj, ← match_pt]
    exact congrArg f (Fin.ext (by simp; omega))
  · exact congrArg g (Fin.ext (by simp; omega))

theorem edge (i : Fin (l+r)) :
    (∃ j : Fin l, i.val = j.val) ∨ (∃ j : Fin r, i.val = l + j.val) := by
  by_cases h : i.val < l
  · exact .inl ⟨⟨i.val,h⟩,rfl⟩
  · exact .inr ⟨⟨i.val-l, by omega⟩, by simp; omega⟩

theorem ordered (f : Fin (l+1) → X) (g : Fin (r+1) → X)
    (match_pt : f (Fin.last l) = g 0) (R : X → X → Prop)
    (hf : ∀ x y, x < y → R (f x) (f y)) (hg : ∀ x y, x < y → R (g x) (g y))
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (x y : Fin (l+r+1)) (h : x < y) : R (paste f g x) (paste f g y) := by
  by_cases hy : y.val ≤ l
  · rw [pasteL f g x ⟨x.val,by omega⟩ rfl, pasteL f g y ⟨y.val,by omega⟩ rfl]
    exact hf _ _ h
  have ey : y.val = l + (y.val-l) := by omega
  rw [pasteR f g match_pt y ⟨y.val-l,by omega⟩ ey]
  by_cases hx : x.val < l
  · rw [pasteL f g x ⟨x.val,by omega⟩ rfl]
    apply trans (hf _ (Fin.last l) hx)
    rw [match_pt]
    exact hg _ _ (by simp [Fin.lt_def]; omega)
  · rw [pasteR f g match_pt x ⟨x.val-l,by omega⟩ (by simp; omega)]
    exact hg _ _ (by simp [Fin.lt_def]; omega)

def incl (r : ℕ) (x : Fin (l+1)) : Fin (l+r+1) := ⟨x.val, by omega⟩
def shift (l : ℕ) (x : Fin (r+1)) : Fin (l+r+1) := ⟨l+x.val, by omega⟩

variable {Z : SemiBase} {P : Generators Z}
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))

def chain := paste (fun i => (leftPos k).emb (a.j i)) (fun i => (rightPos k).emb (b.j i))
def cuts := paste (fun i => incl b.ell (a.a i)) (fun i => shift a.ell (b.a i))
def tags := paste (fun i => (⟨_, a.label i⟩ : P.total)) (fun i => (⟨_, b.label i⟩ : P.total))

local notation "J" => chain t k q hl hr a b
local notation "A" => cuts t k q hl hr a b
local notation "T" => tags t k q hl hr a b

theorem chain_match :
    (leftPos k).emb (a.j (Fin.last a.ell)) = (rightPos k).emb (b.j 0) := by
  rw [a.j_last, b.j_first]
  exact (leftPos_last_eq k).symm.trans (rightPos_first_eq k)

theorem cuts_match : incl b.ell (a.a (Fin.last a.m)) = shift a.ell (b.a 0) := by
  rw [a.a_last, b.a_first]
  exact Fin.ext rfl

theorem tags_match :
    (⟨_, a.label (Fin.last a.m)⟩ : P.total) = ⟨_, b.label 0⟩ :=
  (a.label_last.trans (t.left_q_total k q hl)).trans
    (b.label_first.trans (t.right_p_total k q hr)).symm

theorem chainL (i : Fin (a.ell+b.ell+1)) (j : Fin (a.ell+1)) (h : i.val = j.val) :
    J i = (leftPos k).emb (a.j j) := pasteL _ _ i j h

theorem chainR (i : Fin (a.ell+b.ell+1)) (j : Fin (b.ell+1)) (h : i.val = a.ell+j.val) :
    J i = (rightPos k).emb (b.j j) :=
  pasteR _ _ (chain_match t k q hl hr a b) i j h

theorem cutsL (i : Fin (a.m+b.m+1)) (j : Fin (a.m+1)) (h : i.val = j.val) :
    A i = incl b.ell (a.a j) := pasteL _ _ i j h

theorem cutsR (i : Fin (a.m+b.m+1)) (j : Fin (b.m+1)) (h : i.val = a.m+j.val) :
    A i = shift a.ell (b.a j) :=
  pasteR _ _ (cuts_match t k q hl hr a b) i j h

theorem tagsL (i : Fin (a.m+b.m+1)) (j : Fin (a.m+1)) (h : i.val = j.val) :
    T i = (⟨_, a.label j⟩ : P.total) := pasteL _ _ i j h

theorem tagsR (i : Fin (a.m+b.m+1)) (j : Fin (b.m+1)) (h : i.val = a.m+j.val) :
    T i = (⟨_, b.label j⟩ : P.total) :=
  pasteR _ _ (tags_match t k q hl hr a b) i j h

theorem chain_strict : StrictMono J := by
  unfold chain
  exact ordered _ _ (chain_match t k q hl hr a b) (· < ·)
    (fun _ _ h => (leftPos k).strict (a.j_mono h))
    (fun _ _ h => (rightPos k).strict (b.j_mono h)) lt_trans

theorem cuts_mono : Monotone A := by
  intro x y h
  rcases lt_or_eq_of_le h with h | rfl
  · unfold cuts
    exact ordered _ _ (cuts_match t k q hl hr a b) (· ≤ ·)
      (fun _ _ e => show incl b.ell _ ≤ incl b.ell _ from a.a_mono e.le)
      (fun _ _ e => Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp (b.a_mono e.le)) _))
      le_trans x y h
  · exact le_rfl

theorem vertex_restrict {n : ℕ} (σ : Z.cell n) (f : FactorPos n) (j : Fin (f.m+1)) :
    Z.vertexAt (f.face σ) j = Z.vertexAt σ (f.emb j) :=
  Z.face_comp σ f.emb f.strict (fun _ => j) (strictMono_fin_one _)

theorem tags_base (i : Fin (a.m+b.m+1)) :
    (T i).1 = Z.vertexAt t.σ (J (A i)) := by
  by_cases e : i.val ≤ a.m
  · let j : Fin (a.m+1) := ⟨i.val,by omega⟩
    rw [tagsL t k q hl hr a b i j rfl, cutsL t k q hl hr a b i j rfl,
        chainL t k q hl hr a b _ (a.a j) rfl]
    exact vertex_restrict t.σ (leftPos k) (a.j (a.a j))
  · let j : Fin (b.m+1) := ⟨i.val-a.m,by omega⟩
    have h : i.val = a.m+j.val := by dsimp [j]; omega
    rw [tagsR t k q hl hr a b i j h, cutsR t k q hl hr a b i j h,
        chainR t k q hl hr a b _ (b.a j) rfl]
    exact vertex_restrict t.σ (rightPos k) (b.j (b.a j))

def lab (i : Fin (a.m+b.m+1)) : P.gen (Z.vertexAt t.σ (J (A i))) :=
  cast (congrArg P.gen (tags_base t k q hl hr a b i)) (T i).2

local notation "L" => lab t k q hl hr a b

theorem lab_total (i : Fin (a.m+b.m+1)) :
    (⟨_, L i⟩ : P.total) = T i :=
  total_cast (tags_base t k q hl hr a b i) _

theorem ok (i : Fin (a.m+b.m)) :
    A i.castSucc < A i.succ ∨ P.action _ (L i.castSucc) < P.action _ (L i.succ) := by
  rw [show P.action _ (L i.castSucc) = P.action _ (T i.castSucc).2 from
        total_action (lab_total t k q hl hr a b i.castSucc),
      show P.action _ (L i.succ) = P.action _ (T i.succ).2 from
        total_action (lab_total t k q hl hr a b i.succ)]
  rcases edge i with ⟨j,h⟩ | ⟨j,h⟩
  · have e : i.succ.val = j.succ.val := by simp [h]
    rw [cutsL t k q hl hr a b _ j.castSucc h, cutsL t k q hl hr a b _ j.succ e,
        tagsL t k q hl hr a b _ j.castSucc h, tagsL t k q hl hr a b _ j.succ e]
    exact a.admissible j
  · have e : i.succ.val = a.m+j.succ.val := by simp [h, Nat.add_assoc]
    rw [cutsR t k q hl hr a b _ j.castSucc h, cutsR t k q hl hr a b _ j.succ e,
        tagsR t k q hl hr a b _ j.castSucc h, tagsR t k q hl hr a b _ j.succ e]
    rcases b.admissible j with h' | h'
    · exact Or.inl (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp h') _))
    · exact Or.inr h'

end Join

open Join

variable {Z : SemiBase} {P : Generators Z}
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))

/-- Concatenation at a shared generator for the product operation (7.1.1). -/
def concat : FlowFactors t where
  m := a.m + b.m
  ell := a.ell + b.ell
  j := chain t k q hl hr a b
  j_mono := chain_strict t k q hl hr a b
  j_first := by
    rw [chainL t k q hl hr a b _ 0 rfl, a.j_first]
    exact (leftPos_first_eq k).symm
  j_last := by
    rw [chainR t k q hl hr a b _ (Fin.last _) rfl, b.j_last]
    exact (rightPos_last_eq k).symm
  a := cuts t k q hl hr a b
  a_mono := cuts_mono t k q hl hr a b
  a_first := by
    rw [cutsL t k q hl hr a b _ 0 rfl, a.a_first]
    rfl
  a_last := by
    rw [cutsR t k q hl hr a b _ (Fin.last _) rfl, b.a_last]
    rfl
  label := lab t k q hl hr a b
  label_first := (lab_total t k q hl hr a b 0).trans
    ((tagsL t k q hl hr a b 0 0 rfl).trans (a.label_first.trans (t.left_p_total k q hl)))
  label_last := (lab_total t k q hl hr a b (Fin.last _)).trans
    ((tagsR t k q hl hr a b (Fin.last _) (Fin.last _) rfl).trans
      (b.label_last.trans (t.right_q_total k q hr)))
  admissible := ok t k q hl hr a b

local notation "C" => concat t k q hl hr a b

theorem concat_size : (C).m = a.m + b.m ∧ (C).ell = a.ell + b.ell := ⟨rfl, rfl⟩

private theorem face_ext {n l r : ℕ} (σ : Z.cell n)
    (f : Fin (l+1) → Fin (n+1)) (g : Fin (r+1) → Fin (n+1))
    (hf : StrictMono f) (hg : StrictMono g) (e : l = r)
    (h : ∀ (x : Fin (l+1)) (y : Fin (r+1)), x.val = y.val → f x = g y) :
    (⟨l, Z.face σ f hf⟩ : Σ n, Z.cell n) = ⟨r, Z.face σ g hg⟩ := by
  subst r
  have eq : f = g := funext fun x => h x x rfl
  subst g
  rfl

/-- A shifted window on the chain determines the same factor as on the smaller face. -/
private theorem window {s : FlowTriple P} (c : FlowFactors t) (u : FlowFactors s)
    (i : Fin c.m) (j : Fin u.m)
    (g : Fin (s.n+1) → Fin (t.n+1)) (hg : StrictMono g) (hs : s.σ = Z.face t.σ g hg)
    (d : ℕ) (hj : ∀ (x : Fin (c.ell+1)) (y : Fin (u.ell+1)), x.val = d + y.val → c.j x = g (u.j y))
    (h₀ : (c.a i.castSucc).val = d + (u.a j.castSucc).val)
    (h₁ : (c.a i.succ).val = d + (u.a j.succ).val)
    (hp : (⟨_, c.label i.castSucc⟩ : P.total) = ⟨_, u.label j.castSucc⟩)
    (hq : (⟨_, c.label i.succ⟩ : P.total) = ⟨_, u.label j.succ⟩) :
    c.factor i = u.factor j := by
  refine FlowTriple.ext_total ?_
    ((c.factor_p_total i).trans (hp.trans (u.factor_p_total j).symm))
    ((c.factor_q_total i).trans (hq.trans (u.factor_q_total j).symm))
  change (⟨(c.pos i).m, (c.pos i).face t.σ⟩ : Σ n, Z.cell n) =
    ⟨(u.pos j).m, (u.pos j).face s.σ⟩
  unfold FactorPos.face
  rw [hs, Z.face_comp]
  apply face_ext
  · change (c.a i.succ).val - (c.a i.castSucc).val =
      (u.a j.succ).val - (u.a j.castSucc).val
    omega
  · intro x y he
    apply hj
    change (c.a i.castSucc).val + x.val = d + ((u.a j.castSucc).val + y.val)
    omega

theorem concat_factor_left (i : Fin (C).m) (j : Fin a.m) (h : i.val = j.val) :
    (C).factor i = a.factor j := by
  have e : i.succ.val = j.succ.val := by simp [h]
  refine window t (C) a i j (leftPos k).emb (leftPos k).strict rfl 0 ?_ ?_ ?_ ?_ ?_
  · intro x y he
    exact chainL t k q hl hr a b x y (by simpa using he)
  · simpa only [Nat.zero_add] using congrArg Fin.val (cutsL t k q hl hr a b i.castSucc j.castSucc h)
  · simpa only [Nat.zero_add] using congrArg Fin.val (cutsL t k q hl hr a b i.succ j.succ e)
  · exact (lab_total t k q hl hr a b i.castSucc).trans
      (tagsL t k q hl hr a b i.castSucc j.castSucc h)
  · exact (lab_total t k q hl hr a b i.succ).trans (tagsL t k q hl hr a b i.succ j.succ e)

theorem concat_factor_right (i : Fin (C).m) (j : Fin b.m) (h : i.val = a.m + j.val) :
    (C).factor i = b.factor j := by
  have e : i.succ.val = a.m + j.succ.val := by simp [h, Nat.add_assoc]
  refine window t (C) b i j (rightPos k).emb (rightPos k).strict rfl a.ell ?_ ?_ ?_ ?_ ?_
  · exact chainR t k q hl hr a b
  · exact congrArg Fin.val (cutsR t k q hl hr a b i.castSucc j.castSucc h)
  · exact congrArg Fin.val (cutsR t k q hl hr a b i.succ j.succ e)
  · exact (lab_total t k q hl hr a b i.castSucc).trans
      (tagsR t k q hl hr a b i.castSucc j.castSucc h)
  · exact (lab_total t k q hl hr a b i.succ).trans (tagsR t k q hl hr a b i.succ j.succ e)

/-- Every factor of the product witness is an original factor, with its index retained. -/
theorem concat_factor (i : Fin (C).m) :
    (∃ j : Fin a.m, i.val = j.val ∧ (C).factor i = a.factor j) ∨
    (∃ j : Fin b.m, i.val = a.m + j.val ∧ (C).factor i = b.factor j) := by
  rcases edge (l := a.m) (r := b.m) i with ⟨j,h⟩ | ⟨j,h⟩
  · exact Or.inl ⟨j, h, concat_factor_left t k q hl hr a b i j h⟩
  · exact Or.inr ⟨j, h, concat_factor_right t k q hl hr a b i j h⟩

end ImplicitAtlas.Full.FA.FlowFactors
end
