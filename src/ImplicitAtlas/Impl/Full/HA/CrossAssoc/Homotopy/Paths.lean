import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Model.Basic
noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA
namespace ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

abbrev LeftPaths (p q r : ℕ) := LatticePath p q × LatticePath (p+q) r
abbrev RightPaths (p q r : ℕ) := LatticePath q r × LatticePath p (q+r)

def leftVertex {p q r : ℕ} (l : LeftPaths p q r) (k : Fin (p+q+r+1)) :
    Fin (p+1) × (Fin (q+1) × Fin (r+1)) :=
  let v := l.2.pos k
  let u := l.1.pos v.1
  (u.1, u.2, v.2)

def rightVertex {p q r : ℕ} (s : RightPaths p q r) (k : Fin (p+q+r+1)) :
    Fin (p+1) × (Fin (q+1) × Fin (r+1)) :=
  let v := s.2.pos (Fin.cast (by omega) k)
  let u := s.1.pos v.2
  (v.1, u.1, u.2)

theorem path_fst_mono {a b : ℕ} (v : LatticePath a b) :
    Monotone (fun k => (v.pos k).1) := by
  rw [Fin.monotone_iff_le_succ]
  intro k
  rcases v.step k with h | h <;> exact Fin.le_def.mpr (by omega)

theorem path_snd_mono {a b : ℕ} (v : LatticePath a b) :
    Monotone (fun k => (v.pos k).2) := by
  rw [Fin.monotone_iff_le_succ]
  intro k
  rcases v.step k with h | h <;> exact Fin.le_def.mpr (by omega)

theorem path_pos_sum {a b : ℕ} (v : LatticePath a b) (i : Fin (a+b+1)) :
    (v.pos i).1.val + (v.pos i).2.val = i.val := by
  induction i using Fin.induction with
  | zero => rw [v.start]; rfl
  | succ k ih =>
    change (v.pos k.castSucc).1.val + (v.pos k.castSucc).2.val = k.val at ih
    change (v.pos k.succ).1.val + (v.pos k.succ).2.val = k.val + 1
    rcases v.step k with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega

private theorem pathExt {a b : ℕ} {u v : LatticePath a b}
    (h : ∀ k, u.pos k = v.pos k) : u = v := by
  cases u
  cases v
  congr
  exact funext h

private def mkPairPath (a b : ℕ)
    (f : Fin (a+b+1) → Fin (a+1)) (g : Fin (a+b+1) → Fin (b+1))
    (hf : Monotone f) (hg : Monotone g)
    (hs : ∀ k, (f k).val + (g k).val = k.val) : LatticePath a b where
  pos k := (f k, g k)
  start := by
    have h := hs 0
    apply Prod.ext <;> apply Fin.ext <;> simp only [Prod.fst, Prod.snd, Fin.val_zero] at * <;> omega
  stop := by
    have h := hs (Fin.last (a+b))
    have ha := (f (Fin.last (a+b))).isLt
    have hb := (g (Fin.last (a+b))).isLt
    apply Prod.ext <;> apply Fin.ext <;> simp only [Prod.fst, Prod.snd, Fin.val_last] at * <;> omega
  step k := by
    have h1 := Fin.le_def.mp (hf (show k.castSucc ≤ k.succ from (Fin.castSucc_lt_succ k).le))
    have h2 := Fin.le_def.mp (hg (show k.castSucc ≤ k.succ from (Fin.castSucc_lt_succ k).le))
    have h3 := hs k.castSucc
    have h4 := hs k.succ
    change (f k.castSucc).val + (g k.castSucc).val = k.val at h3
    change (f k.succ).val + (g k.succ).val = k.val + 1 at h4
    simp only [Prod.fst, Prod.snd]
    omega

private theorem hits {N : ℕ} (f : Fin (N+1) → ℕ) (h0 : f 0 = 0)
    (hstep : ∀ k : Fin N, f k.succ ≤ f k.castSucc + 1)
    (i : Fin (N+1)) (t : ℕ) (ht : t ≤ f i) :
    ∃ k : Fin (N+1), f k = t := by
  induction i using Fin.induction with
  | zero => exact ⟨0, by omega⟩
  | succ k ih =>
    by_cases h : t ≤ f k.castSucc
    · exact ih h
    · exact ⟨k.succ, by have hs := hstep k; omega⟩

private theorem equal_pair_of_total {N a b : ℕ}
    (f : Fin (N+1) → Fin (a+1)) (g : Fin (N+1) → Fin (b+1))
    (hf : Monotone f) (hg : Monotone g) {i j : Fin (N+1)}
    (h : (f i).val + (g i).val = (f j).val + (g j).val) :
    f i = f j ∧ g i = g j := by
  rcases le_total i j with hij | hij
  · have h1 := Fin.le_def.mp (hf hij)
    have h2 := Fin.le_def.mp (hg hij)
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · have h1 := Fin.le_def.mp (hf hij)
    have h2 := Fin.le_def.mp (hg hij)
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private def compress {N a b : ℕ} (f : Fin (N+1) → Fin (a+1))
    (g : Fin (N+1) → Fin (b+1)) (hf : Monotone f) (hg : Monotone g)
    (sur : ∀ m : Fin (a+b+1), ∃ k : Fin (N+1), (f k).val + (g k).val = m.val) :
    LatticePath a b := by
  let k := fun m => Classical.choose (sur m)
  have hk : ∀ m, (f (k m)).val + (g (k m)).val = m.val :=
    fun m => Classical.choose_spec (sur m)
  have hmf : Monotone (fun m => f (k m)) := by
    intro i j hij
    rcases le_total (k i) (k j) with h | h
    · exact hf h
    · have h1 := Fin.le_def.mp (hf h)
      have h2 := Fin.le_def.mp (hg h)
      have h3 := hk i
      have h4 := hk j
      have h5 := Fin.le_def.mp hij
      change f (k i) ≤ f (k j)
      exact Fin.le_def.mpr (by omega)
  have hmg : Monotone (fun m => g (k m)) := by
    intro i j hij
    rcases le_total (k i) (k j) with h | h
    · exact hg h
    · have h1 := Fin.le_def.mp (hf h)
      have h2 := Fin.le_def.mp (hg h)
      have h3 := hk i
      have h4 := hk j
      have h5 := Fin.le_def.mp hij
      change g (k i) ≤ g (k j)
      exact Fin.le_def.mpr (by omega)
  exact mkPairPath a b (fun m => f (k m)) (fun m => g (k m)) hmf hmg hk

private theorem compress_eval {N a b : ℕ} (f : Fin (N+1) → Fin (a+1))
    (g : Fin (N+1) → Fin (b+1)) (hf : Monotone f) (hg : Monotone g)
    (sur : ∀ m : Fin (a+b+1), ∃ k : Fin (N+1), (f k).val + (g k).val = m.val)
    (i : Fin (N+1)) (m : Fin (a+b+1)) (h : (f i).val + (g i).val = m.val) :
    (compress f g hf hg sur).pos m = (f i, g i) := by
  let k := Classical.choose (sur m)
  have hk : (f k).val + (g k).val = m.val := Classical.choose_spec (sur m)
  have he := equal_pair_of_total f g hf hg (i := k) (j := i) (hk.trans h.symm)
  change (f k, g k) = (f i, g i)
  exact Prod.ext he.1 he.2


theorem path_fst_hits {a b : ℕ} (v : LatticePath a b) (m : Fin (a+1)) :
    ∃ k, (v.pos k).1 = m := by
  obtain ⟨k,hk⟩ := hits (fun k => (v.pos k).1.val)
    (by change (v.pos 0).1.val = 0; rw [v.start]; rfl)
    (fun k => by change (v.pos k.succ).1.val ≤ (v.pos k.castSucc).1.val + 1; rcases v.step k with ⟨h,_⟩ | ⟨h,_⟩ <;> omega)
    (Fin.last (a+b)) m.val (by change m.val ≤ (v.pos (Fin.last (a+b))).1.val; rw [v.stop]; exact Nat.le_of_lt_succ m.isLt)
  exact ⟨k,Fin.ext hk⟩

theorem path_snd_hits {a b : ℕ} (v : LatticePath a b) (m : Fin (b+1)) :
    ∃ k, (v.pos k).2 = m := by
  obtain ⟨k,hk⟩ := hits (fun k => (v.pos k).2.val)
    (by change (v.pos 0).2.val = 0; rw [v.start]; rfl)
    (fun k => by change (v.pos k.succ).2.val ≤ (v.pos k.castSucc).2.val + 1; rcases v.step k with ⟨_,h⟩ | ⟨_,h⟩ <;> omega)
    (Fin.last (a+b)) m.val (by change m.val ≤ (v.pos (Fin.last (a+b))).2.val; rw [v.stop]; exact Nat.le_of_lt_succ m.isLt)
  exact ⟨k,Fin.ext hk⟩

private theorem pairSur {N a b c : ℕ} (hn : N = a+b+c)
    (f : Fin (N+1) → Fin (a+1)) (g : Fin (N+1) → Fin (b+1))
    (h : Fin (N+1) → Fin (c+1)) (hh : Monotone h)
    (hs : ∀ k, (f k).val + (g k).val + (h k).val = k.val) :
    ∀ m : Fin (a+b+1), ∃ k, (f k).val + (g k).val = m.val := by
  intro m
  refine hits (fun k => (f k).val + (g k).val) ?_ ?_ (Fin.last N) m.val ?_
  · have he := hs 0
    change (f 0).val + (g 0).val + (h 0).val = 0 at he
    change (f 0).val + (g 0).val = 0
    omega
  · intro k
    have h1 := hs k.castSucc
    have h2 := hs k.succ
    have h3 := Fin.le_def.mp (hh (Fin.castSucc_lt_succ k).le)
    change (f k.castSucc).val + (g k.castSucc).val + (h k.castSucc).val = k.val at h1
    change (f k.succ).val + (g k.succ).val + (h k.succ).val = k.val+1 at h2
    change (f k.succ).val + (g k.succ).val ≤ (f k.castSucc).val + (g k.castSucc).val + 1
    omega
  · have hs' := hs (Fin.last N)
    have hb := (h (Fin.last N)).isLt
    have hm := m.isLt
    change (f (Fin.last N)).val + (g (Fin.last N)).val + (h (Fin.last N)).val = N at hs'
    change m.val ≤ (f (Fin.last N)).val + (g (Fin.last N)).val
    omega

private def sumCoord {ι : Type} {a b : ℕ}
    (f : ι → Fin (a+1)) (g : ι → Fin (b+1)) (k : ι) : Fin (a+b+1) :=
  ⟨(f k).val + (g k).val, by have h1 := (f k).isLt; have h2 := (g k).isLt; omega⟩

private theorem sumCoord_mono {ι : Type} [Preorder ι] {a b : ℕ}
    (f : ι → Fin (a+1)) (g : ι → Fin (b+1)) (hf : Monotone f) (hg : Monotone g) :
    Monotone (sumCoord f g) := by
  intro i j hij
  have h1 := Fin.le_def.mp (hf hij)
  have h2 := Fin.le_def.mp (hg hij)
  apply Fin.le_def.mpr
  change (f i).val + (g i).val ≤ (f j).val + (g j).val
  omega

private def GoodTrip (p q r : ℕ) :=
  { v : Fin (p+q+r+1) → Fin (p+1) × (Fin (q+1) × Fin (r+1)) //
    Monotone (fun k => (v k).1) ∧
    Monotone (fun k => (v k).2.1) ∧
    Monotone (fun k => (v k).2.2) ∧
    ∀ k, (v k).1.val + (v k).2.1.val + (v k).2.2.val = k.val }

private def flattenLeft {p q r : ℕ} (l : LeftPaths p q r) : GoodTrip p q r := by
  refine ⟨leftVertex l, ?_, ?_, ?_, ?_⟩
  · exact (path_fst_mono l.1).comp (path_fst_mono l.2)
  · exact (path_snd_mono l.1).comp (path_fst_mono l.2)
  · exact path_snd_mono l.2
  · intro k
    have h1 := path_pos_sum l.1 (l.2.pos k).1
    have h2 := path_pos_sum l.2 k
    change (l.1.pos (l.2.pos k).1).1.val + (l.1.pos (l.2.pos k).1).2.val + (l.2.pos k).2.val = k.val
    omega

private def toRightIndex {p q r : ℕ} (k : Fin (p+q+r+1)) : Fin (p+(q+r)+1) :=
  Fin.cast (by omega) k

private def toLeftIndex {p q r : ℕ} (k : Fin (p+(q+r)+1)) : Fin (p+q+r+1) :=
  Fin.cast (by omega) k

private theorem toRight_mono (p q r : ℕ) :
    Monotone (@toRightIndex p q r) := by
  intro _ _ h
  exact h

private theorem toLeft_mono (p q r : ℕ) :
    Monotone (@toLeftIndex p q r) := by
  intro _ _ h
  exact h

private def flattenRight {p q r : ℕ} (s : RightPaths p q r) : GoodTrip p q r := by
  refine ⟨rightVertex s, ?_, ?_, ?_, ?_⟩
  · exact (path_fst_mono s.2).comp (toRight_mono p q r)
  · exact (path_fst_mono s.1).comp ((path_snd_mono s.2).comp (toRight_mono p q r))
  · exact (path_snd_mono s.1).comp ((path_snd_mono s.2).comp (toRight_mono p q r))
  · intro k
    let j := toRightIndex k
    have h1 := path_pos_sum s.1 (s.2.pos j).2
    have h2 := path_pos_sum s.2 j
    change (s.2.pos j).1.val + (s.1.pos (s.2.pos j).2).1.val + (s.1.pos (s.2.pos j).2).2.val = k.val
    change (s.2.pos j).1.val + (s.2.pos j).2.val = k.val at h2
    omega

private theorem flattenLeft_surj (p q r : ℕ) :
    Function.Surjective (@flattenLeft p q r) := by
  intro v
  let f := fun k => (v.val k).1
  let g := fun k => (v.val k).2.1
  let h := fun k => (v.val k).2.2
  obtain ⟨hf,hg,hh,hs⟩ := v.property
  let sur := pairSur rfl f g h hh hs
  let i := compress f g hf hg sur
  let o := mkPairPath (p+q) r (sumCoord f g) h (sumCoord_mono f g hf hg) hh (by
    intro k
    exact hs k)
  refine ⟨(i,o), Subtype.ext (funext fun k => ?_)⟩
  change ((i.pos (o.pos k).1).1, (i.pos (o.pos k).1).2, (o.pos k).2) = v.val k
  have he := compress_eval f g hf hg sur k (sumCoord f g k) rfl
  change ((i.pos (sumCoord f g k)).1, (i.pos (sumCoord f g k)).2, h k) = v.val k
  rw [show i.pos (sumCoord f g k) = (f k,g k) from he]

private theorem flattenRight_surj (p q r : ℕ) :
    Function.Surjective (@flattenRight p q r) := by
  intro v
  let f := fun k => (v.val k).1
  let g := fun k => (v.val k).2.1
  let h := fun k => (v.val k).2.2
  obtain ⟨hf,hg,hh,hs⟩ := v.property
  have hs' : ∀ k, (g k).val + (h k).val + (f k).val = k.val := by
    intro k
    have hk : (f k).val + (g k).val + (h k).val = k.val := hs k
    omega
  let sur := pairSur (N := p+q+r) (a := q) (b := r) (c := p) (by omega) g h f hf hs'
  let i := compress g h hg hh sur
  let o := mkPairPath p (q+r) (f ∘ toLeftIndex) ((sumCoord g h) ∘ toLeftIndex)
    (hf.comp (toLeft_mono p q r)) ((sumCoord_mono g h hg hh).comp (toLeft_mono p q r)) (by
      intro k
      have hk : (f (toLeftIndex k)).val + (g (toLeftIndex k)).val + (h (toLeftIndex k)).val = k.val :=
        hs (toLeftIndex k)
      change (f (toLeftIndex k)).val + ((g (toLeftIndex k)).val + (h (toLeftIndex k)).val) = k.val
      omega)
  refine ⟨(i,o), Subtype.ext (funext fun k => ?_)⟩
  change ((o.pos (toRightIndex k)).1, (i.pos (o.pos (toRightIndex k)).2).1,
    (i.pos (o.pos (toRightIndex k)).2).2) = v.val k
  have he : toLeftIndex (toRightIndex k) = k := Fin.ext rfl
  change (f (toLeftIndex (toRightIndex k)), (i.pos (sumCoord g h (toLeftIndex (toRightIndex k)))).1,
    (i.pos (sumCoord g h (toLeftIndex (toRightIndex k)))).2) = v.val k
  rw [he]
  have hc := compress_eval g h hg hh sur k (sumCoord g h k) rfl
  rw [show i.pos (sumCoord g h k) = (g k,h k) from hc]

private theorem flattenLeft_inj (p q r : ℕ) : Function.Injective (@flattenLeft p q r) := by
  intro l s hs
  have hv : ∀ k, leftVertex l k = leftVertex s k := fun k =>
    congrArg (fun v : GoodTrip p q r => v.val k) hs
  have ho : l.2 = s.2 := by
    apply pathExt
    intro k
    have hh := hv k
    have h1 := congrArg (fun v : Fin (p+1) × (Fin (q+1) × Fin (r+1)) => v.1.val + v.2.1.val) hh
    change (l.1.pos (l.2.pos k).1).1.val + (l.1.pos (l.2.pos k).1).2.val =
      (s.1.pos (s.2.pos k).1).1.val + (s.1.pos (s.2.pos k).1).2.val at h1
    rw [path_pos_sum, path_pos_sum] at h1
    exact Prod.ext (Fin.ext h1) (congrArg (fun v => v.2.2) hh)
  have hi : l.1 = s.1 := by
    apply pathExt
    intro m
    obtain ⟨k,hk⟩ := path_fst_hits l.2 m
    have hh := hv k
    have hc := congrArg (fun v : Fin (p+1) × (Fin (q+1) × Fin (r+1)) => (v.1,v.2.1)) hh
    change ((l.1.pos (l.2.pos k).1).1, (l.1.pos (l.2.pos k).1).2) =
      ((s.1.pos (s.2.pos k).1).1, (s.1.pos (s.2.pos k).1).2) at hc
    rw [← ho,hk] at hc
    exact hc
  exact Prod.ext hi ho

private theorem flattenRight_inj (p q r : ℕ) : Function.Injective (@flattenRight p q r) := by
  intro l s hs
  have hv : ∀ k, rightVertex l k = rightVertex s k := fun k =>
    congrArg (fun v : GoodTrip p q r => v.val k) hs
  have hv' : ∀ k : Fin (p+(q+r)+1),
      ((l.2.pos k).1, (l.1.pos (l.2.pos k).2).1, (l.1.pos (l.2.pos k).2).2) =
      ((s.2.pos k).1, (s.1.pos (s.2.pos k).2).1, (s.1.pos (s.2.pos k).2).2) := by
    intro k
    have he : toRightIndex (toLeftIndex k) = k := Fin.ext rfl
    have hh := hv (toLeftIndex k)
    change ((l.2.pos (toRightIndex (toLeftIndex k))).1,
      (l.1.pos (l.2.pos (toRightIndex (toLeftIndex k))).2).1,
      (l.1.pos (l.2.pos (toRightIndex (toLeftIndex k))).2).2) =
      ((s.2.pos (toRightIndex (toLeftIndex k))).1,
      (s.1.pos (s.2.pos (toRightIndex (toLeftIndex k))).2).1,
      (s.1.pos (s.2.pos (toRightIndex (toLeftIndex k))).2).2) at hh
    rwa [he] at hh
  have ho : l.2 = s.2 := by
    apply pathExt
    intro k
    have hh := hv' k
    have h1 := congrArg (fun v : Fin (p+1) × (Fin (q+1) × Fin (r+1)) => v.2.1.val + v.2.2.val) hh
    change (l.1.pos (l.2.pos k).2).1.val + (l.1.pos (l.2.pos k).2).2.val =
      (s.1.pos (s.2.pos k).2).1.val + (s.1.pos (s.2.pos k).2).2.val at h1
    rw [path_pos_sum, path_pos_sum] at h1
    exact Prod.ext (congrArg (fun v : Fin (p+1) × (Fin (q+1) × Fin (r+1)) => v.1) hh) (Fin.ext h1)
  have hi : l.1 = s.1 := by
    apply pathExt
    intro m
    obtain ⟨k,hk⟩ := path_snd_hits l.2 m
    have hc := congrArg Prod.snd (hv' k)
    change ((l.1.pos (l.2.pos k).2).1, (l.1.pos (l.2.pos k).2).2) =
      ((s.1.pos (s.2.pos k).2).1, (s.1.pos (s.2.pos k).2).2) at hc
    rw [← ho,hk] at hc
    exact hc
  exact Prod.ext hi ho

theorem pathEquiv_exists :
    ∀ p q r : ℕ, ∃ e : LeftPaths p q r ≃ RightPaths p q r,
      ∀ l k, leftVertex l k = rightVertex (e l) k := by
  intro p q r
  let le := Equiv.ofBijective (@flattenLeft p q r)
    ⟨flattenLeft_inj p q r,flattenLeft_surj p q r⟩
  let re := Equiv.ofBijective (@flattenRight p q r)
    ⟨flattenRight_inj p q r,flattenRight_surj p q r⟩
  refine ⟨le.trans re.symm, ?_⟩
  intro l k
  have he := re.apply_symm_apply (le l)
  change flattenRight (re.symm (le l)) = flattenLeft l at he
  exact (congrArg (fun v : GoodTrip p q r => v.val k) he).symm

end ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy
