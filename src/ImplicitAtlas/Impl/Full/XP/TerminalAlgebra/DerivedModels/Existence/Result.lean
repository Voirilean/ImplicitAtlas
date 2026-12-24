import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Bounded.Result

/-!
Pardon, arXiv:1309.2370v6, Lemma A.9.12, after Spaltenstein: every complex of `R`-modules has a
K-projective model.

The model is the cell (semi-free) resolution.  Starting from `0`, each step attaches one free
cell of degree `i` for every pair `(z, y)` with `z` a cycle of degree `i + 1` of the previous
stage, `y ∈ Cⁱ` and `d y = f z`; the cell has boundary `z` and value `y`.  The direct sum of all
cells maps quasi-isomorphically to `C`: cycles of `C` are values of cells of the first step, and a
cycle of a stage whose value is a boundary bounds a cell of the next one.  A null homotopy of any
map into an acyclic complex is built cell by cell.
-/

noncomputable section

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Existence

variable {R : Type} [CommRing R] (C : Cochains R)

/-- A stage of the cell construction together with its map to `C`. -/
structure Stage where
  X : ℤ → Type
  [group : ∀ i, AddCommGroup (X i)]
  [module : ∀ i, Module R (X i)]
  d : ∀ i, X i →ₗ[R] X (i + 1)
  dd : ∀ i x, d (i + 1) (d i x) = 0
  f : ∀ i, X i →ₗ[R] C.X i
  comm : ∀ i x, C.d i (i + 1) (f i x) = f (i + 1) (d i x)

attribute [instance] Stage.group Stage.module

variable {C}

/-- Attaching data of a cell of degree `i`. -/
def Stage.Cell (S : Stage C) (i : ℤ) : Type :=
  {p : S.X (i + 1) × C.X i // S.d (i + 1) p.1 = 0 ∧ C.d i (i + 1) p.2 = S.f (i + 1) p.1}

def Stage.boundary (S : Stage C) (i : ℤ) : (S.Cell i →₀ R) →ₗ[R] S.X (i + 1) :=
  Finsupp.linearCombination R (fun k : S.Cell i => k.1.1)

def Stage.value (S : Stage C) (i : ℤ) : (S.Cell i →₀ R) →ₗ[R] C.X i :=
  Finsupp.linearCombination R (fun k : S.Cell i => k.1.2)

theorem Stage.boundary_single (S : Stage C) (i : ℤ) (k : S.Cell i) :
    S.boundary i (Finsupp.single k 1) = k.1.1 := by
  simp [Stage.boundary]

theorem Stage.value_single (S : Stage C) (i : ℤ) (k : S.Cell i) :
    S.value i (Finsupp.single k 1) = k.1.2 := by
  simp [Stage.value]

theorem Stage.d_boundary (S : Stage C) (i : ℤ) (c : S.Cell i →₀ R) :
    S.d (i + 1) (S.boundary i c) = 0 := by
  have h : S.d (i + 1) ∘ₗ S.boundary i = 0 := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    show S.d (i + 1) (S.boundary i (Finsupp.single k 1)) = 0
    rw [S.boundary_single]
    exact k.2.1
  exact LinearMap.congr_fun h c

theorem Stage.d_value (S : Stage C) (i : ℤ) (c : S.Cell i →₀ R) :
    C.d i (i + 1) (S.value i c) = S.f (i + 1) (S.boundary i c) := by
  have h : (C.d i (i + 1)).hom ∘ₗ S.value i = S.f (i + 1) ∘ₗ S.boundary i := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    show C.d i (i + 1) (S.value i (Finsupp.single k 1)) =
      S.f (i + 1) (S.boundary i (Finsupp.single k 1))
    rw [S.boundary_single, S.value_single]
    exact k.2.2
  exact LinearMap.congr_fun h c

/-- Attach all cells. -/
def Stage.next (S : Stage C) : Stage C where
  X i := S.X i × (S.Cell i →₀ R)
  group i := inferInstanceAs (AddCommGroup (S.X i × (S.Cell i →₀ R)))
  module i := inferInstanceAs (Module R (S.X i × (S.Cell i →₀ R)))
  d i := (S.d i ∘ₗ LinearMap.fst R (S.X i) (S.Cell i →₀ R) +
    S.boundary i ∘ₗ LinearMap.snd R (S.X i) (S.Cell i →₀ R)).prod 0
  dd i x := by
    refine Prod.ext ?_ rfl
    show S.d (i + 1) (S.d i x.1 + S.boundary i x.2) + S.boundary (i + 1) 0 = 0
    rw [map_add, S.dd, S.d_boundary, map_zero, add_zero, add_zero]
  f i := S.f i ∘ₗ LinearMap.fst R (S.X i) (S.Cell i →₀ R) +
    S.value i ∘ₗ LinearMap.snd R (S.X i) (S.Cell i →₀ R)
  comm i x := by
    show C.d i (i + 1) (S.f i x.1 + S.value i x.2) =
      S.f (i + 1) (S.d i x.1 + S.boundary i x.2) + S.value (i + 1) 0
    rw [map_add, S.comm, S.d_value, map_add, map_zero, add_zero]

variable (C)

def Stage.initial : Stage C where
  X _ := PUnit
  group _ := inferInstance
  module _ := inferInstance
  d _ := 0
  dd _ _ := rfl
  f _ := 0
  comm _ _ := by simp

def stages : ℕ → Stage C
  | 0 => Stage.initial C
  | n + 1 => (stages n).next

/-- All cells of degree `i`. -/
abbrev Total (i : ℤ) : Type := Π₀ n : ℕ, ((stages C n).Cell i →₀ R)

/-- The cells of one step inside the direct sum of all cells. -/
def inc (n : ℕ) (i : ℤ) : ((stages C n).Cell i →₀ R) →ₗ[R] Total C i where
  toFun c := DFinsupp.single n c
  map_add' _ _ := DFinsupp.single_add ..
  map_smul' _ _ := DFinsupp.single_smul ..

/-- A stage inside the direct sum of all cells. -/
def emb : ∀ (n : ℕ) (i : ℤ), (stages C n).X i →ₗ[R] Total C i
  | 0, _ => 0
  | n + 1, i =>
    show ((stages C n).X i × ((stages C n).Cell i →₀ R)) →ₗ[R] Total C i from
      (emb n i).coprod (inc C n i)

theorem emb_succ (n : ℕ) (i : ℤ) (x : (stages C n).X i) (c : (stages C n).Cell i →₀ R) :
    emb C (n + 1) i (x, c) = emb C n i x + DFinsupp.single n c := rfl

def dTotal (i : ℤ) : Total C i →ₗ[R] Total C (i + 1) :=
  DFinsupp.lsum ℕ (fun n => emb C n (i + 1) ∘ₗ (stages C n).boundary i)

def fTotal (i : ℤ) : Total C i →ₗ[R] C.X i :=
  DFinsupp.lsum ℕ (fun n => (stages C n).value i)

theorem dTotal_single (n : ℕ) (i : ℤ) (c : (stages C n).Cell i →₀ R) :
    dTotal C i (DFinsupp.single n c) = emb C n (i + 1) ((stages C n).boundary i c) := by
  simp [dTotal]

theorem fTotal_single (n : ℕ) (i : ℤ) (c : (stages C n).Cell i →₀ R) :
    fTotal C i (DFinsupp.single n c) = (stages C n).value i c := by
  simp [fTotal]

theorem dTotal_emb (n : ℕ) : ∀ (i : ℤ) (x : (stages C n).X i),
    dTotal C i (emb C n i x) = emb C n (i + 1) ((stages C n).d i x) := by
  induction n with
  | zero =>
    intro i x
    show dTotal C i 0 = 0
    exact map_zero _
  | succ n ih =>
    intro i x
    obtain ⟨y, c⟩ := x
    rw [emb_succ, map_add, ih, dTotal_single]
    show _ = emb C (n + 1) (i + 1) ((stages C n).d i y + (stages C n).boundary i c, 0)
    rw [emb_succ, map_add, DFinsupp.single_zero, add_zero]

theorem fTotal_emb (n : ℕ) : ∀ (i : ℤ) (x : (stages C n).X i),
    fTotal C i (emb C n i x) = (stages C n).f i x := by
  induction n with
  | zero =>
    intro i x
    show fTotal C i 0 = 0
    exact map_zero _
  | succ n ih =>
    intro i x
    obtain ⟨y, c⟩ := x
    rw [emb_succ, map_add, ih, fTotal_single]
    rfl

theorem dTotal_dTotal (i : ℤ) (x : Total C i) : dTotal C (i + 1) (dTotal C i x) = 0 := by
  have h : dTotal C (i + 1) ∘ₗ dTotal C i = 0 := by
    apply DFinsupp.lhom_ext'
    intro n
    apply LinearMap.ext
    intro c
    show dTotal C (i + 1) (dTotal C i (DFinsupp.single n c)) = 0
    rw [dTotal_single, dTotal_emb, Stage.d_boundary, map_zero]
  exact LinearMap.congr_fun h x

theorem d_fTotal (i : ℤ) (x : Total C i) :
    C.d i (i + 1) (fTotal C i x) = fTotal C (i + 1) (dTotal C i x) := by
  have h : (C.d i (i + 1)).hom ∘ₗ fTotal C i = fTotal C (i + 1) ∘ₗ dTotal C i := by
    apply DFinsupp.lhom_ext'
    intro n
    apply LinearMap.ext
    intro c
    show C.d i (i + 1) (fTotal C i (DFinsupp.single n c)) =
      fTotal C (i + 1) (dTotal C i (DFinsupp.single n c))
    rw [fTotal_single, dTotal_single, fTotal_emb]
    exact Stage.d_value _ i c
  exact LinearMap.congr_fun h x

/-- The cell resolution. -/
def resolution : Cochains R :=
  CochainComplex.of (fun i => ModuleCat.of R (Total C i)) (fun i => ModuleCat.ofHom (dTotal C i))
    (fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact dTotal_dTotal C i x)

theorem resolution_d (i : ℤ) :
    (resolution C).d i (i + 1) = ModuleCat.ofHom (dTotal C i) := by
  simp only [resolution, CochainComplex.of_d]

def augmentation : resolution C ⟶ C where
  f i := ModuleCat.ofHom (fTotal C i)
  comm' a b hab := by
    obtain rfl : a + 1 = b := hab
    rw [resolution_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact d_fTotal C a x

theorem emb_mono (i : ℤ) (n m : ℕ) (h : n ≤ m) (x : (stages C n).X i) :
    ∃ y : (stages C m).X i, emb C m i y = emb C n i x := by
  induction h with
  | refl => exact ⟨x, rfl⟩
  | step _ ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨(y, 0), ?_⟩
    rw [emb_succ, DFinsupp.single_zero, add_zero]
    exact hy

theorem exists_emb (i : ℤ) (z : Total C i) : ∃ (n : ℕ) (x : (stages C n).X i), emb C n i x = z := by
  refine DFinsupp.induction
    (p := fun z => ∃ (n : ℕ) (x : (stages C n).X i), emb C n i x = z) z
    ⟨0, 0, map_zero _⟩ (fun n c z _ _ ih => ?_)
  obtain ⟨m, x, hx⟩ := ih
  have hc : emb C (n + 1) i (0, c) = DFinsupp.single n c := by
    rw [emb_succ, map_zero, zero_add]
  obtain ⟨y, hy⟩ := emb_mono C i (n + 1) (max (n + 1) m) (le_max_left _ _) (0, c)
  obtain ⟨y', hy'⟩ := emb_mono C i m (max (n + 1) m) (le_max_right _ _) x
  exact ⟨max (n + 1) m, y + y', by rw [map_add, hy, hy', hc, hx]⟩

theorem emb_apply (n : ℕ) (i : ℤ) : ∀ (x : (stages C n).X i) (m : ℕ), n ≤ m →
    emb C n i x m = 0 := by
  induction n with
  | zero =>
    intro x m _
    rfl
  | succ n ih =>
    intro x m hm
    obtain ⟨y, c⟩ := x
    rw [emb_succ, DFinsupp.add_apply, ih y m (by omega),
      DFinsupp.single_eq_of_ne (by omega : n ≠ m), add_zero]

theorem emb_eq_zero (n : ℕ) (i : ℤ) : ∀ x : (stages C n).X i, emb C n i x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x _
    exact Subsingleton.elim (α := PUnit) _ _
  | succ n ih =>
    intro x h
    obtain ⟨y, c⟩ := x
    rw [emb_succ] at h
    have hc : c = 0 := by
      have h1 := congrArg (fun z : Total C i => z n) h
      simp only [DFinsupp.add_apply, emb_apply C n i y n le_rfl, zero_add,
        DFinsupp.single_eq_same, DFinsupp.zero_apply] at h1
      exact h1
    rw [hc, DFinsupp.single_zero, add_zero] at h
    exact Prod.ext (ih y h) hc

theorem augmentation_quasi : HA.isQuasiIso (augmentation C) := by
  refine (HA.quasi_iff_cycle_criteria _).2 ⟨?_, ?_⟩
  · intro n a ha hb
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by ring⟩
    rw [add_sub_cancel_right] at hb ⊢
    obtain ⟨b, hb⟩ := hb
    obtain ⟨N, y, hy⟩ := exists_emb C (m + 1) a
    have ha' : dTotal C (m + 1) a = 0 := by
      rw [resolution_d] at ha
      exact ha
    have hdy : (stages C N).d (m + 1) y = 0 := by
      apply emb_eq_zero C N (m + 1 + 1)
      rw [← dTotal_emb, hy, ha']
    have hfy : C.d m (m + 1) b = (stages C N).f (m + 1) y := by
      rw [← fTotal_emb, hy]
      exact hb
    let k : (stages C N).Cell m := ⟨(y, b), hdy, hfy⟩
    refine ⟨(DFinsupp.single N (Finsupp.single k 1) : Total C m), ?_⟩
    rw [resolution_d]
    show dTotal C m (DFinsupp.single N (Finsupp.single k 1)) = a
    rw [dTotal_single, Stage.boundary_single]
    exact hy
  · intro n b hb
    have hb' : C.d n (n + 1) b = (stages C 0).f (n + 1) 0 := by
      rw [map_zero]
      exact hb
    let k : (stages C 0).Cell n := ⟨(0, b), map_zero _, hb'⟩
    refine ⟨(DFinsupp.single 0 (Finsupp.single k 1) : Total C n), ?_, 0, ?_⟩
    · rw [resolution_d]
      show dTotal C n (DFinsupp.single 0 (Finsupp.single k 1)) = 0
      rw [dTotal_single]
      rfl
    · show fTotal C n (DFinsupp.single 0 (Finsupp.single k 1)) + C.d (n - 1) n 0 = b
      rw [fTotal_single, Stage.value_single, map_zero, add_zero]

/-! ### K-projectivity -/

open Classical in
/-- A chosen preimage, or zero. -/
def preimageOr {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (t : N) : M :=
  if h : ∃ w, φ w = t then h.choose else 0

theorem preimageOr_spec {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (t : N) (h : ∃ w, φ w = t) : φ (preimageOr φ t) = t := by
  unfold preimageOr
  rw [dif_pos h]
  exact h.choose_spec

variable (D : Cochains R) (g : resolution C ⟶ D)

def gTotal (i : ℤ) : Total C i →ₗ[R] D.X i := (g.f i).hom

theorem d_gTotal (i : ℤ) (x : Total C i) :
    D.d i (i + 1) (gTotal C D g i x) = gTotal C D g (i + 1) (dTotal C i x) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (g.comm i (i + 1))) x
  rw [resolution_d] at h
  exact h

/-- The homotopy on the cells attached to a stage, given the homotopy on that stage. -/
def cellHom (n : ℕ) (H : ∀ a b : ℤ, (stages C n).X a →ₗ[R] D.X b) (a b : ℤ) :
    ((stages C n).Cell a →₀ R) →ₗ[R] D.X b :=
  Finsupp.linearCombination R (fun k : (stages C n).Cell a =>
    preimageOr (D.d b a).hom
      (gTotal C D g a (DFinsupp.single n (Finsupp.single k 1)) - H (a + 1) a k.1.1))

def stageHom : ∀ (n : ℕ) (a b : ℤ), (stages C n).X a →ₗ[R] D.X b
  | 0, _, _ => 0
  | n + 1, a, b =>
    show ((stages C n).X a × ((stages C n).Cell a →₀ R)) →ₗ[R] D.X b from
      (stageHom n a b).coprod (cellHom C D g n (stageHom n) a b)

theorem stageHom_succ (n : ℕ) (a b : ℤ) (x : (stages C n).X a) (c : (stages C n).Cell a →₀ R) :
    stageHom C D g (n + 1) a b (x, c) =
      stageHom C D g n a b x + cellHom C D g n (stageHom C D g n) a b c := rfl

theorem stageHom_identity (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i)) (n : ℕ) :
    ∀ (a : ℤ) (x : (stages C n).X a), gTotal C D g a (emb C n a x) =
      D.d (a - 1) a (stageHom C D g n a (a - 1) x) +
        stageHom C D g n (a + 1) a ((stages C n).d a x) := by
  have pre : ∀ (a : ℤ) (t : D.X a), D.d a (a + 1) t = 0 → ∃ w : D.X (a - 1), D.d (a - 1) a w = t := by
    intro a t ht
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, a = m + 1 := ⟨a - 1, by ring⟩
    rw [add_sub_cancel_right]
    exact Bounded.exists_preimage_of_acyclic hD m t ht
  induction n with
  | zero =>
    intro a x
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [hx]
    simp only [map_zero, add_zero]
  | succ n ih =>
    intro a x
    obtain ⟨y, c⟩ := x
    show gTotal C D g a (emb C (n + 1) a (y, c)) =
      D.d (a - 1) a (stageHom C D g (n + 1) a (a - 1) (y, c)) +
        stageHom C D g (n + 1) (a + 1) a
          ((stages C n).d a y + (stages C n).boundary a c, 0)
    rw [emb_succ, stageHom_succ, stageHom_succ, map_add, map_add, map_zero, add_zero, map_add,
      ih a y]
    have key : gTotal C D g a ∘ₗ inc C n a =
        (D.d (a - 1) a).hom ∘ₗ cellHom C D g n (stageHom C D g n) a (a - 1) +
          stageHom C D g n (a + 1) a ∘ₗ (stages C n).boundary a := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      have hz : (stages C n).d (a + 1) k.1.1 = 0 := k.2.1
      have htr : ∀ e : ℤ, e = a → D.d e (a + 1) (stageHom C D g n (a + 1) e k.1.1) =
          D.d a (a + 1) (stageHom C D g n (a + 1) a k.1.1) := by
        rintro e rfl
        rfl
      have h1 : D.d a (a + 1) (gTotal C D g a (DFinsupp.single n (Finsupp.single k 1))) =
          D.d a (a + 1) (stageHom C D g n (a + 1) a k.1.1) := by
        rw [d_gTotal, dTotal_single, Stage.boundary_single, ih (a + 1) k.1.1, hz, map_zero,
          add_zero]
        exact htr (a + 1 - 1) (by ring)
      have h2 := preimageOr_spec (D.d (a - 1) a).hom
        (gTotal C D g a (DFinsupp.single n (Finsupp.single k 1)) -
          stageHom C D g n (a + 1) a k.1.1)
        (pre a _ (by rw [map_sub, h1, sub_self]))
      show gTotal C D g a (DFinsupp.single n (Finsupp.single k 1)) =
        D.d (a - 1) a (cellHom C D g n (stageHom C D g n) a (a - 1) (Finsupp.single k 1)) +
          stageHom C D g n (a + 1) a ((stages C n).boundary a (Finsupp.single k 1))
      have h3 : cellHom C D g n (stageHom C D g n) a (a - 1) (Finsupp.single k 1) =
          preimageOr (D.d (a - 1) a).hom
            (gTotal C D g a (DFinsupp.single n (Finsupp.single k 1)) -
              stageHom C D g n (a + 1) a k.1.1) := by
        simp [cellHom]
      rw [h3, Stage.boundary_single]
      change _ = (D.d (a - 1) a).hom (preimageOr (D.d (a - 1) a).hom _) + _
      rw [h2, sub_add_cancel]
    have hk : gTotal C D g a (DFinsupp.single n c) =
        D.d (a - 1) a (cellHom C D g n (stageHom C D g n) a (a - 1) c) +
          stageHom C D g n (a + 1) a ((stages C n).boundary a c) := LinearMap.congr_fun key c
    rw [hk]
    abel

theorem resolution_kProjective : isKProjective (resolution C) := by
  intro D hD g
  let h : ∀ a b : ℤ, Total C a →ₗ[R] D.X b := fun a b =>
    DFinsupp.lsum ℕ (fun n => cellHom C D g n (stageHom C D g n) a b)
  have h_emb : ∀ (n : ℕ) (a b : ℤ) (x : (stages C n).X a),
      h a b (emb C n a x) = stageHom C D g n a b x := by
    intro n
    induction n with
    | zero =>
      intro a b x
      show h a b 0 = 0
      exact map_zero _
    | succ n ih =>
      intro a b x
      obtain ⟨y, c⟩ := x
      rw [emb_succ, stageHom_succ, map_add, ih]
      simp [h]
  refine ⟨fun a b => h a b, fun a x => ?_⟩
  obtain ⟨n, y, hy⟩ := exists_emb C a x
  subst hy
  rw [resolution_d]
  show gTotal C D g a (emb C n a y) =
    D.d (a - 1) a (h a (a - 1) (emb C n a y)) + h (a + 1) a (dTotal C a (emb C n a y))
  rw [dTotal_emb, h_emb, h_emb]
  exact stageHom_identity C D g hD n a y

/-- Every complex of modules has a K-projective model (Spaltenstein). -/
theorem modelExists_main (R : Type) [CommRing R] : ModelExistsStatement R :=
  fun C => ⟨{ source := resolution C
              kProjective := resolution_kProjective C
              toComplex := augmentation C
              quasi := augmentation_quasi C }⟩

end ImplicitAtlas.Full.DR.Existence
