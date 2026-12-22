import ImplicitAtlas.Specs.Full.FA.FModuleModels
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata
import ImplicitAtlas.Specs.Full.FA.FlowAtlas

/-!
FA06-A1 · Pardon, "Implicit atlases and integral virtual fundamental classes"
(arXiv:1309.2370), §7.5, Remark 7.5.2 (p. 63): the free F-module `R[S_W]`.

"There is a natural bijection between systems of chains `λ ∈ W•` and maps of F-modules
`R[S_W] → W•`, where `R[S_W](σ,p,q)` is the free `R`-module on `S_W(σ,p,q)` with differential
`ds := ∑_{codim(s' ≼ s)=1} s'` (with appropriate signs) and equipped with the obvious product/face
maps coming from the F-module structure on `S_W`."

Contents.
* `incidence deg s' s`: the signs.  `s'` arises from `s` either by cutting a factor at a new
  breakpoint (`SplitAt`, sign `(-1)^{k+gr(p)}` of (7.5.1)) or by dropping an interior vertex of a
  factor from the chain (`FaceAt`, one extra minus sign), each multiplied by the Koszul sign
  `(-1)^{∑ deg}` of the factors standing before the factor acted on.
* `Cell W deg t n`: the elements `s ∈ S_W(t)` of cochain degree `deg t + codim s = n`.
* `dfree`: the differential `s ↦ ∑ incidence • s'`.  The coefficient is nonzero only on the
  `s' ≤ s` of relative codimension one (`step_of_incidence_ne_zero`), where it is `±1`
  (`isUnit_incidence_of_step`).
* `FreeResolutionModule R W deg`: an F-module in supercomplexes with basis `S_W`, this
  differential, and products/faces given on the basis by those of the F-module poset `S_W`
  (`FModule.strataModule`).  Finiteness of `S_W`, homogeneity and parity of `deg` are explicit.
* `chainOfFModuleHom`: the system of chains of a map `R[S_W] → W•`, with the formulas for
  its differential and for its values on products and faces.

Cochain convention: the complexes raise degree, so `λ_t ∈ W(t)^{deg t}`; `deg = -vdim` is
homogeneous and parity compatible (`cochainDegree_homogeneous`, `cochainDegree_parity`).

Statements left to proof cards: `DSquaredZero`, `FreeResolutionModuleExists`, `Rem752Determined`.
The equation `dλ = μ` of (7.5.1) is stated by the parent card (`ChainSystem.lean`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
namespace FreeResolution

open CategoryTheory MonoidalCategory

variable {Z : SemiBase} {P : Generators Z}

/-! ### Degrees -/

/-- Homogeneity of the degrees `deg t` of the chains `λ_t` with respect to (7.1.1) and (7.1.2):
both `λ_left · λ_right` and a face `λ_omit` live in degree `deg t + 1`, the degree of `dλ_t`. -/
structure Homogeneous (P : Generators Z) (deg : FlowTriple P → ℤ) : Prop where
  prod : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    deg (t.left k q hl) + deg (t.right k q hr) = deg t + 1
  face : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    deg (t.omit k h0 hn) = deg t + 1

/-- Parity of (7.5.1) (Def. 7.5.1): `deg t ≡ gr q - gr p + dim σ - 1` modulo `2`. -/
def ParityCompatible (P : Generators Z) (deg : FlowTriple P → ℤ) : Prop :=
  ∀ t : FlowTriple P, deg t ≡ t.vdim [ZMOD 2]

/-- The cochain degree of `λ_t`: minus the virtual dimension. -/
def cochainDegree (t : FlowTriple P) : ℤ := -t.vdim

theorem total_grade {a b : P.total} (h : a = b) : P.grade a.1 a.2 = P.grade b.1 b.2 := by
  subst h; rfl

theorem cochainDegree_homogeneous : Homogeneous P (cochainDegree (P := P)) where
  prod t k q hl hr := by
    have h1 := total_grade (t.left_p_total k q hl)
    have h2 := total_grade (t.left_q_total k q hl)
    have h3 := total_grade (t.right_p_total k q hr)
    have h4 := total_grade (t.right_q_total k q hr)
    dsimp only at h1 h2 h3 h4
    unfold cochainDegree FlowTriple.vdim
    rw [h1, h2, h3, h4, t.left_n, t.right_n]
    have := k.isLt
    push_cast [Nat.cast_sub (show k.val ≤ t.n by omega)]
    ring
  face t k h0 hn := by
    have h1 := total_grade (t.omit_p_total k h0 hn)
    have h2 := total_grade (t.omit_q_total k h0 hn)
    dsimp only at h1 h2
    unfold cochainDegree FlowTriple.vdim
    rw [h1, h2, t.omit_n]
    push_cast [Nat.cast_sub (show 1 ≤ t.n by omega)]
    ring

theorem cochainDegree_parity : ParityCompatible P (cochainDegree (P := P)) := fun t =>
  Int.modEq_iff_dvd.mpr ⟨t.vdim, by unfold cochainDegree; ring⟩

/-! ### Codimension under products and faces -/

theorem one_le_m {t : FlowTriple P} (u : FlowFactors t) : 1 ≤ u.m := by
  by_contra h
  have e : (0 : Fin (u.m + 1)) = Fin.last u.m := Fin.ext (by simp; omega)
  have ha : (0 : Fin (u.ell + 1)) = Fin.last u.ell := by
    rw [← u.a_first, ← u.a_last, ← e]
  have hn : (0 : Fin (t.n + 1)) = Fin.last t.n := by rw [← u.j_first, ← u.j_last, ← ha]
  have hn0 : t.n = 0 := by simpa using (congrArg Fin.val hn).symm
  rcases t.allowed with h' | h'
  · omega
  · have hl : (⟨_, u.label 0⟩ : P.total) = ⟨_, u.label (Fin.last u.m)⟩ :=
      congrArg (fun i => (⟨_, u.label i⟩ : P.total)) e
    have hpq := total_action (u.label_first.symm.trans (hl.trans u.label_last))
    exact absurd h' (by rw [hpq]; exact lt_irrefl _)

theorem ell_le_n {t : FlowTriple P} (u : FlowFactors t) : u.ell ≤ t.n := by
  have := Fintype.card_le_of_injective u.j u.j_mono.injective
  simpa using this

theorem codim_concat (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    (FlowFactors.concat t k q hl hr a b).codim = a.codim + b.codim + 1 := by
  have ha : a.ell ≤ k.val := ell_le_n a
  have hb : b.ell ≤ t.n - k.val := ell_le_n b
  have ha' := one_le_m a
  have hb' := one_le_m b
  have hk := k.isLt
  show (a.m + b.m - 1) + (t.n - (a.ell + b.ell)) =
    ((a.m - 1) + (k.val - a.ell)) + ((b.m - 1) + ((t.n - k.val) - b.ell)) + 1
  omega

theorem codim_insertVertex (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (a : FlowFactors (t.omit k h0 hn)) :
    (FlowFactors.insertVertex t k h0 hn a).codim = a.codim + 1 := by
  have ha : a.ell ≤ t.n - 1 := ell_le_n a
  show (a.m - 1) + (t.n - a.ell) = ((a.m - 1) + ((t.n - 1) - a.ell)) + 1
  omega

/-! ### The two kinds of codimension-one predecessors and their signs -/

variable {t : FlowTriple P}

/-- `s'` is obtained from `s` by cutting one factor of `s` at a new breakpoint, which is the
breakpoint number `b` of `s'`: same vertex chain, and the other breakpoints (with their
generators) are those of `s`. -/
structure SplitAt (s' s : FlowFactors t) (b : Fin (s'.m + 1)) : Prop where
  m_eq : s'.m = s.m + 1
  interior : 0 < b.val ∧ b.val < s'.m
  chain : Finset.univ.image s'.j = Finset.univ.image s.j
  kept : ∀ (i : Fin (s'.m + 1)) (k : Fin (s.m + 1)),
    (if k.val < b.val then k.val else k.val + 1) = i.val →
      s'.j (s'.a i) = s.j (s.a k) ∧ (⟨_, s'.label i⟩ : P.total) = ⟨_, s.label k⟩

/-- `s'` is obtained from `s` by dropping the vertex number `v` (not a breakpoint) from the
chain of `s`: same breakpoints and generators. -/
structure FaceAt (s' s : FlowFactors t) (v : Fin (s.ell + 1)) : Prop where
  m_eq : s'.m = s.m
  ell_eq : s'.ell + 1 = s.ell
  interior : 0 < v.val ∧ v.val < s.ell
  chain : Finset.univ.image s'.j = (Finset.univ.image s.j).erase (s.j v)
  cuts : ∀ (i : Fin (s'.m + 1)) (k : Fin (s.m + 1)), i.val = k.val →
    s'.j (s'.a i) = s.j (s.a k)
  labels : ∀ (i : Fin (s'.m + 1)) (k : Fin (s.m + 1)), i.val = k.val →
    (⟨_, s'.label i⟩ : P.total) = ⟨_, s.label k⟩

/-- Koszul sign of the factors of `s` standing before the factor number `i`. -/
def koszulSign (deg : FlowTriple P → ℤ) (s : FlowFactors t) (i : Fin s.m) : ℤ :=
  ((Int.negOnePow (∑ l ∈ Finset.Iio i, deg (s.factor l)) : ℤˣ) : ℤ)

/-- Sign of the cut of `s` producing `s'`, at breakpoint `b` of `s'`: the factor cut is number
`b - 1`, the new vertex has position `k` inside it, and the sign is the Koszul sign times
`(-1)^{k + gr(p_i)}` of (7.5.1). -/
def splitSign (deg : FlowTriple P → ℤ) (s s' : FlowFactors t) (b : Fin (s'.m + 1)) : ℤ :=
  ∑ i : Fin s.m, if i.val + 1 = b.val then
    koszulSign deg s i *
      flowSign ((s'.a b).val - (s.a i.castSucc).val) (P.grade _ (s.label i.castSucc))
  else 0

/-- Sign of the face dropping the chain vertex `v` of `s`, inside the factor `i` with
`a_i < v < a_{i+1}`: minus the sign of a cut at the same position (the second sum of (7.5.1)). -/
def faceSign (deg : FlowTriple P → ℤ) (s : FlowFactors t) (v : Fin (s.ell + 1)) : ℤ :=
  ∑ i : Fin s.m, if (s.a i.castSucc).val < v.val ∧ v.val < (s.a i.succ).val then
    -(koszulSign deg s i *
      flowSign (v.val - (s.a i.castSucc).val) (P.grade _ (s.label i.castSucc)))
  else 0

open Classical in
/-- The coefficient of `s'` in `ds`. -/
def incidence (deg : FlowTriple P → ℤ) (s' s : FlowFactors t) : ℤ :=
  (∑ b : Fin (s'.m + 1), if SplitAt s' s b then splitSign deg s s' b else 0) +
    ∑ v : Fin (s.ell + 1), if FaceAt s' s v then faceSign deg s v else 0

/-! ### `incidence` is supported exactly on the codimension-one predecessors -/

theorem strictMono_eq_of_image_eq {n m : ℕ} {f g : Fin n → Fin m} (hf : StrictMono f)
    (hg : StrictMono g) (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hc : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf.injective]; simp
  have e1 := Finset.orderEmbOfFin_unique hc (f := f)
    (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)) hf
  have e2 := Finset.orderEmbOfFin_unique hc (f := g)
    (fun x => h.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ x)) hg
  exact e1.trans e2.symm

theorem SplitAt.coarsens {s' s : FlowFactors t} {b : Fin (s'.m + 1)} (h : SplitAt s' s b) :
    ∃ c : FlowFactors.Coarsens s' s, c.IsProd := by
  have hm := h.m_eq
  have hell : s'.ell = s.ell := by
    have h1 := congrArg Finset.card h.chain
    rw [Finset.card_image_of_injective _ s'.j_mono.injective,
      Finset.card_image_of_injective _ s.j_mono.injective] at h1
    simpa using h1
  have hj : s'.j = s.j ∘ Fin.cast (congrArg (· + 1) hell) := by
    refine strictMono_eq_of_image_eq s'.j_mono
      (s.j_mono.comp fun x y hxy => hxy) (h.chain.trans ?_)
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.cast (congrArg (· + 1) hell).symm, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
  have hidx : ∀ k : Fin (s.m + 1), (if k.val < b.val then k.val else k.val + 1) < s'.m + 1 := by
    intro k
    have := k.isLt
    split_ifs <;> omega
  refine ⟨⟨fun k => ⟨_, hidx k⟩, ?_, ?_, ?_, Fin.cast (congrArg (· + 1) hell),
    fun x y hxy => hxy, fun x => (congrFun hj x).symm, ?_, ?_⟩, hm.symm, hell.symm⟩
  · intro x y hxy
    have := Fin.lt_def.1 hxy
    rw [Fin.lt_def]
    dsimp only
    split_ifs <;> omega
  · apply Fin.ext
    simp [h.interior.1]
  · apply Fin.ext
    have := h.interior.2
    simp only [Fin.val_last]
    rw [if_neg (by omega)]
    omega
  · intro k
    apply s.j_mono.injective
    refine Eq.trans (h.kept ⟨_, hidx k⟩ k rfl).1.symm ?_
    exact congrFun hj _
  · intro k
    exact (h.kept ⟨_, hidx k⟩ k rfl).2.symm

theorem FaceAt.coarsens {s' s : FlowFactors t} {v : Fin (s.ell + 1)} (h : FaceAt s' s v) :
    ∃ c : FlowFactors.Coarsens s' s, c.IsFace := by
  have hm := h.m_eq
  have he := h.ell_eq
  let ιj : Fin (s'.ell + 1) → Fin (s.ell + 1) := fun x => v.succAbove (x.cast he)
  have hι : StrictMono ιj := fun x y hxy => Fin.strictMono_succAbove v hxy
  have hj : s'.j = s.j ∘ ιj := by
    refine strictMono_eq_of_image_eq s'.j_mono (s.j_mono.comp hι) (h.chain.trans ?_)
    ext z
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨hz, x, rfl⟩
      have hx : x ≠ v := fun e => hz (by rw [e])
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hx
      exact ⟨y.cast he.symm, by simp [ιj, hy]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun e => Fin.succAbove_ne v _ (s.j_mono.injective e), _, rfl⟩
  refine ⟨⟨Fin.cast (congrArg (· + 1) hm.symm), fun x y hxy => hxy, rfl, ?_, ιj, hι,
    fun x => (congrFun hj x).symm, ?_, ?_⟩, hm.symm, he.symm⟩
  · apply Fin.ext
    simp [hm]
  · intro k
    apply s.j_mono.injective
    refine Eq.trans (h.cuts (k.cast (congrArg (· + 1) hm.symm)) k rfl).symm ?_
    exact congrFun hj _
  · intro k
    exact (h.labels (k.cast (congrArg (· + 1) hm.symm)) k rfl).symm

/-- A nonzero coefficient of `ds` sits on an element `s'` below `s` of relative codimension one. -/
theorem step_of_incidence_ne_zero (deg : FlowTriple P → ℤ) (s' s : FlowFactors t)
    (h : incidence deg s' s ≠ 0) : s' ≤ s ∧ s'.codim = s.codim + 1 := by
  classical
  have key : ∃ c : FlowFactors.Coarsens s' s, c.IsProd ∨ c.IsFace := by
    by_contra hc
    apply h
    unfold incidence
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro v _
      rw [if_neg]
      intro hv
      obtain ⟨c, hc'⟩ := hv.coarsens
      exact hc ⟨c, Or.inr hc'⟩
    · intro b _
      rw [if_neg]
      intro hb
      obtain ⟨c, hc'⟩ := hb.coarsens
      exact hc ⟨c, Or.inl hc'⟩
  obtain ⟨c, hc⟩ := key
  exact ⟨(FlowFactors.le_def s' s).mpr ⟨c⟩, (c.codim_elementary hc).symm⟩

/-- Every `s'` below `s` of relative codimension one is a cut or a face of `s`, so no term of
`∑_{codim(s' ≼ s)=1}` is missing from `incidence`. -/
theorem splitAt_or_faceAt_of_step (s' s : FlowFactors t) (hle : s' ≤ s)
    (hc : s'.codim = s.codim + 1) : (∃ b, SplitAt s' s b) ∨ ∃ v, FaceAt s' s v := by
  obtain ⟨c⟩ := (FlowFactors.le_def s' s).mp hle
  have h1 : s.m ≤ s'.m := by
    have := Fintype.card_le_of_injective c.ιa c.ιa_mono.injective
    simpa using this
  have h2 : s'.ell ≤ s.ell := by
    have := Fintype.card_le_of_injective c.ιj c.ιj_mono.injective
    simpa using this
  have h3 := one_le_m s
  have h4 := one_le_m s'
  have h5 := ell_le_n s
  have h6 := ell_le_n s'
  have h7 : (s'.m - 1) + (t.n - s'.ell) = (s.m - 1) + (t.n - s.ell) + 1 := hc
  have himg : ∀ {N : ℕ}, Finset.univ.image s'.j = (Finset.univ.image c.ιj).image s.j := by
    intro _
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (c.j_comp x).symm
  rcases (show (s'.m = s.m + 1 ∧ s'.ell = s.ell) ∨ (s'.m = s.m ∧ s'.ell + 1 = s.ell) by omega)
    with ⟨hm, he⟩ | ⟨hm, he⟩
  · left
    have hsurj : Finset.univ.image c.ιj = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ c.ιj_mono.injective]
      simp [he]
    have hcard : (Finset.univ.image c.ιa)ᶜ.card = 1 := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ c.ιa_mono.injective]
      simp [hm]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have hbr : ∀ k, c.ιa k ≠ b := by
      intro k hk
      have : b ∈ (Finset.univ.image c.ιa)ᶜ := by rw [hb]; exact Finset.mem_singleton_self b
      exact Finset.mem_compl.mp this (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    have hb0 : 0 < b.val := by
      refine Nat.pos_of_ne_zero fun e => hbr 0 ?_
      rw [c.ιa_first]; exact Fin.ext e.symm
    have hbm : b.val < s'.m := by
      have := b.isLt
      refine lt_of_le_of_ne (by omega) fun e => hbr (Fin.last s.m) ?_
      rw [c.ιa_last]; exact Fin.ext (by simp [e])
    have hm' : s.m + 1 = s'.m := hm.symm
    have hsa : c.ιa = fun k => b.succAbove (k.cast hm') := by
      refine strictMono_eq_of_image_eq c.ιa_mono
        (fun x y hxy => Fin.strictMono_succAbove b hxy) ?_
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (hbr k)
        exact ⟨y.cast hm'.symm, by simpa using hy⟩
      · rintro ⟨k, rfl⟩
        have : b.succAbove (k.cast hm') ∉ (Finset.univ.image c.ιa)ᶜ := by
          rw [hb, Finset.mem_singleton]; exact Fin.succAbove_ne b _
        simpa using this
    refine ⟨b, ⟨hm, ⟨hb0, hbm⟩, ?_, ?_⟩⟩
    · rw [himg (N := 0), hsurj]
    · intro i k hik
      have e : c.ιa k = i := by
        rw [hsa]
        apply Fin.ext
        dsimp only
        rw [succAbove_val]
        exact hik
      subst e
      refine ⟨?_, (c.label_comp k).symm⟩
      rw [c.a_comp k]
      exact (c.j_comp _).symm
  · right
    have hcard : (Finset.univ.image c.ιj)ᶜ.card = 1 := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ c.ιj_mono.injective]
      simp [← he]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hvr : ∀ k, c.ιj k ≠ v := by
      intro k hk
      have : v ∈ (Finset.univ.image c.ιj)ᶜ := by rw [hv]; exact Finset.mem_singleton_self v
      exact Finset.mem_compl.mp this (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    have h0 : c.ιj 0 = 0 := by
      apply s.j_mono.injective
      rw [c.j_comp, s'.j_first, s.j_first]
    have hl : c.ιj (Fin.last s'.ell) = Fin.last s.ell := by
      apply s.j_mono.injective
      rw [c.j_comp, s'.j_last, s.j_last]
    have hv0 : 0 < v.val := by
      refine Nat.pos_of_ne_zero fun e => hvr 0 ?_
      rw [h0]; exact Fin.ext e.symm
    have hvl : v.val < s.ell := by
      have := v.isLt
      refine lt_of_le_of_ne (by omega) fun e => hvr (Fin.last s'.ell) ?_
      rw [hl]; exact Fin.ext (by simp [e])
    have hid : c.ιa = Fin.cast (congrArg (· + 1) hm.symm) := by
      refine strictMono_eq_of_image_eq c.ιa_mono (fun x y hxy => hxy) ?_
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hs : Finset.univ.image c.ιa = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injective _ c.ιa_mono.injective]
        simp [hm]
      have hz : z ∈ Finset.univ.image c.ιa := hs.symm ▸ Finset.mem_univ z
      constructor
      · intro _
        exact ⟨z.cast (congrArg (· + 1) hm), Fin.ext rfl⟩
      · intro _
        simpa using hz
    have hcompl : Finset.univ.image c.ιj = Finset.univ.erase v := by
      have := congrArg compl hv
      rw [compl_compl] at this
      rw [this]
      ext z
      simp
    refine ⟨v, ⟨hm, he, ⟨hv0, hvl⟩, ?_, ?_, ?_⟩⟩
    · rw [himg (N := 0), hcompl, Finset.image_erase s.j_mono.injective]
    · intro i k hik
      have e : c.ιa k = i := by rw [hid]; exact Fin.ext hik.symm
      subst e
      rw [c.a_comp k]
      exact (c.j_comp _).symm
    · intro i k hik
      have e : c.ιa k = i := by rw [hid]; exact Fin.ext hik.symm
      subst e
      exact (c.label_comp k).symm

/-! ### The coefficient is a sign on every codimension-one predecessor -/

theorem SplitAt.unique {s' s : FlowFactors t} {b b' : Fin (s'.m + 1)} (h : SplitAt s' s b)
    (h' : SplitAt s' s b') : b = b' := by
  have aux : ∀ {b b' : Fin (s'.m + 1)}, SplitAt s' s b → SplitAt s' s b' → ¬ b < b' := by
    intro b b' h h' hlt
    have hlt' := Fin.lt_def.1 hlt
    have hm := h.m_eq
    have hbm : b.val < s'.m := h.interior.2
    let k : Fin (s.m + 1) := ⟨b.val, by omega⟩
    have e1 := h.kept ⟨b.val + 1, by omega⟩ k (by rw [if_neg (show ¬ k.val < b.val from lt_irrefl _)])
    have e2 := h'.kept b k (by rw [if_pos (show k.val < b'.val from hlt')])
    have ev : s'.j (s'.a b) = s'.j (s'.a ⟨b.val + 1, by omega⟩) := e2.1.trans e1.1.symm
    have el : (⟨_, s'.label b⟩ : P.total) = ⟨_, s'.label ⟨b.val + 1, by omega⟩⟩ :=
      e2.2.trans e1.2.symm
    obtain ⟨i, h1, h2⟩ : ∃ i : Fin s'.m, i.castSucc = b ∧ i.succ = ⟨b.val + 1, by omega⟩ :=
      ⟨⟨b.val, hbm⟩, Fin.ext rfl, Fin.ext rfl⟩
    rw [← h2, ← h1] at ev el
    rcases s'.admissible i with ha | ha
    · exact absurd (s'.j_mono.injective ev) (ne_of_lt ha)
    · exact absurd ha (not_lt.mpr (le_of_eq (total_action el).symm))
  rcases lt_trichotomy b b' with h1 | h1 | h1
  exacts [(aux h h' h1).elim, h1, (aux h' h h1).elim]

theorem FaceAt.unique {s' s : FlowFactors t} {v v' : Fin (s.ell + 1)} (h : FaceAt s' s v)
    (h' : FaceAt s' s v') : v = v' := by
  apply s.j_mono.injective
  by_contra hne
  have hmem : s.j v' ∈ (Finset.univ.image s.j).erase (s.j v) :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [← h.chain, h'.chain] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

theorem isUnit_flowSign (k : ℕ) (g : ℤ) : IsUnit (flowSign k g) := by
  unfold flowSign
  split_ifs
  · exact isUnit_one
  · exact isUnit_one.neg

theorem isUnit_splitSign (deg : FlowTriple P → ℤ) {s' s : FlowFactors t} {b : Fin (s'.m + 1)}
    (h : SplitAt s' s b) : IsUnit (splitSign deg s s' b) := by
  have hm := h.m_eq
  have h0 := h.interior.1
  have h1 := h.interior.2
  obtain ⟨i₀, hi⟩ : ∃ i : Fin s.m, i.val + 1 = b.val :=
    ⟨⟨b.val - 1, by omega⟩, by show b.val - 1 + 1 = b.val; omega⟩
  unfold splitSign
  rw [Finset.sum_eq_single i₀]
  · rw [if_pos hi]
    exact (Units.isUnit _).mul (isUnit_flowSign _ _)
  · intro i _ hne
    rw [if_neg]
    intro e
    exact hne (Fin.ext (by omega))
  · simp

theorem isUnit_faceSign (deg : FlowTriple P → ℤ) {s' s : FlowFactors t} {v : Fin (s.ell + 1)}
    (h : FaceAt s' s v) : IsUnit (faceSign deg s v) := by
  have hne : ∀ k : Fin (s.m + 1), (s.a k).val ≠ v.val := by
    intro k e
    have hk : k.val < s'.m + 1 := by
      have := h.m_eq
      have := k.isLt
      omega
    have h1 := h.cuts ⟨k.val, hk⟩ k rfl
    rw [show s.a k = v from Fin.ext e] at h1
    have h2 : s.j v ∈ Finset.univ.image s'.j :=
      h1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [h.chain] at h2
    exact (Finset.mem_erase.mp h2).1 rfl
  obtain ⟨i₀, hi⟩ : ∃ i : Fin s.m,
      (s.a i.castSucc).val < v.val ∧ v.val < (s.a i.succ).val := by
    by_contra hc
    push_neg at hc
    have hall : ∀ k : Fin (s.m + 1), (s.a k).val < v.val := by
      intro k
      induction k using Fin.induction with
      | zero => rw [s.a_first]; exact h.interior.1
      | succ i ih => exact lt_of_le_of_ne (hc i ih) (hne _)
    have h3 := hall (Fin.last s.m)
    rw [s.a_last, Fin.val_last] at h3
    have := h.interior.2
    omega
  unfold faceSign
  rw [Finset.sum_eq_single i₀]
  · rw [if_pos hi]
    exact ((Units.isUnit _).mul (isUnit_flowSign _ _)).neg
  · intro i _ hne'
    rw [if_neg]
    intro hi'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have h4 : s.a i.succ ≤ s.a i₀.castSucc := s.a_mono (Fin.succ_le_castSucc_iff.mpr hlt)
      have := Fin.le_def.1 h4
      omega
    · have h4 : s.a i₀.succ ≤ s.a i.castSucc := s.a_mono (Fin.succ_le_castSucc_iff.mpr hlt)
      have := Fin.le_def.1 h4
      omega
  · simp

/-- On every `s'` below `s` of relative codimension one the coefficient of `s'` in `ds` is `±1`.
With `step_of_incidence_ne_zero` this is `ds = ∑_{codim(s' ≼ s)=1} ± s'`. -/
theorem isUnit_incidence_of_step (deg : FlowTriple P → ℤ) (s' s : FlowFactors t)
    (hle : s' ≤ s) (hc : s'.codim = s.codim + 1) : IsUnit (incidence deg s' s) := by
  classical
  rcases splitAt_or_faceAt_of_step s' s hle hc with ⟨b, hb⟩ | ⟨v, hv⟩
  · have h1 : ∀ v, ¬ FaceAt s' s v := fun v hv => by
      have := hv.m_eq
      have := hb.m_eq
      omega
    have h2 : ∀ b', SplitAt s' s b' ↔ b' = b := fun b' =>
      ⟨fun h => h.unique hb, fun h => h ▸ hb⟩
    simp only [incidence, h1, if_false, Finset.sum_const_zero, add_zero, h2,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact isUnit_splitSign deg hb
  · have h1 : ∀ b, ¬ SplitAt s' s b := fun b hb => by
      have := hv.m_eq
      have := hb.m_eq
      omega
    have h2 : ∀ v', FaceAt s' s v' ↔ v' = v := fun v' =>
      ⟨fun h => h.unique hv, fun h => h ▸ hv⟩
    simp only [incidence, h1, if_false, Finset.sum_const_zero, zero_add, h2,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact isUnit_faceSign deg hv

/-! ### The free modules on `S_W` and their differential -/

/-- The elements of `S_W(t)` of cochain degree `n`; `s` has degree `deg t + codim s`. -/
def Cell (W : FModule (SuperComplex ℤ) P) (deg : FlowTriple P → ℤ) (t : FlowTriple P) (n : ℤ) :
    Type _ :=
  {s : FModule.Strata W t // deg t + (s.1.codim : ℤ) = n}

variable {W : FModule (SuperComplex ℤ) P} {deg : FlowTriple P → ℤ}

/-- The differential `ds = ∑_{codim(s' ≼ s)=1} ± s'` of Remark 7.5.2, on the free `R`-modules. -/
def dfree (R : Type) [CommRing R] (W : FModule (SuperComplex ℤ) P) (deg : FlowTriple P → ℤ)
    (t : FlowTriple P) (n : ℤ) :
    (Cell W deg t n →₀ R) →ₗ[R] (Cell W deg t (n + 1) →₀ R) :=
  Finsupp.linearCombination R fun s =>
    ∑ᶠ s' : Cell W deg t (n + 1), incidence deg s'.1.1 s.1.1 • Finsupp.single s' (1 : R)

theorem dfree_eq {R : Type} [CommRing R] (t : FlowTriple P) (n : ℤ) (s : Cell W deg t n) :
    dfree R W deg t n (Finsupp.single s 1) =
      ∑ᶠ s' : Cell W deg t (n + 1), incidence deg s'.1.1 s.1.1 • Finsupp.single s' (1 : R) := by
  simp [dfree, Finsupp.linearCombination_single]

/-- With `S_W(t)` finite, the coefficient of `s'` in `ds` is `incidence deg s' s`. -/
theorem dfree_single_apply {R : Type} [CommRing R] (t : FlowTriple P) (n : ℤ)
    [Finite (FModule.Strata W t)] (s : Cell W deg t n) (s' : Cell W deg t (n + 1)) :
    dfree R W deg t n (Finsupp.single s 1) s' = (incidence deg s'.1.1 s.1.1 : R) := by
  classical
  have : Finite (Cell W deg t (n + 1)) :=
    Finite.of_injective (fun c => c.1) Subtype.val_injective
  have := Fintype.ofFinite (Cell W deg t (n + 1))
  rw [dfree_eq, finsum_eq_sum_of_fintype, Finsupp.finset_sum_apply,
    Finset.sum_eq_single s']
  · rw [Finsupp.smul_apply, Finsupp.single_eq_same, zsmul_one]
  · intro x _ hx
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hx, smul_zero]
  · simp

/-- The differential squares to zero (to be proved; uses homogeneity and parity). -/
def DSquaredZero (R : Type) [CommRing R] (W : FModule (SuperComplex ℤ) P)
    (deg : FlowTriple P → ℤ) : Prop :=
  (∀ t, Finite (FModule.Strata W t)) → Homogeneous P deg → ParityCompatible P deg →
    ∀ (t : FlowTriple P) (n : ℤ) (x : Cell W deg t n →₀ R),
      dfree R W deg t (n + 1) (dfree R W deg t n x) = 0

/-! ### Products, faces and the top cell -/

/-- Product of cells, from the product of the F-module poset `S_W`. -/
def prodCell (hd : Homogeneous P deg) (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) {i j n : ℤ} (h : i + j = n)
    (s1 : Cell W deg (t.left k q hl) i) (s2 : Cell W deg (t.right k q hr) j) : Cell W deg t n :=
  ⟨FModule.Strata.product W t k q hl hr s1.1 s2.1, by
    change deg t + ((FlowFactors.concat t k q hl hr s1.1.1 s2.1.1).codim : ℤ) = n
    rw [codim_concat]
    have h0 := hd.prod t k q hl hr
    have h1 := s1.2
    have h2 := s2.2
    push_cast
    omega⟩

/-- Inner face of a cell, from the face map of the F-module poset `S_W`. -/
def faceCell (hd : Homogeneous P deg) (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) {n : ℤ} (s1 : Cell W deg (t.omit k h0 hn) n) : Cell W deg t n :=
  ⟨FModule.Strata.innerFace W t k h0 hn s1.1, by
    change deg t + ((FlowFactors.insertVertex t k h0 hn s1.1.1).codim : ℤ) = n
    rw [codim_insertVertex]
    have h1 := hd.face t k h0 hn
    have h2 := s1.2
    push_cast
    omega⟩

/-- The maximal element `s_top`, of degree `deg t`. -/
def topCell (t : FlowTriple P) (h : W.Supp t) : Cell W deg t (deg t) :=
  ⟨FModule.Strata.top W t h, by
    have : (FModule.Strata.top W t h).1.codim = 0 :=
      (FlowFactors.codim_eq_zero_iff _).mpr rfl
    rw [this]; simp⟩

section Tensor

universe u

variable {R : Type u} [CommRing R]

local instance : (curriedTensor (ModuleCat.{u} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{u} R) :
    Limits.PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} R)).obj X) :=
  have : Limits.PreservesColimitsOfSize.{u, u} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{u} R)).obj X)⟩

/-- The element `x ⊗ y` of degree `n = i + j` of the tensor product of two supercomplexes. -/
def tensorElem (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n)
    (x : K.X i) (y : L.X j) : (K ⊗ L).X n :=
  (HomologicalComplex.ιTensorObj (SuperComplex.toLift K) (SuperComplex.toLift L)
    (ULift.up i) (ULift.up j) (ULift.up n) (ULift.ext _ _ h)).hom (x ⊗ₜ[R] y)

end Tensor

end FreeResolution

open FreeResolution CategoryTheory MonoidalCategory

variable {Z : SemiBase} {P : Generators Z}

/-- **The free F-module `R[S_W]`** (Remark 7.5.2): an F-module in supercomplexes of `R`-modules
whose value at `t` has basis `S_W(t)` (in degrees `deg t + codim s`), differential `dfree`, and
whose product and face maps send basis elements to the products and faces of the F-module poset
`S_W`.  Finiteness of `S_W(t)` (Def. 7.5.1) and homogeneity and parity of `deg` are hypotheses. -/
structure FreeResolutionModule (R : Type) [CommRing R] (W : FModule (SuperComplex ℤ) P)
    (deg : FlowTriple P → ℤ) extends FModule (SuperComplex R) P where
  finite : ∀ t, Finite (FModule.Strata W t)
  homogeneous : Homogeneous P deg
  parity : ParityCompatible P deg
  basis : ∀ (t : FlowTriple P) (n : ℤ), (Cell W deg t n →₀ R) ≃ₗ[R] (obj t).X n
  d_basis : ∀ (t : FlowTriple P) (n : ℤ) (x : Cell W deg t n →₀ R),
    (obj t).d n (n + 1) (basis t n x) = basis t (n + 1) (dfree R W deg t n x)
  prod_basis : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (i j n : ℤ) (h : i + j = n)
    (s1 : Cell W deg (t.left k q hl) i) (s2 : Cell W deg (t.right k q hr) j),
    (prod t k q hl hr).f n
        (tensorElem (obj (t.left k q hl)) (obj (t.right k q hr)) i j n h
          (basis _ i (Finsupp.single s1 1)) (basis _ j (Finsupp.single s2 1))) =
      basis t n (Finsupp.single (prodCell homogeneous t k q hl hr h s1 s2) 1)
  face_basis : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (n : ℤ) (s1 : Cell W deg (t.omit k h0 hn) n),
    (face t k h0 hn).f n (basis _ n (Finsupp.single s1 1)) =
      basis t n (Finsupp.single (faceCell homogeneous t k h0 hn s1) 1)

/-- `R[S_W]` exists under the hypotheses of Def. 7.5.1 (to be proved). -/
def FreeResolutionModuleExists (R : Type) [CommRing R] (W : FModule (SuperComplex ℤ) P)
    (deg : FlowTriple P → ℤ) : Prop :=
  (∀ t, Finite (FModule.Strata W t)) → Homogeneous P deg → ParityCompatible P deg →
    Nonempty (FreeResolutionModule R W deg)

namespace FreeResolutionModule

variable {W : FModule (SuperComplex ℤ) P} {deg : FlowTriple P → ℤ}

open Classical in
/-- The system of chains `λ_t := φ(s_top) ∈ W(t)^{deg t}` of a map `φ : ℤ[S_W] → W`
(zero off the support, where `S_W(t)` is empty). -/
def chainOfFModuleHom (F : FreeResolutionModule ℤ W deg) (φ : F.toFModule ⟶ W)
    (t : FlowTriple P) : (W.obj t).X (deg t) :=
  if h : W.Supp t then (φ.app t).f (deg t) (F.basis t (deg t) (Finsupp.single (topCell t h) 1))
  else 0

theorem chainOfFModuleHom_of_supp (F : FreeResolutionModule ℤ W deg) (φ : F.toFModule ⟶ W)
    (t : FlowTriple P) (h : W.Supp t) :
    F.chainOfFModuleHom φ t =
      (φ.app t).f (deg t) (F.basis t (deg t) (Finsupp.single (topCell t h) 1)) :=
  dif_pos h

/-- `dλ_t = φ(ds_top)`: the left side of `dλ = μ` in terms of the free differential. -/
theorem d_chainOfFModuleHom (F : FreeResolutionModule ℤ W deg) (φ : F.toFModule ⟶ W)
    (t : FlowTriple P) (h : W.Supp t) :
    (W.obj t).d (deg t) (deg t + 1) (F.chainOfFModuleHom φ t) =
      (φ.app t).f (deg t + 1) (F.basis t (deg t + 1)
        (dfree ℤ W deg t (deg t) (Finsupp.single (topCell t h) 1))) := by
  rw [F.chainOfFModuleHom_of_supp φ t h, ← F.d_basis]
  exact congrArg (fun m => m.hom (F.basis t (deg t) (Finsupp.single (topCell t h) 1)))
    ((φ.app t).comm (deg t) (deg t + 1))

/-- The value of `φ` on a product cell is the product (7.1.1) in `W` of its values. -/
theorem app_prodCell (F : FreeResolutionModule ℤ W deg) (φ : F.toFModule ⟶ W)
    (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (i j n : ℤ) (h : i + j = n)
    (s1 : Cell W deg (t.left k q hl) i) (s2 : Cell W deg (t.right k q hr) j) :
    (φ.app t).f n (F.basis t n (Finsupp.single (prodCell F.homogeneous t k q hl hr h s1 s2) 1)) =
      (MonoidalCategory.tensorHom (φ.app (t.left k q hl)) (φ.app (t.right k q hr)) ≫
        W.prod t k q hl hr).f n
        (tensorElem (F.obj (t.left k q hl)) (F.obj (t.right k q hr)) i j n h
          (F.basis _ i (Finsupp.single s1 1)) (F.basis _ j (Finsupp.single s2 1))) := by
  rw [← F.prod_basis t k q hl hr i j n h s1 s2, φ.comm_prod]
  rfl

/-- The value of `φ` on a face cell is the face (7.1.2) in `W` of its value. -/
theorem app_faceCell (F : FreeResolutionModule ℤ W deg) (φ : F.toFModule ⟶ W)
    (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (n : ℤ)
    (s1 : Cell W deg (t.omit k h0 hn) n) :
    (φ.app t).f n (F.basis t n (Finsupp.single (faceCell F.homogeneous t k h0 hn s1) 1)) =
      (W.face t k h0 hn).f n
        ((φ.app (t.omit k h0 hn)).f n (F.basis _ n (Finsupp.single s1 1))) := by
  rw [← F.face_basis t k h0 hn n s1]
  exact (congrArg (fun m => (m.f n).hom (F.basis _ n (Finsupp.single s1 1)))
    (φ.comm_face t k h0 hn)).symm

/-- Naturality in `W` of the assignment `φ ↦ λ`. -/
theorem chainOfFModuleHom_comp (F : FreeResolutionModule ℤ W deg)
    {W' : FModule (SuperComplex ℤ) P} (φ : F.toFModule ⟶ W) (ψ : W ⟶ W') (t : FlowTriple P)
    (h : W.Supp t) :
    (ψ.app t).f (deg t) (F.chainOfFModuleHom φ t) =
      ((φ ≫ ψ).app t).f (deg t)
        (F.basis t (deg t) (Finsupp.single (topCell t h) 1)) := by
  rw [F.chainOfFModuleHom_of_supp φ t h]
  rfl

/-- Remark 7.5.2, injectivity half (to be proved): a map out of `ℤ[S_W]` is determined by its
system of chains.  The other half (every system of chains, i.e. `dλ = μ`, comes from a map) is
stated with `μ` in the parent card. -/
def Rem752Determined (F : FreeResolutionModule ℤ W deg) : Prop :=
  Function.Injective fun φ : F.toFModule ⟶ W => F.chainOfFModuleHom φ

end FreeResolutionModule

end ImplicitAtlas.Full.FA
end
