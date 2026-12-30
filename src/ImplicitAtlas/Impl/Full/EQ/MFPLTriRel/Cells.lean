import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.PLBasic
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.SimplexCube

/-!
Cells of the relative ordered PL triangulation (Pardon Lemma 8.7.7).

Every simplex of the collar is written as a base simplex (a core simplex at height `0`, or a
face of a boundary simplex at height `1`) joined with the cone points of a strictly increasing
chain of faces of one boundary simplex `q`. All vertices live in the prism
`Δ^d × [0,1]` over `q`, stored as `ins t λ`.
-/

open Set
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFPLCollar

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFPLTriRel

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

abbrev Δ (n : ℕ) := (simplexCells n).space

abbrev Par (X : Type) := (n : ℕ) × (Δ n → X)

/-! ### Pushing points along maps of vertices -/

def vtx {d : ℕ} (a : Fin (d + 1)) : Euc (d + 1) := Pi.single a 1

lemma vtx_mem {d : ℕ} (a : Fin (d + 1)) : vtx a ∈ stdSimplex ℝ (Fin (d + 1)) :=
  single_mem_stdSimplex ℝ a

def vtxS {d : ℕ} (a : Fin (d + 1)) : Δ d := ⟨vtx a, vtx_mem a⟩

def push {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (v : Fin (m + 1) → ℝ) : Euc (k + 1) :=
  ∑ i, v i • vtx (g i)

lemma push_apply {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (v : Fin (m + 1) → ℝ)
    (j : Fin (k + 1)) : push g v j = ∑ i, if g i = j then v i else 0 := by
  simp only [push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vtx, Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : g i = j
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

lemma push_mem {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (v : Δ m) :
    push g v.val ∈ stdSimplex ℝ (Fin (k + 1)) :=
  (convex_stdSimplex ℝ _).sum_mem (fun i _ => v.property.1 i) v.property.2
    (fun i _ => vtx_mem (g i))

def pushS {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (v : Δ m) : Δ k :=
  ⟨push g v.val, push_mem g v⟩

lemma incl_eq_pushS (n : ℕ) (s : (simplexCells n).S) (x : Δ (simplexFaceIndex.child n s)) :
    simplexFaceIndex.incl n s x = pushS (m := s.1.card - 1) (simplexFaceEmb n s) x := by
  apply Subtype.ext
  funext j
  exact (push_apply _ _ j).symm

lemma push_apply_inj {m k : ℕ} {g : Fin (m + 1) → Fin (k + 1)} (hg : Function.Injective g)
    (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : push g v (g i) = v i := by
  rw [push_apply]
  simp [hg.eq_iff]

lemma push_apply_notMem {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (v : Fin (m + 1) → ℝ)
    (j : Fin (k + 1)) (hj : ∀ i, g i ≠ j) : push g v j = 0 := by
  rw [push_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (hj i)

/-- A point supported on the image of `g` is the push of its restriction. -/
lemma push_restrict {m k : ℕ} {g : Fin (m + 1) → Fin (k + 1)} (hg : Function.Injective g)
    (x : Euc (k + 1)) (hx : ∀ j, (∀ i, g i ≠ j) → x j = 0) : push g (x ∘ g) = x := by
  funext j
  by_cases h : ∃ i, g i = j
  · obtain ⟨i, rfl⟩ := h
    rw [push_apply_inj hg]; rfl
  · push_neg at h
    rw [push_apply_notMem g _ j h, hx j h]

lemma sum_restrict {m k : ℕ} {g : Fin (m + 1) → Fin (k + 1)} (hg : Function.Injective g)
    (x : Euc (k + 1)) (hx : ∀ j, (∀ i, g i ≠ j) → x j = 0) :
    ∑ i, x (g i) = ∑ j, x j := by
  rw [← Finset.sum_image (f := fun j => x j) (s := Finset.univ) (g := g)
    (fun a _ b _ h => hg h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  refine hx j fun i hi => hj ?_
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

lemma restrict_mem {m k : ℕ} {g : Fin (m + 1) → Fin (k + 1)} (hg : Function.Injective g)
    (x : Euc (k + 1)) (hx : x ∈ stdSimplex ℝ (Fin (k + 1)))
    (h0 : ∀ j, (∀ i, g i ≠ j) → x j = 0) : x ∘ g ∈ stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun i => hx.1 (g i), (sum_restrict hg x h0).trans hx.2⟩

/-! ### Face closure -/

def Closed {X : Type} (T : Set (Par X)) : Prop :=
  ∀ p ∈ T, ∀ s : (simplexCells p.1).S,
    (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ : Par X) ∈ T

lemma card_face {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (hg : StrictMono g) :
    (Finset.univ.image g).card = m + 1 := by
  rw [Finset.card_image_of_injective _ hg.injective]; simp

lemma face_mem {X : Type} {T : Set (Par X)} (hT : Closed T) (p : Par X) (hp : p ∈ T) {m : ℕ}
    (g : Fin (m + 1) → Fin (p.1 + 1)) (hg : StrictMono g) :
    (⟨m, fun v => p.2 (pushS g v)⟩ : Par X) ∈ T := by
  have hc := card_face g hg
  let s : (simplexCells p.1).S := ⟨Finset.univ.image g, Finset.card_pos.mp (by omega)⟩
  have h := hT p hp s
  have aux : ∀ (c : ℕ) (e : Fin (c + 1) → Fin (p.1 + 1)) (hc : c = m),
      (∀ i, e i = g (Fin.cast (by rw [hc]) i)) →
      (⟨c, fun v => p.2 (pushS e v)⟩ : Par X) = ⟨m, fun v => p.2 (pushS g v)⟩ := by
    intro c e hc he
    subst hc
    have : e = g := funext fun i => by simpa using he i
    subst this; rfl
  have hcs : s.1.card = m + 1 := hc
  have hmc : s.1.card - 1 = m := by omega
  have he : ∀ i : Fin (s.1.card - 1 + 1),
      simplexFaceEmb p.1 s i = g (Fin.cast (by rw [hmc]) i) := by
    have hk : s.1.card = s.1.card - 1 + 1 := by omega
    have := Finset.orderEmbOfFin_unique (s := s.1) (k := s.1.card - 1 + 1) hk
      (f := fun i => g (Fin.cast (by rw [hmc]) i))
      (fun i => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (fun a b hab => hg hab)
    intro i
    exact (congrFun this i).symm
  have heq : (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ : Par X) =
      ⟨s.1.card - 1, fun v => p.2 (pushS (simplexFaceEmb p.1 s) v)⟩ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext v
    exact congrArg p.2 (incl_eq_pushS p.1 s v)
  rw [heq, aux _ _ hmc he] at h
  exact h

/-! ### The prism -/

def prism (d : ℕ) : Set (Euc (d + 2)) :=
  {z | Fin.tail z ∈ stdSimplex ℝ (Fin (d + 1)) ∧ z 0 ∈ Icc (0 : ℝ) 1}

lemma convex_prism (d : ℕ) : Convex ℝ (prism d) := by
  have h1 : Convex ℝ ((tailAff (d + 1)) ⁻¹' stdSimplex ℝ (Fin (d + 1))) :=
    (convex_stdSimplex ℝ _).affine_preimage _
  have h2 : Convex ℝ ((LinearMap.proj 0 : Euc (d + 2) →ₗ[ℝ] ℝ) ⁻¹' Icc (0 : ℝ) 1) :=
    (convex_Icc _ _).linear_preimage _
  exact h1.inter h2

lemma ins_mem_prism {d : ℕ} {x : Euc (d + 1)} (hx : x ∈ stdSimplex ℝ (Fin (d + 1))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (ins t x : Euc (d + 2)) ∈ prism d :=
  ⟨by rw [tail_ins]; exact hx, ht⟩

def clamp (d : ℕ) (x : Euc (d + 1)) : Δ d :=
  if h : x ∈ stdSimplex ℝ (Fin (d + 1)) then ⟨x, h⟩ else vtxS 0

lemma clamp_of_mem {d : ℕ} {x : Euc (d + 1)} (h : x ∈ stdSimplex ℝ (Fin (d + 1))) :
    clamp d x = ⟨x, h⟩ := dif_pos h

lemma clamp_val {d : ℕ} (v : Δ d) : clamp d v.val = v := clamp_of_mem v.property

def φ (M : PLCellsData) (p : Par M.space) (z : Euc (p.1 + 2)) : Euc (M.amb + 1) :=
  ins (z 0) (M.emb (p.2 (clamp p.1 (Fin.tail z))))

lemma φ_ins (M : PLCellsData) (p : Par M.space) (t : ℝ) (v : Δ p.1) :
    φ M p (ins t v.val) = ins t (M.emb (p.2 v)) := by
  unfold φ
  rw [tail_ins, clamp_val]
  rfl

lemma φ_of_mem (M : PLCellsData) (p : Par M.space) (z : Euc (p.1 + 2))
    (h : Fin.tail z ∈ stdSimplex ℝ (Fin (p.1 + 1))) :
    φ M p z = ins (z 0) (M.emb (p.2 ⟨Fin.tail z, h⟩)) := by
  unfold φ
  rw [clamp_of_mem h]

lemma φ_injOn (M : PLCellsData) (hM : Function.Injective M.emb) (p : Par M.space)
    (hp : Function.Injective p.2) : InjOn (φ M p) (prism p.1) := by
  intro z hz z' hz' h
  rw [φ_of_mem M p z hz.1, φ_of_mem M p z' hz'.1] at h
  obtain ⟨h0, h1⟩ := ins_injective h
  have h2 := congrArg Subtype.val (hp (hM h1))
  have e : Fin.tail z = Fin.tail z' := h2
  rw [← ins_head_tail z, ← ins_head_tail z', h0, e]

/-! ### PL properties of cells -/

structure Nice (M : PLCellsData) (p : Par M.space) : Prop where
  inj : Function.Injective p.2
  pl : IsPLMap (simplexCells p.1).emb (fun v => M.emb (p.2 v))
  inv : ∃ g : M.space → Δ p.1, (∀ v, g (p.2 v) = v) ∧
    IsPLMap (fun x : Set.range p.2 => M.emb x.val) (fun x => (simplexCells p.1).emb (g x.val))

def consAff {k m : ℕ} (a : Euc k →ᵃ[ℝ] ℝ) (b : Euc k →ᵃ[ℝ] Euc m) :
    Euc k →ᵃ[ℝ] Euc (m + 1) where
  toFun z := ins (a z) (b z)
  linear :=
    { toFun := fun v => ins (a.linear v) (b.linear v)
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [ins]
      map_smul' := fun c x => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [ins] }
  map_vadd' p v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ins] using a.map_vadd p v
    · have := congrFun (b.map_vadd p v) j
      simpa [ins] using this

lemma consAff_apply {k m : ℕ} (a : Euc k →ᵃ[ℝ] ℝ) (b : Euc k →ᵃ[ℝ] Euc m) (z : Euc k) :
    consAff a b z = ins (a z) (b z) := rfl

def liftH {d : ℕ} (σ : Finset (Euc d)) : Finset (Euc (d + 1)) := σ.image (ins 0) ∪ σ.image (ins 1)

lemma tail_hull {d : ℕ} {σ : Finset (Euc d)} {z : Euc (d + 1)}
    (hz : z ∈ convexHull ℝ (liftH σ : Set (Euc (d + 1)))) :
    Fin.tail z ∈ convexHull ℝ (σ : Set (Euc d)) := by
  have h : (tailAff d) '' convexHull ℝ (liftH σ : Set (Euc (d + 1))) =
      convexHull ℝ ((tailAff d) '' (liftH σ : Set (Euc (d + 1)))) :=
    AffineMap.image_convexHull _ _
  have h2 : (tailAff d) '' (liftH σ : Set (Euc (d + 1))) ⊆ (σ : Set (Euc d)) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Finset.mem_coe, liftH, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (tail_ins (0 : ℝ) x).symm ▸ hx
    · exact (tail_ins (1 : ℝ) x).symm ▸ hx
  exact convexHull_mono h2 (h ▸ mem_image_of_mem _ hz)

lemma mem_hull_liftH {d : ℕ} {σ : Finset (Euc d)} {x : Euc d}
    (hx : x ∈ convexHull ℝ (σ : Set (Euc d))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ins t x : Euc (d + 1)) ∈ convexHull ℝ (liftH σ : Set (Euc (d + 1))) := by
  have h : ∀ r : ℝ, (r = 0 ∨ r = 1) →
      (ins r x : Euc (d + 1)) ∈ convexHull ℝ (liftH σ : Set (Euc (d + 1))) := by
    intro r hr
    let f : Euc d →ᵃ[ℝ] Euc (d + 1) := consAff (AffineMap.const ℝ (Euc d) r) (AffineMap.id ℝ _)
    have e : f '' convexHull ℝ (σ : Set (Euc d)) = convexHull ℝ (f '' (σ : Set (Euc d))) :=
      AffineMap.image_convexHull _ _
    refine convexHull_mono ?_ (e ▸ mem_image_of_mem f hx)
    rintro _ ⟨y, hy, rfl⟩
    rw [Finset.mem_coe, liftH, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hr with rfl | rfl
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  have e : (ins t x : Euc (d + 1)) = (1 - t) • ins 0 x + t • ins 1 x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ins]
    · simp [ins]; ring
  rw [e]
  exact convex_convexHull ℝ _ (h 0 (Or.inl rfl)) (h 1 (Or.inr rfl))
    (by linarith [ht.2]) ht.1 (by ring)

lemma cell_pl (M : PLCellsData) (hM : Function.Injective M.emb) {p : Par M.space} (hp : Nice M p)
    {n : ℕ} (A : Euc (n + 1) →ᵃ[ℝ] Euc (p.1 + 2)) (R : Euc (p.1 + 2) →ᵃ[ℝ] Euc (n + 1))
    (hR : ∀ v : Δ n, R (A v.val) = v.val) (hA : ∀ v : Δ n, A v.val ∈ prism p.1)
    (F : Δ n → Euc (M.amb + 1)) (hF : ∀ v, F v = φ M p (A v.val)) :
    Function.Injective F ∧ IsPLMap (Subtype.val : Δ n → Euc (n + 1)) F ∧
      ∃ G : Euc (M.amb + 1) → Δ n, (∀ v, G (F v) = v) ∧
        IsPLMap (Subtype.val : range F → Euc (M.amb + 1)) (fun w => (G w.val).val) := by
  have hF' : ∀ v : Δ n, F v = ins (A v.val 0) (M.emb (p.2 ⟨Fin.tail (A v.val), (hA v).1⟩)) :=
    fun v => by rw [hF, φ_of_mem M p _ (hA v).1]
  have hinj : Function.Injective F := by
    intro v v' h
    have h' : φ M p (A v.val) = φ M p (A v'.val) := by rw [← hF, ← hF, h]
    have h2 := φ_injOn M hM p hp.inj (hA v) (hA v') h'
    apply Subtype.ext
    rw [← hR v, ← hR v', h2]
  refine ⟨hinj, ?_, ?_⟩
  · -- forward
    have hPL : IsPLMap (Subtype.val : prism p.1 → Euc (p.1 + 2)) (fun z => φ M p z.val) := by
      obtain ⟨S, hcov, haff⟩ := hp.pl
      refine ⟨S.image liftH, ?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        have h1 := hcov ⟨⟨Fin.tail z.val, z.property.1⟩, rfl⟩
        simp only [mem_iUnion] at h1 ⊢
        obtain ⟨σ, hσ, h2⟩ := h1
        refine ⟨liftH σ, Finset.mem_image_of_mem _ hσ, ?_⟩
        have h3 : (ins (z.val 0) (Fin.tail z.val) : Euc (p.1 + 2)) ∈
            convexHull ℝ (liftH (d := p.1 + 1) σ : Set (Euc (p.1 + 2))) :=
          mem_hull_liftH h2 z.property.2
        rwa [ins_head_tail] at h3
      · intro τ hτ
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
        obtain ⟨L, hL⟩ := haff σ hσ
        refine ⟨consAff (LinearMap.proj 0 : Euc (p.1 + 2) →ₗ[ℝ] ℝ).toAffineMap
          (L.comp (tailAff (p.1 + 1))), fun z hz => ?_⟩
        have h1 := tail_hull hz
        have h2 : M.emb (p.2 ⟨Fin.tail z.val, z.property.1⟩) = L (Fin.tail z.val) :=
          hL ⟨Fin.tail z.val, z.property.1⟩ h1
        show φ M p z.val = ins (z.val 0) (L (Fin.tail z.val))
        rw [φ_of_mem M p _ z.property.1, h2]
    have h0 : IsPLMap (Subtype.val : Δ n → Euc (n + 1))
        (fun v => (Subtype.val : prism p.1 → Euc (p.1 + 2)) ⟨A v.val, hA v⟩) :=
      isPLMap_affine (MFSimplex.Cells.isCompactPolyhedron_stdSimplex n) A
    have h1 := MFChainOps.IsPLMap.comp (h := fun v : Δ n => (⟨A v.val, hA v⟩ : prism p.1))
      (g := fun z => φ M p z.val) h0 hPL
    have e : F = fun v => φ M p (A v.val) := funext hF
    rw [e]
    exact h1
  · -- inverse
    obtain ⟨g, hg, S, hcov, haff⟩ := hp.inv
    let G : Euc (M.amb + 1) → Δ n := fun w => if h : ∃ v, F v = w then h.choose else vtxS 0
    have hG : ∀ v, G (F v) = v := by
      intro v
      have h : ∃ v', F v' = F v := ⟨v, rfl⟩
      simp only [G, dif_pos h]
      exact hinj h.choose_spec
    refine ⟨G, hG, S.image liftH, ?_, ?_⟩
    · rintro _ ⟨⟨w, v, rfl⟩, rfl⟩
      have h1 := hcov ⟨⟨p.2 ⟨Fin.tail (A v.val), (hA v).1⟩, mem_range_self _⟩, rfl⟩
      simp only [mem_iUnion] at h1 ⊢
      obtain ⟨σ, hσ, h2⟩ := h1
      refine ⟨liftH σ, Finset.mem_image_of_mem _ hσ, ?_⟩
      show F v ∈ _
      rw [hF']
      exact mem_hull_liftH h2 (hA v).2
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
      obtain ⟨L, hL⟩ := haff σ hσ
      refine ⟨R.comp (consAff (LinearMap.proj 0 : Euc (M.amb + 1) →ₗ[ℝ] ℝ).toAffineMap
        (L.comp (tailAff M.amb))), ?_⟩
      rintro ⟨w, v, rfl⟩ hw
      have h1 := tail_hull hw
      have h2 : Fin.tail (F v) = M.emb (p.2 ⟨Fin.tail (A v.val), (hA v).1⟩) := by
        rw [hF', tail_ins]
      have h3 : (g (p.2 ⟨Fin.tail (A v.val), (hA v).1⟩)).val =
          L (M.emb (p.2 ⟨Fin.tail (A v.val), (hA v).1⟩)) :=
        hL ⟨p.2 ⟨Fin.tail (A v.val), (hA v).1⟩, mem_range_self _⟩ (by
          show M.emb (p.2 ⟨Fin.tail (A v.val), (hA v).1⟩) ∈ convexHull ℝ (σ : Set (Euc M.amb))
          rw [← h2]; exact h1)
      rw [hg] at h3
      have h4 : F v 0 = A v.val 0 := by rw [hF']; rfl
      show (G (F v)).val = R (ins (F v 0) (L (Fin.tail (F v))))
      rw [hG, h4, h2, ← h3]
      show v.val = R (ins (A v.val 0) (Fin.tail (A v.val)))
      rw [ins_head_tail, hR]

end ImplicitAtlas.Full.EQ.MFPLTriRel

end
