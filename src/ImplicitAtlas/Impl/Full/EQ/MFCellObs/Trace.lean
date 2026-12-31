import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.Basic
import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic

noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct
namespace ImplicitAtlas.Impl.Full.EQ.MFCellObs
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 4000
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc

variable {R : Type} [CommRing R] {A B C : Type} {F G H : ObsSpace} {J K L N M : Type}

abbrev Box := Σ t : Type, t
def pack {t : Type} (x : t) : Box := ⟨t,x⟩

theorem pack_heq {t u : Type} {x : t} {y : u} (e : HEq x y) : pack x = pack y := by
  cases e
  rfl

def moveSeed (e : A → B) (s : Seed R A) : Seed R B := ⟨e s.idx, s.obs, s.val⟩

/-- Read coordinates without choosing coercions between the different label spaces. -/
structure Frame (R A : Type) [CommRing R] (F : ObsSpace) (J : Type) where
  atom : J → Seed R A
  read : F.V → J → Box

def Frame.pair (a : Frame R A F J) (b : Frame R B G K) :
    Frame R (A ⊕ₗ B) (F.prod G) (J ⊕ K) where
  atom := Sum.elim (fun i => moveSeed (fun x => toLex (Sum.inl x)) (a.atom i))
    (fun i => moveSeed (fun x => toLex (Sum.inr x)) (b.atom i))
  read x := Sum.elim (a.read x.1) (b.read x.2)

structure Parts (r : J → K) (t : N → K) : Prop where
  inj : Function.Injective r
  fresh : Function.Injective t
  sep : ∀ i j, r i ≠ t j
  cover : ∀ k, (∃ i, r i = k) ∨ (∃ j, t j = k)

namespace Parts
variable {r : J → K} {t : N → K} {s : K → L} {u : M → L}

theorem comp (p : Parts r t) (q : Parts s u) :
    Parts (s ∘ r) (Sum.elim (s ∘ t) u) := by
  refine ⟨q.inj.comp p.inj, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (p.fresh (q.inj h))
    · exact (q.sep _ _ h).elim
    · exact (q.sep _ _ h.symm).elim
    · exact congrArg Sum.inr (q.fresh h)
  · rintro i (j|j)
    · exact fun h => p.sep i j (q.inj h)
    · exact q.sep _ _
  · intro l
    rcases q.cover l with ⟨k,rfl⟩ | ⟨j,rfl⟩
    · rcases p.cover k with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨.inl i,rfl⟩
    · exact .inr ⟨.inr j,rfl⟩

theorem left (p : Parts r t) (L : Type) :
    Parts (Sum.map r (id : L → L)) (Sum.inl ∘ t) := by
  refine ⟨Sum.map_injective.mpr ⟨p.inj, Function.injective_id⟩, Sum.inl_injective.comp p.fresh, ?_, ?_⟩
  · rintro (i|i) j
    · exact fun h => p.sep _ _ (Sum.inl.inj h)
    · exact Sum.inr_ne_inl
  · rintro (k|k)
    · rcases p.cover k with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact .inl ⟨.inl i,rfl⟩
      · exact .inr ⟨i,rfl⟩
    · exact .inl ⟨.inr k,rfl⟩

theorem right (p : Parts r t) (L : Type) :
    Parts (Sum.map (id : L → L) r) (Sum.inr ∘ t) := by
  refine ⟨Sum.map_injective.mpr ⟨Function.injective_id, p.inj⟩, Sum.inr_injective.comp p.fresh, ?_, ?_⟩
  · rintro (i|i) j
    · exact Sum.inl_ne_inr
    · exact fun h => p.sep _ _ (Sum.inr.inj h)
  · rintro (k|k)
    · exact .inl ⟨.inl k,rfl⟩
    · rcases p.cover k with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact .inl ⟨.inr i,rfl⟩
      · exact .inr ⟨i,rfl⟩

def extra (p : Parts r t) : N ≃ {k // k ∉ Set.range r} :=
  Equiv.ofBijective (fun j => ⟨t j, by rintro ⟨i,h⟩; exact p.sep i j h⟩)
    ⟨fun _ _ h => p.fresh (congrArg Subtype.val h), fun k => by
      rcases p.cover k.1 with h | ⟨j,h⟩
      · exact (k.2 h).elim
      · exact ⟨j,Subtype.ext h⟩⟩

theorem rename {u : M → K} (p : Parts r t) (q : Parts r u) :
    ∃ σ : N ≃ M, ∀ j, u (σ j) = t j :=
  ⟨p.extra.trans q.extra.symm, fun j => congrArg Subtype.val
    (q.extra.apply_symm_apply (p.extra j))⟩
end Parts

section
variable {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''}
  {S : Set F.V} {T : Set G.V} {U : Set H.V} [Fintype N] [Fintype M]
  {a : Frame R A F J} {b : Frame R B G K} {c : Frame R C H L}
  {r : J → K} {s : K → L}
  {f : StepData R Y Y' A B F.V G.V S T F G N}
  {g : StepData R Y' Y'' B C G.V H.V T U G H M}

/-- A coordinate description of one linear step, including the old and new seed labels. -/
def Tracks (a : Frame R A F J) (b : Frame R B G K) (r : J → K)
    (f : StepData R Y Y' A B F.V G.V S T F G N) : Prop :=
  (∀ x v, f.g (x,v) = f.obsEquiv (x,v)) ∧
  (∀ i, b.atom (r i) = moveSeed f.e (a.atom i)) ∧
  (∀ x v i, b.read (f.obsEquiv (x,v)) (r i) = a.read x i) ∧
  ∃ t : N → K, Parts r t ∧ (∀ j, b.atom (t j) = f.seed j) ∧
    (∀ x v j, b.read (f.obsEquiv (x,v)) (t j) = pack (v j))

theorem Tracks.comp (hf : Tracks a b r f) (hg : Tracks b c s g) :
    Tracks a c (s ∘ r) (f.comp g) := by
  obtain ⟨lf,af,of',t,p,tf,vf⟩ := hf
  obtain ⟨lg,ag,og,u,q,tg,vg⟩ := hg
  refine ⟨?_, ?_, ?_, _, p.comp q, ?_, ?_⟩
  · intro x v
    exact (lg (f.g (x,fun j => v (.inl j))) (fun j => v (.inr j))).trans
      (congrArg (fun y => g.obsEquiv (y,fun j => v (.inr j))) (lf x _))
  · intro i
    exact (ag (r i)).trans (congrArg (moveSeed g.e) (af i))
  · intro x v i
    exact (og (f.obsEquiv (x,fun j => v (.inl j))) (fun j => v (.inr j)) (r i)).trans (of' x _ i)
  · rintro (j|j)
    · exact (ag (t j)).trans (congrArg (moveSeed g.e) (tf j))
    · exact tg j
  · rintro x v (j|j)
    · exact (og (f.obsEquiv (x,fun j => v (.inl j))) (fun j => v (.inr j)) (t j)).trans (vf x _ j)
    · exact vg (f.obsEquiv (x,fun j => v (.inl j))) (fun j => v (.inr j)) j

theorem Tracks.timesRight (hf : Tracks a b r f) (c : Frame R C H L) (U : Set H.V)
    {I₁ I₂ : Type} {Z : MFSet I₁} {Z' : MFSet I₂}
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid) :
    Tracks (a.pair c) (b.pair c) (Sum.map r id)
      (timesRight f U H Z Z' ψ hψ) := by
  obtain ⟨lf,af,of',t,p,tf,vf⟩ := hf
  refine ⟨fun x v => Prod.ext (lf x.1 v) rfl, ?_, ?_, _, p.left L, ?_, ?_⟩
  · rintro (j|j)
    · exact congrArg (moveSeed (fun x : B => toLex (Sum.inl x : B ⊕ C))) (af j)
    · rfl
  · rintro x v (j|j)
    · exact of' x.1 v j
    · rfl
  · intro j
    exact congrArg (moveSeed (fun x : B => toLex (Sum.inl x : B ⊕ C))) (tf j)
  · exact fun x v j => vf x.1 v j

theorem Tracks.timesLeft (hf : Tracks a b r f) (c : Frame R C H L) (U : Set H.V)
    {I₁ I₂ : Type} {Z : MFSet I₁} {Z' : MFSet I₂}
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid) :
    Tracks (c.pair a) (c.pair b) (Sum.map id r)
      (timesLeft f U H Z Z' ψ hψ) := by
  obtain ⟨lf,af,of',t,p,tf,vf⟩ := hf
  refine ⟨fun x v => Prod.ext rfl (lf x.2 v), ?_, ?_, _, p.right L, ?_, ?_⟩
  · rintro (j|j)
    · rfl
    · exact congrArg (moveSeed (fun x : B => toLex (Sum.inr x : C ⊕ B))) (af j)
  · rintro x v (j|j)
    · rfl
    · exact of' x.2 v j
  · intro j
    exact congrArg (moveSeed (fun x : B => toLex (Sum.inr x : C ⊕ B))) (tf j)
  · exact fun x v j => vf x.2 v j

theorem tracksAssoc [LinearOrder A] [LinearOrder B] [LinearOrder C]
    (a : Frame R A F J) (b : Frame R B G K) (c : Frame R C H L)
    (S : Set F.V) (T : Set G.V) (U : Set H.V)
    (ψ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hψ : ψ.Valid) :
    Tracks ((a.pair b).pair c) (a.pair (b.pair c)) (Equiv.sumAssoc J K L)
      (assocData R S T U F G H Y Y' ψ hψ) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, Empty.elim, ⟨(Equiv.sumAssoc J K L).injective,
    fun j => j.elim, fun _ j => j.elim, fun k => .inl ((Equiv.sumAssoc J K L).surjective k)⟩,
    fun j => j.elim, fun _ _ j => j.elim⟩
  · rintro ((j|j)|j) <;> rfl
  · rintro x v ((j|j)|j) <;> rfl

theorem Tracks.matching {r' : J → K} {f' : StepData R Y Y' A B F.V G.V S T F G M}
    (hf : Tracks a b r f) (hf' : Tracks a b r' f') (he : ∀ i, r i = r' i)
    (hb : Function.Injective b.read) (hφ : f'.φ = f.φ) (he' : f'.e = f.e) :
    ∃ σ : N ≃ M, Matching R f f' σ := by
  obtain rfl := funext he
  obtain ⟨lf,_,of',t,p,tf,vf⟩ := hf
  obtain ⟨lg,_,og,u,q,tg,vg⟩ := hf'
  obtain ⟨σ,hσ⟩ := p.rename q
  have hv : ∀ (x : F.V) (v : (i : N) → (f.seed i).obs.V) (w : (i : M) → (f'.seed i).obs.V),
      (∀ i, HEq (w (σ i)) (v i)) → f'.obsEquiv (x,w) = f.obsEquiv (x,v) := by
    intro x v w h
    apply hb
    funext j
    rcases p.cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (og x w i).trans (of' x v i).symm
    · rw [vf, ← hσ i, vg]
      exact pack_heq (h i)
  refine ⟨σ,hφ,he',?_,?_,hv⟩
  · intro i
    rw [← tf, ← tg, hσ]
  · intro x v w h
    rw [lg,lf,hv x v w h]
end

end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

