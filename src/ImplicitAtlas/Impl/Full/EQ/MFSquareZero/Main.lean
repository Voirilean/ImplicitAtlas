import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductFace
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Specs.Full.EQ.MFSquareIncidence
import ImplicitAtlas.Impl.Full.EQ.MFOtherFacet.Main
import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Main

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFSquare
open Classical
open MFChainOps

variable {I : Type} (Y : MFSet I) (i : I)

noncomputable abbrev Flag := Σ s : Y.toFaceIndex.face i, Y.toFaceIndex.face (Y.child i s)

noncomputable def Good (f : Flag Y i) : Prop := Codim1 Y i f.1 ∧ Codim1 Y (Y.child i f.1) f.2

noncomputable def base (f : Flag Y i) := Y.parentFace i f.1 f.2

lemma base_le (f : Flag Y i) : base Y i f ≤ f.1 := by
  obtain ⟨e, he⟩ := (Y.valid.2 i f.1).2.2.1
  exact le_of_eq_of_le (he f.2).symm (e f.2).2

lemma dim_base (f : Flag Y i) :
    (Y.obj i).dim (base Y i f) = (Y.obj (Y.child i f.1)).dim f.2 :=
  (Y.valid.2 i f.1).2.2.2.2.1 f.2

lemma dims (f : Flag Y i) : Good Y i f ↔
    (Y.obj i).dim f.1 + 1 = (Y.obj i).topDim ∧
    (Y.obj i).dim (base Y i f) + 2 = (Y.obj i).topDim := by
  unfold Good Codim1
  rw [topDim_child, topDim_child, dim_base]
  omega

lemma flag_ext {f g : Flag Y i} (hs : f.1 = g.1) (hu : base Y i f = base Y i g) : f = g := by
  rcases f with ⟨s,t⟩
  rcases g with ⟨r,v⟩
  change s = r at hs
  subst r
  obtain ⟨e, he⟩ := (Y.valid.2 i s).2.2.1
  exact congrArg (Sigma.mk s) (e.injective (Subtype.ext ((he t).trans (hu.trans (he v).symm))))

lemma partner (B : OtherFacet) (f : Flag Y i) (hf : Good Y i f) :
    ∃! g : Flag Y i, Good Y i g ∧ base Y i g = base Y i f ∧ g.1 ≠ f.1 := by
  obtain ⟨hs, hu⟩ := (dims Y i f).mp hf
  obtain ⟨r, ⟨hr, hd, hl⟩, huniq⟩ :=
    B (Y.obj i) (Y.valid.1 i) _ _ hu hs (base_le Y i f)
  obtain ⟨e, he⟩ := (Y.valid.2 i r).2.2.1
  let g : Flag Y i := ⟨r, e.symm ⟨base Y i f, hl⟩⟩
  have hg : base Y i g = base Y i f := by
    change Y.parentFace i r _ = _
    rw [← he, e.apply_symm_apply]
  refine ⟨g, ⟨(dims Y i g).mpr ⟨hd, by rw [hg]; exact hu⟩, hg, hr⟩, ?_⟩
  rintro w ⟨hw,hb,hn⟩
  exact flag_ext Y i (huniq w.1 ⟨hn, ((dims Y i w).mp hw).1, hb ▸ base_le Y i w⟩)
    (hb.trans hg.symm)

lemma face_gen (s : Y.toFaceIndex.face i) (h : Codim1 Y i s)
    (o : Orientation (Y.obj i).carrier) :
    ∃ p, IsFaceOrientation (Y.incl i s) o p ∧
      faceOr Y.toFaceIndex i s (OrMod.gen o) = OrMod.gen p := by
  choose T hT hTu using fun o => MFWellPosed.Face.proved Y i s h o
  have hneg : ∀ o, T (-o) = -T o := fun o =>
    (hTu (-o) _ (isFaceOrientation_neg (hT o))).symm
  refine ⟨T o, hT o, ?_⟩
  unfold faceOr
  rw [specLinearMap_eq_orLift _ T hneg hT hTu, orLift_gen]

variable {P : Type} [AddCommGroup P]
  (F : ∀ j : I, C(Y.toFaceIndex.cell j, Y.toFaceIndex.cell i) → MFOr Y.toFaceIndex j →ₗ[ℤ] P)
  (o : Orientation (Y.obj i).carrier)

noncomputable def inc (s : Y.toFaceIndex.face i) :
    C(Y.toFaceIndex.cell (Y.child i s), Y.toFaceIndex.cell i) :=
  ⟨Y.incl i s, incl_continuous Y i s⟩

noncomputable def weight (f : Flag Y i) : P :=
  F _ ((inc Y i f.1).comp (inc Y _ f.2))
    (faceOr Y.toFaceIndex _ f.2 (faceOr Y.toFaceIndex i f.1 (OrMod.gen o)))

noncomputable abbrev OrAt (j : I) := Orientation (Y.obj j).carrier

lemma transportWeight (s u : Y.toFaceIndex.face i) (t : Y.toFaceIndex.face (Y.child i s))
    (j : I) (h : j = Y.child i u) (a : C(Y.toFaceIndex.cell j, Y.toFaceIndex.cell (Y.child i s)))
    (ha : ∃ σ, IsFaceIdentification (Y.obj (Y.child i s)) (Y.obj j) t a σ)
    (hc : ∀ x, Y.incl i s (a x) = Y.incl i u (cast (congrArg Y.toFaceIndex.cell h) x))
    (os : OrAt Y (Y.child i s)) (p : OrAt Y j) (hp : IsFaceOrientation a os p) :
    ∃ (b : Y.toFaceIndex.cell (Y.child i u) → Y.toFaceIndex.cell (Y.child i s))
      (q : OrAt Y (Y.child i u)),
      (∃ σ, IsFaceIdentification (Y.obj (Y.child i s)) (Y.obj (Y.child i u)) t b σ) ∧
      (∀ x, Y.incl i s (b x) = Y.incl i u x) ∧ IsFaceOrientation b os q ∧
      F j ((inc Y i s).comp a) (OrMod.gen p) = F _ (inc Y i u) (OrMod.gen q) := by
  subst j
  refine ⟨a, p, ha, hc, hp, ?_⟩
  rw [show (inc Y i s).comp a = inc Y i u from ContinuousMap.ext hc]

lemma realize (f : Flag Y i) (hf : Good Y i f) (u : Y.toFaceIndex.face i)
    (hu : base Y i f = u) :
    ∃ (os : OrAt Y (Y.child i f.1))
      (b : Y.toFaceIndex.cell (Y.child i u) → Y.toFaceIndex.cell (Y.child i f.1))
      (q : OrAt Y (Y.child i u)),
      IsFaceOrientation (Y.incl i f.1) o os ∧
      (∃ σ, IsFaceIdentification (Y.obj (Y.child i f.1)) (Y.obj (Y.child i u)) f.2 b σ) ∧
      (∀ x, Y.incl i f.1 (b x) = Y.incl i u x) ∧ IsFaceOrientation b os q ∧
      weight Y i F o f = F _ (inc Y i u) (OrMod.gen q) := by
  subst u
  obtain ⟨os, hos, es⟩ := face_gen Y i f.1 hf.1 o
  obtain ⟨p, hp, ep⟩ := face_gen Y _ f.2 hf.2 os
  have h := Y.strict.2.1 i f.1 f.2
  obtain ⟨b,q,ha,hc,hq,eq⟩ := transportWeight Y i F f.1 (base Y i f) f.2 _ h
    (inc Y _ f.2) ⟨_, Y.valid.2 _ f.2⟩ (Y.strict.2.2.1 i f.1 f.2 h) os p hp
  refine ⟨os,b,q,hos,ha,hc,hq,?_⟩
  unfold weight
  rw [es, ep]
  exact eq

lemma cancel (C' : Opposite) (f g : Flag Y i) (hf : Good Y i f) (hg : Good Y i g)
    (hu : base Y i g = base Y i f) (hne : g.1 ≠ f.1) :
    weight Y i F o f + weight Y i F o g = 0 := by
  obtain ⟨os,a,p,hos,ha,hac,hp,ep⟩ := realize Y i F o f hf _ rfl
  obtain ⟨or',b,q,hor,hb,hbc,hq,eq⟩ := realize Y i F o g hg _ hu
  have h := C' Y i (base Y i f) f.1 g.1 hne.symm (base_le Y i f) (hu ▸ base_le Y i g)
    ((dims Y i f).mp hf).2 hf.1 hg.1 f.2 g.2 a b ha hb hac hbc o os or' p q hos hor hp hq
  rw [ep, eq, h, ← map_add, OrMod.gen_add_gen_neg, map_zero]

lemma sum_flags (B : OtherFacet) (C' : Opposite)
    [Fintype (Y.toFaceIndex.face i)] [∀ s, Fintype (Y.toFaceIndex.face (Y.child i s))] :
    (∑ s : Y.toFaceIndex.face i, if Codim1 Y i s then
      ∑ t : Y.toFaceIndex.face (Y.child i s), if Codim1 Y (Y.child i s) t then
        weight Y i F o ⟨s,t⟩ else 0 else 0) = 0 := by
  let T : Finset (Flag Y i) := Finset.univ.sigma fun s =>
    (Finset.univ : Finset (Y.toFaceIndex.face (Y.child i s)))
  let S := T.filter (Good Y i)
  have mem : ∀ f, f ∈ S ↔ Good Y i f := by
    intro f
    simp only [S, T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]
  suffices H : ∑ f ∈ S, weight Y i F o f = 0 by
    refine Eq.trans ?_ H
    unfold S T
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : Codim1 Y i s
    · simp only [Good, hs, if_true, true_and]
    · simp only [Good, hs, if_false, false_and, Finset.sum_const_zero]
  choose g hg huniq using fun f (hf : f ∈ S) => partner Y i B f ((mem f).mp hf)
  have gm : ∀ f hf, g f hf ∈ S := fun f hf => (mem _).mpr (hg f hf).1
  refine Finset.sum_involution g (fun f hf => cancel Y i F o C' f (g f hf) ((mem f).mp hf)
    (hg f hf).1 (hg f hf).2.1 (hg f hf).2.2)
    (fun f hf _ h => (hg f hf).2.2 (congrArg Sigma.fst h)) gm ?_
  exact fun f hf => (huniq _ (gm f hf) f
    ⟨(mem _).mp hf, (hg f hf).2.1.symm, (hg f hf).2.2.symm⟩).symm

variable {X : Type} [TopologicalSpace X]

noncomputable def pure (n : ℕ) (f : C(Y.toFaceIndex.cell i, X)) :
    MFOr Y.toFaceIndex i →ₗ[ℤ] mfChain Y.toFaceIndex X n :=
  if h : (Y.obj i).topDim = n then
    DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1)
      ⟨⟨i,f⟩, h⟩
  else 0

lemma diff_pure (n : ℕ) (f : C(Y.toFaceIndex.cell i, X)) (x : MFOr Y.toFaceIndex i)
    [Fintype (Y.toFaceIndex.face i)] :
    mfDiff Y.toFaceIndex X n (pure Y i (n+1) f x) =
      ∑ s : Y.toFaceIndex.face i, if Codim1 Y i s then
        pure Y (Y.child i s) n (f.comp (inc Y i s)) (faceOr Y.toFaceIndex i s x)
        else 0 := by
  unfold pure
  by_cases hd : (Y.obj i).topDim = n + 1
  · rw [dif_pos hd]
    unfold mfDiff
    rw [DirectSum.toModule_lof]
    unfold mfDiffGen
    rw [finsum_eq_sum_of_fintype]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : Codim1 Y i s
    · have hc : (Y.obj (Y.child i s)).topDim + 1 = (Y.obj i).topDim ∧
          Continuous (restrictCell Y.toFaceIndex i s f) := ⟨h, (f.comp (inc Y i s)).continuous⟩
      have hn := Nat.succ.inj (hc.1.trans hd)
      rw [if_pos h, dif_pos hn, dif_pos hc]
      rfl
    · rw [if_neg h, dif_neg (fun hc => h hc.1)]
      rfl
  · rw [dif_neg hd, LinearMap.zero_apply, map_zero]
    refine (Finset.sum_eq_zero fun s _ => ?_).symm
    by_cases h : Codim1 Y i s
    · rw [if_pos h, dif_neg (fun hn => hd ((Eq.symm h).trans (congrArg Nat.succ hn)))]
      rfl
    · rw [if_neg h]

theorem ordinary_of (B : OtherFacet) (C' : Opposite) : MFSquareZero := by
  intro J Z W inst n
  refine DirectSum.linearMap_ext ℤ fun g => orMod_hom_ext _ _ fun ε => ?_
  rcases g with ⟨⟨j,f⟩,hd⟩
  letI : Fintype (Z.toFaceIndex.face j) := Fintype.ofFinite _
  letI : ∀ s, Fintype (Z.toFaceIndex.face (Z.child j s)) := fun _ => Fintype.ofFinite _
  have h := sum_flags Z j (fun k a => pure Z k n (f.comp a)) ε B C'
  suffices e : mfDiff Z.toFaceIndex W n
      (mfDiff Z.toFaceIndex W (n+1) (pure Z j (n+2) f (OrMod.gen ε))) = 0 by
    unfold pure at e
    rw [dif_pos hd] at e
    exact e
  rw [diff_pure, map_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : Codim1 Z j s
  · rw [if_pos hs, if_pos hs, diff_pure]
    rfl
  · rw [if_neg hs, if_neg hs, map_zero]

noncomputable def restrictAug {A : Type} (g : AugmentedGen Y A X) (j : I)
    (a : C(Y.toFaceIndex.cell j, Y.toFaceIndex.cell g.i)) : AugmentedGen Y A X where
  i := j
  k := g.k
  f := fun z => g.f (a z.1, z.2)
  cont := g.cont.comp ((a.continuous.comp continuous_fst).prod_mk continuous_snd)

theorem augmented_of (B : OtherFacet) (C' : Opposite) (A X : Type) [TopologicalSpace X]
    (n : ℕ) : (augmentedDiff Y A X n).comp (augmentedDiff Y A X (n+1)) = 0 := by
  refine DirectSum.linearMap_ext ℤ fun g => orMod_hom_ext _ _ fun ε => ?_
  letI : Fintype (Y.toFaceIndex.face g.1.i) := Fintype.ofFinite _
  letI : ∀ s, Fintype (Y.toFaceIndex.face (Y.child g.1.i s)) := fun _ => Fintype.ofFinite _
  have h := sum_flags Y g.1.i (fun k a => augGen n (restrictAug Y g.1 k a)) ε B C'
  suffices e : augmentedDiff Y A X n
      (augmentedDiff Y A X (n+1) (augGen (n+2) g.1 (OrMod.gen ε))) = 0 by
    rw [augGen_of_degree g.2] at e
    exact e
  rw [augmentedDiff_augGen, map_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : Codim1 Y g.1.i s
  · letI : Fintype (Y.toFaceIndex.face (vface g.1 s).i) := Fintype.ofFinite _
    rw [if_pos hs, if_pos hs, augmentedDiff_augGen]
    rfl
  · rw [if_neg hs, if_neg hs, map_zero]


/-- Defs. 8.7.2–8.7.3 and §8.7.3, vertical boundary only.
The two incidence inputs are independent. No saturation assumption is used. -/
theorem reduction (B : OtherFacet) (C' : Opposite) :
    MFSquareZero ∧
    (∀ {J : Type} (Z : MFSet J) (A X : Type) [TopologicalSpace X] (n : ℕ),
      (augmentedDiff Z A X n).comp (augmentedDiff Z A X (n + 1)) = 0) :=
  ⟨ordinary_of B C', fun {_J} Z A X _ n => augmented_of Z B C' A X n⟩

end ImplicitAtlas.Full.EQ.MFSquare

namespace ImplicitAtlas.Full.EQ.MFSquare

theorem mfSquareZero : MFSquareZero :=
  ordinary_of otherFacet opposite

theorem augmentedDiff_sq {I : Type} (Y : MFSet I) (A X : Type)
    [TopologicalSpace X] (n : ℕ) :
    (augmentedDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0 :=
  augmented_of Y otherFacet opposite A X n

end ImplicitAtlas.Full.EQ.MFSquare
