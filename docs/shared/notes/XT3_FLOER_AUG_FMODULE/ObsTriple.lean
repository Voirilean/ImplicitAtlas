import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsFace
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleBlocks
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA VA VA.ExteriorDual CycleProduct AugmentedFlow Enlarge FaceObs ProdNatural
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

variable {α β γ ι κ μ : Type}
  [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
  {i : α ⊕ β → ι} {j : ι ⊕ γ → μ} {k : β ⊕ γ → κ} {l : α ⊕ κ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {U : GA.Labels.{0,0} ι} {W : GA.Labels.{0,0} κ} {T : GA.Labels.{0,0} μ}
  {Q₁ : GA.Labels.{0,0} (α ⊕ β)} {Q₂ : GA.Labels.{0,0} (ι ⊕ γ)}
  {Q₃ : GA.Labels.{0,0} (β ⊕ γ)} {Q₄ : GA.Labels.{0,0} (α ⊕ κ)}
  (hA : ∀ a, j (.inl (i (.inl a))) = l (.inl a))
  (hB : ∀ b, j (.inl (i (.inr b))) = l (.inr (k (.inl b))))
  (hC : ∀ c, j (.inr c) = l (.inr (k (.inr c))))

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

theorem tripleSign (x y z e r : ℕ) (a b : ℤ) (hb : (z : ℤ)-r=b) :
    HA.shiftSign R ((x : ℤ)*a) * HA.shiftSign R (((x+y+e : ℕ) : ℤ)*b) *
      (-1 : R) ^ (r*e+z*e) =
    HA.shiftSign R ((y : ℤ)*b) * HA.shiftSign R ((x : ℤ)*(a+b)) := by
  rw [← shift_pow, ← shift_add, ← shift_add, ← shift_add, ← hb]
  push_cast
  convert shift_double R ((y:ℤ)*(z-r)+(x:ℤ)*(a+(z-r))) ((z:ℤ)*e) using 2
  ring

include hA hB hC in
theorem obsTriple
    (su : Seeds R U) (sw : Seeds R W) (st : Seeds R T)
    (hu : Preserves R U T su st (j ∘ Sum.inl))
    (hw : Preserves R W T sw st (l ∘ Sum.inr))
    (hj : Function.Injective j) (hl : Function.Injective l)
    {a : HA.tensorCx (complex R L) (complex R M) ⟶ complex R Q₁}
    {a' : complex R Q₁ ⟶ complex R U}
    {b : HA.tensorCx (complex R U) (complex R N) ⟶ complex R Q₂}
    {b' : complex R Q₂ ⟶ complex R T}
    {c : HA.tensorCx (complex R M) (complex R N) ⟶ complex R Q₃}
    {c' : complex R Q₃ ⟶ complex R W}
    {d : HA.tensorCx (complex R L) (complex R W) ⟶ complex R Q₄}
    {d' : complex R Q₄ ⟶ complex R T}
    (ha : RepresentsCross R L M Q₁ a) (ha' : IsAdded R Q₁ U su i a')
    (hb : RepresentsCross R U N Q₂ b) (hb' : IsAdded R Q₂ T st j b')
    (hc : RepresentsCross R M N Q₃ c) (hc' : IsAdded R Q₃ W sw k c')
    (hd : RepresentsCross R L W Q₄ d) (hd' : IsAdded R Q₄ T st l d') :
    HA.tensorMap (a ≫ a') (𝟙 _) ≫ b ≫ b' =
      (assocIso (complex R L) (complex R M) (complex R N)).hom ≫
        HA.tensorMap (𝟙 _) (c ≫ c') ≫ d ≫ d' := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := evalPair R ha
  obtain ⟨a₅,a₆,a₇,a₈⟩ := evalExtra R su ha'
  obtain ⟨b₁,b₂,b₃,b₄⟩ := evalPair R hb
  obtain ⟨b₅,b₆,b₇,b₈⟩ := evalExtra R st hb'
  obtain ⟨c₁,c₂,c₃,c₄⟩ := evalPair R hc
  obtain ⟨c₅,c₆,c₇,c₈⟩ := evalExtra R sw hc'
  obtain ⟨d₁,d₂,d₃,d₄⟩ := evalPair R hd
  obtain ⟨d₅,d₆,d₇,d₈⟩ := evalExtra R st hd'
  have da : rank L + rank M = rank Q₁ := a₁.dim
  have da' : rank Q₁ + added U i = rank U := a₅.dim
  have db : rank U + rank N = rank Q₂ := b₁.dim
  have db' : rank Q₂ + added T j = rank T := b₅.dim
  have dc : rank M + rank N = rank Q₃ := c₁.dim
  have dc' : rank Q₃ + added W k = rank W := c₅.dim
  have dd : rank L + rank W = rank Q₄ := d₁.dim
  have dd' : rank Q₄ + added T l = rank T := d₅.dim
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  refine left_induction (A := complex R L) (B := complex R M) (C := complex R N)
    (P := fun w => ((HA.tensorMap (a ≫ a') (𝟙 _) ≫ b ≫ b').f n).hom w =
      (((assocIso (complex R L) (complex R M) (complex R N)).hom ≫
        HA.tensorMap (𝟙 _) (c ≫ c') ≫ d ≫ d').f n).hom w) ?_ ?_ ?_ w
  · simp only [map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  intro s t u h x y z
  change (b'.f n).hom ((b.f n).hom (HA.tensorMapAux (a ≫ a') (𝟙 _) n
      (HA.tensorIn _ _ n (s+t) u h (HA.tensorIn _ _ (s+t) s t rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z)))) =
    (d'.f n).hom ((d.f n).hom (HA.tensorMapAux (𝟙 _) (c ≫ c') n
      (fwdAux _ _ _ n (HA.tensorIn _ _ n (s+t) u h
        (HA.tensorIn _ _ (s+t) s t rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z)))))
  have hn : s+(t+u)=n := by omega
  rw [HA.tensorMapAux_in, fwdAux_gen _ _ _ n _ s t u (t+u) rfl h rfl hn,
    HA.tensorMapAux_in]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
  by_cases hx : (rank L : ℤ) - s < 0
  · have hx' : x = 0 := ConcreteCategory.congr_hom
      ((vectorMinus_zero R L Finset.univ s hx).eq_of_src (𝟙 _) 0) x
    simp only [hx', map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  obtain ⟨p,hp⟩ : ∃ p : ℕ, (rank L : ℤ) - p = s := ⟨((rank L : ℤ) - s).toNat, by omega⟩
  by_cases hy : (rank M : ℤ) - t < 0
  · have hy' : y = 0 := ConcreteCategory.congr_hom
      ((vectorMinus_zero R M Finset.univ t hy).eq_of_src (𝟙 _) 0) y
    simp only [hy', map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  obtain ⟨q,hq⟩ : ∃ q : ℕ, (rank M : ℤ) - q = t := ⟨((rank M : ℤ) - t).toNat, by omega⟩
  by_cases hz : (rank N : ℤ) - u < 0
  · have hz' : z = 0 := ConcreteCategory.congr_hom
      ((vectorMinus_zero R N Finset.univ u hz).eq_of_src (𝟙 _) 0) z
    simp only [hz', map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  obtain ⟨r,hr⟩ : ∃ r : ℕ, (rank N : ℤ) - r = u := ⟨((rank N : ℤ) - u).toNat, by omega⟩
  let m := p+q+added U i+r+added T j
  have em : p+(q+r+added W k)+added T l=m := by unfold m; omega
  have hm : (rank T : ℤ)-m=n := by unfold m; omega
  have d₁' : (rank Q₁ : ℤ) - (p+q : ℕ) = s+t := by omega
  have d₂' : (rank U : ℤ) - (p+q+added U i : ℕ) = s+t := by omega
  have d₃' : (rank Q₂ : ℤ) - (p+q+added U i+r : ℕ) = n := by omega
  have d₄' : (rank Q₃ : ℤ) - (q+r : ℕ) = t+u := by omega
  have d₅' : (rank W : ℤ) - (q+r+added W k : ℕ) = t+u := by omega
  have d₆' : (rank Q₄ : ℤ) - (p+(q+r+added W k) : ℕ) = n := by omega
  apply cv_injective R T Finset.univ n m hm
  rw [b₈ n _ m d₃' hm rfl, b₄ _ _ n h _ _ d₂' hr d₃', a₈ _ _ _ d₁' d₂' rfl,
    a₄ _ _ _ rfl _ _ hp hq d₁', d₈ n _ m d₆' hm em, d₄ _ _ n hn _ _ hp d₅' d₆',
    c₈ _ _ _ d₄' d₅' rfl, c₄ _ _ _ rfl _ _ hq hr d₄']
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have hs := tripleSign R (rank L) (rank M) (rank N) (added U i) r t u hr
  rw [da, da'] at hs
  refine scalar_eq R (Z := Tw R (V T) m (rank T)) _ _ _ _ ((-1 : R) ^ (r*added U i+rank N*added U i)) ?_ ?_
  · refine tripleBlocks R (L := L) (M := M) (N := N) (Q₁ := Q₁) (Q₂ := Q₂) (Q₃ := Q₃)
      (Q₄ := Q₄) (p := p) (q := q) (r := r) (n := m) hA hB hC su sw st hu hw hj hl
      a₁ a₅ b₁ b₅ c₁ c₅ d₁ d₅ a₂ a₆ b₂ b₆ c₂ c₆ d₂ d₆ ?_ rfl em
      (cv R L Finset.univ s p hp x) (cv R M Finset.univ t q hq y) (cv R N Finset.univ u r hr z)
    intro x y z e f g h same
    obtain ⟨w,we,wf,wg,wh⟩ := same
    rw [a₃,a₇,b₃,b₇,c₃,c₇,d₃,d₇]
    exact tripleValue hA hB hC a₂ a₆ b₂ b₆ c₂ c₆ d₂ d₆ x y z e f g h w we wf wg wh
  · exact (by convert hs using 1 <;> ring)

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
