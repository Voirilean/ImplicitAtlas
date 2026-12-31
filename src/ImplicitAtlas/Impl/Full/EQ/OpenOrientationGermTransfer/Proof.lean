import ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer.Cycles

/-!
Pardon, Definitions 4.1.3, 7.2.6 and A.6.2. Germ comparisons descend in
commuting open squares. The horizontal map on the old charts is given
on the entire space, so it really maps the punctured pairs.
-/
open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.EQ.OpenOrientation
open ImplicitAtlas.Full.HA.Impl.LocalCross (mapsTo_punctured pointMap_comp pointCross_natural)

noncomputable section
namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer.Proof

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Read a class in an equal degree back into the chart line. -/
private theorem liftClass {X : Type} [TopologicalSpace X] {x : X} {n m : ℕ}
    {L : ModuleCat.{0} ℤ} (h : L = HA.pointH ℤ x m) (hn : n = m)
    (v : HA.pointH ℤ x n) : ∃ w : L, HEq v ((eqToHom h).hom w) := by
  subst hn h
  exact ⟨v, HEq.rfl⟩

/-- At nearby points no preassigned chart-line map is needed. -/
private theorem liftAt {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d m : ℤ}
    {A : GA.Atlas X ι d} {I : Finset ι} {B : GA.Atlas Y κ m} {J : Finset κ}
    (p : ChartPair A I B J) (hp : p.Open) {z : A.Regular I} {w : B.Regular J}
    (e : p.e z = w) (v : GA.chartLine A I z ℤ) :
    ∃ u : GA.chartLine B J w ℤ, p.At z w v u := by
  obtain ⟨he, hb, hv, hd, hn⟩ := hp
  by_cases h : z.val ∈ A.charts.bd I
  · have hw : w.val ∈ B.charts.bd J := e ▸ (hd z).1 h
    have eb : p.b ⟨z,h⟩ = ⟨w,hw⟩ := Subtype.ext ((hv ⟨z,h⟩).trans e)
    obtain ⟨u, hu⟩ := liftClass (GA.chartLine_of_bd B J w hw ℤ) (congrArg (· - 1) hn)
      (HA.pointMap ℤ _ _ _ p.b (mapsTo_punctured p.b hb.injective _ _ eb) (bdPart z h v))
    exact ⟨u, e, fun h' => (h' h).elim, fun _ => ⟨hw, fun _ => hu⟩⟩
  · have hw : w.val ∉ B.charts.bd J := e ▸ mt (hd z).2 h
    obtain ⟨u, hu⟩ := liftClass (GA.chartLine_of_not_bd B J w hw ℤ) hn
      (HA.pointMap ℤ _ _ _ p.e (mapsTo_punctured p.e he.injective _ _ e) (intPart z h v))
    exact ⟨u, e, fun _ => ⟨hw, fun _ => hu⟩, fun h' => (h h').elim⟩

/-- Factor through the open image, as in LocalCross.pointMap_bijective,
using the specified point-excision hypothesis. -/
private theorem point_inj (exc : HA.PointExcision ℤ) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] [T2Space V] (g : C(U,V)) (hg : Topology.IsOpenEmbedding g)
    (u : U) (v : V) (h : g u = v) (n : ℕ) (hm : Set.MapsTo g {u}ᶜ {v}ᶜ) :
    Function.Injective (HA.pointMap ℤ u v n g hm) := by
  subst h
  let W : Set V := Set.range g
  let e : U ≃ₜ W := Homeomorph.ofIsEmbedding g hg.isEmbedding
  have hu : g u ∈ W := ⟨u, rfl⟩
  let k : C(U,W) := ⟨e, e.continuous⟩
  let i : C(W,V) := ⟨Subtype.val, continuous_subtype_val⟩
  have hk : Set.MapsTo k {u}ᶜ {(⟨g u, hu⟩ : W)}ᶜ :=
    fun _ hw he => hw (hg.injective (congrArg Subtype.val he))
  have hi : Set.MapsTo i {(⟨g u, hu⟩ : W)}ᶜ {g u}ᶜ := fun _ hw he => hw (Subtype.ext he)
  have key : ∀ a, HA.pointMap ℤ u (g u) n g hm a =
      HA.pointInclusion ℤ W (g u) hu n (HA.pointHomeomorph ℤ e u n a) := fun a =>
    pointMap_comp ℤ u (⟨g u, hu⟩ : W) (g u) n k i hk hi a
  intro a b hab
  rw [key, key] at hab
  exact (HA.pointHomeomorph ℤ e u n).injective
    ((exc V W hg.isOpen_range (g u) hu n).1 hab)

/-- Cancellation only needs excision at the target. -/
private theorem descend (exc : HA.PointExcision ℤ) {U V S T : Type} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace S] [TopologicalSpace T] [T2Space T]
    (i : C(U,S)) (j : C(V,T)) (hi : Function.Injective i) (hj : Topology.IsOpenEmbedding j)
    (f : C(U,V)) (F : C(S,T)) (hF : Function.Injective F)
    (sq : ∀ z, j (f z) = F (i z)) (z : U) {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (hd : n = m) {a : HA.pointH ℤ z n} {b : HA.pointH ℤ (f z) m}
    {u : HA.pointH ℤ (i z) n'} {v : HA.pointH ℤ (F (i z)) m'}
    (ha : PushesTo i z (i z) a u) (hb : PushesTo j (f z) (F (i z)) b v)
    (H : PushesTo F (i z) (F (i z)) u v) : PushesTo f z (f z) a b := by
  intro hf
  subst n' m' m
  have hi' := mapsTo_punctured i hi z _ rfl
  have hj' := mapsTo_punctured j hj.injective _ _ (sq z)
  obtain rfl := (eq_of_heq (ha hi')).symm
  obtain rfl := (eq_of_heq (hb hj')).symm
  apply heq_of_eq
  apply point_inj exc j hj _ _ (sq z) _ hj'
  refine Eq.trans ?_ (eq_of_heq (H (mapsTo_punctured F hF _ _ rfl)))
  rw [← pointMap_comp, ← pointMap_comp]
  exact GA.UniversalIdent.pointMap_congr _ _ _ (ContinuousMap.ext sq) _ _ _

private theorem product_inj {U V S T : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace S] [TopologicalSpace T] {i : C(U,S)} {j : C(V,T)}
    (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective (ContinuousMap.prodMap i j) :=
  fun _ _ h => Prod.ext (hi (congrArg Prod.fst h)) (hj (congrArg Prod.snd h))

private theorem cross {U V S T : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace S] [TopologicalSpace T] (l : HA.RelativeShuffleLeibniz ℤ)
    (i : C(U,S)) (j : C(V,T)) (hi : Function.Injective i) (hj : Function.Injective j)
    (x : U) (y : V) {p q p' q' : ℕ} (hp : p = p') (hq : q = q')
    {a : HA.pointH ℤ x p} {b : HA.pointH ℤ y q}
    {u : HA.pointH ℤ (i x) p'} {v : HA.pointH ℤ (j y) q'}
    (ha : PushesTo i x (i x) a u) (hb : PushesTo j y (j y) b v) :
    PushesTo (ContinuousMap.prodMap i j) (x,y) (i x,j y)
      (HA.pointCrossBilinear ℤ l x y p q a b) (HA.pointCrossBilinear ℤ l (i x) (j y) p' q' u v) := by
  intro h
  subst p' q'
  have hi' := mapsTo_punctured i hi x _ rfl
  have hj' := mapsTo_punctured j hj y _ rfl
  obtain rfl := (eq_of_heq (ha hi')).symm
  obtain rfl := (eq_of_heq (hb hj')).symm
  exact heq_of_eq (pointCross_natural ℤ l x y (i x) (j y) i j hi' hj' h p q a b)

private theorem scale {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {f : C(U,V)} {x : U} {y : V} {n m : ℕ} (s : ℤ) (hn : n = m)
    {a : HA.pointH ℤ x n} {b : HA.pointH ℤ y m} (h : PushesTo f x y a b) :
    PushesTo f x y (s • a) (s • b) := by
  intro hf
  subst m
  obtain rfl := (eq_of_heq (h hf)).symm
  exact heq_of_eq (map_zsmul _ _ _)

private theorem pushTransfer (exc : HA.PointExcision ℤ) : PushTransfer := by
  intro X₁ Y₁ _ _ _ _ _ _ ι₁ κ₁ _ _ d₁ m₁ A₁ I₁ B₁ J₁ p₁
    X₂ Y₂ _ _ _ _ _ _ ι₂ κ₂ _ _ d₂ m₂ A₂ I₂ B₂ J₂ p₂
    f F y a b u v h₁ h₂ _ hF sq hd ha hb H
    K₁ k₁ c₁ r₁ K₂ k₂ c₂ r₂
  obtain ⟨C₁, R₁⟩ := push p₁ h₁ K₁ c₁
  obtain ⟨C₂, R₂⟩ := push p₂ h₂ K₂ c₂
  have H' := H (imageK p₁ K₁) (image_int p₁ h₁ K₁ ha.1 k₁) C₁ (R₁ ha r₁)
    (imageK p₂ K₂) (image_int p₂ h₂ K₂ hb.1 k₂) C₂ (R₂ hb r₂)
  filter_upwards [(p₁.e.continuous.tendsto y).eventually H'] with z hz
  intro m n i j a' b' ra rb
  obtain ⟨u', hu⟩ := liftAt p₁ h₁ (w := p₁.e z) rfl a'
  obtain ⟨v', hv⟩ := liftAt p₂ h₂ (sq z) b'
  obtain ⟨i', hi⟩ := hu.2.1 i
  obtain ⟨j', hj⟩ := hv.2.1 j
  have P := hz (image_mem p₁ (K := K₁) hu.1 m) (image_mem p₂ (K := K₂) hv.1 n)
    i' j' u' v' (R₁ hu ra) (R₂ hv rb)
  exact descend exc p₁.e p₂.e h₁.1.injective h₂.1 f F hF sq z
    h₁.2.2.2.2 h₂.2.2.2.2 hd hi hj P

private theorem boundaryTransfer (exc : HA.PointExcision ℤ) : BoundaryTransfer := by
  intro X₁ Y₁ _ _ _ _ _ _ ι₁ κ₁ _ _ d₁ m₁ A₁ I₁ B₁ J₁ p₁
    X₂ Y₂ _ _ _ _ _ _ ι₂ κ₂ _ _ d₂ m₂ A₂ I₂ B₂ J₂ p₂
    f F y a b u v h₁ h₂ _ hF sq hd ha hb H
    K₁ k₁ c₁ r₁ K₂ k₂ c₂ r₂
  obtain ⟨C₁, R₁⟩ := push p₁ h₁ K₁ c₁
  obtain ⟨C₂, R₂⟩ := push p₂ h₂ K₂ c₂
  have H' := H (imageK p₁ K₁) (image_int p₁ h₁ K₁ ha.1 k₁) C₁ (R₁ ha r₁)
    (imageK p₂ K₂) (image_int p₂ h₂ K₂ hb.1 k₂) C₂ (R₂ hb r₂)
  filter_upwards [(p₁.e.continuous.tendsto y).eventually H'] with z hz
  intro m n i a' b' ra rb
  have sqv : p₂.e (f z).val = (F (p₁.e z)).val :=
    (h₂.2.2.1 (f z)).symm.trans (congrArg Subtype.val (sq z))
  obtain ⟨u', hu⟩ := liftAt p₁ h₁ (w := p₁.e z) rfl a'
  obtain ⟨v', hv⟩ := liftAt p₂ h₂ sqv b'
  obtain ⟨i', hi⟩ := hu.2.1 i
  obtain ⟨_, hj⟩ := hv.2.2 (f z).property
  have P := hz (image_mem p₁ (K := K₁) hu.1 m) (image_mem p₂ (K := K₂) hv.1 n)
    i' u' v' (R₁ hu ra) (R₂ hv rb)
  exact descend exc p₁.e p₂.b h₁.1.injective h₂.2.1 f F hF sq z
    h₁.2.2.2.2 (congrArg (· - 1) h₂.2.2.2.2) hd hi hj P

private theorem productTransfer (exc : HA.PointExcision ℤ) : ProductTransfer := by
  intro X₁ Y₁ _ _ _ _ _ _ ι₁ κ₁ _ _ d₁ m₁ A₁ I₁ B₁ J₁ p₁
    X₂ Y₂ _ _ _ _ _ _ ι₂ κ₂ _ _ d₂ m₂ A₂ I₂ B₂ J₂ p₂
    X₃ Y₃ _ _ _ _ _ _ ι₃ κ₃ _ _ d₃ m₃ A₃ I₃ B₃ J₃ p₃
    l s f F x y a b c u v w h₁ h₂ h₃ _ hF sq hd ha hb hc H
    K₁ k₁ c₁ r₁ K₂ k₂ c₂ r₂ K₃ k₃ c₃ r₃
  obtain ⟨C₁, R₁⟩ := push p₁ h₁ K₁ c₁
  obtain ⟨C₂, R₂⟩ := push p₂ h₂ K₂ c₂
  obtain ⟨C₃, R₃⟩ := push p₃ h₃ K₃ c₃
  have H' := H (imageK p₁ K₁) (image_int p₁ h₁ K₁ ha.1 k₁) C₁ (R₁ ha r₁)
    (imageK p₂ K₂) (image_int p₂ h₂ K₂ hb.1 k₂) C₂ (R₂ hb r₂)
    (imageK p₃ K₃) (image_int p₃ h₃ K₃ hc.1 k₃) C₃ (R₃ hc r₃)
  filter_upwards [((p₁.e.continuous.prodMap p₂.e.continuous).tendsto (x,y)).eventually H']
    with z hz
  intro m n o i j k a' b' c' ra rb rc
  obtain ⟨u', hu⟩ := liftAt p₁ h₁ (w := p₁.e z.1) rfl a'
  obtain ⟨v', hv⟩ := liftAt p₂ h₂ (w := p₂.e z.2) rfl b'
  obtain ⟨w', hw⟩ := liftAt p₃ h₃ (sq z.1 z.2) c'
  obtain ⟨i', hi⟩ := hu.2.1 i
  obtain ⟨j', hj⟩ := hv.2.1 j
  obtain ⟨k', hk⟩ := hw.2.1 k
  have P := hz (image_mem p₁ (K := K₁) hu.1 m) (image_mem p₂ (K := K₂) hv.1 n)
    (image_mem p₃ (K := K₃) hw.1 o) i' j' k' u' v' w' (R₁ hu ra) (R₂ hv rb) (R₃ hw rc)
  exact descend exc (ContinuousMap.prodMap p₁.e p₂.e) p₃.e
    (product_inj h₁.1.injective h₂.1.injective) h₃.1 f F hF (fun t => sq t.1 t.2) z
    (congrArg₂ Nat.add h₁.2.2.2.2 h₂.2.2.2.2) h₃.2.2.2.2 hd
    (cross l p₁.e p₂.e h₁.1.injective h₂.1.injective z.1 z.2 h₁.2.2.2.2 h₂.2.2.2.2 hi hj)
    (scale s h₃.2.2.2.2 hk) P

/-- Transfer of all three chart-germ comparisons along open embeddings. -/
theorem proved : ImplicitAtlas.Full.EQ.OpenOrientation.GermTransfer :=
  fun exc => ⟨pushTransfer exc, boundaryTransfer exc, productTransfer exc⟩

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer.Proof
end
