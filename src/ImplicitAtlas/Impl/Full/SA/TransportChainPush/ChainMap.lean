import ImplicitAtlas.Impl.Full.SA.TransportChainPush.Boundary
import ImplicitAtlas.Impl.Full.SA.PullOrientationComp

/-! Pardon, Definition A.9.11, (A.9.9). Functorial pushforward on a single
partition nerve with local coefficients. We allow the coefficient of a
generator to be specified at any vertex of its simplex. -/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}

section
variable {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}

private theorem push_boundary_linear (u : TransportMap a F G) (p : ℕ) :
    (transportBoundary R G p).comp (transportPush R u (p+1)) =
      (transportPush R u p).comp (transportBoundary R F p) := by
  apply DirectSum.linearMap_ext R
  intro S
  exact LinearMap.ext fun x => (transportPush_boundary R u p S x).symm

/-- The defining choice is inhabited in every degree, including degree zero. -/
theorem transportChainMap_degree (u : TransportMap a F G) (n : ℤ) :
    (transportChainMap R u).f n = transportChainMapDegree R u n := by
  have ex : ∃ φ : transportComplex R F ⟶ transportComplex R G,
      ∀ i : ℤ, φ.f i = transportChainMapDegree R u i := by
    refine ⟨⟨transportChainMapDegree R u, ?_⟩, fun _ => rfl⟩
    intro i j hij
    change i + 1 = j at hij
    subst j
    match i with
    | .ofNat k =>
      rw [transportComplex_d_nonneg, transportComplex_d_nonneg, Limits.comp_zero, Limits.zero_comp]
    | .negSucc 0 =>
      rw [transportComplex_d_zero, transportComplex_d_zero]
      exact ModuleCat.hom_ext (push_boundary_linear R u 0)
    | .negSucc (k+1) =>
      rw [transportComplex_d_succ, transportComplex_d_succ]
      exact ModuleCat.hom_ext (push_boundary_linear R u (k+1))
  unfold transportChainMap
  rw [dif_pos ex]
  exact ex.choose_spec n

theorem transportChainMap_f (u : TransportMap a F G) (p : ℕ) :
    (transportChainMap R u).f (Int.negSucc p) = ModuleCat.ofHom (transportPush R u (p+1)) :=
  transportChainMap_degree R u (.negSucc p)

private def gen (F : NerveTransport R P) {p : ℕ} (S : nerveFaces P p)
    (t : ↥P.parts) (ht : t ∈ S.val) (x : ↥(F.fiber t)) : transportGroup R F p :=
  DirectSum.lof R (nerveFaces P p) (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S
    (transportEdge R F t (transportMin S) (by
      obtain ⟨z,hz⟩ := S.2.2
      exact ⟨z,hz _ ht,hz _ (transportMin_mem S)⟩) x)

private theorem gen_min (F : NerveTransport R P) {p : ℕ} (S : nerveFaces P p)
    (x : ↥(F.fiber (transportMin S))) :
    gen R F S (transportMin S) (transportMin_mem S) x =
      DirectSum.lof R (nerveFaces P p) (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x := by
  rw [gen, transportEdge_refl]

private theorem gen_congr (F : NerveTransport R P) {p : ℕ} {S T : nerveFaces P p}
    {s t : ↥P.parts} {hs : s ∈ S.val} {ht : t ∈ T.val} {x : ↥(F.fiber s)} {y : ↥(F.fiber t)}
    (e : S = T) (q : s = t) (h : x = (eqToHom (congrArg F.fiber q.symm)).hom y) :
    gen R F S s hs x = gen R F T t ht y := by
  subst T t
  rw [h]
  rfl

/-- Naturality moves the coefficient map to the specified vertex. The triangle
rule removes the intermediate minimum inside the image simplex. -/
private theorem push_gen (u : TransportMap a F G) {p : ℕ} (S : nerveFaces P p)
    (t : ↥P.parts) (ht : t ∈ S.val) (x : ↥(F.fiber t)) (ha : Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    transportPush R u p (gen R F S t ht x) =
      (pullSign a.vertex S.val : R) • gen R G (a.imageFace S ha) (a.vertex t)
        (imageFace_mem a S ha ⟨t,ht⟩) ((u.app t).hom x) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  obtain ⟨z,hz⟩ := (a.imageFace S ha).2.2
  have hz₁ := hz _ (imageFace_mem a S ha ⟨t,ht⟩)
  have hz₂ := hz _ (imageFace_mem a S ha ⟨_,transportMin_mem S⟩)
  have hz₃ := hz _ (transportMin_mem _)
  have hk : (closure t.val ∩ closure (transportMin S).val).Nonempty := by
    obtain ⟨y,hy⟩ := S.2.2
    exact ⟨y,hy _ ht,hy _ (transportMin_mem S)⟩
  have hn := congrArg ModuleCat.Hom.hom (u.naturality t (transportMin S) hk ⟨z,hz₁,hz₂⟩)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hn
  have he : (u.app (transportMin S)).hom (transportEdge R F t (transportMin S) hk x) =
      transportEdge R G (a.vertex t) (a.vertex (transportMin S)) ⟨z,hz₁,hz₂⟩ ((u.app t).hom x) :=
    LinearMap.congr_fun hn x
  unfold gen
  rw [transportPush_lof R u p S _ ha, transportPushCoefficient, LinearMap.comp_apply, he,
    ← transportEdge_triangle R G _ _ _ z hz₁ hz₂ hz₃]

end

private theorem gen_ext {F : NerveTransport R P} {G : NerveTransport R Q} {p : ℕ}
    {f g : transportGroup R F p →ₗ[R] transportGroup R G p}
    (h : ∀ (S : nerveFaces P p) (t : ↥P.parts) (ht : t ∈ S.val) (x : ↥(F.fiber t)),
      f (gen R F S t ht x) = g (gen R F S t ht x)) : f = g := by
  apply DirectSum.linearMap_ext R
  intro S
  apply LinearMap.ext
  intro x
  have e := h S _ (transportMin_mem S) x
  rw [gen_min] at e
  exact e

private theorem push_gen_zero {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) {p : ℕ} (S : nerveFaces P p)
    (t : ↥P.parts) (ht : t ∈ S.val) (x : ↥(F.fiber t)) (ha : ¬ Set.InjOn a.vertex S.val) :
    transportPush R u p (gen R F S t ht x) = 0 :=
  transportPush_collapsed R u p S _ ha

private theorem push_sign_congr {I J : Type} [LinearOrder I] [LinearOrder J]
    {f g : I → J} {S : Finset I} (h : Set.EqOn f g S) :
    pullSign f S = pullSign g S := by
  unfold pullSign inversions
  congr 2
  apply Finset.filter_congr
  intro pair hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  rw [h hx, h hy]

private theorem push_id {a : NerveArrow P P} {F : NerveTransport R P} (u : TransportMap a F F)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = eqToHom (congrArg F.fiber (h w hw).symm)) (p : ℕ) :
    transportPush R u p = LinearMap.id := by
  letI := nerveOrder P
  apply gen_ext R
  intro S t ht x
  have he : Set.EqOn a.vertex id S.val := fun z hz => h z (NerveArrow.actual_vertex S z hz)
  have ha : Set.InjOn a.vertex S.val :=
    fun _ hi _ hj e => (he hi).symm.trans (e.trans (he hj))
  have e : a.imageFace S ha = S := Subtype.ext ((Finset.image_congr he).trans Finset.image_id)
  rw [push_gen R u S t ht x ha, push_sign_congr he, pullSign_identity, Int.cast_one, one_smul,
    LinearMap.id_apply]
  apply gen_congr R F e (he ht)
  rw [happ t (NerveArrow.actual_vertex S t ht)]
  rfl

private theorem push_agree {a b : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (v : TransportMap b F G)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = b.vertex w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = v.app w ≫ eqToHom (congrArg G.fiber (h w hw).symm)) (p : ℕ) :
    transportPush R u p = transportPush R v p := by
  letI := nerveOrder P
  letI := nerveOrder Q
  apply gen_ext R
  intro S t ht x
  have he : Set.EqOn a.vertex b.vertex S.val := fun z hz => h z (NerveArrow.actual_vertex S z hz)
  by_cases ha : Set.InjOn a.vertex S.val
  · have hb := ha.congr he
    have e : a.imageFace S ha = b.imageFace S hb := Subtype.ext (Finset.image_congr he)
    rw [push_gen R u S t ht x ha, push_gen R v S t ht x hb, push_sign_congr he]
    apply congrArg (fun y => (pullSign b.vertex S.val : R) • y)
    apply gen_congr R G e (he ht)
    rw [happ t (NerveArrow.actual_vertex S t ht)]
    rfl
  · have hb : ¬ Set.InjOn b.vertex S.val := fun k => ha (k.congr he.symm)
    rw [push_gen_zero R u S t ht x ha, push_gen_zero R v S t ht x hb]

private theorem push_comp {a : NerveArrow P Q} {b : NerveArrow Q U} {c : NerveArrow P U}
    {F : NerveTransport R P} {G : NerveTransport R Q} {H : NerveTransport R U}
    (u : TransportMap a F G) (v : TransportMap b G H) (w : TransportMap c F H)
    (h : ∀ x : ↥P.parts, x.val.Nonempty → c.vertex x = b.vertex (a.vertex x))
    (happ : ∀ (x : ↥P.parts) (hx : x.val.Nonempty),
      w.app x = u.app x ≫ v.app (a.vertex x) ≫ eqToHom (congrArg H.fiber (h x hx).symm))
    (p : ℕ) : transportPush R w p = (transportPush R v p).comp (transportPush R u p) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  letI := nerveOrder U
  apply gen_ext R
  intro S t ht x
  have he : Set.EqOn c.vertex (b.vertex ∘ a.vertex) S.val :=
    fun z hz => h z (NerveArrow.actual_vertex S z hz)
  rw [LinearMap.comp_apply]
  by_cases ha : Set.InjOn a.vertex S.val
  · rw [push_gen R u S t ht x ha, map_smul]
    by_cases hb : Set.InjOn b.vertex (a.imageFace S ha).val
    · have hk : Set.InjOn (b.vertex ∘ a.vertex) S.val :=
        hb.comp ha fun _ hx => Finset.mem_image_of_mem _ hx
      have hc := hk.congr he.symm
      have e : c.imageFace S hc = b.imageFace (a.imageFace S ha) hb :=
        Subtype.ext ((Finset.image_congr he).trans Finset.image_image.symm)
      have hs : pullSign c.vertex S.val =
          pullSign a.vertex S.val * pullSign b.vertex (a.imageFace S ha).val :=
        (push_sign_congr he).trans (pullSign_composite a.vertex b.vertex S.val hk)
      rw [push_gen R w S t ht x hc, push_gen R v _ _ _ _ hb, hs, Int.cast_mul, smul_smul]
      apply congrArg (fun y => ((pullSign a.vertex S.val : R) *
        (pullSign b.vertex (a.imageFace S ha).val : R)) • y)
      apply gen_congr R H e (he ht)
      rw [happ t (NerveArrow.actual_vertex S t ht)]
      rfl
    · have hc : ¬ Set.InjOn c.vertex S.val := by
        intro k
        apply hb
        intro i hi j hj hij
        change i ∈ S.val.image a.vertex at hi
        change j ∈ S.val.image a.vertex at hj
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
        exact congrArg a.vertex (k.congr he hl hm hij)
      rw [push_gen_zero R w S t ht x hc, push_gen_zero R v _ _ _ _ hb, smul_zero]
  · have hc : ¬ Set.InjOn c.vertex S.val :=
      fun k => ha fun _ hi _ hj e => k.congr he hi hj (congrArg b.vertex e)
    rw [push_gen_zero R w S t ht x hc, push_gen_zero R u S t ht x ha, map_zero]

theorem transportChainMap_id {a : NerveArrow P P} {F : NerveTransport R P} (u : TransportMap a F F)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = eqToHom (congrArg F.fiber (h w hw).symm)) :
    transportChainMap R u = 𝟙 (transportComplex R F) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.id_f, transportChainMap_degree]
  match i with
  | .negSucc p => exact ModuleCat.hom_ext (push_id R u h happ (p+1))
  | .ofNat 0 => exact ModuleCat.hom_ext (push_id R u h happ 0)
  | .ofNat (k+1) =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    letI := transportComplex_positive R F (.ofNat (k+1))
      (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
    exact Subsingleton.elim _ _

theorem transportChainMap_comp {a : NerveArrow P Q} {b : NerveArrow Q U} {c : NerveArrow P U}
    {F : NerveTransport R P} {G : NerveTransport R Q} {H : NerveTransport R U}
    (u : TransportMap a F G) (v : TransportMap b G H) (w : TransportMap c F H)
    (h : ∀ x : ↥P.parts, x.val.Nonempty → c.vertex x = b.vertex (a.vertex x))
    (happ : ∀ (x : ↥P.parts) (hx : x.val.Nonempty),
      w.app x = u.app x ≫ v.app (a.vertex x) ≫ eqToHom (congrArg H.fiber (h x hx).symm)) :
    transportChainMap R w = transportChainMap R u ≫ transportChainMap R v := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f, transportChainMap_degree]
  match i with
  | .negSucc p => exact ModuleCat.hom_ext (push_comp R u v w h happ (p+1))
  | .ofNat 0 => exact ModuleCat.hom_ext (push_comp R u v w h happ 0)
  | .ofNat (k+1) =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    letI := transportComplex_positive R H (.ofNat (k+1))
      (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
    exact Subsingleton.elim _ _

theorem transportChainMap_agree {a b : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (v : TransportMap b F G)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = b.vertex w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = v.app w ≫ eqToHom (congrArg G.fiber (h w hw).symm)) :
    transportChainMap R u = transportChainMap R v := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [transportChainMap_degree]
  match i with
  | .negSucc p => exact ModuleCat.hom_ext (push_agree R u v h happ (p+1))
  | .ofNat 0 => exact ModuleCat.hom_ext (push_agree R u v h happ 0)
  | .ofNat (k+1) =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    letI := transportComplex_positive R G (.ofNat (k+1))
      (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
    exact Subsingleton.elim _ _

end ImplicitAtlas.Full.SA
end
