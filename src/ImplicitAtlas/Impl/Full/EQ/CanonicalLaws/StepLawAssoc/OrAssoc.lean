import ImplicitAtlas.Impl.Full.EQ.MFProductOrient.Core
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.ProdCells

/-!
# Associativity of the product orientation

The product of orientations of three PL manifolds with cells does not depend on the bracketing:
the identification `(M1 × M2) × M3 ≅ M1 × (M2 × M3)` carries one product orientation to the other.
The two sides are compared through affine germs of product charts on a common open set of the
cube of a chart of the triple product.
-/

noncomputable section

open Set Filter Topology Classical
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc

open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFWellPosed.Product
open ImplicitAtlas.Full.EQ.MFProductOrient

variable {M1 M2 M3 : PLCellsData}

theorem isPLMap_of_affine {X : Type*} {a b : ℕ} {e : X → Euc a} {f : X → Euc b}
    (hP : IsCompactPolyhedron (range e)) (L : Euc a →ᵃ[ℝ] Euc b) (h : ∀ x, f x = L (e x)) :
    IsPLMap e f := by
  obtain ⟨T, hT⟩ := hP
  exact ⟨T, hT.subset, fun σ _ => ⟨L, fun x _ => h x⟩⟩

theorem isCompactPolyhedron_carrier_prod {M M' : PLCellsData}
    (h : IsCompactPolyhedron M.carrier) (h' : IsCompactPolyhedron M'.carrier) :
    IsCompactPolyhedron (M.prod M').carrier := by
  have e : (M.prod M').carrier = appendL M.amb M'.amb '' (M.carrier ×ˢ M'.carrier) := by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨(M.emb a, M'.emb b), ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
  rw [e]
  exact ImplicitAtlas.Full.EQ.MFCylHomotopy.isCompactPolyhedron_append h h'

theorem append_assoc_castVec {a b c : ℕ} (u : Euc a) (v : Euc b) (w : Euc c) :
    (Fin.append u (Fin.append v w) : Euc (a + (b + c))) =
      castVec (Nat.add_assoc a b c) (Fin.append (Fin.append u v) w) := by
  funext i
  simp [castVec, Fin.append_assoc]

/-- The re-bracketing of a triple product as a PL isomorphism. -/
def assocPL (h1 : M1.IsPLCells) (h2 : M2.IsPLCells) (h3 : M3.IsPLCells) :
    PLEquiv ((M1.prod M2).prod M3).emb (M1.prod (M2.prod M3)).emb where
  toEquiv := Equiv.prodAssoc _ _ _
  pl := by
    refine isPLMap_of_affine ?_
      (castE (Nat.add_assoc M1.amb M2.amb M3.amb)).toLinearMap.toAffineMap ?_
    · exact isCompactPolyhedron_carrier_prod (isCompactPolyhedron_carrier_prod
        (isPLManifold_carrier h1).1 (isPLManifold_carrier h2).1) (isPLManifold_carrier h3).1
    · rintro ⟨⟨a, b⟩, c⟩
      exact append_assoc_castVec (M1.emb a) (M2.emb b) (M3.emb c)
  pl_symm := by
    refine isPLMap_of_affine ?_
      (castE (Nat.add_assoc M1.amb M2.amb M3.amb)).symm.toLinearMap.toAffineMap ?_
    · exact isCompactPolyhedron_carrier_prod (isPLManifold_carrier h1).1
        (isCompactPolyhedron_carrier_prod (isPLManifold_carrier h2).1 (isPLManifold_carrier h3).1)
    · rintro ⟨a, b, c⟩
      exact ((congrArg (castE (Nat.add_assoc M1.amb M2.amb M3.amb)).symm
        (append_assoc_castVec (M1.emb a) (M2.emb b) (M3.emb c))).trans
        ((castE (Nat.add_assoc M1.amb M2.amb M3.amb)).symm_apply_apply
          (Fin.append (Fin.append (M1.emb a) (M2.emb b)) (M3.emb c)))).symm

theorem splitE_assoc {k a b c ab bc : ℕ} (h1 : k = a + bc) (h2 : bc = b + c) (h3 : k = ab + c)
    (h4 : ab = a + b) (u : Euc a) (v : Euc b) (w : Euc c) :
    (splitE h1).symm (u, (splitE h2).symm (v, w)) =
      (splitE h3).symm ((splitE h4).symm (u, v), w) := by
  subst h2 h4 h1
  change (Fin.append u (Fin.append v w) : Euc (a + (b + c))) =
    castVec h3.symm (Fin.append (Fin.append u v) w)
  funext i
  simp [castVec, Fin.append_assoc]

theorem det_splitE_prodMap {k a b : ℕ} (h : k = a + b) (f : Euc a →ₗ[ℝ] Euc a)
    (g : Euc b →ₗ[ℝ] Euc b) :
    LinearMap.det ((splitE h).symm.toLinearMap ∘ₗ (f.prodMap g) ∘ₗ (splitE h).toLinearMap) =
      LinearMap.det f * LinearMap.det g := by
  rw [← det_prodMap_euc]
  exact LinearMap.det_conj (f.prodMap g) (splitE h).symm

/-- The product of two affine self-maps of coordinate spaces. -/
def prodMapA {a b : ℕ} (f : Euc a →ᵃ[ℝ] Euc a) (g : Euc b →ᵃ[ℝ] Euc b) :
    Euc a × Euc b →ᵃ[ℝ] Euc a × Euc b where
  toFun w := (f w.1, g w.2)
  linear := f.linear.prodMap g.linear
  map_vadd' p v := Prod.ext (f.map_vadd p.1 v.1) (g.map_vadd p.2 v.2)

theorem exists_open_ambient (M : PLCellsData) (S : Set (Euc M.amb)) :
    ∃ Ω : Set (Euc M.amb), IsOpen Ω ∧ interior (M.emb ⁻¹' S) = M.emb ⁻¹' Ω := by
  obtain ⟨Ω, h, e⟩ := isOpen_induced_iff.1 (isOpen_interior (s := M.emb ⁻¹' S))
  exact ⟨Ω, h, e.symm⟩

theorem mem_of_interior_eq {M : PLCellsData} {S Ω : Set (Euc M.amb)}
    (e : interior (M.emb ⁻¹' S) = M.emb ⁻¹' Ω) (x : M.space) (hx : M.emb x ∈ Ω) :
    M.emb x ∈ S := by
  have h : x ∈ M.emb ⁻¹' Ω := hx
  rw [← e] at h
  exact interior_subset (s := M.emb ⁻¹' S) h

/-- The product orientation is associative. -/
theorem transport_assocPL (h1 : M1.IsPLCells) (h2 : M2.IsPLCells) (h3 : M3.IsPLCells)
    (h12 : (M1.prod M2).IsPLCells) (h23 : (M2.prod M3).IsPLCells)
    (o1 : Orientation M1.carrier) (o2 : Orientation M2.carrier) (o3 : Orientation M3.carrier)
    (o12 : Orientation (M1.prod M2).carrier) (P12 : IsProductOrientation o1 o2 o12)
    (o123 : Orientation ((M1.prod M2).prod M3).carrier) (P123 : IsProductOrientation o12 o3 o123)
    (o23 : Orientation (M2.prod M3).carrier) (P23 : IsProductOrientation o2 o3 o23)
    (o' : Orientation (M1.prod (M2.prod M3)).carrier) (P' : IsProductOrientation o1 o23 o') :
    transport (assocPL h1 h2 h3) (prod_emb_injective h12.1 h3.1)
      (prod_emb_injective h1.1 h23.1) o123 = o' := by
  refine ImplicitAtlas.Full.EQ.MFWellPosed.Product.orientation_ext fun c => ?_
  have hM : Function.Injective ((M1.prod M2).prod M3).emb := prod_emb_injective h12.1 h3.1
  have hM' : Function.Injective (M1.prod (M2.prod M3)).emb := prod_emb_injective h1.1 h23.1
  change o123.sign (pullChart (assocPL h1 h2 h3) hM hM' c) = o'.sign c
  set c' := pullChart (assocPL h1 h2 h3) hM hM' c with hc'
  obtain ⟨⟨a0, b0, d0⟩, hx0⟩ := exists_point (M := M1) (M' := M2.prod M3) c
    (openCube_subset_cube _ (half_mem_openCube c.k))
  -- charts around the base point and their domains seen in the ambient spaces
  have i1 := mem_interior_chartAt h1 a0
  have i2 := mem_interior_chartAt h2 b0
  have i3 := mem_interior_chartAt h3 d0
  have i12 := mem_interior_chartAt h12 (a0, b0)
  have i23 := mem_interior_chartAt h23 (b0, d0)
  generalize chartAt h1 a0 = c1 at i1
  generalize chartAt h2 b0 = c2 at i2
  generalize chartAt h3 d0 = c3 at i3
  generalize chartAt h12 (a0, b0) = c12 at i12
  generalize chartAt h23 (b0, d0) = c23 at i23
  obtain ⟨Ω1, hΩ1, e1⟩ := exists_open_ambient M1 c1.dom
  obtain ⟨Ω2, hΩ2, e2⟩ := exists_open_ambient M2 c2.dom
  obtain ⟨Ω3, hΩ3, e3⟩ := exists_open_ambient M3 c3.dom
  obtain ⟨Ω12, hΩ12, e12⟩ := exists_open_ambient (M1.prod M2) c12.dom
  obtain ⟨Ω23, hΩ23, e23⟩ := exists_open_ambient (M2.prod M3) c23.dom
  rw [e1] at i1
  rw [e2] at i2
  rw [e3] at i3
  rw [e12] at i12
  rw [e23] at i23
  set Ω : Set (Euc (M1.prod (M2.prod M3)).amb) :=
    π₁ M1 (M2.prod M3) ⁻¹' Ω1 ∩ π₂ M1 (M2.prod M3) ⁻¹' Ω23 ∩
    (fun v => π₁ M2 M3 (π₂ M1 (M2.prod M3) v)) ⁻¹' Ω2 ∩
    (fun v => π₂ M2 M3 (π₂ M1 (M2.prod M3) v)) ⁻¹' Ω3 ∩
    (fun v => appendL M1.amb M2.amb
      (π₁ M1 (M2.prod M3) v, π₁ M2 M3 (π₂ M1 (M2.prod M3) v))) ⁻¹' Ω12 with hΩdef
  have hcont : ∀ {m n : ℕ} (g : Euc m →ₗ[ℝ] Euc n), Continuous g :=
    fun g => g.continuous_of_finiteDimensional
  have hΩ : IsOpen Ω :=
    ((((hΩ1.preimage (hcont _)).inter (hΩ23.preimage (hcont _))).inter
      (hΩ2.preimage ((hcont _).comp (hcont _)))).inter
      (hΩ3.preimage ((hcont _).comp (hcont _)))).inter
      (hΩ12.preimage ((appendL M1.amb M2.amb).continuous_of_finiteDimensional.comp
        ((hcont _).prod_mk ((hcont _).comp (hcont _)))))
  set U : Set (Euc c.k) := openCube c.k ∩ cinv c ⁻¹' Ω with hUdef
  have hUo : IsOpen U := isOpen_openCube_cinv c hΩ
  have hint : ∀ y ∈ U, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y →
      M1.emb x.1 ∈ Ω1 ∧ (M2.prod M3).emb x.2 ∈ Ω23 ∧ M2.emb x.2.1 ∈ Ω2 ∧
        M3.emb x.2.2 ∈ Ω3 ∧ (M1.prod M2).emb (x.1, x.2.1) ∈ Ω12 := by
    intro y hy x hx
    have h := hy.2
    change cinv c y ∈ Ω at h
    rw [← hx] at h
    obtain ⟨⟨⟨⟨g1, g23⟩, g2⟩, g3⟩, g12⟩ := h
    have p1 : π₁ M1 (M2.prod M3) (pe M1 (M2.prod M3) x) = M1.emb x.1 :=
      π₁_pe (M := M1) (M' := M2.prod M3) x
    have p23 : π₂ M1 (M2.prod M3) (pe M1 (M2.prod M3) x) = (M2.prod M3).emb x.2 :=
      π₂_pe (M := M1) (M' := M2.prod M3) x
    have p2 : π₁ M2 M3 ((M2.prod M3).emb x.2) = M2.emb x.2.1 :=
      π₁_pe (M := M2) (M' := M3) x.2
    have p3 : π₂ M2 M3 ((M2.prod M3).emb x.2) = M3.emb x.2.2 :=
      π₂_pe (M := M2) (M' := M3) x.2
    simp only [mem_preimage] at g1 g23 g2 g3 g12
    rw [p1] at g1
    rw [p23] at g23
    rw [p23, p2] at g2
    rw [p23, p3] at g3
    rw [p1, p23, p2] at g12
    exact ⟨g1, g23, g2, g3, g12⟩
  have hy0 : (fun _ => (1 / 2 : ℝ)) ∈ U := by
    refine ⟨half_mem_openCube c.k, ?_⟩
    change cinv c (fun _ => (1 / 2 : ℝ)) ∈ Ω
    rw [← hx0]
    have p1 : π₁ M1 (M2.prod M3) (pe M1 (M2.prod M3) (a0, b0, d0)) = M1.emb a0 :=
      π₁_pe (M := M1) (M' := M2.prod M3) (a0, b0, d0)
    have p23 : π₂ M1 (M2.prod M3) (pe M1 (M2.prod M3) (a0, b0, d0)) =
        (M2.prod M3).emb (b0, d0) :=
      π₂_pe (M := M1) (M' := M2.prod M3) (a0, b0, d0)
    have p2 : π₁ M2 M3 ((M2.prod M3).emb (b0, d0)) = M2.emb b0 :=
      π₁_pe (M := M2) (M' := M3) (b0, d0)
    have p3 : π₂ M2 M3 ((M2.prod M3).emb (b0, d0)) = M3.emb d0 :=
      π₂_pe (M := M2) (M' := M3) (b0, d0)
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [mem_preimage]
    · rw [p1]; exact i1
    · rw [p23]; exact i23
    · rw [p23, p2]; exact i2
    · rw [p23, p3]; exact i3
    · rw [p1, p23, p2]; exact i12
  have kH : c.k = c1.k + c23.k := by
    rw [prod_k h1 h23 c, chart_k h1 c1, chart_k h23 c23]
  have kH' : c23.k = c2.k + c3.k := by
    rw [prod_k h2 h3 c23, chart_k h2 c2, chart_k h3 c3]
  have kG : c'.k = c12.k + c3.k := by
    rw [prod_k h12 h3 c', chart_k h12 c12, chart_k h3 c3]
  have kG' : c12.k = c1.k + c2.k := by
    rw [prod_k h1 h2 c12, chart_k h1 c1, chart_k h2 c2]
  -- the germ of `c` over charts of `M1` and `M2 × M3`
  have hOv : Over c c1 c23 U := fun y hy => by
    obtain ⟨x, hx⟩ := exists_point (M := M1) (M' := M2.prod M3) c (openCube_subset_cube _ hy.1)
    obtain ⟨g1, g23, -⟩ := hint y hy x hx
    exact ⟨x, hx, by rw [e1]; exact g1, by rw [e23]; exact g23⟩
  obtain ⟨K, hKc1, hKc2, hKW, hKL⟩ := exists_piece (M := M1) (M' := M2.prod M3) c c1 c23 kH
    hUo ⟨_, hy0⟩ inter_subset_left hOv
  have hx_of : ∀ y ∈ K.W, ∃ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y ∧ M1.emb x.1 ∈ Ω1 ∧ (M2.prod M3).emb x.2 ∈ Ω23 ∧
        M2.emb x.2.1 ∈ Ω2 ∧ M3.emb x.2.2 ∈ Ω3 ∧ (M1.prod M2).emb (x.1, x.2.1) ∈ Ω12 := by
    intro y hy
    obtain ⟨x, hx⟩ := exists_point (M := M1) (M' := M2.prod M3) c
      (openCube_subset_cube _ (K.sub hy))
    exact ⟨x, hx, hint y (hKW hy) x hx⟩
  have hKval : ∀ y ∈ K.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y →
      K.L y = (splitE kH).symm (c1.map (M1.emb x.1), c23.map ((M2.prod M3).emb x.2)) := by
    intro y hy x hx
    rw [← hKL hy, Fq_eq_qmap c c1 c23 kH hx]
    rfl
  have hfst : ∀ y ∈ K.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y → (splitE kH (K.L y)).1 = c1.map (M1.emb x.1) := by
    intro y hy x hx
    rw [hKval y hy x hx, LinearEquiv.apply_symm_apply]
  have hsnd : ∀ y ∈ K.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y →
      (splitE kH (K.L y)).2 = c23.map ((M2.prod M3).emb x.2) := by
    intro y hy x hx
    rw [hKval y hy x hx, LinearEquiv.apply_symm_apply]
  -- the germ of the chart of `M2 × M3`
  have hKo : IsOpen (K.L '' K.W) := by
    have hinj := K.linear_injective h1 h23
    have e : K.L '' K.W = affE K.L hinj '' K.W :=
      image_congr fun y _ => (affE_apply K.L hinj y).symm
    rw [e]
    exact isOpen_affE_image _ K.isOpen
  set O2 : Set (Euc c23.k) := (fun y => (splitE kH (K.L y)).2) '' K.W with hO2def
  have hO2 : IsOpen O2 := by
    have e : O2 = (fun w => (splitE kH w).2) '' (K.L '' K.W) := by
      rw [image_image]
    rw [e]
    exact (isOpenMap_snd.comp
      (splitE kH).toContinuousLinearEquiv.toHomeomorph.isOpenMap) _ hKo
  have hO2sub : O2 ⊆ openCube c23.k := by
    refine open_subset_openCube hO2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, -, g23, -⟩ := hx_of y hy
    change (splitE kH (K.L y)).2 ∈ cube c23.k
    rw [hsnd y hy x hx]
    exact cmap_mem_cube _ (mem_of_interior_eq e23 _ g23)
  have hpe23 : ∀ y ∈ K.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y → (M2.prod M3).emb x.2 ∈ Ω23 →
      pe M2 M3 x.2 = cinv c23 (splitE kH (K.L y)).2 := by
    intro y hy x hx g23
    rw [hsnd y hy x hx, cinv_cmap c23 (mem_of_interior_eq e23 _ g23)]
    rfl
  have hOv2 : Over c23 c2 c3 O2 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, -, g23, g2, g3, -⟩ := hx_of y hy
    exact ⟨x.2, hpe23 y hy x hx g23, by rw [e2]; exact g2, by rw [e3]; exact g3⟩
  obtain ⟨K2, hK2c1, hK2c2, hK2W, hK2L⟩ := exists_piece (M := M2) (M' := M3) c23 c2 c3 kH'
    hO2 (K.nonempty.image _) hO2sub hOv2
  set V : Set (Euc c.k) := K.W ∩ (fun y => (splitE kH (K.L y)).2) ⁻¹' K2.W with hVdef
  have hKc : Continuous fun y => (splitE kH (K.L y)).2 :=
    continuous_snd.comp ((splitE kH).toLinearMap.continuous_of_finiteDimensional.comp
      K.L.continuous_of_finiteDimensional)
  have hVo : IsOpen V := K.isOpen.inter (K2.isOpen.preimage hKc)
  have hVne : V.Nonempty := by
    obtain ⟨z, hz⟩ := K2.nonempty
    obtain ⟨y, hy, e⟩ := hK2W hz
    refine ⟨y, hy, ?_⟩
    change (splitE kH (K.L y)).2 ∈ K2.W
    rw [show (splitE kH (K.L y)).2 = z from e]
    exact hz
  have hVsub : V ⊆ openCube c.k := fun y hy => K.sub hy.1
  -- the germ of the pulled back chart over charts of `M1 × M2` and `M3`
  have hpt : ∀ y ∈ openCube c.k, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y →
      pe (M1.prod M2) M3 ((x.1, x.2.1), x.2.2) = cinv c' y := by
    intro y hy x hx
    change ((M1.prod M2).prod M3).emb ((x.1, x.2.1), x.2.2) = cinv c' y
    have hE : (assocPL h1 h2 h3).toEquiv ((x.1, x.2.1), x.2.2) = x := rfl
    have hmem : ((M1.prod M2).prod M3).emb ((x.1, x.2.1), x.2.2) ∈ c'.dom := by
      refine (emb_mem_pullChart (assocPL h1 h2 h3) hM hM' c _).2 ?_
      rw [hE]
      change pe M1 (M2.prod M3) x ∈ c.dom
      rw [hx]
      exact cinv_mem_dom c (openCube_subset_cube _ hy)
    have hmap : c'.map (((M1.prod M2).prod M3).emb ((x.1, x.2.1), x.2.2)) = y := by
      change (pullChart (assocPL h1 h2 h3) hM hM' c).map
        (((M1.prod M2).prod M3).emb ((x.1, x.2.1), x.2.2)) = y
      rw [pullChart_map, hE]
      change c.map (pe M1 (M2.prod M3) x) = y
      rw [hx]
      exact cmap_cinv c (openCube_subset_cube _ hy)
    exact ((congrArg (cinv c') hmap).symm.trans (cinv_cmap c' hmem)).symm
  have hOv3 : Over c' c12 c3 V := by
    intro y hy
    obtain ⟨x, hx, -, -, -, g3, g12⟩ := hx_of y hy.1
    exact ⟨((x.1, x.2.1), x.2.2), hpt y (hVsub hy) x hx, by rw [e12]; exact g12,
      by rw [e3]; exact g3⟩
  obtain ⟨G, hGc1, hGc2, hGW, hGL⟩ := exists_piece (M := M1.prod M2) (M' := M3) c' c12 c3 kG
    hVo hVne hVsub hOv3
  have hGval : ∀ y ∈ G.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y →
      G.L y = (splitE kG).symm
        (c12.map ((M1.prod M2).emb (x.1, x.2.1)), c3.map (M3.emb x.2.2)) := by
    intro y hy x hx
    rw [← hGL hy, Fq_eq_qmap c' c12 c3 kG (hpt y (hVsub (hGW hy)) x hx)]
    rfl
  have hfstG : ∀ y ∈ G.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y →
      (splitE kG (G.L y)).1 = c12.map ((M1.prod M2).emb (x.1, x.2.1)) := by
    intro y hy x hx
    rw [hGval y hy x hx, LinearEquiv.apply_symm_apply]
  have hsndG : ∀ y ∈ G.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y → (splitE kG (G.L y)).2 = c3.map (M3.emb x.2.2) := by
    intro y hy x hx
    rw [hGval y hy x hx, LinearEquiv.apply_symm_apply]
  -- the germ of the chart of `M1 × M2`
  have hGo : IsOpen (G.L '' G.W) := by
    have hinj := G.linear_injective h12 h3
    have e : G.L '' G.W = affE G.L hinj '' G.W :=
      image_congr fun y _ => (affE_apply G.L hinj y).symm
    rw [e]
    exact isOpen_affE_image _ G.isOpen
  set O4 : Set (Euc c12.k) := (fun y => (splitE kG (G.L y)).1) '' G.W with hO4def
  have hO4 : IsOpen O4 := by
    have e : O4 = (fun w => (splitE kG w).1) '' (G.L '' G.W) := by
      rw [image_image]
    rw [e]
    exact (isOpenMap_fst.comp
      (splitE kG).toContinuousLinearEquiv.toHomeomorph.isOpenMap) _ hGo
  have hO4sub : O4 ⊆ openCube c12.k := by
    refine open_subset_openCube hO4 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, -, -, -, -, g12⟩ := hx_of y (hGW hy).1
    change (splitE kG (G.L y)).1 ∈ cube c12.k
    rw [hfstG y hy x hx]
    exact cmap_mem_cube _ (mem_of_interior_eq e12 _ g12)
  have hpe12 : ∀ y ∈ G.W, ∀ x : M1.space × (M2.space × M3.space),
      pe M1 (M2.prod M3) x = cinv c y → (M1.prod M2).emb (x.1, x.2.1) ∈ Ω12 →
      pe M1 M2 (x.1, x.2.1) = cinv c12 (splitE kG (G.L y)).1 := by
    intro y hy x hx g12
    rw [hfstG y hy x hx, cinv_cmap c12 (mem_of_interior_eq e12 _ g12)]
    rfl
  have hOv4 : Over c12 c1 c2 O4 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, g1, -, g2, -, g12⟩ := hx_of y (hGW hy).1
    exact ⟨(x.1, x.2.1), hpe12 y hy x hx g12, by rw [e1]; exact g1, by rw [e2]; exact g2⟩
  obtain ⟨G2, hG2c1, hG2c2, hG2W, hG2L⟩ := exists_piece (M := M1) (M' := M2) c12 c1 c2 kG'
    hO4 (G.nonempty.image _) hO4sub hOv4
  set W : Set (Euc c.k) := G.W ∩ (fun y => (splitE kG (G.L y)).1) ⁻¹' G2.W with hWdef
  have hGc : Continuous fun y => (splitE kG (G.L y)).1 :=
    continuous_fst.comp ((splitE kG).toLinearMap.continuous_of_finiteDimensional.comp
      G.L.continuous_of_finiteDimensional)
  have hWo : IsOpen W := G.isOpen.inter (G2.isOpen.preimage hGc)
  have hWne : W.Nonempty := by
    obtain ⟨z, hz⟩ := G2.nonempty
    obtain ⟨y, hy, e⟩ := hG2W hz
    refine ⟨y, hy, ?_⟩
    change (splitE kG (G.L y)).1 ∈ G2.W
    rw [show (splitE kG (G.L y)).1 = z from e]
    exact hz
  -- the two composed germs agree
  let A : Euc c.k →ᵃ[ℝ] Euc c.k := (splitE kH).symm.toLinearMap.toAffineMap.comp
    ((prodMapA (AffineMap.id ℝ _) K2.L).comp
      ((splitE kH).toLinearMap.toAffineMap.comp K.L))
  let B : Euc c.k →ᵃ[ℝ] Euc c.k := (splitE kG).symm.toLinearMap.toAffineMap.comp
    ((prodMapA G2.L (AffineMap.id ℝ _)).comp
      ((splitE kG).toLinearMap.toAffineMap.comp G.L))
  have hAB : ∀ y ∈ W, A y = B y := by
    intro y hy
    have hyG : y ∈ G.W := hy.1
    have hyV : y ∈ V := hGW hyG
    have hyK : y ∈ K.W := hyV.1
    obtain ⟨x, hx, -, g23, -, -, g12⟩ := hx_of y hyK
    have hK2 : K2.L (splitE kH (K.L y)).2 =
        (splitE kH').symm (c2.map (M2.emb x.2.1), c3.map (M3.emb x.2.2)) := by
      have hz : (splitE kH (K.L y)).2 ∈ K2.W := hyV.2
      rw [← hK2L hz, Fq_eq_qmap c23 c2 c3 kH' (hpe23 y hyK x hx g23)]
      rfl
    have hG2 : G2.L (splitE kG (G.L y)).1 =
        (splitE kG').symm (c1.map (M1.emb x.1), c2.map (M2.emb x.2.1)) := by
      have hz : (splitE kG (G.L y)).1 ∈ G2.W := hy.2
      rw [← hG2L hz, Fq_eq_qmap c12 c1 c2 kG' (hpe12 y hyG x hx g12)]
      rfl
    change (splitE kH).symm ((splitE kH (K.L y)).1, K2.L (splitE kH (K.L y)).2) =
      (splitE kG).symm (G2.L (splitE kG (G.L y)).1, (splitE kG (G.L y)).2)
    rw [hK2, hG2, hfst y hyK x hx, hsndG y hyG x hx]
    exact splitE_assoc kH kH' kG kG' _ _ _
  have hlin : A.linear = B.linear := by
    obtain ⟨w0, hw0⟩ := hWne
    refine sub_eq_zero.1 (linear_eq_zero_of_open hWo hw0 (A.linear - B.linear) fun w hw => ?_)
    have hA := A.linearMap_vsub w w0
    have hB := B.linearMap_vsub w w0
    simp only [vsub_eq_sub] at hA hB
    rw [LinearMap.sub_apply, hA, hB, hAB w hw, hAB w0 hw0, sub_self]
  have dA : LinearMap.det A.linear =
      LinearMap.det K2.L.linear * LinearMap.det K.L.linear := by
    have e : A.linear = ((splitE kH).symm.toLinearMap ∘ₗ
        (LinearMap.id.prodMap K2.L.linear) ∘ₗ (splitE kH).toLinearMap) ∘ₗ K.L.linear :=
      LinearMap.ext fun _ => rfl
    rw [e, LinearMap.det_comp, det_splitE_prodMap, LinearMap.det_id, one_mul]
  have dB : LinearMap.det B.linear =
      LinearMap.det G2.L.linear * LinearMap.det G.L.linear := by
    have e : B.linear = ((splitE kG).symm.toLinearMap ∘ₗ
        (G2.L.linear.prodMap LinearMap.id) ∘ₗ (splitE kG).toLinearMap) ∘ₗ G.L.linear :=
      LinearMap.ext fun _ => rfl
    rw [e, LinearMap.det_comp, det_splitE_prodMap, LinearMap.det_id, mul_one]
    rfl
  have hdet : LinearMap.det K2.L.linear * LinearMap.det K.L.linear =
      LinearMap.det G2.L.linear * LinearMap.det G.L.linear := by
    rw [← dA, ← dB, hlin]
  have s1 := product_sign h1 h23 o1 o23 o' P' K
  have s2 := product_sign h2 h3 o2 o3 o23 P23 K2
  have s3 := product_sign h12 h3 o12 o3 o123 P123 G
  have s4 := product_sign h1 h2 o1 o2 o12 P12 G2
  unfold Germ.val at s1 s2 s3 s4
  rw [hKc1, hKc2] at s1
  rw [hK2c1, hK2c2] at s2
  rw [hGc1, hGc2] at s3
  rw [hG2c1, hG2c2] at s4
  rw [s3, s1, s4, s2]
  have hsg : signOf (LinearMap.det G2.L.linear) * signOf (LinearMap.det G.L.linear) =
      signOf (LinearMap.det K2.L.linear) * signOf (LinearMap.det K.L.linear) := by
    rw [← signOf_mul (G2.det_ne h1 h2) (G.det_ne h12 h3),
      ← signOf_mul (K2.det_ne h2 h3) (K.det_ne h1 h23), hdet]
  calc o1.sign c1 * o2.sign c2 * signOf (LinearMap.det G2.L.linear) * o3.sign c3 *
        signOf (LinearMap.det G.L.linear)
      = (o1.sign c1 * o2.sign c2 * o3.sign c3) *
          (signOf (LinearMap.det G2.L.linear) * signOf (LinearMap.det G.L.linear)) := by
        ac_rfl
    _ = (o1.sign c1 * o2.sign c2 * o3.sign c3) *
          (signOf (LinearMap.det K2.L.linear) * signOf (LinearMap.det K.L.linear)) := by
        rw [hsg]
    _ = o1.sign c1 * (o2.sign c2 * o3.sign c3 * signOf (LinearMap.det K2.L.linear)) *
          signOf (LinearMap.det K.L.linear) := by
        ac_rfl

/-- **Associativity of the product of orientation modules.** -/
theorem prodOr_assoc (h1 : M1.IsPLCells) (h2 : M2.IsPLCells) (h3 : M3.IsPLCells)
    (h12 : (M1.prod M2).IsPLCells) (h23 : (M2.prod M3).IsPLCells)
    (w1 : OrMod M1.carrier) (w2 : OrMod M2.carrier) (w3 : OrMod M3.carrier) :
    orLift (transport (assocPL h1 h2 h3) (prod_emb_injective h12.1 h3.1)
        (prod_emb_injective h1.1 h23.1)) (transport_neg _ _ _)
      (prodOr (M1.prod M2) M3 (prodOr M1 M2 (w1 ⊗ₜ w2) ⊗ₜ w3)) =
    prodOr M1 (M2.prod M3) (w1 ⊗ₜ prodOr M2 M3 (w2 ⊗ₜ w3)) := by
  have P : ProductOrientationWellPosed := @ImplicitAtlas.Full.EQ.MFWellPosed.Product.proved
  set f : (OrMod M1.carrier ⊗[ℤ] OrMod M2.carrier) ⊗[ℤ] OrMod M3.carrier →ₗ[ℤ]
      OrMod (M1.prod (M2.prod M3)).carrier :=
    (orLift (transport (assocPL h1 h2 h3) (prod_emb_injective h12.1 h3.1)
      (prod_emb_injective h1.1 h23.1)) (transport_neg _ _ _)).comp
      ((prodOr (M1.prod M2) M3).comp (TensorProduct.map (prodOr M1 M2) LinearMap.id)) with hf
  set g : (OrMod M1.carrier ⊗[ℤ] OrMod M2.carrier) ⊗[ℤ] OrMod M3.carrier →ₗ[ℤ]
      OrMod (M1.prod (M2.prod M3)).carrier :=
    (prodOr M1 (M2.prod M3)).comp ((TensorProduct.map LinearMap.id (prodOr M2 M3)).comp
      (TensorProduct.assoc ℤ _ _ _).toLinearMap) with hg
  suffices h : f = g from LinearMap.congr_fun h (w1 ⊗ₜ w2 ⊗ₜ w3)
  have key : TensorProduct.curry (TensorProduct.curry f) =
      TensorProduct.curry (TensorProduct.curry g) := by
    refine orMod_hom_ext _ _ fun o1 => ?_
    refine orMod_hom_ext _ _ fun o2 => ?_
    refine orMod_hom_ext _ _ fun o3 => ?_
    obtain ⟨o12, H12, -⟩ := P M1 M2 h1 h2 o1 o2
    obtain ⟨o23, H23, -⟩ := P M2 M3 h2 h3 o2 o3
    obtain ⟨o123, H123, -⟩ := P (M1.prod M2) M3 h12 h3 o12 o3
    obtain ⟨o', H', -⟩ := P M1 (M2.prod M3) h1 h23 o1 o23
    change orLift (transport (assocPL h1 h2 h3) (prod_emb_injective h12.1 h3.1)
        (prod_emb_injective h1.1 h23.1)) (transport_neg _ _ _)
        (prodOr (M1.prod M2) M3
          (prodOr M1 M2 (OrMod.gen o1 ⊗ₜ OrMod.gen o2) ⊗ₜ OrMod.gen o3)) =
      prodOr M1 (M2.prod M3)
        (OrMod.gen o1 ⊗ₜ prodOr M2 M3 (OrMod.gen o2 ⊗ₜ OrMod.gen o3))
    rw [prodOr_gen (P M1 M2 h1 h2) o1 o2 o12 H12, prodOr_gen (P M2 M3 h2 h3) o2 o3 o23 H23,
      prodOr_gen (P (M1.prod M2) M3 h12 h3) o12 o3 o123 H123,
      prodOr_gen (P M1 (M2.prod M3) h1 h23) o1 o23 o' H', orLift_gen,
      transport_assocPL h1 h2 h3 h12 h23 o1 o2 o3 o12 H12 o123 H123 o23 H23 o' H']
  exact TensorProduct.ext_threefold fun a b c =>
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun key a) b) c

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc
