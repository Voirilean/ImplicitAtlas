import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ProdComp
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 70000
variable (R : Type) [CommRing R]
variable {R}


def slot {U : Type} [PartialOrder U] [Fintype U] (T : HA.Diagram R U)
    {p : ℕ} (σ : HA.BarFlag U p) {I J : U}
    (hi : σ 0 = I) (hj : σ (Fin.last p) = J) (h : I ≤ J)
    (n : ℤ) (x : (T.obj I J h).X (n+p)) : (HA.totalDiagram T).X n := by
  subst I J
  exact HA.flagSumIn T p n (HA.flagIn T p (n+p) σ x)

theorem slot_eq {U : Type} [PartialOrder U] [Fintype U] (T : HA.Diagram R U)
    {p : ℕ} (σ : HA.BarFlag U p) {I J : U}
    (hi : σ 0 = I) (hj : σ (Fin.last p) = J) (h : I ≤ J)
    (n : ℤ) (x : (HA.flagValue T σ).X (n+p)) (y : (T.obj I J h).X (n+p)) (hxy : HEq x y) :
    HA.flagSumIn T p n (HA.flagIn T p (n+p) σ x) = slot T σ hi hj h n y := by
  subst I J
  exact congrArg (fun t => HA.flagSumIn T p n (HA.flagIn T p (n+p) σ t)) (eq_of_heq hxy)

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
  {p q : ℕ} (σ : HA.BarFlag (Finset ι) p) (τ : HA.BarFlag (Finset κ) q)
  (π : HA.LatticePath p q)

abbrev route :=
  pushFlag (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
    productIndex_strictMono (π.flag σ τ)

theorem route_lo : route σ τ π 0 = productIndex (σ 0) (τ 0) := by
  change productIndex (σ (π.pos 0).1) (τ (π.pos 0).2) = _
  rw [π.start]

theorem route_hi : route σ τ π (Fin.last (p+q)) = productIndex (σ (Fin.last p)) (τ (Fin.last q)) := by
  change productIndex (σ (π.pos (Fin.last (p+q))).1) (τ (π.pos (Fin.last (p+q))).2) = _
  rw [π.stop]


section
variable (F : HA.Diagram R (Finset ι)) (G : HA.Diagram R (Finset κ))
  (T : HA.Diagram R (Finset (ι ⊕ κ)))
  (u : HA.DiagramHom (F.tensor G)
    (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono T))

theorem raw_route {a b : Finset ι × Finset κ} (hab : a ≤ b)
    (ha : a = (σ 0,τ 0)) (hb : b = (σ (Fin.last p),τ (Fin.last q)))
    (he : HA.tensorCx (HA.flagValue F σ) (HA.flagValue G τ) = (F.tensor G).obj a b hab)
    (m : ℤ) (x : (HA.tensorCx (HA.flagValue F σ) (HA.flagValue G τ)).X m) :
    HEq (((u.app a b hab).f m).hom (((eqToHom he).f m).hom x))
      (((u.app (σ 0,τ 0) (σ (Fin.last p),τ (Fin.last q))
        ⟨σ.monotone (Fin.zero_le _),τ.monotone (Fin.zero_le _)⟩).f m).hom x) := by
  subst a b
  rfl

theorem route_diagram (z : HA.EZCommutes F G) (i j n : ℤ) (h : i+j=n)
    (x : (HA.flagValue F σ).X (i+p)) (y : (HA.flagValue G τ).X (j+q)) :
    ((HA.ezArrow z ≫ HA.totalMap u ≫
      reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
        productIndex_strictMono T).f n).hom
      (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i+p) σ x) ⊗ₜ[R]
          HA.flagSumIn G q j (HA.flagIn G q (j+q) τ y))) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      slot T (route σ τ π) (route_lo σ τ π) (route_hi σ τ π)
        (productIndex_mono (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))) n
        (((u.app (σ 0,τ 0) (σ (Fin.last p),τ (Fin.last q))
          ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩).f (n+(p+q:ℕ))).hom
          (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) (n+(p+q:ℕ)) (i+p) (j+q)
            (by omega) (x ⊗ₜ[R] y))) := by
  change reindexSum (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono T n
    (HA.flagSumMap u n (HA.ezMap F G n
      (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i+p) σ x) ⊗ₜ[R]
          HA.flagSumIn G q j (HA.flagIn G q (j+q) τ y))))) = _
  rw [_root_.ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar.ezMap_in F G n i j h p q σ τ x y]
  simp only [map_sum,map_smul,HA.flagSumMap_in,HA.flagColumnMap_in,reindexSum_in,reindexColumn_in]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [_root_.ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar.latticePath_embed_eq F G π σ τ]
  refine congrArg (fun w : (HA.totalDiagram T).X n =>
    (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) • w) ?_
  refine slot_eq T (route σ τ π) (route_lo σ τ π) (route_hi σ τ π) _ n _ _ ?_
  have lo : (π.flag σ τ) 0 = (σ 0,τ 0) := by
    change (σ (π.pos 0).1,τ (π.pos 0).2) = _
    rw [π.start]
  have hi : (π.flag σ τ) (Fin.last (p+q)) = (σ (Fin.last p),τ (Fin.last q)) := by
    change (σ (π.pos (Fin.last (p+q))).1,τ (π.pos (Fin.last (p+q))).2) = _
    rw [π.stop]
  exact raw_route σ τ F G T u _ lo hi _ _ _
theorem route_for
    (f : HA.tensorCx (HA.totalDiagram F) (HA.totalDiagram G) ⟶ HA.totalDiagram T)
    (μ : ∀ (a b : Finset ι × Finset κ) (h : a ≤ b),
       (F.tensor G).obj a b h ⟶
         T.obj (productIndex a.1 a.2) (productIndex b.1 b.2) (productIndex_mono h.1 h.2))
    (hyp : ∃ (z : HA.EZCommutes F G)
      (u : HA.DiagramHom (F.tensor G) (comapDiagram
        (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono T)),
      (∀ a b h, u.app a b h = μ a b h) ∧
        f = HA.ezArrow z ≫ HA.totalMap u ≫
          reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            productIndex_strictMono T)
    (i j n : ℤ) (h : i+j=n)
    (x : (HA.flagValue F σ).X (i+p)) (y : (HA.flagValue G τ).X (j+q))
    (land : HA.LatticePath p q → (T.obj (productIndex (σ 0) (τ 0)) (productIndex (σ (Fin.last p)) (τ (Fin.last q)))
        (productIndex_mono (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _)))).X (n+(p+q:ℕ)) → (HA.totalDiagram T).X n)
    (hl : ∀ π w, slot T (route σ τ π) (route_lo σ τ π) (route_hi σ τ π)
        (productIndex_mono (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))) n w =
      land π w) :
    (f.f n).hom
      (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i+p) σ x) ⊗ₜ[R]
          HA.flagSumIn G q j (HA.flagIn G q (j+q) τ y))) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      land π
        (((μ (σ 0,τ 0) (σ (Fin.last p),τ (Fin.last q))
          ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩).f (n+(p+q:ℕ))).hom
          (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) (n+(p+q:ℕ)) (i+p) (j+q)
            (by omega) (x ⊗ₜ[R] y))) := by
  obtain ⟨z,u,hu,he⟩ := hyp
  rw [he, route_diagram σ τ F G T u z i j n h x y]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hu,hl]
  rfl
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
