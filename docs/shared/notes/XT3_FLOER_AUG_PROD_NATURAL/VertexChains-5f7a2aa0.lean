import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Relay
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b c e : D.X.Strata X} {a' b' c' e' : D.X.Strata Y}
  (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)
  (h' : a' ≤ b') (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b')
  {I J : Finset (cornerIndex D A.index X b)} {K L : Finset (cornerIndex D A.index Y b')}
  (e₁ : I ⊆ J) (e₂ : K ⊆ L)

theorem vertex_square_chains (m k : ℤ) (p q : ℕ)
    (n n' : ℤ) (en : m-a.codim+p+(k-a'.codim+q)=n) (en' : m-c.codim+p+(k-c'.codim+q)=n')
    (et : n'=n+(((prodStratum D.X d a a').codim:ℤ)-(prodStratum D.X d c c').codim))
    (P₁ P₂ : ℕ)
    (hp : (A.atlas X b).baseStrata.dim ⟨a,h⟩ + (rank (A.atlas X b).atlas.lab:ℤ)-P₁=m-a.codim+p)
    (hq : (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ + (rank (A.atlas Y b').atlas.lab:ℤ)-P₂=k-a'.codim+q)
    (x : (partialCx R (closedA data X h) I J).X (m-a.codim+p))
    (y : (partialCx R (closedA data Y h') K L).X (k-a'.codim+q)) :
    HEq (coeff R X.vdim c.codim c'.codim m k q •
      vertex data d pin i i' (down_mono data X (l.trans i) r e₁)
        (down_mono data Y (l'.trans i') r' e₂) _ _ n' en'
        (step data X i l r I J e₁ (m-a.codim+p) (m-c.codim+p) (by omega) x)
        (step data Y i' l' r' K L e₂ (k-a'.codim+q) (k-c'.codim+q) (by omega) y))
      (coeff R X.vdim a.codim a'.codim m k q •
        step data T (prodStratum_mono D.X d i i') (prodStratum_mono D.X d l l')
          (prodStratum_mono D.X d r r') _ _ (joint_mono data d pin h h' e₁ e₂) n n' et
          (vertex data d pin h h' e₁ e₂ _ _ n en x y)) := by
  let s := prodStratum_mono D.X d i i'
  let m₀ := prodStratum_mono D.X d l l'
  let t := prodStratum_mono D.X d r r'
  let u₀ := prodStratum_mono D.X d h h'
  have hI := joint_comm data d pin h h' i l r i' l' r' I K
  have hJ := joint_comm data d pin h h' i l r i' l' r' J L
  have e₃ := down_mono data X (l.trans i) r e₁
  have e₄ := down_mono data Y (l'.trans i') r' e₂
  have e₅ := joint_mono data d pin h h' e₁ e₂
  have U := vertex_formula data d pin h h' e₁ e₂ (m-a.codim+p) (k-a'.codim+q) n en
  let u := U.choose
  have hu := U.choose_spec.1
  have fu := U.choose_spec.2.1
  have H := U.choose_spec.2.2
  have V := vertex_formula data d pin i i' e₃ e₄ (m-c.codim+p) (k-c'.codim+q) n' en'
  let g := V.choose
  have hg := V.choose_spec.1
  have fg := V.choose_spec.2.1
  have G := V.choose_spec.2.2
  let E := added (A.atlas X e).atlas.lab (restrIdx A.index r)
  let F := added (A.atlas Y e').atlas.lab (restrIdx A.index r')
  let H₀ := added (A.atlas T (prodStratum D.X d b b')).atlas.lab (prodIdx A.index d b b')
  let G₀ := added (A.atlas T (prodStratum D.X d e e')).atlas.lab (prodIdx A.index d e e')
  let W₀ := added (A.atlas T (prodStratum D.X d e e')).atlas.lab (restrIdx A.index t)
  have da : rank (A.atlas X b).atlas.lab + E = rank (A.atlas X e).atlas.lab :=
    (stepPair data X i l r I J e₁).dim
  have db : rank (A.atlas Y b').atlas.lab + F = rank (A.atlas Y e').atlas.lab :=
    (stepPair data Y i' l' r' K L e₂).dim
  have dc : rank (A.atlas X e).atlas.lab + rank (A.atlas Y e').atlas.lab =
      rank (pin.atlas i i').lab := g.dim
  have dd : rank (pin.atlas i i').lab + G₀ =
      rank (A.atlas T (prodStratum D.X d e e')).atlas.lab := (assembled data d pin i i' e₃ e₄).dim
  have du : rank (A.atlas X b).atlas.lab + rank (A.atlas Y b').atlas.lab =
      rank (pin.atlas h h').lab := u.dim
  have dv : rank (pin.atlas h h').lab + H₀ =
      rank (A.atlas T (prodStratum D.X d b b')).atlas.lab := (assembled data d pin h h' e₁ e₂).dim
  have dw : rank (A.atlas T (prodStratum D.X d b b')).atlas.lab + W₀ =
      rank (A.atlas T (prodStratum D.X d e e')).atlas.lab :=
    (stepPair data T s m₀ t _ _ e₅).dim
  let z := P₁+P₂+H₀+W₀
  have ez : (P₁+E)+(P₂+F)+G₀=z := blocks_count da db dc dd du dv dw
  have hp' : (A.atlas X e).baseStrata.dim ⟨c,i⟩ +
      (rank (A.atlas X e).atlas.lab:ℤ)-(P₁+E:ℕ)=m-c.codim+p := by
    rw [dim_at] at hp ⊢
    exact new_degree da hp
  have hq' : (A.atlas Y e').baseStrata.dim ⟨c',i'⟩ +
      (rank (A.atlas Y e').atlas.lab:ℤ)-(P₂+F:ℕ)=k-c'.codim+q := by
    rw [dim_at] at hq ⊢
    exact new_degree db hq
  have hz : (A.atlas T (prodStratum D.X d b b')).baseStrata.dim
      ⟨prodStratum D.X d a a',u₀⟩ + (rank (A.atlas T (prodStratum D.X d b b')).atlas.lab:ℤ)-
      (P₁+P₂+H₀:ℕ)=n := by
    rw [dim_product d A h h']
    exact total_degree du dv hp hq en rfl
  have hz' : (A.atlas T (prodStratum D.X d e e')).baseStrata.dim
      ⟨prodStratum D.X d c c',s⟩ + (rank (A.atlas T (prodStratum D.X d e e')).atlas.lab:ℤ)-z=n' := by
    rw [dim_product d A i i']
    exact total_degree dc dd hp' hq' en' ez
  have ha := step_pcv data X i l r I J e₁ (m-a.codim+p) (m-c.codim+p) (by omega) P₁ (P₁+E) hp hp' rfl x
  have hb' := step_pcv data Y i' l' r' K L e₂ (k-a'.codim+q) (k-c'.codim+q) (by omega) P₂ (P₂+F) hq hq' rfl y
  have hv := H P₁ P₂ (P₁+P₂+H₀) hp hq hz rfl x y
  have hl := G (P₁+E) (P₂+F) z hp' hq' hz' ez
    (step data X i l r I J e₁ (m-a.codim+p) (m-c.codim+p) (by omega) x)
    (step data Y i' l' r' K L e₂ (k-a'.codim+q) (k-c'.codim+q) (by omega) y)
  have hr := step_pcv data T s m₀ t _ _ e₅ n n' et (P₁+P₂+H₀) z hz hz' rfl
    (vertex data d pin h h' e₁ e₂ _ _ n en x y)
  apply heq_of_pcv R (closedA data T s) _ _ hI hJ n' z hz'
  refine relay R
    (fun xx yy => (assembled data d pin i i' e₃ e₄).mul R ez
      (g.mul R (rfl : (P₁+E)+(P₂+F)=(P₁+E)+(P₂+F)) xx yy)
      (seedTop R (A.atlas T (prodStratum D.X d e e')).atlas.lab
        (data.seedAt T (prodStratum D.X d e e')) (extra (prodIdx A.index d e e'))))
    ((stepPair data T s m₀ t _ _ e₅).mul R (rfl : (P₁+P₂+H₀)+W₀=z))
    (seedTop R (A.atlas T (prodStratum D.X d e e')).atlas.lab
      (data.seedAt T (prodStratum D.X d e e')) (extra (restrIdx A.index t)))
    (pcv R (closedA data T s)
      (joint data d pin i i' (down data X (l.trans i) r I) (down data Y (l'.trans i') r' K))
      (joint data d pin i i' (down data X (l.trans i) r J) (down data Y (l'.trans i') r' L)) n' z hz')
    (pcv R (closedA data T s) (down data T (m₀.trans s) t (joint data d pin h h' I K))
      (down data T (m₀.trans s) t (joint data d pin h h' J L)) n' z hz')
    (coeff R X.vdim c.codim c'.codim m k q) (coeff R X.vdim a.codim a'.codim m k q)
    ha hb' hl hr hv ?_
  have hb := congrArg₂ (baseOf (closedA data T s)) hI hJ
  exact compareTyped R (p := P₁) (q := P₂) (n := z)
    _ _ _ _ (leftSeeds data d e e') (rightSeeds data d e e') (restrSeeds data T t)
    (data.ident.prod_isRestrictionOfProd d e e').1 (idx_square (A := A) d r r') hb
    (stepPair data X i l r I J e₁) (stepPair data Y i' l' r' K L e₂) g
    (assembled data d pin i i' e₃ e₄) u (assembled data d pin h h' e₁ e₂)
    (stepPair data T s m₀ t _ _ e₅)
    (step_extends data X i l r I J e₁) (step_extends data Y i' l' r' K L e₂) hg
    (grow_extends (pin.ident i i') (pin.ident_idx i i') (pin.ident_obs i i') _ _
      (productIndex_mono e₃ e₄)) hu
    (grow_extends (pin.ident h h') (pin.ident_idx h h') (pin.ident_obs h h') _ _
      (productIndex_mono e₁ e₂))
    (step_extends data T s m₀ t _ _ e₅)
    (square_geom data d pin h i l r h' i' l' r' e₁ e₂ u hu fu g hg fg) ez rfl _ _
    (sign_flow (A := A) R h i r h' i' m k q P₂ da hq)
    (pcv R (closedA data X h) I J _ P₁ hp x)
    (pcv R (closedA data Y h') K L _ P₂ hq y)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
