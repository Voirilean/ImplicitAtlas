import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Last.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Suffix.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Prefix.Main

/-! # The square of two adjacent products on the last three tensor factors

Pardon arXiv:1309.2370v6, §7.1, pp. 53–54: Definition 7.1.4, (7.1.1), (7.1.3)–(7.1.6),
Definition 7.1.7.  Two adjacent multiplications of the tensor word `X₀ ⊗ ⋯ ⊗ X_{n+2}` that act
on the last three factors can be performed in either order:
`p` multiplies the factors `n, n+1` and `q` then multiplies the result with the factor `n+2`;
`r` multiplies the factors `n+1, n+2` and `s` then multiplies the factor `n` with the result.
Both composites agree.  The leading tensor unit (case `n = 0`), repeated flow breakpoints and
zero-dimensional factors are not excluded; every `Slice` keeps its actual datum.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Pardon (7.1.1), (7.1.6): adjacent products on the final three factors commute, with an
arbitrary prefix of length `n` (possibly empty, i.e. only the leading unit).

Proof: `contract_suffix` writes `p` as the prefix product `p'` tensored with an equality
transport of the last factor; `contract_last` unfolds `p'`, `q`, `r`, `s` into reassociations
followed by one `prodMap` each; `prefix_assoc` is exactly the resulting identity, where
`r.before` provides the prefix identification `ln` and the identification `ha` of the
`n`-th factor. -/
theorem contract_adjacent_last (W : FModule C P) {n : ℕ}
    {X : Fin (n+3) → FlowTriple P} {Y₁ Y₂ : Fin (n+2) → FlowTriple P}
    {U : Fin (n+1) → FlowTriple P}
    (p : Slice X Y₁ (Fin.last n).castSucc) (q : Slice Y₁ U (Fin.last n))
    (r : Slice X Y₂ (Fin.last n).succ) (s : Slice Y₂ U (Fin.last n)) :
    p.contract W ≫ q.contract W = r.contract W ≫ s.contract W := by
  obtain ⟨p', e, hp⟩ := contract_suffix W (n := n + 1) (k := Fin.last n) p
  obtain ⟨e1, hp'⟩ := contract_last W p'
  obtain ⟨e2, hq⟩ := contract_last W q
  obtain ⟨e3, hr⟩ := contract_last W (n := n + 1) r
  obtain ⟨e4, hs⟩ := contract_last W s
  have ln : tensorFam n (fun j : Fin n => W.obj (X j.castSucc.castSucc.castSucc)) =
      tensorFam n (fun j : Fin n => W.obj (Y₂ j.castSucc.castSucc)) :=
    congrArg (tensorFam n) (funext fun j => congrArg W.obj
      (r.before j.castSucc.castSucc (by
        simp [Fin.lt_def]; omega)).symm)
  have ha : X (Fin.last n).castSucc.castSucc = Y₂ (Fin.last n).castSucc :=
    (r.before (Fin.last n).castSucc (Fin.castSucc_lt_succ _)).symm
  rw [hp, hp', hq, hr, hs]
  simp only [Category.assoc]
  exact prefix_assoc W e1 ln e2 e4 ha e p'.datum q.datum r.datum s.datum

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
