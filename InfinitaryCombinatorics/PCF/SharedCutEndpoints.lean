import InfinitaryCombinatorics.PCF.SharedCutWitness

/-!
# Low cofinalities for any actual endpoint on the shared leaves
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem SharedCutWitness.low (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (ha : ∀ l, ℵ₀ ≤ k l) (hr : R ≤ r)
    (hy : J.Eventually Y) (hf : ∀ l < i, J.Eventually fun j => l < j)
    {α : Point τ} {g' : Point δ → Ordinal.{u}}
    {F : Point τ → Section (fun l => finStep (k l) (m+1))}
    (p : RowScale J F) (hz : Order.cof (Iio α) = finStep (k i) (r+1))
    (hc : ScaleCut J F α g') :
    J.Eventually fun l => (g' l).cof < k l := by
  by_contra hn
  obtain ⟨U,hu,hle,hg⟩ :=
    (SetIdeal.positive_iff_ultra J {l | ¬ (g' l).cof < k l}).mp hn
  have hU : CutLaw Y i U :=
    ⟨hu,hle _ (J.eventually_mono hy fun l h => ⟨h,w.below l h⟩),
      fun l h => hle _ (hf l h)⟩
  have hv := finStep_regular (ha i) r
  obtain ⟨u,_,_⟩ := fundamental hz.symm
  obtain ⟨x₀⟩ := point_nonempty hv
  letI : Nonempty (Iio α) := ⟨u x₀⟩
  have hc' : ScaleCut U F α g' := OrdinalProduct.ExactUpper.mono hc hle
  have p' : RowScale U F := by
    refine ⟨fun _ _ hx => hle _ (p.inc hx),fun y => ?_⟩
    obtain ⟨l,h⟩ := p.cofinal y
    exact ⟨l,hle _ h⟩
  obtain ⟨l,_,ht⟩ := hc'.slot p' hu ha (hle _ (J.eventually_mono hy w.singular)) hv hz
    (U.eventually_mono hg fun _ hj => le_of_not_gt hj)
  exact w.omitted U hU l r hr ht

end InfinitaryCombinatorics.PCF
