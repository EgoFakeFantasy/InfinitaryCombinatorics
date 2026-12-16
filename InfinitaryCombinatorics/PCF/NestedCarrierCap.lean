import InfinitaryCombinatorics.PCF.ColumnMixedHole

/-!
# Every on-carrier reading below the summit enters a later hat of its own side
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem NestedTrace.carrier_cap (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    {A : Set (Point δ × ℕ)} {x : Point δ × ℕ} (hA : A ⊆ columnMenu E d)
    (hx : rowArray k x < μ) (ht : OnSupport (rowArray k) A (rowArray k x)) :
    ∃ i ∈ E, x ∈ G (horizontalRow k 0 i) := by
  obtain ⟨s,hs⟩ := he _ hx
  obtain ⟨i,hi,hsi⟩ := stationary_isCofinal w.stationary s
  refine ⟨i,hi,?_⟩
  apply (h.system.closed _).subset
  rcases ht.split {y | y.1 < i} with hl|hl
  · exact hl.mono (fun y hy => w.whole_cap h hi (S := E ∩ Iio i) Subset.rfl
      le_rfl ⟨⟨(hA hy.1).1,hy.2⟩,(hA hy.1).2⟩)
  obtain ⟨y,hy,hv⟩ := hl.lower (rowArray_regular h.aleph)
  have hiy : i ≤ y.1 := le_of_not_gt hy.2
  exact ((hs.trans_le (h.strict.monotone (hsi.trans hiy))).not_ge
    ((base_lt_horizontalRow k y.2 y.1).le.trans hv)).elim

theorem MissesColumn.carrier_disjoint (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (r : NestedTrace k μ G T b) (ht : OnSupport (rowArray k) (columnMenu S a) τ)
    (hc : τ ∈ range (rowArray k)) :
    ¬ OnSupport (rowArray k) (columnMenu T b) τ := by
  rintro hu
  obtain ⟨x,rfl⟩ := hc
  obtain ⟨i,hi,he'⟩ := r.carrier_cap h he Subset.rfl (r.toTracePlateau.small_entry h hd x) hu
  exact v.spectral h hi ht he' rfl

theorem MissesColumn.pure_disjoint (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b) (hs : S ⊆ E)
    (hn : a ≤ n) (hl : τ < μ) (ht : OnSupport (horizontalRow k (n+1)) S τ) :
    ¬ OnSupport (rowArray k) (columnMenu T b) τ := by
  obtain ⟨i,hi⟩ := w.rows n τ hl (ht.mono hs)
  exact v.carrier_disjoint h hd he r (h.menu_row hn ht) ⟨(i,n+1),hi⟩

end InfinitaryCombinatorics.PCF
