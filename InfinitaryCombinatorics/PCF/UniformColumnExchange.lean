import InfinitaryCombinatorics.PCF.TwoSidedColumnGap

/-!
# A common pair of stationary traces, all late rows, every global support and both directions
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
theorem TerminalColumnPair.exchange (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S)
    (ht : H ⊆ T) (hH : PcfProject.Stationary H) (N : ℕ) :
    ∃ A ⊆ S ∩ D, ∃ B ⊆ H ∩ D, PcfProject.Stationary A ∧ PcfProject.Stationary B ∧
      ∃ a ≥ N, 0 < a ∧ d ≤ a ∧ b ≤ a ∧
        ColumnGap k G A T D a p ∧ ColumnGap k G B E D a q := by
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  let n := max (max d b) (max 1 N)
  obtain ⟨A,hA,ha,l,hl,v⟩ := z.uniform h hd (inter_subset_left.trans hs)
    (stationary_inter_isClub hco hS z.club) n
  obtain ⟨B,hB,hb,m,hm,w⟩ := z.swap.uniform h hd (inter_subset_left.trans ht)
    (stationary_inter_isClub hco hH z.club) l
  have hn : n ≤ m := hl.trans hm
  have hd' := (le_max_left d b).trans ((le_max_left _ _).trans hn)
  have hb' := (le_max_right d b).trans ((le_max_left _ _).trans hn)
  have hx := (le_max_right (max d b) (max 1 N)).trans hn
  have h1 : 0 < m := (le_max_left _ _).trans hx
  exact ⟨A,hA,B,hB,ha,hb,m,(le_max_right _ _).trans hx,h1,hd',hb',
    z.gap h hd (v.raise hm) (hA.trans (inter_subset_left.trans hs)) hd' hb' h1,
    z.swap.gap h hd w (hB.trans (inter_subset_left.trans ht)) hb' hd' h1⟩

end InfinitaryCombinatorics.PCF
