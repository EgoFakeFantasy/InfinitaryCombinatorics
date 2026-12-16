import InfinitaryCombinatorics.PCF.FiniteSlotSlices

/-!
# Reserve disjoint original supports and genuine codes before any outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

structure SlotMenu (G : Cardinal.{u} → Set (Point δ × ℕ)) (μ : Cardinal.{u})
    (E : Set (Point δ)) (a : ℕ) where
  sites : ℕ → Set (Point δ)
  row : ℕ → ℕ
  rank : ℕ → ℕ
  part : ∀ b, sites b ⊆ E
  live : ∀ b, PcfProject.Stationary (sites b)
  apart : ∀ j b c, j ∈ sites b → j ∈ sites c → b = c
  late : ∀ b, a ≤ row b
  grows : ∀ b, b ≤ rank b
  upper : ∀ b, rank b ≤ row b
  screen : ∀ b, ∀ j ∈ sites b, LabelScreen G μ (finStep μ (rank b+1)) (j,row b+1)

theorem AboveGlobalOmega.menu {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (hs : PcfProject.Stationary E)
    (he : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀) (a : ℕ) :
    Nonempty (SlotMenu G μ E a) := by
  obtain ⟨S,hS,hst,hdis⟩ := disjoint_station_slices hd h.uncountable hs he
  choose T ht hl n hn r hr hu hc' using fun b => p₀.pure_slice h hc (hS b) (hst b) a b
  exact ⟨⟨T,n,r,fun b => (ht b).trans (hS b),hl,
    fun j b c hb hd' => hdis j b c (ht b hb) (ht c hd'),hn,hr,hu,hc'⟩⟩

end InfinitaryCombinatorics.PCF
