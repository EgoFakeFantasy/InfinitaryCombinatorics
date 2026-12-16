import InfinitaryCombinatorics.PCF.LateAddresses

/-!
# A single positive row, with the source on its original domain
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

theorem AddressTable.fixed (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubPressure E P) (h : CutRowData k μ G C) (hd : δ.IsRegular) (n : ℕ) :
    LabelQuotient (horizontalRow k (n+1)) (cutFiberIdeal P hd h.uncountable) CutFiber.law
      (fun x => p x n) (addressValue k μ) := by
  have hr := h.reading (n+1)
  exact ⟨hr.regular,hr.prog,
    fun i => h.book_size.trans_lt ((h.large i).trans (lt_finStep_succ _ _)),
    h.book_regular,fun z => h.book_size.trans_lt (h.book_large hd z),
    fun x => (x.cut w).ultra,⟨D,hD,fun x hx hn => hn (q x hx n).2⟩⟩

end InfinitaryCombinatorics.PCF
