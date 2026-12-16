import InfinitaryCombinatorics.PCF.FixedAddressQuotient

/-!
# Post-selected positive rows on a common input index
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

def selectedRowLaw (m : CutFiber P → ℕ) (x : CutFiber P) : Ideal (Point δ × ℕ) :=
  x.law.pushforward (fun j => (j,m x + 1))

theorem AddressTable.moving (q : AddressTable k μ D p) (hD : IsClub D)
    (w : ClubPressure E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (m : CutFiber P → ℕ) :
    LabelQuotient (rowArray k) (cutFiberIdeal P hd h.uncountable) (selectedRowLaw m)
      (fun x => p x (m x)) (addressValue k μ) := by
  have hr := rowArray_regular h.aleph
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  refine ⟨hr,fun t => h.pair_small.trans_lt (hp t),fun t => h.book_size.trans_lt (hp t),
    h.book_regular,fun z => h.book_size.trans_lt (h.book_large hd z),
    fun x => (x.cut w).ultra.pushforward _,⟨D,hD,?_⟩⟩
  intro x hx hn
  apply hn
  exact (readout_tcf_iff (fun j => (j,m x + 1)) hr
    (fun t => (mk_ord_toType _).trans_lt (hp t)) (x.cut w).ultra _).mpr (q x hx (m x)).2

end InfinitaryCombinatorics.PCF
