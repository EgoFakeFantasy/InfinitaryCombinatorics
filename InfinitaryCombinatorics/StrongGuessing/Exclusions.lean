import InfinitaryCombinatorics.StrongGuessing.Assembly
import InfinitaryCombinatorics.PCF.ClubGuess

/-! # Successive exclusions on a small set

At stage i the remaining set is the intersection of all earlier
tests. A set with fewer than κ members must have a stage below κ
at which the test removes no member of that set. Neither the test
nor the remaining set is assumed to be small globally.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


section
variable {I W : Type u} [LinearOrder I] [WellFoundedLT I]

def remaining (test : I → Set W → Set W) : I → Set W :=
  wellFounded_lt.fix (fun i a => ⋂ j : Iio i, test j.val (a j.val j.property))

theorem remaining_eq (test : I → Set W → Set W) (i : I) :
    remaining test i = ⋂ j : Iio i, test j.val (remaining test j.val) :=
  WellFounded.fix_eq _ _ i

theorem remaining_mem {test : I → Set W → Set W} {i : I} {x : W} :
    x ∈ remaining test i ↔ ∀ j < i, x ∈ test j (remaining test j) := by
  rw [remaining_eq test i]
  exact ⟨fun h j l => mem_iInter.mp h ⟨j,l⟩,fun h => mem_iInter.mpr (fun j => h _ j.property)⟩

theorem remaining_stable (test : I → Set W → Set W) {K : Set W} (small : #K < #I) :
    ∃ i, ∀ x ∈ K, x ∈ remaining test i → x ∈ test i (remaining test i) := by
  by_contra! h
  choose f mem left right using h
  let g : I → K := fun i => ⟨f i,mem i⟩
  have diff {i j} (l : i < j) (e : g i = g j) : False := by
    have eq : f i = f j := congrArg Subtype.val e
    exact right i (eq.symm ▸ remaining_mem.mp (left j) _ l)
  have injective : Function.Injective g := by
    intro i j eq
    rcases lt_trichotomy i j with l|e|l
    · exact (diff l eq).elim
    · exact e
    exact (diff l eq.symm).elim
  exact small.not_ge (mk_le_of_injective injective)

end

abbrev Height (κ : Cardinal.{u}) := (Order.succ κ).ord.ToType
abbrev Index (κ : Cardinal.{u}) := κ.ord.ToType

theorem index_card (κ : Cardinal.{u}) : #(Index κ) = κ := mk_ord_toType _
theorem height_card (κ : Cardinal.{u}) : #(Height κ) = Order.succ κ := mk_ord_toType _

theorem height_cof (hk : ℵ₀ ≤ κ) : Order.cof (Height κ) = Order.succ κ :=
  (cof_toType _).trans (isRegular_succ hk).cof_ord

theorem height_large (hk : ℵ₀ ≤ κ) : κ < Order.cof (Height κ) :=
  (Order.lt_succ _).trans_eq (height_cof hk).symm

theorem height_unc (hk : ℵ₀ ≤ κ) : Order.cof (Height κ) ≠ ℵ₀ :=
  (hk.trans_lt (height_large hk)).ne'

theorem height_inter (hk : ℵ₀ ≤ κ) {I : Type u} (hi : #I ≤ κ)
    {D : I → Set (Height κ)} (d : ∀ i, IsClub (D i)) : IsClub (⋂ i, D i) :=
  IsClub.iInter (height_unc hk) (Cardinal.lift_lt.mpr (hi.trans_lt (height_large hk))) d

theorem initial_le (x : Height κ) : #(Iio x) ≤ κ :=
  Order.lt_succ_iff.mp (PCF.initial_small x)

end InfinitaryCombinatorics.StrongGuessing
