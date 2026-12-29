import InfinitaryCombinatorics.PCF.TimedCovering
import InfinitaryCombinatorics.Principles.ShelahGuessing.WeakCover

/-!
# Countably many pieces of an early approximation

At the successor of a cardinal of countable cofinality the positions
can be split before the approximating row is chosen. On one piece the
actual values remain cofinal. Its countable subsets can all be read
inside sets of cardinality strictly below the predecessor.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
open ShelahGuessing (Level CofinalIn)
universe u
variable {χ : Cardinal.{u}} {E : Level χ → Level χ → Set (Level χ)}

/-- Each length has a countable cover by sets of positions. Every row
uses fewer than χ distinct values on each of those sets. -/
def NarrowSlices (E : Level χ → Level χ → Set (Level χ)) : Prop :=
  ∀ ζ : Level χ, ∃ C : Point (ℵ₀ : Cardinal.{u}) → Set (Iio ζ),
    (∀ p, ∃ n, p ∈ C n) ∧ ∀ n ξ, #(⋃ p : C n, E ξ p.val.val) < χ

/-- The bound can vary independently with the row and the position.
Neither of the two families of bounds needs to be bounded below χ. -/
theorem narrowSlices_of_widths (big : ℵ₀ < χ) (cf : χ.ord.cof = ℵ₀)
    (row col : Level χ → Cardinal.{u}) (lo : ∀ ξ, row ξ < χ) (hi : ∀ p, col p < χ)
    (width : ∀ ξ p, #(E ξ p) ≤ max (row ξ) (col p)) : NarrowSlices E := by
  obtain ⟨q,_,cof⟩ := fundamental (T := Point χ)
    (cf.symm.trans (Ordinal.cof_toType _).symm)
  have short (n) : #(Iic (q n)) < χ :=
    (mk_Iic_lt (q n) (by simp [Point]) (big.le.trans_eq (mk_ord_toType _).symm)).trans_eq
      (mk_ord_toType _)
  intro ζ
  obtain ⟨g⟩ : Nonempty (Iio ζ ↪ Point χ) :=
    (ShelahGuessing.level_size ζ).trans_eq (mk_ord_toType _).symm
  let C (n) := {p : Iio ζ | g p ≤ q n ∧ col p.val ≤ #(Iic (q n))}
  refine ⟨C,?_,?_⟩
  · intro p
    have lt : (col p.val).ord < typeLT (Point χ) := by
      rw [Ordinal.type_toType]
      exact Cardinal.ord_lt_ord.mpr (hi _)
    obtain ⟨y,hy⟩ := typein_surj _ lt
    obtain ⟨_,⟨n,rfl⟩,le⟩ := cof (max (g p) y)
    have sub : Iio y ⊆ Iic (q n) := fun _ h =>
      (mem_Iio.mp h).le.trans ((le_max_right _ _).trans le)
    have eq : #(Iio y) = col p.val := (congrArg Ordinal.card hy).trans (card_ord _)
    exact ⟨n,(le_max_left _ _).trans le,eq.ge.trans (mk_le_mk_of_subset sub)⟩
  intro n ξ
  have num : #(C n) ≤ #(Iic (q n)) :=
    (mk_le_mk_of_subset (show C n ⊆ g ⁻¹' Iic (q n) from fun _ h => h.1)).trans
      (mk_preimage_of_injective _ _ g.injective)
  let κ := max ℵ₀ (max (row ξ) #(Iic (q n)))
  have small : κ < χ := max_lt big (max_lt (lo _) (short _))
  refine lt_of_le_of_lt (union_size (le_max_left _ _) ?_ ?_) small
  · exact num.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact fun p => (width _ _).trans ((max_le_max le_rfl p.property.2).trans (le_max_right _ _))

theorem narrowSlices_of_rows (big : ℵ₀ < χ) (cf : χ.ord.cof = ℵ₀)
    (width : ∀ ξ, ∃ κ < χ, ∀ p, #(E ξ p) ≤ κ) : NarrowSlices E := by
  choose row lo bound using width
  exact narrowSlices_of_widths big cf row (fun _ => ℵ₀) lo (fun _ => big)
    (fun ξ p => (bound ξ p).trans (le_max_left _ _))

/-- One and the same cofinal image works for all countable targets B.
The early row ξ may depend on B. No monotonicity of e is needed. -/
theorem cofinal_slice {ζ γ : Level χ} (high : ℵ₀ < Order.cof (Iio γ))
    {C : Point (ℵ₀ : Cardinal.{u}) → Set (Iio ζ)} (cover : ∀ p, ∃ n, p ∈ C n)
    (e : Iio ζ → Iio γ) (cof : IsCofinal (range e))
    (approx : ∀ t : Set (Iio ζ), t.Countable → ∃ ξ < γ, ∀ p ∈ t, (e p).val ∈ E ξ p.val) :
    ∃ n, ∃ A, CofinalIn A γ ∧
      ∀ B ⊆ A, #B = ℵ₀ → ∃ ξ < γ, B ⊆ ⋃ p : C n, E ξ p.val.val := by
  let A (n) := (fun p : Iio ζ => (e p).val) '' C n
  let V (n) := {x : Iio γ | x.val ∈ A n}
  have all : IsCofinal (⋃ n, V n) := by
    intro x
    obtain ⟨_,⟨p,rfl⟩,le⟩ := cof x
    obtain ⟨n,hp⟩ := cover p
    exact ⟨e p,mem_iUnion.mpr ⟨n,p,hp,rfl⟩,le⟩
  obtain ⟨n,hn⟩ := isCofinal_of_isCofinal_iUnion all ((mk_ord_toType _).trans_lt high)
  refine ⟨n,A n,(ShelahGuessing.cofinalIn_iff high.le).mpr
    ⟨image_subset_iff.mpr (fun p _ => (e p).property),hn⟩,?_⟩
  intro B sub size
  choose p inC val using fun b : B =>
    (show ∃ t ∈ C n, (e t).val = b.val from sub b.property)
  have count : (range p).Countable :=
    le_aleph0_iff_set_countable.mp (mk_range_le.trans_eq size)
  obtain ⟨ξ,hξ,hit⟩ := approx _ count
  refine ⟨ξ,hξ,?_⟩
  intro x hx
  let b : B := ⟨x,hx⟩
  have h := hit (p b) (mem_range_self b)
  rw [val b] at h
  exact mem_iUnion.mpr ⟨⟨p b,inC b⟩,h⟩

end InfinitaryCombinatorics.PCF
