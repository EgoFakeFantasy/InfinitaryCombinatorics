import InfinitaryCombinatorics.Principles.Splitting

/-!
# A common family of colorings for all stationary sets

Index a candidate by a row of the Ulam matrix and a choice of one
column for each color. On a successful row one can choose distinct
columns with stationary intersections. The values outside the chosen
columns have no effect on the stationary witnesses.
-/
namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Ordinal
universe u
variable {X : Type u} [LinearOrder X]

theorem stationary_successor_colors [WellFoundedLT X] {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hX : typeLT X = (Order.succ κ).ord)
    (I : Type u) [Nonempty I] (hi : #I ≤ #X) :
    ∃ C : Set (X → I), #C ≤ #X ^ #I ∧
      ∀ s : Set X, Stationary s → ∃ c ∈ C, ∀ i, Stationary {x ∈ s | c x = i} := by
  classical
  obtain ⟨U,hd,hit⟩ := ulam_stationary_matrix hk hX
  let color (p : κ.ord.ToType × (I → X)) (x : X) : I :=
    if h : ∃ a : I, x ∈ U p.1 (p.2 a) then h.choose else Classical.choice inferInstance
  refine ⟨range color,?_,?_⟩
  · have hsize : #X = Order.succ κ := by simpa using congrArg Ordinal.card hX
    have base : κ ≤ #X := (Order.lt_succ κ).le.trans_eq hsize.symm
    have one : 1 ≤ #I := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr inferInstance)
    have pow := self_le_power (#X) one
    refine mk_range_le.trans ?_
    simp only [mk_prod,mk_arrow,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul' (base.trans pow) le_rfl).trans_eq
      (Cardinal.mul_eq_self (hk.trans (base.trans pow)))
  intro s hs
  obtain ⟨i,full⟩ := hit s hs
  obtain ⟨f⟩ : Nonempty (I ↪ {j | Stationary (s ∩ U i j)}) := hi.trans_eq full.symm
  let p : κ.ord.ToType × (I → X) := (i,fun a => (f a).val)
  refine ⟨color p,mem_range_self p,?_⟩
  intro a
  have stat : Stationary (s ∩ U i (f a).val) := (f a).property
  apply stat.mono
  intro x hx
  have found : ∃ b : I, x ∈ U p.1 (p.2 b) := ⟨a,hx.2⟩
  refine ⟨hx.1,?_⟩
  unfold color
  rw [dite_eq_left found]
  by_contra ne
  have diff : (f found.choose).val ≠ (f a).val :=
    fun e => ne (f.injective (Subtype.ext e))
  exact Set.disjoint_left.mp (hd i diff) found.choose_spec hx.2

end InfinitaryCombinatorics
