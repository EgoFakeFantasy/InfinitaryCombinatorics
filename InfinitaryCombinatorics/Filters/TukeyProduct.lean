import InfinitaryCombinatorics.Filters.TukeyMaximum
import InfinitaryCombinatorics.Filters.Operations

/-! Exact Tukey type of an iterated filter with free first factor on ω.
All orders on filter members are reverse inclusion. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Invariants

abbrev MemberOrder {X : Type*} (J : SetIdeal X) :=
  OrderDual {s : Set X // s ∈ dual J}

universe u
variable {X Y : Type u}

theorem product_rows (J : SetIdeal X) (K : SetIdeal Y) (s : Set (X × Y)) :
    s ∈ dual (product J K) ↔ {x | {y | (x,y) ∈ s} ∈ dual K} ∈ dual J := Iff.rfl

theorem product_tukey_upper (J : SetIdeal X) (K : SetIdeal Y) :
    Tukey (MemberOrder (product J K)) (MemberOrder J × (X → MemberOrder K)) := by
  classical
  let row (s : MemberOrder (product J K)) (x : X) := {y | (x,y) ∈ s.val}
  let support (s : MemberOrder (product J K)) : MemberOrder J :=
    ⟨{x | row s x ∈ dual K}, s.property⟩
  let pick (s : MemberOrder (product J K)) (x : X) : MemberOrder K :=
    if h : row s x ∈ dual K then ⟨_,h⟩ else ⟨univ,univ_mem⟩
  let box (t : MemberOrder J × (X → MemberOrder K)) : Set (X × Y) :=
    {p | p.1 ∈ t.1.val ∧ p.2 ∈ (t.2 p.1).val}
  have mem (t) : box t ∈ dual (product J K) := by
    apply (product_rows _ _ _).mpr
    exact mem_of_superset t.1.property fun x hx =>
      mem_of_superset (t.2 x).property fun y hy => ⟨hx,hy⟩
  refine ⟨fun s => (support s,pick s),fun t => ⟨_,mem t⟩,?_⟩
  intro s t l
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have h : row s x ∈ dual K := l.1 hx
  have hy' : y ∈ (pick s x).val := l.2 x hy
  rw [show pick s x = ⟨row s x,h⟩ from dif_pos h] at hy'
  exact hy'

/-- At a large row n, impose the first n+1 requirements. Conversely
each coordinate i can be read from any large row above i. -/
theorem product_tukey_lower {Z : Type} {J : SetIdeal ℕ} {K : SetIdeal Z}
    (hj : Admissible J) (hk : K.IsProper) :
    Tukey (MemberOrder J × (ℕ → MemberOrder K)) (MemberOrder (product J K)) := by
  haveI : (dual K).NeBot := (dual_neBot_iff K).mpr hk
  let box (t : MemberOrder J × (ℕ → MemberOrder K)) : Set (ℕ × Z) :=
    {p | p.1 ∈ t.1.val ∧ ∀ i ≤ p.1, p.2 ∈ (t.2 i).val}
  have mem (t) : box t ∈ dual (product J K) := by
    apply (product_rows _ _ _).mpr
    refine mem_of_superset t.1.property fun n hn => ?_
    have e : (⋂ i ∈ Iic n, (t.2 i).val) ∈ dual K :=
      (Filter.biInter_mem (finite_Iic n)).mpr fun i _ => (t.2 i).property
    exact mem_of_superset e fun _ hy => ⟨hn,mem_iInter₂.mp hy⟩
  let support (s : MemberOrder (product J K)) : MemberOrder J :=
    ⟨{n | {y | (n,y) ∈ s.val} ∈ dual K},s.property⟩
  choose n hn hi using fun (s : MemberOrder (product J K)) i =>
    infinite_tail_point (hj.free _ (support s).property) i
  let pick (s : MemberOrder (product J K)) (i : ℕ) : MemberOrder K :=
    ⟨{y | (n s i,y) ∈ s.val}, hn s i⟩
  refine ⟨fun t => ⟨_,mem t⟩,fun s => (support s,pick s),?_⟩
  intro t s l
  constructor
  · intro m hm
    obtain ⟨y,hy⟩ := Filter.nonempty_of_mem (show {y | (m,y) ∈ s.val} ∈ dual K from hm)
    exact (l (show (m,y) ∈ s.val from hy)).1
  · intro i y hy
    exact (l (show (n s i,y) ∈ s.val from hy)).2 i (hi s i)

/-- A Fubini square of a free filter has the same type as the filter
exactly when the filter dominates its own countable power. -/
theorem square_tukey_iff {J : SetIdeal ℕ} (hj : Admissible J) :
    FilterTukey (dual (product J J)) (dual J) ↔
      Tukey (ℕ → MemberOrder J) (MemberOrder J) := by
  letI : Nonempty (MemberOrder J) := ⟨⟨univ,univ_mem⟩⟩
  letI : IsDirectedOrder (MemberOrder J) :=
    ⟨fun a b => ⟨⟨a.val ∩ b.val,inter_mem a.property b.property⟩,inter_subset_left,inter_subset_right⟩⟩
  constructor
  · intro h
    have t : Tukey (MemberOrder J × (ℕ → MemberOrder J)) (MemberOrder J) :=
      Relational.GT.trans (product_tukey_lower hj hj.1) h
    exact (Tukey.prod_iff.mp t).2
  · intro h
    have t : Tukey (MemberOrder J) (MemberOrder J) := Relational.GT.refl _
    exact Relational.GT.trans (product_tukey_upper J J) (Tukey.prod_le t h)

end InfinitaryCombinatorics.SetIdeal
