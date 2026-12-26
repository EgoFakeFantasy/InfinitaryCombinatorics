import InfinitaryCombinatorics.StrongGuessing.GapMap

/-! # Codes in successive gaps

For consecutive x < y of the original club, a code w below y may
suggest answers for every target index. Retain x when at least one
triple (x,y,w) survives. The rank in the thinned club determines the
coordinate to decode. Move x only when the proposed point lies
strictly inside the original gap.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


/-- A parameter attached to a row is constant at all its true limit points. -/
def Stable {Y : Type*} (C : X → Set X) (p : X → Y) : Prop :=
  ∀ z, Limit z → ∀ y < z, y ∈ StrictLimitPoints (C z) → p y = p z

/-- The capacity, filter and decoding map are independent of the row. -/
structure Trial (κ : Cardinal.{u}) (X : Type u) where
  pool : X → Set X
  keep : Set (X × X × X)
  decode : X → κ.ord.ToType → X

namespace Trial
variable (p : Trial κ X) {w : X}

def accepts (s : Set X) (x y w : X) : Prop :=
  Step s x y ∧ w < y ∧ w ∈ p.pool y ∧ (x,y,w) ∈ p.keep

def marks (s : Set X) := {x | ∃ y w, p.accepts s x y w}

def answers (s : Set X) (r : Ordinal.{u}) (x : X) :=
  {v | ∃ y w, p.accepts s x y w ∧ ∃ i, Order.succ (typein LT.lt i) = r ∧
    p.decode w i = v ∧ x < v ∧ v < y}

open scoped Classical in
def select (x : X) (u : Set X) := if h : u.Nonempty then h.choose else x

open scoped Classical in
def move (s t : Set X) (x : X) :=
  if x ∈ StrictLimitPoints t then x else select x (p.answers s (position t x) x)

def correct (a : Targets κ X) (x y w : X) : Prop :=
  ∀ i, p.decode w i ∈ a.sets i ∧ x < p.decode w i ∧ p.decode w i < y

def successful (s : Set X) (a : Targets κ X) : Prop :=
  ∀ x y w, p.accepts s x y w → p.correct a x y w

omit [WellFoundedLT X] in
theorem accepts_cut (a : z ∈ StrictLimitPoints s) (l : x < z) :
    p.accepts (s ∩ Iio z) x y w ↔ p.accepts s x y w := by
  refine ⟨fun h => ⟨h.1.of_cut,h.2⟩,fun h => ⟨h.1.cut ?_,h.2⟩⟩
  obtain ⟨v,m,i,j⟩ := a.2 _ l
  exact (h.1.2.2.2 _ m i).trans_lt j

omit [WellFoundedLT X] in
theorem marks_cut (a : z ∈ StrictLimitPoints s) :
    p.marks (s ∩ Iio z) = p.marks s ∩ Iio z := by
  ext x
  constructor
  · rintro ⟨y,w,h⟩
    have l : x < z := h.1.1.2
    exact ⟨⟨y,w,(p.accepts_cut a l).mp h⟩,l⟩
  rintro ⟨⟨y,w,h⟩,l⟩
  exact ⟨y,w,(p.accepts_cut a l).mpr h⟩

omit [WellFoundedLT X] in
theorem answers_cut (a : z ∈ StrictLimitPoints s) (l : x < z) (r : Ordinal.{u}) :
    p.answers (s ∩ Iio z) r x = p.answers s r x := by
  ext v
  simp only [answers,mem_ofPred_eq,p.accepts_cut a l]

theorem move_cut (a : z ∈ StrictLimitPoints s) (l : x < z) :
    p.move (s ∩ Iio z) (t ∩ Iio z) x = p.move s t x := by
  by_cases h : x ∈ StrictLimitPoints t
  · rw [move,ite_eq_left ((acc_cut _ l.le).mpr h),move,ite_eq_left h]
  rw [move,ite_eq_right (mt (acc_cut _ l.le).mp h),move,ite_eq_right h,
    position_cut _ l.le,p.answers_cut a l]

theorem move_cases (s t : Set X) (x : X) :
    p.move s t x = x ∨ p.move s t x ∈ p.answers s (position t x) x := by
  rw [move]
  split
  · exact .inl rfl
  rw [select]
  split
  · rename_i h
    exact .inr h.choose_spec
  exact .inl rfl

theorem lower (s t : Set X) (x : X) : x ≤ p.move s t x := by
  rcases p.move_cases s t x with h|⟨_,_,_,_,_,_,l,_⟩
  · exact h.ge
  exact l.le

theorem upper (t : Set X) (n : y ∈ s) (l : x < y) : p.move s t x < y := by
  rcases p.move_cases s t x with h|⟨_,_,r,_,_,_,_,u⟩
  · exact h.trans_lt l
  exact u.trans_le (r.1.2.2.2 y n l)

theorem win {a : Targets κ X} (h : p.successful s a) (short : typeLT t ≤ κ.ord)
    (r : Step t x y) (m : y ∈ p.marks s) :
    y < p.move s t y ∧
      ∀ i : κ.ord.ToType, typein LT.lt i = position t x → p.move s t y ∈ a.sets i := by
  obtain ⟨z,w,b⟩ := m
  have lt : position t x < typeLT κ.ord.ToType := by
    rw [type_toType]
    exact (position_lt r.1).trans_le short
  obtain ⟨i,e⟩ := typein_surj _ lt
  have nonempty : (p.answers s (position t y) y).Nonempty :=
    ⟨_,z,w,b,i,(congrArg Order.succ e).trans r.rank,rfl,(h _ _ _ b i).2⟩
  have out : p.move s t y ∈ p.answers s (position t y) y := by
    rw [move,ite_eq_right r.isolated,select,dite_eq_left nonempty]
    exact nonempty.choose_spec
  obtain ⟨v,u,c,j,k,eq,yw,_⟩ := out
  refine ⟨yw,?_⟩
  intro q hq
  have a' := congrArg Order.succ hq
  have ji := typein_injective LT.lt
    (Order.succ_injective (k.trans (a'.trans r.rank).symm))
  subst q
  exact eq ▸ (h _ _ _ c j).1

end Trial

end InfinitaryCombinatorics.StrongGuessing
