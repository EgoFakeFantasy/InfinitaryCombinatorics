import Formalizations.UniversalNull.ForestBoxes

/-! Exchange two disjoint input cylinders, retaining the entire tail.
The generated group is countable, including when labels are uncountable. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

abbrev Bits := ℕ → Bool

def put (c : Cell) (z : Bits) : Input :=
  (c.2.1, fun n => if h : n < c.1 then c.2.2 ⟨n,h⟩ else z (n - c.1))

def tail (c : Cell) (x : Input) : Bits := fun n => x.2 (n + c.1)

theorem put_mem (c : Cell) (z : Bits) : put c z ∈ cyl c := by
  refine Prod.ext rfl ?_
  funext i
  exact dif_pos i.isLt

@[simp] theorem tail_put (c : Cell) (z : Bits) : tail c (put c z) = z := by
  funext n
  simp [tail, put]

theorem put_tail {c : Cell} {x : Input} (h : x ∈ cyl c) : put c (tail c x) = x := by
  apply Prod.ext (key_of_mem h).symm
  funext n
  change (if hn : n < c.1 then c.2.2 ⟨n,hn⟩ else x.2 (n - c.1 + c.1)) = x.2 n
  split
  · next hn => exact congrFun (congrArg Prod.snd (show KeyFiltration.code c.1 x = c.2 from h)) ⟨n,hn⟩ |>.symm
  · next hn => rw [Nat.sub_add_cancel (le_of_not_gt hn)]

open scoped Classical in
def exchange (c d : Cell) (x : Input) : Input :=
  if x ∈ cyl c then put d (tail c x) else
  if x ∈ cyl d then put c (tail d x) else x

theorem exchange_left {c d : Cell} {x : Input} (h : x ∈ cyl c) :
    exchange c d x = put d (tail c x) := by simp [exchange, h]

theorem exchange_right {c d : Cell} (dis : Disjoint (cyl c) (cyl d))
    {x : Input} (h : x ∈ cyl d) : exchange c d x = put c (tail d x) := by
  simp [exchange, h, show x ∉ cyl c from fun hh => disjoint_left.mp dis hh h]

theorem exchange_out {c d : Cell} {x : Input} (h : x ∉ cyl c) (k : x ∉ cyl d) :
    exchange c d x = x := by simp [exchange, h, k]

theorem exchange_twice {c d : Cell} (dis : Disjoint (cyl c) (cyl d)) :
    Function.Involutive (exchange c d) := by
  intro x
  by_cases h : x ∈ cyl c
  · rw [exchange_left h, exchange_right dis (put_mem _ _), tail_put, put_tail h]
  by_cases k : x ∈ cyl d
  · rw [exchange_right dis k, exchange_left (put_mem _ _), tail_put, put_tail k]
  rw [exchange_out h k, exchange_out h k]

abbrev Pair := {p : Cell × Cell // Disjoint (cyl p.1) (cyl p.2)}

def flip (p : Pair) : Equiv.Perm Input :=
  ⟨exchange p.val.1 p.val.2, exchange p.val.1 p.val.2, exchange_twice p.property,
    exchange_twice p.property⟩

def run : List Pair → Equiv.Perm Input
  | [] => 1
  | p :: l => flip p * run l

theorem run_append (l r : List Pair) : run (l ++ r) = run l * run r := by
  induction l with
  | nil => simp [run]
  | cons _ _ ih => simp [run, ih, mul_assoc]

theorem run_reverse (l : List Pair) : run l.reverse = (run l)⁻¹ := by
  induction l with
  | nil => simp [run]
  | cons p l ih =>
    have same : (flip p)⁻¹ = flip p := rfl
    simp [run_append, run, ih, same]

def moves : Subgroup (Equiv.Perm Input) where
  carrier := range run
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l,rfl⟩ ⟨r,rfl⟩
    exact ⟨_, run_append l r⟩
  inv_mem' := by
    rintro _ ⟨l,rfl⟩
    exact ⟨_, run_reverse l⟩

abbrev Move := ↥moves

instance : Countable Move := (countable_range run).to_subtype

def swap (c d : Cell) (dis : Disjoint (cyl c) (cyl d)) : Move :=
  ⟨flip ⟨(c,d),dis⟩, [⟨(c,d),dis⟩], mul_one _⟩

theorem swap_apply {c d : Cell} (dis : Disjoint (cyl c) (cyl d)) (x : Input) :
    swap c d dis • x = exchange c d x := rfl

theorem move_induction (P : (Input → Input) → Prop) (unit : P id)
    (step : ∀ c d, Disjoint (cyl c) (cyl d) → P (exchange c d))
    (comp : ∀ f g, P f → P g → P (f ∘ g)) (g : Move) : P (fun x => g • x) := by
  rcases g with ⟨g, ⟨l,rfl⟩⟩
  change P (run l)
  induction l with
  | nil => exact unit
  | cons p l ih => exact comp (exchange p.val.1 p.val.2) (run l) (step _ _ p.property) ih

def regular (f : Input → Input) : Prop :=
  (∃ w : ℕ, ∀ x, w ≤ x.1 → f x = x) ∧
  ∀ n, ∃ k, ∀ x y, KeyFiltration.code k x = KeyFiltration.code k y → KeyFiltration.code n (f x) = KeyFiltration.code n (f y)

private theorem put_code {c d : Cell} {x y : Input} {n k : ℕ}
    (h : n + c.1 ≤ k) (e : KeyFiltration.code k x = KeyFiltration.code k y) :
    KeyFiltration.code n (put d (tail c x)) = KeyFiltration.code n (put d (tail c y)) := by
  refine Prod.ext rfl ?_
  funext i
  change (put d (tail c x)).2 i = (put d (tail c y)).2 i
  unfold put
  dsimp only
  split
  · rfl
  · exact congrFun (congrArg Prod.snd e) ⟨i.val - d.1 + c.1, by omega⟩

theorem regular_move (g : Move) : regular (fun x => g • x) := by
  apply move_induction regular _ _ _ g
  · exact ⟨⟨0, fun _ _ => rfl⟩, fun n => ⟨n, fun _ _ h => h⟩⟩
  · intro c d _
    constructor
    · refine ⟨max c.2.1 d.2.1 + 1, fun x hx => exchange_out ?_ ?_⟩
      · intro h; have := key_of_mem h; omega
      · intro h; have := key_of_mem h; omega
    intro n
    refine ⟨n + c.1 + d.1, fun x y e => ?_⟩
    have same (b : Cell) (hb : b.1 ≤ n + c.1 + d.1) : x ∈ cyl b ↔ y ∈ cyl b := by
      change KeyFiltration.code b.1 x = b.2 ↔ KeyFiltration.code b.1 y = b.2
      rw [truncate hb e]
    by_cases hc : x ∈ cyl c
    · rw [exchange_left hc, exchange_left ((same c (by omega)).mp hc)]
      exact put_code (k := n + c.1 + d.1) (by omega) e
    have hc' := mt (same c (by omega)).mpr hc
    by_cases hd : x ∈ cyl d
    · simp only [exchange, hc, hc', hd, (same d (by omega)).mp hd, ite_false, ite_true]
      exact put_code (k := n + c.1 + d.1) (by omega) e
    rw [exchange_out hc hd, exchange_out hc' (mt (same d (by omega)).mpr hd)]
    exact truncate (by omega : n ≤ n + c.1 + d.1) e
  · rintro f h ⟨⟨u,hu⟩,fu⟩ ⟨⟨v,hv⟩,fv⟩
    refine ⟨⟨max u v, ?_⟩, ?_⟩
    · intro x hx
      rw [Function.comp_apply, hv x ((le_max_right _ _).trans hx), hu x ((le_max_left _ _).trans hx)]
    intro n
    obtain ⟨k, hk⟩ := fu n
    obtain ⟨l, hl⟩ := fv k
    exact ⟨l, fun x y e => hk _ _ (hl x y e)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
