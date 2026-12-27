import Formalizations.CHBracket.Measure

/-!
# Local measures on functions

The filter need only decide comparisons of functions in a selected
collection. Pairing identifies tables on two indices with functions
on a single index. There are two different closure requirements on
tables. Existential projection selects a witness. The trace operation
uses the filter to evaluate a row, expressing weak amenability.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}}

def indices (h : κ.IsInaccessible) : Stage κ × Stage κ ≃ Stage κ :=
  Classical.choice (Cardinal.eq.mp (by
    rw [mk_prod]
    simp only [Stage, lift_id, mk_ord_toType, mul_eq_self h.aleph0_lt.le]))

def number (h : κ.IsInaccessible) {Y : Type} (y : Y) : Stage κ :=
  if e : Nonempty (Y ↪ Stage κ) then e.some y
  else (mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne h.ne_zero)).some

theorem number_inj (h : κ.IsInaccessible) {Y : Type} (small : #Y ≤ κ) :
    Function.Injective (number h (Y := Y)) := by
  have e : Nonempty (Y ↪ Stage κ) := small.trans_eq (mk_ord_toType κ).symm
  intro x y he
  exact e.some.injective (by simpa only [number,dite_eq_left e] using he)

def flatten (h : κ.IsInaccessible) {Y : Type} (v : Stage κ → Stage κ → Y)
    (a : Stage κ) : Y :=
  v ((indices h).symm a).1 ((indices h).symm a).2

@[simp] theorem flatten_indices (h : κ.IsInaccessible) {Y : Type} (v : Stage κ → Stage κ → Y)
    (i j : Stage κ) : flatten h v (indices h (i,j)) = v i j := by simp [flatten]

theorem boundStage {Y : Type} (r : κ.IsRegular) (s : #Y < κ) (f : Y → Stage κ) :
    ∃ i : Stage κ, ∀ y, f y < i := by
  by_contra! bad
  have co : IsCofinal (range f) := fun i =>
    let ⟨y,hy⟩ := bad i
    ⟨f y,mem_range_self y,hy⟩
  have h : Order.cof (Stage κ) = κ := (Ordinal.cof_toType _).trans r.cof_ord
  exact s.not_ge (h.symm.trans_le ((Order.cof_le co).trans mk_range_le))

/-- A countably complete local measure. The intersection of fewer than
κ positive rows is required only for tables in the selected collection. -/
structure Hull (κ : Cardinal.{0}) where
  inaccessible : κ.IsInaccessible
  U : Filter (Stage κ)
  proper : U.NeBot
  free : ∀ a, ∀ᶠ i in U, i ≠ a
  high : ∀ a, ∀ᶠ i in U, a < i
  countMeet : ∀ {Y : Type} [Countable Y] {P : Y → Stage κ → Prop},
    (∀ y, ∀ᶠ i in U, P y i) → ∀ᶠ i in U, ∀ y, P y i
  S : Set (Stage κ → Stage κ)
  boundedValue : ∀ {f}, f ∈ S → ∀ a, (∀ᶠ i in U, f i < a) → ∃ b, ∀ᶠ i in U, f i = b
  rowMeet : ∀ {p : Stage κ → Stage κ → Prop},
    (fun a => number inaccessible (flatten inaccessible p a)) ∈ S →
    ∀ {Y : Type}, #Y < κ → ∀ f : Y → Stage κ, (∀ y, ∀ᶠ i in U, p (f y) i) →
      ∀ᶠ i in U, ∀ y, p (f y) i
  ident : id ∈ S
  const_mem : ∀ a, (fun _ => a) ∈ S
  compose : ∀ {f g}, f ∈ S → g ∈ S → (fun i => f (g i)) ∈ S
  pair : ∀ {f g}, f ∈ S → g ∈ S → (fun i => indices inaccessible (f i,g i)) ∈ S
  left : (fun a => ((indices inaccessible).symm a).1) ∈ S
  right : (fun a => ((indices inaccessible).symm a).2) ∈ S
  less : ∀ {f g}, f ∈ S → g ∈ S → (∀ᶠ i in U, f i < g i) ∨ ∀ᶠ i in U, g i ≤ f i
  same : ∀ {f g}, f ∈ S → g ∈ S → (∀ᶠ i in U, f i = g i) ∨ ∀ᶠ i in U, f i ≠ g i
  later : ∃ f ∈ S, ∀ i, i < f i
  chooseRow : ∀ (p : Stage κ → Stage κ → Prop),
    (fun a => number inaccessible (flatten inaccessible p a)) ∈ S →
    ∃ f ∈ S, ∀ i, (∃ j, p i j) → p i (f i)
  trace : ∀ (p : Stage κ → Stage κ → Prop),
    (fun a => number inaccessible (flatten inaccessible p a)) ∈ S →
    (fun i => number inaccessible (∀ᶠ j in U, p i j)) ∈ S

attribute [instance] Hull.proper

namespace Hull
variable (M : Hull κ) {Y : Type}

section
include M
theorem unc : ℵ₀ < κ := M.inaccessible.aleph0_lt
theorem regular : κ.IsRegular := M.inaccessible.isRegular
theorem limit : κ.IsStrongLimit := M.inaccessible.isStrongLimit

end

theorem all_countable [Countable Y] {P : Y → Stage κ → Prop}
    (h : ∀ y, ∀ᶠ i in M.U, P y i) : ∀ᶠ i in M.U, ∀ y, P y i :=
  M.countMeet h

theorem initial (i : Stage κ) : #(Iio i) < κ := MeasureAt.initial i

section
include M

theorem continuum_small : (𝔠 : Cardinal.{0}) < κ :=
  two_power_aleph0.symm.trans_lt (M.limit.isStrongPrelimit M.unc)

theorem large : ℵ₁ < κ := aleph_one_le_continuum.trans_lt M.continuum_small

theorem power_small {X Y : Type} (x : #X < κ) (y : #Y < κ) : #(X → Y) < κ := by
  simpa only [mk_arrow,lift_id] using PCF.power_lt_limit M.limit y x

theorem prop_size : #Prop < κ := by simpa [mk_Prop] using M.inaccessible.nat_lt 2

end

def Good (v : Stage κ → Y) : Prop := (fun i => number M.inaccessible (v i)) ∈ M.S

def Grid (v : Stage κ → Stage κ → Y) : Prop := M.Good (flatten M.inaccessible v)

theorem fixed (a : Y) : M.Good fun _ => a := M.const_mem _

theorem dichotomy {p : Stage κ → Prop} (good : M.Good p) :
    (∀ᶠ i in M.U, p i) ∨ ∀ᶠ i in M.U, ¬ p i := by
  simpa only [ne_eq,(number_inj M.inaccessible M.prop_size.le).eq_iff,eq_iff_iff,iff_true] using
    M.same (f := fun i => number M.inaccessible (p i)) good (M.const_mem (number M.inaccessible True))

theorem one [Countable Y] {P : Y → Stage κ → Prop}
    (d : ∀ y, (∀ᶠ i in M.U, P y i) ∨ ∀ᶠ i in M.U, ¬ P y i)
    (h : ∀ᶠ i in M.U, ∃ y, P y i) : ∃ y, ∀ᶠ i in M.U, P y i := by
  by_contra bad
  have miss := M.all_countable (P := fun y i => ¬ P y i) fun y => (d y).resolve_left (fun e => bad ⟨y,e⟩)
  obtain ⟨_,⟨y,hy⟩,hn⟩ := (h.and miss).exists
  exact hn y hy

theorem constant (small : #Y < κ) {f : Stage κ → Y} (good : M.Good f) :
    ∃ y, ∀ᶠ i in M.U, f i = y := by
  let d : Y → Stage κ := number M.inaccessible
  obtain ⟨a,ha⟩ := boundStage M.regular small d
  obtain ⟨b,hb⟩ := M.boundedValue (f := d ∘ f) good a (Eventually.of_forall fun i => ha (f i))
  obtain ⟨i,hi⟩ := hb.exists
  exact ⟨f i,hb.mono fun _ t => number_inj M.inaccessible small.le (t.trans hi.symm)⟩

variable {M} {f : Stage κ → Y} {v : Stage κ → Stage κ → Y}

theorem Good.subst (h : M.Good f) {g : Stage κ → Stage κ} (d : g ∈ M.S) :
    M.Good (fun i => f (g i)) := M.compose h d

theorem Good.firstCol (h : M.Good f) : M.Grid (fun i _ => f i) := h.subst M.left

theorem Good.secondCol (h : M.Good f) : M.Grid (fun _ j => f j) := h.subst M.right

theorem Grid.eval (h : M.Grid v) {g k : Stage κ → Stage κ} (d : g ∈ M.S) (e : k ∈ M.S) :
    M.Good (fun i => v (g i) (k i)) := by
  simpa only [flatten_indices] using
    Good.subst (f := flatten M.inaccessible v) (M := M) h (M.pair d e)

theorem Grid.row (h : M.Grid v) (i) : M.Good (v i) := h.eval (M.const_mem i) M.ident

theorem Grid.limit {p : Stage κ → Stage κ → Prop} (h : M.Grid p) :
    M.Good (fun i => ∀ᶠ j in M.U, p i j) := M.trace p h

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
