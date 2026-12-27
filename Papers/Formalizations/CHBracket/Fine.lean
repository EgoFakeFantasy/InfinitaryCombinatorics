import Formalizations.CHBracket.Hull

/-!
# Choosing the local measure after the parameters

A basic requirement asks for closure under at most κ specified
countably infinitary operations. Each operation has a table of
cardinality at most κ. Intersections of κ many basic requirements
are again basic. The filter on hulls is a device for combining these
requests. It is distinct from the filter on the index ordinal.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

abbrev Operation (κ : Cardinal.{0}) := (ℕ → Stage κ) → Stage κ

variable {κ : Cardinal.{0}}

def Hull.Supports (M : Hull κ) (d : Operation κ) :=
  ∀ f : ℕ → Stage κ → Stage κ, (∀ n, f n ∈ M.S) →
    (fun i => d (fun n => f n i)) ∈ M.S

def fine (h : κ.IsInaccessible) : Filter (Hull κ) where
  sets := {s | ∃ D : Set (Operation κ), #D ≤ κ ∧ ∀ M : Hull κ, (∀ d ∈ D, M.Supports d) → M ∈ s}
  univ_sets := ⟨∅,by simp,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨D,s,ok⟩ l
    exact ⟨D,s,fun M t => l (ok M t)⟩
  inter_sets := by
    rintro _ _ ⟨D,s,ok⟩ ⟨E,t,j⟩
    exact ⟨D ∪ E,(mk_union_le D E).trans ((add_le_add s t).trans_eq (add_eq_self h.aleph0_lt.le)),
      fun M e => ⟨ok M fun d m => e d (.inl m),j M fun d m => e d (.inr m)⟩⟩

class HasHulls (κ : Cardinal.{0}) : Prop where
  inaccessible : κ.IsInaccessible
  enough : ∀ D : Set (Operation κ), #D ≤ κ → ∃ M : Hull κ, ∀ d ∈ D, M.Supports d

instance fine_proper [h : HasHulls κ] (a : κ.IsInaccessible) : (fine a).NeBot := by
  constructor
  intro e
  have em : (∅ : Set (Hull κ)) ∈ fine a := by rw [e]; simp
  obtain ⟨D,s,ok⟩ := em
  obtain ⟨M,w⟩ := h.enough D s
  exact ok M w

def MeasureAt.hull (m : MeasureAt κ) : Hull κ where
  inaccessible := m.inaccessible
  U := m.U
  proper := inferInstance
  free := m.free
  high := m.high
  countMeet := m.all_countable
  boundedValue := by
    intro f _ a h
    obtain ⟨b,hb⟩ := m.one (P := fun b : Iio a => fun i => f i = b.val)
      (MeasureAt.initial a) (h.mono fun i hi => ⟨⟨f i,hi⟩,rfl⟩)
    exact ⟨_,hb⟩
  rowMeet := by
    intro p _ Y s f h
    exact m.meet s h
  S := univ
  ident := trivial
  const_mem _ := trivial
  compose _ _ := trivial
  pair _ _ := trivial
  left := trivial
  right := trivial
  less := by
    intro f g _ _
    simpa only [not_lt] using m.dichotomy (fun i => f i < g i)
  same := by
    intro f g _ _
    exact m.dichotomy _
  later := by
    choose f hf using fun i => (m.high i).exists
    exact ⟨f,trivial,hf⟩
  chooseRow := by
    intro p _
    have aux (i) : ∃ j, (∃ j, p i j) → p i j := by
      by_cases h : ∃ j, p i j
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      exact ⟨i,fun e => (h e).elim⟩
    choose f hf using aux
    exact ⟨f,trivial,hf⟩
  trace _ _ := trivial

theorem MeasureAt.hasHulls (m : MeasureAt κ) : HasHulls κ :=
  ⟨m.inaccessible,fun _ _ => ⟨m.hull,fun _ _ _ _ => trivial⟩⟩

variable (h : κ.IsInaccessible)

theorem fine_all {I : Type} (sz : #I ≤ κ) {p : Hull κ → I → Prop}
    (m : ∀ i, ∀ᶠ M in fine h, p M i) : ∀ᶠ M in fine h, ∀ i, p M i := by
  have each (i) : ∃ D : Set (Operation κ), #D ≤ κ ∧
      ∀ M : Hull κ, (∀ d ∈ D, M.Supports d) → p M i := m i
  choose D size ok using each
  exact ⟨⋃ i, D i,(mk_iUnion_le D).trans
    ((mul_le_mul' sz (ciSup_le' size)).trans_eq (mul_eq_self h.aleph0_lt.le)),
    fun M w i => ok i M fun d m => w d (mem_iUnion.mpr ⟨i,m⟩)⟩

theorem fine_operation (d : Operation κ) : ∀ᶠ M in fine h, M.Supports d :=
  ⟨{d},(mk_singleton _).le.trans (one_le_aleph0.trans h.aleph0_lt.le),
    fun _ e => e d (mem_singleton _)⟩

theorem fine_member (f : Stage κ → Stage κ) : ∀ᶠ M in fine h, f ∈ M.S := by
  filter_upwards [fine_operation h (fun v => f (v 0))] with M t
  exact t (fun _ => id) (fun _ => M.ident)

theorem fine_good {Y : Type} (f : Stage κ → Y) : ∀ᶠ M in fine h, M.Good f :=
  fine_member h (fun i => number h (f i))

theorem fine_grid {Y : Type} (v : Stage κ → Stage κ → Y) :
    ∀ᶠ M in fine h, M.Grid v :=
  fine_good h (flatten h v)

theorem fine_stage : ∀ᶠ M in fine h, ∀ f : Stage κ → Stage κ, M.Good f ↔ f ∈ M.S := by
  let c : Stage κ → Stage κ := number h
  have inj : Function.Injective c := number_inj h (mk_ord_toType κ).le
  have : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne h.ne_zero)
  filter_upwards [fine_member h c,fine_member h (Function.invFun c)] with M a b
  intro f
  refine ⟨fun e => ?_,fun e => M.compose a e⟩
  have back := M.compose b (show (fun i => c (f i)) ∈ M.S from e)
  simpa only [Function.leftInverse_invFun inj _] using back

theorem Hull.enumeration {Y : Type} (small : #Y < κ) : ∃ i : Stage κ, Nonempty (Iio i ≃ Y) := by
  have l : (#Y).ord < Ordinal.type (fun x y : Stage κ => x < y) := by
    exact (ord_lt_ord.mpr small).trans_eq (Ordinal.type_toType κ.ord).symm
  obtain ⟨i,e⟩ := Ordinal.typein_surj (fun x y : Stage κ => x < y) l
  exact ⟨i,Cardinal.eq.mp ((congrArg Ordinal.card e).trans (card_ord _))⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
