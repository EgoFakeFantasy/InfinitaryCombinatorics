import Formalizations.CHBracket.LocalMaps

/-!
# The well-founded index of the first ultrapower

The range of the constants is an initial segment. The first omitted
point need not be represented by the identity function for a nonnormal
ultrafilter.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ)

abbrev W := {x : Germ M.U (Stage κ) // ∃ f ∈ M.S, Germ.ofFun f = x}

def form (f : Stage κ → Stage κ) (a : f ∈ M.S) : M.W := ⟨Germ.ofFun f, f,a,rfl⟩

def diag (a : Stage κ) : M.W := M.form _ (M.const_mem a)

theorem onto (x : M.W) : ∃ f, ∃ a : f ∈ M.S, M.form f a = x := by
  obtain ⟨f,a,e⟩ := x.property
  exact ⟨f,a,Subtype.ext e⟩

theorem form_le {f g : Stage κ → Stage κ} {a : f ∈ M.S} {b : g ∈ M.S} :
    M.form f a ≤ M.form g b ↔ ∀ᶠ i in M.U, f i ≤ g i := Germ.coe_le

theorem form_eq {f g : Stage κ → Stage κ} {a : f ∈ M.S} {b : g ∈ M.S} :
    M.form f a = M.form g b ↔ ∀ᶠ i in M.U, f i = g i := Subtype.ext_iff.trans Germ.coe_eq

instance instLinearOrder : LinearOrder M.W where
  le_total := by
    intro x y
    obtain ⟨f,a,rfl⟩ := M.onto x
    obtain ⟨g,b,rfl⟩ := M.onto y
    rcases M.less a b with l|l
    · exact Or.inl (M.form_le.mpr (l.mono fun _ e => e.le))
    exact Or.inr (M.form_le.mpr l)
  toDecidableLE := Classical.decRel _

theorem form_lt {f g : Stage κ → Stage κ} {a : f ∈ M.S} {b : g ∈ M.S} :
    M.form f a < M.form g b ↔ ∀ᶠ i in M.U, f i < g i := by
  refine ⟨fun l => (M.less a b).resolve_right fun h => l.not_ge (M.form_le.mpr h),fun h => ?_⟩
  refine lt_of_not_ge fun u => ?_
  obtain ⟨i,e,l⟩ := (h.and (M.form_le.mp u)).exists
  exact e.not_ge l

theorem diag_lt {i j : Stage κ} : M.diag i < M.diag j ↔ i < j :=
  M.form_lt.trans eventually_const
theorem diag_le {i j : Stage κ} : M.diag i ≤ M.diag j ↔ i ≤ j :=
  M.form_le.trans eventually_const
theorem diag_inj : Function.Injective M.diag := fun _ _ e =>
  le_antisymm (M.diag_le.mp e.le) (M.diag_le.mp e.ge)

instance instOrderBot [OrderBot (Stage κ)] : OrderBot M.W where
  bot := M.diag ⊥
  bot_le x := by
    obtain ⟨f,a,rfl⟩ := M.onto x
    exact M.form_le.mpr (Eventually.of_forall fun _ => bot_le)

def component (i : Stage κ) (x : M.W) : Stage κ := (M.onto x).choose i

theorem component_mem (x : M.W) : (fun i => M.component i x) ∈ M.S :=
  (M.onto x).choose_spec.choose

@[simp] theorem of_component (x : M.W) : M.form _ (M.component_mem x) = x :=
  (M.onto x).choose_spec.choose_spec

theorem proj_diag (a : Stage κ) : ∀ᶠ i in M.U, M.component i (M.diag a) = a :=
  M.form_eq.mp (M.of_component (M.diag a))

theorem proj_form (f : Stage κ → Stage κ) (a : f ∈ M.S) :
    ∀ᶠ i in M.U, M.component i (M.form f a) = f i :=
  M.form_eq.mp (M.of_component (M.form f a))

theorem proj_lt {a b : M.W} (lt : a < b) :
    ∀ᶠ i in M.U, M.component i a < M.component i b :=
  (M.form_lt (a := M.component_mem a) (b := M.component_mem b)).mp (by simpa using lt)

theorem proj_compare (a b : M.W) :
    ∀ᶠ i in M.U, (M.component i a < M.component i b ↔ a < b) := by
  rcases lt_trichotomy a b with lt|rfl|lt
  · exact (M.proj_lt lt).mono fun _ l => iff_of_true l lt
  · exact Eventually.of_forall fun _ => by simp
  exact (M.proj_lt lt).mono fun _ l => iff_of_false l.not_gt lt.not_gt

instance instWellFounded : WellFoundedLT M.W := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨fun ⟨f,h⟩ => ?_⟩
  obtain ⟨i,hi⟩ := (M.all_countable (fun n => M.proj_lt (h n))).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α := Stage κ))).false ⟨fun n => M.component i (f n),hi⟩

theorem constant_below {x : M.W} {a : Stage κ} (l : x < M.diag a) :
    ∃ y : Stage κ, x = M.diag y := by
  obtain ⟨f,u,rfl⟩ := M.onto x
  have h : ∀ᶠ i in M.U, f i < a := M.form_lt.mp l
  obtain ⟨y,e⟩ := M.boundedValue u a h
  exact ⟨y,M.form_eq.mpr e⟩

def beyond : Set M.W := {x | ∀ i, M.diag i < x}

theorem long : M.beyond.Nonempty :=
  ⟨M.form id M.ident,fun i => M.form_lt.mpr (M.high i)⟩

def first := wellFounded_lt.min M.beyond M.long

theorem before (i : Stage κ) : M.diag i < M.first :=
  (show M.first ∈ M.beyond from wellFounded_lt.min_mem M.beyond M.long) i

theorem before_iff (x : M.W) : x < M.first ↔ ∃ i, M.diag i = x := by
  refine ⟨fun l => ?_,fun ⟨i,e⟩ => e ▸ M.before i⟩
  have no : ¬ ∀ i, M.diag i < x := fun h => wellFounded_lt.not_lt_min M.beyond h l
  obtain ⟨i,h⟩ := not_forall.mp no
  rcases (le_of_not_gt h).eq_or_lt with e|e
  · exact ⟨i,e.symm⟩
  obtain ⟨j,hj⟩ := M.constant_below e
  exact ⟨j,hj.symm⟩

theorem exists_later (x : M.W) : ∃ y, x < y := by
  obtain ⟨f,d,hf⟩ := M.later
  refine ⟨M.form _ (M.compose d (M.component_mem x)),?_⟩
  exact (M.of_component x).symm.trans_lt (M.form_lt.mpr (Eventually.of_forall fun _ => hf _))

@[instance_reducible] def botStructure : OrderBot (Stage κ) := by
  have h : (Set.univ : Set (Stage κ)).Nonempty := by
    have : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne M.inaccessible.ne_zero)
    exact Set.univ_nonempty
  exact { bot := wellFounded_lt.min _ h, bot_le := fun a =>
    le_of_not_gt (wellFounded_lt.not_lt_min _ (Set.mem_univ a)) }

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
