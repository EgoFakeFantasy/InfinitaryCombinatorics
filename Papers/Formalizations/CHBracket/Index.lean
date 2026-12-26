import Formalizations.CHBracket.Measure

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

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ)

abbrev W := Germ M.U (Stage κ)

def diag : Stage κ → M.W := Germ.const

def form (f : Stage κ → Stage κ) : M.W := Germ.ofFun f

theorem diag_lt {i j : Stage κ} : M.diag i < M.diag j ↔ i < j := Germ.const_lt_iff
theorem diag_le {i j : Stage κ} : M.diag i ≤ M.diag j ↔ i ≤ j := Germ.const_le_iff
theorem diag_inj : Function.Injective M.diag := fun _ _ e => Germ.const_inj.mp e

theorem form_lt {f g : Stage κ → Stage κ} :
    M.form f < M.form g ↔ ∀ᶠ i in M.U, f i < g i := Germ.coe_lt

theorem form_eq {f g : Stage κ → Stage κ} :
    M.form f = M.form g ↔ ∀ᶠ i in M.U, f i = g i := Germ.coe_eq

theorem onto : Function.Surjective M.form := fun x =>
  Germ.inductionOn x (fun f => ⟨f,rfl⟩)

def component (i : Stage κ) (x : M.W) : Stage κ := (M.onto x).choose i

@[simp] theorem of_component (x : M.W) : M.form (fun i => M.component i x) = x :=
  (M.onto x).choose_spec

theorem proj_diag (a : Stage κ) : ∀ᶠ i in M.U, M.component i (M.diag a) = a :=
  (M.form_eq (g := fun _ => a)).mp (M.of_component _)

theorem proj_form (f : Stage κ → Stage κ) :
    ∀ᶠ i in M.U, M.component i (M.form f) = f i :=
  M.form_eq.mp (M.of_component _)

theorem proj_lt {a b : M.W} (lt : a < b) :
    ∀ᶠ i in M.U, M.component i a < M.component i b :=
  M.form_lt.mp (by simpa using lt)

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
  obtain ⟨f,rfl⟩ := M.onto x
  have h : ∀ᶠ i in M.U, f i < a := M.form_lt.mp l
  obtain ⟨y,e⟩ := M.one (initial a) (P := fun y i => f i = y.val)
    (h.mono fun i u => ⟨⟨_,u⟩,rfl⟩)
  exact ⟨y.val,M.form_eq.mpr e⟩

def beyond : Set M.W := {x | ∀ i, M.diag i < x}

theorem long : M.beyond.Nonempty :=
  ⟨M.form id,fun i => M.form_lt.mpr (M.high i)⟩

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
  choose f hf using fun a : Stage κ => (M.high a).exists
  exact ⟨M.form (fun i => f (M.component i x)),by
    conv => lhs; rw [← M.of_component x]
    exact M.form_lt.mpr (Eventually.of_forall fun _ => hf _)⟩

@[instance_reducible] def botStructure : OrderBot (Stage κ) := by
  have h : (Set.univ : Set (Stage κ)).Nonempty := by
    have : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne M.inaccessible.ne_zero)
    exact Set.univ_nonempty
  exact { bot := wellFounded_lt.min _ h, bot_le := fun a =>
    le_of_not_gt (wellFounded_lt.not_lt_min _ (Set.mem_univ a)) }

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
