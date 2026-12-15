import InfinitaryCombinatorics.Filters.Duality
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.BooleanAlgebra.Defs

/-! Saturation and the powerset quotient. Predicates modulo eventual
equality for the dual filter are exactly sets modulo the ideal. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Cardinal
universe u
variable {X ι : Type u} (J : SetIdeal X)

/-- The Boolean operations use the existing quotient by eventual equality.
Use locally to retain the generic lattice instances for germs. -/
abbrev quotientBoolean : BooleanAlgebra (Germ (dual J) Prop) where
  __ := (inferInstance : DistribLattice (Germ (dual J) Prop))
  compl := Germ.map Not
  top := ⊤
  bot := ⊥
  le_top _ := le_top
  bot_le _ := bot_le
  inf_compl_le_bot x := Germ.inductionOn x fun f =>
    Eventually.of_forall fun i => show (f i ∧ ¬ f i) → False from fun h => h.2 h.1
  top_le_sup_compl x := Germ.inductionOn x fun f =>
    Eventually.of_forall fun i => show True → (f i ∨ ¬ f i) from fun _ => em _

def classOf (s : Set X) : Germ (dual J) Prop := Germ.ofFun (fun i => i ∈ s)

theorem classOf_surjective : Function.Surjective (classOf J) := by
  intro x
  exact Germ.inductionOn x fun f => ⟨{i | f i},rfl⟩

theorem classOf_le (s t : Set X) :
    classOf J s ≤ classOf J t ↔ J.Small (· ∈ (s \ t : Set X)) := by
  change J.Small (fun x => ¬ (x ∈ s → x ∈ t)) ↔ _
  exact iff_of_eq (congrArg J.Small (funext fun _ => propext Classical.not_imp))

theorem classOf_eq (s t : Set X) :
    classOf J s = classOf J t ↔ J.Small (· ∈ (s \ t : Set X)) ∧ J.Small (· ∈ (t \ s : Set X)) := by
  rw [le_antisymm_iff,classOf_le,classOf_le]

theorem classOf_bot (s : Set X) :
    classOf J s = ⊥ ↔ J.Small (· ∈ s) := by
  rw [← le_bot_iff]
  change classOf J s ≤ classOf J ∅ ↔ _
  rw [classOf_le,diff_empty]

theorem classOf_disjoint (s t : Set X) :
    Disjoint (classOf J s) (classOf J t) ↔ J.Small (· ∈ (s ∩ t : Set X)) := by
  rw [disjoint_iff]
  exact classOf_bot J (s ∩ t)

def AntichainMod (f : ι → Set X) :=
  (∀ i, Positive J (f i)) ∧ ∀ i j, i ≠ j → J.Small (· ∈ (f i ∩ f j : Set X))

def Saturated (κ : Cardinal.{u}) :=
  ∀ ⦃ι : Type u⦄ (f : ι → Set X), AntichainMod J f → #ι < κ

theorem saturated_iff (κ : Cardinal.{u}) :
    Saturated J κ ↔ ∀ ⦃ι : Type u⦄ (g : ι → Germ (dual J) Prop),
      (∀ i, g i ≠ ⊥) → (∀ i j, i ≠ j → Disjoint (g i) (g j)) → #ι < κ := by
  constructor
  · intro h ι g hp hd
    choose f hf using fun i => classOf_surjective J (g i)
    apply h f
    exact ⟨fun i e => hp i ((hf i).symm.trans ((classOf_bot J _).mpr e)),
      fun i j e => (classOf_disjoint J _ _).mp (by rw [hf,hf]; exact hd i j e)⟩
  · intro h ι f ha
    exact h (fun i => classOf J (f i)) (fun i e => ha.1 i ((classOf_bot J _).mp e))
      (fun i j e => (classOf_disjoint J _ _).mpr (ha.2 i j e))

variable {J} {κ : Cardinal.{u}} {f : ι → Set X}

theorem AntichainMod.injective (h : AntichainMod J f) : Function.Injective f := by
  intro i j e
  by_contra n
  exact h.1 i (by simpa [← e] using h.2 i j n)

theorem Saturated.mono {μ : Cardinal.{u}} (h : Saturated J κ) (l : κ ≤ μ) :
    Saturated J μ := fun _ g e => (h g e).trans_le l

theorem Saturated.localize (h : Saturated J κ) (s : Set X) :
    Saturated (J.localize (· ∈ s)) κ := by
  intro ι g hg
  refine h (fun i => g i ∩ s) ⟨hg.1,fun i j e => ?_⟩
  exact J.subset_small (show J.Small (· ∈ ((g i ∩ g j) ∩ s : Set X)) from hg.2 i j e)
    (fun _ a => ⟨⟨a.1.1,a.2.1⟩,a.1.2⟩)

theorem saturated_succ_power (J : SetIdeal X) : Saturated J (Order.succ (2 ^ #X)) := by
  intro ι f h
  exact ((mk_le_of_injective h.injective).trans_eq mk_set).trans_lt (Order.lt_succ _)

/-- Remove the earlier pairwise overlaps. Only strict initial segments
need have cardinality below the completeness bound. -/
theorem AntichainMod.disjointify [LinearOrder ι] (h : AntichainMod J f)
    (hc : CompleteBelow J κ) (hi : ∀ i : ι, #(Iio i) < κ) :
    ∃ g : ι → Set X, (∀ i, g i ⊆ f i ∧ Positive J (g i) ∧ classOf J (g i) = classOf J (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (g i) (g j) := by
  let d (i : ι) := ⋃ j : Iio i, f i ∩ f j.val
  have hs (i) : J.Small (· ∈ d i) :=
    hc (hi i) (fun j : Iio i => f i ∩ f j.val) fun j => h.2 _ _ (ne_of_gt j.property)
  let g (i : ι) := f i \ d i
  have he (i) : classOf J (g i) = classOf J (f i) := by
    apply (classOf_eq J _ _).mpr
    refine ⟨J.subset_small J.empty_small (fun _ e => e.2 e.1.1),J.subset_small (hs i) ?_⟩
    intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩
  have hd (i j : ι) (l : i < j) : Disjoint (g i) (g j) := by
    exact Set.disjoint_left.mpr fun _ a b => b.2 (mem_iUnion.mpr ⟨⟨i,l⟩,b.1,a.1⟩)
  refine ⟨g,fun i => ⟨diff_subset,?_,he i⟩,fun i j e =>
    (lt_or_gt_of_ne e).elim (hd i j) (fun l => (hd j i l).symm)⟩
  intro e
  exact h.1 i ((classOf_bot J _).mp ((he i).symm.trans ((classOf_bot J _).mpr e)))

end InfinitaryCombinatorics.SetIdeal
