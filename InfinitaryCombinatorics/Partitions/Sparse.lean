import InfinitaryCombinatorics.Partitions.Calculus
import Mathlib.SetTheory.Cardinal.Regular

/-! Erdős–Dushnik–Miller. Work with subsets of one ground set, also
during the induction at singular cardinals. True is the countable target. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
namespace DushnikMiller

variable {V : Type u} {κ : Cardinal.{u}} {s : Set V}

theorem union_small {I : Type u} (hi : #I < κ.ord.cof) (hk : ℵ₀ ≤ κ)
    (a : I → Set V) (ha : ∀ i, #(a i) < κ) : #(⋃ i, a i) < κ :=
  (mk_iUnion_le a).trans_lt (mul_lt_of_lt hk (hi.trans_le (Ordinal.cof_ord_le _))
    (iSup_lt_of_lt_cof_ord hi ha))

theorem union_bounded {I : Type u} (hi : #I < κ) (hk : ℵ₀ ≤ κ)
    (a : I → Set V) {μ : Cardinal.{u}} (hm : μ < κ) (ha : ∀ i, #(a i) ≤ μ) :
    #(⋃ i, a i) < κ :=
  (mk_iUnion_le a).trans_lt (mul_lt_of_lt hk hi ((ciSup_le' ha).trans_lt hm))

theorem remove_small (hk : ℵ₀ ≤ κ) (hs : #s = κ) {t : Set V} (ht : #t < κ) :
    #(s \ t : Set V) = κ := by
  apply le_antisymm ((mk_le_mk_of_subset diff_subset).trans_eq hs)
  by_contra! h
  have sub : s ⊆ (s \ t) ∪ t := fun _ hx => or_iff_not_imp_right.mpr (fun hn => ⟨hx,hn⟩)
  exact hs.not_lt ((mk_le_mk_of_subset sub).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hk h ht)))

/-- Closed neighbourhoods always contain the vertex itself. -/
def block (c : PairColoring V Bool) (s : Set V) (x : V) :=
  insert x {y ∈ s | y ≠ x ∧ c.color x y = true}

variable (c : PairColoring V Bool)

theorem sparse (hk : ℵ₀ ≤ κ) (hs : #s = κ)
    (hn : ¬ ∃ t : Set V, #t = ℵ₀ ∧ c.Monochromatic t true) :
    ∃ t ⊆ s, #t = κ ∧ ∀ x ∈ t, #(block c t x) < κ := by
  classical
  by_contra! h
  let Y := {t : Set V // t ⊆ s ∧ #t = κ}
  have step (t : Y) : ∃ x ∈ t.val,
      #{y ∈ t.val | y ≠ x ∧ c.color x y = true} = κ := by
    obtain ⟨x,hx,he⟩ := h t.val t.property.1 t.property.2
    refine ⟨x,hx,le_antisymm ((mk_le_mk_of_subset (sep_subset _ _)).trans_eq t.property.2) ?_⟩
    by_contra! hl
    apply he.not_gt
    unfold block
    rw [mk_insert (by simp)]
    exact add_one_lt_of_lt hk hl
  choose p hp hc using step
  let next (t : Y) : Y := ⟨{y ∈ t.val | y ≠ p t ∧ c.color (p t) y = true},
    (sep_subset _ _).trans t.property.1,hc t⟩
  let q (n : ℕ) := Nat.rec (motive := fun _ => Y) ⟨s,Subset.rfl,hs⟩ (fun _ => next) n
  let f (n : ℕ) := p (q n)
  have dec : Antitone (fun n => (q n).val) := antitone_nat_of_succ_le (fun _ _ h => h.1)
  have edge (i j : ℕ) (hij : i < j) : f j ≠ f i ∧ c.color (f i) (f j) = true :=
    (show f j ∈ (next (q i)).val from dec (Nat.succ_le_of_lt hij) (hp (q j))).2
  have inj : Function.Injective f := fun i j he => le_antisymm
    (le_of_not_gt fun h => (edge j i h).1 he) (le_of_not_gt fun h => (edge i j h).1 he.symm)
  apply hn
  refine ⟨range f,by simpa using mk_range_eq_of_injective inj,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
  rcases lt_or_gt_of_ne (ne_of_apply_ne f he) with h|h
  · exact (edge i j h).2
  · exact (c.symm _ _).trans (edge j i h).2

/-- A sequence of small initial segments indexed by the cofinality. -/
abbrev Index (κ : Cardinal.{u}) := κ.ord.cof.ord.ToType

theorem indices (hk : ℵ₀ ≤ κ) :
    ∃ d : Index κ → Cardinal.{u}, (∀ i, d i < κ) ∧
      (κ.ord.cof < κ → ∀ μ < κ, ∃ i, μ < d i) ∧
      (∀ μ < κ, ∃ i, μ ≤ d i) := by
  obtain ⟨a,ha,he⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at he
  obtain ⟨e⟩ : Nonempty (Index κ ≃ a) := Cardinal.eq.mp ((mk_ord_toType _).trans he.symm)
  let D (i : Index κ) := Iic (e i).val
  have cover : (univ : Set κ.ord.ToType) ⊆ ⋃ i, D i := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := ha x
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨i,by unfold D; rw [hi]; exact hxy⟩
  refine ⟨fun i => #(D i),fun i => ?_,fun h μ hm => ?_,fun μ hm => ?_⟩
  · exact (mk_Iic_lt _ (by rw [mk_ord_toType,Ordinal.type_toType])
      (by rwa [mk_ord_toType])).trans_eq (mk_ord_toType _)
  · by_contra! ht
    have small := union_bounded ((mk_ord_toType _).trans_lt h) hk D hm ht
    exact (mk_univ.trans (mk_ord_toType _)).not_lt ((mk_le_mk_of_subset cover).trans_lt small)
  · obtain ⟨x,hx⟩ := Ordinal.typein_surj (o := μ.ord) (· < · : κ.ord.ToType → κ.ord.ToType → Prop)
      (by rw [Ordinal.type_toType]; exact ord_lt_ord.mpr hm)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ x))
    have he : #(Iio x) = μ := by
      exact (congrArg Ordinal.card hx).trans (card_ord _)
    exact ⟨i,he.ge.trans (mk_le_mk_of_subset (fun _ h => (show _ < x from h).le.trans (show x ≤ (e i).val from hi)))⟩

end DushnikMiller
end InfinitaryCombinatorics
