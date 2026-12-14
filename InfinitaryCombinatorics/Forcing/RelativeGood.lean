import InfinitaryCombinatorics.Forcing.Successor
import InfinitaryCombinatorics.Forcing.TailValue

/-! Goodness over an intermediate complete Boolean subalgebra for
eventual relations. The test quantifies over all intermediate challenge
names, and compares the actual Boolean values on each region. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  [CompleteBooleanAlgebra C] {D E : ℕ → Type} {R : ∀ n, D n → E n → Prop}
  {θ : Cardinal} {e : CompleteLatticeHom A B} {d : CompleteLatticeHom B C}

def liftName (e : CompleteLatticeHom A B) (v : ∀ n, D n → A) (n) (a : D n) :=
  e (v n a)

theorem PartitionName.liftName (e : CompleteLatticeHom A B) {v : ∀ n, D n → A}
    (h : PartitionName v) : PartitionName (Forcing.liftName e v) :=
  ⟨fun n => by rw [show (⨆ a, Forcing.liftName e v n a) = e (⨆ a, v n a) from
    (map_iSup e _).symm,h.1,map_top],
   fun n a b ne => (map_inf e _ _).symm.trans
    ((congrArg e (h.2 n a b ne)).trans (map_bot _))⟩

theorem lift_tail (e : CompleteLatticeHom A B) (x : ∀ n, D n → A) (y : ∀ n, E n → A) :
    tailValue R (liftName e x) (liftName e y) = e (tailValue R x y) := by
  simp only [tailValue,liftName,map_iSup,map_iInf,map_compl',map_inf]

/-- H consists of fewer than θ response names over A. In any region
where a B-response works, one of those responses must already work.
The witnessing member is allowed to vary between regions. -/
def RelativeGood (R : ∀ n, D n → E n → Prop) (θ : Cardinal)
    (e : CompleteLatticeHom A B) : Prop :=
  ∀ v : ∀ n, E n → B, PartitionName v →
    ∃ H : Set (∀ n, E n → A), H.Nonempty ∧ #H < θ ∧ (∀ y ∈ H, PartitionName y) ∧
      ∀ x : ∀ n, D n → A, PartitionName x →
        tailValue R (liftName e x) v ≤ e (⨆ y ∈ H, tailValue R x y)

theorem RelativeGood.trans (reg : θ.IsRegular) (l : RelativeGood R θ e)
    (r : RelativeGood R θ d) : RelativeGood R θ (d.comp e) := by
  intro v hv
  obtain ⟨S,ne,small,valid,upper⟩ := r v hv
  choose H hn hs ok test using fun s : S => l _ (valid _ s.property)
  obtain ⟨s,mem⟩ := ne
  refine ⟨⋃ i, H i,(hn ⟨s,mem⟩).mono (subset_iUnion _ _),
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr hs,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ok i y hi
  intro x hx
  refine (upper _ (hx.liftName e)).trans (OrderHomClass.mono d
    (iSup_le fun y => iSup_le fun hy => ?_))
  exact (test ⟨y,hy⟩ x hx).trans (OrderHomClass.mono e (iSup_le fun a => iSup_le fun ha =>
    le_iSup_of_le a (le_iSup_of_le (mem_iUnion_of_mem (⟨y,hy⟩ : S) ha) le_rfl)))

theorem RelativeGood.ground (reg : θ.IsRegular) (h : RelativeGood R θ e)
    (good : ∀ y : ∀ n, E n → A, PartitionName y →
      GoodAt (Tail R) θ (fun x => tailValue R (checkName A x) y))
    {v : ∀ n, E n → B} (hv : PartitionName v) :
    GoodAt (Tail R) θ (fun x => tailValue R (checkName B x) v) := by
  obtain ⟨S,ne,small,valid,upper⟩ := h _ hv
  choose H hn hs test using fun s : S => good _ (valid _ s.property)
  obtain ⟨s,mem⟩ := ne
  refine ⟨⋃ i, H i,(hn ⟨s,mem⟩).mono (subset_iUnion _ _),
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr hs,fun x hx => ?_⟩
  have check : liftName e (checkName A x) = checkName B x := by
    funext n a
    by_cases l : x n = a <;> simp [liftName,checkName,l]
  have zero : (⨆ y ∈ S, tailValue R (checkName A x) y) = ⊥ :=
    iSup_eq_bot.mpr fun y => iSup_eq_bot.mpr fun hy =>
      test ⟨y,hy⟩ x (fun a ha => hx a (mem_iUnion_of_mem (⟨y,hy⟩ : S) ha))
  have u := upper _ (check_partition x)
  rw [check,zero,map_bot] at u
  exact bot_unique u


end InfinitaryCombinatorics.Forcing
