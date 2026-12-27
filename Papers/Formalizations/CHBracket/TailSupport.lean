import Formalizations.CHBracket.StarTables
import Formalizations.CHBracket.FusionSupport

/-!
# Passing common coordinates through the cut at κ

All ground coordinates may be included at once. Control of a joined
condition then amounts to a single restriction on all its fibres.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} [OrderBot (Stage κ)] {D : Set M.W}

def tailSpec (old : range M.diag ⊆ D) : Restriction M.Pay where
  support := {i | i.val ∈ D}
  accepts _ v := v.val ∈ D
  unused _ := old (mem_range_self ⊥)

variable {q : M.Star} (old : range M.diag ⊆ D)

theorem controlled_tail (h : Controls (M.joined q) D) (x : A (Stage κ)) :
    (tailSpec old).Holds (q.tail x) := by
  have u := M.joined_link q
  have agree (y z : A M.Later) (e : EqOn y z (tailSpec old).support) :
      EqOn (M.weave x y) (M.weave x z) D := by
    intro i hi
    rcases M.split i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [M.weave_old,M.weave_old]
    rw [M.weave_new,M.weave_new]
    exact e (show i ∈ (tailSpec old).support from hi)
  refine ⟨fun i hi => h.supp ((u.later x i).mpr hi),?_,?_,?_⟩
  · intro y z e i hi
    have eq := h.outputs _ _ (agree y z e) (show i.val ∈ D from hi)
    rwa [u.output,u.output,M.weave_new,M.weave_new] at eq
  · intro y z e i ν
    have eq := h.payments _ _ (agree y z e) i.val ν
    rwa [u.laterPay,u.laterPay] at eq
  intro i ν y
  have v := h.values i.val ν (M.weave x y)
  rw [u.laterPay] at v
  exact v

theorem controlled_join (h : ∀ x, (tailSpec old).Holds (q.tail x)) :
    Controls (M.joined q) D := by
  have u := M.joined_link q
  have parts {x y : A M.W} (e : EqOn x y D) :
      M.pre x = M.pre y ∧ EqOn (M.post x) (M.post y) (tailSpec old).support :=
    ⟨funext fun i => e (old (mem_range_self i)),fun _ a => e a⟩
  refine ⟨old (mem_range_self ⊥),?_,?_,?_,?_⟩
  · intro i hi
    rcases M.split i with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact old (mem_range_self i)
    exact (h default).subset ((u.later default i).mp hi)
  · intro x y e i hi
    obtain ⟨a,b⟩ := parts e
    rw [← M.weave_parts x,← M.weave_parts y,u.output,u.output,a]
    rcases M.split i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [M.weave_old,M.weave_old]
    rw [M.weave_new,M.weave_new]
    exact (h _).outputs _ _ b (show i ∈ (tailSpec old).support from hi)
  · intro x y e i ν
    obtain ⟨a,b⟩ := parts e
    rw [← M.weave_parts x,← M.weave_parts y,a]
    rcases M.split i with ⟨i,rfl⟩|⟨i,rfl⟩
    · apply Chip.ext
      rw [u.oldPay,u.oldPay]
    rw [u.laterPay,u.laterPay]
    exact (h _).payments _ _ b i ν
  intro i ν x
  rw [← M.weave_parts x]
  rcases M.split i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [u.oldPay]
    exact old (mem_range_self _)
  rw [u.laterPay]
  exact (h _).values _ _ _

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
