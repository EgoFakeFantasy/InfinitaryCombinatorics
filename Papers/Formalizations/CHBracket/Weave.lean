import Formalizations.CHBracket.Rep
import Formalizations.CHBracket.BundleCut

/-!
# Splitting an address at the least nonconstant ordinal
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ)

abbrev Later := Ici M.first

instance : Nontrivial M.Later := by
  obtain ⟨j,hj⟩ := M.exists_later M.first
  exact ⟨⟨⟨M.first,mem_Ici.mpr le_rfl⟩,⟨j,mem_Ici.mpr hj.le⟩,fun e => hj.ne (congrArg Subtype.val e)⟩⟩

theorem split (i : M.W) :
    (∃ j : Stage κ, M.diag j = i) ∨ (∃ j : M.Later, j.val = i) := by
  rcases lt_or_ge i M.first with l|l
  · exact .inl ((M.before_iff _).mp l)
  exact .inr ⟨⟨_,l⟩,rfl⟩

theorem earlier (i : Stage κ) (j : M.Later) : M.diag i < j.val :=
  (M.before _).trans_le j.property

def weave (x : A (Stage κ)) (y : A M.Later) : A M.W :=
  fun i => if h : i < M.first then x ((M.before_iff i).mp h).choose
    else y ⟨i,le_of_not_gt h⟩

def pre (z : A M.W) : A (Stage κ) := z ∘ M.diag
def post (z : A M.W) : A M.Later := z ∘ Subtype.val

@[simp] theorem weave_old (x y) (i : Stage κ) : M.weave x y (M.diag i) = x i := by
  rw [weave,dite_eq_left (M.before i)]
  exact congrArg x (M.diag_inj (((M.before_iff _).mp (M.before i)).choose_spec))

@[simp] theorem weave_new (x y) (i : M.Later) : M.weave x y i.val = y i :=
  dite_eq_right (not_lt_of_ge i.property)

@[simp] theorem pre_weave (x y) : M.pre (M.weave x y) = x := funext (M.weave_old _ _)
@[simp] theorem post_weave (x y) : M.post (M.weave x y) = y := funext (M.weave_new _ _)
@[simp] theorem weave_parts (z : A M.W) : M.weave (M.pre z) (M.post z) = z := by
  funext i
  rcases M.split i with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact M.weave_old _ _ _
  exact M.weave_new _ _ _

theorem pre_cont : Continuous M.pre := continuous_pi fun _ => continuous_apply _
theorem post_cont : Continuous M.post := continuous_pi fun _ => continuous_apply _

theorem weave_cont {B : Type} [TopologicalSpace B] {x : B → A (Stage κ)} {y : B → A M.Later}
    (u : Continuous x) (v : Continuous y) : Continuous fun b => M.weave (x b) (y b) := by
  refine continuous_pi fun i => ?_
  rcases M.split i with ⟨a,rfl⟩|⟨a,rfl⟩
  · simp only [weave_old]
    exact (continuous_apply _).comp u
  simp only [weave_new]
  exact (continuous_apply _).comp v

theorem same_old {i : Stage κ} {z w : A M.W} :
    Same (M.diag i) z w ↔ Same i (M.pre z) (M.pre w) := by
  refine ⟨fun h _ l => h _ (M.diag_le.mpr l),fun h j hj => ?_⟩
  obtain ⟨k,rfl⟩ := (M.before_iff _).mp (hj.trans_lt (M.before i))
  exact h k (M.diag_le.mp hj)

theorem prev_old {i : Stage κ} {z w : A M.W} :
    Prev (M.diag i) z w ↔ Prev i (M.pre z) (M.pre w) := by
  refine ⟨fun h _ l => h _ (M.diag_lt.mpr l),fun h j hj => ?_⟩
  obtain ⟨k,rfl⟩ := (M.before_iff _).mp (hj.trans (M.before i))
  exact h k (M.diag_lt.mp hj)

theorem same_new {i : M.Later} {z w : A M.W} :
    Same i.val z w ↔ M.pre z = M.pre w ∧ Same i (M.post z) (M.post w) := by
  refine ⟨fun h => ⟨funext fun j => h _ (M.earlier j i).le,fun j hj => h j.val hj⟩,
    fun h j hj => ?_⟩
  rcases M.split j with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrFun h.1 k
  exact h.2 k hj

theorem prev_new {i : M.Later} {z w : A M.W} :
    Prev i.val z w ↔ M.pre z = M.pre w ∧ Prev i (M.post z) (M.post w) := by
  refine ⟨fun h => ⟨funext fun j => h _ (M.earlier j i),fun j hj => h j.val hj⟩,
    fun h j hj => ?_⟩
  rcases M.split j with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrFun h.1 k
  exact h.2 k hj

variable [OrderBot (Stage κ)]
abbrev Pay (i : M.Later) := Chip i.val
abbrev Step (s : WithTop M.Later) := Family (@Chip (Stage κ) _) M.Pay s
abbrev Star := M.Step ⊤

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
