import InfinitaryCombinatorics.Forcing.Boolean.Quotient

/-! Truth at a point of the external algebra. For quantifiers we use
fullness of the name hierarchy, not completeness of an ultrafilter. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {n : Nat}

theorem body_congr (ρ : Assignment B n) (p : Formula 1 (n+1)) (x y : Name B) :
    Name.eqv x y ⊓ value (ρ.push x) p ≤ value (ρ.push y) p := by
  apply subst_le
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact le_top.trans_eq (Name.refl (ρ.bound i)).symm
  · intro i
    exact le_top.trans_eq (Name.refl (ρ.free i)).symm

namespace Point
variable (U : Point B)

def env (ρ : Assignment B n) : Env U.model n :=
  ⟨fun i => U.proj (ρ.bound i), fun i => U.proj (ρ.free i)⟩

theorem env_push (ρ : Assignment B n) (x : Name B) :
    U.env (ρ.push x) = (U.env ρ).push (U.proj x) := by
  unfold env Env.push
  apply congrArg₂ Env.mk _ rfl
  funext i
  cases i using Fin.cases <;> rfl

theorem eval_term (ρ : Assignment B n) (x : Term n) :
    Definitional.Term.eval (U.env ρ) x = U.proj (term ρ x) := by
  cases x <;> rfl

theorem truth (p : Formula 1 n) (ρ : Assignment B n) :
    Formula.satisfies (U.env ρ) p ↔ U.holds (value ρ p) := by
  induction p with
  | falsum => simp only [Formula.satisfies_falsum_iff, value, U.bot, iff_self]
  | truth => simp only [Formula.satisfies_truth_iff, value, U.top, iff_self]
  | mem x y => rw [Formula.satisfies_mem_iff, U.eval_term, U.eval_term, U.mem, value]
  | atom sym h args =>
    cases sym with
    | extensionalEq =>
      rw [Formula.satisfies_atom_extensionalEq_iff, U.eval_term, U.eval_term, value, ← U.eq]
      exact ⟨U.extensional.eq_of_same_members _ _, fun e t => by rw [e]⟩
    | subset =>
      rw [Formula.satisfies_atom_subset_iff, U.eval_term, U.eval_term, value, U.subset]
  | neg p ih => rw [Formula.satisfies_neg_iff, value, U.compl, ih]
  | conj p q hp hq => rw [Formula.satisfies_conj_iff, value, U.inf, hp, hq]
  | disj p q hp hq => rw [Formula.satisfies_disj_iff, value, U.sup, hp, hq]
  | imp p q hp hq => rw [Formula.satisfies_imp_iff, value, U.imp, hp, hq]
  | iff p q hp hq =>
    rw [Formula.satisfies_iff_iff, value, U.inf, U.imp, U.imp, hp, hq]
    exact iff_iff_implies_and_implies
  | forallE p ih =>
    rw [Formula.satisfies_forall_iff, value, U.meet _ (body_congr ρ p), U.onto.forall]
    exact forall_congr' fun x => by rw [← U.env_push]; exact ih _
  | existsE p ih =>
    rw [Formula.satisfies_exists_iff, value, U.join _ (body_congr ρ p), U.onto.exists]
    exact exists_congr fun x => by rw [← U.env_push]; exact ih _

end Point
end InfinitaryCombinatorics.Forcing.Boolean
