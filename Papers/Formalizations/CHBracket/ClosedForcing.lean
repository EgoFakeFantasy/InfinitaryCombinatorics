import Formalizations.CHBracket.InternalComparison
import YesMetaZFC.Model.Forcing.TwoStep.Basic

/-!
# Force a sentence using only the carrier, relation and condition

The carrier is used both as the excluded condition and for unused free
variables. The generic truth equivalence here also applies to nonstandard
ground models.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{1}} {B R p : M.Domain} {g : M.Domain → Prop}


def ForcesAt (M : Structure.{1}) (t : Sentence) (B R p : M.Domain) : Prop :=
  Forces_d M B R B t.formula ⟨Fin.elim0,fun _ => B⟩ p

def closedForce_m (t : Sentence) {n} (B R p : Term n) : Formula 1 n :=
  force_at_m t.formula Fin.elim0 B R B p

@[simp] theorem closedForce_m_freeClosed (t : Sentence) {n} (B R p : Term n)
    (c : B.freeSupport = []) (r : R.freeSupport = []) (h : p.freeSupport = []) :
    (closedForce_m t B R p).FreeClosed :=
  force_at_closed_l t.formula _ _ _ _ _ t.freeClosed (fun i => Fin.elim0 i) c r c h

theorem closedForce_sat_l (ext : Extensional M) (t : Sentence) {n}
    (ρ : Env M n) (B R p : Term n) :
    Formula.satisfies ρ (closedForce_m t B R p) ↔
      ForcesAt M t (B.eval ρ) (R.eval ρ) (p.eval ρ) := by
  refine (force_at_anchor_sat_l ext t.formula t.freeClosed ρ Fin.elim0 B R B p B).trans ?_
  exact forces_env_l ext _ t.freeClosed _ _ (fun i => Fin.elim0 i) _

theorem truth (zf : M.Models ZF) (O : Cond_order_d M B R B)
    (gen : Generic_d M B R B g) (t : Sentence) :
    (∃ p, g p ∧ ForcesAt M t B R p) ↔
      (extension_l M zf B R B g).SatisfiesSentence t := by
  let N := extension_l M zf B R B g
  rw [Object.at_env t N.nonempty.some]
  exact forcing_closed_truth_l zf O gen _ t.freeClosed
    ⟨Fin.elim0,fun _ => B⟩ ⟨Fin.elim0,fun _ => N.nonempty.some⟩ (fun i => Fin.elim0 i)

theorem force_lower (zf : M.Models ZF) (O : Cond_order_d M B R B) {s : Sentence}
    (hp : M.mem p B) {q} (le : Below_d M B R B q p)
    (h : ForcesAt M s B R p) : ForcesAt M s B R q :=
  (forces_closed_regular_l O zf s.formula s.freeClosed
    ⟨Fin.elim0,fun _ => B⟩ (fun i => Fin.elim0 i)).1 p q hp le h

theorem contrary (zf : M.Models ZF) (O : Cond_order_d M B R B) {s : Sentence}
    (hp : M.mem p B) (nz : p ≠ B) (h : ¬ ForcesAt M s B R p) :
    ∃ q, Below_d M B R B q p ∧ ForcesAt M (Object.negate s) B R q := by
  by_contra k
  apply h
  refine (forces_closed_regular_l O zf s.formula s.freeClosed
    ⟨Fin.elim0,fun _ => B⟩ (fun i => Fin.elim0 i)).2 p hp nz ?_
  intro q le
  by_contra n
  refine k ⟨q,le,?_⟩
  exact (forces_neg_l zf.1 s.formula ⟨Fin.elim0,fun _ => B⟩ q).mpr (fun r a b => n ⟨r,a,b⟩)

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
