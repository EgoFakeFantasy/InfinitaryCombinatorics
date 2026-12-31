import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization
import Formalizations.CHBracket.SentenceModels
import Formalizations.CHBracket.CountableClubs
import Formalizations.CHBracket.DefRelation

/-!
# Relativization to a transitive member of any structure

Use the existing Lévy relativization syntax. No membership-relation
code is needed for a substructure with the inherited membership relation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

namespace Inside
variable {M : Structure.{1}} {X : M.Domain}

abbrev part (M : Structure.{1}) (X : M.Domain) (p : ∃ x, M.mem x X) : Structure.{1} :=
  ⟨{x // M.mem x X},⟨⟨_,p.choose_spec⟩⟩,fun x y => M.mem x.val y.val⟩

variable (t : M.TransitiveSet X) {p : ∃ x, M.mem x X}

include t in
theorem incl (a b : (part M X p).Domain) :
    M.MemberSubset a.val b.val ↔ (part M X p).MemberSubset a b :=
  ⟨fun h x => h x.val,fun h x u => h ⟨x,t _ a.property x u⟩ u⟩

include t in
theorem same (a b : (part M X p).Domain) :
    M.SameMembers a.val b.val ↔ (part M X p).SameMembers a b := by
  refine ⟨fun h x => h x.val,fun h x => ⟨fun k => ?_,fun k => ?_⟩⟩
  · exact (h ⟨x,t _ a.property _ k⟩).mp k
  exact (h ⟨x,t _ b.property _ k⟩).mpr k

variable {n d : ℕ}

include t in
theorem exact_rel (φ : Formula 1 n) (closed : φ.FreeClosed) (η : Env (part M X p) n)
    (ρ : Env M d) (U : Term d) (g : Fin n → Term d) (u : U.eval ρ = X)
    (eq : ∀ i, (g i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (lr_rel_m φ U g) ↔ Formula.satisfies η φ := by
  have entry {n d} (η : Env (part M X p) n) (ρ : Env M d) (g : Fin n → Term d)
      (eq : ∀ i, (g i).eval ρ = (η.bound i).val) (s : Term n) (h : s.freeSupport = []) :
      (s.bind g).eval ρ = (s.eval η).val := by
    cases s with
    | free _ => simp at h
    | bound i => exact eq i
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at closed
  case falsum | truth =>
    simp only [lr_rel_m,Formula.satisfies_falsum_iff,Formula.satisfies_truth_iff]
  case mem a b =>
    simp only [lr_rel_m,Formula.satisfies_mem_iff,entry η ρ g eq a closed.1,
      entry η ρ g eq b closed.2]
  case atom r hr v =>
    cases r
    · simpa only [lr_rel_m,Formula.satisfies_atom_extensionalEq_iff,Structure.SameMembers,
        Definitional.TermVector.get_bind,entry η ρ g eq (v 0) (closed 0),
        entry η ρ g eq (v 1) (closed 1)] using same t ((v 0).eval η) ((v 1).eval η)
    · simpa only [lr_rel_m,Formula.satisfies_atom_subset_iff,Structure.MemberSubset,
        Definitional.TermVector.get_bind,entry η ρ g eq (v 0) (closed 0),
        entry η ρ g eq (v 1) (closed 1)] using incl t ((v 0).eval η) ((v 1).eval η)
  case neg a ih =>
    rw [lr_rel_m,Formula.satisfies_neg_iff,Formula.satisfies_neg_iff]
    exact not_congr (ih closed η ρ U g u eq)
  case conj a b f k | disj a b f k | imp a b f k | iff a b f k =>
    simp only [lr_rel_m,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,f closed.1 η ρ U g u eq,
      k closed.2 η ρ U g u eq]
  case existsE a ih | forallE a ih =>
    have step (x : (part M X p).Domain) := ih closed (η.push x) (ρ.push x.val) U.weaken
      (Fin.cases .newest (fun i => (g i).weaken))
      ((Definitional.Term.eval_weaken _ _ _).trans u)
      (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken ρ x.val (g i)).trans (eq i)))
    first
    | rw [lr_rel_m,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,u]
      exact ⟨fun ⟨x,h,k⟩ => ⟨⟨x,h⟩,(step ⟨x,h⟩).mp k⟩,
        fun ⟨x,k⟩ => ⟨_,x.property,(step x).mpr k⟩⟩
    | rw [lr_rel_m,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,u]
      exact ⟨fun h x => (step x).mp (h _ x.property),fun h x k => (step ⟨x,k⟩).mpr (h _)⟩

def relative (s : Sentence) (U : Term d) := lr_rel_m s.formula U Fin.elim0

theorem closed (s : Sentence) (U : Term d) (h : U.freeSupport = []) :
    (relative s U).FreeClosed := lr_rel_closed_l _ s.freeClosed _ _ h (fun i => i.elim0)

include t in
theorem sentence (s : Sentence) (ρ : Env M d) (U : Term d) (u : U.eval ρ = X)
    (a : ∃ x, M.mem x X) :
    Formula.satisfies ρ (relative s U) ↔ (part M X a).SatisfiesSentence s := by
  rw [Object.at_env _ (part M X a).nonempty.some]
  exact exact_rel t _ s.freeClosed _ ρ U Fin.elim0 u (fun i => i.elim0)

end Inside
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
