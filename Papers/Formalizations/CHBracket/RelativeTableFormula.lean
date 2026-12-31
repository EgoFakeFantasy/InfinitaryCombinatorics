import Formalizations.CHBracket.RelativeDiagonal

/-!
# Transporting a bounded truth table with arbitrary parameters

The test formula may be unbounded. Only the two indices of its
table are restricted to the carrier. The formula uses two extra
slots for this carrier and the table itself.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Matrix
variable {n : ℕ}

def slots : Fin (n+2) → Term (n+4) :=
  Fin.cases (.bound 0) (Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ.succ))

theorem slots_closed (i : Fin (n+2)) : (slots i).freeSupport = [] := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

def describes (p : BinarySchema n) : Formula 1 (n+2) :=
  Formula.forallMem (.bound 1) (Formula.forallMem (.bound 2)
    (.iff (rd_entry0_m (.bound 1) (.bound 0) (.bound 2)) (p.code.erase.bind slots)))

theorem closed (p : BinarySchema n) : (describes p).FreeClosed := by
  apply (Formula.forallMem_freeClosed _ _).mpr
  refine ⟨rfl,(Formula.forallMem_freeClosed _ _).mpr ⟨rfl,?_⟩⟩
  exact ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ slots_closed _).mpr p.code.closed⟩

theorem reads (e : Extensional S) (p : BinarySchema n) (ρ : Env S n) (d F) :
    Formula.satisfies ((ρ.push d).push F) (describes p) ↔
      ∀ i, S.mem i d → ∀ a, S.mem a d → (Rd_entry_d i a F ↔ p.denote ρ i a) := by
  simp only [describes,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
    rd_entry0_sat_l e,Formula.satisfies_bind,BinarySchema.denote_iff]
  refine forall_congr' fun i => imp_congr_right fun _ =>
    forall_congr' fun a => imp_congr_right fun _ => iff_congr Iff.rfl ?_
  apply Formula.closed_env_l _ p.code.closed
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem image {N : Structure.{1}} (e : Extensional S) (e' : Extensional N)
    {j : S.Domain → N.Domain} (a : ElementaryIn (M := S) (N := N) j)
    (p : BinarySchema n) (ρ : Env S n) {d F} (h : Table d d F (p.denote ρ)) :
    ∀ i, N.mem i (j d) → ∀ x, N.mem x (j d) →
      (Rd_entry_d i x (j F) ↔ p.denote (image_env_l j ρ) i x) := by
  apply (reads e' p (image_env_l j ρ) (j d) (j F)).mp
  refine (a _ (closed p) ((ρ.push d).push F) _ ?_).mp ((reads e p ρ d F).mpr ?_)
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  intro i m x b
  exact (h.2 _ _).trans ((and_iff_right m).trans (and_iff_right b))

end Matrix
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
