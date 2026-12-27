import Formalizations.CHBracket.NameTransfer
import Formalizations.CHBracket.NextEquivalence
import Formalizations.CHBracket.LimitEquivalence

/-!
# Countable support iteration specified by names and regular projections

The specification is independent of charts. At a successor the
two new forcings are the perfect-tree names and then the names for
countable partial functions. At a nonzero limit of countable
cofinality take all coherent nonzero threads. At other nonzero limits
use only those that come from a bounded stage.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace CS
variable {D : Λ → Type} {s t u : WithTop Λ} {M N : System.{0} (WithTop Λ)}

def ThreadAt (M : System.{0} (WithTop Λ)) {t : WithTop Λ}
    (v : ∀ i : Iio t, M.BA i.val) : Prop :=
  ((∀ i, v i ≠ ⊥) ∧ ∀ i j : Iio t, ∀ h : i ≤ j,
    project (M.incl (show i.val ≤ j.val from h)) (v j) = v i) ∧
  (Plan.Approached t ∨ ∃ i : Iio t, ∀ j : Iio t, ∀ h : i ≤ j,
    v j = M.incl (show i.val ≤ j.val from h) (v i))

abbrev Threads (M : System.{0} (WithTop Λ)) (t : WithTop Λ) :=
  {v : ∀ i : Iio t, M.BA i.val // ThreadAt M v}

structure Iterates [OrderBot Λ] (M : System.{0} (WithTop Λ)) (D : Λ → Type) : Prop where
  start : Nonempty (M.P ⊥) ∧ Subsingleton (M.P ⊥)
  successor : ∀ {i : Λ} {t : WithTop Λ} (h : NextCut i t),
    ∃ e : Completion (NextOn (M.P i) (D i)) ≃o M.BA t, ∀ b : M.BA i,
      e (intoNext (M.P i) (D i) b) = M.incl h.lt.le b
  limit : ∀ {t : WithTop Λ}, Plan.LimitCut t →
    ∃ e : Completion (Threads M t) ≃o M.BA t, ∀ (v : Threads M t) (i : Iio t),
      project (M.incl (mem_Iio.mp i.property).le) (e (cone v)) = v.val i

theorem charts [OrderBot Λ] [WellFoundedLT Λ] (D : Λ → Type)
    [∀ i, Inhabited (D i)] : Iterates (system D) D where
  start := ⟨⟨Plan.free D ⊥⟩,inferInstanceAs (Subsingleton (Plan D ⊥))⟩
  successor h := ⟨Plan.nextIso h,Plan.next_commutes h⟩
  limit h := ⟨Plan.limitIso h,Plan.limit_projects h⟩

theorem cases_cut [OrderBot Λ] (t : WithTop Λ) :
    t = ⊥ ∨ (∃ i : Λ, NextCut i t) ∨ Plan.LimitCut t := by
  by_cases b : t = ⊥
  · exact .inl b
  right
  by_cases a : ∃ i : Λ, NextCut i t
  · exact .inl a
  refine .inr ⟨⟨⟨⊥,bot_lt_iff_ne_bot.mpr b⟩⟩,fun i l => ?_⟩
  by_contra n
  exact a ⟨i,l,fun j u => le_of_not_gt fun k => n ⟨⟨j,u⟩,WithTop.coe_lt_coe.mpr k⟩⟩

def Respects (e : ∀ i : Iio t, M.BA i.val ≃o N.BA i.val) : Prop :=
  ∀ i j : Iio t, ∀ h : i ≤ j, ∀ b : M.BA i.val,
    e j (M.incl (show i.val ≤ j.val from h) b) = N.incl (show i.val ≤ j.val from h) (e i b)

end CS

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
