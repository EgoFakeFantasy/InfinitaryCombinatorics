import Formalizations.CHBracket.FamilyTables
import Formalizations.CHBracket.Decide

/-!
# Boolean joins of locally described sets of conditions

Certifying all conditions satisfying a predicate involves a possibly
long join. Its value is determined by the order test for the least
upper bound, with quantifiers only over the ground forcing and its
Boolean completion.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

class Logic (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  enumB : M.Enumerates (B κ)
  leB : M.Allows₂ (fun a b : B κ => a ≤ b)
  neg : M.Allows Not
  imp : M.Allows₂ (fun a b : Prop => a → b)
  and : M.Allows₂ And

theorem logic [HasHulls κ] : ∀ᶠ N in fine M.inaccessible, N.Logic (κ := κ) := by
  have b := M.algebra_size
  have p := M.prop_size.le
  filter_upwards [enumerates M.inaccessible b,fine_map₂ M.inaccessible b b (· ≤ ·),
    fine_map M.inaccessible p Not,fine_map₂ M.inaccessible p p (fun a b : Prop => a → b),
    fine_map₂ M.inaccessible p p And] with N a b c d e
  exact ⟨a,b,c,d,e⟩

variable {M} [M.Logic]

theorem Local.all_good {Y : Type} {P : Stage κ → Y → Prop} (h : M.Local P)
    (e : M.Enumerates Y) : M.Good (fun i => ∀ y, P i y) := by
  have k : M.Local (fun i y => ¬ P i y) := fun u v => Logic.neg (h u v)
  simpa only [not_exists,not_not] using (Logic.neg (k.exists_good e))

variable [M.Levels] [M.Basic] {D : Stage κ → P κ → Prop}

def upper (D : P κ → Prop) (b : B κ) := ∀ p, D p → cone p ≤ b

theorem Local.upper_good (h : M.Local D) : M.Local (fun i => upper (D i)) := by
  intro f b u v
  have k : M.Local (fun i p => D (f i) p → cone p ≤ b i) := by
    intro g p a c
    exact Logic.imp (h (M.compose u a) c) (Basic.below c (v.subst a))
  exact k.all_good Levels.enumP

theorem Local.certified (h : M.Local D) : M.Good (fun i => Cubical.certified (D i)) := by
  let L (i : Stage κ) (b : B κ) := upper (D i) b ∧ ∀ y, upper (D i) y → b ≤ y
  have localL : M.Local L := by
    intro f b u v
    have k : M.Local (fun i y => upper (D (f i)) y → b i ≤ y) := by
      intro g y a c
      exact Logic.imp (h.upper_good (M.compose u a) c) (Logic.leB (v.subst a) c)
    exact Logic.and (h.upper_good u v) (k.all_good Logic.enumB)
  apply localL.unique Logic.enumB
  intro i b
  have top (y : B κ) (hy : upper (D i) y) : Cubical.certified (D i) ≤ y :=
    iSup_le fun p => iSup_le (hy p)
  have ub : upper (D i) (Cubical.certified (D i)) := fun _ m => certify m
  exact ⟨fun l => le_antisymm (top b l.1) (l.2 _ ub),fun e => e ▸ And.intro ub top⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
