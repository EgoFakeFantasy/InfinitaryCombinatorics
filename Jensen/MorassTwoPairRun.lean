import MorassTwoPairRules

/-! # Reading a prefix of the paired recursion

Uniqueness is with respect to the two ordinary site codes in
the sequence. All towers and marks are internal objects.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

structure PairRun (Z : M.Models ZF) (κ B C P Γ : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) P Γ
  atPair : ∀ h, M.mem h Γ → ∃ D U i x f z p, PairAt_d P h D U i x f z p ∧
    PairState_d (pairs Z) κ B C h D U i x f z p ∧ PairPast_d B C P h D U i x f z p

theoremₛ PairSequence_d.run (e : PairSequence_d (pairs Z) κ B C a Γ P) :
    PairRun Z κ B C P Γ := by
  refine ⟨e.1,?_⟩
  intro h hh
  obtain ⟨_,_,_,_,_,_,_,p,v,w,_⟩ := e.2 _ hh
  exact ⟨_,_,_,_,_,_,_,p,v,w⟩

namespace PairRun
variable (ctx : PairRun Z κ B C P Γ)
include ctx

theoremₛ state (w₀ : PairAt_d P h D U i x f z p) :
    PairState_d (pairs Z) κ B C h D U i x f z p ∧ PairPast_d B C P h D U i x f z p := by
  obtain ⟨_,_,_,_,_,_,_,q,s⟩ := ctx.atPair _ (w₀.index ctx.seq)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := w₀.eq q ctx.seq
  exact s

theoremₛ link (p₀ : PairAt_d P l D U i x f z p) (q₀ : PairAt_d P h E V j y g w q)
    (lh : M.mem l h) : PairLink_d B C l D U i x f z p h E V j y g w q :=
  (ctx.state q₀).2.1 _ lh _ _ _ _ _ _ _ p₀

theoremₛ same_time (p₀ : PairAt_d P l D U i x f z p) (q₀ : PairAt_d P h E V i y g w q) :
    l = h := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) i
  rcases ctx.seq.1.compare_eq_l Z.1 (p₀.index ctx.seq) (q₀.index ctx.seq) with eq|l|l
  · exact eq
  · exact (ir (ctx.link p₀ q₀ l).1).elim
  exact (ir (ctx.link q₀ p₀ l).1).elim

end PairRun

end InfinitaryCombinatorics.Jensen.MorassTwo
