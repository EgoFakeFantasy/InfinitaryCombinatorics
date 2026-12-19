import MorassMarkClub

/-! # Cofinal predecessors without losing any terminal labels

Induct on β, not on the row. At a closure point for the earlier labels,
every proper prefix of a chart ending at β has cofinally many earlier
occurrences. Cancel the two maps to β's ambient row to transport each
of these occurrences to the current row.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

structure Marking (Z : M.Models ZF) (ω κ θ Q D : M.Domain) : Prop where
  base : Base Z ω κ
  top : M.IsOrdinal θ
  family : OrdinalFamily_d κ θ Q
  reads : ∀ i F, Rd_entry_d i F Q → TraceRead_d (pairs Z) ω κ i F
  marks : MaxMarks_d (pairs Z) ω Q D

namespace Marking
variable (ctx : Marking Z ω κ θ Q D)
include ctx

theoremₛ terminal (p : Places_d Q t i x) :
    ∃ f, Segment_d (pairs Z) ω i x κ t f := by
  obtain ⟨F,n,e⟩ := p
  obtain ⟨_,_,_,_,uk,a,_⟩ := ctx.family.2.2 _ _ n
  obtain ⟨f,r,_⟩ := (ctx.reads i F n).segment (ctx.base.ord.mem uk) ctx.top a e
  exact ⟨f,r⟩

theoremₛ compare (p : Places_d Q t i x) (q : Places_d Q t j y) (ij : M.mem i j) :
    ∃ f, Segment_d (pairs Z) ω i x j y f := by
  obtain ⟨_,s⟩ := ctx.terminal p
  obtain ⟨_,r⟩ := ctx.terminal q
  obtain ⟨f,d,_⟩ := s.cancel r ctx.base.hw ((ctx.base.ord.mem
    (q.bounds ctx.family ctx.base.ord).1).transitive _ ij)
  exact ⟨f,d⟩

theoremₛ admit_end (e : Rd_entry_d j H Q) (t : Rd_entry_d x β H)
    (f₀ : Canonical_d (pairs Z) ω κ β f)
    (close : ∀ b, M.mem b β → ∀ y, Rd_entry_d b y f → M.mem y j →
      ∀ l, M.mem l j → ∃ i, M.mem i j ∧ M.mem l i ∧ MarkedEnd_d Q D b i) :
    Rd_entry_d j x D := by
  apply ctx.marks.insert
  refine ⟨⟨β,H,e,t⟩,?_⟩
  obtain ⟨_,_,_,_,uk,a,_⟩ := ctx.family.2.2 _ _ e
  obtain ⟨g,_,g₀,_,read⟩ := ctx.reads j H e x β t
  obtain rfl := f₀.unique g₀ ctx.base.hw
  intro z zx l lj
  obtain ⟨b,zb⟩ := a.get ((ctx.base.ord.mem uk).transitive _ (a.fn.bound_l t).1 _ zx)
  have bb := (a.strict zb t).mp zx
  obtain ⟨y,_,by'⟩ := f₀.inj.1.2.2 b bb
  have yj := (read b bb y by').1.mpr ⟨_,zb⟩
  obtain ⟨i,ij,li,F,p,n,_,pb,ip⟩ := close b bb y by' yj l lj
  obtain ⟨r,h⟩ := ctx.compare ⟨F,n,pb⟩ ⟨H,e,zb⟩ ij
  exact ⟨i,ij,li,p,r,ip,h⟩

theoremₛ retain_step (bt : M.mem β θ) (old : ∀ b, M.mem b β → MarkClub_d κ Q D b) :
    MarkClub_d κ Q D β := by
  obtain ⟨A,a,h⟩ := ctx.family.1 β bt
  obtain ⟨i,_,ia,_⟩ := (Square.club_iff.mpr a).2.1 _ ctx.base.wk
  obtain ⟨F,n,⟨x,t⟩,_⟩ := h i ia
  obtain ⟨f,_,f₀,_⟩ := ctx.reads i F n x β t
  obtain ⟨B,b,close⟩ := mark_club ctx.base f₀.inj old
  obtain ⟨C,c,inter⟩ := oc_inter_club_l (pairs Z) Z ctx.base.hw ctx.base.wk ctx.base.reg a b
  refine ⟨C,c,?_⟩
  intro j jc
  obtain ⟨ja,jb⟩ := (inter j).mp jc
  obtain ⟨H,e,last⟩ := h j ja
  obtain ⟨y,r⟩ := last.1
  exact ⟨H,y,e,last,r,ctx.admit_end e r f₀ (close j jb)⟩

theoremₛ retain (bt : M.mem β θ) : MarkClub_d κ Q D β := by
  obtainₛ A, read := ⟪b ∈ θ | ¬ MarkClub_d(κ,Q,D,b)⟫
  apply Classical.byContradiction
  intro n
  obtain ⟨b,ba,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨β,(read _).mpr ⟨bt,n⟩⟩
  obtain ⟨h,bad⟩ := (read _).mp ba
  apply bad
  exact ctx.retain_step h fun y yb => Classical.byContradiction fun fail =>
    min _ ((read _).mpr ⟨ctx.top.transitive _ h _ yb,fail⟩) yb

end Marking

end InfinitaryCombinatorics.Jensen.Morass
