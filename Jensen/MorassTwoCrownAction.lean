import MorassTwoSiteCrown

/-! # Reading all comparisons at the critical row

Use the actual copied rows to express both the old markings and the
comparisons into the single new marking in the extended tower.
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

theoremₛ SiteTable_d.index (tables : SiteTable_d (pairs Z) κ B P E T J Y)
    (base : Base Z ω κ) (run : SiteRun Z κ B P κ) :
    SiteIndex Z κ B P κ κ E κ T J Y := by
  obtain ⟨proper,_,_,shift,hit,stored,_⟩ := tables
  have height : SiteHeight_d P κ κ := by
    intro j
    constructor
    · intro jk
      obtain ⟨i,ij,ji⟩ := shift.1.2.2.1 _ jk
      obtain ⟨x,ix⟩ := shift.1.1.get ij
      obtain ⟨l,D,U,f,s⟩ := (hit _ _).mp ix
      exact ⟨l,s.index run.seq,D,U,i,x,f,s,ji⟩
    rintro ⟨l,_,D,U,i,x,f,s,ji⟩
    exact base.ord.transitive _ ((run.tower s).small base.ord) _ ji
  refine ⟨⟨⟨run,base.lim,height⟩,base.ord,base.ord,
    proper.2.2.2.1,proper.2.2.2.2.1,fun _ _ _ _ _ _ s => (stored _ _ _ _ _ _ s).1⟩,
    ?_,shift.1.1,hit⟩
  intro i
  constructor
  · intro ij
    obtain ⟨x,ix⟩ := shift.1.1.get ij
    obtain ⟨l,D,U,f,s⟩ := (hit _ _).mp ix
    exact ⟨l,D,U,x,f,s⟩
  rintro ⟨_,_,_,_,_,s⟩
  exact (shift.1.1.fn.bound_l ((hit _ _).mpr ⟨_,_,_,_,s⟩)).1

namespace Crown_d
variable (ctx : Crown_d (pairs Z) κ θ δ B P E T J Y L F W g)
include ctx

theoremₛ change (s : SiteAt_d P l D U i x f)
    (c : Cell_d B l σ A) (m : Map_d B l κ t) :
    RowMark_d F x σ f ∧ Change_d F W i x f κ κ g t := by
  have xk := (ctx.2.1.2.2.2.1.1.1.fn.bound_l
    ((ctx.2.1.2.2.2.2.1 _ _).mpr ⟨_,_,_,_,s⟩)).2
  obtain ⟨_,_,copy,_,_,last⟩ := ctx.2.2.2
  exact ⟨((ctx.2.1.2.2.2.2.2.1 _ _ _ _ _ _ s).2.2 _ _ c).copy copy xk,
    last _ _ _ _ _ ((ctx.2.2.1.2 _ _ _ _ _).mpr ⟨_,_,_,_,s,c,m⟩)⟩

theoremₛ rule (plan : TerminalPlan_d κ θ δ Γ B) (base : Base Z ω κ)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) :
    SiteRule_d (pairs Z) θ B D U i x f P κ F W κ κ g := by
  obtain ⟨_,_,_,_,_,seq⟩ := ctx.1
  obtain ⟨_,tables,graph,limit⟩ := id ctx
  have idx := tables.index base seq.run
  obtain ⟨_,c⟩ := plan.2.2.2
  exact (idx.above ot kt).close plan.2.2.1 plan.1.predecessor_mem c graph limit

theoremₛ record (base : Base Z ω κ) : ForestRecord_d B P F W := by
  obtain ⟨_,_,_,_,_,seq⟩ := ctx.1
  have idx := ctx.2.1.index base seq.run
  obtain ⟨_,_,low,up,_⟩ := ctx.2.2.2
  exact seq.run.record base.ord (fun _ _ _ _ _ _ s => idx.preserve s low up)

end Crown_d

end InfinitaryCombinatorics.Jensen.MorassTwo
