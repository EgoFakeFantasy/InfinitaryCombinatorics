import MorassTwoTopPullback
import MorassTwoMarkedFront

/-! # Both marked tracks close over the same terminal family

Keep both terminal marks fixed as the old site varies. For each
site, realize its selected terminal graph once, then use that one
embedding on both labelled columns.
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

set_predicate CrownMarks_d / morassTwoCrownMarks_m (F T H N ξ P Q A B δ γ g h) in M :=
  ⟪RowMark_d(F,N,δ,g) ∧ RowMark_d(F,ξ,γ,h) ∧
    ∀ i x z σ τ f r b c, MarkSite_d(P,A,i,x,σ,f,b) → MarkSite_d(Q,B,i,z,τ,r,c) →
      TwinArc_d(F,T,i,H,x,N,z,ξ,f,g,r,h,b,c)⟫

theoremₛ TwinFront_d.terminal_arc (fr : TwinFront_d (pairs Z) κ D N U H J P Q L V θ ξ R K p q)
    (shift : TwinShift_d U H N J P Q)
    (ctx : PanelRow Z D N U V H L θ Y E C F G)
    (out : ProjectedEnd_d F U V C H θ G L T)
    (first : LimitMark_d Y N P A δ g) (second : LimitMark_d Y ξ Q B γ h)
    (src : MarkSite_d P A i x σ f b) (src' : MarkSite_d Q B i z τ r c) :
    TwinArc_d F T i H x N z ξ f g r h b c := by
  obtain ⟨_,kf⟩ := fr.2.1.1 _ (shift.1.1.fn.bound_l src.1).1
  have last := (fr.2.1.2.1 _ _ kf).2
  obtain ⟨_,_,ix,iz,gaps⟩ := fr.2.2.2.2.2.2.2.2.2.2 _ _ kf
  obtain rfl := shift.1.1.eq src.1 ix
  obtain rfl := shift.2.1.eq src'.1 iz
  obtain ⟨_,_,ci⟩ := out.2.1.1.cell (ctx.top.down ctx.hl last.1)
  obtain ⟨_,_,ch⟩ := out.2.1.1.cell ctx.hl
  obtain ⟨m,e,v⟩ := (out.2.2.2.1.2.2 _ ctx.hl _ last.1 _ _ _ _ ci ch _).mp last
  obtain ⟨_,ap⟩ := out.1
  have u := (ap.1 _ last.1 _ _).mp ci
  have t := (out.2.2.2.2 _ last.1 _ _ u).1 _ e
  have a := gaps.2.2.2.1
  have d := gaps.2.2.2.2.1
  exact ⟨_,_,_,_,m,_,ci,ch,e,v,gaps,
    ctx.terminal_pullback u ⟨_,last,a⟩ (v.arrow.fn.bound_l a).1 t (v.level a) first src,
    ctx.terminal_pullback u ⟨_,last,d⟩ (v.arrow.fn.bound_l d).1 t (v.level d) second src'⟩

theoremₛ TwinFront_d.close (fr : TwinFront_d (pairs Z) κ D N U H J P Q L V θ ξ R K p q)
    (shift : TwinShift_d U H N J P Q) (a : VerticalMarks_d D U J P A δ)
    (b : VerticalMarks_d D U J Q B γ) (left : MarksOnto_d P A δ) (right : MarksOnto_d Q B γ)
    (lift : SmallLift_d (pairs Z) κ D U V H θ G L Y E C F T) :
    ∃ g h, CrownMarks_d F T H N ξ P Q A B δ γ g h := by
  have proj := (projectionAt_iff Z).mp fr.1.1
  have t := lift.2.2.2.2
  have ctx := proj.over lift.1 t.2.1 t.2.2.1 (lift.2.1.copy Z proj.target).same
  obtain ⟨_,nx,xt,ap,aq,tr,sr,_⟩ := id fr.2.2.2
  have nt := proj.target.transitive _ xt _ nx
  obtain ⟨g,l⟩ := a.limit_mark ctx.toRankedLimit nt ap tr shift.1.1 shift.1.2.1 shift.1.2.2.1 left
  obtain ⟨h,r⟩ := b.limit_mark ctx.toRankedLimit xt aq sr shift.2.1 shift.1.2.1 shift.1.2.2.1 right
  exact ⟨g,h,ctx.row_mark nt l.1,ctx.row_mark xt r.1,fun _ _ _ _ _ _ _ _ _ =>
    fr.terminal_arc shift ctx lift.2.2.1 l r⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
