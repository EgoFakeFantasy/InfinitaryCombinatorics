import MorassTwoIntervalMinimum

/-! # Identifying the intervals that need a horizontal comparison

Jump records may be bounded by marks without lying on those
marks. In that case only marked upper ends require a comparison.
If every late jump is itself marked, no comparison is required.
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

set_predicate BoundedRecords_d / morassTwoBoundedRecords_m (D U V H y p J G k w) in M :=
  ⟪∀ r, Column_d(D,U,p,r) → LateRecord_d(D,U,V,H,y,p,k,w,r) →
    ∃ t l, Column_d(D,U,p,t) ∧ ColumnTag_d(J,G,t,l) ∧ ¬ ColumnLt_d(t,r)⟫

set_predicate MarkedVisits_d / morassTwoMarkedVisits_m (D U V H y p J G k w) in M :=
  ⟪∀ t l, Column_d(D,U,p,t) → ColumnTag_d(J,G,t,l) →
    (∃ r, Column_d(D,U,p,r) ∧ LateRecord_d(D,U,V,H,y,p,k,w,r) ∧
      ColumnLt_d(r,t) ∧ ColumnInterval_d(D,U,p,J,G,r,t)) →
    IntervalVisit_d(D,V,H,y,J,G,t)⟫

theoremₛ BoundedRecords_d.high_iff (bound : BoundedRecords_d D U V H y p J G k w) :
    HighEnds_d D U V H y p J G k w ↔ MarkedVisits_d D U V H y p J G k w := by
  refine ⟨fun _h _ l c tag => _h _ c (.inl ⟨l,tag⟩),?_⟩
  rintro visits t c (⟨l,tag⟩|⟨tail,rec'⟩)
  · exact visits t l c tag
  obtain ⟨_,_,a,b,no⟩ := bound t c rec'
  exact (no (tail _ _ a b)).elim

theoremₛ TailJumps_d.intervals (jumps : TailJumps_d D U V H p y J G k w)
    (path₀ : Along Z D N U V H p) : HighEnds_d D U V H y p J G k w := by
  rintro t _ _ ⟨r,c,⟨i,e,u,ki,we,iu,h⟩,lt,clear⟩
  obtain ⟨j,a,l,v,m,z⟩ := jumps _ _ _ ki we h
  exact (path₀.column_irr c (clear r l c ⟨j,a,v,(c.read iu).mpr z.symm,m⟩ lt)).elim

set_predicate RowIntervals_d / morassTwoRowIntervals_m (D U V H θ) in M :=
  ⟪∀ y ∈ θ, Exposed_d(V,H,y) → ∀ p, Ancestors_d(V,H,y,p) →
    ∃ J δ G, ColumnLabels_d(D,U,H,p,J,δ,G) ∧
      ∃ k ∈ H, ∃ w ∈ y, HighEnds_d(D,U,V,H,y,p,J,G,k,w)⟫

theoremₛ LimitProjection.all_intervals (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (test : RowIntervals_d D U V H θ) :
    AllMin_d D U V H θ := by
  intro y yt p a
  obtainₛ X, read := ⟪z ∈ θ | BadColumn_d(D,U,V,H,z)⟫
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,m,low⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read _).mpr ⟨yt,p,a,bad⟩⟩
  obtain ⟨zt,q,b,n⟩ := (read z).mp m
  have minimal : ∀ x, M.mem x z → ¬ BadColumn_d D U V H x :=
    fun x xz h => low x ((read _).mpr ⟨ctx.target.transitive _ zt _ xz,h⟩) xz
  obtain ⟨_,_,_,labels,_,kh,_,wz,ends⟩ := test _ zt (ctx.exposed ln b n minimal) q b
  exact n (ctx.interval_min ln b minimal labels kh wz ends)

end InfinitaryCombinatorics.Jensen.MorassTwo
