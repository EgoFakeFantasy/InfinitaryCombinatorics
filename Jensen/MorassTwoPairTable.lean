import MorassTwoPairLimit
import MorassTwoForestPast

/-! # The entire two-diagram record in a single pair of tables

The final tables retain all site marks, all simultaneous comparisons
of the original diagrams and the actual split windows. At full length
both tracks are cofinal and are read on the same physical times.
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

set_predicate PairRecord_d / morassTwoPairRecord_m (B C P E T) in M :=
  ⟪(∀ l D U i x f z p, PairAt_d(P,l,D,U,i,x,f,z,p) →
      Keeps_d(D,U,i,E,T) ∧ Pt_d(T,i,x) ∧ Pt_d(T,i,z) ∧
      (∀ σ A, Cell_d(B,l,σ,A) → RowMark_d(E,x,σ,f)) ∧
      ∀ τ A, Cell_d(C,l,τ,A) → RowMark_d(E,z,τ,p)) ∧
    ∀ l D U i x f z p h F V j y g w q, PairAt_d(P,l,D,U,i,x,f,z,p) →
      PairAt_d(P,h,F,V,j,y,g,w,q) →
      (Formula.satisfies_isSuccessor_iff(h,l) → TwinWindow_d(E,T,i,j,x,y,z,w,f,p)) ∧
      ∀ s t, Map_d(B,l,h,s) → Map_d(C,l,h,t) → TwinArc_d(E,T,i,j,x,y,z,w,f,g,p,q,s,t)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PairTable_d / morassTwoPairTable_m (κ Γ B C P E T) in M using I :=
  ⟪ProperTables_d(κ,E,T) ∧ PairRecord_d(B,C,P,E,T) ∧
    (Same_d(Γ,κ) → Rooted_d(T,κ) ∧ BottomMoves_d(T,κ) ∧ ∃ J L W,
      TwinShift_d(T,κ,κ,J,L,W) ∧
      ∀ i x z, (rd_entry0_sat_l(i,x,L) ∧ rd_entry0_sat_l(i,z,W)) ↔
        ∃ l D U f p, PairAt_d(P,l,D,U,i,x,f,z,p))⟫

theoremₛ PairRun.record (ctx : PairRun Z κ B C P Γ) (ok : M.IsOrdinal κ)
    (keep : ∀ l D U i x f z p, PairAt_d P l D U i x f z p → Keeps_d D U i E T) :
    PairRecord_d B C P E T := by
  constructor
  · intro l D U i x f z p s
    have k := keep _ _ _ _ _ _ _ _ s
    obtain ⟨⟨top,_,⟨_,_,a,xa⟩,m⟩,_,⟨_,_,b,zb⟩,n⟩ := (ctx.state s).1
    obtain ⟨_,_,src,_⟩ := top.top a
    obtain ⟨rfl,_⟩ := (src.upper ok).stages.1.eq src.2.2.2.2.2.1.predecessor_mem a b
    have cp := (k.copies src).1
    have up := (k.1 _ (.inl rfl) _ _).mpr a
    have low := (src.upper ok).low
    exact ⟨k,⟨_,_,up,xa⟩,⟨_,_,up,zb⟩,
      fun _ _ c => (m _ _ c).copy cp (low.down src.2.1.predecessor_mem xa),
      fun _ _ c => (n _ _ c).copy cp (low.down src.2.1.predecessor_mem zb)⟩
  intro l D U i x f z p h F V j y g w q s t
  obtain ⟨_,_,_,src,_⟩ := (ctx.state t).1.1.1
  have cp := (keep _ _ _ _ _ _ _ _ t).copies src
  have jh := src.2.2.2.2.2.1.predecessor_mem
  exact ⟨fun hl => ((ctx.link s t hl.predecessor_mem).2.2.2.1 hl).2.copy
    (src.upper ok) jh cp.1 cp.2,fun _ _ a b =>
    ((ctx.link s t a.1).2.2.2.2 _ _ a b).copy (src.upper ok) jh cp.1 cp.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
