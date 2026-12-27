import MorassTwoLastRight

/-! # Two successive right branches with prescribed sources

The first jump set is read on the first mark. For the second move we
only ask that its own horizontal jumps come from points transported
from the second source mark. Inherited jumps need no such restriction.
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

set_predicate TwinWindow_d / morassTwoTwinWindow_m (D U i k x y z w f g) in M :=
  ⟪x ∈ z ∧ ∃ j r m n d l, y ∈ r ∧ SingleWitness_d(D,U,i,j,x,y,m,d) ∧
    Level_d(m,z,r) ∧ SingleWitness_d(D,U,j,k,r,w,n,l) ∧
    LastPivot_d(D,U,i,j,x,y,d) ∧ LastPivot_d(D,U,j,k,r,w,l) ∧
    (∀ u, ArrowGap_d(d,u) → ∃ a, rd_entry0_sat_l(a,u,f)) ∧
    ∀ u, ArrowGap_d(l,u) → ∃ a v, rd_entry0_sat_l(a,v,g) ∧ Point_d(m,z,v,u)⟫

theoremₛ SingleWitness_d.locked (step : SingleWitness_d D U i j x y m d)
    (next : SingleWitness_d D U j k r w n l) (yr : M.mem y r)
    (line : Along Z D N U V H p) (ix : Rd_entry_d i x p) (ky : Rd_entry_d k y p) :
    Rd_entry_d j y p := by
  obtain ⟨_,_,_,_,_,ci,cj,a,u⟩ := step.2.2.2
  obtain ⟨_,_,_,_,_,_,_,b,v⟩ := next.2.2.2
  have jh := line.ord.transitive _ (line.path.idx ky) _ next.1.1
  exact line.middle ix ky ci cj ((line.up.row jh cj).map ci step.1)
    (a.level u.2.1) next.1 (b.level (v.1 _ yr))

theoremₛ TwinWindow_d.lower (win : TwinWindow_d D U i k x y z w f g)
    (line : Along Z D N U V H p) (ix : Rd_entry_d i x p) (ky : Rd_entry_d k y p)
    (it : Le_d i t) (tk : M.mem t k) (rec₀ : GapRecord_d D U V H p N t e u) :
    ∃ a, Rd_entry_d a u f ∧ Coalesces_d D U p i u t u := by
  obtain ⟨_,j,_,_,_,_,_,yr,step,_,next,first,_,mark,_⟩ := win
  have jy := step.locked next yr line ix ky
  have kh := line.path.idx ky
  rcases (line.ord.mem kh).compare_eq_l Z.1 tk next.1.1 with h|tj|jt
  · exact (rec₀.outside line jy ky (.inl h.symm) tk).elim
  · obtain ⟨gap,c⟩ := first.critical line ix jy it tj rec₀
    obtain ⟨_,d⟩ := mark _ gap
    exact ⟨_,d,c⟩
  exact (rec₀.outside line jy ky (.inr jt) tk).elim

theoremₛ TwinWindow_d.higher (win : TwinWindow_d D U i k x y z w f g)
    (ctx : LimitProjection Z D N U V H L θ)
    (ap : Ancestors_d V H N p) (aq : Ancestors_d V H ξ q)
    (ix : Rd_entry_d i x p) (ky : Rd_entry_d k y p)
    (iz : Rd_entry_d i z q) (kw : Rd_entry_d k w q) (rect : Rect_d V i x z H N ξ)
    (lab : ∀ a v, Rd_entry_d a v g → Label_d D z v)
    (it : Le_d i t) (tk : M.mem t k) (ne : M.mem N e)
    (rec₀ : GapRecord_d D U V H q ξ t e u) :
    ∃ a v, Rd_entry_d a v g ∧ Coalesces_d D U q i v t u := by
  obtain ⟨xz,j,r,m,n,_,_,yr,step,zr,next,first,second,_,mark⟩ := win
  have line := ctx.along aq
  have kh := line.path.idx kw
  have jh := ctx.ord.transitive _ kh _ next.1.1
  obtain ⟨_,_,_,_,_,ci,cj,_⟩ := step.2.2.2
  obtain ⟨_,_,_,_,_,_,_,b,h⟩ := next.2.2.2
  have jr := line.middle iz kw ci cj ((ctx.up.row jh cj).map ci step.1)
    zr next.1 (b.level h.2.1)
  have jt : Le_d j t := by
    rcases (ctx.ord.mem kh).compare_eq_l Z.1 next.1.1 tk with eq|l|tj
    · exact .inl eq
    · exact .inr l
    have jy := step.locked next yr (ctx.along ap) ix ky
    have eq := first.support ctx ap aq ix jy iz jr xz rect step zr it tj rec₀
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ ne)).elim
  obtain ⟨gap,c⟩ := second.critical line jr kw jt tk rec₀
  obtain ⟨_,v,d,w₀⟩ := mark _ gap
  have move : Rise_d D U q i v j u := ⟨z,r,m,iz,jr,step.1,zr,lab _ _ d,w₀⟩
  exact ⟨_,v,d,line.trans (line.after move) c⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
