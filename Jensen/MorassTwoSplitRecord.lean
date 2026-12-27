import MorassTwoStillPath

/-! # Reading a record at an actual successor split

Two legs agreeing on the moving level also agree on its smaller levels
and on the point action at the critical level. Thus the support and,
at the critical level itself, the horizontal jump are determined by
the actual right branch chosen for the successor.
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

theoremₛ ActiveSplit_d.previous (split : ActiveSplit_d D U i j x y m d)
    (line : Along Z D N U V H p) (jr : Rd_entry_d j r p)
    (zy : M.mem z y) (zr : Level_d m z r) : Rd_entry_d i z p := by
  have jh := line.path.idx jr
  have ih := line.ord.transitive _ jh _ split.2.1.1
  obtain ⟨_,_,_,ci,_⟩ := split.2.2.2.2
  obtain ⟨_,ix⟩ := line.path.get ih
  obtain ⟨_,_,c,xa⟩ := line.coordinate ix
  obtain ⟨rfl,_⟩ := line.up.1.eq ih ci c
  obtain ⟨_,l,t⟩ := line.lift ix jr split.2.1.1
  obtain rfl := (line.up.agreement Z line.ord jh _ l.1 _ _ _ _ _ _ _ ci l
    split.2.1 xa zy t zr).1
  exact ix

theoremₛ ActiveSplit_d.record (split : ActiveSplit_d D U i j x y m d)
    (line : Along Z D N U V H p) (iz : Rd_entry_d i z p) (jr : Rd_entry_d j r p)
    (xz : Le_d x z) (zr : Level_d m z r)
    (rec₀ : GapRecord_d D U V H p ξ i e u) :
    Rect_d V i x z H e ξ ∧ (x = z → ArrowGap_d d u) := by
  obtain ⟨suc,l,dx,first,_,_,_,ci,cj,rt⟩ := split
  obtain ⟨k,kh,_,_,_,_,_,_,_,_,s,ci',_,n,t,b,c,h,w,rect,gap⟩ := rec₀
  obtain rfl := Z.1.eq_of_same_members k j fun v => (s v).trans (suc v).symm
  have ih := line.path.idx iz
  obtain ⟨rfl,_⟩ := line.up.1.eq ih ci ci'
  obtain rfl := line.path.eq iz b
  obtain rfl := line.path.eq jr c
  have same := line.agree iz jr n h l zr
  have em := (line.up.row kh cj).map ci l
  obtain rfl := em.reflect_eq Z (line.up.ord ih ci) (.inr t.1) (.inr rt.1)
    (same.1 _ _ w t.2.2.1.1) rt.2.2.1.1
  refine ⟨rect,?_⟩
  rintro rfl
  obtain ⟨f,_,a,ft,g,tail⟩ := gap
  rcases tail with ⟨_,rfl⟩|⟨_,p₀,_⟩
  · have yn := line.bound _ ih _ _ ci
    obtain ⟨_,_,cx⟩ := line.low.cell (line.inside iz)
    obtain ⟨_,_,cy⟩ := line.low.cell yn
    have eq : f = d := by
      apply graph_eq Z (line.low.arrow yn cx cy a).fn (line.low.arrow yn cx cy dx).fn
      intro v s t₀ vs vt
      have lab := (line.low.bounds yn a vs).1
      exact em.point_eq (.inr rt.1) lab
        (same.2.1 _ _ _ (.inl rfl) lab (ft _ _ lab vs)) (first _ _ lab vt)
    exact eq ▸ g
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ p₀.1).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
