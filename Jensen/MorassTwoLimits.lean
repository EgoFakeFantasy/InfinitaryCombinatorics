import MorassTwoPresent

/-! # Bounded incoming arrows need no further coverage condition

Choose a point strictly above the range. A joint factorization with
an arrow hitting that point places the whole first leg below a single
preimage. Lower initial agreement now determines the composite, even
if the second leg was changed by passing to the visible diagram.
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


set_predicate Short_d / morassTwoShort_m (D θ) in M :=
  ⟪∀ j ∈ θ, Formula.satisfies_isLimitOrdinal_iff(j) →
    ∀ i f, Leg_d(D,i,j,f) → ∃ v, Label_d(D,j,v) ∧
      ∀ x y, rd_entry0_sat_l(x,y,f) → y ∈ v⟫

theoremₛ recompose (st : Stage Z D θ) (jt : M.mem j θ)
    (first : Map_d D i k p) (last : Map_d D k j r) (_full : Map_d D i j f)
    (pr : Product_d p r f) (short : ∀ x y, Rd_entry_d x y f → M.mem y v)
    (m : Rd_entry_d u v r) (other : Map_d D k j s) (n : Rd_entry_d u v s) :
    Product_d p s f := by
  intro x z y e t
  obtain ⟨w,d⟩ := st.get jt last (st.bounds (st.down jt last.1) first e).2
  have h := pr _ _ _ e d
  have l := (st.strict jt last d m).mpr (short _ _ h)
  have q := (st.agree jt last other m n).2 _ l _ d
  exact st.value jt other q t ▸ h

namespace Panels

variable (ctx : Panels Z D U V κ θ)
include ctx

theoremₛ at_limit (mark : Marked_d D θ) (bound : Short_d D θ)
    (jt : M.mem j θ) (lim : M.IsLimitOrdinal j)
    (old : ∀ k, M.mem k j → VisibleRow_d D U V κ θ k) :
    VisibleRow_d D U V κ θ j := by
  intro i f mf
  have st := ctx.stage
  obtain ⟨v,l,high⟩ := bound _ jt lim _ _ mf
  obtain ⟨x,g,mg,xv⟩ := st.reaches jt _ mf.1 _ l
  obtain ⟨_,_,cell⟩ := st.cell jt
  obtain ⟨k,kj,ik,_,_,r,p,q,c,h,w,z,a,b⟩ := (st.row jt cell).directed lim mf.1
    (st.entry jt cell mf) (st.entry jt cell mg)
  have mr : Map_d D k j r := ⟨kj,_,_,cell,h⟩
  have mp : Map_d D i k p := ⟨ik,_,_,c,w⟩
  obtain ⟨u,_,uv⟩ := st.mid jt ⟨ik,_,_,c,z⟩ mr mg b xv
  obtain ⟨P,seen⟩ := ctx.point mark jt l
  obtain ⟨Q,level⟩ := ctx.level (st.down jt kj)
  obtain ⟨T,L,R⟩ := ctx.joint P Q
  obtain ⟨s,ms,n,view,_⟩ := Piece.pull ctx jt ⟨r,mr,uv⟩ (R.level level) (L.point seen)
  exact (old _ kj _ _ mp).comp (Piece.visible ctx jt view) ctx jt mf
    (recompose st jt mp mr mf a high uv ms n)

theoremₛ progress (mark : Marked_d D θ) (bound : Short_d D θ)
    (jt : M.mem j θ) (old : ∀ k, M.mem k j → VisibleRow_d D U V κ θ k) :
    VisibleRow_d D U V κ θ j := by
  intro i f m
  rcases limit_or_next Z (ctx.stage.ord.mem jt) m.1 with lim|⟨k,s⟩
  · exact ctx.at_limit mark bound jt lim old i f m
  rcases pred_cases Z s m.1 with rfl|ik
  · exact ctx.adjacent mark jt s m
  obtain ⟨p,q,a,b,c⟩ := ctx.stage.factor jt ik s.predecessor_mem m
  exact (old _ s.predecessor_mem _ _ a).comp (ctx.adjacent mark jt s b) ctx jt m c

theoremₛ visible (mark : Marked_d D θ) (bound : Short_d D θ) (jt : M.mem j θ) :
    VisibleRow_d D U V κ θ j := by
  obtainₛ X, read := ⟪j ∈ θ | ¬ VisibleRow_d(D,U,V,κ,θ,j)⟫
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read _).mpr ⟨jt,bad⟩⟩
  obtain ⟨it,no⟩ := (read _).mp m
  apply no
  apply ctx.progress mark bound it
  intro k ki
  exact Classical.byContradiction fun fail =>
    min _ ((read _).mpr ⟨ctx.stage.down it ki,fail⟩) ki

theoremₛ atlas (mark : Marked_d D θ) (bound : Short_d D θ) :
    Atlas_d D U V κ θ := by
  refine ⟨ctx.data.1,ctx.data.2.1,ctx.data.2.2,?_,fun _ m => ctx.visible mark bound m⟩
  intro i it u l
  obtain ⟨p,x,y,h,e,m,n⟩ := ctx.point mark it l
  exact ⟨p.i,p.mem,x,p.code,y,p.slice ctx h e it,m,n⟩

end Panels
end InfinitaryCombinatorics.Jensen.MorassTwo
