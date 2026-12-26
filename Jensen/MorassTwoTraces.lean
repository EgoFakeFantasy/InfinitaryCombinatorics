import MorassTwoFinite
import MorassTwoAgreement
import MorassDescend

/-! # Traces of an incoming embedding at a proper level

Two level requests must use the same leg. At a proper target level
the point image is independent of the leg realizing that level.
At a limit source the image is exhausted by earlier sources. All
quantification is over the domain of the set-theoretic model.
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

set_predicate SeenPair_d / morassTwoSeenPair_m (U i k y t) in M :=
  ⟪∃ a A f, Cell_d(U,i,a,A) ∧ Leg_d(U,i,k,f) ∧
    HitLevel_d(a,f,y) ∧ HitLevel_d(a,f,t)⟫

set_predicate RowTrace_d / morassTwoRowTrace_m (D U i k y v) in M :=
  ⟪∃ a A f x u, Cell_d(U,i,a,A) ∧ Leg_d(U,i,k,f) ∧ x ∈ a ∧
    Level_d(f,x,y) ∧ Label_d(D,x,u) ∧ Point_d(f,x,u,v)⟫

/-- At a limit row of an ordinary morass, follow the pair `v, α`
through one arrow. Later it will matter that the same upper bound
`α` is used for every `v`. -/
set_predicate BelowTrace_d / morassTwoBelowTrace_m (V i k α v) in M :=
  ⟪∃ u s, Rect_d(V,i,u,s,k,v,α)⟫

namespace LimitRow
variable (top : LimitRow Z D U H k c C)
include top

theoremₛ pair (yc : M.mem y c) (tc : M.mem t c) :
    ∃ j, M.mem j k ∧ SeenPair_d U j k y t := by
  have st := top.stages
  have cover := ((st.row top.mem top.cell).limit top.lim).2.1
  obtain ⟨i,_,a,A,f,ci,fi,hy⟩ := cover y yc
  obtain ⟨l,_,b,B,g,cl,gl,ht⟩ := cover t tc
  obtain ⟨j,jk,_,_,q,p,r,qj,pi,rl,m,n⟩ :=
    st.mixed Z top.ord top.mem top.lim ci cl fi gl
  obtain ⟨w,E,cj⟩ := st.1.cell (top.ord.transitive _ top.mem _ jk)
  exact ⟨j,jk,w,E,q,cj,qj,(top.lift ci cj fi pi qj m).level hy,
    (top.lift cl cj gl rl qj n).level ht⟩

theoremₛ pair_mono (p : SeenPair_d U i k y t) (ij : M.mem i j) (jk : M.mem j k) :
    SeenPair_d U j k y t := by
  obtain ⟨a,A,f,ci,fi,hy,ht⟩ := p
  obtain ⟨b,B,cj⟩ := top.stages.1.cell (top.ord.transitive _ top.mem _ jk)
  obtain ⟨r,q,ri,qj,v⟩ :=
    ((top.stages.row top.mem top.cell).triple ij jk ci).2 _ fi
  have step := top.lift ci cj fi ri qj v
  exact ⟨b,B,q,cj,qj,step.level hy,step.level ht⟩

/-- Agreement on `x` identifies the entire point image, even if
the representative in the definition of `RowTrace_d` is changed. -/
theoremₛ read_trace (ci : Cell_d U i a A) (fi : Leg_d U i k f) (xa : M.mem x a)
    (xy : Level_d f x y) (p : RowTrace_d D U i k y v) :
    ∃ u, Label_d D x u ∧ Point_d f x u v := by
  obtain ⟨_,_,g,r,u,ci',gi,ra,ry,ru,uv⟩ := p
  have ih := top.ord.transitive _ top.mem _ fi.1
  obtain ⟨rfl,rfl⟩ := top.stages.1.eq ih ci ci'
  obtain ⟨rfl,eq⟩ := top.stages.agreement Z top.ord top.mem i gi.1 _ _ _ _ _ _ _
    ci gi fi ra xa ry xy
  exact ⟨u,ru,eq.2.1 _ _ _ (.inl rfl) ru uv⟩

theoremₛ pair_below (ci : Cell_d U i a A) (fi : Leg_d U i k f) (xa : M.mem x a)
    (xy : Level_d f x y) (ty : M.mem t y) (p : SeenPair_d U i k y t) :
    ∃ r, M.mem r x ∧ Level_d f r t := by
  obtain ⟨_,_,g,ci',gi,⟨z,za,zy⟩,r,ra,rt⟩ := p
  have ih := top.ord.transitive _ top.mem _ fi.1
  obtain ⟨rfl,rfl⟩ := top.stages.1.eq ih ci ci'
  obtain ⟨rfl,eq⟩ := top.stages.agreement Z top.ord top.mem i gi.1 _ _ _ _ _ _ _
    ci gi fi za xa zy xy
  have m := (top.stages.row top.mem top.cell).map ci gi
  rcases (top.stages.ord ih ci).compare_eq_l Z.1 ra za with rfl|l|l
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) y (m.level_eq (.inr za) rt zy ▸ ty)).elim
  · exact ⟨r,l,eq.1 _ _ (.inr l) rt⟩
  have yt := m.2.1.2.1 _ _ _ _ l (.inr ra) zy rt
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) y
    ((top.stages.ord top.mem top.cell).mem (m.lt za zy) |>.transitive _ ty _ yt)).elim

/-- At a limit stage, a point in the trace comes from a strictly
earlier trace. The level must be proper to use this last step. -/
theoremₛ earlier_trace (lim : M.IsLimitOrdinal i) (p : RowTrace_d D U i k y v) :
    ∃ j, M.mem j i ∧ RowTrace_d D U j k y v := by
  obtain ⟨a,A,f,x,u,ci,fi,xa,xy,lu,uv⟩ := p
  have ih := top.ord.transitive _ top.mem _ fi.1
  have row := top.stages.row ih ci
  obtain ⟨j,ji,b,B,g,r,z,cj,gj,rb,lz,rx,zu⟩ :=
    (row.limit lim).2.2.1 x u (.inr xa) lu
  have r' : M.mem r b := by
    rcases rb with rfl|h
    · obtain rfl := (row.map cj gj).level_eq (.inl rfl) rx (row.map cj gj).2.1.1
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ xa).elim
    exact h
  obtain ⟨h,hj,prod⟩ :=
    ((top.stages.row top.mem top.cell).triple ji fi.1 cj).1 _ _ gj fi
  exact ⟨j,ji,b,B,h,r,z,cj,hj,r',prod.1 _ _ _ rb rx xy,lz,
    prod.2.1 _ _ _ _ _ rb lz rx zu uv⟩

end LimitRow

namespace BelowTrace_d
variable (st : Stage Z V H) (kh : M.mem k H)
include st kh

theoremₛ exists_stage (lim : M.IsLimitOrdinal k) (a : Pt_d V k α) (v' : Pt_d V k v) :
    ∃ i, M.mem i k ∧ BelowTrace_d V i k α v := by
  obtain ⟨i,ik⟩ := lim.2.1
  obtain ⟨_,f,m,uv⟩ := st.reaches kh i ik v v'
  obtain ⟨_,g,n,sa⟩ := st.reaches kh i ik α a
  obtain ⟨w,A,c⟩ := st.cell kh
  obtain ⟨j,jk,ij,b,B,t,p,q,cj,e,hp,hq,u,r⟩ :=
    (st.row kh c).directed lim ik (st.entry kh c m) (st.entry kh c n)
  have tj : Map_d V j k t := ⟨jk,w,A,c,e⟩
  obtain ⟨x,_,xv⟩ := st.mid kh ⟨ij,b,B,cj,hp⟩ tj m u uv
  obtain ⟨s,_,sα⟩ := st.mid kh ⟨ij,b,B,cj,hq⟩ tj n r sa
  exact ⟨j,jk,x,s,t,tj,xv,sα⟩

theoremₛ later (m : BelowTrace_d V i k α v) (ij : M.mem i j) (jk : M.mem j k) :
    BelowTrace_d V j k α v := by
  obtain ⟨_,_,h⟩ := m
  obtain ⟨x,s,_,r⟩ := st.rect_chain kh ij jk h
  exact ⟨x,s,r⟩

theoremₛ read (m : BelowTrace_d V i k α v) (va : M.mem v α)
    (f' : Map_d V i k f) (sa : Rd_entry_d s α f) :
    ∃ x, M.mem x s ∧ Rd_entry_d x v f := by
  obtain ⟨x,y,h⟩ := m
  have xy := (st.rect_le kh h).mpr va
  obtain rfl := st.uniq kh h.right ⟨f,f',sa⟩
  exact ⟨x,xy,st.match_at kh h xy f' sa⟩

end BelowTrace_d

end InfinitaryCombinatorics.Jensen.MorassTwo
