import MorassTwoTallMark
import MorassTwoDirectWidth

/-! # One old mark on a prescribed stationary set

Press down just once for a single path, after intersecting the given
stationary set with the comparison club. The local test only uses
the old diagrams, the projection and their columns. It refers to no
horizontal path in the induced limit.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate LocalTest_d / morassTwoLocalTest_m (κ θ S q) in M using I :=
  ⟪∃ D U V L i a u X, OpenProjection_d(κ,θ,D,U,V,L) ∧ X ⊆ S ∧
    Oc_stationary_d(θ,X) ∧ MarkBranch_d(D,U,V,κ,θ,i,a,u,X) ∧
    ∀ x ∈ X, ∀ z, rd_entry0_sat_l(x,z,q) → TallMark_d(D,U,V,κ,i,u,x,z)⟫

end

theoremₛ PanelLimit.stationary_one (ctx : PanelLimit Z D κ U V κ L θ R E)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (low : Low_d κ D) (stat : Oc_stationary_d θ S) (hp : Path_d E θ p) :
    ∃ i a u X, M.MemberSubset X S ∧ Oc_stationary_d θ X ∧
      MarkBranch_d D U V κ θ i a u X ∧ MarkThread_d R i u X p := by
  obtain ⟨J,ix⟩ := mark_index base
  obtain ⟨k,_,v⟩ := ctx.stationary_key base ht low ix stat hp
  obtain ⟨kt,t⟩ := base.next ht
  obtain ⟨_,c,_⟩ := oc_tail_club_l (ZF.modelsKP Z) t.lim kt
  obtain ⟨_,_,_,i,a,u,key,_⟩ := v _ c
  obtainₛ X, cut := ⟪x ∈ θ | x ∈ S ∧ ReadsMark_d(D,V,κ,R,i,a,u,p,x)⟫
  obtain ⟨sub,h⟩ := ix.support key v cut
  exact ⟨i,a,u,X,sub,h,ctx.supported t.lim hp cut h⟩

theoremₛ restrict_stationary (base : Base Z ω θ) (stat : Oc_stationary_d θ S)
    (c : Oc_club_d θ C) :
    ∃ B, Oc_stationary_d θ B ∧ M.MemberSubset B S ∧ M.MemberSubset B C := by
  obtainₛ B, r := ⟪x ∈ S | x ∈ C⟫
  refine ⟨B,⟨fun _ m => stat.1 _ ((r _).mp m).1,?_⟩,
    fun _ m => ((r _).mp m).1,fun _ m => ((r _).mp m).2⟩
  intro A a
  obtain ⟨_,d,h⟩ := oc_inter_club_l (pairs Z) Z base.hw base.wk base.reg c a
  obtain ⟨x,u,v⟩ := stat.2 _ d
  exact ⟨x,(r _).mpr ⟨u,((h _).mp v).1⟩,((h _).mp v).2⟩

theoremₛ path_value_ord (st : Stage Z G θ) (hp : Path_d G θ p) (ix : Rd_entry_d i x p) :
    M.IsOrdinal x := by
  obtain ⟨_,_,c,t⟩ := hp.point ix
  exact (st.row (hp.idx ix) c).1.mem t

theoremₛ Reachable_d.test (h : Reachable_d (pairs Z) κ θ β)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (stat : Oc_stationary_d θ S) (d : Diagram_d G θ) (n : NarrowLevels_d G θ θ)
    (pos : Position_d G θ q β) : LocalTest_d (pairs Z) κ θ S q := by
  obtain ⟨D,U,V,L,R,E,A,p,b,g,k⟩ := h
  have t := (base.next ht).2
  have a₀ := (openProjection_iff Z).mp b
  have ctx : PanelLimit Z D κ U V κ L θ R E := ⟨⟨a₀.toLimitProjection,g.1⟩,g.2.1⟩
  have w := (a₀.panel_bounds base ht g).2.2
  obtain ⟨C,c,e⟩ := k.club_eq pos t ctx.diagram d w n rfl
  obtain ⟨B,stationary,sub,inside⟩ := restrict_stationary t stat c
  obtain ⟨i,a,u,X,m,s,r,v⟩ := ctx.stationary_one base ht a₀.lowRows stationary k.path
  refine ⟨D,U,V,L,i,a,u,X,b,fun _ h => sub _ (m _ h),s,r,?_⟩
  intro x l z xz
  obtain ⟨y,j,xy⟩ := v x l
  have oz := path_value_ord (Z := Z) ⟨ht.1,d⟩ pos.path xz
  exact (ctx.tall_iff (s.1 _ l) j oz).mpr (.inl (e _ (inside _ (m _ l)) _ _ xy xz).symm)

end InfinitaryCombinatorics.Jensen.MorassTwo
