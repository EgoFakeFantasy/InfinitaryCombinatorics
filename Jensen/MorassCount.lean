import MorassCuts

/-! # Bounding one family at a limit row

After grouping arrows by image cut, take one member of a nonempty
group. P4 supplies a middle row for each other member of the group.
Then the first leg to that row is a code of the member. All three
covers are formed inside the model.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Light_d / light_m (κ D j) in M using I :=
  ⟪∀ v B, Cell_d(D,j,v,B) → ∀ i ∈ j, ∃ F, Fibre_d(B,i,F) ∧ Few_d(κ,F)⟫

structure Counting (Z : M.Models ZF) (ω κ D h j w A i u C : M.Domain) : Prop where
  base : Base Z ω κ
  diagram : Diagram_d D h
  ord : M.IsOrdinal h
  jh : M.mem j h
  ij : M.mem i j
  jk : M.mem j κ
  wk : M.mem w κ
  cell : Cell_d D j w A
  src : Cell_d D i u C
  small : ∀ k, M.mem k j → Light_d (pairs Z) κ D k

namespace Counting
variable (ctx : Counting Z ω κ D h j w A i u C)
include ctx

theorem row : Row_d D j w A := ctx.diagram.row ctx.jh ctx.cell

theorem middle (mf : Rd_entry_d i f A) (cf : Cut_d b f)
    (kj : M.mem k j) (all : ∀ g, M.mem g T →
      Rd_entry_d i g A ∧ Cut_d b g ∧ Via_d D i A f k g) : Few_d (pairs Z) κ T := by
  classical
  by_cases ex : ∃ g, M.mem g T
  · obtain ⟨g,gt⟩ := ex
    obtain ⟨ik,v,B,_,cell,_⟩ := (all g gt).2.2
    have kh := ctx.ord.transitive _ ctx.jh _ kj
    obtain ⟨P,fib,size⟩ := ctx.small _ kj _ _ cell _ ik
    let ρ : Env M 5 := (⟨fun _ => i,fun _ => i⟩ : Env M 1) |>.push k |>.push A |>.push B |>.push f
    let φ : BinarySchema 5 := {code := closedₛ factorBy_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read p x : φ.denote ρ p x ↔ By_d i k A B f p x :=
      readₛ factorBy_sat_l Z.1 ..
    apply ctx.base.cover φ ρ size
    · intro p mp X cut
      apply ctx.base.one
      intro x y xx yx
      obtain ⟨xt,px⟩ := (cut _).mp xx
      obtain ⟨yt,py⟩ := (cut _).mp yx
      have ag := ctx.diagram.rigid Z ctx.ord ctx.jh _ _ ctx.cell k kj
      exact ((read _ _).mp px).unique ((read _ _).mp py) Z ctx.src cell ik kj ctx.ij
        (ctx.diagram.row kh cell) ctx.row ag mf (all x xt).1 (all y yt).1
        ((fib _).mp mp) cf (all x xt).2.1
    intro x xt
    obtain ⟨_,v',B',p,c',ip,s⟩ := (all _ xt).2.2
    obtain ⟨rfl,rfl⟩ := ctx.diagram.1.eq kh cell c'
    exact ⟨p,(fib p).mpr ip,(read _ _).mpr s⟩
  exact ctx.base.one fun _ _ x _ => (ex ⟨_,x⟩).elim

theorem group (lim : M.IsLimitOrdinal j)
    (all : ∀ g, M.mem g T → Rd_entry_d i g A ∧ Cut_d b g) : Few_d (pairs Z) κ T := by
  classical
  by_cases ex : ∃ g, M.mem g T
  · obtain ⟨f,ft⟩ := ex
    obtain ⟨mf,cf⟩ := all f ft
    let ρ : Env M 4 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push i |>.push A |>.push f
    let φ : BinarySchema 4 := {code := closedₛ via_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read k g : φ.denote ρ k g ↔ Via_d D i A f k g :=
      readₛ via_sat_l Z.1 ..
    apply ctx.base.cover φ ρ (few_mem Z ctx.jk)
    · intro k kj X cut
      apply ctx.middle mf cf kj
      intro g gx
      obtain ⟨gt,a⟩ := (cut g).mp gx
      exact ⟨(all g gt).1,(all g gt).2,(read _ _).mp a⟩
    intro g gt
    obtain ⟨k,kj,ik,v,B,t,q,p,c,kt,iq,ip,qf,pg⟩ :=
      ctx.row.directed lim ctx.ij mf (all g gt).1
    exact ⟨k,kj,(read k g).mpr ⟨ik,v,B,p,c,ip,q,t,iq,kt,qf,pg⟩⟩
  exact ctx.base.one fun _ _ x _ => (ex ⟨_,x⟩).elim

theorem limit (lim : M.IsLimitOrdinal j) (fib : Fibre_d A i F) :
    Few_d (pairs Z) κ F := by
  obtain ⟨v,vo,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.row.1
  obtain ⟨m,mk,wm⟩ := ctx.base.lim.2.2 _ ctx.wk
  have vm : M.MemberSubset v m := by
    intro x xv
    rcases pred_cases Z s xv with rfl|xw
    · exact wm
    exact (ctx.base.ord.mem mk).transitive _ wm _ xw
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => w⟩
  let φ : BinarySchema 0 := {code := closedₛ imageCut_m (.bound 1) .newest}
  have read b g : φ.denote ρ b g ↔ Cut_d b g :=
    readₛ imageCut_sat_l Z.1 ..
  apply ctx.base.cover φ ρ ((few_mem Z mk).sub vm)
  · intro b _ T a
    apply ctx.group (b := b) lim
    intro g gt
    obtain ⟨gf,gb⟩ := (a g).mp gt
    exact ⟨(fib _).mp gf,(read _ _).mp gb⟩
  intro g gf
  obtain ⟨b,bv,c⟩ := (ctx.row.map ctx.ij ctx.src ((fib g).mp gf)).cut Z ctx.row.1 s
  exact ⟨b,bv,(read b g).mpr c⟩

end Counting

end InfinitaryCombinatorics.Jensen.Morass
