import MorassTwoUpperTriangles

/-! # Attaching the upper successor row

An append operation preserves all earlier transitions, in particular
all three unions at limits. The new transition reads its legs directly
from the registry. The given right code occurs in the new row.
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

namespace UpperAppend

theoremₛ before (add : Append_d U H T b F) (kh : M.mem k H) :
    Leg_d T i k f ↔ Leg_d U i k f := by
  constructor
  · rintro ⟨ik,_,_,c,e⟩
    exact ⟨ik,_,_,(add.1 _ kh _ _).mp c,e⟩
  rintro ⟨ik,_,_,c,e⟩
  exact ⟨ik,_,_,(add.1 _ kh _ _).mpr c,e⟩

theoremₛ table (Z : M.Models ZF) (add : Append_d U H T b F)
    (old : Morass.Table_d U H) (next : M.SuccessorOf L H) : Morass.Table_d T L := by
  constructor
  · intro k kl
    rcases pred_cases Z next kl with rfl|kh
    · exact ⟨_,_,add.last⟩
    obtain ⟨_,_,c⟩ := old.cell kh
    exact ⟨_,_,(add.1 _ kh _ _).mpr c⟩
  intro k kl x X y Y t u
  rcases pred_cases Z next kl with rfl|kh
  · obtain ⟨rfl,rfl⟩ := (add.2 _ _).mp u
    exact (add.2 _ _).mp t
  exact old.eq kh ((add.1 _ kh _ _).mp t) ((add.1 _ kh _ _).mp u)

/-- A row only reads upper cells through its own index. -/
theoremₛ preserve (add : Append_d U H T b F) (oh : M.IsOrdinal H) (kh : M.mem k H)
    (row : Transition_d D U k x) : Transition_d D T k x := by
  have down {i} (ik : M.mem i k) := oh.transitive _ kh _ ik
  refine ⟨?_,?_,?_,?_⟩
  · intro i ik y B f ci l
    exact row.map ((add.1 _ (down ik) _ _).mp ci) ((before add kh).mp l)
  · intro j jk i ij y B ci
    have jh := down jk
    have tr := row.triple ij jk ((add.1 _ (oh.transitive _ jh _ ij) _ _).mp ci)
    constructor
    · intro f g p q
      obtain ⟨r,l,v⟩ := tr.1 _ _ ((before add jh).mp p) ((before add kh).mp q)
      exact ⟨r,(before add kh).mpr l,v⟩
    intro r l
    obtain ⟨f,g,p,q,v⟩ := tr.2 _ ((before add kh).mp l)
    exact ⟨f,g,(before add jh).mpr p,(before add kh).mpr q,v⟩
  · intro i ik y B ci step
    obtain ⟨left,m,d,leg,rt,rest⟩ := row.step step ((add.1 _ (down ik) _ _).mp ci)
    refine ⟨?_,m,d,(before add kh).mpr leg,rt,
      fun _ l => rest _ ((before add kh).mp l)⟩
    intro e h
    obtain ⟨f,p,q⟩ := left e h
    exact ⟨f,(before add kh).mpr p,q⟩
  intro lim
  obtain ⟨join,levels,points,arrows⟩ := row.limit lim
  refine ⟨?_,?_,?_,?_⟩
  · intro i ik y B f g ci lf lg
    obtain ⟨j,jk,ij,t,p,q,u,v,w,r⟩ := join i ik _ _ _ _
      ((add.1 _ (down ik) _ _).mp ci) ((before add kh).mp lf) ((before add kh).mp lg)
    exact ⟨j,jk,ij,t,p,q,(before add kh).mpr u,(before add (down jk)).mpr v,
      (before add (down jk)).mpr w,r⟩
  · intro y yx
    obtain ⟨i,ik,a,A,f,ci,l,s⟩ := levels y yx
    exact ⟨i,ik,a,A,f,(add.1 _ (down ik) _ _).mpr ci,(before add kh).mpr l,s⟩
  · intro y v u lab
    obtain ⟨i,ik,a,A,f,t,w,ci,l,s⟩ := points y v u lab
    exact ⟨i,ik,a,A,f,t,w,(add.1 _ (down ik) _ _).mpr ci,(before add kh).mpr l,s⟩
  intro u v t h leg
  obtain ⟨i,ik,a,A,f,y,z,e,ci,l,s⟩ := arrows u v t h leg
  exact ⟨i,ik,a,A,f,y,z,e,(add.1 _ (down ik) _ _).mpr ci,(before add kh).mpr l,s⟩

theoremₛ stages (Z : M.Models ZF) (add : Append_d U H T b F)
    (oh : M.IsOrdinal H) (old : Stages_d D U H) (next : M.SuccessorOf L H)
    (ob : M.IsOrdinal b) (ne : ∃ x, M.mem x b) (last : Transition_d D T H b) :
    Stages_d D T L := by
  refine ⟨table Z add old.1 next,?_⟩
  intro k kl x X c
  rcases pred_cases Z next kl with rfl|kh
  · obtain ⟨rfl,rfl⟩ := (add.2 _ _).mp c
    exact ⟨ob,ne,last⟩
  obtain ⟨o,n,tr⟩ := old.2 _ kh _ _ ((add.1 _ kh _ _).mp c)
  exact ⟨o,n,preserve add oh kh tr⟩

theoremₛ narrow (Z : M.Models ZF) (add : Append_d U H T b F)
    (next : M.SuccessorOf L H) (old : NarrowLevels_d U H κ) (bk : M.mem b κ) :
    NarrowLevels_d T L κ := by
  intro k kl x X c
  rcases pred_cases Z next kl with rfl|kh
  · exact ((add.2 _ _).mp c).1.symm ▸ bk
  exact old _ kh _ _ ((add.1 _ kh _ _).mp c)

end UpperAppend

namespace UpperStep
variable (ctx : UpperStep Z D N U H j a b m R W K C)
variable (read : ∀ i f, Rd_entry_d i f F ↔ Arrival_d D U j b K C R i f)
variable (add : Append_d U H T b F)
include ctx read add

theoremₛ incoming : Leg_d T i H f ↔ Arrival_d D U j b K C R i f := by
  constructor
  · rintro ⟨_,_,_,c,e⟩
    obtain ⟨rfl,rfl⟩ := (add.2 _ _).mp c
    exact (read _ _).mp e
  exact fun h => ⟨ctx.idx h,b,F,add.last,(read _ _).mpr h⟩

theoremₛ last_leg (f : M.Domain) : Leg_d T j H f ↔ M.mem f R :=
  (ctx.incoming read add).trans (UpperStep.terminal Z f)

/-- Only the last predecessor is subject to the amalgamation law. -/
theoremₛ transition : Transition_d D T H b := by
  refine ⟨?_,?_,?_,fun lim => (succ_nonlimit Z ctx.succ lim).elim⟩
  · intro i ih x X f ci leg
    exact ctx.map ((add.1 _ ih _ _).mp ci) ((ctx.incoming read add).mp leg)
  · intro k kh i ik x X ci
    have src := (add.1 _ (ctx.ord.transitive _ kh _ ik) _ _).mp ci
    constructor
    · intro f g p q
      obtain ⟨r,u,v⟩ := ctx.pre src ((UpperAppend.before add kh).mp p)
        ((ctx.incoming read add).mp q)
      exact ⟨r,(ctx.incoming read add).mpr u,v⟩
    intro r l
    obtain ⟨f,g,p,q,v⟩ := ctx.factor_at src ik kh ((ctx.incoming read add).mp l)
    exact ⟨f,g,(UpperAppend.before add kh).mpr p,(ctx.incoming read add).mpr q,v⟩
  intro i ih x X ci step
  have eq : i = j := by
    rcases pred_cases Z ctx.succ ih with e|ij
    · exact e
    rcases pred_cases Z step ctx.jH with e|ji
    · exact e.symm
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) j ((ctx.ord.mem ctx.jH).transitive _ ij _ ji)).elim
  subst i
  obtain ⟨_,cj⟩ := ctx.last
  obtain ⟨rfl,_⟩ := ctx.old.1.eq ctx.jH ((add.1 _ ih _ _).mp ci) cj
  obtain ⟨d,rt⟩ := ctx.right
  refine ⟨?_,m,d,(ctx.last_leg read add m).mpr ctx.family.right,rt,?_⟩
  · intro e l
    obtain ⟨f,p,q⟩ := ctx.family.left _ l
    exact ⟨f,(ctx.last_leg read add f).mpr p,q⟩
  intro f h
  rcases ctx.family.classify f ((ctx.last_leg read add f).mp h) with rfl|p
  · exact .inl ⟨fun _ _ _ e => e,fun _ _ _ _ _ e => e,fun _ _ _ _ _ _ e => e⟩
  exact .inr p

theoremₛ stages (next : M.SuccessorOf L H) : Stages_d D T L :=
  UpperAppend.stages Z add ctx.ord ctx.old next (ctx.stage.ord.mem ctx.bn)
    ⟨a,ctx.ab⟩ (ctx.transition read add)

end UpperStep

end InfinitaryCombinatorics.Jensen.MorassTwo
