import MorassLayerStage

/-! # Starting all the first covering schedules

An initial instruction and the least generating parameter cost
only finitely many elements. Smaller carriers themselves have to
be present as well.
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
set_predicate Primed_d / primedMorass_m (ω A κ α U Y) in M using I :=
  ⟪∃ V N D R F t m, FirstSpan_d(ω,A,κ,α,V,N,D,R,F,t) ∧
    Standard_d(ω,V,N,D,t,κ,m) ∧ (Same_d(V,U) ∨ V ∈ Y) ∧ Incl_d(m,Y) ∧ Started_d(t,Y)⟫

theoremₛ Primed_d.mono (h : Primed_d (pairs Z) ω A κ α U Y) (sub : M.MemberSubset Y P) :
    Primed_d (pairs Z) ω A κ α U P := by
  obtain ⟨_,_,_,_,_,_,_,l,d,v,my,e,et,a⟩ := h
  exact ⟨_,_,_,_,_,_,_,l,d,v.imp id (sub _),sub_comp my sub,e,et,a.mono sub⟩

theoremₛ Primed_d.read (h : Primed_d (pairs Z) ω A κ α U Y)
    (arc : Archive Z ω T A) (l : FirstSpan_d (pairs Z) ω A κ α V N D R F t)
    (d : Standard_d (pairs Z) ω V N D t κ m) :
    (V = U ∨ M.mem V Y) ∧ M.MemberSubset m Y ∧ Started_d t Y := by
  obtain ⟨_,_,_,_,_,_,_,g,e,r⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := l.unique arc.hierarchy g
  obtain rfl := d.unique (arc.good l.1).well e
  exact r

namespace SeedLadder
variable (lad : SeedLadder Z ω κ U B W s p)
include lad

theoremₛ primed (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ α)
    (l : FirstSpan_d (pairs Z) ω A κ α V N D R F t)
    (d : Standard_d (pairs Z) ω V N D t κ m) (vu : V = U ∨ M.mem V U) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y → Primed_d (pairs Z) ω A κ α U Y := by
  have base := lad.base
  have sub : M.MemberSubset V U := by
    rcases vu with rfl|a
    · exact sub_id _
    exact lad.tr _ a
  obtain ⟨e,et⟩ := (l.openCut arc sm.limit sm.1 base.wk base.lim).ne
  obtain ⟨q,r,b,qv,_,fq,_⟩ := (arc.good l.1).top _ (l.2.2.2.1.1 _ et)
  obtain ⟨a,ak,_,g,qa⟩ := lad.src.initial_capture base.lim lad.gen.2 fq (sub_comp qv sub)
  obtain ⟨z,zk,_,h,mz⟩ := lad.src.initial_capture base.lim lad.gen.2 d.1.1
    (sub_comp d.1.2.2.1.2.1 sub)
  have first : ∃ c, M.mem c κ ∧ ∀ Y, Hull_d U B s c p p Y → V = U ∨ M.mem V Y := by
    rcases vu with eq|v
    · exact ⟨ω,base.wk,fun _ _ => .inl eq⟩
    obtain ⟨c,ck,_,k,m⟩ := lad.src.initial_point base.lim lad.gen.2 v
    exact ⟨c,ck,fun _ u => .inr (k.seed_mono u (sub_id _) _ m)⟩
  obtain ⟨c,ck,w⟩ := first
  obtain ⟨j,jk,aj,zj⟩ := higher Z base.lim ak zk
  obtain ⟨i,ik,ji,ci⟩ := higher Z base.lim jk ck
  obtain ⟨_,k⟩ := lad.at_seed ck
  have jo := base.ord.mem jk
  have io := base.ord.mem ik
  refine ⟨i,ik,?_⟩
  intro Y y
  have inc := io.transitive _ ji
  exact ⟨_,_,_,_,_,_,_,l,d,(w _ k).imp id (k.seed_mono y (io.transitive _ ci) _),
    sub_comp mz (h.seed_mono y (sub_comp (jo.transitive _ zj) inc)),
    e,et,q,r,b,sub_comp qa (g.seed_mono y (sub_comp (jo.transitive _ aj) inc))⟩

end SeedLadder

end InfinitaryCombinatorics.Jensen.Morass
