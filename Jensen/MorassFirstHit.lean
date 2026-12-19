import MorassCommonChart
import MorassReflectingClub

/-! # A single recovery stage for every cut

A point or a failure of a bound first appears at a least cut.
Finite support in the seed there suffices at every later cut.
The test set may be either a singleton or a difference of sets.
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

set_predicate HitsSet_d / hitsSetMorass_m (U B r κ q D) in M :=
  ⟪∃ H, Hull_d(U,B,r,κ,q,q,H) ∧ ∃ z ∈ D, z ∈ H⟫

set_predicate KeepsHits_d / keepsHits_m (U B W s κ q D i) in M :=
  ⟪∀ r, Seg_d(W,s,r) → HitsSet_d(U,B,r,κ,q,D) → HitsSet_d(U,B,r,i,q,D)⟫

theoremₛ least_hit (src : Basis Z ω U B W s) (h : HitsSet_d U B s κ q D) :
    ∃ r, Seg_d W s r ∧ HitsSet_d U B r κ q D ∧
      ∀ t, Seg_d W s t → HitsSet_d U B t κ q D → M.MemberSubset r t := by
  obtainₛ J, read := ⟪e ∈ s | ∃ v, Pred_d(W,s,e,v) ∧ HitsSet_d(U,B,v,κ,q,D)⟫
  classical
  by_cases ex : ∃ e, M.mem e J
  · obtain ⟨e,ej,min⟩ := src.ord.least J (fun _ m => ((read _).mp m).1) ex
    obtain ⟨es,r,pr,g⟩ := (read e).mp ej
    refine ⟨r,(pr.earlier src.ord es).1,g,?_⟩
    intro t seg hit x m
    obtain ⟨xs,xe⟩ := (pr x).mp m
    rcases earlier_or_eq Z seg with old|rfl
    · obtain ⟨f,fs,pf⟩ := old.pred Z src.ord
      rcases min _ ((read f).mpr ⟨fs,t,pf,hit⟩) with rfl|ef
      · exact (pf _).mpr ⟨xs,xe⟩
      exact (pf _).mpr ⟨xs,src.ord.trans xs es fs xe ef⟩
    exact xs
  refine ⟨s,Seg_d.refl ..,h,?_⟩
  intro t seg hit
  rcases earlier_or_eq Z seg with old|rfl
  · obtain ⟨e,es,p⟩ := old.pred Z src.ord
    exact (ex ⟨e,(read _).mpr ⟨es,t,p,hit⟩⟩).elim
  exact sub_id _

theoremₛ HitsSet_d.enlarge (hit : HitsSet_d U B r i q D)
    (src : Basis Z ω U B W s) (rs : M.MemberSubset r s)
    (ij : M.MemberSubset i j) (ju : M.MemberSubset j U) :
    HitsSet_d U B s j q D := by
  obtain ⟨H,h,z,zd,zh⟩ := hit
  have qu := sub_comp h.2.1.2.1 h.1
  obtain ⟨Y,g⟩ := src.hull ju qu qu
  have c := g.2.1
  exact ⟨Y,g,z,zd,h.below g rs (sub_comp ij c.1) c.2.1 c.2.2.1 _ zh⟩

theoremₛ keep_hits (base : Base Z ω κ) (src : Basis Z ω U B W s)
    (ku : M.MemberSubset κ U) (q D : M.Domain) :
    ∃ i, M.mem i κ ∧ KeepsHits_d U B W s κ q D i := by
  by_cases ex : HitsSet_d U B s κ q D
  · obtain ⟨r,seg,⟨H,h,z,zd,zh⟩,least⟩ := least_hit src ex
    obtain ⟨i,ik,Y,g,zy⟩ := (src.cut seg.1).initial_point base.lim h zh
    have hit : HitsSet_d U B r i q D := ⟨Y,g,z,zd,zy⟩
    exact ⟨i,ik,fun t u a => hit.enlarge (src.cut u.1) (least t u a) (sub_id _)
      (sub_comp (base.ord.transitive _ ik) ku)⟩
  exact ⟨ω,base.wk,fun _ u a => (ex (a.enlarge src u.1 (sub_id _) ku)).elim⟩

theoremₛ KeepsHits_d.mono (h : KeepsHits_d U B W s κ q D i)
    (src : Basis Z ω U B W s) (ij : M.MemberSubset i j) (ju : M.MemberSubset j U) :
    KeepsHits_d U B W s κ q D j :=
  fun r seg a => (h r seg a).enlarge (src.cut seg.1) (sub_id _) ij ju

end InfinitaryCombinatorics.Jensen.Morass
