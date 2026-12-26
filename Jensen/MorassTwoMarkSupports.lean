import MorassTwoMarkFibre

/-! # Stationarily many readings for each of many distinct paths

Fix the source point before forming the family of supports.
Stationarity is required separately for each support inside the
prescribed stationary set. Their common intersection may be empty.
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


namespace PanelLimit
variable (ctx : PanelLimit Z D κ U V κ L θ R E)
include ctx

theoremₛ supported (lim : M.IsLimitOrdinal θ) (hp : Path_d E θ p)
    (d : SupportsMark_d D V κ R θ S i a u p X) (stat : Oc_stationary_d θ X) :
    MarkBranch_d D U V κ θ i a u X ∧ MarkThread_d R i u X p := by
  refine ⟨⟨?_,fun _ m => ((d _).mp m).2.2.1,?_⟩,fun _ m => ((d _).mp m).2.2.2⟩
  · intro x xt
    obtain ⟨_,c,r⟩ := oc_tail_club_l (ZF.modelsKP Z) lim xt
    obtain ⟨_,m,h⟩ := stat.2 _ c
    exact ⟨_,m,((r _).mp h).2⟩
  intro x m y n xy
  obtain ⟨_,_,s,_,l,l'⟩ := (d _).mp m
  obtain ⟨_,_,t,_,r,r'⟩ := (d _).mp n
  exact (ctx.mark_edge s.1 t.1 l r).mpr (hp.edge xy l' r')

theoremₛ supports (lim : M.IsLimitOrdinal θ) (index : MarkIndex Z κ J)
    (key : MarkKey_d J k i a u)
    (all : ∀ p, M.mem p B → Path_d E θ p ∧ StationaryKey_d D V κ R J θ S k p) :
    ∃ P, MarkFamily_d D U V κ θ i a u P ∧ OnStationary_d θ S P ∧
      M.CardinalLessOrEqual (pairs Z) B P := by
  let I := pairs Z
  obtainₛ W, pow := ⟪𝒫(θ)⟫
  obtainₛ P, part := ⟪X ∈ W | ∃ p ∈ B, SupportsMark_d(D,V,κ,R,θ,S,i,a,u,p,X)⟫
  have prop {X p} (pb : M.mem p B) (d : SupportsMark_d D V κ R θ S i a u p X) :=
    ctx.supported lim (all _ pb).1 d (index.support key (all _ pb).2 d).2
  have branch {X} (xp : M.mem X P) : MarkBranch_d D U V κ θ i a u X := by
    obtain ⟨_,_,pb,d⟩ := (part _).mp xp
    exact (prop pb d).1
  have det {X Y p} (l : SupportsMark_d D V κ R θ S i a u p X)
      (r : SupportsMark_d D V κ R θ S i a u p Y) : X = Y :=
    Z.1.eq_of_same_members _ _ fun x => (l x).trans (r x).symm
  refine ⟨P,⟨fun _ => branch,?_⟩,?_,?_⟩
  · intro X xp Y yp
    obtain ⟨_,p,pb,d⟩ := (part _).mp xp
    obtain ⟨_,q,qb,e⟩ := (part _).mp yp
    rcases Classical.em (p = q) with rfl|ne
    · exact .inl (det d e)
    exact .inr ((ctx.mark_cross (branch xp) (branch yp) (all _ pb).1 (all _ qb).1
      (prop pb d).2 (prop qb e).2).mpr ne)
  · intro X xp
    obtain ⟨_,_,pb,d⟩ := (part _).mp xp
    exact index.support key (all _ pb).2 d
  have ex (p) (pb : M.mem p B) : ∃ X, M.mem X P ∧ SupportsMark_d D V κ R θ S i a u p X := by
    obtainₛ X, cut := ⟪x ∈ θ | x ∈ S ∧ ReadsMark_d(D,V,κ,R,i,a,u,p,x)⟫
    exact ⟨X,(part _).mpr ⟨(pow _).mpr fun _ m => ((cut _).mp m).1,p,pb,cut⟩,cut⟩
  obtainₛ F, fn, read := ⟪p ∈ B ↦ X ∈ P |
    SupportsMark_d(D,V,κ,R,θ,S,i,a,u,p,X)⟫ using I
  case bound =>
    intro p X pb d
    exact (part _).mpr ⟨(pow _).mpr fun _ m => ((d _).mp m).1,p,pb,d⟩
  refine ⟨F,fn,?_⟩
  intro p q X m n
  obtain ⟨pb,d⟩ := (read _ _).mp m
  obtain ⟨qb,e⟩ := (read _ _).mp n
  exact ctx.mark_unique (prop pb d).1 (all _ pb).1 (all _ qb).1 (prop pb d).2 (prop qb e).2

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
