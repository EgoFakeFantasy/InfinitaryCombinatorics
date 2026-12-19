import MorassSelectedRows

/-! # Closing a top hull under earlier visits

For each smaller seed bound the first requested visits for the
labels captured by that seed. At closure points all earlier labels
of the current hull have cofinally many visits below its height.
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
set_predicate VisitStage_d / visitStageMorass_m (ω A D κ β X l a) in M using I :=
  ⟪∀ α ∈ X, α ∈ β → SmallLimit_d(ω,κ,α) →
    ∃ i ∈ a, l ∈ i ∧ HitFrom_d(ω,A,D,i,κ,α)⟫

namespace TopSpan
variable (top : TopSpan Z ω T A κ β U L B W E s p)
include top

theoremₛ visit_stage (old : ∀ α, M.mem α β → SmallLimit_d (pairs Z) ω κ α →
    Often_d (pairs Z) ω A D κ α) (lk : M.mem l κ) (g : Hull_d U B s l p p X) :
    ∃ a, M.mem a κ ∧ VisitStage_d (pairs Z) ω A D κ β X l a := by
  let I := pairs Z
  have base := top.base
  have small := top.ladder.src.small_hull base (few_mem Z lk) top.std.1.1 top.std.1.1 g
  obtainₛ P, un := ⟪X ∪ κ⟫
  obtainₛ R, _rel, read := ⟪α, a ∈ P | α ∈ β → SmallLimit_d(ω,κ,α) →
    ∃ i ∈ a, l ∈ i ∧ HitFrom_d(ω,A,D,i,κ,α)⟫ using I
  apply base.stage_of_table un read small
  · intro α _
    by_cases m : M.mem α β ∧ SmallLimit_d I ω κ α
    · obtain ⟨i,ik,li,h⟩ := old _ m.1 m.2 _ lk
      obtain ⟨a,ak,ia⟩ := base.lim.2.2 _ ik
      exact ⟨a,ak,fun _ _ => ⟨i,ia,li,h⟩⟩
    exact ⟨ω,base.wk,fun ab sm => (m ⟨ab,sm⟩).elim⟩
  intro α _ a _ b bk ab req m sm
  obtain ⟨i,ia,g⟩ := req m sm
  exact ⟨i,(base.ord.mem bk).transitive _ ab _ ia,g⟩

theoremₛ visit_club (old : ∀ α, M.mem α β → SmallLimit_d (pairs Z) ω κ α →
    Often_d (pairs Z) ω A D κ α) :
    ∃ C, Oc_club_d κ C ∧ ∀ j, M.mem j C → M.mem j κ ∧ M.IsLimitOrdinal j ∧
      ∃ X, Crossing_d (pairs Z) ω A κ β j X ∧
        ∀ α, M.mem α β → M.mem α X → SmallLimit_d (pairs Z) ω κ α →
          ∀ z, M.mem z j → ∃ i, M.mem i j ∧ M.mem z i ∧ HitFrom_d (pairs Z) ω A D i κ α := by
  let I := pairs Z
  have base := top.base
  obtainₛ R, _rel, read := ⟪l, a ∈ κ | ∃ X, Hull_d(U,B,s,l,p,p,X) ∧
    VisitStage_d(ω,A,D,κ,β,X,l,a)⟫ using I
  obtain ⟨F,f,close⟩ := base.closure_points read (by
    intro l lk
    obtain ⟨X,g⟩ := top.ladder.at_seed lk
    obtain ⟨a,ak,v⟩ := top.visit_stage old lk g
    exact ⟨a,ak,X,g,v⟩)
  obtain ⟨E,e,get⟩ := top.crossing_club
  obtain ⟨C,c,inter⟩ := oc_inter_club_l I Z base.hw base.wk base.reg f e
  refine ⟨C,c,?_⟩
  intro j jc
  obtain ⟨jf,je⟩ := (inter _).mp jc
  obtain ⟨jk,jl,X,x⟩ := get j je
  refine ⟨jk,jl,X,x,?_⟩
  intro α ab ax sm z zj
  have g := ((crossing_iff top.arc.hierarchy top.loc top.std).mp x).2.1
  obtain ⟨k,kj,Y,y,ay⟩ := top.ladder.src.initial_point jl g ax
  obtain ⟨l,lj,kl,zl⟩ := higher Z jl kj zj
  obtain ⟨a,aj,V,v,w⟩ := (close _ jf).2.2 _ lj
  have av := y.seed_mono v ((jl.1.mem lj).transitive _ kl) _ ay
  obtain ⟨i,ia,li,hit⟩ := w α av ab sm
  have ij := jl.1.transitive _ aj _ ia
  exact ⟨i,ij,(jl.1.mem ij).transitive _ li _ zl,hit⟩

end TopSpan

end InfinitaryCombinatorics.Jensen.Morass
