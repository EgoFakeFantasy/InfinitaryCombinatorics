import RandomDemand
import RandomFront

/-! Use the existing Miller thinning theorem for one labelled step. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D

/-- Thin the ordinary front using only pairs with viable labels.
Then fix one such label per surviving pair, so future transitions
cannot change an earlier commitment. -/
theoremₛ advance (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (good : pool) (hull : Hsub_d pairs w χ τ N)
    (rect : prod W S A) (bound : ∀ h, Flags_d pairs w Q h → M.mem h V)
    (empty : ∀ a, ¬ M.mem a o) (yn : M.mem Y N) (dense : Dense_set_d M A T A Y)
    (hn : M.mem H N) (hq : M.mem H Q) (want : Demand_d M A T Q σ i Y H)
    (level : Level_d pairs w B N I W V F) :
    ∃ G, Level_d pairs w B N I W V G ∧ Move_d pairs w S A T B R Q V o σ i F G := by
  obtain_dep ⟨sub,L,_,front,f⟩ := level
  obtainₛ C,cut := ⟪a ∈ W | ∃ g ∈ V, install_sat_l(w,S,A,B,Y,H,F,I,a,g)⟫ using pairs
  have many t p (tp : ent t p L) n (hn' : M.mem n w) :
      ∃ j, M.mem j w ∧ M.mem n j ∧ ∃ u, M.mem u p ∧ Fseq_end_d pairs w u t j ∧
        Miller.Viable_d pairs w B R N o i L C u := by
    obtain_dep ⟨z,h,hz,code⟩ := entry_tag Z f tp
    obtain_dep ⟨j,hj,nj,y,hy,U,hu,jump⟩ :=
      (good z (sub z hz)).2.2.2 Y yn dense H hn hq n hn'
    have follows : Follows_d pairs w S A B Y H F y := ⟨z,hz,j,U,hu,jump⟩
    obtain_dep ⟨v,r,d,s,q,g,b,c,_,_,nar,_,u,ur,vu,us,_⟩ := jump
    obtain ⟨rfl,rfl,rfl⟩ := tag_eq b code
    obtain ⟨qa,sq,fork,flags⟩ := data Z space (good y hy).1 c
    have qb := trees.sub q qa
    have qn := (tag_from Z hull (good y hy).2.1 c).2.1
    obtain_dep ⟨a,ya,sa⟩ := c
    have aw := (rect a).mpr ⟨s,((m.2.1 q).mp qb).1.1 s sq,q,qa,sa⟩
    have ac := (cut a).mpr ⟨aw,g,bound g flags,y,hy,ya,follows⟩
    refine ⟨j,hj,nj,u,ur,vu,a,ac,s,q,sa,qb,qn,sq,fork,us,?_,_,_,j,tp,ur,vu,nar.1⟩
    rintro X ⟨⟨b,_,hb⟩,_⟩
    exact (empty b hb).elim
  obtain_dep ⟨K,kc,fr,adv⟩ := Miller.advance_thin Z hw m front i many
  let ρ := ((((((((Definable.nilEnv w).push w).push S).push A).push B).push Y).push H).push F).push I
  let φ : BinarySchema 8 := {
    code := closedₛ install_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a g : φ.denote ρ a g ↔ Install_d pairs w S A B Y H F I a g :=
    readₛ install_sat_l pairs Z.1 ((ρ.push a).push g)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := K) (Y := V) (by
    intro a ha
    obtain_dep ⟨g,hg,ok⟩ := ((cut a).mp (kc a ha)).2
    exact ⟨g,hg,(rel a g).mpr ok⟩)
  have next y (hy : M.mem y G) : M.mem y I ∧ Follows_d pairs w S A B Y H F y := by
    obtain_dep ⟨a,g,tag'⟩ := fg.1.1 y hy
    obtain_dep ⟨z,hz,code,ok⟩ := (rel a g).mp (pick a g ⟨y,tag',hy⟩)
    exact kpair_unique_l M Z.1 code tag' ▸ And.intro hz ok
  exact ⟨G,⟨fun y hy => (next y hy).1,K,fun a ha => ((cut a).mp (kc a ha)).1,fr,fg⟩,
    L,K,Y,H,f,fg,adv,want,fun y hy => (next y hy).2⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
