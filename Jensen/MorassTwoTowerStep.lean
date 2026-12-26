import MorassTwoRightExtension
import MorassTwoKeepUpper
import MorassTwoUpperSuccessor

/-! # The simultaneous successor step

The input supplies an arrow of the old lower diagram, not a
partial upper extension. Extend the two tables together. The final
right branch is the one just constructed and the new pair satisfies
the same invariant as its predecessor.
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


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tower_d / morassTwoTower_m (κ D N U H j a) in M using I :=
  ⟪a ∈ κ ∧ Formula.satisfies_isSuccessor_iff(N,a) ∧ Diagram_d(D,N) ∧
    NarrowLevels_d(D,N,κ) ∧ Formula.satisfies_isOrdinal_iff(H) ∧
    Formula.satisfies_isSuccessor_iff(H,j) ∧ Stages_d(D,U,H) ∧
    (∃ A, Cell_d(U,j,a,A)) ∧ NarrowLevels_d(U,H,N) ∧ ∀ k ∈ H, Light_d(κ,U,k)⟫

set_predicate TowerStep_d / morassTwoTowerStep_m (κ D N U H j a i t E K T L b m) in M using I :=
  ⟪RightExtension_d(κ,D,N,i,a,t,b,K,E,m) ∧ Formula.satisfies_isSuccessor_iff(L,H) ∧
    (∃ F, UpperSuccessor_d(κ,E,U,H,j,a,b,m,L,T,F)) ∧ Tower_d(κ,E,K,T,L,H,b)⟫

set_predicate TowerStepLaw_d / morassTwoTowerStepLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a i t, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,j,a) →
    Map_d(D,i,a,t) → ∃ E K T L b m, TowerStep_d(κ,D,N,U,H,j,a,i,t,E,K,T,L,b,m)⟫

end

theoremₛ Tower_d.extend (tower : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) (leg : Map_d D i a t) (next : M.SuccessorOf L H) :
    ∃ E K T b m, TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m := by
  obtain ⟨ak,na,d,n,oh,hj,old,⟨A,last⟩,below,light⟩ := tower
  obtain ⟨b,K,E,m,ext⟩ := right_extension base ak na d n leg
  refine Exists.intro E (Exists.intro K ?_)
  have on' := KP.successor_isOrdinal (ZF.modelsKP Z) (base.ord.mem ak) na
  obtain ⟨ab,bk,kb,ok,diag,copy,narrow,small,em,rt,entry⟩ := ext
  have cp : LowerCopy Z D E N := ⟨on',copy⟩
  have lifted := cp.stages oh below old
  have st : Stage Z E K := ⟨ok,diag⟩
  have bK := kb.predecessor_mem
  obtain ⟨T,F,up⟩ := lifted.upper_successor base st bK (small _ bK) oh hj last
    (light _ hj.predecessor_mem) em rt next
  have u := up.lights next light
  have add := up.1
  have oldK : NarrowLevels_d U H K := by
    intro x xh v B c
    exact ok.transitive _ bK _ (((Le_d.pred Z na).mp (below _ xh _ _ c)).inside (ok.mem bK) ab)
  exact ⟨T,b,m,⟨ab,bk,kb,ok,diag,copy,narrow,small,em,rt,entry⟩,next,⟨F,up⟩,
    bk,kb,diag,narrow,KP.successor_isOrdinal (ZF.modelsKP Z) oh next,next,
    up.2.1,⟨F,add.last⟩,UpperAppend.narrow Z add next oldK bK,u⟩

theoremₛ Tower_d.step (tower : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) (leg : Map_d D i a t) :
    ∃ E K T L b m, TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m := by
  obtain ⟨L,_,next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) tower.2.2.2.2.1
  obtain ⟨E,K,T,b,m,s⟩ := tower.extend base leg next
  exact ⟨E,K,T,L,b,m,s⟩

def towerStep : Sentence := ⟨morassTwoTowerStepLaw_m,morassTwoTowerStepLaw_m_freeClosed⟩

theoremₛ towerStep_models (h : M.Models ZFC) : M.SatisfiesSentence towerStep := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTowerStepLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H j a i t hw wk reg tower leg
  exact tower.step (show Base Z ω κ from ⟨h,hw,wk,reg⟩) leg

theoremₛ towerStep_derives : Derives ZFC towerStep :=
  of_models (.zf .extensionality) fun _ => towerStep_models

theoremₛ towerStep_in_L_derives : Derives ZF (inL towerStep) :=
  in_L _ fun _ h => towerStep_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
