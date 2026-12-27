import MorassTwoMatchTriangle
import MorassTwoLongTowers

/-! # Successor towers over a prescribed ordinary diagram

The old lower graph supplies the entrance. Neither a new choice of
entrance nor a change to the prescribed diagram is required. The result
identifies the new width and the whole family of projected graphs.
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

set_predicate MatchedTower_d / morassTwoMatchedTower_m (κ D N U H j a V) in M using I :=
  ⟪Tower_d(κ,D,N,U,H,j,a) ∧ Projects_d(U,V,H)⟫

set_predicate MatchStepLaw_d / morassTwoMatchStepLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a V J b B c t L,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    MatchedTower_d(κ,D,N,U,H,j,a,V) → Formula.satisfies_isOrdinal_iff(J) →
    Diagram_d(V,J) → H ∈ J → Cell_d(V,H,b,B) → SplitIndex_d(V,j,H,a,c) →
    Map_d(D,c,a,t) → Formula.satisfies_isSuccessor_iff(L,H) →
    ∃ E K T m, TowerStep_d(κ,D,N,U,H,j,a,c,t,E,K,T,L,b,m) ∧ Projects_d(T,V,L)⟫

end

theoremₛ TowerStep_d.matches (step : TowerStep_d (pairs Z) κ D N U H j a c t E K T L d m)
    (src : MatchedTower_d (pairs Z) κ D N U H j a V) (st : Stage Z V J)
    (hl : M.mem H J) (ch : Cell_d V H b B) (idx : SplitIndex_d V j H a c) :
    d = b ∧ Projects_d T V L := by
  obtain ⟨⟨_,_,_,_,_,hj,_,⟨_,cj⟩,_⟩,view⟩ := src
  obtain ⟨_,vj⟩ := view.2.1 _ hj.predecessor_mem _ _ cj
  obtain ⟨_,_,branches⟩ := idx.branches st hl hj vj ch
  obtain ⟨⟨_,_,kd,ok,diag,_,_,_,_,rt,_⟩,next,⟨_,up⟩,_⟩ := step
  obtain ⟨rfl,exactly⟩ := branches.match_step st hj hl vj ch cj next
    ⟨ok,diag⟩ kd.predecessor_mem up rt
  exact ⟨rfl,exactly.append st hj hl ch next cj view up.1 up.2.1⟩

theoremₛ MatchedTower_d.advance (src : MatchedTower_d (pairs Z) κ D N U H j a V)
    (base : Base Z ω κ) (st : Stage Z V J) (hl : M.mem H J) (ch : Cell_d V H b B)
    (idx : SplitIndex_d V j H a c) (entrance : Map_d D c a t) (next : M.SuccessorOf L H) :
    ∃ E K T m, TowerStep_d (pairs Z) κ D N U H j a c t E K T L b m ∧ Projects_d T V L := by
  obtain ⟨_,_,_,_,_,s⟩ := src.1.extend base entrance next
  obtain ⟨rfl,proj⟩ := s.matches src st hl ch idx
  exact ⟨_,_,_,_,s,proj⟩

def matchStep : Sentence := ⟨morassTwoMatchStepLaw_m,morassTwoMatchStepLaw_m_freeClosed⟩

theoremₛ matchStep_models (h : M.Models ZFC) : M.SatisfiesSentence matchStep := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoMatchStepLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H j a V J b B c t L hw wk reg s o d m u z q r
  exact s.advance (show Base Z ω κ from ⟨h,hw,wk,reg⟩) ⟨o,d⟩ m u z q r

theoremₛ matchStep_derives : Derives ZFC matchStep :=
  of_models (.zf .extensionality) fun _ => matchStep_models

theoremₛ matchStep_in_L_derives : Derives ZF (inL matchStep) :=
  in_L _ fun _ h => matchStep_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
