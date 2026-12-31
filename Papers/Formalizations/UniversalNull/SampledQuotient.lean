import Formalizations.UniversalNull.FiniteState
import Formalizations.UniversalNull.Detection
import Formalizations.UniversalNull.DrawPanel
import Formalizations.UniversalNull.QuotientPanel

/-! Simultaneous detection in the extension gives a positive panel
on the completion of the old conditions surviving the common generic. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate SampledQuotient_d / sampledQuotient_m (w A R z U X) in M using K₀ :=
  ⟪∃ Q J I L F, (∀ a, a ∈ Q ↔ a ∈ A ∧ ∃ p ∈ X, ceiling_sat_l(R,U,a,p)) ∧
    (∀ a ∈ A, ∃ p, ceiling_sat_l(R,U,a,p)) ∧
    Formula.satisfies_isPowerSet_iff(J,w) ∧ trials_sat_l(w,J,I,L) ∧ panel_sat_l(A,R,z,J,F) ∧
    (∀ j W, entry_sat_l(j,W,F) → W ⊆ Q ∧ ∀ u ∈ U, (u ∈ W ↔ u ∈ X)) ∧
    (∀ a ∈ Q, ∃ n ∈ w, frequent_sat_l(L,F,n,a)) ∧
    completedPanel_sat_l(w,Q,R,J,I,L,F) ∧
    ∃ V B S t G H f, restricted_sat_l(Q,R,V) ∧ cond_order_sat_l(Q,V,Q) ∧
      regular_sat_l(Q,V,B,S,t) ∧ BooleanZF.cba_sat_l(B,S,t) ∧
      panel_sat_l(B,S,t,J,G) ∧ (∀ j Y, entry_sat_l(j,Y,G) → preservesVotes_sat_l(B,S,t,F,j,Y)) ∧
      FilterZF.maximal_sat_d(I,H) ∧ L ⊆ H ∧ probability_sat_l(w,B,S,t,f) ∧
      ∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,H,G,x,r)⟫
end

theoremₛ sample_quotient (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (sub : M.MemberSubset U A) (nonempty : ∃ h, M.mem h H)
    (small : M.CardinalLessOrEqual pairs H w)
    (states : ∀ h, M.mem h H → ∀ W, Preimage_d M A h X W →
      State_d pairs A R z W ∧ ∀ u, M.mem u U → (M.mem u W ↔ M.mem u X))
    (det : ∀ a, M.mem a A → ∃ p, Ceiling_d M R U a p ∧ Detected_d M H a p X) :
    SampledQuotient_d pairs w A R z U X := by
  obtainₛ Q,cut := ⟪a ∈ A | ∃ p ∈ X, ceiling_sat_l(R,U,a,p)⟫
  obtain_dep ⟨J,I,L,F,pj,trials,panel,draw,freq⟩ :=
    draw_panel Z hw nonempty small (fun h hh W c => (states h hh W c).1)
  have votes j W (jw : ent j W F) :
      M.MemberSubset W Q ∧ ∀ u, M.mem u U → (M.mem u W ↔ M.mem u X) := by
    obtain_dep ⟨h,hh,pre⟩ := draw j W jw
    refine ⟨?_,(states h hh W pre).2⟩
    intro a ha
    obtain_dep ⟨aa,x,hx,ax⟩ := (pre a).mp ha
    obtain_dep ⟨p,least,hit⟩ := det a aa
    exact (cut a).mpr ⟨aa,p,hit.mpr ⟨h,hh,x,hx,ax⟩,least⟩
  have positive a (ha : M.mem a Q) : ∃ n, M.mem n w ∧ Frequent_d pairs L F n a := by
    obtain_dep ⟨aa,p,hp,pu,least⟩ := (cut a).mp ha
    obtain_dep ⟨r,⟨ru,minR⟩,hit⟩ := det a aa
    have pr := alg.2.2.1 p (sub p pu) r (sub r ru)
      ((least r ru).mpr ((minR r ru).mp (alg.1 r (sub r ru))))
      ((minR p pu).mpr ((least p pu).mp (alg.1 p (sub p pu))))
    obtain_dep ⟨h,hh,x,hx,ax⟩ := hit.mp (pr ▸ hp)
    exact freq h hh a aa x hx ax
  have completed := complete_panel Z hw alg (Q := Q) (fun a ha => ((cut a).mp ha).1)
    trials panel (fun j _ x ⟨W,jw,xw⟩ => (votes j W jw).1 x xw) positive
  refine ⟨Q,J,I,L,F,cut,?_,pj,trials,panel,votes,positive,completed,?_⟩
  · intro a ha
    obtain_dep ⟨p,cp,_⟩ := det a ha
    exact ⟨p,cp⟩
  obtain_dep ⟨V,B,S,t,G,res,ord,reg,big,pg,keep,_,pos,_⟩ := completed
  obtain_dep ⟨H,f,ultra,extendsL,prob,lim⟩ :=
    averaging_in_model Z w B S t J I L G hw (finitary Z big) pg trials pos
  exact ⟨V,B,S,t,G,H,f,res,ord,reg,big,pg,keep,ultra,extendsL,prob,lim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
