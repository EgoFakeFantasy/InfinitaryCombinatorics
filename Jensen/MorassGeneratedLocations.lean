import MorassSuccessorClub

/-! # Two clubs of canonical projections in L

For each of club many β below the successor, club many heights
below κ carry canonical projections of its first location. The
inner club may depend on β.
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

set_predicate GeneratedLocations_d / generatedLocations_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ T A C, Formula.satisfies_isTransitive_iff(T) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) ∧
      TableClub_d(ω,A,κ,θ,C) ∧
      ∀ β ∈ C, ∃ U L B W E s p D, Location_d(ω,A,β,U,L,B,W,E,s) ∧
        Standard_d(ω,U,L,B,s,κ,p) ∧ Oc_club_d(κ,D) ∧
        (∀ i, i ∈ D ↔ i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧
          ReflectingHeight_d(ω,U,B,W,s,κ,β,p,i)) ∧
        (∀ i ∈ D, CanonicalProjection_d(ω,A,U,L,B,W,s,κ,β,p,i)) ∧
        ∀ b ∈ κ, ∀ i ∈ D, (Same_d(i,b) ∨ i ∈ b) →
          ∃ d ∈ D, (Same_d(d,b) ∨ d ∈ b) ∧
            ∀ l ∈ D, (Same_d(l,b) ∨ l ∈ b) → Same_d(l,d) ∨ l ∈ d⟫

def generatedLocations : Sentence := ⟨generatedLocations_m,generatedLocations_m_freeClosed⟩

theoremₛ generatedLocations_models (H : M.Models ZFL) :
    M.SatisfiesSentence generatedLocations := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  have choice := js_zfc_l Z vl
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  have club := (locationClub_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (locationClub_models choice) f)
  apply (generatedLocations_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨choice,hw,wk,reg⟩
  obtain ⟨T,A,C,arc,top⟩ := table_club base ht all
  refine ⟨T,A,C,arc.tr,fun _ _ _ _ _ => arc.read,top,?_⟩
  intro β bc
  obtain ⟨bt,kb,lim,early⟩ := top.2.2 β bc
  obtain ⟨U,L,B,W,E,s,loc⟩ := top.2.1 β bt kb
  obtain ⟨_,_,tab⟩ := early _ _ _ _ _ _ loc
  obtain ⟨p,D,std,cs⟩ := club ω κ β T A U L B W E s hw wk reg kb lim arc.tr
    (fun _ _ _ _ _ => arc.read) loc (tab.generates arc loc lim kb)
  exact ⟨U,L,B,W,E,s,p,D,loc,std,cs⟩

theoremₛ generatedLocations_derives : Derives ZFL generatedLocations :=
  of_models (.zf .extensionality) fun _ => generatedLocations_models

theoremₛ generatedLocations_in_L_derives : Derives ZF (inL generatedLocations) :=
  in_L _ fun _ => generatedLocations_models

end InfinitaryCombinatorics.Jensen.Morass
