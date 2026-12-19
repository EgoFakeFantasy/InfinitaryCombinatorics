import MorassTopArchive

/-! # A simultaneous supply of top comparisons in L

One archive works for every top label. These include a club in
the successor, each with a club of small source heights.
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
set_predicate CrossingSupply_d / crossingSupply_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ T A C, Formula.satisfies_isTransitive_iff(T) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) ∧
      Oc_club_d(θ,C) ∧ (∀ β ∈ C, SmallLimit_d(ω,κ,β)) ∧
      ∀ β ∈ θ, SmallLimit_d(ω,κ,β) →
        (∃ D, Oc_club_d(κ,D) ∧ ∀ i ∈ D, i ∈ κ ∧
          Formula.satisfies_isLimitOrdinal_iff(i) ∧
          ∃ X P j, ∃ δ ∈ κ, Crossing_d(ω,A,κ,β,i,X) ∧ Transitions.iso_sat(X,P,j) ∧
            FixedBy_d(j,i) ∧ rd_entry0_sat_l(κ,i,j) ∧ OrdinalTrace_d(j,P,β,δ) ∧
            SmallLimit_d(ω,i,δ)) ∧
        ∀ α ∈ β, ∃ a ∈ κ, ∀ i ∈ κ, a ∈ i → ∀ X, Crossing_d(ω,A,κ,β,i,X) → α ∈ X⟫

def crossingSupply : Sentence := ⟨crossingSupply_m,crossingSupply_m_freeClosed⟩

theoremₛ crossingSupply_models (H : M.Models ZFL) : M.SatisfiesSentence crossingSupply := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (crossingSupply_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  obtain ⟨T,A,data⟩ := top_archive base ht all
  obtain ⟨C,c,sm⟩ := small_limit_club base ht all
  refine ⟨T,A,C,data.arc.tr,fun _ _ _ _ _ => data.arc.read,c,sm,?_⟩
  intro β bt a
  obtain ⟨_,_,_,_,_,_,_,top⟩ := data.top bt a
  refine ⟨?_,fun _ m => top.eventually_contains (top.loc.2.1 _ m)⟩
  obtain ⟨D,d,u⟩ := top.crossing_club
  refine ⟨D,d,?_⟩
  intro i id'
  obtain ⟨ik,il,X,x⟩ := u i id'
  obtain ⟨_,_,P,_,j,δ,win,g,_⟩ := x.project data.arc a wk ik il
  have iso := win.chart.iso
  exact ⟨ik,il,X,P,j,δ,top.small_projection x ik iso win.tr g.2.1,x,iso,
    win.fixed,win.ki,win.tr,g⟩

theoremₛ crossingSupply_derives : Derives ZFL crossingSupply :=
  of_models (.zf .extensionality) fun _ => crossingSupply_models

theoremₛ crossingSupply_in_L_derives : Derives ZF (inL crossingSupply) :=
  in_L _ fun _ => crossingSupply_models

end InfinitaryCombinatorics.Jensen.Morass
