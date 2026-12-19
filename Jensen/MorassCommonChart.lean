import MorassCrossing

/-! # One chart for all earlier labels and all smaller seeds

The two quantifier blocks use exactly the same Mostowski graph.
All labels strictly below the endpoint are read in both directions.
The smaller comparisons project and lift along this graph.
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
set_predicate CommonChart_d / commonChart_m () in M using I :=
  ⟪∀ ω T A κ β i X, Formula.satisfies_isOmega_iff(ω) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    ω ∈ κ → SmallLimit_d(ω,κ,β) → i ∈ κ → Formula.satisfies_isLimitOrdinal_iff(i) →
    Crossing_d(ω,A,κ,β,i,X) →
    ∃ P j δ, Transitions.iso_sat(X,P,j) ∧ Formula.satisfies_isTransitive_iff(P) ∧
      FixedBy_d(j,i) ∧ rd_entry0_sat_l(κ,i,j) ∧ OrdinalTrace_d(j,P,β,δ) ∧
      SmallLimit_d(ω,i,δ) ∧
      (∀ α ∈ β, ∀ γ, rd_entry0_sat_l(α,γ,j) →
        (SmallLimit_d(ω,κ,α) ↔ SmallLimit_d(ω,i,γ)) ∧
        (SmallLimit_d(ω,κ,α) → ∃ Y V, Slice_d(X,V,Y) ∧ Incl_d(α,V) ∧
          Crossing_d(ω,A,κ,α,i,Y))) ∧
      ∀ a ∈ i,
        (∀ Y, Crossing_d(ω,A,κ,β,a,Y) →
          ∃ Q, Copies_d(j,Y,Q) ∧ Crossing_d(ω,A,i,δ,a,Q)) ∧
        (∀ Q, Crossing_d(ω,A,i,δ,a,Q) →
          ∃ Y, Copies_d(j,Y,Q) ∧ Crossing_d(ω,A,κ,β,a,Y))⟫

def commonChart : Sentence := ⟨commonChart_m,commonChart_m_freeClosed⟩

theoremₛ commonChart_models (Z : M.Models ZF) : M.SatisfiesSentence commonChart := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (commonChart_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω T A κ β i X hw tr arr wk sm ik il h
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  obtain ⟨_,_,P,_,j,δ,win,s,⟨_,_,_,_,l⟩,relay⟩ := h.project arc sm wk ik il
  have c := win.chart
  refine ⟨P,j,δ,c.iso,c.vt,win.fixed,win.ki,win.tr,s,?_,?_⟩
  · intro α ab γ e
    refine ⟨win.label h.1.1 ab e,?_⟩
    intro d
    obtain ⟨_,_,_,_,_,_,_,k,_,cut,m⟩ := h.slice arc sm.2.1 ab (c.src e) d
    exact ⟨_,_,cut,k.2.1,m⟩
  intro a ai
  have sub := il.1.transitive _ ai
  constructor
  · intro Y g
    obtain ⟨_,cp⟩ := copy_ex Z c.iso (h.mono arc.hierarchy g sub)
    exact ⟨_,cp,(relay a sub _ _ cp).mp g⟩
  intro Q g
  obtain ⟨_,_,_,_,_,_,_,d,_,q⟩ := g.2
  obtain ⟨rfl,_⟩ := d.unique arc.hierarchy l
  obtain ⟨_,cp⟩ := copy_back Z c.iso q.1.1
  exact ⟨_,cp,(relay a sub _ _ cp).mpr g⟩

theoremₛ commonChart_derives : Derives ZF commonChart :=
  of_models .extensionality fun _ => commonChart_models

theoremₛ commonChart_in_L_derives : Derives ZF (inL commonChart) :=
  in_L _ fun _ h => commonChart_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass
