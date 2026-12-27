import MorassTwoEntranceCutSet

/-! # A right entrance with arbitrary finite gaps

The same arrow is installed at an actual upper successor and is
the first movement after prepending any earlier left branch.
The whole construction can be prolonged through the proper stages
without changing a cell in either of the two constructed tables.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate CutWitness_d / morassTwoCutWitness_m (κ D U j a i X F N W R k l b c t n) in M using I :=
  ⟪j ∈ k ∧ Formula.satisfies_isSuccessor_iff(l,k) ∧ Tower_d(κ,F,N,W,R,l,c) ∧
    Keeps_d(D,U,j,F,W) ∧ (∃ B, Cell_d(W,k,b,B)) ∧
    Installed_d(F,W,j,k,l,a,b,c,i,t,n) ∧ ExactCuts_d(X,t)⟫

set_predicate FiniteEntrancesLaw_d / morassTwoFiniteEntrancesLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a i X, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,j,a) →
    i ∈ a → Finite_d(ω,X) → EntranceLabels_d(D,i,X) →
    ∃ F K W R k l b c t n, CutWitness_d(κ,D,U,j,a,i,X,F,K,W,R,k,l,b,c,t,n) ∧
      ∀ P, ∃ G T, TowerExtension_d(κ,P,F,W,l,G,T)⟫

set_predicate CutBlocksLaw_d / morassTwoCutBlocksLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a i s P k l, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,j,a) →
    Map_d(D,i,a,s) → Formula.satisfies_isOrdinal_iff(k) → j ∈ k →
    CutList_d(D,i,j,k,P) → Formula.satisfies_isSuccessor_iff(l,k) →
    HasBlock_d(κ,D,U,H,j,a,i,s,P,k,l)⟫

end

theoremₛ Tower_d.install_cuts (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (ia : M.mem i a) (jk : M.mem j k) (mid : Tower_d (pairs Z) κ E A T L k b)
    (keep : Keeps_d D U j E T) (leg : Map_d E i b t) (gaps : ExactCuts_d X t) :
    ∃ F K W R l c n, CutWitness_d (pairs Z) κ D U j a i X F K W R k l b c t n := by
  obtain ⟨_,_,_,_,_,_,step⟩ := mid.step base leg
  obtain ⟨_,cj⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨_,ck⟩ := mid.2.2.2.2.2.2.2.1
  have lk := mid.2.2.2.2.2.1
  have more := step.keeps mid
  exact ⟨_,_,_,_,_,_,_,jk,lk,step.2.2.2,
    keep.compose more (mid.at_index base.ord) (.inr jk),
    ⟨_,(more.1 _ (.inl rfl) _ _).mpr ck⟩,
    step.install mid base jk ((keep.1 _ (.inl rfl) _ _).mpr cj) ia leg,gaps⟩

theoremₛ Tower_d.finite_entrance (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (ia : M.mem i a) (fin : Finite_d (pairs Z) ω X) (labels : EntranceLabels_d D i X) :
    ∃ F K W R k l b c t n, CutWitness_d (pairs Z) κ D U j a i X F K W R k l b c t n := by
  obtain ⟨E,A,T,L,k,b,t,jk,mid,keep,leg,gaps⟩ := src.later_cut_set base ia fin labels
  obtain ⟨_,_,_,_,_,_,_,w⟩ := src.install_cuts base ia jk mid keep leg gaps
  exact ⟨_,_,_,_,_,_,_,_,_,_,w⟩

def finiteEntrances : Sentence :=
  ⟨morassTwoFiniteEntrancesLaw_m,morassTwoFiniteEntrancesLaw_m_freeClosed⟩

theoremₛ finiteEntrances_models (h : M.Models ZFC) : M.SatisfiesSentence finiteEntrances := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFiniteEntrancesLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H j a i X hw wk reg src ia fin lab
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,w⟩ := src.finite_entrance base ia fin lab
  exact ⟨_,_,_,_,_,_,_,_,_,_,w,w.2.2.1.extend_all base⟩

theoremₛ finiteEntrances_derives : Derives ZFC finiteEntrances :=
  of_models (.zf .extensionality) fun _ => finiteEntrances_models

theoremₛ finiteEntrances_in_L_derives : Derives ZF (inL finiteEntrances) :=
  in_L _ fun _ h => finiteEntrances_models (js_zfc_l (lZF h) (h.2 _ .constructible))

def cutBlocks : Sentence := ⟨morassTwoCutBlocksLaw_m,morassTwoCutBlocksLaw_m_freeClosed⟩

theoremₛ cutBlocks_models (h : M.Models ZFC) : M.SatisfiesSentence cutBlocks := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoCutBlocksLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H j a i s P k l hw wk reg src leg ok jk req lk
  exact src.block ⟨h,hw,wk,reg⟩ leg ok jk req lk

theoremₛ cutBlocks_derives : Derives ZFC cutBlocks :=
  of_models (.zf .extensionality) fun _ => cutBlocks_models

theoremₛ cutBlocks_in_L_derives : Derives ZF (inL cutBlocks) :=
  in_L _ fun _ h => cutBlocks_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
