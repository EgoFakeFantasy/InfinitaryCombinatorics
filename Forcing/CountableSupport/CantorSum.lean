import CantorThreshold
import YesMetaZFC.SetTheory.CumulativeOmega

/-! Disjoint large clopens and finite covers of small total cost. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf

theoremₛ small_words (hw : M.IsOmega w) (hm : M.mem m w) (u : pow U m) :
    fin U :=
  ZF.finite_power_l zf pairs hw ⟨m,hm,refl Z m⟩ u

theoremₛ cost_union (hw : M.IsOmega w) (fi : fin I) (fd : fin D)
    (size : prod J I D) (small : ∀ i, M.mem i I → Cost_d pairs w J i)
    (cover : ∀ x, M.mem x X → ∃ i, M.mem i I ∧ M.mem x i) : Cost_d pairs w D X := by
  obtain_dep ⟨n,hn,after⟩ := cost_family Z hw fi small
  refine ⟨n,hn,?_⟩
  intro m hm nm U A u a
  obtainₛ W,un := ⟪I ∪ A⟫
  obtainₛ H,graph,read := ⟪i,x ∈ W | x ∈ i⟫ using pairs
  have fa := ZF.finite_subset_l pairs zf (small_words Z hw hm u)
    (show M.MemberSubset A U from fun x hx => (u x).mpr ((a x).mp hx).2)
  apply upper_sum Z hw fi fd fa size (H := H)
  · intro x hx
    obtain_dep ⟨i,hi,xi⟩ := cover x ((a x).mp hx).1
    exact ⟨i,hi,(read i x).mpr ⟨(un i).mpr (.inl hi),(un x).mpr (.inr hx),xi⟩⟩
  intro i hi B part
  obtain_dep ⟨C,c⟩ := words Z m i
  refine weaker Z (after i hi m hm nm U C u c) (refl Z J) (inc Z ?_)
  intro x hx
  obtain ⟨xa,ix⟩ := (part x).mp hx
  exact (c x).mpr ⟨((read i x).mp ix).2.2,((a x).mp xa).2⟩

/-- There are at most |D| disjoint clopens whose measure exceeds
1/|D|. All of them are counted at the same finite level. -/
theoremₛ large_family (hw : M.IsOmega w) (power : pow P w) (fi : fin I)
    (cl : ∀ i, M.mem i I → Clopen_d M w P i)
    (sep : ∀ i j x, M.mem i I → M.mem j I → M.mem x i → M.mem x j → i = j)
    (big : ∀ i, M.mem i I → ¬ Cost_d pairs w D i) : card I D := by
  obtain_dep ⟨n,hn,dec⟩ := decide_family Z hw fi cl
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtainₛ W,un := ⟪I ∪ U⟫
  obtainₛ H,graph,read := ⟪i,x ∈ W | x ∈ i⟫ using pairs
  apply lower_sum Z hw fi (small_words Z hw hn u) ((u n).mpr (fun _ h => h)) (H := H)
  · intro i j x hi hj _ e f
    exact sep i j x hi hj ((read i x).mp e).2.2 ((read j x).mp f).2.2
  intro i hi A part
  apply large_words Z hw power hn (dec i hi) u _ (big i hi)
  intro x
  refine (part x).trans ⟨fun e => ⟨((read i x).mp e.2).2.2,(u x).mp e.1⟩,?_⟩
  rintro ⟨xi,xn⟩
  have xu := (u x).mpr xn
  exact ⟨xu,(read i x).mpr ⟨(un i).mpr (.inl hi),(un x).mpr (.inr xu),xi⟩⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
