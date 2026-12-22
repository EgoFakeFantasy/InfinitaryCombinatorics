import Formalizations.UniversalNull.TapeSlots
import Formalizations.UniversalNull.CompatibleRead

/-! A single prefix length suffices to read all the terminal cells
with keys below a given level. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (hm : M.mem m w) (hn : M.mem n w) (mn : M.MemberSubset m n)
    (pn : pow U n) (slots : prod I n U) {σ : M.Domain}

include Z in
theoremₛ key_depth (hw : M.IsOmega w) (hm : M.mem m w) (hn : M.mem n w) :
    ∃ l, M.mem l w ∧ ∀ k, M.mem k m → ∀ i, M.mem i w → M.SuccessorOf i k →
      ∀ j, plus j i n → M.MemberSubset j l := by
  have wo := hw.isOrdinal kp
  obtain_dep ⟨s,sm,hs⟩ := hw.1.2 m hm
  obtain_dep ⟨l,hl,_,_,bound⟩ := depth Z hw hn hs
  refine ⟨l,hl,?_⟩
  intro k hk i hi si
  apply bound i
  rcases wo.compare_eq_l Z.1 hi hm with eq | im | mi
  · exact eq.symm ▸ sm.predecessor_mem
  · exact (sm i).mpr (.inl im)
  rcases (si m).mp mi with mk|eq
  · exact (KP.mem_irrefl_d kp m ((wo.mem hm).transitive k hk m mk)).elim
  have eq' := Z.1.eq_of_same_members m k eq
  exact (KP.mem_irrefl_d kp k (eq' ▸ hk)).elim

include Z hw py hn in
theoremₛ label_cell (hk : M.mem k w) (hi : M.mem i w) (si : M.SuccessorOf i k)
    (hx : M.mem x P) (xy : Attach_d pairs w i k x y) (sum : plus j i n)
    (lev : Level_d M w P a p n) (px : Forest.Label_d M p k x t) (td : ent t d L)
    (tube : Tube_d M P j y A) : Tagged_d pairs w P L p A d := by
  have sub : M.MemberSubset i j := fun h hh =>
    ZF.ordinalAddition_left_member_mem_value zf pairs ((hw.isOrdinal kp).mem hi)
      ((hw.isOrdinal kp).mem hn) hh sum
  intro z hz
  have yz := ((tube z).mp hz).2
  obtain_dep ⟨v,hv,vz⟩ := strip Z hw py (link xy.1 (trim sub yz))
  have xv := (agreement Z hw hi hn sum xy vz).mpr yz
  exact ⟨k,hk,v,hv,⟨i,hi,si,vz⟩,t,lev.2 k hk x hx v hv xv t px,td⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
