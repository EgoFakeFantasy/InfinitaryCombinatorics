import Formalizations.UniversalNull.MatchSums
import Formalizations.UniversalNull.DeterminedBits
import Formalizations.UniversalNull.PrefixRemainder

/-! Only the all-zero continuation in the free block can escape the source cells. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Prefix RandomInput Forest Insertion
local_alias "plus" => M.IsOrdinalAddition pairs

include Z in
theoremₛ select_key (hk : M.mem k L) (cyl : Tube_d M P n a U) (nj : M.MemberSubset n j) :
    ∃ Y, Selected_d M P L j Y ∧ ∀ i x, ent i x Y ↔ i = k ∧ M.mem x U := by
  obtainₛ Q,un := ⟪L ∪ P⟫
  obtainₛ Y,graph,read := ⟪i,x ∈ Q | i = k ∧ x ∈ U⟫ using pairs
  have rule i x : ent i x Y ↔ i = k ∧ M.mem x U := by
    refine (read i x).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨rfl,hx⟩
    exact ⟨(un _).mpr (.inl hk),(un _).mpr (.inr ((cyl _).mp hx).1),rfl,hx⟩
  refine ⟨Y,?_,rule⟩
  intro i _ x hx y hy xy
  rw [rule,rule,cyl,cyl]
  exact and_congr_right fun _ =>
    ⟨fun h => ⟨hy,link h.2 (trim nj xy)⟩,fun h => ⟨hx,link h.2 (trim nj (flip xy))⟩⟩

include hw in
theoremₛ run_bits (hj : M.mem j w) (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s)
    (gap : ∀ i, M.mem i D ↔ M.mem i m ∧ ¬ M.mem i j) : card d D := by
  have wo := hw.isOrdinal kp
  have sub i (hi : M.mem i d) := (wo.mem hs).transitive d ds i hi
  have inw i (hi : M.mem i d) := wo.transitive s hs i (sub i hi)
  obtainₛ g,fg,read := ⟪i ∈ d ↦ t ∈ D | Formula.satisfies_isOrdinalAddition_iff(t,j,i)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨t,e,_⟩ := ZF.ordinalAddition_existsUnique zf pairs j (wo.mem (inw i hi))
    exact ⟨t,e⟩
  case unique =>
    intro i hi a b ia ib
    obtain_dep ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique zf pairs j (wo.mem (inw i hi))
    exact (un a ia).trans (un b ib).symm
  case bound =>
    intro i t hi it
    exact (gap t).mpr ⟨(ZF.ordinalAddition_mem_iff zf pairs (wo.mem hs) add).mpr
      (.inr ⟨i,sub i hi,it⟩),Prefix.outside Z hw hj (inw i hi) it⟩
  refine ⟨g,fg,?_⟩
  intro i l t it lt
  obtain ⟨hi,ia⟩ := (read i t).mp it
  obtain ⟨hl,la⟩ := (read l t).mp lt
  exact ZF.ordinalAddition_right_injective zf pairs (wo.mem hj) (wo.mem (inw i hi))
    (wo.mem (inw l hl)) ia la

include hw py in
theoremₛ decided_gap (cu : Clopen_d M w P U) (du : Decided_d M P U j)
    (hj : M.mem j w) (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s) (jm : M.mem j m) :
    ∃ I J, TwoParts_d M U I J ∧ Clopen_d M w P I ∧ Clopen_d M w P J ∧ Tiny_d pairs w d J ∧
      ∀ x, M.mem x I ↔ M.mem x U ∧ ∃ i, M.mem i m ∧ M.mem i x ∧ ¬ M.mem i j := by
  have hm := ZF.ordinalAddition_mem_omega zf pairs hw hj hs add
  have le := ((hw.isOrdinal kp).mem hm).transitive.memberSubset jm
  obtainₛ D,gap := ⟪i ∈ m | i ∉ j⟫
  obtainₛ J,omitJ := ⟪x ∈ U | ∀ i ∈ D, i ∉ x⟫
  have dec : Decided_d M P J m := by
    intro x h y hy xy
    obtain ⟨xu,xD⟩ := (omitJ x).mp h
    exact (omitJ y).mpr ⟨du _ xu _ hy (trim le xy),
      fun i hi iy => xD i hi ((xy i ((gap i).mp hi).1).mpr iy)⟩
  have small := determined_tiny Z hw py hm (fun i h => ((gap i).mp h).1)
    (run_bits Z hw hj hs ds add gap) dec (by
      intro x y hx hy _ i hi
      exact iff_of_false (((omitJ x).mp hx).2 i hi) (((omitJ y).mp hy).2 i hi))
  have cj : Clopen_d M w P J := ⟨fun x h => cu.1 x ((omitJ x).mp h).1,m,hm,dec⟩
  obtainₛ I,rest := ⟪x ∈ U | x ∉ J⟫
  refine ⟨I,J,⟨?_,fun x h => ((rest x).mp h).2⟩,clopen_diff Z hw cu cj rest,
    cj,small,?_⟩
  · intro x
    rw [rest x]
    exact ⟨fun h => (Classical.em (M.mem x J)).symm.imp_left (fun h' => ⟨h,h'⟩),
      fun h => h.elim And.left (fun hj => ((omitJ _).mp hj).1)⟩
  intro x
  rw [rest x,omitJ x]
  apply and_congr_right
  intro hx
  constructor
  · intro h
    exact Classical.byContradiction fun no => h ⟨hx,fun i hi ix =>
      no ⟨i,((gap i).mp hi).1,ix,((gap i).mp hi).2⟩⟩
  rintro ⟨i,hi,ix,ij⟩ miss
  exact miss.2 i ((gap i).mpr ⟨hi,ij⟩) ix

include hw py in
theoremₛ source_gap (hn : M.mem n w) (cyl : Tube_d M P n a U) (nj : M.MemberSubset n j)
    (hj : M.mem j w) (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s) (jm : M.mem j m) :
    ∃ I J, TwoParts_d M U I J ∧ Clopen_d M w P I ∧ Clopen_d M w P J ∧ Tiny_d pairs w d J ∧
      ∀ x, M.mem x I ↔ M.mem x U ∧ ∃ i, M.mem i m ∧ M.mem i x ∧ ¬ M.mem i j :=
  decided_gap Z hw py (clopen_tube hn cyl)
    (fun x hx y hy eq => (cyl y).mpr ⟨hy,link ((cyl x).mp hx).2 (trim nj eq)⟩)
    hj hs ds add jm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
