import Formalizations.UniversalNull.ClassTrials
import Formalizations.UniversalNull.MeshBands

/-! Matching on one tested event transports its exact count and its
denominator, hence every mesh reading and every strict lower rate. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

theoremₛ copy_slice (c : CopiesTrial_d pairs E f F P D T) (xe : M.mem x E) (xx : ent x X f)
    (sy : Slice_d M F x D Y) (sw : Slice_d M P X T W) : M.Equinumerous pairs Y W := by
  obtain ⟨h,bj,sim⟩ := c
  have readSlice j k (jk : ent j k h) : M.mem j Y ↔ M.mem k W := by
    rw [sy j,sw k,and_iff_right (bj.1.1.input_mem_of_pairMember jk),
      and_iff_right (bj.1.1.output_mem_of_pairMember jk)]
    exact sim _ _ jk x xe X xx
  obtainₛ g,gg,read := ⟪j ∈ Y ↦ k ∈ W | entry_sat_l(j,k,h)⟫ using pairs
  case total =>
    intro j jy
    obtain ⟨k,_,jk⟩ := bj.1.1.2.2 j (slice_sub sy j jy)
    exact ⟨k,jk⟩
  case unique => exact fun j _ a b ja jb => bj.1.1.1.2 _ _ _ ja jb
  refine ⟨g,⟨gg,fun i j k ik jk =>
    bj.1.2 _ _ _ ((read _ _).mp ik).2 ((read _ _).mp jk).2⟩,?_⟩
  intro k kw
  obtain ⟨j,_,jk⟩ := bj.2 _ (slice_sub sw _ kw)
  have jy := (readSlice _ _ jk).mpr kw
  exact ⟨j,jy,(read _ _).mpr ⟨jy,jk⟩⟩

variable (hw : M.IsOmega w)

theoremₛ size_of_bijection (fd : fin D) (ft : fin T) (eq : M.Equinumerous pairs D T) :
    size Z hw fd = size Z hw ft :=
  (size_eq ft ((size_spec (Z := Z) (hw := hw) fd).2.trans zf pairs eq)).symm

theoremₛ copy_counts (fd : fin D) (ft : fin T) (c : CopiesTrial_d pairs E f F P D T)
    (xe : M.mem x E) (xx : ent x X f) :
    size Z hw fd = size Z hw ft ∧ votes Z hw F x fd = votes Z hw P X ft := by
  obtain ⟨Y,sy⟩ := slice_exists Z F x D
  obtain ⟨W,sw⟩ := slice_exists Z P X T
  rw [votes_eq Z hw fd sy,votes_eq Z hw ft sw]
  refine ⟨?_,size_of_bijection Z hw _ _ (copy_slice Z c xe xx sy sw)⟩
  obtain ⟨h,bj,_⟩ := c
  exact size_of_bijection Z hw fd ft ⟨h,bj⟩

include hw in
theoremₛ copy_rate (fd : fin D) (ft : fin T) (c : CopiesTrial_d pairs E f F P D T)
    (xe : M.mem x E) (xx : ent x X f) (hn : M.mem n w) (good : Enough_d pairs F n x D) :
    Enough_d pairs P n X T := by
  obtain ⟨e,g⟩ := copy_counts Z hw fd ft c xe xx
  apply (rate_iff Z (⟨n,hn⟩ : Mesh Z hw) ft).mpr
  rw [← e,← g]
  exact (rate_iff Z (⟨n,hn⟩ : Mesh Z hw) fd).mp good

include hw in
theoremₛ copy_cell (fd : fin D) (ft : fin T) (c : CopiesTrial_d pairs E f F P D T)
    (xe : M.mem x E) (xx : ent x X f) (hn : M.mem n w) (good : CountCell_d pairs F x n k D) :
    CountCell_d pairs P X n k T := by
  obtain ⟨Y,sy,cell⟩ := good
  obtain ⟨W,sw⟩ := slice_exists Z P X T
  obtain ⟨e,g⟩ := copy_counts Z hw fd ft c xe xx
  rw [votes_eq Z hw fd sy,votes_eq Z hw ft sw] at g
  let m : Mesh Z hw := ⟨n,hn⟩
  have cmp l (bound : M.mem l n ∨ l = n) :
      AtLeast_d pairs n l D Y ↔ AtLeast_d pairs n l T W := by
    let i : Mesh Z hw := ⟨l,bound.elim ((hw.isOrdinal kp).transitive _ hn l) (fun a => a.symm ▸ hn)⟩
    refine (at_least m i fd (slice_fin Z fd sy)).trans (Iff.trans ?_
      (at_least m i ft (slice_fin Z ft sw)).symm)
    rw [e,g]
  exact ⟨W,sw,cell.1,(cmp k cell.1).mp cell.2.1,
    fun l hl h => cell.2.2 l hl ((cmp l hl).mpr h)⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
