import Formalizations.UniversalNull.BitCost

/-! Reading selected bits, with an internal modulus on each finite set of output positions. -/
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

section
variable (M : Structure.{u})
set_predicate BitRead_d / bitRead_m (w f x y) in M :=
  ⟪y ⊆ w ∧ ∀ i j, entry_sat_l(i,j,f) → (j ∈ x ↔ i ∈ y)⟫

set_predicate BitPull_d / bitPull_m (w P f X Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ P ∧ ∃ y ∈ X, BitRead_d(w,f,x,y)⟫

set_predicate BitRange_d / bitRange_m (f n D) in M :=
  ⟪∀ j, j ∈ D ↔ ∃ i ∈ n, entry_sat_l(i,j,f)⟫
end

include Z in
theoremₛ bit_pull (w P f X : M.Domain) : ∃ Y, BitPull_d M w P f X Y := by
  obtainₛ Y,cut := ⟪x ∈ P | ∃ y ∈ X, bitRead_sat_l(w,f,x,y)⟫
  exact ⟨Y,cut⟩

variable (ff : fn f w w)
include ff

theoremₛ bit_read (x : M.Domain) : ∃ y, BitRead_d M w f x y := by
  obtainₛ y,cut := ⟪i ∈ w | ∃ j, entry_sat_l(i,j,f) ∧ j ∈ x⟫
  refine ⟨y,fun i hi => ((cut i).mp hi).1,?_⟩
  intro i j ij
  refine ⟨fun h => (cut i).mpr ⟨ff.input_mem_of_pairMember ij,j,ij,h⟩,?_⟩
  intro iy
  obtain_dep ⟨_,k,ik,hk⟩ := (cut i).mp iy
  exact (ff.1.2 i k j ik ij) ▸ hk

theoremₛ bit_unique (a : BitRead_d M w f x y) (b : BitRead_d M w f x z) : y = z := by
  apply Z.1.eq_of_same_members
  intro i
  by_cases hi : M.mem i w
  · obtain_dep ⟨j,_,ij⟩ := ff.2.2 i hi
    exact (a.2 i j ij).symm.trans (b.2 i j ij)
  exact iff_of_false (fun h => hi (a.1 i h)) (fun h => hi (b.1 i h))

theoremₛ bit_hit (pre : BitPull_d M w P f X Y) (hx : M.mem x P)
    (read : BitRead_d M w f x y) : M.mem x Y ↔ M.mem y X := by
  refine ⟨?_,fun h => (pre x).mpr ⟨hx,y,h,read⟩⟩
  intro h
  obtain_dep ⟨_,z,hz,b⟩ := (pre x).mp h
  exact bit_unique Z ff b read ▸ hz

theoremₛ bit_range (n : M.Domain) : ∃ D, BitRange_d M f n D := by
  obtainₛ D,cut := ⟪j ∈ w | ∃ i ∈ n, entry_sat_l(i,j,f)⟫
  exact ⟨D,fun j => (cut j).trans ⟨And.right,fun h =>
    ⟨h.elim (fun _ a => ff.output_mem_of_pairMember a.2),h⟩⟩⟩

theoremₛ bit_range_sub (rng : BitRange_d M f n D) : M.MemberSubset D w :=
  fun j h => ((rng j).mp h).elim fun _ a => ff.output_mem_of_pairMember a.2

include hw in
theoremₛ bit_range_fin (nw : M.MemberSubset n w) (small : fin n) (rng : BitRange_d M f n D) :
    fin D := by
  obtainₛ h,map,read := ⟪i ∈ n ↦ j ∈ D | entry_sat_l(i,j,f)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,_,ij⟩ := ff.2.2 i (nw i hi)
    exact ⟨j,ij⟩
  case unique => exact fun i _ => ff.1.2 i
  case bound => exact fun i j hi ij => (rng j).mpr ⟨i,hi,ij⟩
  refine ZF.finite_image_l pairs zf hw small map ?_
  intro j hj
  obtain_dep ⟨i,hi,ij⟩ := (rng j).mp hj
  exact ⟨i,hi,(read i j).mpr ⟨hi,ij⟩⟩

theoremₛ bit_agree (nw : M.MemberSubset n w) (rng : BitRange_d M f n D)
    (a : BitRead_d M w f x y) (b : BitRead_d M w f u v)
    (same : Agree_d M D x u) : Agree_d M n y v := by
  intro i hi
  obtain_dep ⟨j,_,ij⟩ := ff.2.2 i (nw i hi)
  exact (a.2 i j ij).symm.trans ((same j ((rng j).mpr ⟨i,hi,ij⟩)).trans (b.2 i j ij))

include py in
theoremₛ bit_decides (nw : M.MemberSubset n w) (rng : BitRange_d M f n D)
    (pre : BitPull_d M w P f X Y) (dec : Decided_d M P X n) : Decided_d M P Y D := by
  intro x hx u hu same
  obtain_dep ⟨_,y,hy,a⟩ := (pre x).mp hx
  obtain_dep ⟨v,b⟩ := bit_read Z ff u
  exact (pre u).mpr ⟨hu,v,dec y hy v ((py v).mpr b.1) (bit_agree Z ff nw rng a b same),b⟩

include hw py in
theoremₛ bit_clopen (pre : BitPull_d M w P f X Y) (cx : Clopen_d M w P X) :
    Clopen_d M w P Y := by
  obtain_dep ⟨n,hn,dec⟩ := cx.2
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  obtain_dep ⟨D,rng⟩ := bit_range Z ff n
  obtain_dep ⟨m,hm,dm⟩ := ZF.finite_nat_bound_l pairs zf hw
    (bit_range_fin Z hw ff nw ⟨n,hn,refl Z n⟩ rng) (bit_range_sub Z ff rng)
  exact ⟨fun _ h => ((pre _).mp h).1,m,hm,fun x hx u hu same =>
    bit_decides Z py ff nw rng pre dec x hx u hu (fun i e => same i (dm i e))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
