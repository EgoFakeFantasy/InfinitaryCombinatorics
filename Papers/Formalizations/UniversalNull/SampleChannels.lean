import Formalizations.UniversalNull.BitReserve
import Formalizations.UniversalNull.PrefixBits

/-! The payload of each prefix test is a full track. Key bits supply an infinite reserve, even with two rows. -/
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
open Forest Insertion
local_alias "injN" => fun f => M.IsSetInjectionFromTo pairs f w w
local_alias "apart" => fun f g => ∀ i j k, Entry_d M i k f → ¬ Entry_d M j k g
variable (split : BitSplit_d pairs w h l)
variable {δ ε : M.Domain} (grid : Prefix.Bits_d M w C J o e)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Channel_d / channel_m (w J e c h) in M using Λ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(h,w,w) ∧
    ∀ i j, entry_sat_l(i,j,h) ↔ i ∈ w ∧ Prefix.bit_sat_l(J,c,i,e,j)⟫

include grid in
theoremₛ sample_channel (hc : M.mem c C) (ha : M.mem a w) :
    ∃ h, Channel_d pairs w J a c h := by
  obtain_dep ⟨_,_,_,total,uniq,dis⟩ := grid
  obtainₛ h,fh,read := ⟪i ∈ w ↦ j ∈ w | Prefix.bit_sat_l(J,c,i,a,j)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,_,b⟩ := total _ hc _ hi _ ha
    exact ⟨j,b⟩
  case unique => exact fun _ _ _ _ => uniq _ _ _ _ _
  case bound =>
    intro i j hi b
    obtain_dep ⟨k,hk,b'⟩ := total _ hc _ hi _ ha
    exact uniq _ _ _ _ _ b' b ▸ hk
  refine ⟨h,⟨fh,?_⟩,read⟩
  intro i j k ik jk
  exact (dis _ _ _ _ _ _ _ ((read i k).mp ik).2 ((read j k).mp jk).2).2.1

theoremₛ channel_unique (one : Channel_d pairs w J a c h) (two : Channel_d pairs w J a c l) :
    h = l :=
  one.1.1.1.1.eq_of_pairMember_iff Z.1 two.1.1.1.1 fun _ _ =>
    (one.2 _ _).trans (two.2 _ _).symm

include grid in
theoremₛ channel_complement (hc : M.mem c C) (one : Channel_d pairs w J e c h) :
    ∃ l, BitSplit_d pairs w h l := by
  obtain_dep ⟨r,spare⟩ := sample_channel Z grid hc grid.1
  apply complement_bits Z one.1 spare.1
  intro i j k ik jk
  exact grid.2.2.1 (grid.2.2.2.2.2 _ _ _ _ _ _ _
    ((spare.2 _ _).mp jk).2 ((one.2 _ _).mp ik).2).2.2

include grid split in
theoremₛ channel_remainder (hc : M.mem c C) (different : c ≠ d)
    (one : Channel_d pairs w J e c h) (two : Channel_d pairs w J e d m) :
    ∃ K a, BitSplit_d pairs w K a ∧ Composite_d M K l m := by
  obtain_dep ⟨r,spare⟩ := sample_channel Z grid hc grid.1
  have dis := grid.2.2.2.2.2
  refine reserve_bits Z split two.1 spare.1 ?_ ?_ ?_
  · intro i j k ik jk
    exact different (dis _ _ _ _ _ _ _ ((one.2 _ _).mp ik).2 ((two.2 _ _).mp jk).2).1
  · intro i j k ik jk
    exact grid.2.2.1 (dis _ _ _ _ _ _ _ ((spare.2 _ _).mp jk).2 ((one.2 _ _).mp ik).2).2.2
  intro i j k ik jk
  exact grid.2.2.1 (dis _ _ _ _ _ _ _ ((spare.2 _ _).mp jk).2 ((two.2 _ _).mp ik).2).2.2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
