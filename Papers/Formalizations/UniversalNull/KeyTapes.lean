import Formalizations.UniversalNull.SampleChannels
import Formalizations.UniversalNull.TapeIndex

/-! Read a tape of the finite product as a bit injection. A one-coordinate remainder uses that very tape, so no permutation of its bits is assumed to be the identity. -/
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
open Prefix Forest Insertion
local_alias "injN" => fun f => M.IsSetInjectionFromTo pairs f w w
variable (idx : TapeIndex_d M w E J)
    (add : ∀ k, M.mem k E ↔ M.mem k K ∨ k = i)
    (fresh : ¬ M.mem i K) (hc : M.mem c K)
    (last : Channel_d pairs w J w i l)
    (split : BitSplit_d pairs w h l)

variable (M : Structure.{u}) in
set_predicate KeyTapes_d / keyTapes_m (w E J) in M :=
  ⟪Prefix.tapeIndex_sat_l(w,E,J) ∧
    ∀ i ∈ E, (∀ c ∈ E, Formula.satisfies_extensionalEq_iff_eq(c,i)) →
      ∀ n ∈ w, Prefix.bit_sat_l(J,i,n,w,n)⟫

include idx in
theoremₛ tape_channel (hi : M.mem i E) : ∃ h, Channel_d pairs w J w i h := by
  obtainₛ h,fh,read := ⟪n ∈ w ↦ k ∈ w | Prefix.bit_sat_l(J,i,n,w,k)⟫ using pairs
  case total =>
    intro n hn
    obtain_dep ⟨k,_,nk⟩ := idx.1 _ hi _ hn
    exact ⟨k,nk⟩
  case unique => exact fun _ _ _ _ => idx.2.1 _ _ _ _
  case bound =>
    intro n k hn nk
    obtain_dep ⟨a,ha,na⟩ := idx.1 _ hi _ hn
    exact idx.2.1 _ _ _ _ na nk ▸ ha
  refine ⟨h,⟨fh,?_⟩,read⟩
  exact fun n m k nk mk => (idx.2.2.1 _ _ _ _ _ ((read _ _).mp nk).2
    ((read _ _).mp mk).2).2

include idx add fresh hc last in
theoremₛ remaining_channel :
    ∃ h, BitSplit_d pairs w h l ∧
      ((∀ a, M.mem a K → a = c) → Channel_d pairs w J w c h) := by
  obtain_dep ⟨f,old⟩ := tape_channel Z idx ((add _).mpr (.inl hc))
  have dis n m t (nt : ent n t f) (mt : ent m t l) : False :=
    fresh ((idx.2.2.1 _ _ _ _ _ ((old.2 _ _).mp nt).2 ((last.2 _ _).mp mt).2).1 ▸ hc)
  by_cases one : ∀ a, M.mem a K → a = c
  · refine ⟨f,⟨old.1,last.1,dis,?_⟩,fun _ => old⟩
    intro k hk
    obtain_dep ⟨a,ha,n,hn,b⟩ := idx.2.2.2 k hk
    rcases (add _).mp ha with h|rfl
    · exact .inl ⟨n,(old.2 _ _).mpr ⟨hn,one _ h ▸ b⟩⟩
    exact .inr ⟨n,(last.2 _ _).mpr ⟨hn,b⟩⟩
  obtain_dep ⟨h,s⟩ := complement_bits Z last.1 old.1 (fun _ _ _ x y => dis _ _ _ y x)
  exact ⟨h,⟨s.2.1,s.1,fun n m k x y => s.2.2.1 m n k y x,fun _ hk => (s.2.2.2 _ hk).symm⟩,
    fun u => (one u).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
