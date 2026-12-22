import Formalizations.UniversalNull.TapeReduction

/-! Normalized bit partitions exist for every nonempty set of keys. Every new key can be split off, including when precisely one other key remains. -/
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

include Z hw in
theoremₛ key_tapes (sub : M.MemberSubset E w) (hi : M.mem i E) :
    ∃ J, KeyTapes_d M w E J := by
  obtain_dep ⟨J,idx⟩ := tape_index Z hw (CantorMass.inc Z sub) hi
  by_cases one : ∀ c, M.mem c E → c = i
  · obtain_dep ⟨h,chan⟩ := tape_channel Z idx hi
    obtain_dep ⟨T,read⟩ := restrict_tracks Z J chan.1.1
    have fix n (hn : M.mem n w) : Bit_d M T i n w n := by
      obtain_dep ⟨t,_,nt⟩ := chan.1.1.2.2 _ hn
      exact (read _ _ _).mpr ⟨t,((chan.2 _ _).mp nt).2,nt⟩
    have spec a n k (nk : Bit_d M T a n w k) : a = i ∧ n = k := by
      obtain_dep ⟨t,nt,kt⟩ := (read _ _ _).mp nk
      exact idx.2.2.1 _ _ _ _ _ nt ((chan.2 _ _).mp kt).2
    exact ⟨T,⟨fun c hc n hn => ⟨n,hn,(one c hc).symm ▸ fix n hn⟩,
      fun _ _ _ _ b d => (spec _ _ _ b).2.symm.trans (spec _ _ _ d).2,
      fun _ _ _ _ _ b d => ⟨(spec _ _ _ b).1.trans (spec _ _ _ d).1.symm,
        (spec _ _ _ b).2.trans (spec _ _ _ d).2.symm⟩,
      fun n hn => ⟨i,hi,n,hn,fix n hn⟩⟩,fun c hc _ n hn => (one c hc).symm ▸ fix n hn⟩
  exact ⟨J,idx,fun c _ all => (one (fun k hk => (all _ hk).trans (all _ hi).symm)).elim⟩

theoremₛ key_split (keys : KeyTapes_d M w E J) (add : ∀ k, M.mem k E ↔ M.mem k K ∨ k = i)
    (fresh : ¬ M.mem i K) (hc : M.mem c K) :
    ∃ h l T, BitSplit_d pairs w h l ∧ Channel_d pairs w J w i l ∧
      KeyTapes_d M w K T ∧ ∀ a, M.mem a K → ∀ f, Channel_d pairs w J w a f →
        ∃ g, Channel_d pairs w T w a g ∧ Composite_d M g h f := by
  obtain_dep ⟨l,last⟩ := tape_channel Z keys.1 ((add _).mpr (.inr rfl))
  obtain_dep ⟨h,split,one⟩ := remaining_channel Z keys.1 add fresh hc last
  obtain_dep ⟨T,tapes,rule⟩ := reduce_tapes Z keys.1 add fresh hc last split one
  exact ⟨h,l,T,split,last,tapes,rule⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
