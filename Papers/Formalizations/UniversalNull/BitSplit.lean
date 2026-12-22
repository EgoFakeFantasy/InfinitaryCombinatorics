import Formalizations.UniversalNull.BitCounts
import Formalizations.UniversalNull.PrefixOpen

/-! Concatenate a finite horizontal prefix and the whole vertical input by selecting positions in the packed real. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate BitSplit_d / bitSplit_m (w f g) in M using I₀ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(f,w,w) ∧
    Formula.satisfies_isInjectionFromTo_iff(g,w,w) ∧
    (∀ i j k, entry_sat_l(i,k,f) → ¬ entry_sat_l(j,k,g)) ∧
    (∀ k ∈ w, (∃ i, entry_sat_l(i,k,f)) ∨ (∃ j, entry_sat_l(j,k,g)))⟫

variable (split : BitSplit_d pairs w f g)
include split

theoremₛ merge_bits (xw : M.MemberSubset x w) (yw : M.MemberSubset y w) :
    ∃ z, M.MemberSubset z w ∧ BitRead_d M w f z x ∧ BitRead_d M w g z y := by
  obtainₛ z,cut := ⟪k ∈ w | (∃ i ∈ x, entry_sat_l(i,k,f)) ∨ (∃ j ∈ y, entry_sat_l(j,k,g))⟫
  obtain ⟨ff,gg,apart,_⟩ := split
  refine ⟨z,fun k h => ((cut k).mp h).1,⟨xw,?_⟩,yw,?_⟩
  · intro i k ik
    refine ⟨?_,fun h => (cut k).mpr ⟨ff.1.output_mem_of_pairMember ik,.inl ⟨i,h,ik⟩⟩⟩
    intro h
    rcases ((cut k).mp h).2 with ⟨j,hj,jk⟩ | ⟨j,_,jk⟩
    · exact ff.2 j i k jk ik ▸ hj
    exact (apart i j k ik jk).elim
  intro j k jk
  refine ⟨?_,fun h => (cut k).mpr ⟨gg.1.output_mem_of_pairMember jk,.inr ⟨j,h,jk⟩⟩⟩
  intro h
  rcases ((cut k).mp h).2 with ⟨i,_,ik⟩ | ⟨i,hi,ik⟩
  · exact (apart i j k ik jk).elim
  exact gg.2 i j k ik jk ▸ hi

theoremₛ merge_unique (a : M.MemberSubset z w) (b : M.MemberSubset t w)
    (ax : BitRead_d M w f z x) (ay : BitRead_d M w g z y)
    (bx : BitRead_d M w f t x) (by' : BitRead_d M w g t y) : z = t := by
  apply Z.1.eq_of_same_members
  intro k
  by_cases hk : M.mem k w
  · rcases split.2.2.2 k hk with ⟨i,ik⟩ | ⟨j,jk⟩
    · exact (ax.2 i k ik).trans (bx.2 i k ik).symm
    exact (ay.2 j k jk).trans (by'.2 j k jk).symm
  exact iff_of_false (fun e => hk (a k e)) (fun e => hk (b k e))

include hw in
theoremₛ select_prefix (hn : M.mem n w) :
    ∃ h, M.IsSetInjectionFromTo pairs h w w ∧
      ∀ z x y t, BitRead_d M w f z x → BitRead_d M w g z y → BitRead_d M w h z t →
        Prefix.Attach_d pairs w n x y t := by
  obtain ⟨ff,gg,apart,_⟩ := split
  have wo := hw.isOrdinal kp
  obtainₛ h,map,read := ⟪i ∈ w ↦ j ∈ w | (i ∈ n ∧ entry_sat_l(i,j,f)) ∨
    ∃ k ∈ w, Formula.satisfies_isOrdinalAddition_iff(i,n,k) ∧ entry_sat_l(k,j,g)⟫ using pairs
  case total =>
    intro i hi
    by_cases h : M.mem i n
    · obtain_dep ⟨j,_,ij⟩ := ff.1.2.2 i hi
      exact ⟨j,.inl ⟨h,ij⟩⟩
    obtain_dep ⟨k,hk,sum⟩ := Prefix.offset Z hw hn hi h
    obtain_dep ⟨j,_,kj⟩ := gg.1.2.2 k hk
    exact ⟨j,.inr ⟨k,hk,sum,kj⟩⟩
  case unique =>
    intro i _ j l a b
    rcases a with ⟨hin,ij⟩ | ⟨k,hk,sum,kj⟩ <;>
      rcases b with ⟨hin',il⟩ | ⟨r,hr,add,rl⟩
    · exact ff.1.1.2 i j l ij il
    · exact (Prefix.outside Z hw hn hr add hin).elim
    · exact (Prefix.outside Z hw hn hk sum hin').elim
    have eq := ZF.ordinalAddition_right_injective zf pairs (wo.mem hn) (wo.mem hk) (wo.mem hr) sum add
    exact gg.1.1.2 k j l kj (eq.symm ▸ rl)
  case bound =>
    intro i j _ a
    rcases a with ⟨_,ij⟩ | ⟨_,_,_,kj⟩
    · exact ff.1.output_mem_of_pairMember ij
    exact gg.1.output_mem_of_pairMember kj
  refine ⟨h,⟨map,?_⟩,?_⟩
  · intro i l j ij lj
    rcases ((read i j).mp ij).2 with ⟨_,a⟩ | ⟨k,hk,sum,a⟩ <;>
      rcases ((read l j).mp lj).2 with ⟨_,b⟩ | ⟨r,_,add,b⟩
    · exact ff.2 i l j a b
    · exact (apart i r j a b).elim
    · exact (apart l k j b a).elim
    have eq := gg.2 k r j a b
    obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hk)
    exact (uniq i sum).trans (uniq l (eq.symm ▸ add)).symm
  intro z x y t ax ay at'
  constructor
  · intro i hi
    have iw := wo.transitive n hn i hi
    obtain_dep ⟨j,_,ij⟩ := ff.1.2.2 i iw
    exact (ax.2 i j ij).symm.trans (at'.2 i j ((read i j).mpr ⟨iw,.inl ⟨hi,ij⟩⟩))
  intro k hk i sum
  obtain_dep ⟨j,_,kj⟩ := gg.1.2.2 k hk
  have iw := ZF.ordinalAddition_mem_omega zf pairs hw hn hk sum
  exact (at'.2 i j ((read i j).mpr ⟨iw,.inr ⟨k,hk,sum,kj⟩⟩)).symm.trans (ay.2 k j kj)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
