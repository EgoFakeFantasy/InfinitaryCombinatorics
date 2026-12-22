import Formalizations.UniversalNull.CheckedTape
import Formalizations.UniversalNull.TapeSeparation
import Formalizations.UniversalNull.KeyRefinement

/-! Separation in a new random section passes to an old center when
the common prefix includes the finitely many relevant input bits. -/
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
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
include Z Z' inj all

theoremₛ old_separated {y' : N₀.Domain}
    (bound : ∀ c, M.mem c E → ∀ i, M.mem i m → ∀ j, Bit_d M J c i w j → M.mem j r)
    (sep : SeparatedTapes_d N₀ (ι w) (ι E) (ι J) (ι m) y')
    (ag : Agree_d N₀ (ι r) y' (ι u)) :
    SeparatedTapes_d M w E J m u := by
  intro c hc d hd col
  apply sep (ι c) ((mem).mpr hc) (ι d) ((mem).mpr hd)
  intro i' hi' k' l' ik' il'
  obtain_dep ⟨i,hi,rfl⟩ := (all m i').mp hi'
  obtain_dep ⟨a,j,k,ak,ac,ji,rfl⟩ := pull_bit Z Z' ι inj all ik'
  obtain_dep ⟨b,h,l,bl,bd,hi₀,rfl⟩ := pull_bit Z Z' ι inj all il'
  have ac₀ := inj ac
  have bd₀ := inj bd
  have ji₀ := inj ji
  have hi₁ := inj hi₀
  subst a b j h
  rw [ag (ι k) ((mem).mpr (bound c hc i hi k ak)),
    ag (ι l) ((mem).mpr (bound d hd i hi l bl)),mem,mem,inj.eq_iff]
  exact col i hi k l ak bl

theoremₛ checked_finite (fe : Finite_d pairs w E) :
    Finite_d (pairing Z') (ι w) (ι E) := by
  obtain_dep ⟨d,hd,g,fg⟩ := fe
  exact ⟨ι d,(mem).mpr hd,ι g,image_injection_l ι inj all fg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
