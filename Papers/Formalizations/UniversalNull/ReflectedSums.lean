import Formalizations.UniversalNull.CutExpectation
import Formalizations.UniversalNull.CheckedSums

/-! Reflect a single finite expectation estimate through a check map. The charge on the other side may be new. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w))
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all
local_alias "mv" => move Z Z' ι inj all hw nat
include Z Z' inj all

omit Z' inj all in
theoremₛ total_congr_digits
    (pf : Profile_d pairs w n.val f) (pg : Profile_d pairs w n.val g)
    (eq : ∀ i, ∀ hi : M.mem i n.val, term Z pf n hi = term Z pg n hi) :
    total Z pf n (fun _ h => h) n.small = total Z pg n (fun _ h => h) n.small := by
  apply le_antisymm
  · simpa only [mul_zero,add_zero] using total_transfer Z pf pg n 0 (fun _ h => h) n.small
      (fun i hi => by rw [eq i hi,add_zero])
  simpa only [mul_zero,add_zero] using total_transfer Z pg pf n 0 (fun _ h => h) n.small
    (fun i hi => by rw [eq i hi,add_zero])

include hw nat in
theoremₛ reflect_estimate (k : Mesh Z hw) (pg : Profile_d pairs w n.val g)
    (cuts : DigitCuts_d pairs w A E o X x n.val V)
    {a' r' : N₀.Domain}
    (cost : Charge_d tar (ι w) (ι A) (ι E) (ι o) a')
    (est : Expected_d tar (ι w) (ι A) (ι E) (ι o) a' (ι X) (ι x) r')
    (nk : Entry_d N₀ (ι n.val) (ι k.val) r')
    (same : ∀ i, ∀ hi : M.mem i n.val, ∀ v, ent i v V →
      ∃ s, Entry_d N₀ (ι v) s a' ∧ Entry_d N₀ (ι n.val) (ι (term Z pg n hi).val) s) :
    Near (k * n) (total Z pg n (fun _ h => h) n.small) (n+(n+(n+n))) := by
  have checked := checked_digit_cuts Z Z' ι inj all cuts
  obtain_dep ⟨f,pf,co⟩ := cut_profile Z' nat ((mv) n) checked cost
  have bound := expected_estimate Z' nat ((mv) n) checked pf co est
  have pg' := checked_profile Z hw Z' ι inj all nat pg
  have eq : ∀ i, ∀ hi : N₀.mem i ((mv) n).val,
      term Z' pf ((mv) n) hi = term Z' pg' ((mv) n) hi := by
    intro i hi
    obtain_dep ⟨j,hj,rfl⟩ := (all n.val _).mp hi
    obtain_dep ⟨v,_,iv⟩ := cuts.1.2.2 _ hj
    obtain_dep ⟨s,vs,ns⟩ := same _ hj _ iv
    have is' := (co _ _).mpr ⟨ι v,(edge _ _ _).mp iv,vs⟩
    have jf : s = atVoter Z' pf hi := (pf _ hi).choose_spec.2.2 _ is'
    have jg : ι (atVoter Z pg hj) = atVoter Z' pg' hi := (pg' _ hi).choose_spec.2.2 _ ((edge _ _ _).mp (voter_entry Z pg hj))
    have nd := (edge _ _ _).mp (digit_entry (voter_real Z pg hj) n)
    exact (moved_digit Z Z' ι inj all hw nat n (term Z pg n hj)
      (voter_real Z' pf hi) (jf ▸ ns)).trans
      (moved_digit Z Z' ι inj all hw nat n (term Z pg n hj)
        (voter_real Z' pg' hi) (jg ▸ nd)).symm
  rw [moved_digit Z Z' ι inj all hw nat n k est.1 nk,
    total_congr_digits Z' nat ((mv) n) pf pg' eq] at bound
  unfold Near
  rw [← move_le Z Z' ι inj all hw nat (k*n),
    ← move_le Z Z' ι inj all hw nat (total Z pg n (fun _ h => h) n.small)]
  simp only [move_mul,move_add,checked_total Z hw n Z' ι inj all nat pg]
  exact bound

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
