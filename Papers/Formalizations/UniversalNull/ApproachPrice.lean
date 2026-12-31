import Formalizations.UniversalNull.HighestDigit
import Formalizations.UniversalNull.DirectedPrices

/-! Old directed continuity yields a one-digit approximation, also at nonstandard precisions. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
open Samples.Mesh Samples.Pricing Forest Insertion
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w)) {f' g' s' t' : N₀.Domain}
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all

variable (pf : Charge_d tar (ι w) (ι B) (ι S) (ι z) f')
    (cf : ContinuousPrices Z Z' ι w B S f')
    {r' n' k' : N₀.Domain}

include inj all nat pf cf in
theoremₛ approach_price (sub : M.MemberSubset I B) (dir : Rising_d M I S)
    (sup : supB I x) (inh : ∃ y, M.mem y I)
    (xr : Entry_d N₀ (ι x) r' f') (nk : Entry_d N₀ n' k' r') :
    ∃ y, M.mem y I ∧ ∃ s l, Entry_d N₀ (ι y) s f' ∧ Entry_d N₀ n' l s ∧
      ∀ i, N₀.mem i k' → N₀.mem i l ∨ i = l := by
  have ib : N₀.MemberSubset (ι I) (ι B) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := (all _ _).mp ha
    exact (im).mpr (sub _ hy)
  obtain ⟨y,hy⟩ := inh
  obtain_dep ⟨t,ht,upper,atMax⟩ := highest_digit Z' nat pf ib ⟨ι y,(im).mpr hy⟩
  have le := cf I sub dir x sup r' t xr ht (fun v hv => upper _ ((im).mpr hv))
  obtain ⟨l,_,nl⟩ := ht.1.2.2 _ ((pf.2.1 _ _ xr).1.1.input_mem_of_pairMember nk)
  obtain ⟨a,ha,s,as',ls⟩ := atMax _ _ nl
  obtain ⟨d,hd,rfl⟩ := (all _ _).mp ha
  exact ⟨d,hd,s,l,as',ls,le _ _ _ nk nl⟩

include inj all pf cf nat in
theoremₛ approach_full (sub : M.MemberSubset I B) (dir : Rising_d M I S)
    (sup : supB I x) (inh : ∃ y, M.mem y I) (full : ∀ a, M.mem a B → ent a x S)
    (n : Mesh Z' nat) :
    ∃ y, M.mem y I ∧ ∃ s, Entry_d N₀ (ι y) s f' ∧
      ∃ hs : UnitReal_d tar (ι w) s, n ≤ digit hs n + 1 := by
  obtain_dep ⟨r,_,xr⟩ := pf.1.choose_spec.2.2.2 _ ((im).mpr sup.1)
  have hr := (pf.2.1 _ _ xr).1
  have tr := (pf.2.1 _ _ xr).2.2 (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := (all _ _).mp hv
    exact (edge _ _ _).mp (full a ha)) _ _ (digit_entry hr n)
  obtain_dep ⟨y,hy,s,l,ys,nl,le⟩ := approach_price Z Z' ι inj all nat pf cf sub dir sup inh xr
    (digit_entry hr n)
  have hs := (pf.2.1 _ _ ys).1
  refine ⟨y,hy,s,ys,hs,inc Z' ?_⟩
  intro i hi
  apply (Mesh.succ _ _).mpr
  rw [digit_at (n := n) hs nl]
  rcases le _ (tr.symm ▸ hi) with hi | eq
  · exact .inl hi
  exact .inr (eq ▸ fun _ => Iff.rfl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
