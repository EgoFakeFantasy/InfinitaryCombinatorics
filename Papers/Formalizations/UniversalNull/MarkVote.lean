import Formalizations.UniversalNull.SamplerName
import Formalizations.UniversalNull.MatrixCapture

/-! Specify the chart by its bits on old points. A single ground relation records which tagged stage conditions witness each forest label. -/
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
open Forest RandomInput
variable {Γ : M.Domain → Prop} {N₁ : Structure.{u}} (zn : N₁.Models ZFC)
    (ι : M.Domain → N₁.Domain) (inj : Function.Injective ι)
    (all : ∀ x y, N₁.mem y (ι x) ↔ ∃ r, M.mem r x ∧ ι r = y)
    {A' : N₁.Domain} (gs : ∀ y, N₁.mem y A' ↔ ∃ p, Γ p ∧ ι p = y)
local_alias "im" => image_member_l ι inj all
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) zn.1

section
variable (M : Structure.{u})
set_predicate AtLabel_d / atLabel_m (μ x p z) in M :=
  ⟪∃ r, kpair_sat_l(r,x,p) ∧ entry_sat_l(r,z,μ)⟫

set_predicate AtVote_d / atVote_m (μ A H δ s x n) in M :=
  ⟪∃ p ∈ s, rowBit_sat_l(H,δ,n,p) ∧ ∃ z ∈ A, AtLabel_d(μ,x,p,z)⟫

def Seen (μ x p : M.Domain) (Γ : M.Domain → Prop) : Prop :=
  ∃ z, Γ z ∧ AtLabel_d M μ x p z

def Vote (μ H δ s x n : M.Domain) (Γ : M.Domain → Prop) : Prop :=
  ∃ p, M.mem p s ∧ RowBit_d M H δ n p ∧ Seen M μ x p Γ
end

include Z zn inj all in
theoremₛ check_label : AtLabel_d N₁ (ι μ) (ι x) (ι p) (ι z) ↔ AtLabel_d M μ x p z := by
  obtain_dep ⟨r,rp⟩ := (pairs).total x p
  have key := image_kpair_l ι all rp
  exact ⟨fun ⟨_,h,e⟩ => ⟨r,rp,(edge r z μ).mpr (kpair_unique_l _ zn.1 h key ▸ e)⟩,
    fun ⟨_,h,e⟩ => ⟨ι r,key,(edge r z μ).mp (kpair_unique_l _ Z.1 h rp ▸ e)⟩⟩

include Z zn inj all gs in
theoremₛ check_vote :
    AtVote_d N₁ (ι μ) A' (ι H) (ι δ) (ι s) (ι x) (ι n) ↔ Vote M μ H δ s x n Γ := by
  obtain_dep ⟨r,rn⟩ := (pairs).total δ n
  have key := image_kpair_l ι all rn
  constructor
  · rintro ⟨y,hy,⟨_,h,e⟩,a,ha,see⟩
    obtain_dep ⟨p,hp,rfl⟩ := (all _ _).mp hy
    obtain_dep ⟨z,gz,rfl⟩ := (gs _).mp ha
    exact ⟨p,hp,⟨r,rn,(edge r p H).mpr (kpair_unique_l _ zn.1 h key ▸ e)⟩,
      z,gz,(check_label Z zn ι inj all).mp see⟩
  rintro ⟨p,hp,⟨_,h,e⟩,z,gz,see⟩
  exact ⟨ι p,(im).mpr hp,⟨ι r,key,(edge r p H).mp (kpair_unique_l _ Z.1 h rn ▸ e)⟩,
    ι z,(gs _).mpr ⟨z,gz,rfl⟩,(check_label Z zn ι inj all).mpr see⟩

def ChartVotes (M : Structure.{u}) (N : Structure.{u}) (ι : M.Domain → N.Domain)
    (w P μ H δ s : M.Domain) (Γ : M.Domain → Prop) (f : N.Domain) : Prop :=
  ∀ x, M.mem x P → ∀ y, Entry_d N (ι x) y f → ∀ n, M.mem n w →
    (N.mem (ι n) y ↔ Vote M μ H δ s x n Γ)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate MarkGraph_d / markGraph_m (f w P μ A H δ s) bound in M using I₀ :=
  ⟪(∃ Q, Formula.satisfies_isPowerSet_iff(Q,w) ∧ Formula.satisfies_isFunctionFromTo_iff(f,Q,Q)) ∧
    RandomInput.uniform_sat_l(w,f) ∧ RandomInput.separates_sat_l(w,f) ∧
    ∀ x ∈ P, ∀ y, entry_sat_l(x,y,f) → ∀ n ∈ w, (n ∈ y ↔ atVote_sat_l(μ,A,H,δ,s,x,n))⟫

include Z zn inj all gs in
theoremₛ chart_votes_iff {f' : N₁.Domain} :
    MarkGraph_d (pairing zn) f' (ι w) (ι P) (ι μ) A' (ι H) (ι δ) (ι s) ↔
    (∃ Q, N₁.IsPowerSetOf Q (ι w) ∧ N₁.IsSetFunctionFromTo (pairing zn) f' Q Q) ∧
      Uniform_d N₁ (ι w) f' ∧ Separates_d N₁ (ι w) f' ∧ ChartVotes M N₁ ι w P μ H δ s Γ f' := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩))
  · intro h x hx y xy n hn
    exact (h _ ((im).mpr hx) y xy _ ((im).mpr hn)).trans (check_vote Z zn ι inj all gs)
  intro h a ha y ay i hi
  obtain_dep ⟨x,hx,rfl⟩ := (all _ _).mp ha
  obtain_dep ⟨n,hn,rfl⟩ := (all _ _).mp hi
  exact (h x hx y ay n hn).trans (check_vote Z zn ι inj all gs).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
