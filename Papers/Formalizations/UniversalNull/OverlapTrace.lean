import Formalizations.UniversalNull.ClopenOverlap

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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
  (nat : N₀.IsOmega (ι w)) {P' A' B' X' Y' U' V' K' W' : N₀.Domain}
  (py' : N₀.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "member" => image_member_l ι inj all

include Z hw py Z' inj all nat in
theoremₛ overlap_trace (hk : M.mem k w) (ca : Clopen_d M w P A)
    (ta : ∀ x, M.mem x P → (N₀.mem (ι x) A' ↔ M.mem x A))
    (tb : ∀ x, M.mem x P → (N₀.mem (ι x) B' ↔ M.mem x B)) :
    OverlapGap_d tar (ι w) P' (ι k) A' B' ↔ OverlapGap_d pairs w P k A B := by
  obtainₛ H,cut := ⟪x ∈ A | x ∈ B⟫
  have sub : M.MemberSubset H P := fun x h => ca.1 x ((cut x).mp h).1
  have tiny {T} (read : ∀ x, N₀.mem x T ↔ N₀.mem x A' ∧ N₀.mem x B')
      {i} (hi : M.mem i w) :=
    check_tiny Z Z' ι inj all hw nat py sub
      (fun x hx => (read _).trans ((and_congr (ta x hx) (tb x hx)).trans (cut x).symm)) hi
  have tr := (hw.isOrdinal kp).transitive
  constructor
  · rintro ⟨i',j',T,ij,jk,read,large⟩
    obtain_dep ⟨j,jk',rfl⟩ := (all _ _).mp jk
    obtain_dep ⟨i,ij',rfl⟩ := (all _ _).mp ij
    exact ⟨i,j,H,ij',jk',cut,mt (tiny read (tr j (tr k hk j jk') i ij')).mpr large⟩
  rintro ⟨i,j,D,ij,jk,read,large⟩
  have eq := Z.1.eq_of_same_members D H (fun x => (read x).trans (cut x).symm)
  subst D
  obtainₛ T,read' := ⟪x ∈ A' | x ∈ B'⟫
  exact ⟨ι i,ι j,T,(member).mpr ij,(member).mpr jk,read',
    mt (tiny read' (tr j (tr k hk j jk) i ij)).mp large⟩

include Z hw py Z' inj all nat py' in
theoremₛ core_close_clopen (book : ClosedBook_d M w P K)
    (c : Cores_d N₀ (ι w) P' (ι K) (ι X) X') (hk : M.mem k w)
    (cl : CloseClopen_d pairs w P k X A) :
    ∃ A', CloseClopen_d tar (ι w) P' (ι k) X' A' ∧
      ∀ x, M.mem x P → (N₀.mem (ι x) A' ↔ M.mem x A) := by
  obtain_dep ⟨ca,U,eu,out⟩ := cl
  obtain_dep ⟨O,A',eo,ca',off,tr⟩ := core_approx Z Z' ι inj all hw py nat py' book c hk eu ca out
  exact ⟨A',⟨ca',O,eo,off⟩,tr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
