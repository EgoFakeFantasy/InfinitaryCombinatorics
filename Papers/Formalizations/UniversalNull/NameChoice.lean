import Formalizations.UniversalNull.MarkVote
import Formalizations.UniversalNull.SamplerName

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
variable (ord : Cond_order_d M e J e) (hb : M.mem b e)
local_alias "At" => extension_l M zf e J e
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

include ord in
theoremₛ choose_value {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    (names : ∀ i, Name_d M e (ρ.bound i)) :
    ∃ f, Name_d M e f ∧ ∀ Γ, Generic_d M e J e Γ → ∀ η : Env (At Γ) n,
        (∀ i, Qval_d M e J e Γ (ρ.bound i) (η.bound i)) →
        ∀ F, Qval_d M e J e Γ f F → (∃ Y, Formula.satisfies (η.push Y) φ.code.erase) →
          Formula.satisfies (η.push F) φ.code.erase := by
  obtain_dep ⟨f,nf,_,pick⟩ := maximum_l ord Z φ ρ names
  refine ⟨f,nf,?_⟩
  intro Γ gen η vals F vf ex
  obtain_dep ⟨p,gp,hp⟩ := (forcing_closed_truth_l zf ord gen (.existsE φ.code.erase)
    φ.code.closed ρ η vals).mpr ((Formula.satisfies_exists_iff _ _).mpr ex)
  have val : ∀ i, Qval_d M e J e Γ ((ρ.push f).bound i) ((η.push F).bound i) := Fin.cases vf vals
  exact (forcing_closed_truth_l zf ord gen φ.code.erase φ.code.closed
    (ρ.push f) (η.push F) val).mp ⟨p,gp,(pick p (gen.proper _ gp).1 (gen.proper _ gp).2).mp hp⟩

def voteChoice : UnarySchema 7 := {
  code := closedₛ[markGraph_m_freeClosed] markGraph_m }

def GoodVotes (M : Structure.{u}) (N : Structure.{u}) (I₀ : kpair_convention_l.Interpretation N)
    (ι : M.Domain → N.Domain) (w P μ H δ s : M.Domain) (Γ : M.Domain → Prop) (Y : N.Domain) : Prop :=
  (∃ Q, N.IsPowerSetOf Q (ι w) ∧ N.IsSetFunctionFromTo I₀ Y Q Q) ∧ Uniform_d N (ι w) Y ∧
    Separates_d N (ι w) Y ∧ ChartVotes M N ι w P μ H δ s Γ Y

def VotingName (e J w P μ H δ s h : M.Domain) (ord : Cond_order_d M e J e) : Prop :=
  Name_d M e h ∧ ∀ Γ, ∀ g : Generic_d M e J e Γ, ∀ p, Γ p →
    ∀ ι : M.Domain → (At Γ).Domain, (∀ x t, Check_d M p x t → Qval_d M e J e Γ t (ι x)) →
      ∀ Y, Qval_d M e J e Γ h Y →
      GoodVotes M (At Γ) (ip (preserves_zfc_l ord Z g)) ι w P μ H δ s Γ Y

include Z ord in
theoremₛ VotingName.localChart (v : VotingName Z e J w P μ H δ s h ord) :
    LocalChart Z e J w h ord := by
  refine ⟨v.1,?_⟩
  intro Γ g p gp ι chk Y vy
  obtain_dep ⟨⟨Q,pq,fy⟩,uni,sep,_⟩ := v.2 Γ g p gp ι chk Y vy
  exact ⟨Q,pq,fy,uni,sep⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
