import Formalizations.UniversalNull.TicketAcross
import Formalizations.UniversalNull.TraceMarks
import Formalizations.UniversalNull.ThroughFibre
import Formalizations.UniversalNull.HighMarks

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (en : ∀ d, M.mem d D → ∀ p, M.mem p d → M.mem p B)
    (apart : ∀ d e, M.mem d D → M.mem e D → ∀ p, M.mem p d → M.mem p e → d = e)
    (self : ∀ d, M.mem d D → ent d d S)
    (trans : ∀ f e d, M.mem f D → M.mem e D → M.mem d D → ent f e S → ent e d S → ent f d S)
variable (named : NamedPoints_d M D N) (law : ∀ p q, ent p q R ↔ PointsBelow_d M D S V N p q)
    (he : M.mem e D) (hd : M.mem d D) (ed : ent e d S)
variable (sys : Fibres M B R B D S) (hf : M.mem f D) (fe : ent f e S)
variable {Θ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate BirthCut_d / birthCut_m (w T t e R A J X Φ) in M using I₀ :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(Φ,e,A) ∧
    (∀ p q P Q, entry_sat_l(p,P,Φ) → entry_sat_l(q,Q,Φ) →
      (entry_sat_l(p,q,R) ↔ entry_sat_l(P,Q,J))) ∧
    (∀ x ∈ t, ∃ y ∈ X, readAcross_sat_l(e,R,J,Φ,x,y)) ∧
    (∃ K, total_sat_l(w,A,J,K) ∧ fast_sat_l(w,A,A,X,J,K)) ∧
    ∀ H, ∃ U, paid_sat_l(w,T,A,J,U) ∧ ∀ α, ∃ K,
      earns_sat_l(w,T,X,A,J,H,U,α,K) ∧ fast_sat_l(w,A,A,X,J,K)⟫

set_predicate NullCuts_d / nullCuts_m (w T c D R S h) in M using I₀ :=
  ⟪∀ t ∈ D, ∀ α ∈ c, ∃ e ∈ D, entry_sat_l(e,t,S) ∧
    ∃ A J X Φ, BirthCut_d(w,T,t,e,R,A,J,X,Φ) ∧
      ∀ f ∈ D, entry_sat_l(f,e,S) →
        ∃ u ∈ D, entry_sat_l(f,u,S) ∧ entry_sat_l(u,t,S) ∧
          (∀ v ∈ D, entry_sat_l(f,v,S) → ∀ r ∈ α, entry_sat_l(v,r,h) → entry_sat_l(u,v,S)) ∧
          ∀ C K, pulled_sat_l(Φ,C,K) → fast_sat_l(w,A,A,X,J,K) → fast_sat_l(w,f,e,u,R,C)⟫
end

variable (cuts : NullCuts_d pairs w T c D R S h)
    (height : fn h D c)

include sys apart law named cuts in
theoremₛ cuts_give_high : ArbitraryHigh_d M w c D R S h := by
  intro t ht α ha
  obtain_dep ⟨e,he,et,A,J,X,Φ,⟨iso,le,_,⟨K,tot,fast⟩,_⟩,later⟩ := cuts t ht α ha
  obtain_dep ⟨C,pull⟩ := pull_answers Z iso.1.1 K
  refine ⟨e,C,he,et,pulled_total Z iso le pull tot,?_⟩
  intro f hf fe
  obtain_dep ⟨u,hu,fu,_,low,carry⟩ := later f hf fe
  obtain_dep ⟨Y,sub,old,back⟩ := fibre_image Z apart named law hu sys hf fu
  refine ⟨Y,⟨sub,?_⟩,lower_fast Z back (carry C K pull fast)⟩
  intro v hv fv r hr vr
  exact lower_compose (through_fibre apart named law hu hv (low v hv fv r hr vr) sys hf fu) old

include sys apart law named cuts height in
theoremₛ cuts_give_trace (reg : M.IsRegularCardinal pairs c) (kc : M.mem k c) (a : M.Domain) :
    TraceMarks_d pairs w a k T D R S := by
  intro K sub small d hd H t ht td
  obtain_dep ⟨α,ha,above⟩ := common_height Z reg kc height sub small
  obtain_dep ⟨e,he,et,A,J,X,Φ,⟨iso,le,read,_,offer⟩,later⟩ := cuts t ht α ha
  have view x (hx : M.mem x d) : ∃ y, M.mem y X ∧
      ∀ p P, M.mem p e → ent p P Φ → (ent p x R ↔ ent P y J) := by
    obtain_dep ⟨q,hq,same⟩ := through_fibre apart named law ht hd td sys he et _ hx
    obtain_dep ⟨y,hy,link⟩ := read _ hq
    exact ⟨y,hy,fun p P hp px => (same _ hp).trans (link _ _ hp px)⟩
  obtain_dep ⟨W,paid,gain⟩ := pulled_cut Z view iso le H offer
  refine ⟨e,he,et,W,paid,?_⟩
  intro v hv f hf fe fv
  obtain_dep ⟨u,hu,fu,ut,low,carry⟩ := later f hf fe
  obtain_dep ⟨r,_,vr⟩ := height.2.2 v (sub _ hv)
  refine ⟨u,hu,fu,sys.trans _ _ _ hu ht hd ut td,low _ (sub _ hv) fv r (above _ hv _ vr) vr,?_⟩
  intro β _
  obtain_dep ⟨C,L,earn,pull,fast⟩ := gain β
  exact ⟨C,earn,carry C L pull fast⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
