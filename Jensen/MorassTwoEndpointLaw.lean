import MorassTwoEndpoint

/-! # Endpoint systems and the first high path in L

The table construction works in ZF at arbitrary ordinal heights.
In ZFC an ordinary simplified morass suffices to reach the first
nonconstant rank. In L the ordinary input is supplied by the
gap-one theorem.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate CapLiftLaw_d / morassTwoCapLiftLaw_m () in M :=
  ⟪∀ V H N, Formula.satisfies_isOrdinal_iff(H) → Formula.satisfies_isOrdinal_iff(N) →
    Diagram_d(V,H) → NarrowLevels_d(V,H,N) → ∃ D U, CapLift_d(D,N,U,V,H)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Endpoints_d / morassTwoEndpoints_m (κ θ V) in M using I :=
  ⟪(∃ D U L R E A p, EndpointDiagram_d(κ,θ,V,D,U,L,R,E,A,p)) ∧
    ∃ J G F T, EndpointSystem_d(κ,θ,V,J,G,F,T)⟫

set_predicate EndpointLaw_d / morassTwoEndpointLaw_m () in M using I :=
  ⟪∀ ω κ θ V, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Simplified_d(κ,θ,V) → Endpoints_d(κ,θ,V)⟫

set_predicate EndpointConstruction_d / morassTwoEndpointConstruction_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ V, Simplified_d(κ,θ,V) ∧ Endpoints_d(κ,θ,V)⟫

set_predicate ClosedRanks_d / morassTwoClosedRanks_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∀ β, Le_d(β,θ) → Reachable_d(κ,θ,β)⟫

end

def capLiftLaw : Sentence := ⟨morassTwoCapLiftLaw_m,morassTwoCapLiftLaw_m_freeClosed⟩

def endpointLaw : Sentence := ⟨morassTwoEndpointLaw_m,morassTwoEndpointLaw_m_freeClosed⟩

def endpointConstruction : Sentence :=
  ⟨morassTwoEndpointConstruction_m,morassTwoEndpointConstruction_m_freeClosed⟩

def closedRanks : Sentence := ⟨morassTwoClosedRanks_m,morassTwoClosedRanks_m_freeClosed⟩

theoremₛ capLiftLaw_models (Z : M.Models ZF) : M.SatisfiesSentence capLiftLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoCapLiftLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro V H N oh on' d n
  obtain ⟨_,_,_,_,r⟩ := cap_rows (Z := Z) ⟨oh,d⟩ on' n
  exact ⟨_,_,r.lifted⟩

theoremₛ capLiftLaw_derives : Derives ZF capLiftLaw :=
  of_models .extensionality fun _ => capLiftLaw_models

theoremₛ endpoints (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (g : Simplified_d (pairs Z) κ θ V) : Endpoints_d (pairs Z) κ θ V := by
  obtain ⟨_,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ht.1
  exact ⟨endpoint_diagram base ht g,_,endpoint_system base ht g s⟩

theoremₛ endpointLaw_models (h : M.Models ZFC) : M.SatisfiesSentence endpointLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoEndpointLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ V hw wk reg ht g
  exact endpoints (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩ ht g

theoremₛ endpointLaw_derives : Derives ZFC endpointLaw :=
  of_models (.zf .extensionality) fun _ => endpointLaw_models

theoremₛ endpointConstruction_iff (Z : M.Models ZF) :
    M.SatisfiesSentence endpointConstruction ↔ ∀ ω κ θ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      ∃ V, Simplified_d (pairs Z) κ θ V ∧ Endpoints_d (pairs Z) κ θ V := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoEndpointConstruction_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ closedRanks_iff (Z : M.Models ZF) :
    M.SatisfiesSentence closedRanks ↔ ∀ ω κ θ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      ∀ β, Le_d β θ → Reachable_d (pairs Z) κ θ β := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoClosedRanks_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ endpointConstruction_models (h : M.Models ZFL) :
    M.SatisfiesSentence endpointConstruction := by
  let Z := lZF h
  apply (endpointConstruction_iff Z).mpr
  intro ω κ θ hw wk reg ht
  have b : Base Z ω κ := ⟨js_zfc_l Z (h.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨_,g⟩ := reference_in_L h b ht
  exact ⟨_,g,endpoints b ht g⟩

theoremₛ endpointConstruction_derives : Derives ZFL endpointConstruction :=
  of_models (.zf .extensionality) fun _ => endpointConstruction_models

theoremₛ endpointConstruction_in_L_derives : Derives ZF (inL endpointConstruction) :=
  in_L _ fun _ => endpointConstruction_models

theoremₛ closedRanks_models (h : M.Models ZFL) : M.SatisfiesSentence closedRanks := by
  let Z := lZF h
  apply (closedRanks_iff Z).mpr
  intro ω κ θ hw wk reg ht β le
  obtain ⟨_,_,a,_⟩ := (endpointConstruction_iff Z).mp
    (endpointConstruction_models h) _ _ _ hw wk reg ht
  obtain ⟨_,_,_,_,_,_,_,s⟩ := a
  exact s.reachable le

theoremₛ closedRanks_derives : Derives ZFL closedRanks :=
  of_models (.zf .extensionality) fun _ => closedRanks_models

theoremₛ closedRanks_in_L_derives : Derives ZF (inL closedRanks) :=
  in_L _ fun _ => closedRanks_models

end InfinitaryCombinatorics.Jensen.MorassTwo
