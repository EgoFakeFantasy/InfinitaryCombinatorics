import Formalizations.UniversalNull.TableStates

/-! Section 6. Read both quotients of one amalgam, using the orbit of the reverse state and the averages of all forward table states. -/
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
open Forest Insertion Samples
open Support Samples.Pricing
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (op : Cond_order_d M P W P)
    (src : ReadingBase_d pairs w P W A R z C S c f J U I)
    (dst : ReadingBase_d pairs w P W B L o D V b g G H K)

include hw onto op src dst in
theoremₛ table_charge_cover (states : TableStates_d pairs w D V b A R z C I K N) :
    ∃ H', ChargeCover_d pairs w D V b A R z C W f g H' := by
  let ρ := (((((((((Definable.nilEnv w).push K).push I).push z).push R).push A).push b).push V).push D).push w
  let φ : BinarySchema 9 := {code := closedₛ[lowerState_m_freeClosed] lowerState_m}
  have read Y t : φ.denote ρ Y t ↔ LowerState_d M t Y w D V b A R z I K :=
    readₛ lowerState_sat_l M Z.1 ((ρ.push Y).push t)
  obtain_dep ⟨O,F,ff,law⟩ := ZFC.collect_choice_l pairs Z φ ρ N (by
    intro Y hy
    obtain_dep ⟨sub,st⟩ := states.2.1 _ hy
    obtain_dep ⟨u,good⟩ := lower_state Z hw enum onto src dst sub st
    exact ⟨u,(read _ _).mpr good⟩)
  obtainₛ H',ran := ⟪ranₛ(F)⟫ via ff.1,ff.2.1
  have atY y t (yt : ent y t F) := (read _ _).mp (law _ _ yt)
  obtain_dep ⟨alg,part,left,hc,_,_,_,sec,_⟩ := src
  obtain_dep ⟨base,pos,right,hb,top,_,_,sct,_⟩ := dst
  have od := part_order Z base (fun _ h => h) pos
  refine ⟨H',?_,CantorMass.trans Z (family_size Z ff ran) states.1,?_,?_,?_⟩
  · obtain_dep ⟨Y,hy,_⟩ := states.2.2 _ hc
    obtain_dep ⟨u,_,yu⟩ := ff.2.2 _ hy
    exact ⟨u,(ran _).mpr ⟨Y,yu⟩⟩
  · intro u hu
    obtain_dep ⟨Y,yu⟩ := (ran _).mp hu
    exact (atY _ _ yu).1
  · intro u hu
    obtain_dep ⟨Y,yu⟩ := (ran _).mp hu
    obtain_dep ⟨nt,truth,_⟩ := atY _ _ yu
    exact state_upper Z hw od hb top left alg part sec right sct nt enum onto op truth
  intro x hx
  obtain_dep ⟨Y,hy,xy⟩ := states.2.2 _ hx
  obtain_dep ⟨u,_,yu⟩ := ff.2.2 _ hy
  exact ⟨u,(ran _).mpr ⟨Y,yu⟩,(atY _ _ yu).2.2 _ xy⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SamplerPrices_d / samplerPrices_m () bound in M using I₀ :=
  ⟪∀ w P W A R z C S c f J U I B L o D V b g G H K, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(P,W,P) → readingBase_sat_l(w,P,W,A,R,z,C,S,c,f,J,U,I) →
    readingBase_sat_l(w,P,W,B,L,o,D,V,b,g,G,H,K) →
    (∃ t, orbitState_sat_l(w,D,V,b,A,R,z,C,J,I,K,t)) →
    (∃ N, tableStates_sat_l(w,C,S,c,B,L,o,D,K,I,N)) →
    ∀ X T j h, grid_sat_l(C,S,D,V,f,g,X,T) →
      Insertion.projection_sat_l(X,T,C,S,j) →
      (∀ x p, entry_sat_l(x,p,j) ↔ x ∈ X ∧ ∃ q, kpair_sat_l(x,p,q)) →
      Insertion.projection_sat_l(X,T,D,V,h) →
      (∀ x q, entry_sat_l(x,q,h) ↔ x ∈ X ∧ ∃ p, kpair_sat_l(x,p,q)) →
      fa_sat_l(w,C,S,c,X,T,j) ∧ fa_sat_l(w,D,V,b,X,T,h)⟫

include onto in
theoremₛ sampler_prices : SamplerPrices_d pairs := by
  rintro w P W A R z C S c f J U I B L o D V b g G H K hw op src dst ⟨t,rev⟩ ⟨N,tables⟩
  exact both_charges Z enum onto _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw op
    (reading_fixed Z src) (reading_fixed Z dst)
    (orbit_state Z hw op src dst enum onto rev)
    (table_charge_cover Z hw enum onto op dst src tables)

def samplerPrices : Sentence := ⟨samplerPrices_m,samplerPrices_m_freeClosed⟩

theoremₛ derives_samplerPrices : Derives ZFC samplerPrices := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (samplerPrices_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (sampler_prices z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
