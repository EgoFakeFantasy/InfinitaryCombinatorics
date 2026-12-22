import Formalizations.UniversalNull.TailHits
import Formalizations.UniversalNull.ChargeSupremum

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
open Prefix RandomInput Forest Insertion
open BooleanZF
variable {Φ Ψ Γ : M.Domain}
    (alg : Cba_d pairs D V z)
    (part : PositivePart_d M D V z I J)
    (none : ¬ ∃ u, M.mem u I ∧ TailHits_d pairs w P D V Φ Ψ I L O o e Γ q u)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TailFailure_d / tailFailure_m (w P D V Φ Ψ I L O o e Γ q d) in M using Λ :=
  ⟪∃ n ∈ w, ∀ r ∈ I, entry_sat_l(r,d,V) → ∀ m ∈ w, n ⊆ m → ∀ Q σ γ q' y U v,
    Formula.satisfies_isFunctionFromTo_iff(Q,L,P) →
    Prefix.sends_sat_l(w,P,L,Q,m,σ) → entry_sat_l(σ,γ,Γ) → entry_sat_l(q,q',γ) →
    entry_sat_l(q',y,Φ) → entry_sat_l(r,y,V) →
    Prefix.event_sat_l(P,L,O,o,e,m,Q,U) → entry_sat_l(U,v,Ψ) → ¬ entry_sat_l(r,v,V)⟫

local_alias "failAt" => TailFailure_d pairs w P D V Φ Ψ I L O o e Γ q

include none in
theoremₛ failure_below (hu : M.mem u I) :
    ∃ d, M.mem d I ∧ ent d u V ∧ failAt d := by
  apply Classical.byContradiction
  intro no
  apply none
  refine ⟨u,hu,?_⟩
  intro n hn d hd du
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨d,hd,du,n,hn,?_⟩
  intro r hr rd m hm nm Q σ γ p y U v fq send sg qp py' ry ev uv rv
  exact miss ⟨r,hr,rd,m,hm,nm,Q,σ,γ,p,y,U,v,fq,send,sg,qp,py',ry,ev,uv,rv⟩

include hw alg part in
theoremₛ failure_union (co : ∀ p y, ent p y Φ → M.mem y D)
    (ce : ∀ U v, ent U v Ψ → M.mem v D) (hx : M.mem X D) (hy : M.mem Y D) (fx : failAt X) (fy : failAt Y) :
    ∃ T, M.mem T D ∧ ent X T V ∧ ent Y T V ∧ failAt T := by
  obtainₛ A,cut := ⟪a ∈ D | a = X ∨ a = Y⟫
  have sub : M.MemberSubset A D := fun _ h => ((cut _).mp h).1
  obtain_dep ⟨T,sup⟩ := alg.sup A sub
  obtain_dep ⟨i,hi,fi⟩ := fx
  obtain_dep ⟨j,hj,fj⟩ := fy
  obtain_dep ⟨n,hn,in',jn⟩ := join_nat Z hw hi hj
  refine ⟨T,sup.1,sup.2.1 X ((cut _).mpr ⟨hx,.inl rfl⟩),
    sup.2.1 Y ((cut _).mpr ⟨hy,.inr rfl⟩),n,hn,?_⟩
  intro r hr rt m hm nm Q σ γ p y U v fq send sg qp py' ry ev uv rv
  obtain ⟨hr',nz⟩ := (part.1 _).mp hr
  obtain_dep ⟨d,hd,nd,dr,a,ha,da⟩ := sup_refinement Z alg sub sup hr' nz rt
  have di := (part.1 d).mpr ⟨hd,nd⟩
  have dy := alg.order.trans _ _ _ hd hr' (co _ _ py') dr ry
  have dv := alg.order.trans _ _ _ hd hr' (ce _ _ uv) dr rv
  rcases ((cut _).mp ha).2 with rfl|rfl
  · exact fi d di da m hm (fun x h => nm x (in' x h)) Q σ γ p y U v fq send sg qp py' dy ev uv dv
  exact fj d di da m hm (fun x h => nm x (jn x h)) Q σ γ p y U v fq send sg qp py' dy ev uv dv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
