import Formalizations.UniversalNull.ResponseDensity
import Formalizations.UniversalNull.Fixed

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
open Forest Insertion
open Support
variable (alg : BooleanZF.Cba_d pairs D V z)
local_alias "lte" => alg.order.trans
local_alias "reflD" => alg.order.refl
local_alias "nn" => fun x => M.mem x D ∧ x ≠ z
variable {Φ Ψ Λ : M.Domain}
open Insertion

variable (M : Structure.{u}) in
set_predicate Spread_d / spread_m (B R X G) in M :=
  ⟪∀ q ∈ B, ∃ x ∈ X, x ∈ B ∧ entry_sat_l(q,x,R) ∧
    ∀ r ∈ B, entry_sat_l(r,x,R) → ∃ g ∈ G, ∃ u ∈ B, entry_sat_l(q,u,g) ∧
      cmp_sat_l(B,R,B,r,u)⟫

include alg in
theoremₛ spread (act : Action_d pairs D V G U) (part : PositivePart_d M D V z B R)
    (lower : ∀ x, M.mem x U → x ≠ z → M.mem x X) : Spread_d M B R X G := by
  intro q hq
  obtain_dep ⟨qd,nq⟩ := (part.1 _).mp hq
  obtain_dep ⟨x,hx,⟨I,orb,sup⟩,least⟩ := orbit_projection Z alg act qd
  have qx := (least _ hx).mp ((reflD) _ sup.1)
  have nx := positive_above Z alg qd nq qx
  have xb := (part.1 x).mpr ⟨sup.1,nx⟩
  refine ⟨x,lower _ hx nx,xb,(part.2 _ _).mpr ⟨hq,xb,qx⟩,?_⟩
  intro r hr rx
  obtain_dep ⟨rd,nr⟩ := (part.1 _).mp hr
  have sub : M.MemberSubset I D := by
    intro y hy
    obtain_dep ⟨g,hg,qy⟩ := (orb y).mp hy
    exact (act.1 g hg).1.1.1.output_mem_of_pairMember qy
  obtain_dep ⟨u,ui,t,td,nt,tr,tu⟩ := below_sup Z alg sub sup rd nr (((part.2 _ _).mp rx).2.2)
  obtain_dep ⟨g,hg,qu⟩ := (orb u).mp ui
  have tb := (part.1 t).mpr ⟨td,nt⟩
  have ub := (part.1 u).mpr ⟨sub _ ui,positive_above Z alg td nt tu⟩
  exact ⟨g,hg,u,ub,qu,t,⟨tb,proper Z tb,(part.2 _ _).mpr ⟨tb,hr,tr⟩⟩,
    (part.2 _ _).mpr ⟨tb,ub,tu⟩⟩

include alg in
theoremₛ positive_action (act : Action_d pairs D V G U) (part : PositivePart_d M D V z B R)
    (hb : M.mem b B) (top : ∀ x, M.mem x B → ent x b R) (hg : M.mem g G) :
    ∃ k, Aut_d M B R B k ∧ ent b b k ∧
      ∀ p, M.mem p B → ∀ q, ent p q g → ent p q k := by
  obtain_dep ⟨bij,move⟩ := act.1 _ hg
  have aut := preserve_bottom Z alg bij move
  have inside p q (pq : ent p q g) : M.mem p B ↔ M.mem q B := by
    obtain_dep ⟨pd,qd⟩ := aut.domain _ _ pq
    rw [part.1 p,part.1 q,and_iff_right pd,and_iff_right qd]
    exact not_congr (aut.zero _ _ pq)
  obtainₛ k,fn,read := ⟪p ∈ B ↦ q ∈ B | entry_sat_l(p,q,g)⟫ using pairs
  case total => exact fun p hp => aut.total p ((part.1 _).mp hp).1
  case unique => exact fun p _ q r => aut.functional p q r
  have high x (hx : M.mem x B) := ((part.2 _ _).mp (top _ hx)).2.2
  obtain_dep ⟨u,bu⟩ := aut.total b ((part.1 _).mp hb).1
  obtain_dep ⟨v,vb⟩ := aut.onto b ((part.1 _).mp hb).1
  have eq := alg.order.antisymm u b (aut.domain _ _ bu).2 (aut.domain _ _ bu).1
    (high _ ((inside b u bu).mp hb)) ((move v b b u vb bu).mp (high _ ((inside v b vb).mpr hb)))
  refine ⟨k,aut_of_bij_l Z.1 (KP.exists_pair kp) ⟨⟨fn,?_⟩,?_⟩ ?_ ?_,
    (read b b).mpr ⟨hb,eq ▸ bu⟩,fun p hp q pq => (read p q).mpr ⟨hp,pq⟩⟩
  · exact fun p q r pr qr => aut.injective p q r ((read _ _).mp pr).2 ((read _ _).mp qr).2
  · intro p hp
    obtain_dep ⟨q,qp⟩ := aut.onto _ ((part.1 _).mp hp).1
    have hq := (inside q p qp).mpr hp
    exact ⟨q,hq,(read _ _).mpr ⟨hq,qp⟩⟩
  · intro p q r s pr qs
    obtain_dep ⟨hp,pr'⟩ := (read _ _).mp pr
    obtain_dep ⟨hq,qs'⟩ := (read _ _).mp qs
    rw [part.2 p q,part.2 r s,and_iff_right hp,and_iff_right hq,
      and_iff_right (fn.output_mem_of_pairMember pr),and_iff_right (fn.output_mem_of_pairMember qs)]
    exact move _ _ _ _ pr' qs'
  intro p q pq
  exact iff_of_false (proper Z (fn.input_mem_of_pairMember pq)) (proper Z (fn.output_mem_of_pairMember pq))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
