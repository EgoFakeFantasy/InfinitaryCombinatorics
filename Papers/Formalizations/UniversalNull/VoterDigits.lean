import Formalizations.UniversalNull.PayoffLaw
import Formalizations.UniversalNull.MeshReflection

/-! Every voter reads an entire unit real. Use different generics for
different finite tests, always with the same membership truth graph. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U) (hx : M.mem x A)
variable (real : Realizations Z D V w A R o L T)

include onto ord reg st in
theoremₛ two_hits (a : M.mem X U) (b : M.mem Y U) :
    ∃ Ω, Generic_d M D V D Ω ∧ (∃ p, Ω p ∧ M.mem p X) ∧ (∃ p, Ω p ∧ M.mem p Y) := by
  obtain ⟨W,wu,wx,wy⟩ := st.1.2.2.2 _ a _ b
  obtain ⟨p,hp,pw⟩ := state_point Z reg st wu
  obtain ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (Insertion.proper Z hp)
  exact ⟨Ω,gen,⟨p,gp,((reg.2.2 _ _).mp wx).2.2 p pw⟩,
    ⟨p,gp,((reg.2.2 _ _).mp wy).2.2 p pw⟩⟩

include onto ord reg tab real hx in
theoremₛ digit_cover (hn : M.mem n w) (p : M.Domain) (hp : M.mem p D) :
    ∃ k Y q, (M.mem k n ∨ k = n) ∧ Mark_d M T x n k Y ∧
      Below_d M D V D q p ∧ M.mem q Y := by
  obtain ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (Insertion.proper Z hp)
  obtain ⟨ez,e,Γ,t,inj,full,_,law,read⟩ := real Ω gen
  obtain ⟨r,pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  obtain ⟨v,hv,nv⟩ := pay.1.1.2.2 _ ((image_member_l e inj full).mpr hn)
  obtain ⟨k,hk,rfl⟩ := (full w v).mp hv
  obtain ⟨_,_,_,_,_,a,_⟩ := pay.1.2 _ _ _ _ nv nv
  obtain ⟨Y,yb,m,_⟩ := tab x hx n hn k hk
  obtain ⟨s,gs,sy⟩ := (read x hx _ pay n hn k hk _ m).mpr nv
  obtain ⟨q,gq,qp,qs⟩ := gen.directed p s gp gs
  have hq := gen.proper q gq
  exact ⟨k,Y,q,a.1.imp (image_member_l e inj full).mp (fun h => inj h),m,⟨hq.1,hq.2,qp⟩,
    ((reg.1 Y).mp yb).2.1 _ _ (gen.proper _ gs).1 ⟨hq.1,hq.2,qs⟩ sy⟩

include onto ord reg st hx real in
theoremₛ digit_unique (hn : M.mem n w) (hk : M.mem k w) (hl : M.mem l w)
    (xu : M.mem X U) (yu : M.mem Y U) (a : Mark_d M T x n k X) (b : Mark_d M T x n l Y) :
    k = l := by
  obtain ⟨Ω,gen,h₀,h₁⟩ := two_hits Z enum onto ord reg st xu yu
  obtain ⟨_,e,_,_,inj,full,_,law,read⟩ := real Ω gen
  obtain ⟨r,pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  exact inj (pay.1.1.1.2 _ _ _ ((read _ hx _ pay _ hn _ hk _ a).mp h₀)
    ((read _ hx _ pay _ hn _ hl _ b).mp h₁))

include onto ord hw reg alg tab st hx real in
theoremₛ voter_digits : ∃ r, Reading_d pairs w T U x r := by
  obtainₛ r,fr,edge := ⟪n ∈ w ↦ k ∈ w | k ∈ w ∧ ∃ Y ∈ U, mark_sat_l(T,x,n,k,Y)⟫ using pairs
  case total =>
    intro n hn
    obtain ⟨k,kn,yes⟩ := decide_digit Z hw reg alg tab st hx hn
      (digit_cover Z enum onto ord reg tab hx real hn)
    exact ⟨k,kn.elim ((hw.isOrdinal kp).transitive _ hn k) (fun e => e.symm ▸ hn),yes⟩
  case unique =>
    rintro n hn k l ⟨hk,X,xu,a⟩ ⟨hl,Y,yu,b⟩
    exact digit_unique Z enum onto ord reg st hx real hn hk hl xu yu a b
  refine ⟨r,real_of_bounds Z hw fr ?_ ?_,?_⟩
  · intro n k nk
    obtain ⟨l,ln,Y,yu,b⟩ := decide_digit Z hw reg alg tab st hx n.mem
      (digit_cover Z enum onto ord reg tab hx real n.mem)
    obtain ⟨_,_,X,xu,a⟩ := (edge _ _).mp nk
    have lw := ln.elim ((hw.isOrdinal kp).transitive _ n.mem l) (fun e => e.symm ▸ n.mem)
    have e := digit_unique Z enum onto ord reg st hx real n.mem k.mem lw xu yu a b
    exact (bound_index n k).mp (e.symm ▸ ln)
  · intro n k m l nk ml
    obtain ⟨_,_,X,xu,a⟩ := (edge _ _).mp nk
    obtain ⟨_,_,Y,yu,b⟩ := (edge _ _).mp ml
    obtain ⟨Ω,gen,h₀,h₁⟩ := two_hits Z enum onto ord reg st xu yu
    obtain ⟨ez,e,_,_,inj,full,_,law,read⟩ := real Ω gen
    obtain ⟨r',pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
    have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
    exact reflect_cross Z ez e inj full hw nat n k m l pay.1
      ((read _ hx _ pay _ n.mem _ k.mem _ a).mp h₀)
      ((read _ hx _ pay _ m.mem _ l.mem _ b).mp h₁)
  intro n hn k hk
  exact (edge n k).trans ⟨fun h => h.2.2,fun h => ⟨hn,hk,h⟩⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
