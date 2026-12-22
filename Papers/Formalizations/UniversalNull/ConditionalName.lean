import Formalizations.UniversalNull.PriceExtension

/-! A strictly positive conditional state is presented on representatives.
A condition supporting x lies in every base event whose image covers x.
The maximum principle supplies a single name, even if different extensions
use completely different witnesses. -/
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

section
variable (M : Structure.{u})
set_predicate Supports_d / supports_m (A R B L x p) in M :=
  ⟪∀ Y ∈ B, ∀ y ∈ A, entry_sat_l(Y,y,L) → entry_sat_l(x,y,R) → p ∈ Y⟫

set_predicate Supported_d / supported_m (D A R o B L) in M :=
  ⟪∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,o) →
      ∃ p ∈ D, Supports_d(A,R,B,L,x,p)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Conditional_d / conditional_m (t Γ L o R A B w) bound in M using K₀ :=
  ⟪payLaw_sat_l(w,A,R,o,L,Γ,t) ∧ ∀ x ∈ A, ∀ r, payoff_sat_l(w,t,x,r) →
      (∃ p ∈ Γ, supports_sat_l(A,R,B,L,x,p)) → nonzeroValue_sat_l(r)⟫

def conditionals : UnarySchema 7 := {
  code := closedₛ[conditional_m_freeClosed] conditional_m }

variable (M : Structure.{u}) in
set_predicate ForcesConditional_d / forcesConditional_m (D V b w B A R o L) in M :=
  ⟪∃ g l u r a h k, gname_sat_l(D,b,g) ∧ check_sat_l(b,L,l) ∧ check_sat_l(b,o,u) ∧
    check_sat_l(b,R,r) ∧ check_sat_l(b,A,a) ∧ check_sat_l(b,B,h) ∧ check_sat_l(b,w,k) ∧
    force_all_anchor_sat_l[⟨.existsE conditionals.code.erase,conditionals.code.closed⟩]
      (rowₛ[g,l,u,r,a,h,k],D,V,D)⟫

variable (ord : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "Ext" => extension_l M zf D V D
local_alias "ipair" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

include ord hb top in
theoremₛ conditional_name (forced : ForcesConditional_d M D V b w B A R o L) :
    ∃ t, Name_d M D t ∧ ∀ Ω, ∀ gen : Generic_d M D V D Ω,
      ∀ e : M.Domain → (Ext Ω).Domain, (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)) →
      ∀ v, Qval_d M D V D Ω t v → ∃ Γ,
      (∀ y, (Ext Ω).mem y Γ ↔ ∃ p, Ω p ∧ e p = y) ∧
      Conditional_d (ipair (preserves_zfc_l ord Z gen)) v Γ (e L) (e o) (e R) (e A) (e B) (e w) := by
  obtain_dep ⟨g,l,u,r,a,h,k,ng,cl,cu,cr,ca,ch,ck,force⟩ := forced
  let ρ : Env M 7 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons r (Surface.sp_cons a (Surface.sp_cons h (Surface.sp_cons k (Fin.elim0))))))),fun _ => D⟩
  have name {x s} (c : Check_d M b x s) := check_name_l M (check_range_l M zf) hb c
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases (name cl) (Fin.cases (name cu) (Fin.cases (name cr) (Fin.cases (name ca) (Fin.cases (name ch) (Fin.cases (name ck) (fun i => i.elim0)))))))
  obtain_dep ⟨t,nt,_,pick⟩ := maximum_l ord Z conditionals ρ names
  refine ⟨t,nt,?_⟩
  intro Ω gen e check v hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper p gp).1)
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  refine ⟨Γ,gname_value_l zf ord gen ng vg e check,?_⟩
  let η : Env (Ext Ω) 7 := ⟨Surface.sp_cons Γ (Surface.sp_cons (e L) (Surface.sp_cons (e o) (Surface.sp_cons (e R) (Surface.sp_cons (e A) (Surface.sp_cons (e B) (Surface.sp_cons (e w) (Fin.elim0))))))),fun _ => Γ⟩
  have orig : ∀ i, Qval_d M D V D Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vg (Fin.cases (check _ _ cl) (Fin.cases (check _ _ cu) (Fin.cases (check _ _ cr) (Fin.cases (check _ _ ca) (Fin.cases (check _ _ ch) (Fin.cases (check _ _ ck) (fun i => i.elim0)))))))
  have val : ∀ i, Qval_d M D V D Ω ((ρ.push t).bound i) ((η.push v).bound i) := Fin.cases hv orig
  have ok := (forcing_closed_truth_l zf ord gen conditionals.code.erase conditionals.code.closed
    (ρ.push t) (η.push v) val).mp ⟨b,gb,(pick b hb (gen.proper b gb).2).mp
      (force b hb (gen.proper b gb).2)⟩
  have ez := preserves_zfc_l ord Z gen
  have erase : conditionals.code.erase = conditional_m :=
    Definitional.ClosedFormula.erase_of_open conditional_m conditional_m_freeClosed
  rw [erase] at ok
  exact (conditional_sat_l (ipair ez) ez.1 (η.push v)).mp ok

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
