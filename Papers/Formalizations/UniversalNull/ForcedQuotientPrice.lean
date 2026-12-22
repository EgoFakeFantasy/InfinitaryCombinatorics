import Formalizations.UniversalNull.TraceConditional

/-! Pass from a forced probability on the actual quotient to a forced
conditional probability on the old algebra. Both assertions use exactly
the same check names and generic filter. -/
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

variable (M : Structure.{u}) in
set_predicate ForcesQuotient_d / forcesQuotient_m (D V b w B A R o L) in M :=
  ⟪∃ g l u r a h k, gname_sat_l(D,b,g) ∧ check_sat_l(b,L,l) ∧ check_sat_l(b,o,u) ∧
    check_sat_l(b,R,r) ∧ check_sat_l(b,A,a) ∧ check_sat_l(b,B,h) ∧ check_sat_l(b,w,k) ∧
    force_all_anchor_sat_l[⟨quotientPrice_m,quotientPrice_m_freeClosed⟩]
      (rowₛ[g,l,u,r,a,h,k],D,V,D)⟫

theoremₛ exists_conditional (η : Env M 7)
    (h : ∃ t, Conditional_d pairs t (η.bound 0) (η.bound 1) (η.bound 2)
      (η.bound 3) (η.bound 4) (η.bound 5) (η.bound 6)) :
    Formula.satisfies η (.existsE conditionals.code.erase) := by
  obtain ⟨t,law⟩ := h
  apply (Formula.satisfies_exists_iff _ _).mpr
  have erase : conditionals.code.erase = conditional_m :=
    Definitional.ClosedFormula.erase_of_open conditional_m conditional_m_freeClosed
  rw [erase]
  exact ⟨t,(conditional_sat_l pairs Z.1 (η.push t)).mpr law⟩

variable (ord : Cond_order_d M D V D) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y Y' y, ent Y y L → ent Y' y L → Y = Y')

include ord reg alg big emb mono in
theoremₛ force_conditional (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (forced : ForcesQuotient_d M D V b w B A R o L) :
    ForcesConditional_d M D V b w B A R o L := by
  obtain_dep ⟨g,l,u,r,a,h,k,ng,cl,cu,cr,ca,ch,ck,force⟩ := forced
  refine ⟨g,l,u,r,a,h,k,ng,cl,cu,cr,ca,ch,ck,?_⟩
  let ρ : Env M 7 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons r (Surface.sp_cons a (Surface.sp_cons h (Surface.sp_cons k (Fin.elim0))))))),fun _ => D⟩
  have name {x s} (c : Check_d M b x s) := check_name_l M (check_range_l M zf) hb c
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases (name cl) (Fin.cases (name cu) (Fin.cases (name cr) (Fin.cases (name ca) (Fin.cases (name ch) (Fin.cases (name ck) (fun i => i.elim0)))))))
  intro p hp nz
  apply forces_countable_l ord zf enum onto (.existsE conditionals.code.erase)
    conditionals.code.closed ρ names hp nz
  intro Ω gen gp ξ val
  have gb := gen.upward _ _ gp hb (top p hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  let N := extension_l M zf D V D Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  have trace := gname_value_l zf ord gen ng (val 0) e chk
  have ok := (forcing_closed_truth_l zf ord gen quotientPrice_m quotientPrice_m_freeClosed
    ρ ξ val).mp ⟨p,gp,force p hp nz⟩
  have q : QuotientPrice_d pair (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3)
      (ξ.bound 4) (ξ.bound 5) (ξ.bound 6) :=
    (quotientPrice_sat_l pair ez.1 (ZFC.models_zf_l ez) ξ).mp ok
  have el : ξ.bound 1 = e L := qval_unique_l (val 1) (chk L l cl)
  have eu : ξ.bound 2 = e o := qval_unique_l (val 2) (chk o u cu)
  have er : ξ.bound 3 = e R := qval_unique_l (val 3) (chk R r cr)
  have ea : ξ.bound 4 = e A := qval_unique_l (val 4) (chk A a ca)
  have eh : ξ.bound 5 = e B := qval_unique_l (val 5) (chk B h ch)
  have ek : ξ.bound 6 = e w := qval_unique_l (val 6) (chk w k ck)
  apply exists_conditional ez ξ
  rw [el,eu,er,ea,eh,ek] at q ⊢
  exact quotient_is_conditional Z ord reg alg big emb mono ez e inj full gen trace hw q

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
