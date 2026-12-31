import Formalizations.UniversalNull.ConditionalName
import Formalizations.UniversalNull.PriceExtension

/-! Positivity in the quotient implies a positive digit on a nonempty
regular open. The open and precision are both allowed to depend on x. -/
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

variable (ord : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "Ext" => extension_l M zf D V D
local_alias "ipair" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

include ord hb top in
theoremₛ live_table (forced : ForcesConditional_d M D V b w B A R o L)
    (pw : prod E w w) (pe : prod I A E) (reg : Regular_d M D V B S z) :
    ∃ T, Table_d M w A B T ∧ ∀ Ω, ∀ gen : Generic_d M D V D Ω,
      ∃ (e : M.Domain → (Ext Ω).Domain) (Γ v : (Ext Ω).Domain),
        Function.Injective e ∧ (∀ q y, (Ext Ω).mem y (e q) ↔ ∃ a, M.mem a q ∧ e a = y) ∧
        (∀ y, (Ext Ω).mem y Γ ↔ ∃ p, Ω p ∧ e p = y) ∧
        Conditional_d (ipair (preserves_zfc_l ord Z gen)) v Γ (e L) (e o) (e R) (e A) (e B) (e w) ∧
        ReadsAt (preserves_zfc_l ord Z gen) e w A T Ω v := by
  obtain_dep ⟨t,nt,read⟩ := conditional_name Z ord hb top forced
  obtain_dep ⟨T,graph⟩ := truth_in_model Z D V b t I ord hb nt
  refine ⟨T,make_table Z pw pe reg graph,?_⟩
  intro Ω gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper p gp).1)
  obtain_dep ⟨e,checks,full,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨v,hv⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  obtain_dep ⟨Γ,trace,law⟩ := read Ω gen e checks v hv
  refine ⟨e,Γ,v,inj,full,trace,law,graph_reads (preserves_zfc_l ord Z gen) e inj full ?_⟩
  obtain_dep ⟨_,_,_,cells⟩ := graph
  intro x W xw
  obtain_dep ⟨_,C,one,hit⟩ := cells x W xw
  apply (hit.value_l zf ord gen gb hv e full checks).trans
  exact ⟨fun ⟨a,ha,h⟩ => (one a).mp ha ▸ h,fun h => ⟨x,(one x).mpr rfl,h⟩⟩

include Z in
theoremₛ support_map {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    (s : Supports_d M A R B L x p) :
    Supports_d N₁ (e A) (e R) (e B) (e L) (e x) (e p) := by
  intro Y yb y ya rel xy
  obtain ⟨X,hx,rfl⟩ := (full B _).mp yb
  obtain ⟨a,ha,rfl⟩ := (full A _).mp ya
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
  exact (image_member_l e inj full).mpr (s _ hx _ ha ((edge _ _ _).mpr rel) ((edge _ _ _).mpr xy))

include ord hb top in
theoremₛ integrate_quotient (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (reg : Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (emb : fn L B A) (supp : Supported_d M D A R o B L)
    (forced : ForcesConditional_d M D V b w B A R o L) (pr : Probability_d pairs w B S z g) :
    ∃ f, Probability_d pairs w A R o f ∧
      ∀ Y x r s, ent Y x L → ent Y r g → ent x s f → ValueEq_d M r s := by
  obtainₛ E,pw := ⟪w × w⟫ using pairs
  obtainₛ I,pe := ⟪A × E⟫ using pairs
  obtain_dep ⟨T,tab,real⟩ := live_table Z ord hb top forced pw pe reg
  have h : Realizations Z D V w A R o L T := by
    intro Ω gen
    obtain_dep ⟨e,Γ,v,inj,full,trace,law,read⟩ := real Ω gen
    exact ⟨preserves_zfc_l ord Z gen,e,Γ,v,inj,full,trace,law.1,read⟩
  refine extend_price Z enum onto ord hw reg alg tab h ?_ pr emb
  intro x hx nz
  obtain_dep ⟨p,hp,hx'⟩ := supp x hx nz
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (Insertion.proper Z hp)
  obtain_dep ⟨e,Γ,v,inj,full,trace,law,read⟩ := real Ω gen
  have ex := (image_member_l e inj full).mpr hx
  obtain_dep ⟨r,pay⟩ := law.1.1 _ ex
  obtain_dep ⟨m,l,ml,i,il⟩ := law.2 _ ex r pay
    ⟨e p,(trace _).mpr ⟨p,gp,rfl⟩,support_map Z (preserves_zfc_l ord Z gen) e inj full hx'⟩
  obtain_dep ⟨n,hn,rfl⟩ := (full w m).mp (pay.1.1.input_mem_of_pairMember ml)
  obtain_dep ⟨k,hk,rfl⟩ := (full w l).mp (pay.1.1.output_mem_of_pairMember ml)
  obtain_dep ⟨a,ha,_⟩ := (full k i).mp il
  obtain_dep ⟨Y,_,mark,_⟩ := tab x hx n hn k hk
  obtain_dep ⟨q,_,qy⟩ := (read x hx r pay n hn k hk Y mark).mpr ml
  exact ⟨n,hn,k,hk,⟨a,ha⟩,Y,mark,fun eq => reg.2.1 q (eq ▸ qy)⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
