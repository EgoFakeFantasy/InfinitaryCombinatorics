import Formalizations.UniversalNull.OriginMorphism
import Formalizations.UniversalNull.DiagramPayload

/-! Code the initial stage inside H(k). All three indexing relations reduce to the diagonal on the first nonzero ordinal. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (single : ∀ x, M.mem x E ↔ x = u)
    (diag : ∀ x y, ent x y v ↔ M.mem x E ∧ y = x)
    (empty : ∀ x, ¬ M.mem x u)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OriginCode_d / originCode_m (w a k c u Γ W q d E v) in M using I₀ :=
  ⟪W ∈ Γ ∧ q ∈ Γ ∧ d ∈ Γ ∧ kpair_sat_l(q,E,v) ∧ (∃ p, kpair_sat_l(W,u,p) ∧ kpair_sat_l(p,u,u)) ∧
    (∀ x, x ∈ E ↔ Formula.satisfies_extensionalEq_iff_eq(x,u)) ∧
    (∀ x y, entry_sat_l(x,y,v) ↔ x ∈ E ∧ Formula.satisfies_extensionalEq_iff_eq(y,x)) ∧
    E ⊆ c ∧ or_subset_rank_sat_l(E,E,v) ∧ template_sat_l(d,E,E,v,v,W) ∧
    printable_sat_l(w,a,k,E,E,v,v) ∧ fitsMarks_sat_l(u,E,E,v,v,u,u) ∧
    ∃ A T z f, regular_sat_l(E,v,A,T,z) ∧ BooleanZF.cba_sat_l(A,T,z) ∧
      taggedTop_sat_l(E,v,A,T,z,f) ∧ entry_sat_l(u,E,f)⟫

variable (sa : M.IsCardinalSuccessor pairs a w) (sc : M.IsCardinalSuccessor pairs c k)
    (layer : H_d pairs k Γ)

include hw sk empty sa sc layer in
theoremₛ origin_code : ∃ W q d E v, OriginCode_d pairs w a k c u Γ W q d E v := by
  obtain_dep ⟨n,zero,hn⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members n u fun x =>
    ⟨fun h => (zero _ h).elim,fun h => (empty _ h).elim⟩
  subst n
  obtain_dep ⟨E,succE,ew⟩ := hw.1.2 _ hn
  have sing x : M.mem x E ↔ x = u := by
    refine ⟨fun h => Z.1.eq_of_same_members _ _ (((succE x).mp h).resolve_left (empty x)),?_⟩
    rintro rfl
    exact (succE _).mpr (.inr (fun _ => Iff.rfl))
  have wk := sk.1.1.transitive _ sk.2.1 _ sa.2.1
  have ek := sk.1.1.transitive _ wk _ ew
  have ea := sa.1.1.transitive.memberSubset (sa.1.1.transitive _ sa.2.1 _ ew)
  have ia : M.IsInfiniteCardinal pairs w a := ⟨sa.1,inc Z (sa.1.1.transitive.memberSubset sa.2.1)⟩
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ia sk
  have eh := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer ek
  have uh := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer (sk.1.1.transitive _ wk _ hn)
  obtainₛ v,fv,diag := ⟪x ∈ E ↦ y ∈ E | y = x⟫ using pairs
  have vh : M.mem v Γ := by
    apply ZFC.h_relation_l Z hw reg wk layer eh eh
    intro p hp
    obtain_dep ⟨x,y,xy⟩ := fv.1.1 _ hp
    exact ⟨x,fv.input_mem_of_pairMember ⟨p,xy,hp⟩,y,fv.output_mem_of_pairMember ⟨p,xy,hp⟩,xy⟩
  have fields : SmallFields_d M Γ E E v v u u := ⟨eh,eh,vh,vh,uh,uh⟩
  obtain_dep ⟨W,b,d,wb,bu,tp,dh,wh⟩ := diagram_payload Z hw reg wk layer fields uh
  obtain_dep ⟨q,qe⟩ := (pairs).total E v
  obtain_dep ⟨ok,fits,rest⟩ := origin_serial Z hw sing diag empty ek ea
  exact ⟨W,q,d,E,v,wh,ZFC.h_kpair_l Z hw reg wk layer qe eh vh,dh,qe,⟨b,wb,bu⟩,sing,diag,
    sc.1.1.transitive.memberSubset (sc.1.1.transitive _ sc.2.1 _ ek),
    symbol_rank Z sing diag empty (sk.1.1.mem ek) fv,tp,ok,fits,rest⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
