import Formalizations.UniversalNull.DiagramPayload
import Formalizations.UniversalNull.PrintExtensions

/-! Add a final mark over the old top, with the complete embedding prescribed before any positions are chosen. -/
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
variable (src : Placed_d pairs c u Λ i d X θ r E v h W)
    (ok : Printable_d pairs w a k θ E v h)
    (num : TaggedTop_d pairs E v K L o f)
    (hom : BooleanZF.Cbh_d pairs K L o A T z F)
    (inj : ∀ x y p, ent x p F → ent y p F → x = y)
    (ins : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = β)
variable (ia : M.IsInfiniteCardinal pairs w a) (sc : M.IsCardinalSuccessor pairs c k)
    (wk : M.mem w k) (layer : H_d pairs k Γ)
    (empty : ∀ x, ¬ M.mem x u)
    (fits : FitsMarks_d M u θ E v h I Q)
    (base : BooleanZF.Cba_d pairs K L o)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate AppendsMark_d / appendsMark_m
    (w a k c u Γ X θ r h f I Q α A T z F) in M using I₀ :=
  ⟪∃ β U η s E v l g J O, β ∈ c ∧ α ∈ β ∧ X ⊆ β ∧ U ⊆ c ∧ u ∈ U ∧
    (∀ x, x ∈ X ↔ x ∈ U ∧ x ∈ β) ∧ or_subset_rank_sat_l(U,η,s) ∧ entry_sat_l(β,θ,s) ∧
    (∀ γ n, entry_sat_l(γ,n,r) → entry_sat_l(γ,n,s)) ∧
    smallFields_sat_l(Γ,η,E,v,l,J,O) ∧ printable_sat_l(w,a,k,η,E,v,l) ∧
    taggedTop_sat_l(E,v,A,T,z,g) ∧ keepsTags_sat_l(r,h,f,s,l,g,F) ∧
    fitsMarks_sat_l(u,η,E,v,l,J,O) ∧ pushedMarks_sat_l(I,Q,θ,f,F,g,J,O) ∧
    ∀ p y, entry_sat_l(p,y,g) → (entry_sat_l(θ,p,O) ↔ ∃ x, entry_sat_l(x,y,F))⟫

include hw sk src ok num hom inj ia sc wk layer empty fits base in
theoremₛ append_mark (ac : M.mem α c) (alg : BooleanZF.Cba_d pairs A T z) (small : card A a)
    (live : ∃ y, M.mem y A ∧ y ≠ z) (price : Probability_d pairs w A T z σ) :
    AppendsMark_d pairs w a k c u Γ X θ r h f I Q α A T z F := by
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ia sk
  have xs := rank_size Z sk ok.1 src.2.2.2.2
  obtain_dep ⟨β,Y,bc,ab,xb,yc,ys,ins⟩ := new_mark Z hw sk ia sc src.2.1 xs ac
  obtain_dep ⟨N,part,sent⟩ := push_tags Z src ok num hom inj
  have xy : M.MemberSubset X Y := fun _ hx => (ins _).mpr (.inl hx)
  have ah := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer sk.2.1
  obtain_dep ⟨U,G,e,η,s,E₁,v₁,l,g,uc,_,high,_,eh,tp,rk,good,dst,read⟩ :=
    reindex_top Z hw sk ia sc yc ys small layer wk ah (more_positions part xy) alg live price
  have ob := sc.1.1.mem bc
  have cut := new_mark_cut Z ob xb ins high
  obtain ⟨newpos,_,same,back⟩ := appended_rank Z ob xb ins high src.2.2.2.2 rk
  obtain_dep ⟨J,O,rows,gr⟩ := push_marks Z dst I Q θ f F
  have valid := pushed_fit Z src num hom ins dst rk newpos back sent high read fits base alg empty rows
  exact ⟨β,U,η,s,E₁,v₁,l,g,J,O,bc,ab,xb,uc,high.1 _ (xy _ src.2.2.1),cut,rk,newpos,same,
    small_fields Z hw reg wk layer tp eh dst valid rows gr,good,dst,
    high_tags Z src ins sent high read,valid,rows,fun _ _ py => last_row Z num hom dst rows py⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
