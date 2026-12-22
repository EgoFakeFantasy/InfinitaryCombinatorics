import Formalizations.UniversalNull.RowTransport
import Formalizations.UniversalNull.CellPass
import Formalizations.UniversalNull.UnaryAdmissible

/-! Number the cells of an arbitrary internal finite table by precisely the first n keys. Their complement in the unary coding is the all-ones cylinder of length n. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)

include hw py small in
theoremₛ table_keys :
    ∃ n Q, M.mem n w ∧ CellRow_d pairs w P Ω Q ∧
      ∀ x, M.mem x P → ((∃ c A, ent c A Q ∧ M.mem x A) ↔ ¬ M.MemberSubset n x) := by
  obtain_dep ⟨m,hm,le⟩ := small
  obtain_dep ⟨n,f,hn,_,bj⟩ := ZF.small_enumeration_l pairs zf (ZF.omega_cardinal_l pairs zf hw) hm le
  obtainₛ e,inv,rev := ⟪invₛ(f)⟫ via bj
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtainₛ H',power := ⟪𝒫(P)⟫
  obtainₛ Q,ff,read := ⟪c ∈ Ω ↦ A ∈ H' | ∃ k ∈ n, entry_sat_l(c,k,e) ∧
    Prefix.keyTube_sat_l(w,P,k,o,w,A)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨k,hk,ck⟩ := inv.1.1.2.2 _ hc
    obtain_dep ⟨A,cell⟩ := key_tube Z w P k o w
    exact ⟨A,k,hk,ck,cell⟩
  case unique =>
    rintro c _ A B ⟨k,_,ck,ca⟩ ⟨l,_,cl,cb⟩
    obtain rfl := inv.1.1.1.2 _ _ _ ck cl
    exact Z.1.eq_of_same_members A B (fun t => (ca t).trans (cb t).symm)
  case bound =>
    rintro _ A _ ⟨_,_,_,cell⟩
    exact (power A).mpr (fun _ h => ((cell _).mp h).1)
  have sub := (hw.isOrdinal kp).transitive _ hn
  refine ⟨n,Q,hn,⟨⟨H',power,ff⟩,?_,?_⟩,?_⟩
  · intro c A ca
    obtain_dep ⟨_,k,hk,_,cell⟩ := (read _ _).mp ca
    exact ⟨k,sub _ hk,o,ho,w,(py _).mpr (fun _ h => h),cell⟩
  · intro c d A B x ca db xa xb
    obtain_dep ⟨_,k,hk,ck,first⟩ := (read _ _).mp ca
    obtain_dep ⟨_,l,hl,dl,second⟩ := (read _ _).mp db
    obtain_dep ⟨_,u,hu,ux,_⟩ := (first _).mp xa
    obtain_dep ⟨_,v,hv,vx,_⟩ := (second _).mp xb
    obtain ⟨rfl,_⟩ := unary_decode Z hw py (sub _ hk) (sub _ hl) hu hv ux vx
    obtain rfl := inv.1.2 _ _ _ ck dl
    exact fun _ => Iff.rfl
  intro x hx
  constructor
  · rintro ⟨c,A,ca,xa⟩ all
    obtain_dep ⟨_,k,hk,_,cell⟩ := (read _ _).mp ca
    obtain_dep ⟨_,_,_,ux,_⟩ := (cell _).mp xa
    exact (unary_read Z ux).2 (all k hk)
  intro miss
  obtain_dep ⟨k,hk,t,ht,tx⟩ := unary_find Z hw py hn miss
  obtain_dep ⟨c,hc,ck⟩ := inv.2 _ hk
  obtain_dep ⟨A,_,ca⟩ := ff.2.2 _ hc
  obtain_dep ⟨_,j,_,cj,cell⟩ := (read _ _).mp ca
  obtain rfl := inv.1.1.1.2 _ _ _ ck cj
  exact ⟨c,A,ca,(cell _).mpr ⟨hx,t,ht,tx,fun i hi => (empty i hi).elim⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
