import Formalizations.UniversalNull.WitnessApart
import Formalizations.UniversalNull.SelectedEvents
import Formalizations.UniversalNull.CompatibleRead

/-! Every positive condition disjoint from X has a refinement avoiding all sufficiently fine strict majorities of X. -/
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
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Birth
variable (part : PositivePart_d M D V z I J)

include hw py onto stage part in
theoremₛ clopen_common_point (ua : ent U a Ψ) (yb : ent Y v Ψ)
    (hr : M.mem r I) (ra : ent r a V) (rv : ent r v V) : ∃ x, M.mem x U ∧ M.mem x Y := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := st
  have oi := part_order Z ba (fun _ h => h) part
  obtain_dep ⟨σ,ga,gr⟩ := internal_generic_l oi enum onto hr (Insertion.proper Z hr)
  obtain_dep ⟨Ω,gen,gb,e,Q,L,X,val,Γ,gg,eq⟩ := factor_filter Z stage enum onto part ga
  obtain_dep ⟨j,cj,all,ji⟩ := check_map_l oi zf ga gr
  obtain_dep ⟨_,_,_,_,y,_,_,read⟩ := realized_point Z hw py gen gb stage e enum onto
    part gg val ga eq gr j cj
  have first := map.2 _ _ ua
  have second := map.2 _ _ yb
  exact common_old_point j ji all first.1 second.1
    ((read.2 _ _ ua).mp (lift_hit Z ba part ga gr first.2.1 ra))
    ((read.2 _ _ yb).mp (lift_hit Z ba part ga gr second.2.1 rv))

variable (M : Structure.{u}) in
set_predicate Quiet_d / quiet_m (w P B R b X D V Φ Ψ I n d) in M :=
  ⟪d ∈ D ∧ ∀ m ∈ w, n ⊆ m → ∀ a ∈ P, ∀ U p i j, CantorMass.tube_sat_l(P,m,a,U) →
    majorityWitness_sat_l(B,R,b,w,X,U,p) → entry_sat_l(p,i,Φ) → entry_sat_l(U,j,Ψ) →
    ∀ r ∈ I, entry_sat_l(r,d,V) → entry_sat_l(r,i,V) → ¬ entry_sat_l(r,j,V)⟫

include hw py onto bs stage part in
theoremₛ quiet_cell (hx : M.mem X D) (hy : M.mem Y I)
    (dis : Meet_d pairs D V X Y z) :
    ∃ n d, M.mem n w ∧ M.mem d I ∧ ent d Y V ∧ Quiet_d M w P B R b X D V Φ Ψ I n d := by
  obtain ⟨yd,ne⟩ := (part.1 _).mp hy
  obtain_dep ⟨d,U,A',⟨_,u,O',t',uu,sup,neg,meet⟩,nz,dy,⟨n,hn,a,_,cyl⟩,miss⟩ :=
    rejection_normal Z hw py stage enum onto bs yd ne
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,ff,_⟩ := st
  refine ⟨n,d,hn,(part.1 _).mpr ⟨meet.1,nz⟩,dy,meet.1,?_⟩
  intro m hm nm y yp W p i j cell maj pi wj r hr rd ri rj
  have rr := (part.1 r).mp hr
  obtain ⟨ru,rt⟩ := (meet.2 _ rr.1).mp rd
  obtain_dep ⟨x,xu,xw⟩ := clopen_common_point Z hw py enum onto stage part uu wj hr ru rj
  have sub : M.MemberSubset W U := by
    intro v vw
    exact (cyl v).mpr ⟨((cell _).mp vw).1,link ((cyl _).mp xu).2
      (trim nm (link (flip ((cell _).mp xw).2) ((cell _).mp vw).2))⟩
  have box : DyadicBox_d M w P W := ⟨m,hm,y,yp,cell⟩
  have no := witness_apart Z hw py enum onto stage hx yd dis box (ff.input_mem_of_pairMember pi) maj
  obtain_dep ⟨s,ms⟩ := ba.meet i j (ff.output_mem_of_pairMember pi) (map.2 _ _ wj).2.1
  have mem := miss p W s box sub no ⟨i,j,pi,wj,ms⟩
  have ro := ba.order.trans _ _ _ rr.1 ms.1 sup.1 ((ms.2 _ rr.1).mpr ⟨ri,rj⟩) (sup.2.1 s mem)
  exact rr.2 (ba.toBoolean_d.disjoint_l pairs sup.1 rr.1 neg ro rt)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
