import Formalizations.UniversalNull.RatedName
import Formalizations.UniversalNull.ForcePriced

/-! The maximum principle selects one rate name before either generic is known. -/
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
open Forest Insertion BooleanZF Samples Samples.Pricing Samples.Average Samples.Disintegration Birth RandomInput
variable {Φ Ψ χ Δ Λ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
open YesMetaZFC.SetTheory.InnerModel
variable (od : Cond_order_d M B R B) (hb : M.mem b B)
    (top : ∀ p, M.mem p B → ent p b R)
local_alias "atB" => extension_l M zf B R B
local_alias "valB" => Qval_d M B R B
local_alias "ip" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {H₀ z₀ D₀ F₀ : M.Domain}
variable (stage : RandomStage_d pairs w P B R b K₀ H₀ z₀ A T t W C S c f D₀ V₀ F₀ E k Ψ Φ)
    (nt : NamedCharge_d M w B R b Y L o σ)
    (ready : PricePersists_d M w K H z D V F I J h g Λ Δ X χ Y L o δ j B R b)
    (rated : RatedName_d M B R b A T t σ s w K H z D V F I J h g Λ Δ X χ Y L o δ j)

include od rated in
theoremₛ read_rated {Ω} (gs : Generic_d M B R B Ω) (gb : Ω b)
    (ι : M.Domain → (atB Ω).Domain) {Q' L' P' σ' s' : (atB Ω).Domain}
    (vals : FactorValue Z B R b A T t Ω ι Q' L' P')
    (vσ : valB Ω σ σ') (vs : valB Ω s s') :
    FactorRate_d (ip (preserves_zfc_l od Z gs)) s' σ' Q' L' P' (ι w) (ι K) (ι H) (ι z) (ι D) (ι V) (ι F) (ι I) (ι J) (ι h) (ι g) (ι Λ) (ι Δ) (ι X) (ι χ) (ι Y) (ι L) (ι o) (ι δ) (ι j) := by
  obtain_dep ⟨_,w₃,K₃,H₃,z₃,D₃,V₃,F₃,I₃,J₃,h₃,g₃,Λ₃,Δ₃,X₃,χ₃,Y₃,L₃,o₃,δ₃,j₃,
    ck0,ck1,ck2,ck3,ck4,ck5,ck6,ck7,ck8,ck9,ck10,ck11,ck12,ck13,ck14,ck15,ck16,ck17,ck18,ck19,force⟩ := rated
  let ρ : Env M 25 := ⟨Surface.sp_cons s (Surface.sp_cons σ (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons t (Surface.sp_cons w₃ (Surface.sp_cons K₃ (Surface.sp_cons H₃ (Surface.sp_cons z₃ (Surface.sp_cons D₃ (Surface.sp_cons V₃ (Surface.sp_cons F₃ (Surface.sp_cons I₃ (Surface.sp_cons J₃ (Surface.sp_cons h₃ (Surface.sp_cons g₃ (Surface.sp_cons Λ₃ (Surface.sp_cons Δ₃ (Surface.sp_cons X₃ (Surface.sp_cons χ₃ (Surface.sp_cons Y₃ (Surface.sp_cons L₃ (Surface.sp_cons o₃ (Surface.sp_cons δ₃ (Surface.sp_cons j₃ (Fin.elim0))))))))))))))))))))))))), fun _ => B⟩
  let ξ : Env (atB Ω) 20 := ⟨ι ∘ rateVector M w K H z D V F I J h g Λ Δ X χ Y L o δ j,fun _ => s'⟩
  let η := ((((ξ.push P').push L').push Q').push σ').push s'
  obtain ⟨chk,_,_,va,vt,vp⟩ := vals
  have ve : ∀ i, valB Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vs (Fin.cases vσ (Fin.cases va (Fin.cases vt (Fin.cases vp (Fin.cases (chk _ _ ck0) (Fin.cases (chk _ _ ck1) (Fin.cases (chk _ _ ck2) (Fin.cases (chk _ _ ck3) (Fin.cases (chk _ _ ck4) (Fin.cases (chk _ _ ck5) (Fin.cases (chk _ _ ck6) (Fin.cases (chk _ _ ck7) (Fin.cases (chk _ _ ck8) (Fin.cases (chk _ _ ck9) (Fin.cases (chk _ _ ck10) (Fin.cases (chk _ _ ck11) (Fin.cases (chk _ _ ck12) (Fin.cases (chk _ _ ck13) (Fin.cases (chk _ _ ck14) (Fin.cases (chk _ _ ck15) (Fin.cases (chk _ _ ck16) (Fin.cases (chk _ _ ck17) (Fin.cases (chk _ _ ck18) (Fin.cases (chk _ _ ck19) (fun i => i.elim0)))))))))))))))))))))))))
  have h' := (forcing_closed_truth_l zf od gs factorRate_m factorRate_m_freeClosed ρ η ve).mp
    ⟨b,gb,force⟩
  have ez := preserves_zfc_l od Z gs
  exact (factorRate_sat_l (ip ez) ez.1 (ZFC.models_zf_l ez) η).mp h'

set_option maxHeartbeats 500000 in
include hw py stage nt ready onto in
theoremₛ choose_rate :
    ∃ s, RatedName_d M B R b A T t σ s w K H z D V F I J h g Λ Δ X χ Y L o δ j := by
  let ground := rateVector M w K H z D V F I J h g Λ Δ X χ Y L o δ j
  obtain_dep ⟨ρ,check,names⟩ := check_env_l zf stage.2.1 ground
  let ξ : Env M 20 := ⟨ρ.bound,fun _ => B⟩
  let κ := (((ξ.push t).push T).push A).push σ
  have nm := stage.2.2.2.2.2.1
  have nκ : ∀ i, Name_d M B (κ.bound i) :=
    Fin.cases nt.1 (Fin.cases nm.1 (Fin.cases nm.2.1 (Fin.cases nm.2.2.1
      (fun i => names (.bound i)))))
  suffices ok : ∀ Ω, Generic_d M B R B Ω → ∀ η : Env (atB Ω) 24,
      (∀ i, valB Ω (κ.bound i) (η.bound i)) → ∃ y, Formula.satisfies (η.push y) factorRate_m by
    obtain_dep ⟨s,ns,force⟩ := select_forced Z stage.1 enum onto factorRate_m
      factorRate_m_freeClosed κ nκ ok
    refine ⟨s,ns,ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,ρ.bound 6,ρ.bound 7,ρ.bound 8,ρ.bound 9,ρ.bound 10,ρ.bound 11,ρ.bound 12,ρ.bound 13,ρ.bound 14,ρ.bound 15,ρ.bound 16,ρ.bound 17,ρ.bound 18,ρ.bound 19,
      check 0,check 1,check 2,check 3,check 4,check 5,check 6,check 7,check 8,check 9,check 10,check 11,check 12,check 13,check 14,check 15,check 16,check 17,check 18,check 19,?_⟩
    refine (forces_env_l Z.1 factorRate_m factorRate_m_freeClosed
      ⟨Surface.sp_cons s κ.bound,fun _ => B⟩ _ ?_ b).mp
      (force b stage.2.1 (proper Z stage.2.1))
    iterate 25 refine Fin.cases rfl ?_
    exact fun i => i.elim0
  intro Ω gs η ve
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp stage.2.1 (stage.2.2.1 _ (gs.proper _ gp).1)
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l stage.1 zf gs gb
  have ez := preserves_zfc_l stage.1 Z gs
  have val : FactorValue Z B R b A T t Ω ι (η.bound 1) (η.bound 2) (η.bound 3) :=
    ⟨chk,inj,full,ve 1,ve 2,ve 3⟩
  obtain_dep ⟨_,_,rnd⟩ := factor_random Z hw py gs gb stage ι val
  obtain_dep ⟨row,checks,force⟩ := ready
  let ζ : Env (atB Ω) 20 := ⟨ι ∘ ground,η.free⟩
  have ok := (forcing_closed_truth_l zf stage.1 gs pricedReopening_m pricedReopening_m_freeClosed
    ⟨row,fun _ => B⟩ ζ (fun i => chk _ _ (checks i))).mp ⟨b,gb,force⟩
  have price : PricedReopening_d (ip ez) (ι w) (ι K) (ι H) (ι z) (ι D) (ι V) (ι F) (ι I) (ι J) (ι h) (ι g) (ι Λ) (ι Δ) (ι X) (ι χ) (ι Y) (ι L) (ι o) (ι δ) (ι j) :=
    (pricedReopening_sat_l (ip ez) ez.1 (ZFC.models_zf_l ez) ζ).mp ok
  have cost := read_charge Z stage.1 gs stage.2.1 stage.2.2.1 ι chk nt (ve 0)
  obtain_dep ⟨s,rate⟩ := factor_rate ez rnd price cost
  have eq : η = (((ζ.push (η.bound 3)).push (η.bound 2)).push (η.bound 1)).push (η.bound 0) := by
    rcases η with ⟨v,d⟩
    refine congrArg (fun t => (⟨t,d⟩ : Env (atB Ω) 24))
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl ?_)))))
    intro i
    exact qval_unique_l (ve i.succ.succ.succ.succ) (chk _ _ (check i))
  refine ⟨s,?_⟩
  rw [eq]
  exact (factorRate_sat_l (ip ez) ez.1 (ZFC.models_zf_l ez) _).mpr rate

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
