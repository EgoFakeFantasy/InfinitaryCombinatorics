import Formalizations.UniversalNull.NameChoice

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
open Forest RandomInput
variable (ord : Cond_order_d M e J e) (hb : M.mem b e)
local_alias "At" => extension_l M zf e J e
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

include ord hb in
theoremₛ voting_name (top : ∀ p, M.mem p e → ent p b J)
    (real : ∀ Γ, ∀ g : Generic_d M e J e Γ, Γ b →
      ∀ ι : M.Domain → (At Γ).Domain, (∀ x t, Check_d M b x t → Qval_d M e J e Γ t (ι x)) →
        Function.Injective ι → (∀ x y, (At Γ).mem y (ι x) ↔ ∃ q, M.mem q x ∧ ι q = y) →
        ∃ Y, GoodVotes M (At Γ) (ip (preserves_zfc_l ord Z g)) ι w P μ H δ s Γ Y) :
    ∃ h, VotingName Z e J w P μ H δ s h ord := by
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨w₁,cw,nw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨P₁,cP,nP,_⟩ := zf_check_l M zf hb P
  obtain_dep ⟨μ₁,cμ,nμ,_⟩ := zf_check_l M zf hb μ
  obtain_dep ⟨H₁,cH,nH,_⟩ := zf_check_l M zf hb H
  obtain_dep ⟨δ₁,cδ,nδ,_⟩ := zf_check_l M zf hb δ
  obtain_dep ⟨s₁,cs,ns,_⟩ := zf_check_l M zf hb s
  let ρ : Env M 7 := ⟨Surface.sp_cons w₁ (Surface.sp_cons P₁ (Surface.sp_cons μ₁ (Surface.sp_cons G (Surface.sp_cons H₁ (Surface.sp_cons δ₁ (Surface.sp_cons s₁ (Fin.elim0))))))),fun _ => e⟩
  have names : ∀ i, Name_d M e (ρ.bound i) :=
    Fin.cases nw (Fin.cases nP (Fin.cases nμ (Fin.cases ng.1 (Fin.cases nH (Fin.cases nδ (Fin.cases ns (fun i => i.elim0)))))))
  obtain_dep ⟨h,nh,pick⟩ := choose_value Z ord voteChoice ρ names
  refine ⟨h,nh,?_⟩
  intro Γ g p gp j check Y vy
  have gb := g.upward p b gp hb (top _ (g.proper p gp).1)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf g gb
  have eq : j = ι := funext fun x => (gval_check_map_l ord zf g gp j check x _).mp
    ((gval_check_map_l ord zf g gb ι chk x _).mpr rfl)
  subst j
  obtain_dep ⟨A,vg⟩ := name_value_l (R := J) (z := e) (U := Γ) ng.1
  have gs := gname_value_l zf ord g ng vg ι chk
  have zn := preserves_zfc_l ord Z g
  let η : Env (At Γ) 7 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons (ι P) (Surface.sp_cons (ι μ) (Surface.sp_cons A (Surface.sp_cons (ι H) (Surface.sp_cons (ι δ) (Surface.sp_cons (ι s) (Fin.elim0))))))),fun _ => A⟩
  have vals : ∀ i, Qval_d M e J e Γ (ρ.bound i) (η.bound i) :=
    Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cP) (Fin.cases (chk _ _ cμ) (Fin.cases vg (Fin.cases (chk _ _ cH) (Fin.cases (chk _ _ cδ) (Fin.cases (chk _ _ cs) (fun i => i.elim0)))))))
  have erase : voteChoice.code.erase = markGraph_m :=
    Definitional.ClosedFormula.erase_of_open markGraph_m markGraph_m_freeClosed
  have law (X : (At Γ).Domain) :
      Formula.satisfies (η.push X) voteChoice.code.erase ↔
        GoodVotes M (At Γ) (ip zn) ι w P μ H δ s Γ X := by
    rw [erase]
    exact (markGraph_sat_l (ip zn) zn.1 (η.push X)).trans (chart_votes_iff Z zn ι inj all gs)
  obtain_dep ⟨F,good⟩ := real Γ g gb ι chk inj all
  exact (law _).mp (pick Γ g η vals Y vy ⟨F,(law _).mpr good⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
