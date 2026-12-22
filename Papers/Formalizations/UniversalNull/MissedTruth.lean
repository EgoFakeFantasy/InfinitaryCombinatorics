import Formalizations.UniversalNull.SamplerTruth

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
variable (ord : Cond_order_d M B R B) (hb : M.mem b B)
local_alias "Ext" => extension_l M zf B R B
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω) (gb : Ω b)
variable (ι : M.Domain → (Ext Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    {G' : (Ext Ω).Domain}
    (gs : ∀ y, (Ext Ω).mem y G' ↔ ∃ p, Ω p ∧ ι p = y)
local_alias "ez" => preserves_zfc_l ord Z gen

include ord gen gb chk gs in
theoremₛ missed_test {U' f' : (Ext Ω).Domain}
    (vu : Qval_d M B R B Ω t U') (vf : Qval_d M B R B Ω f f')
    (bad : MissedCode_d (ip ez) U' f' G' (ι H) (ι δ) (ι T) (ι j) (ι w)) :
    ∃ p, Ω p ∧ ∀ Γ, ∀ γ : Generic_d M B R B Γ, Γ p →
      ∀ e : M.Domain → (Ext Γ).Domain, (∀ x t, Check_d M b x t → Qval_d M B R B Γ t (e x)) →
      ∀ G, (∀ y, (Ext Γ).mem y G ↔ ∃ q, Γ q ∧ e q = y) →
      ∀ U F, Qval_d M B R B Γ t U → Qval_d M B R B Γ f F →
      MissedCode_d (ip (preserves_zfc_l ord Z γ)) U F G (e H) (e δ) (e T) (e j) (e w) := by
  have hb := (gen.proper b gb).1
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hb H
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf hb δ
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb T
  obtain_dep ⟨u,cu,_⟩ := zf_check_l M zf hb j
  obtain_dep ⟨v,cv,_⟩ := zf_check_l M zf hb w
  let ρ : Env M 8 := ⟨Surface.sp_cons t (Surface.sp_cons f (Surface.sp_cons g (Surface.sp_cons a (Surface.sp_cons l (Surface.sp_cons s (Surface.sp_cons u (Surface.sp_cons v (Fin.elim0)))))))),fun _ => B⟩
  let η : Env (Ext Ω) 8 := ⟨Surface.sp_cons U' (Surface.sp_cons f' (Surface.sp_cons G' (Surface.sp_cons (ι H) (Surface.sp_cons (ι δ) (Surface.sp_cons (ι T) (Surface.sp_cons (ι j) (Surface.sp_cons (ι w) (Fin.elim0)))))))),fun _ => G'⟩
  have val : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vf (Fin.cases (generic_name_value Z ord gen ι chk gs ng) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ cv) (fun i => i.elim0))))))))
  obtain_dep ⟨p,gp,force⟩ := (forcing_closed_truth_l zf ord gen missedCode_m
    missedCode_m_freeClosed ρ η val).mpr ((missedCode_sat_l (ip ez) (ez).1 η).mpr bad)
  refine ⟨p,gp,?_⟩
  intro Γ γ q e check G read U F tu fF
  let ξ : Env (Ext Γ) 8 := ⟨Surface.sp_cons U (Surface.sp_cons F (Surface.sp_cons G (Surface.sp_cons (e H) (Surface.sp_cons (e δ) (Surface.sp_cons (e T) (Surface.sp_cons (e j) (Surface.sp_cons (e w) (Fin.elim0)))))))),fun _ => G⟩
  have vals : ∀ i, Qval_d M B R B Γ (ρ.bound i) (ξ.bound i) :=
    Fin.cases tu (Fin.cases fF (Fin.cases (generic_name_value Z ord γ e check read ng) (Fin.cases (check _ _ ca) (Fin.cases (check _ _ cl) (Fin.cases (check _ _ cs) (Fin.cases (check _ _ cu) (Fin.cases (check _ _ cv) (fun i => i.elim0))))))))
  have n := preserves_zfc_l ord Z γ
  exact (missedCode_sat_l (ip n) n.1 ξ).mp ((forcing_closed_truth_l zf ord γ
    missedCode_m missedCode_m_freeClosed ρ ξ vals).mp ⟨p,q,force⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
