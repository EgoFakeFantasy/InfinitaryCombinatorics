import Formalizations.UniversalNull.MatrixTarget
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic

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

include ord gen chk gs in
theoremₛ generic_name_value (ng : Gname_d (M := M) B b g) : Qval_d M B R B Ω g G' := by
  obtain_dep ⟨Y,gy⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
  have eq := (ez).1.eq_of_same_members Y G' fun y =>
    (gname_value_l zf ord gen ng gy ι chk y).trans (gs y).symm
  exact eq ▸ gy

include ord gen gb chk gs in
theoremₛ no_sampler (bad : ¬FoundSampler_d (ip ez) G' (ι H) (ι c) (ι T) (ι j) (ι w)) :
    ∃ p, Ω p ∧ ∀ Γ, ∀ γ : Generic_d M B R B Γ, Γ p →
      ∀ e : M.Domain → (Ext Γ).Domain, (∀ x t, Check_d M b x t → Qval_d M B R B Γ t (e x)) →
      ∀ G, (∀ y, (Ext Γ).mem y G ↔ ∃ q, Γ q ∧ e q = y) →
      ¬ FoundSampler_d (ip (preserves_zfc_l ord Z γ)) G (e H) (e c) (e T) (e j) (e w) := by
  have hb := (gen.proper b gb).1
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hb H
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb T
  obtain_dep ⟨u,cu,_⟩ := zf_check_l M zf hb j
  obtain_dep ⟨v,cv,_⟩ := zf_check_l M zf hb w
  let ρ : Env M 6 := ⟨Surface.sp_cons g (Surface.sp_cons a (Surface.sp_cons l (Surface.sp_cons s (Surface.sp_cons u (Surface.sp_cons v (Fin.elim0)))))),fun _ => B⟩
  let η : Env (Ext Ω) 6 := ⟨Surface.sp_cons G' (Surface.sp_cons (ι H) (Surface.sp_cons (ι c) (Surface.sp_cons (ι T) (Surface.sp_cons (ι j) (Surface.sp_cons (ι w) (Fin.elim0)))))),fun _ => G'⟩
  have val : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases (generic_name_value Z ord gen ι chk gs ng) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ cv) (fun i => i.elim0))))))
  have miss := (Formula.satisfies_neg_iff η foundSampler_m).mpr (fun yes =>
    bad ((foundSampler_sat_l (ip ez) (ez).1 η).mp yes))
  obtain_dep ⟨p,gp,force⟩ := (forcing_closed_truth_l zf ord gen (.neg foundSampler_m)
    foundSampler_m_freeClosed ρ η val).mpr miss
  refine ⟨p,gp,?_⟩
  intro Γ γ q e check G read
  let ξ : Env (Ext Γ) 6 := ⟨Surface.sp_cons G (Surface.sp_cons (e H) (Surface.sp_cons (e c) (Surface.sp_cons (e T) (Surface.sp_cons (e j) (Surface.sp_cons (e w) (Fin.elim0)))))),fun _ => G⟩
  have vals : ∀ i, Qval_d M B R B Γ (ρ.bound i) (ξ.bound i) :=
    Fin.cases (generic_name_value Z ord γ e check read ng) (Fin.cases (check _ _ ca) (Fin.cases (check _ _ cl) (Fin.cases (check _ _ cs) (Fin.cases (check _ _ cu) (Fin.cases (check _ _ cv) (fun i => i.elim0))))))
  have deny := (forcing_closed_truth_l zf ord γ (.neg foundSampler_m)
    foundSampler_m_freeClosed ρ ξ vals).mp ⟨p,q,force⟩
  have n := preserves_zfc_l ord Z γ
  exact fun yes => (Formula.satisfies_neg_iff ξ foundSampler_m).mp deny
    ((foundSampler_sat_l (ip n) n.1 ξ).mpr yes)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
