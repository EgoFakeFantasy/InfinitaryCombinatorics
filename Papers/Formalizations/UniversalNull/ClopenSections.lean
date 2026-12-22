import Formalizations.UniversalNull.PrincipalSections
import Formalizations.UniversalNull.RandomPrincipal
import Formalizations.UniversalNull.RejectedSlots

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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v

include Z hw py stage gen va vt gb vp chk inj all onto in
theoremₛ clopen_hits (nat : (Ext).IsOmega (ι w)) (random : rand) (ci : ent U i Ψ)
    (pos : ∃ x, M.mem x U) (exU : ex U U') (s' : (Ext).Domain) :
    hit i s' ↔ (Ext).mem s' A' ∧ Almost_d tar (ι w) P' s' U' := by
  obtain_dep ⟨x,slot,pr⟩ := stage_slot Z hw py enum onto stage ci pos
  obtain_dep ⟨ord,_,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,_,_,ev,_⟩ := stage
  obtain_dep ⟨s,u,xs,vu,hu,eu⟩ := slot_value Z ord top names step gen va vp gb ι chk inj all ev.1 slot
  have eq := (ez).1.eq_of_same_members u U' (fun y => (eu y).trans (exU y).symm)
  subst u
  obtain_dep ⟨Y,op,inY,low⟩ := ropen_condition_l (ZFC.models_zf_l ez) random.2.2.1 hu (proper ez hu)
  have pr' : Rpr_d A' T' A' U' Y := ⟨op,inY,low⟩
  exact (principal_hits Z ord step big reg gen va vt gb random.2.2.1 pr xs gb vu pr' s').trans
    (random_principal ez nat random pr' s')

include Z ord gen chk in
theoremₛ clopen_name_graph (J : (Ext).Domain) (hb : M.mem b B) (Q : M.Domain) :
    ∃ L, ∀ U, M.mem U Q → ((Ext).mem (ι U) J ↔ ∃ p, Ω p ∧ ent p U L) := by
  obtain_dep ⟨a,_,va⟩ := value_name_l J
  obtainₛ F,un := ⟪B ∪ Q⟫
  obtainₛ L,gr,read := ⟪p,U ∈ F | p ∈ B ∧ U ∈ Q ∧
    ∃ v, check_sat_l(b,U,v) ∧ mem_force_sat_l(B,R,B,p,v,a)⟫ using pairs
  refine ⟨L,?_⟩
  intro U hU
  constructor
  · intro uj
    obtain_dep ⟨v,cv,_⟩ := zf_check_l M zf hb U
    obtain_dep ⟨p,gp,force⟩ := (qval_mem_forcing_l ord zf gen (chk _ _ cv) va).mpr uj
    have hp := (gen.proper _ gp).1
    exact ⟨p,gp,(read p U).mpr ⟨(un _).mpr (.inl hp),(un _).mpr (.inr hU),hp,hU,v,cv,force⟩⟩
  rintro ⟨p,gp,pu⟩
  obtain_dep ⟨_,_,_,_,v,cv,force⟩ := (read p U).mp pu
  exact (qval_mem_forcing_l ord zf gen (chk _ _ cv) va).mp ⟨p,gp,force⟩

include Z ord gen chk inj all in
theoremₛ open_name_graph (hb : M.mem b B) (O' : (Ext).Domain) :
    ∃ L, ∀ U, Clopen_d M w P U → ∀ u', ex U u' →
      ((Ext).MemberSubset u' O' ↔ ∃ p, Ω p ∧ ent p U L) := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  have nz : (Ext).Models ZFC := ez
  let w' := ι w
  let Q' := ι Q
  obtainₛ I,read := ⟪v ∈ Q' | ∃ d, RandomInput.expand_sat_l(w',P',v,d) ∧ d ⊆ O'⟫
  obtain_dep ⟨L,law⟩ := clopen_name_graph Z ord gen ι chk I hb Q
  refine ⟨L,?_⟩
  intro U cl u' exp
  have h := (pq _).mpr cl.1
  rw [← law U h,read,and_iff_right ((mem').mpr h)]
  refine ⟨fun a => ⟨u',exp,a⟩,?_⟩
  rintro ⟨d,ed,sub⟩
  exact fun x hx => sub x ((ed x).mpr ((exp x).mp hx))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
