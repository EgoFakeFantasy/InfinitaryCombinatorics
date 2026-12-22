import Formalizations.UniversalNull.FilterCells

/-! Recover the actual point of a specified random filter inside the extension by its completed two-step filter. -/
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
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
variable (part : PositivePart_d M D V z I J)
    {Γ₀ : (Ext).Domain → Prop} (gg : Generic_d Ext A' T' A' Γ₀)
local_alias "atB" => extension_l M zf B R B
local_alias "chosen" => InputFilter Z B R D Ω Γ₀
local_alias "nextExt" => extension_l M zf I J I chosen
local_alias "nextOrd" => part_order Z alg (fun _ h => h) part
variable {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    (names : FactorNames_d M B R A T t)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (e : M.Domain → N₂.Domain)

include Z big reg in
theoremₛ same_completed {τ₀ : M.Domain → Prop} (g : Generic_d M C S C σ₀)
    (h : Generic_d M C S C τ₀)
    (same : ∀ Y, (M.mem Y D ∧ ∃ x, σ₀ x ∧ M.mem x Y) ↔
      M.mem Y D ∧ ∃ x, τ₀ x ∧ M.mem x Y) : σ₀ = τ₀ := by
  funext p
  apply propext
  by_cases hp : M.mem p C
  · obtain_dep ⟨Y,op,py,min⟩ := ropen_condition_l zf big hp (proper Z hp)
    have mem := (reg.1 _).mpr op
    have eq := same Y
    rw [ropen_condition_hit_l zf big hp (proper Z hp) py min g,
      ropen_condition_hit_l zf big hp (proper Z hp) py min h] at eq
    exact ⟨fun gp => (eq.mp ⟨mem,gp⟩).2,fun gp => (eq.mpr ⟨mem,gp⟩).2⟩
  exact iff_of_false (fun h => hp (g.proper _ h).1) (fun e => hp (h.proper _ e).1)

include Z Z₂ ord step big gen va vt gb chk names gc onto random in
theoremₛ factor_given
    (first : First_generic_d M B R σ₀ = Ω)
    (second : ∀ s, Γ₀ s ↔ Second_generic_d M zf B R B Ω σ₀ A' T' s)
    (iso : Miso_over_d (extension_l M zf C S C σ₀) N₂ (Gval_d M C S C σ₀)
      (fun x y => e x = y))
    (nat' : (Ext).IsOmega (ι w)) :
    ∃ κ : (Ext).Domain → N₂.Domain, Function.Injective κ ∧
      (∀ a y, N₂.mem y (κ a) ↔ ∃ x, (Ext).mem x a ∧ κ x = y) ∧
      (∀ x, κ (ι x) = e x) ∧ ∃ y, N₂.MemberSubset y (κ (ι w)) ∧ Follows κ (ι w) Γ₀ y := by
  subst Ω
  obtain_dep ⟨j,cj,_,_,Q,L,vq,vl,gg',κ,ki,ka,over,G,read⟩ :=
    factor_bridge Z ord names step big gc e enum onto iso
  obtain rfl := qval_unique_l va vq
  obtain rfl := qval_unique_l vt vl
  obtain_dep ⟨y,sub,hit⟩ := random_tree_point ez Z₂ κ ki ka nat' random gg' read
  refine ⟨κ,ki,ka,?_,y,sub,?_⟩
  · intro x
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf step.base x
    rw [qval_unique_l (chk x s cs) (cj x s cs)]
    exact over x
  intro s gs m hm
  obtain_dep ⟨n,hn,rfl⟩ := (ka _ _).mp hm
  obtain_dep ⟨a,ha,ya⟩ := hit s ((second s).mp gs) _ hn
  exact ⟨κ a,(image_member_l κ ki ka).mpr ha,ya⟩

include stage gen va vt gb chk onto random part gg in
theoremₛ input_bridge (nat' : (Ext).IsOmega (ι w)) :
    ∃ κ : (Ext).Domain → (nextExt).Domain, Function.Injective κ ∧
      (∀ a y, (nextExt).mem y (κ a) ↔ ∃ x, (Ext).mem x a ∧ κ x = y) ∧
      (∀ x t, Check_d M C x t → Qval_d M I J I chosen t (κ (ι x))) ∧
      ∃ y, (nextExt).MemberSubset y (κ (ι w)) ∧ Follows κ (ι w) Γ₀ y := by
  have g := input_generic Z gen va vt gb stage part gg
  obtain_dep ⟨od,_,_,_,_,nm,_,st,oc,_,hc,top,_,_,_,ro,ba,_⟩ := stage
  have oi := part_order Z ba (fun _ h => h) part
  obtain ⟨_,hh,high⟩ := positive_opens Z hc ro ba part.1
  obtain_dep ⟨i,gi⟩ := g.inhabited
  have gt := g.upward i C gi hh ((part.2 _ _).mpr ⟨(g.proper _ gi).1,hh,high _ (g.proper _ gi).1⟩)
  obtain_dep ⟨j,cj,_,_⟩ := check_map_l oi zf g gt
  obtain_dep ⟨σ₀,gc,read,iso⟩ := open_stage_ground Z ba part oc ro hc top g gt j cj
  obtain ⟨comp,fst,snd⟩ := two_step_compose_l od zf gen st oc gb va vt gg
  have eq := same_completed Z oc ro gc comp
    (fun Y => (read Y).symm.trans (input_filter_iff Z ro Y))
  subst σ₀
  obtain_dep ⟨κ,ki,ka,over,hit⟩ := factor_given Z od st oc gen va vt gb ι chk enum onto
    random comp nm (preserves_zfc_l oi Z g) j (funext fun _ => propext (fst _)) snd iso nat'
  exact ⟨κ,ki,ka,fun x s cs => (over x).symm ▸ cj x s cs,hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
