import Formalizations.UniversalNull.SelectSectionState

/-! The very same second name satisfies the section equation in each forcing extension. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
variable (cuts : DigitCuts_d pairs w A E o X x n.val V)
    (pan : Panel_d pairs B S z J F)
    (paid : Profile_d pairs w n.val h)
    (co : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
variable (integral : ConditionalValue Z ord b t w A E o X x Q y)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (price : Charge_d pairs w A E o σ)
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X x n V)
    (direct : Expected_d pairs w A E o σ X x s)
variable (nu : NamedCharge_d M w D R b C L c u)
    (out : TruthDigits_d M w D R b u C B Q)
    (hy : M.mem y C)

section
variable (M : Structure.{u})
set_predicate NamedSection_d / namedSection_m (w A E o C L c X D R b t u) in M :=
  ⟪∃ k a d z q l p x, check_sat_l(b,w,k) ∧ check_sat_l(b,A,a) ∧
     check_sat_l(b,E,d) ∧ check_sat_l(b,o,z) ∧ check_sat_l(b,C,q) ∧
     check_sat_l(b,L,l) ∧ check_sat_l(b,c,p) ∧ check_sat_l(b,X,x) ∧
     force_all_anchor_sat_l[⟨sectionStep_m,sectionStep_m_freeClosed⟩]
       (rowₛ[u,t,k,a,d,z,q,l,p,x],D,R,D)⟫
end

include hb top nt nu onto in
theoremₛ named_section (view : SectionView Z ord w b A E o X t u) :
    NamedSection_d M w A E o C L c X D R b t u := by
  let args := sectionArgs M w A E o C L c X
  obtain_dep ⟨ρ,checks,nm⟩ := check_env_l zf hb args
  refine ⟨ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,ρ.bound 6,ρ.bound 7,
    checks 0,checks 1,checks 2,checks 3,checks 4,checks 5,checks 6,checks 7,?_⟩
  intro p hp ne
  refine (forces_env_l Z.1 sectionStep_m sectionStep_m_freeClosed ((ρ.push t).push u) _ ?same p).mp ?main
  case same =>
    iterate 10 refine Fin.cases rfl ?_
    exact fun i => i.elim0
  · apply forces_countable_l ord zf enum onto sectionStep_m sectionStep_m_freeClosed ((ρ.push t).push u)
      (Fin.cases nu.1 (Fin.cases nt.1 (fun i => nm (.bound i)))) hp ne
    intro Γ gs gp η val
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
    let ξ : Env (atD Γ) 8 := ⟨e ∘ args,η.free⟩
    have eq : η = (ξ.push (η.bound 1)).push (η.bound 0) := by
      have eq' : η.bound = ((ξ.push (η.bound 1)).push (η.bound 0)).bound :=
        funext (Fin.cases rfl (Fin.cases rfl (fun i =>
          qval_unique_l (val i.succ.succ) (chk _ _ (checks i)))))
      exact congrArg (fun f => (⟨f,η.free⟩ : Env (atD Γ) 10)) eq'
    have fin := view Γ gs e chk inj full _ _ (val 1) (val 0)
    have ch := read_charge Z ord gs hb top e chk nu (val 0)
    rw [eq]
    exact (sectionStep_sat_l (interp (ezD gs)) (ezD gs).1 _).mpr ⟨ch,fin⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
