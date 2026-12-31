import Formalizations.UniversalNull.PanelMarks
import Formalizations.UniversalNull.LocalContinuity

/-! A single voter extending the principal regular open pays all digits decided at a condition. A positive actual digit yields a condition forcing a hit. -/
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

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open RandomInput Compression
variable (truth : TruthDigits_d M w D R b t A B T)
    (ct : ContinuousName Z ord w b A E t)

include hw alg ord reg in
theoremₛ deciding_voter (hp : M.mem p D) :
    ∃ U, State_d pairs B S z U ∧ ∀ Y, M.mem Y B → M.mem p Y → M.mem Y U := by
  obtain_dep ⟨W,op,pw,min⟩ := ropen_condition_l zf ord hp (proper Z hp)
  have wb := (reg.1 _).mpr op
  obtain_dep ⟨U,st,wu⟩ := state_through Z hw ((boolean_iff Z).mpr alg.toBoolean_d).1 wb
    (fun eq => reg.2.1 p (eq ▸ pw))
  exact ⟨U,st,fun Y yb py => st.2.1 _ wu _ yb
    ((reg.2.2 _ _).mpr ⟨wb,yb,min _ ((reg.1 _).mp yb) py⟩)⟩

include hw ord reg onto hb top nt truth in
theoremₛ pay_decisions (st : State_d pairs B S z U)
    (ext : ∀ Y, M.mem Y B → M.mem p Y → M.mem Y U)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (one : ∀ a, M.mem a J → ent a U F) (hj : M.mem j J)
    (panel : PanelValue pairs w D R b B J F H A E o t σ) : PaysMarks_d M w T p σ := by
  intro x r xr n hn k hk Y mark py l nl
  have hx := panel.1.1.choose_spec.2.input_mem_of_pairMember xr
  have yu := ext Y (mark_mem truth.1 hx hn hk mark) py
  obtain_dep ⟨Q,d,d₁,read,eq⟩ := panel_read Z hw tr ultra one hj panel xr
  have nk := recorded_digit Z ord reg enum onto hb top nt st hx truth d₁ hn hk mark yu read
  exact ⟨eq.2 _ _ _ nk nl,eq.1 _ _ _ nl nk⟩

include Z ord reg onto hb top nt truth in
theoremₛ mark_payment (live : Live_d M w A o z T) (ax : M.mem x A) (nz : x ≠ o) :
    ∃ p, M.mem p D ∧ ChargeAt_d M D R b t x p := by
  obtain_dep ⟨n,hn,k,hk,pos,Y,my,ne⟩ := live x ax nz
  obtain_dep ⟨p,py⟩ := nonempty_open Z reg ne
  have hp := (((reg.1 _).mp (mark_mem truth.1 ax hn hk my)).1 _ py).1
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨v,vv⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  obtain_dep ⟨r,xr,nk⟩ := (read_true_digit Z ord gs hb top truth e chk inj full vv ax hn hk my).mpr ⟨p,gp,py⟩
  obtain_dep ⟨i,ik⟩ := pos
  obtain_dep ⟨q,gq,paid⟩ := (charge_hit_truth Z ord gs hb e chk x vv).mpr
    ⟨r,xr,e n,e k,nk,e i,(image_member_l e inj full).mpr ik⟩
  exact ⟨q,(gs.proper _ gq).1,paid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
