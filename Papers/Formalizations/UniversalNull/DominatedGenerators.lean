import Formalizations.UniversalNull.MonotoneAlgebra
import Formalizations.UniversalNull.DominatedPrices

/-! Testing domination on a generating Boolean algebra. Only the dominating probability is assumed exhaustive. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
variable (dy : BooleanDynkin_d pairs B S z P) (ha : M.mem a B)
local_alias "cupB" => BooleanZF.Join_d pairs B S
open Samples.Pricing Samples.Average Samples.Mesh Forest Insertion Samples.Disintegration
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)
    (pa : AdditivePrices Z Z id w B S z f) (pb : AdditivePrices Z Z id w B S z g)
    (da : ∀ x, M.mem x B → PriceBound M f σ x) (db : ∀ x, M.mem x B → PriceBound M g σ x)
local_alias "good" => PriceBound M f g

include hw alg pr exh pa pb db in
theoremₛ bound_complement (sub : M.MemberSubset E B) (dir : Rising_d M E S)
    (sup : supB E x) (nx : negB x a) (full : ∀ t, supB B t → good t)
    (bd : ∀ y, M.mem y E → ∀ l, negB y l → good l) : good a := by
  by_cases inh : ∃ y, M.mem y E
  swap
  · apply full
    refine ⟨nx.1,?_,fun _ _ h => h _ nx.1⟩
    intro t ht
    apply (nx.2 t ht).mpr
    intro v m
    exact alg.order.trans _ _ _ m.1 sup.1 alg.bot_mem (meet_bounds_d pairs alg.order m).2
      (sup.2.2 _ alg.bot_mem (fun _ h => (inh ⟨_,h⟩).elim))
  intro r s ar as'
  have hr := pa.2.1 _ _ ar
  have hs := pb.2.1 _ _ as'
  apply from_error hr hs (1+(1+1)+1+(1+1)+1 : Mesh Z hw)
  intro n
  obtain_dep ⟨y,l,d,c,hy,ny,m,dc,small⟩ := directed_residue Z hw alg pr exh sub dir sup inh n
  have al := (alg.toBoolean_d.neg_order_l pairs sup.1 (sub _ hy) nx ny).mpr (sup.2.1 _ hy)
  obtain_dep ⟨v,av⟩ := alg.imp _ _ nx.1 alg.bot_mem
  have eq := alg.double_neg _ _ _ sup.1 nx av
  subst v
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d ny.1 nx.1 av
    (meet_comm_d pairs (meet_of_le_l pairs alg.order nx.1 ny.1 al)) (meet_comm_d pairs m)
  obtain_dep ⟨q,lq⟩ := pa.1 _ ny.1
  obtain_dep ⟨p,lp⟩ := pb.1 _ ny.1
  obtain_dep ⟨u,du⟩ := pb.1 _ m.1
  have hu := pb.2.1 _ _ du
  have hp := pb.2.1 _ _ lp
  have hq := pa.2.1 _ _ lq
  have lo := value_trans Z hr hq hp (additive_mono Z hw alg Z id hw pa nx.1 ny.1 ar lq al)
    (bd _ hy _ ny _ _ lq lp) hw
  have cheap := le_trans ((value_le hu (pr.2.1 _ _ dc).1).mp (db _ m.1 _ _ du dc) n)
    (add_le_add_left small 1)
  calc
    _ ≤ digit hp n + 1 := (value_le hr hp).mp lo n
    _ ≤ digit hs n + digit hu n + (1+1) + 1 :=
      add_le_add_left (sum_error hs hu hp (pb.2.2 _ _ _ _ _ _ as' du lp dis join) n).2 _
    _ ≤ digit hs n + (1+(1+1)+1) + (1+1) + 1 :=
      add_le_add_left (add_le_add_left (add_le_add_right cheap _) _) _
    _ = _ := by simp only [add_assoc]

variable (M : Structure.{u}) in
set_predicate CostBelow_d / costBelow_m (f g x) in M :=
  ⟪∀ r s, entry_sat_l(x,r,f) → entry_sat_l(x,s,g) → valueLE_sat_l(r,s)⟫

include hw alg pr exh pa pb da db in
theoremₛ dominated_generators (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (neg : NegClosed_d pairs B S z Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, supB B x → M.mem x Q)
    (bd : ∀ x, M.mem x Q → good x) (hx : M.mem x B) : good x := by
  obtainₛ P,cut := ⟪x ∈ B | costBelow_sat_l(f,g,x) ∧
    ∀ y, BooleanZF.imp_sat_l(B,S,x,z,y) → costBelow_sat_l(f,g,y)⟫ using pairs
  have qp : M.MemberSubset Q P := fun x h => (cut _).mpr
    ⟨sub _ h,bd _ h,fun _ n => bd _ (neg _ h _ n)⟩
  have up : UpField_d pairs B S z P := by
    refine ⟨fun _ h => ((cut _).mp h).1,fun t s => qp t (top t s),?_,?_⟩
    · intro y yp a ya
      obtain ⟨hy,lo,hi⟩ := (cut y).mp yp
      refine (cut a).mpr ⟨ya.1,hi _ ya,?_⟩
      intro v av
      obtain rfl := alg.double_neg _ _ _ hy ya av
      exact lo
    intro E ep dir t sup
    have eb : M.MemberSubset E B := fun _ h => ((cut _).mp (ep _ h)).1
    refine (cut _).mpr ⟨sup.1,?_,fun _ n => bound_complement Z hw alg pr exh pa pb db eb dir sup n
      (fun _ h => bd _ (top _ h)) (fun _ h => ((cut _).mp (ep _ h)).2.2)⟩
    intro r s tr ts
    apply dominated_prices Z hw alg pr exh pa da E eb dir t sup _ _ tr (pb.2.1 _ _ ts)
    intro y hy
    obtain_dep ⟨u,yu⟩ := pa.1 _ (eb _ hy)
    obtain_dep ⟨v,yv⟩ := pb.1 _ (eb _ hy)
    exact ⟨u,yu,value_trans Z (pa.2.1 _ _ yu) (pb.2.1 _ _ yv) (pb.2.1 _ _ ts)
      (((cut _).mp (ep _ hy)).2.1 _ _ yu yv)
      (additive_mono Z hw alg Z id hw pb (eb _ hy) sup.1 yv ts (sup.2.1 _ hy)) hw⟩
  obtain_dep ⟨H,old,qh,hp⟩ := monotone_algebra Z alg up qp closed neg
  exact ((cut _).mp (hp _ (gen _ old qh _ hx))).2.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
