import Formalizations.UniversalNull.RestorePins
import Formalizations.UniversalNull.ShrinkBox

/-! In the absence of a decision respecting the enlarged set of pins,
make the opposite decision on a chosen terminal, without disturbing
the remaining terminals. The old induction hypothesis is used below
the repainted condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fam : Family_d pairs w P X F)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
variable {τ : M.Domain}
    (fe : fin E) (index : TapeIndex_d M w E J)
    (single : UnaryBook_d pairs w P F π) (many : TensorBook_d pairs w P E J F π τ)
    (group : JointAction_d pairs w P X τ B R b A T C D V F G ψ)
    (hy : M.mem Y D) (inv : ∀ h, M.mem h G → ent Y Y h)
local_alias "lab" => Forest.Label_d M
variable (row : CellRow_d pairs w P E Q)
    (edge : ent c O Q) (hk : M.mem k w) (hn : M.mem n w) (cell : KeyTube_d pairs w P k n d O)
    (other : M.MemberSubset N E) (new : ¬ M.mem c N)
    (ins : ∀ x, M.mem x H ↔ M.mem x N ∨ x = c)
variable {O' : M.Domain}
    (box : TrackBox_d M w P J Q U) (cu : Clopen_d M w P U)
    (hm : M.mem m w) (nm : M.MemberSubset n m) (dv : Agree_d M n d v)
    (subcell : KeyTube_d pairs w P k m v O') (sub : Subregion_d M w P J c U O' I)
    (hl : M.mem l w)
    (away : ∀ j A, ent j A Q → ∀ y, M.mem y A → ∀ x, M.mem x P → ¬ Unary_d pairs w l x y)
    (stay : ∀ j x, M.mem j w → M.mem x P → j ≠ l → (j = k → ¬ Agree_d M n d x) →
      Point_d M f j x j x)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ResetPins_d / resetPins_m (w P K Q B R b Y U N) in M using I₀ :=
  ⟪∀ i, ∀ p ∈ B, pins_sat_l(w,P,K,Q,N,p) → ∀ q ∈ B, entry_sat_l(q,p,R) →
    forceSide_sat_l(B,R,b,w,Y,U,q,i) →
    ∃ r ∈ B, entry_sat_l(r,p,R) ∧ pins_sat_l(w,P,K,Q,N,r) ∧ forceSide_sat_l(B,R,b,w,Y,U,r,i)⟫

variable (ih : ResetPins_d pairs w P K Q B R b Y U N)
    (hp : M.mem p B) (base : Pins_d pairs w P K Q H p)
    (no : ¬ ∃ q, M.mem q B ∧ ent q p R ∧ Pins_d pairs w P K Q H q ∧ ForceSide_d M B R b w Y U q i)
    (rev : M.mem w j ↔ ¬ M.mem w i)

include enum onto hw py sys ord top names pool step reg fam labels great fe index single many group hy inv row edge hk hn cell new ins box cu hm nm dv subcell sub
  ih hp base no rev in
theoremₛ pin_step (hq : M.mem q B) (qp : ent q p R) (pins : Pins_d pairs w P K Q N q)
    (he : M.mem e K) (hv : M.mem v P) (old : ConstantOn_d M P k m v q e) :
    ∃ u, M.mem u B ∧ ent u q R ∧ Pins_d pairs w P K Q N u ∧ ForceSide_d M B R b w Y I u j ∧
      ∀ x, M.mem x P → Agree_d M n d x → ¬ Agree_d M m v x → ∀ y, lab q k x y → lab u k x y := by
  obtain_dep ⟨r,hr,rp,pinned,put,keep⟩ := repaint Z hw py sys row edge hk hn cell new ins
    hp hq qp base pins he hv dv (old v hv (agree_self m v))
  obtain_dep ⟨s,hs,sr,neg⟩ := opposite_side ord hr rev
    (fun side => no ⟨r,hr,rp,pinned,side⟩)
  obtain_dep ⟨u,hu,ur,cols,side⟩ := ih j r hr
    (fun x h => pinned x ((ins x).mpr (.inl h))) s hs sr neg
  obtain_dep ⟨_,a₀,ha₀,lq⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨_,a₁,ha₁,lu⟩ := (sys.2.1 u).mp hu
  obtain_dep ⟨t₀,ht₀,qt,ut⟩ := join_nat Z hw ha₀ ha₁
  obtain_dep ⟨t₁,ht₁,kt,tt⟩ := above_two Z hw hk ht₀
  obtain_dep ⟨l,hl,tl,away⟩ := free_key Z hw py fe row ht₁
  have kl : k ≠ l := fun eq => KP.mem_irrefl_d kp l (tl l (eq ▸ kt))
  have out : ¬ M.mem l t₀ := fun h => KP.mem_irrefl_d kp l
    (tl l (((hw.isOrdinal kp).mem ht₁).transitive t₀ tt l h))
  obtain_dep ⟨f,hf,carry,evac,stay⟩ := shrink_cell Z hw py sys.1 fam hk hl kl hn hm nm dv
  obtain_dep ⟨s',hs',mv,opp⟩ := shrink_side Z enum onto hw py ord top names pool step reg fe index
    single many group hy inv row edge hk hn cell box cu hm nm dv subcell sub away stay hf carry hu side
  obtain_dep ⟨r',hr',rq,rs',pins',same⟩ := restore_pins Z hw py sys labels great row edge hk hn cell
    new hm hl away stay hq hs' old put keep ur cols (lq.1 l hl (fun h => out (qt l h)))
    (lu.1 l hl (fun h => out (ut l h))) carry evac mv
  exact ⟨r',hr',rq,pins',side_down ord hs' hr' rs' opp,same⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
