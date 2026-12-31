import Formalizations.UniversalNull.SlopeRange
import Formalizations.UniversalNull.ExhaustiveMarginal
import Formalizations.UniversalNull.StateDigits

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)
variable (prof : Profile_d pairs w J h)
    (tab : Table_d M w A B T) (digits : StateDigits Z od b t w A T)
    (col : Column_d pairs w J G T x h)
    (pg' : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j))

include alg big emb pan tr ultra prof in
theoremₛ slope_total (n : Mesh Z hw) (xx : ent X a L) (yy : ent Y d L)
    (ww : ent W u L) (dis : BooleanZF.Meet_d pairs B S X Y z) (join : BooleanZF.Join_d pairs B S X Y W)
    (full : ∀ j, M.mem j J → Samples.Vote_d M F u j)
    (sl : SlopeBase_d pairs h H F n.val x a) (small : ¬ Frequent_d pairs H F n.val d) :
    ∃ K, M.mem K H ∧ ∀ D, M.mem D K → ∀ (dj : M.MemberSubset D J) (fd : fin D),
      Near (Average.total Z prof n dj fd) (votes Z hw F x fd * n) (size Z hw fd + size Z hw fd) := by
  obtain_dep ⟨U,uh,good⟩ := sl
  obtain_dep ⟨V,vh,poor⟩ := infrequent Z small ultra
  obtain_dep ⟨K,kh,ku,kv⟩ := tr.2.1.2.2.2 _ _ uh vh
  refine ⟨K,kh,?_⟩
  intro D dk dj fd
  obtain_dep ⟨P,sx⟩ := slice_exists Z F a D
  obtain_dep ⟨Q,sy⟩ := slice_exists Z F d D
  have sa : Slice_d M F u D D := fun j => ⟨fun m => ⟨m,full _ (dj _ m)⟩,And.left⟩
  obtain ⟨sep,un⟩ := split_slices Z alg big emb pan xx yy ww dis join dj sx sy sa
  have fp := slice_fin Z fd sx
  have fq := slice_fin Z fd sy
  have pj : M.MemberSubset P J := fun j z => dj j (slice_sub sx _ z)
  have qj : M.MemberSubset Q J := fun j z => dj j (slice_sub sy _ z)
  have small' := lt_of_not_ge (mt (rate_iff Z (F := F) (x := d) n fd).mpr (poor _ (kv _ dk)))
  rw [votes_eq Z hw fd sy] at small'
  have l := (slope_range Z hw prof n pj fp).mp (good _ (ku _ dk) _ sx)
  have lhs : Near (Average.total Z prof n pj fp) (n * votes Z hw F x fp) (size Z hw fd) :=
    (show Near (Average.total Z prof n pj fp) (n * votes Z hw F x fp) (size Z hw fp) from ⟨le_trans l.1 (le_add_of_nonneg_right (nonneg _)),l.2⟩).weaken
      ((size_le fp fd).mpr (inc Z (slice_sub sx)))
  have lo := total_le Z prof n qj fq
  rw [mul_comm] at lo
  have hi := mul_le_mul_of_nonneg_left (votes_le Z hw fq F x) (nonneg n)
  have rhs : Near (Average.total Z prof n qj fq) (n * votes Z hw F x fq) (size Z hw fd) :=
    ⟨le_trans (le_trans lo small'.le) (le_add_of_nonneg_left (nonneg _)),
      le_trans (le_trans hi small'.le) (le_add_of_nonneg_left (nonneg _))⟩
  rw [strip_union Z hw prof n pj qj dj fp fq fd sep un,mul_comm (votes Z hw F x fd),
    votes_add Z hw F x fp fq fd sep un,mul_add]
  exact lhs.add rhs

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
