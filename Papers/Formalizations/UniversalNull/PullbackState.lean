import Formalizations.UniversalNull.TwoTranslates
import Formalizations.UniversalNull.CheckedState
import Formalizations.UniversalNull.SampleMixture

/-! Pull the generic filter back along every translated map. The
algebra of checked elements is used only with its finite operations. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

variable (M : Structure.{u}) in
set_predicate Preimage_d / preimage_m (A h X W) in M :=
  ⟪∀ a, a ∈ W ↔ a ∈ A ∧ ∃ x ∈ X, entry_sat_l(a,x,h)⟫

variable {N : Structure.{u}} (L₀ : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
local_alias "target" => kpair_interpretation_l N (And.left L₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L₀)))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) L₀.1
local_alias "member" => image_member_l e inj full
variable {Ω : M.Domain → Prop} {Γ : N.Domain}
  (read : ∀ v, N.mem v Γ ↔ ∃ x, Ω x ∧ e x = v)
include L₀ inj full read

theoremₛ preimage_hit (fn : M.IsSetFunctionFromTo pairs h A B)
    {W : N.Domain} (cut : Preimage_d N (e A) (e h) Γ W) (ax : ent a x h) :
    N.mem (e a) W ↔ Ω x := by
  refine ⟨fun ha => ?_,fun gx => (cut _).mpr ⟨(member).mpr (fn.input_mem_of_pairMember ax),
    e x,(read _).mpr ⟨x,gx,rfl⟩,(edge a x h).mp ax⟩⟩
  obtain_dep ⟨_,v,hv,av⟩ := (cut _).mp ha
  obtain_dep ⟨y,gy,rfl⟩ := (read v).mp hv
  exact (fn.1.2 a y x ((edge a y h).mpr av) ax) ▸ gy

theoremₛ preimage_state (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (part : PositivePart_d M B S z D V)
    (gen : Generic_d M D V D Ω) (agree : Agreement_d pairs A R B S z U U h)
    {W : N.Domain} (cut : Preimage_d N (e A) (e h) Γ W) :
    State_d target (e A) (e R) (e z) W := by
  have hit {a x} (ax : ent a x h) := preimage_hit Z L₀ e inj full read agree.1 cut ax
  have alg := checked_algebra Z L₀ e inj full left
  have sub : N.MemberSubset W (e A) := fun x hx => ((cut x).mp hx).1
  have zero : ¬ N.mem (e z) W := fun hz => (old_hit part gen ((hit agree.2.1).mp hz)).2 rfl
  have meets v (hv : N.mem v (e A)) t (ht : N.mem t (e A)) m
      (meet : BooleanZF.Meet_d target (e A) (e R) v t m) :
      N.mem m W ↔ N.mem v W ∧ N.mem t W := by
    obtain_dep ⟨a,ha,rfl⟩ := (full A v).mp hv
    obtain_dep ⟨b,hb,rfl⟩ := (full A t).mp ht
    obtain_dep ⟨d,md⟩ := left.meet a b ha hb
    obtain_dep ⟨x,hx,ax⟩ := agree.1.2.2 a ha
    obtain_dep ⟨y,hy,by'⟩ := agree.1.2.2 b hb
    obtain_dep ⟨c,_,dc⟩ := agree.1.2.2 d md.1
    have eq := (checked_meet Z L₀ e inj full md).unique_l target (Birth.order L₀ alg) meet
    subst m
    exact (hit dc).trans ((hit_meet Z right part gen hx hy
      (agree.2.2.1 a b d x y c ax by' dc md)).trans (and_congr (hit ax).symm (hit by').symm))
  have negs v (hv : N.mem v (e A)) n (neg : BooleanZF.Imp_d target (e A) (e R) v (e z) n) :
      N.mem n W ↔ ¬ N.mem v W := by
    obtain_dep ⟨a,ha,rfl⟩ := (full A v).mp hv
    obtain_dep ⟨d,nd⟩ := left.imp a z ha left.bot_mem
    obtain_dep ⟨x,hx,ax⟩ := agree.1.2.2 a ha
    obtain_dep ⟨y,_,dy⟩ := agree.1.2.2 d nd.1
    have eq := (checked_imp Z L₀ e inj full left ha nd).unique_l target (Birth.order L₀ alg) neg
    subst n
    exact (hit dy).trans ((hit_neg Z right part gen hx
      (agree.2.2.2.1 a d x y ax dy nd)).trans (not_congr (hit ax).symm))
  refine ⟨⟨sub,zero,?_,?_⟩,?_,meets,negs⟩
  · obtain_dep ⟨n,neg⟩ := alg.2.2.2.2.2.2 (e z) ((member).mpr left.bot_mem)
    exact ⟨n,(negs _ ((member).mpr left.bot_mem) n neg).mpr zero⟩
  · intro v hv t ht
    obtain_dep ⟨d,md⟩ := alg.2.2.2.2.2.1 v (sub v hv) t (sub t ht)
    exact ⟨d,(meets v (sub v hv) t (sub t ht) d md).mpr ⟨hv,ht⟩,
      BooleanZF.meet_bounds_d target (Birth.order L₀ alg) md⟩
  intro v hv t ht vt
  exact ((meets v (sub v hv) t ht v
    (BooleanZF.meet_of_le_l target (Birth.order L₀ alg) (sub v hv) ht vt)).mp hv).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
