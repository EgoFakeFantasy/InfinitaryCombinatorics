import Formalizations.UniversalNull.TwinSplit
import Formalizations.UniversalNull.CatalogueBounds

/-! A split in the quotient yields incompatible ground conditions whose projections have a common extension. This rules out the case where amalgamation merely identifies the copies. -/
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
variable (prep : Prepared pairs w a B R D S)
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)
open Forest RandomInput
variable (cat : Catalogue pairs a k c B D F L U)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (bk : Book_d M w P T) (hr : M.mem r w) (sr : M.SuccessorOf r j) (ij : M.mem o j)
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
open Insertion
variable (diff : MatrixApart_d M w c B R H) (dc : M.mem δ c) (ic : M.mem i c) (ne : δ ≠ i)
    (ri : ReadsIndex_d M w B R H s δ) (rj : ReadsIndex_d M w B R H t i)
    (same : SameRow_d M w F H δ s i t)
    (hs : M.mem s D) (ht : M.mem t D)

variable (M : Structure.{u}) in
set_predicate Fork_d / fork_m (s v R G) in M :=
  ⟪∃ p ∈ s, ∃ q ∈ s, ∃ x y, entry_sat_l(p,x,G) ∧ entry_sat_l(q,y,G) ∧
    (∃ z ∈ v, entry_sat_l(z,x,R) ∧ entry_sat_l(z,y,R)) ∧
    ¬∃ r ∈ s, entry_sat_l(r,p,R) ∧ entry_sat_l(r,q,R)⟫

include same in
theoremₛ copy_bits (copy : M.IsSetBijectionFromTo pairs I s t) (serial : SerialCopy_d M s R I F) :
    ∀ p q, ent p q I → ∀ n, M.mem n w → (RowBit_d M H δ n p ↔ RowBit_d M H i n q) := by
  intro p q pq
  obtain_dep ⟨x,px,qx⟩ := serial.1 p q pq
  exact same _ (copy.1.1.input_mem_of_pairMember pq) _ (copy.1.1.output_mem_of_pairMember pq) _ px qx

include prep low diff dc ic ne ri rj same hs ht in
theoremₛ petal_fork (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hv : M.mem v D) (hu : M.mem u D) (us : ent u s S) (ut : ent u t S)
    (tw : TwinProjection_d pairs s t u v R I G) (serial : SerialCopy_d M s R I F)
    (hp : M.mem p s) : Fork_d M s v R G := by
  obtain_dep ⟨V,rel⟩ := choose_restriction Z v R
  obtain_dep ⟨a,ha,pa⟩ := tw.2.1.2.2 _ hp
  obtain_dep ⟨Γ,bg,ga⟩ := internal_generic_l (prep.sys.restricted_order Z hv rel) enum onto ha
    (proper Z ha)
  have ap : Accepted M G Γ p := ⟨a,pa,ga⟩
  obtain_dep ⟨l,r,hl,hr,⟨x,lx,gx⟩,⟨y,ry,gy⟩,_,_,_,_,split⟩ :=
    twin_split Z prep hv rel bg hs ht hu us ut tw enum onto low diff dc ic ne ri rj
      (copy_bits Z same tw.1 serial) hp hp ap ap
  obtain_dep ⟨z,gz,zx,zy⟩ := bg.directed _ _ gx gy
  refine ⟨l,hl,r,hr,x,y,lx,ry,⟨z,(bg.proper _ gz).1,((rel _ _).mp zx).2.2,((rel _ _).mp zy).2.2⟩,?_⟩
  rintro ⟨m,hm,ml,mr⟩
  exact iff_not_self (split _ _ hm hm ml mr)

theoremₛ no_fork (onto : ∀ y, M.mem y v → ∃ p, M.mem p s ∧ ent p y G)
    (reflect : ∀ p q x y, ent p x G → ent q y G → ent x y R → ent p q R) :
    ¬ Fork_d M s v R G := by
  rintro ⟨p,_,q,_,x,y,px,qy,⟨z,hz,zx,zy⟩,bad⟩
  obtain_dep ⟨r,hr,rz⟩ := onto _ hz
  exact bad ⟨r,hr,reflect _ _ _ _ rz px zx,reflect _ _ _ _ rz qy zy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
