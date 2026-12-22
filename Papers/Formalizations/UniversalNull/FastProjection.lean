import Formalizations.UniversalNull.FastLift
import Formalizations.UniversalNull.Preservation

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
open Support Insertion Compression
variable (alg : BooleanZF.Cba_d pairs A R z) (act : Action_d pairs A R G U)
variable (old : Old_d pairs A R z B)
variable (stable : ∀ x, M.mem x B → ∀ y, Moves_d pairs G x y → M.mem y B)
local_alias "meet" => BooleanZF.Meet_d pairs A R
local_alias "le" => alg.order.trans
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "both" => old.2.2.1
local_alias "base" => old.1
local_alias "pos" => fun x => M.mem x A ∧ x ≠ z

include alg act in
theoremₛ fixed_meet (hx : M.mem x U) (hy : M.mem y U) (cut : meet x y d) : M.mem d U := by
  obtain_dep ⟨xa,fixX⟩ := (act.2.2.2.2 x).mp hx
  obtain_dep ⟨ya,fixY⟩ := (act.2.2.2.2 y).mp hy
  refine (act.2.2.2.2 d).mpr ⟨cut.1,?_⟩
  intro g hg
  obtain_dep ⟨bij,mv⟩ := act.1 g hg
  obtain_dep ⟨s,hs,ds⟩ := bij.1.1.2.2 d cut.1
  obtain_dep ⟨t,ht,td⟩ := bij.2 d cut.1
  obtain_dep ⟨dx,dy⟩ := (bounds) cut
  have sd := (cut.2 s hs).mpr ⟨(mv d x s x ds (fixX g hg)).mp dx,
    (mv d y s y ds (fixY g hg)).mp dy⟩
  have td' := (cut.2 t ht).mpr ⟨(mv t x d x td (fixX g hg)).mpr dx,
    (mv t y d y td (fixY g hg)).mpr dy⟩
  exact (alg.order.antisymm s d hs cut.1 sd ((mv t d d s td ds).mp td')) ▸ ds

include alg old in
theoremₛ projected_meet (hv : M.mem v A) (proj : Ceiling_d M R B v u)
    (hr : M.mem r B) (nz : r ≠ z) (ru : ent r u R)
    (cut : meet r v t) : t ≠ z := by
  intro eq
  have ra := (base) r hr
  obtain_dep ⟨n,neg⟩ := alg.imp r z ra alg.bot_mem
  have vn := (neg.adjoint_l pairs alg.order hv
    (BooleanZF.meet_comm_d pairs cut)).mpr (eq ▸ alg.order.refl z alg.bot_mem)
  have un := (proj.2 n (old.2.2.2 r hr n neg)).mpr vn
  exact nz (alg.toBoolean_d.disjoint_l pairs ra ra neg (alg.order.refl r ra)
    ((le) r u n ra ((base) u proj.1) neg.1 ru un))

include alg in
theoremₛ positive_above (ht : M.mem t A) (nz : t ≠ z) (tu : ent t u R) : u ≠ z := by
  intro eq
  exact nz (alg.order.antisymm t z ht alg.bot_mem (eq ▸ tu) (alg.bot_le t ht))

include alg act old stable in
theoremₛ normalize_rect (hq : M.mem q B) (hv : M.mem v U) (cut : meet q v d) (nd : d ≠ z) :
    ∃ y, M.mem y B ∧ y ≠ z ∧ ent y q R ∧
      ∀ r, M.mem r B → r ≠ z → ent r y R → ∃ t, meet r v t ∧ t ≠ z := by
  obtain_dep ⟨u,proj,_,vu⟩ := fixed_ceiling Z alg act old stable hv
  have qa := (base) q hq
  have ua := (base) u proj.1
  have va := ((act.2.2.2.2 v).mp hv).1
  obtain_dep ⟨y,sy⟩ := alg.meet q u qa ua
  obtain_dep ⟨yq,yu⟩ := (bounds) sy
  obtain_dep ⟨dq,dv⟩ := (bounds) cut
  have dy := (sy.2 d cut.1).mpr ⟨dq,(le) d v u cut.1 va ua dv vu⟩
  refine ⟨y,(both) q hq u proj.1 y sy,positive_above Z alg cut.1 nd dy,yq,?_⟩
  intro r hr nr ry
  have ra := (base) r hr
  obtain_dep ⟨t,rt⟩ := alg.meet r v ra va
  exact ⟨t,rt,projected_meet Z alg old va proj hr nr ((le) r y u ra sy.1 ua ry yu) rt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
