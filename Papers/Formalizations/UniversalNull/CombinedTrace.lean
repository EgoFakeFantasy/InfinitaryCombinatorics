import Formalizations.UniversalNull.TraceVisits
import Formalizations.UniversalNull.TraceSeries
import Formalizations.UniversalNull.PreparationFamily

/-! Null traces in the combined extension from joint cuts with unbounded
depths. The family of null sets and the family of points are both arbitrary
objects of that extension. -/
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput

include prep gen gb chk full inj py in
theoremₛ combined_trace (inf : M.IsInfiniteCardinal pairs w k) (cc : Ccc_d M pairs k B R B)
    (bk : Book_d M w P T) (marks : TraceMarks_d pairs w a k T D R S)
    {P' : (target).Domain} (py' : (target).IsPowerSetOf P' (ι w)) :
    Trace_d (pairing ez) (ι w) P' (ι a) (ι k) := by
  intro F size null U cover small
  have hw := prep.omega
  have law := checked_law Z ez ι inj full hw py
  have sub : (target).MemberSubset U P' := by
    intro x hx
    obtain_dep ⟨X,hX,xX⟩ := cover x hx
    exact (null X hX).1 x xX
  obtain_dep ⟨I,sm,keys⟩ := key_space Z hw py prep.inf bk
  obtain_dep ⟨Y,growing,cov⟩ := layer_table ez law.1 ((law.2 P' py').1) size null cover
    (ι I) (image_keys Z ez ι full keys) (fun _ hi _ cl cost =>
      cheap_trace Z hw py ez ι inj full bk py' hi cl cost)
  obtain_dep ⟨d₀,hd₀,bd₀⟩ := prep.sys.located b (gen.proper b gb).1 (gen.proper b gb).2
  obtain_dep ⟨d,H,hd,_,dHit,rows⟩ := read_bits Z prep gen gb ι chk hd₀ ⟨b,bd₀,gb⟩ sm Y
  obtain_dep ⟨K,kd,sk,read⟩ := cover_family Z prep gen gb ι chk full inj inf cc prep.inf.2 small
  obtain_dep ⟨e,W,he,ed,eHit,paid,joint⟩ := find_trace_mark Z prep gen marks kd sk hd dHit H
  obtain_dep ⟨L,series,issue⟩ := paid_series Z py prep gen gb ι chk full inj bk py' he eHit paid
  refine trace_limsup ez law.1 py' series sub growing ?_
  intro x hx l hl
  obtain_dep ⟨r,hr,rfl⟩ := (full w l).mp hl
  obtain_dep ⟨v,hv,vHit,J,xrow⟩ := read x hx
  obtain_dep ⟨α,ha,i,hi,ir,n,hn,seen,j,hj,nj,c,hc,entry,ans⟩ :=
    deep_visit Z py prep gen gb ι chk full inj hd he ed eHit (kd v hv) vHit (joint v hv)
      bk keys ((py' x).mp (sub x hx)) xrow rows (cov x hx) hr
  have mem {u v} : (target).mem (ι u) (ι v) ↔ M.mem u v := image_member_l ι inj full
  exact ⟨ι α,mem.mpr ha,ι i,mem.mpr hi,fun h => ir (mem.mp h),
    ι n,mem.mpr hn,seen,ι j,mem.mpr hj,mem.mpr nj,ι c,mem.mpr hc,entry,issue i hi c hc ans⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
