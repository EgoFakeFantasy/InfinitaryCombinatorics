import Formalizations.UniversalNull.LabelRect
import YesMetaZFC.Model.Forcing.Order.GlobalDense
import Formalizations.UniversalNull.Branch
import Formalizations.UniversalNull.CheckedPrefix

/-! A reinterpretation of an old tagged rectangle still reads below
the specified label at the actual (possibly new) sampled branch. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable (hw : M.IsOmega w) (py : full P w)
    (sys : System_d pairs w P X T R b D V)
    {x' y' : N₁.Domain} (hk : M.mem k w)
    (code : Prefix.Unary_d (pairing Z') (ι w) (ι k) x' y')

include Z Z' inj all hw py code in
theoremₛ payload_approx (hm : M.mem m w)
    (hit : InTree_d N₁ (ι w) (ι U) y') :
    ∃ u, M.mem u U ∧ ∃ x, M.mem x P ∧ Prefix.Unary_d pairs w k x u ∧
      Agree_d N₁ (ι m) (ι x) x' := by
  obtain_dep ⟨n',hn',sn',atc⟩ := code
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  have sn := (image_successor_iff_l kp Z'.1 ι inj all).mpr sn'
  obtain_dep ⟨l,ln,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  have hl := ZF.ordinalAddition_mem_omega zf pairs hw hn hm ln
  obtain_dep ⟨u',hu',ag⟩ := hit (ι l) ((mem).mpr hl)
  obtain_dep ⟨u,hu,rfl⟩ := (all U u').mp hu'
  have sub : M.MemberSubset n l := fun j h =>
    (ZF.ordinalAddition_mem_iff zf pairs ((hw.isOrdinal kp).mem hm) ln).mpr (.inl h)
  have ka := (old_agree ι inj all).mp (link atc.1 (trim ((subset_iff ι inj all).mpr sub) ag))
  obtain_dep ⟨x,hx,xa⟩ := Prefix.strip Z hw py ka
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  exact ⟨u,hu,x,hx,⟨n,hn,sn,xa⟩,(Prefix.agreement Z' nat hn' ((mem).mpr hm)
    (Prefix.check_sum Z Z' ι inj all hw hn hm ln)
    (Prefix.check_attach Z Z' ι inj all hw hn xa) atc).mpr (flip ag)⟩

include Z Z' inj all hw py sys hk code in
theoremₛ tagged_branch (hp : M.mem p D)
    (tag : Tagged_d pairs w P R p U t) (hit : InTree_d N₁ (ι w) (ι U) y') :
    ∃ a, Read M N₁ ι x' w P b k p a ∧ ent a t R := by
  obtain_dep ⟨_,m,hm,level⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨u,hu,x,hx,xu,ag⟩ := payload_approx Z Z' ι inj all hw py code hm hit
  obtain_dep ⟨l,hl,y,hy,yu,a,pa,at'⟩ := tag u hu
  obtain ⟨rfl,rfl⟩ := Prefix.unary_decode Z hw py hk hl hx hy xu yu
  exact ⟨a,⟨m,hm,level,x,hx,ag,pa⟩,at'⟩

include Z in
theoremₛ compare_generics {Ω Ψ : M.Domain → Prop}
    (ord : Cond_order_d M T R T) (gen : Generic_d M T R T Ω) (other : Generic_d M T R T Ψ)
    (sub : ∀ t, Ω t → Ψ t) : ∀ t, Ω t ↔ Ψ t := by
  intro t
  refine ⟨sub t,fun ht => (gen.mem_iff_compatible_l zf ord (other.proper t ht).1).mpr ?_⟩
  intro p hp
  exact (other.mem_iff_compatible_l zf ord (other.proper t ht).1).mp ht p (sub p hp)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
