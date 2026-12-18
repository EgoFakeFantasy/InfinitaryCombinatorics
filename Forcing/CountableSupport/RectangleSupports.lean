import RectangleFamily

/-! From a small family in the terminal extension to a ground set of exceptional indices. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
theoremₛ indices (plan : Plan_d M S) (γ A T t : M.Domain) (size : card S μ) :
    ∃ I, card I μ ∧ ∀ i, M.mem i I ↔ M.mem i γ ∧ Pick_d M S i A T t := by
  obtainₛ I,law := ⟪i ∈ γ | Pick_d(S,i,A,T,t)⟫
  obtainₛ f,fn,graph := ⟪i ∈ I ↦ v ∈ S | v ∈ S ∧ ∃ x, kpair_sat_l(v,i,x)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨x,_,⟨v,key,hv⟩,_⟩ := ((law i).mp hi).2
    exact ⟨v,hv,x,key⟩
  case unique =>
    rintro i _ v u ⟨hv,x,vx⟩ ⟨hu,y,uy⟩
    obtain rfl := plan.2 i x y ⟨v,vx,hv⟩ ⟨u,uy,hu⟩
    exact kpair_unique_l M Z.1 vx uy
  obtain_dep ⟨g,inj⟩ := size
  have fi : M.IsSetInjectionFromTo pairs f I S := by
    refine ⟨fn,?_⟩
    intro i j v iv jv
    obtain_dep ⟨_,_,x,key⟩ := (graph i v).mp iv
    obtain_dep ⟨_,_,y,tag⟩ := (graph j v).mp jv
    exact (kpair_injective_l M key tag).1
  exact ⟨I,ZF.exists_compositionInjection zf pairs fi inj,law⟩

variable (box : Box pairs w b δ γ W X L F' G' D V P Q A T t)
include box
variable (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include gen chk full
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

/-- Simultaneous support of a possibly new small family, with
a bound on the actual set of used indices in the ground model. -/
theoremₛ reflect_small (inf : M.IsInfiniteCardinal pairs w μ) (size : card N μ)
    {Y : (large).Domain} (bound : (large).CardinalLessOrEqual (op) Y (e μ))
    (sub : ∀ x, x ∈ Y → (large).MemberSubset x (e N)) :
    ∃ S F G B R I, Cell_d M L S F G ∧ ent γ B F ∧ ent γ R G ∧ card I μ ∧
      (∀ i, M.mem i I ↔ M.mem i γ ∧ Pick_d M S i A T t) ∧
      ∃ ι, PrefixMap Z B R D V Ω ι ∧ ∃ y, ι y = Y := by
  obtain_dep ⟨θ,ht⟩ := ZF.exists_hartogsNumber zf pairs μ
  obtain_dep ⟨U,supp,cover,dir⟩ := supports Z box.omega inf ht box.power
  have small' {a} := short_iff Z (A := a) ht inf.1.1
  have cc : ChainAt_d pairs θ D V := by
    intro X ant
    obtain_dep ⟨f,hf⟩ := Box.ccc Z box X ant
    obtain_dep ⟨g,hg⟩ := inf.2
    exact small'.mpr (ZF.exists_compositionInjection zf pairs hf hg)
  have act := active_of_executed Z U box.exec
  have id' : card μ μ := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have app := appears_set Z box.matrix box.top cover box.hd box.hv box.omega
    act ht.1 dir cc gen C₀ e chk full (small'.mpr id') bound (fun x hx =>
      appears_subset Z box.matrix box.top cover box.hd box.hv box.omega
        act ht.1 dir cc gen C₀ e chk full (small'.mpr size) (sub x hx))
  obtain_dep ⟨S,hs,F,G,B,R,lo,hb,hr,map⟩ :=
    (appears_iff Z box.matrix box.top cover box.hd box.hv gen Y).mp app
  have plan := (box.matrix.2.1 S (cover.2.1 S hs)).1
  obtain_dep ⟨I,si,law⟩ := indices Z plan γ A T t ((supp S).mp hs).2
  exact ⟨S,F,G,B,R,I,lo,hb,hr,si,law,map⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
