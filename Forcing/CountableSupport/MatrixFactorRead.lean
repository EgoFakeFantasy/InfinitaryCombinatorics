import MatrixFactorTest

/-! Every dense-set test in the smaller factor is accounted for. -/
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

/-- The forced condition ranges over the smaller model's names and
therefore tests every one of its actual dense sets, including those
which were not in the common ground. -/
theoremₛ read_extension (L : order D V D) (gen : Generic_d M D V D Ω)
    (ext : Extends_d M B D V A T P S)
    {ι} (inc : PrefixMap Z B R D V Ω ι)
    {a t : (small).Domain} {p s : (large).Domain}
    (va : Qval_d M B R B (cut) A a) (vt : Qval_d M B R B (cut) T t)
    (vp : Qval_d M D V D Ω P p) (vs : Qval_d M D V D Ω S s) :
    Relative (M := small) (L := large) ι a t p s ∧
      ∀ x, x ∈ a → ∀ y, y ∈ a →
        (Entry_d (large) (ι x) (ι y) s ↔ Entry_d (small) x y t) := by
  have hi := preserves_zfc_l L Z gen
  have lo := ZFC.models_zf_l inc.zfc
  have law Y : Probe_d (large) (ι a) (ι t) p s (ι Y) := by
    obtain_dep ⟨X,nx,vx⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := cut) Y
    exact read_probe Z L gen ext nx (inc.names _ _ va) (inc.names _ _ vt) vp vs (inc.names _ _ vx)
  have sub := law a
  have mem x (hx : x ∈ a) : ι x ∈ ι a := (image_member_l ι inc.injective inc.full).mpr hx
  have edge x hx y hy := (sub.2.1 (ι x) (mem x hx) (ι y) (mem y hy)).trans
    (image_entry_iff_l ι inc.injective inc.full (KP.exists_pair (ZF.modelsKP lo)) hi.1 x y t).symm
  refine ⟨⟨fun x hx => sub.1 _ (mem x hx),fun x hx y hy => (edge x hx y hy).mpr,?_,?_⟩,edge⟩
  · exact fun x hx y hy compat => (image_cmp_l lo hi.1 ι inc.injective inc.full).mp
      (sub.2.2.1 _ (mem x hx) _ (mem y hy) compat)
  exact fun Y h => (law Y).2.2.2 (image_dense inc.zfc hi ι inc.injective inc.full h)

include Z in
/-- Under a complete inclusion, test a property of a condition on
the restricted generics of the large order. Regularity lets us
work below each small refinement without extending a prescribed
small generic to a large one. -/
theoremₛ reflect_regular (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : order B R B) (L : order D V D) (sub : Complete_d M B R D V)
    {law : M.Domain → Prop} (reg : Regular_d M B R B law) (hp : M.mem p B)
    (test : ∀ G, Generic_d M D V D G → G p → ∃ q, M.mem q B ∧ G q ∧ law q) : law p := by
  apply reg.2 p hp (nz Z hp)
  intro q qp
  obtain_dep ⟨G,g,gq⟩ := internal_generic_l L enum onto (sub.1 q qp.1) (nz Z (sub.1 q qp.1))
  obtain_dep ⟨a,ha,ga,yes⟩ := test G g
    (g.upward q p gq (sub.1 p hp) ((sub.2.1 q qp.1 p hp).mpr qp.2.2))
  obtain_dep ⟨ι,inc⟩ := model Z O L sub g
  obtain_dep ⟨r,gr,rq,ra⟩ := inc.generic.directed q a ⟨qp.1,gq⟩ ⟨ha,ga⟩
  exact ⟨r,⟨gr.1,nz Z gr.1,rq⟩,reg.1 a r ha ⟨gr.1,nz Z gr.1,ra⟩ yes⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
