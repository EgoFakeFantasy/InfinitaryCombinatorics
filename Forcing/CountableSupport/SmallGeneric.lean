import SmallPullback

/-! The projected filter is a set of the later model. Genericity uses dense sets below arbitrary conditions. Every code of a selected condition is selected. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (pr : Coded_d pairs P Q o A X V t f)
include pr

theoremₛ generic (gen : Generic_d M P Q P Ω) :
    Generic_d M X V X (fun x => ∃ p, Ω p ∧ ent p x f) := by
  have fn := pr.1.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro x ⟨_,_,px⟩
    have hx := fn.output_mem_of_pairMember px
    exact ⟨hx,nz Z hx⟩
  · obtain_dep ⟨p,gp⟩ := gen.inhabited
    obtain_dep ⟨x,_,px⟩ := fn.2.2 p (gen.proper p gp).1
    exact ⟨x,p,gp,px⟩
  · rintro x y ⟨p,gp,px⟩ hy xy
    obtain_dep ⟨q,hq,qy⟩ := pr.1.2.1 y hy
    exact ⟨q,gen.upward p q gp hq ((edge Z pr px qy).mp xy),qy⟩
  · rintro x y ⟨p,gp,px⟩ ⟨q,gq,qy⟩
    obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
    obtain_dep ⟨z,_,rz⟩ := fn.2.2 r (gen.proper r gr).1
    exact ⟨z,⟨r,gr,rz⟩,(edge Z pr rz px).mpr rp,(edge Z pr rz qy).mpr rq⟩
  rintro x ⟨p,gp,px⟩ L dense'
  obtainₛ E,inv := ⟪r ∈ P | ∃ z ∈ L, entry_sat_l(r,z,f)⟫
  obtain_dep ⟨r,gr,hr⟩ := gen.meets p gp E (by
    intro q qp
    obtain_dep ⟨y,hy,qy⟩ := fn.2.2 q qp.1
    obtain_dep ⟨u,uy,hu⟩ := dense' y ⟨hy,nz Z hy,(edge Z pr qy px).mpr qp.2.2⟩
    obtain_dep ⟨s,hs,su⟩ := pr.1.2.1 u uy.1
    exact ⟨s,⟨hs,nz Z hs,(edge Z pr su qy).mp uy.2.2⟩,(inv s).mpr ⟨hs,u,hu,su⟩⟩)
  obtain_dep ⟨_,z,hz,rz⟩ := (inv r).mp hr
  exact ⟨z,⟨r,gr,rz⟩,hz⟩

theoremₛ image_generic {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (e : M.Domain → K₀.Domain)
    (inj : Function.Injective e) (full : ∀ a y, K₀.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (pre : Preord_d M X V) {G : K₀.Domain} (sub : K₀.MemberSubset G (e P))
    (gen : Generic_d M P Q P (fun p => K₀.mem (e p) G)) :
    ∃ U, K₀.MemberSubset U (e X) ∧ Generic_d M X V X (fun x => K₀.mem (e x) U) ∧
      ∀ p x, ent p x f → (K₀.mem (e p) G ↔ K₀.mem (e x) U) := by
  let A' := e X
  let g := e f
  have hz := ZFC.models_zf_l C₀
  obtainₛ U,img := ⟪y ∈ A' | ∃ p ∈ G, entry_sat_l(p,y,g)⟫
  have cut (x) : K₀.mem (e x) U ↔ ∃ p, K₀.mem (e p) G ∧ ent p x f := by
    constructor
    · intro h
      obtain_dep ⟨_,v,hv,vx⟩ := (img (e x)).mp h
      obtain_dep ⟨p,_,rfl⟩ := (full P v).mp (sub v hv)
      exact ⟨p,hv,(image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 p x f).mpr vx⟩
    rintro ⟨p,hp,px⟩
    exact (img (e x)).mpr ⟨(image_member_l e inj full).mpr (pr.1.1.output_mem_of_pairMember px),
      e p,hp,(image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 p x f).mp px⟩
  have eq : (fun x => K₀.mem (e x) U) = (fun x => ∃ p, K₀.mem (e p) G ∧ ent p x f) :=
    funext fun x => propext (cut x)
  refine ⟨U,fun y hy => ((img y).mp hy).1,eq.symm ▸ generic Z pr gen,?_⟩
  intro p x px
  refine ⟨fun h => (cut x).mpr ⟨p,h,px⟩,?_⟩
  intro h
  obtain_dep ⟨q,gq,qx⟩ := (cut x).mp h
  exact gen.upward q p gq (pr.1.1.input_mem_of_pairMember px)
    ((edge Z pr qx px).mp (pre.1 x (pr.1.1.output_mem_of_pairMember px)))

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
