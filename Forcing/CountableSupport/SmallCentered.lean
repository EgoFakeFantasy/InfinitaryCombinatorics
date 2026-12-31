import SmallPullback

/-! Lift a dense countable union of centered pieces, preserving the internally finite common lower bound requirement. -/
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
variable (M : Structure.{u}) in
set_predicate Fiber_d / fiber_m (f B p) in M :=
  ⟪∃ x ∈ B, entry_sat_l(p,x,f)⟫

variable (pr : Coded_d pairs P Q o A X V t f)
include pr

theoremₛ centered (hw : M.IsOmega w) (cover : Centered.Sigma_d pairs w X V) :
    Centered.Sigma_d pairs w P Q := by
  obtain_dep ⟨S,sc,meets,pieces⟩ := cover
  let ρ := (Definable.nilEnv f).push f
  let φ : BinarySchema 1 := {code := closedₛ fiber_m (.bound 2) (.bound 1) .newest}
  have rel B p : φ.denote ρ B p ↔ Fiber_d M f B p :=
    readₛ fiber_sat_l M Z.1 ((ρ.push B).push p) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,_,g,gn,law⟩ := ZF.fiber_function_l pairs zf φ ρ S P
  obtainₛ T,ran := ⟪ranₛ(g)⟫
  have fn := pr.1.1
  refine ⟨T,small_range Z (hw.isOrdinal kp) sc gn.1 gn.2.1 ran,?_,?_⟩
  · intro p hp
    obtain_dep ⟨x,hx,px⟩ := fn.2.2 p hp
    obtain_dep ⟨y,_,yx,B,hb,yb⟩ := meets x hx
    obtain_dep ⟨q,hq,qy⟩ := pr.1.2.1 y ((pieces B hb).1 y yb)
    obtain_dep ⟨L,_,bl⟩ := gn.2.2 B hb
    exact ⟨q,hq,(edge Z pr qy px).mp yx,L,(ran L).mpr ⟨B,bl⟩,
      (((law B L).mp bl).2 q).mpr ⟨hq,(rel B q).mpr ⟨y,yb,qy⟩⟩⟩
  intro L hl
  obtain_dep ⟨B,bl⟩ := (ran L).mp hl
  obtain ⟨hb,ld⟩ := (law B L).mp bl
  have sub : M.MemberSubset L P := fun p hp => ((ld p).mp hp).1
  refine ⟨sub,?_⟩
  intro E el fe
  obtainₛ C,img := ⟪x ∈ B | ∃ p ∈ E, entry_sat_l(p,x,f)⟫
  obtainₛ h,hf,law' := ⟪p ∈ E ↦ x ∈ C | entry_sat_l(p,x,f)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,_,px⟩ := fn.2.2 p (sub p (el p hp))
    exact ⟨x,px⟩
  case unique => exact fun p _ => fn.1.2 p
  case bound =>
    intro p x hp px
    obtain_dep ⟨y,yb,py⟩ := (rel B p).mp ((ld p).mp (el p hp)).2
    exact (img x).mpr ⟨fn.1.2 p y x py px ▸ yb,p,hp,px⟩
  have fc := ZF.finite_image_l pairs zf hw fe hf (by
    intro x hx
    obtain_dep ⟨_,p,hp,px⟩ := (img x).mp hx
    exact ⟨p,hp,(law' p x).mpr ⟨hp,px⟩⟩)
  obtain_dep ⟨y,hy,low⟩ := (pieces B hb).2 C (fun x hx => ((img x).mp hx).1) fc
  obtain_dep ⟨q,hq,qy⟩ := pr.1.2.1 y hy
  refine ⟨q,hq,?_⟩
  intro p hp
  obtain_dep ⟨x,hx,px⟩ := hf.2.2 p hp
  exact (edge Z pr qy ((law' p x).mp px).2).mp (low x hx)

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
