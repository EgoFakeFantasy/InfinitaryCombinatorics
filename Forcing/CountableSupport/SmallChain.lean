import SmallPullback

/-! Bounding the dense subset by the original carrier is essential when the fixed label set is much larger than this particular factor. -/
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

theoremₛ dense (pre : Preord_d M X V) :
    ∃ E, Dense_set_d M P Q P E ∧ card E X := by
  let ρ := (Definable.nilEnv f).push f
  let φ : BinarySchema 1 := {code := closedₛ entry_m .newest (.bound 1) (.bound 2)}
  have rel x p : φ.denote ρ x p ↔ ent p x f :=
    readₛ entry_sat_l M Z.1 ((ρ.push x).push p) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨g,gn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := P)
    (fun x hx => (pr.1.2.1 x hx).imp fun p v => ⟨v.1,(rel x p).mpr v.2⟩)
  obtainₛ E,ran := ⟪ranₛ(g)⟫
  have fn : func g X E :=
    ⟨gn.1,gn.2.1,fun x hx => (gn.2.2 x hx).imp fun p v => ⟨(ran p).mpr ⟨x,v.2⟩,v.2⟩⟩
  refine ⟨E,⟨?_,?_⟩,ZFC.surjection_bound_l pairs Z fn
    (fun p hp => ((ran p).mp hp).imp fun x e => ⟨fn.input_mem_of_pairMember e,e⟩)⟩
  · intro p hp
    obtain_dep ⟨x,xp⟩ := (ran p).mp hp
    have h := gn.output_mem_of_pairMember xp
    exact ⟨h,nz Z h⟩
  intro p hp _
  obtain_dep ⟨x,hx,px⟩ := pr.1.1.2.2 p hp
  obtain_dep ⟨q,hq,xq⟩ := gn.2.2 x hx
  have qx := (rel x q).mp (law x q xq)
  exact ⟨q,⟨hq,nz Z hq,(edge Z pr qx px).mp (pre.1 x hx)⟩,(ran q).mpr ⟨x,xq⟩⟩

theoremₛ ccc (pre : Preord_d M X V) (cc : Ccc_d M pairs w X V X) :
    Ccc_d M pairs w P Q P := by
  intro L ant
  obtainₛ B,img := ⟪x ∈ X | ∃ p ∈ L, entry_sat_l(p,x,f)⟫
  have fn := pr.1.1
  have cb : card B w := by
    apply cc B
    constructor
    · intro x hx
      have h := ((img x).mp hx).1
      exact ⟨h,nz Z h⟩
    intro x y hx hy pair
    obtain_dep ⟨_,p,hp,px⟩ := (img x).mp hx
    obtain_dep ⟨_,q,hq,qy⟩ := (img y).mp hy
    have eq := ant.2 p q hp hq ((compatible Z pr px qy).mp pair)
    subst q
    exact fn.1.2 p x y px qy
  obtainₛ g,gn,law := ⟪p ∈ L ↦ x ∈ B | entry_sat_l(p,x,f)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,_,px⟩ := fn.2.2 p (ant.1 p hp).1
    exact ⟨x,px⟩
  case unique => exact fun p _ => fn.1.2 p
  case bound => exact fun p x hp px => (img x).mpr ⟨fn.output_mem_of_pairMember px,p,hp,px⟩
  refine compose_size Z ⟨g,gn,?_⟩ cb
  intro p q x e d
  obtain ⟨hp,px⟩ := (law p x).mp e
  obtain ⟨hq,qx⟩ := (law q x).mp d
  have hx := fn.output_mem_of_pairMember px
  exact ant.2 p q hp hq ((compatible Z pr px qx).mp
    ⟨x,⟨hx,nz Z hx,pre.1 x hx⟩,pre.1 x hx⟩)

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
