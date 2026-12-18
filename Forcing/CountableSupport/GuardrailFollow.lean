import GuardrailAgreement

/-! One guardrail works for each small subfamily, simultaneously on the root and the petals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
theoremₛ occupied (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (rows : FiniteRows_d pairs w A T) (sub : M.MemberSubset J A) (size : card J ν) :
    ∃ W, card W ν ∧ ∀ x, M.mem x W ↔ ∃ i, M.mem i J ∧ ent i x T := by
  obtainₛ F,_rng,f,fn,law := ⟪i ∈ J ↦ U | ∀ x, x ∈ U ↔ entry_sat_l(i,x,T)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨U,_,h⟩ := rows i (sub i hi)
    exact ⟨U,h⟩
  case unique => exact fun _ _ U V a b => Z.1.eq_of_same_members U V fun x => (a x).trans (b x).symm
  obtainₛ Y,ran := ⟪ranₛ(f)⟫
  obtainₛ W,un := ⟪⋃Y⟫
  refine ⟨W,?_,fun x => ?_⟩
  · apply ZFC.infinite_union_l pairs Z hw inf (small_range Z inf.1.1 size fn.1 fn.2.1 ran) un
    intro U hu
    obtain_dep ⟨i,iu⟩ := (ran U).mp hu
    obtain ⟨hi,h⟩ := (law i U).mp iu
    obtain_dep ⟨V,⟨n,hn,le⟩,v⟩ := rows i (sub i hi)
    have eq := Z.1.eq_of_same_members U V fun x => (h x).trans (v x).symm
    subst V
    exact compose_size Z le (subset_size Z ((hw.isOrdinal kp).transitive.memberSubset hn) inf.2)
  constructor
  · intro hx
    obtain_dep ⟨U,hu,h⟩ := (un x).mp hx
    obtain_dep ⟨i,iu⟩ := (ran U).mp hu
    exact ⟨i,fn.input_mem_of_pairMember iu,(((law i U).mp iu).2 x).mp h⟩
  rintro ⟨i,hi,ix⟩
  obtain_dep ⟨U,_,iu⟩ := fn.2.2 i hi
  exact (un x).mpr ⟨U,(ran U).mpr ⟨i,iu⟩,(((law i U).mp iu).2 x).mpr ix⟩

variable (M : Structure.{u}) in
set_predicate Common_d / common_m (J T Q x y) in M :=
  ⟪∀ i ∈ J, entry_sat_l(i,x,T) → Allows_d(Q,i,x,y)⟫

theoremₛ follow (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (rows : FiniteRows_d pairs w A T) (colors : Colored_d M I X A T Q)
    (family : Family_d pairs ν I X H)
    (d : Delta_d pairs w κ A T B R) (fn : func f R X)
    (same : ∀ i, M.mem i B → OnRoot_d M R Q i f) (sub : M.MemberSubset J B) (sz : card J ν) :
    ∃ h, M.mem h H ∧ ∀ i, M.mem i J → Fits_d M T Q i h := by
  obtain_dep ⟨W,smallW,law⟩ := occupied Z hw inf rows (fun i hi => d.1 i (sub i hi)) sz
  have valid i hi := colors i (d.1 i (sub i hi))
  have wi : M.MemberSubset W I := by
    intro x hx
    obtain_dep ⟨i,hi,ix⟩ := (law x).mp hx
    exact (valid i hi x ix).1
  let ρ := (((Definable.nilEnv I).push J).push T).push Q
  let φ : BinarySchema 3 := {
    code := closedₛ common_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Common_d M J T Q x y :=
    readₛ common_sat_l M Z.1 ((ρ.push x).push y)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,all⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := X) (by
    intro x hx
    obtain_dep ⟨i,hi,ix⟩ := (law x).mp hx
    by_cases root : M.mem x R
    · obtain_dep ⟨y,hy,xy⟩ := fn.2.2 x root
      refine ⟨y,hy,(rel x y).mpr fun j hj _ => ?_⟩
      obtain_dep ⟨z,xz,ok⟩ := same j (sub j hj) x root
      exact fn.1.2 x z y xz xy ▸ ok
    obtain_dep ⟨y,hy,ok⟩ := (valid i hi x ix).2
    refine ⟨y,hy,(rel x y).mpr fun j hj jx => ?_⟩
    have eq : i = j := Classical.byContradiction fun ne =>
      root (d.2.2.2.2 i (sub i hi) j (sub j hj) ne x ix jx)
    exact eq ▸ ok)
  obtain_dep ⟨h,hh,extend⟩ := family.2 W wi smallW g fg
  refine ⟨h,hh,fun i hi x ix => ?_⟩
  obtain_dep ⟨y,_,xy⟩ := fg.2.2 x ((law x).mpr ⟨i,hi,ix⟩)
  exact ⟨y,extend x y xy,(rel x y).mp (all x y xy) i hi ix⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
