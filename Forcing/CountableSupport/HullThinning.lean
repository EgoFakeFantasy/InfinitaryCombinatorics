import HullOperations
import HullReflection

/-! One thinning for all required traces and named forcing operations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Parameters_d / parameters_m (w ν μ θ δ) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isInfiniteCardinal_iff(w,μ) ∧
    Formula.satisfies_isInfiniteCardinal_iff(w,θ) ∧ μ ∈ θ ∧ Capacity_d(μ,θ) ∧
    Formula.satisfies_isRegularCardinal_iff(δ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(δ,θ) ∧ ν ∈ δ ∧
    Formula.satisfies_cardinalLessOrEqual_iff(ν,μ)⟫

/-- J lists orders to be bounded at every stage and R lists
orders in which the existence of bounds is to be reflected. -/
set_predicate Thinning_d / thinning_m (A μ θ δ J R f H) in M using I :=
  ⟪(∃ G, Hulls_d(A,μ,θ,δ,G,J,f,H)) ∧
    ∀ i K, entry_sat_l(i,K,f) → Reflects_d(μ,R,K)⟫
end

theoremₛ thinning (cfg : Parameters_d pairs w ν μ θ δ)
    (size : card A θ) (r : Rule_d pairs ν F)
    (orders : Orders_d pairs θ J) (sr : card R θ) :
    ∃ f H, Thinning_d pairs A μ θ δ J R f H ∧ Stable_d pairs ν F H := by
  obtain ⟨hw,inf,big,lt,pow,reg,len,low,le⟩ := cfg
  have mt := ZF.exists_inclusionInjection zf pairs (big.1.1.transitive.memberSubset lt)
  obtain_dep ⟨U,ru,old⟩ := promote Z (compose_size Z le mt) r
  obtain_dep ⟨W,rw,reflect⟩ := reflection_rule Z big.1 sr
  obtain_dep ⟨G,rg,both⟩ := merge_rules Z hw big ru rw
  obtain_dep ⟨f,H,h⟩ := hulls Z hw inf big lt pow reg.1.1 len rg orders size
  exact ⟨f,H,⟨⟨G,h⟩,fun i K ik => reflect μ K
    (both μ K ((rows_of Z h).holds i K ik)).2⟩,
    old H (both ν H (stable_union Z reg h low le)).1⟩

theoremₛ strong_trace (ref : Reflects_d pairs μ J H)
    (de : ent D E J) (cut : Trace_d M D H X) (le : card ν μ)
    (strong : Strong_d pairs ν D E) : Strong_d pairs ν X E := by
  intro B sub size
  have bd : M.MemberSubset B D := fun i hi => ((cut i).mp (sub i hi)).1
  have bh : M.MemberSubset B H := fun i hi => ((cut i).mp (sub i hi)).2
  obtain_dep ⟨y,hy,high⟩ := strong B bd size
  obtain_dep ⟨z,hz,zd,ok⟩ := ref D E de B bd bh (compose_size Z size le)
    ⟨y,hy,fun i _ hi => high i hi⟩
  exact ⟨z,(cut z).mpr ⟨zd,hz⟩,fun i hi => ok i (bd i hi) hi⟩

/-- At the union stage directedness is retained up to the
length of the tower and the arity bound on its individual rows. -/
theoremₛ union_directed (reg : M.IsRegularCardinal pairs δ)
    (thin : Thinning_d pairs A μ θ δ J R f H) (de : ent D E R)
    (cut : Trace_d M D H X) (od : ord κ) (lo : M.MemberSubset κ δ)
    (le : card κ μ) (dir : Cones.Directed_d pairs D E κ) :
    Cones.Directed_d pairs X E κ := by
  obtain_dep ⟨⟨G,h⟩,ref⟩ := thin
  intro α ha B sub size
  have bh : M.MemberSubset B H := fun x hx => ((cut x).mp (sub x hx)).2
  obtain_dep ⟨i,U,hi,iu,bu⟩ := capture Z (rows_of Z h) reg h.2.2.1 bh (lo α ha) size
  obtain_dep ⟨Y,tr⟩ := trace Z D U
  have by' : M.MemberSubset B Y := fun x hx =>
    (tr x).mpr ⟨((cut x).mp (sub x hx)).1,bu x hx⟩
  obtain_dep ⟨z,zy,high⟩ := strong_trace Z (ref i U iu) de tr
    (subset_size Z (od.transitive.memberSubset ha) le) (dir α ha) B by' size
  obtain ⟨zd,zu⟩ := (tr z).mp zy
  exact ⟨z,(cut z).mpr ⟨zd,(h.2.2.1 z).mpr (.inr ⟨i,U,iu,zu⟩)⟩,high⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
