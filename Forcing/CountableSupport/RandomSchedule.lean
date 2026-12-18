import RandomPivotMove

/-! Joint scheduling of all dense sets and all reading tables of a countable hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
/-- Enumerate with a prescribed first entry. All indices are internal. -/
theoremₛ enumerate_from (hw : M.IsOmega w) (zero : ∀ x, ¬M.mem x b)
    (small : card N w) (sub : M.MemberSubset S N) (start : M.mem d S) :
    ∃ f, func f w S ∧ ent b d f ∧ ∀ y, M.mem y S → ∃ i, M.mem i w ∧ ent i y f := by
  obtain_dep ⟨u,hu⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨v,hv⟩ := small
  obtain_dep ⟨a,inj⟩ := ZF.exists_compositionInjection zf pairs hu hv
  obtain_dep ⟨g,seq,back⟩ := ZF.injection_retract_l pairs zf inj (fun _ h => h) start
  let ρ := (Definable.nilEnv w).push g
  let φ : UnarySchema 3 := {code := closedₛ entry_m (.bound 2) .newest (.bound 3)}
  have rel i x y : φ.denote ((ρ.push i).push x) y ↔ ent i y g :=
    readₛ entry_sat_l M Z.1 (((ρ.push i).push x).push y) (.bound 2) .newest (.bound 3)
  obtain_dep ⟨f,fn,init,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw start (by
    intro i x hi _
    obtain_dep ⟨y,hy,iy⟩ := seq.2.2 i hi
    exact ⟨y,hy,(rel i x y).mpr iy⟩)
  refine ⟨f,fn,init b zero,?_⟩
  intro y hy
  obtain_dep ⟨i,hi,yi⟩ := inj.1.2.2 y hy
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
  obtain_dep ⟨z,_,jz⟩ := fn.2.2 j hj
  have eq := seq.1.2 i z y ((rel i x z).mp (step i j x z ij ix jz)) (back y i yi)
  subst z
  exact ⟨j,hj,jz⟩

structure Schedule (I : kpair_convention_l.Interpretation M)
    (w b D V N Q L W : M.Domain) : Prop where
  dense : ∃ Y, M.IsSetFunctionFromTo I L w Y
  first : ent b D L
  tasks : ∀ i Y, ent i Y L → M.mem Y N ∧ Dense_set_d M D V D Y
  needs : ∀ Y, M.mem Y N → Dense_set_d M D V D Y → ∃ i, M.mem i w ∧ ent i Y L
  tests : ∃ X, M.IsSetFunctionFromTo I W w X
  tables : ∀ i H, ent i H W → M.mem H N ∧ M.mem H Q
  all : ∀ H, M.mem H Q → M.mem H N → ∃ i, M.mem i w ∧ ent i H W

theoremₛ schedule (hw : M.IsOmega w) (zero : ∀ x, ¬M.mem x b) (small : card N w)
    (O : Cond_order_d M D V D) (dn : M.mem D N) (hq : M.mem H Q) (hn : M.mem H N) :
    ∃ L W, Schedule pairs w b D V N Q L W := by
  obtainₛ Y,cut := ⟪y ∈ N | dense_set_sat_l(D,V,D,y)⟫
  obtainₛ X,cap := ⟪x ∈ N | x ∈ Q⟫
  have self : Dense_set_d M D V D D := by
    refine ⟨fun r h => ⟨h,fun eq => KP.mem_irrefl_d kp D (eq ▸ h)⟩,fun r h ne => ?_⟩
    exact ⟨r,below_refl_l O h ne,h⟩
  obtain_dep ⟨L,seq,start,meet⟩ := enumerate_from Z hw zero small
    (fun y h => ((cut y).mp h).1) ((cut D).mpr ⟨dn,self⟩)
  obtain_dep ⟨W,fn,_,see⟩ := enumerate_from Z hw zero small
    (fun x h => ((cap x).mp h).1) ((cap H).mpr ⟨hn,hq⟩)
  exact ⟨L,W,⟨Y,seq⟩,start,fun _ y h => (cut y).mp (seq.output_mem_of_pairMember h),
    fun y yn dense => meet y ((cut y).mpr ⟨yn,dense⟩),⟨X,fn⟩,
    fun _ x h => (cap x).mp (fn.output_mem_of_pairMember h),
    fun x xq xn => see x ((cap x).mpr ⟨xn,xq⟩)⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
