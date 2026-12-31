import YesMetaZFC.Model.Forcing.Check.BoundedName
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import MatrixSuborder
import CofinalBounds

/-! Antichain decisions on every point of a small set. -/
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
variable (M : Structure.{u})

set_predicate Decisions_d / decisions_m (b D V t i A) in M :=
  ⟪antichain_sat_l(D,V,D,A) ∧
    (∀ p ∈ A, named_mem_sat_l(D,V,D,b,t,i,p)) ∧
    ∀ p ∈ D, named_mem_sat_l(D,V,D,b,t,i,p) → ∃ q ∈ A, cmp_sat_l(D,V,D,p,q)⟫

set_predicate Table_d / table_m (b D V N t F) in M :=
  ⟪(∀ i ∈ N, ∃ A, entry_sat_l(i,A,F)) ∧
    ∀ i A, entry_sat_l(i,A,F) → i ∈ N ∧ Decisions_d(b,D,V,t,i,A)⟫
end

variable (M : Structure.{u}) in
set_predicate Inside_d / inside_m (b D V E t i A) in M :=
  ⟪Decisions_d(b,D,V,t,i,A) ∧ A ⊆ E⟫

include Z in
theoremₛ dense_self (O : order D V D) : Dense_set_d M D V D D :=
  ⟨fun _ hp => ⟨hp,nz Z hp⟩,fun p hp ne => ⟨p,⟨hp,ne,O.refl p hp⟩,hp⟩⟩

include Z in
/-- Thin the positive decisions inside a prescribed dense set. Its
conditions need not include the greatest condition. -/
theoremₛ decisions_in (O : order D V D) (dense : Dense_set_d M D V D E) (b t i : M.Domain) :
    ∃ A, Inside_d M b D V E t i A := by
  obtainₛ T,cut := ⟪p ∈ E | named_mem_sat_l(D,V,D,b,t,i,p)⟫
  obtain_dep ⟨A,sub,ant,maximal⟩ := antichain_subset_l Z O T
  refine ⟨A,⟨ant,fun p hp => ((cut p).mp (sub p hp)).2,?_⟩,
    fun p hp => ((cut p).mp (sub p hp)).1⟩
  intro p hp hit
  obtain_dep ⟨q,qp,hq⟩ := dense.2 p hp (nz Z hp)
  obtain_dep ⟨r,hr,x,xq,xr⟩ := maximal q ((cut q).mpr
    ⟨hq,named_mem_lower_l O p q hp qp hit⟩) qp.1 qp.2.1
  exact ⟨r,hr,x,⟨xq.1,xq.2.1,O.trans x q p xq.1 qp.1 hp xq.2.2 qp.2.2⟩,xr⟩

include Z in
theoremₛ decisions (O : order D V D) (b t i : M.Domain) :
    ∃ A, Decisions_d M b D V t i A := by
  obtain_dep ⟨A,ok,_⟩ := decisions_in Z O (dense_self Z O) b t i
  exact ⟨A,ok⟩

/-- Choose an antichain for each input and take their union.
The uniform bound on antichains need not be regular. -/
theoremₛ table_in (hw : M.IsOmega w) (O : order D V D) (dense : Dense_set_d M D V D E)
    (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (size : card N ν) (b t : M.Domain) :
    ∃ F S, Table_d M b D V N t F ∧ M.MemberSubset S E ∧ card S ν ∧
      ∀ i A, ent i A F → M.MemberSubset A S := by
  let ρ := (((((Definable.nilEnv b).push b).push D).push V).push E).push t
  let φ : BinarySchema 5 := {
    code := closedₛ inside_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i A : φ.denote ρ i A ↔ Inside_d M b D V E t i A :=
    readₛ inside_sat_l M Z.1 ((ρ.push i).push A)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

  obtain_dep ⟨_,F,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ N (by
    intro i _
    obtain_dep ⟨A,h⟩ := decisions_in Z O dense b t i
    exact ⟨A,(rel i A).mpr h⟩)
  have data i A (ia : ent i A F) := (rel i A).mp (law i A ia)
  obtainₛ H,ran := ⟪ranₛ(F)⟫
  obtainₛ S,un := ⟪⋃H⟫
  refine ⟨F,S,⟨fun i hi => (fn.2.1 i).mp hi,
    fun i A ia => ⟨fn.input_mem_of_pairMember ia,(data i A ia).1⟩⟩,?_,?_,
    fun i A ia p hp => (un p).mpr ⟨A,(ran A).mpr ⟨i,ia⟩,hp⟩⟩
  · intro p hp
    obtain_dep ⟨A,ha,pa⟩ := (un p).mp hp
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    exact (data i A ia).2 p pa
  apply ZFC.infinite_union_l pairs Z hw inf (small_range Z inf.1.1 size fn.1 fn.2.1 ran) un
  intro A ha
  obtain_dep ⟨i,ia⟩ := (ran A).mp ha
  exact cc A (data i A ia).1.1

theoremₛ table (hw : M.IsOmega w) (O : order D V D) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (size : card N ν) (b t : M.Domain) :
    ∃ F S, Table_d M b D V N t F ∧ M.MemberSubset S D ∧ card S ν ∧
      ∀ i A, ent i A F → M.MemberSubset A S :=
  table_in Z hw O (dense_self Z O) inf cc size b t

end Submatrix
end InfinitaryCombinatorics.CountableSupport
