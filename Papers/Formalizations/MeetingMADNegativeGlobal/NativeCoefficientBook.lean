import NiceValues
import Formalizations.MeetingMADNegativeGlobal.NativeReflectionClub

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
theoremₛ functional_table_in (hw : M.IsOmega w) (O : order D V D) (dense : Dense_set_d M D V D E)
    (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (size : card N ν) (b t : M.Domain) :
    ∃ F S, Table_d M b D V N t F ∧
      (∀ i A A', ent i A F → ent i A' F → A = A') ∧ M.MemberSubset S E ∧ card S ν ∧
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
    fun i A ia => ⟨fn.input_mem_of_pairMember ia,(data i A ia).1⟩⟩,
    fun i A A' => fn.1.2 i A A',?_,?_,
    fun i A ia p hp => (un p).mpr ⟨A,(ran A).mpr ⟨i,ia⟩,hp⟩⟩
  · intro p hp
    obtain_dep ⟨A,ha,pa⟩ := (un p).mp hp
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    exact (data i A ia).2 p pa
  apply ZFC.infinite_union_l pairs Z hw inf (small_range Z inf.1.1 size fn.1 fn.2.1 ran) un
  intro A ha
  obtain_dep ⟨i,ia⟩ := (ran A).mp ha
  exact cc A (data i A ia).1.1

theoremₛ functional_pack_in (hw : M.IsOmega w) (O : order D V D) (hb : M.mem b D)
    (dense : Dense_set_d M D V D E)
    (inf : M.IsInfiniteCardinal pairs w ν) (cc : Ccc_d M pairs ν D V D)
    (size : card N ν) (t : M.Domain) :
    ∃ F r, Table_d M b D V N t F ∧ (∀ i A A', ent i A F → ent i A' F → A = A') ∧
      (∀ i A, ent i A F → M.MemberSubset A E) ∧ Packed_d M b N F r ∧ Nice_d pairs ν b E N r := by
  obtain_dep ⟨F,S,tab,uniq,sub,sm,all⟩ := functional_table_in Z hw O dense inf cc size b t
  obtain_dep ⟨C,hc,_⟩ := check_image_l zf hb N
  obtainₛ W,prod := ⟪C × S⟫ using pairs
  obtainₛ r,cut := ⟪u ∈ W | ∃ s p, kpair_sat_l(u,s,p) ∧ ∃ i ∈ N, ∃ A,
    check_sat_l(b,i,s) ∧ entry_sat_l(i,A,F) ∧ p ∈ A⟫
  refine ⟨F,r,tab,uniq,(fun i A ia p hp => sub p (all i A ia p hp)),?_,?_,?_⟩
  · intro s p
    constructor
    · rintro ⟨u,key,hu⟩
      obtain_dep ⟨_,s',p',tag,yes⟩ := (cut u).mp hu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact yes
    rintro ⟨i,hi,A,cs,ia,pa⟩
    obtain_dep ⟨u,key⟩ := pairs.total s p
    exact ⟨u,key,(cut u).mpr ⟨(prod u).mpr ⟨s,(hc s).mpr ⟨i,hi,cs⟩,p,all i A ia p pa,key⟩,
      s,p,key,i,hi,A,cs,ia,pa⟩⟩
  · intro u hu
    obtain_dep ⟨_,s,p,key,i,hi,A,cs,ia,pa⟩ := (cut u).mp hu
    exact ⟨s,p,sub p (all i A ia p pa),key,i,hi,cs⟩
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset r W from fun u hu => ((cut u).mp hu).1)
  obtain_dep ⟨u,hu⟩ := Matrix.checks_small Z hc
  obtain_dep ⟨v,hv⟩ := size
  obtain_dep ⟨g,hg⟩ := ZF.infinite_product_l pairs zf hw inf
    (ZF.exists_compositionInjection zf pairs hu hv) sm prod
  exact ZF.exists_compositionInjection zf pairs hf hg


#print axioms functional_table_in
#print axioms functional_pack_in

end Submatrix

namespace CoefficientBook
open Submatrix
open YesMetaZFC.SetTheory.Ideal
variable {n : Nat} (ψ : BinarySchema n) (ρ : Env M n)
variable (hE : Extensional M) in
set_predicate RowBound_d / rowBound_m (ρ:assign[n] F z d) in M using hE, ψ :=
  ⟪∀ A, entry_sat_l(z,A,F) → ∀ p ∈ A, ∃ i ∈ d, binary_pred_sat_l(ρ,p,i)⟫

variable (hE : Extensional M) in
set_predicate ColumnBound_d / columnBound_m (ρ:assign[n] F w a d) in M using hE, ψ :=
  ⟪∀ n ∈ w, ∀ z, kpair_sat_l(z,a,n) → rowBound_sat_l(ρ,F,z,d)⟫

variable (hE : Extensional M) in
set_predicate DigitBound_d / digitBound_m (ρ:assign[n] F a k d) in M using hE, ψ :=
  ⟪∀ z, kpair_sat_l(z,a,k) → rowBound_sat_l(ρ,F,z,d)⟫

variable {ω κ γ b D V N t F E z a : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M

/-- Every coefficient of a single actual antichain table row has an
occurrence in the dense dictionary below one strict ordinal bound. -/
theorem row_bound (reg : M.IsRegularCardinal pairs γ) (lt : M.mem κ γ)
    (tab : Table_d M b D V N t F) (cc : Ccc_d M pairs κ D V D)
    (uniq : ∀ z A A', ent z A F → ent z A' F → A = A')
    (inE : ∀ z A, ent z A F → M.MemberSubset A E)
    (cover : ∀ p, M.mem p E → ∃ i, M.mem i γ ∧ ψ.denote ρ p i)
    (hz : M.mem z N) :
    ∃ d, M.mem d γ ∧ RowBound_d ψ ρ F z d := by
  obtain_dep ⟨A,za⟩ := tab.1 z hz
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z ψ ρ (X := A) (Y := γ) (by
    intro p hp
    exact cover p (inE z A za p hp))
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset S γ := fun i hi => ((ran i).mp hi).elim fun _ h =>
    fn.output_mem_of_pairMember h
  obtain_dep ⟨d,hd,cut⟩ := regular_cut Z reg lt sub
    (small_range Z (reg.1.1.mem lt) (cc A (tab.2 z A za).2.1) fn.1 fn.2.1 ran)
  refine ⟨d,hd,?_⟩
  intro A' za' p hp
  have eq := uniq z A' A za' za
  subst A'
  obtain_dep ⟨i,_,pi⟩ := fn.2.2 p hp
  exact ⟨i,cut i ((ran i).mpr ⟨p,pi⟩),law p i pi⟩

/-- Bound all the countably many digits in one row of the enumerated
family simultaneously (in the ground model itself). -/
theorem column_bound (reg : M.IsRegularCardinal pairs γ)
    (lt : M.mem κ γ) (little : M.CardinalLessOrEqual pairs ω κ)
    (prod : M.IsCartesianProduct pairs N γ ω)
    (tab : Table_d M b D V N t F) (cc : Ccc_d M pairs κ D V D)
    (uniq : ∀ z A A', ent z A F → ent z A' F → A = A')
    (inE : ∀ z A, ent z A F → M.MemberSubset A E)
    (cover : ∀ p, M.mem p E → ∃ i, M.mem i γ ∧ ψ.denote ρ p i)
    (ha : M.mem a γ) :
    ∃ d, M.mem d γ ∧ ColumnBound_d ψ ρ F ω a d := by
  let σ : Env M (n+2) := (ρ.push F).push a
  let θ : BinarySchema (n+2) := {
    code := closedₛ digitBound_m ψ (fun i => .bound ⟨i.val+4, by omega⟩)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k d : θ.denote σ k d ↔ DigitBound_d ψ ρ F a k d := by
    simp only [θ,schema_eval,digitBound_sat_l ψ Z.1]
    rfl
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z θ σ (X := ω) (Y := γ) (by
    intro k hk
    obtain_dep ⟨z,pair⟩ := pairs.total a k
    obtain_dep ⟨d,hd,ok⟩ := row_bound Z ψ ρ reg lt tab cc uniq inE cover
      ((prod z).mpr ⟨a,ha,k,hk,pair⟩)
    exact ⟨d,hd,(rel k d).mpr (fun z' pair' => (kpair_unique_l M Z.1 pair pair') ▸ ok)⟩)
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset S γ := fun i hi =>
    ((ran i).mp hi).elim fun _ h => fn.output_mem_of_pairMember h
  obtain_dep ⟨d,hd,cut⟩ := regular_cut Z reg lt sub
    (small_range Z (reg.1.1.mem lt) little fn.1 fn.2.1 ran)
  refine ⟨d,hd,?_⟩
  intro k hk z pair A za p hp
  obtain_dep ⟨u,_,ku⟩ := fn.2.2 k hk
  obtain_dep ⟨i,hi,ok⟩ := (rel k u).mp (law k u ku) z pair A za p hp
  exact ⟨i,(reg.1.1.mem hd).transitive u (cut u ((ran u).mpr ⟨k,ku⟩)) i hi,ok⟩


/-- The complete coefficient book has a genuine club of initial-segment
closure points, using the countable digit width and actual antichain bound. -/
theorem coefficient_club (hw : M.IsOmega ω) (reg : M.IsRegularCardinal pairs γ)
    (wk : M.mem ω κ) (lt : M.mem κ γ) (little : M.CardinalLessOrEqual pairs ω κ)
    (prod : M.IsCartesianProduct pairs N γ ω)
    (tab : Table_d M b D V N t F) (cc : Ccc_d M pairs κ D V D)
    (uniq : ∀ z A A', ent z A F → ent z A' F → A = A')
    (inE : ∀ z A, ent z A F → M.MemberSubset A E)
    (cover : ∀ p, M.mem p E → ∃ i, M.mem i γ ∧ ψ.denote ρ p i) :
    ∃ C, Oc_club_d γ C ∧ ∀ a, M.mem a C →
      ∀ i, M.mem i a → ∀ k, M.mem k ω → ∀ z, KPair_d M z i k →
        RowBound_d ψ ρ F z a := by
  let σ : Env M (n+2) := (ρ.push F).push ω
  let θ : BinarySchema (n+2) := {
    code := closedₛ columnBound_m ψ (fun i => .bound ⟨i.val+4, by omega⟩)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i d : θ.denote σ i d ↔ ColumnBound_d ψ ρ F ω i d := by
    simp only [θ,schema_eval,columnBound_sat_l ψ Z.1]
    rfl
  obtain_dep ⟨C,club,close⟩ := reflecting_schema_club Z hw
    (reg.1.1.transitive κ lt ω wk) reg θ σ _ rel (by
      intro i hi
      exact column_bound Z ψ ρ reg lt little prod tab cc uniq inE cover hi)
  refine ⟨C,club,?_⟩
  intro a ca i hi k hk z pair A za p hp
  obtain_dep ⟨d,hd,ok⟩ := close a ca i hi
  obtain_dep ⟨j,hj,occ⟩ := ok k hk z pair A za p hp
  exact ⟨j,(reg.1.1.mem (club.1.1 a ca)).transitive d hd j hj,occ⟩

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Normalize an arbitrary final relation on the checked index-digit
product to one actual name with functional antichain rows, and obtain
a ground club on which ALL coefficients of earlier rows have an earlier
dictionary occurrence. No generic-specific choice of this club is made
after the name is normalized. -/
theorem normalize_with_book (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal pairs γ) (wk : M.mem ω κ) (lt : M.mem κ γ)
    (little : M.CardinalLessOrEqual pairs ω κ)
    (inf : M.IsInfiniteCardinal pairs ω γ) (size : card N γ)
    (prod : M.IsCartesianProduct pairs N γ ω)
    (O : Cond_order_d M D V D) (hb : M.mem b D) (dense : Dense_set_d M D V D E)
    (cc : Ccc_d M pairs κ D V D) (gen : Generic_d M D V D U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (cover : ∀ p, M.mem p E → ∃ i, M.mem i γ ∧ ψ.denote ρ p i)
    {X : (later).Domain} (sub : (later).MemberSubset X (e N)) :
    ∃ r C, Simple_d M b E N r ∧ Qval_d M D V D U r X ∧ Oc_club_d γ C ∧
      ∀ a, M.mem a C → ∀ i, M.mem i a → ∀ k, M.mem k ω → ∀ z, KPair_d M z i k →
        ∀ s p, Check_d M b z s → ent s p r → ∃ j, M.mem j a ∧ ψ.denote ρ p j := by
  obtain_dep ⟨t,nt,vt⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) X
  have cap : card κ γ := ZF.exists_inclusionInjection zf pairs (reg.1.1.transitive.memberSubset lt)
  have cc' : Ccc_d M pairs γ D V D := by
    intro A anti
    obtain ⟨i,inj⟩ := cc A anti
    obtain ⟨j,jinj⟩ := cap
    exact ZF.exists_compositionInjection zf pairs inj jinj
  obtain_dep ⟨F,r,tab,uniq,inE,pack,nice⟩ :=
    functional_pack_in Z hw O hb dense inf cc' size t
  have subE : M.MemberSubset E D := fun p hp => (dense.1 p hp).1
  have wide := enlarge Z subE nice
  have val := same_value Z O gen e chk full hb wide.1 (same Z O hb nt tab pack) vt sub
  obtain_dep ⟨C,club,close⟩ := coefficient_club Z ψ ρ hw reg wk lt little prod tab cc uniq inE cover
  refine ⟨r,C,nice.1,val,club,?_⟩
  intro a ca i hi k hk z pair s p cs sp
  obtain_dep ⟨z',hz',A,cs',za',pa⟩ := (pack s p).mp sp
  have eq := check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b z' z s cs' cs
  subst z'
  exact close a ca i hi k hk z pair A za' p pa

#print axioms row_bound
#print axioms column_bound
#print axioms coefficient_club
#print axioms normalize_with_book
end CoefficientBook
end InfinitaryCombinatorics.CountableSupport
