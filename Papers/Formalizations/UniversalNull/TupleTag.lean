import Formalizations.UniversalNull.SlotDepth
import Formalizations.UniversalNull.TensorRegular
import Formalizations.UniversalNull.TapeSlots

/-! A common clopen test implies each coordinate test on the old
Cantor space. It can be used for the whole forced random section. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (hm : M.mem m w) (hn : M.mem n w) (mn : M.MemberSubset m n)
    (pn : pow U n) (slots : prod I n U) {σ : M.Domain}
variable (sys : System_d pairs w P X K L a B R)
    (deep : ∀ k, M.mem k m → ∀ i, M.mem i w → M.SuccessorOf i k →
      ∀ j, plus j i n → M.MemberSubset j l)
    (hl : M.mem l w)
    (bound : ∀ c, M.mem c E → ∀ i, M.mem i l → ∀ j, Bit_d M J c i w j → M.mem j r)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate TupleTags_d / tupleTags_m (w P E J L p Y f) in M using I₀ :=
  ⟪∀ c ∈ E, ∀ t, entry_sat_l(c,t,f) → ∃ A, CantorMass.clopen_sat_l(w,P,A) ∧
    Forest.tagged_sat_l(w,P,L,p,A,t) ∧
    ∀ u ∈ Y, ∀ x ∈ P, tape_sat_l(w,J,c,w,u,x) → x ∈ A⟫

set_predicate TupleRect_d / tupleRect_m (w P E J L B R b A Q f y) in M using I₀ :=
  ⟪∃ p s Y u, kpair_sat_l(y,p,s) ∧ CantorMass.clopen_sat_l(w,P,Y) ∧
    check_sat_l(b,Y,u) ∧ rect_sat_l(B,R,A,Q,u,p,s) ∧ TupleTags_d(w,P,E,J,L,p,Y,f)⟫

set_predicate TupleTable_d / tupleTable_m (w P E J D L B R b A Q C H) in M using I₀ :=
  ⟪∀ f y, entry_sat_l(f,y,H) ↔ f ∈ D ∧ y ∈ C ∧ TupleRect_d(w,P,E,J,L,B,R,b,A,Q,f,y)⟫
end

theoremₛ tuple_table (w P E J D L B R b A Q C : M.Domain) :
    ∃ H, TupleTable_d pairs w P E J D L B R b A Q C H := by
  obtainₛ X,un := ⟪D ∪ C⟫
  obtainₛ H,_rel,read := ⟪f,y ∈ X | f ∈ D ∧ y ∈ C ∧ tupleRect_sat_l(w,P,E,J,L,B,R,b,A,Q,f,y)⟫ using pairs
  exact ⟨H,fun f y => (read f y).trans ⟨fun h => h.2.2,
    fun h => ⟨(un f).mpr (.inl h.1),(un y).mpr (.inr h.2.1),h⟩⟩⟩

include Z hw py index hn pn slots deep hl bound in
theoremₛ tag_slots (lev : Level_d M w P a p n)
    (fg : fn g I K) (recG : Records_d M I p g)
    (whereAt : ∀ c, M.mem c E → ∃ i, M.mem i I ∧ ent c i σ ∧ SelectsSlot_d pairs w P J m n u c i)
    (dom : Assigned_d M E σ L g f) (cyl : Tube_d M P r u Y) : TupleTags_d pairs w P E J L p Y f := by
  intro c hc t ct
  obtain_dep ⟨s,hs,cs,y,_,ty,k,hk,x,hx,⟨i,hi,si,xy⟩,a₀,ka,an,xa⟩ := whereAt c hc
  obtain_dep ⟨j,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i ((hw.isOrdinal kp).mem hn)
  have hj := ZF.ordinalAddition_mem_omega zf pairs hw hi hn sum
  have jl := deep k hk i hi si j sum
  obtain_dep ⟨A,cell⟩ := tube Z P j y
  obtain_dep ⟨d,_,sd⟩ := fg.2.2 s hs
  obtain ⟨_,kw,_,ha⟩ := slot_coords Z hw py hn pn slots hs ka
  have px := lev.2 k kw a₀ ha x hx (flip xa) d (recG s hs k a₀ ka d sd)
  refine ⟨A,clopen_tube hj cell,label_cell Z hw py hn kw hi si hx xy sum lev px
    (dom c hc s cs d t sd ct) cell,?_⟩
  intro v hv b hb tb
  exact (cell b).mpr ⟨hb,trim jl (track_agree Z hw index hl bound hc ty tb ((cyl v).mp hv).2)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
