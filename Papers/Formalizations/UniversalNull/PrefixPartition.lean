import Formalizations.UniversalNull.PrefixEvent
import Formalizations.UniversalNull.PrefixUniform

/-! A box at depth a is the union of the internally finite family
of its refinements at any depth m at least a. The indices are ordinary
ground-model finite words, even when the inputs of interest are new. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Pattern_d / pattern_m (P C I a m E) in M using K₀ :=
  ⟪near_sat_l(P,C,I,a,E) ∧ ∀ c y, entry_sat_l(c,y,E) → y ⊆ m⟫

theoremₛ patterns (hw : M.IsOmega w) (hm : M.mem m w) (fin : Finite_d pairs w C)
    (P I a : M.Domain) :
    ∃ L, Finite_d pairs w L ∧ ∀ E, M.mem E L ↔ Pattern_d pairs P C I a m E := by
  obtainₛ W,pw := ⟪𝒫(m)⟫
  obtainₛ K,cw := ⟪C × W⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(K)⟫
  have fq := ZF.finite_power_l zf pairs hw (ZF.finite_product_l pairs zf hw fin (small_words Z hw hm pw) cw) pq
  obtainₛ L,cut := ⟪E ∈ Q | pattern_sat_l(P,C,I,a,m,E)⟫ using pairs
  refine ⟨L,ZF.finite_subset_l pairs zf fq (fun E h => ((cut E).mp h).1),
    fun E => (cut E).trans ⟨And.right,?_⟩⟩
  intro pat
  refine ⟨(pq E).mpr ?_,pat⟩
  intro r hr
  obtain_dep ⟨c,y,ry⟩ := pat.1.1.1.1 r hr
  have cy : ent c y E := ⟨r,ry,hr⟩
  exact (cw r).mpr ⟨c,pat.1.1.input_mem_of_pairMember cy,y,(pw y).mpr (pat.2 c y cy),ry⟩

theoremₛ event_sub (am : M.MemberSubset a m)
    (ev : Event_d M P C J o e a I U) (sub : Event_d M P C J o e m E Y)
    (near : Near_d pairs P C I a E) : M.MemberSubset Y U := by
  intro x hx
  obtain ⟨xp,read⟩ := (sub x).mp hx
  refine (ev x).mpr ⟨xp,?_⟩
  intro c hc k i b y ct cy
  obtain_dep ⟨v,_,cv⟩ := near.1.2.2 c hc
  obtain ⟨on',off,bits⟩ := read c hc k i b v ct cv
  exact ⟨on',off,fun s hs u bit => (near.2 c y v cy cv s hs).trans (bits s (am s hs) u bit)⟩

theoremₛ refine_point (hw : M.IsOmega w) (power : pow P w) (grid : Bits_d M w C J o e)
    (lay : Layout_d M P n N C) (hm : M.mem m w) (am : M.MemberSubset a m)
    (fn : M.IsSetFunctionFromTo pairs I C P) (rd : Read_d M C J o e a I x) :
    ∃ E, Pattern_d pairs P C I a m E ∧ Read_d M C J o e m E x := by
  obtainₛ E,fe,graph := ⟪c ∈ C ↦ y ∈ P | ∀ j, j ∈ y ↔ j ∈ m ∧
    ∃ u ∈ x, bit_sat_l(J,c,j,e,u)⟫ using pairs
  case total =>
    intro c _
    obtainₛ y,cut := ⟪j ∈ m | ∃ u ∈ x, bit_sat_l(J,c,j,e,u)⟫
    exact ⟨y,cut⟩
  case unique => exact fun _ _ y v fy fv => Z.1.eq_of_same_members y v (fun j => (fy j).trans (fv j).symm)
  case bound => exact fun _ y _ fy => (power y).mpr (fun j h =>
    (hw.isOrdinal kp).transitive m hm j ((fy j).mp h).1)
  have read c y (cy : ent c y E) j (hj : M.mem j m) u (bit : Bit_d M J c j e u) :
      M.mem j y ↔ M.mem u x := by
    have q := ((graph c y).mp cy).2
    refine ⟨fun h => ?_,fun ux => (q j).mpr ⟨hj,u,ux,bit⟩⟩
    obtain_dep ⟨_,v,vx,bv⟩ := (q j).mp h
    exact (grid.2.2.2.2.1 c j e v u bv bit) ▸ vx
  refine ⟨E,⟨⟨fe,?_⟩,fun c y cy j h => ((((graph c y).mp cy).2 j).mp h).1⟩,?_⟩
  · intro c y v cy cv j hj
    have hc := fn.input_mem_of_pairMember cy
    obtain_dep ⟨k,_,i,_,b,ct,_⟩ := lay.1 c hc
    have jm := am j hj
    obtain_dep ⟨u,_,bit⟩ := grid.2.2.2.1 c hc j ((hw.isOrdinal kp).transitive m hm j jm) e grid.2.1
    exact ((rd c hc k i b y ct cy).2.2 j hj u bit).trans (read c v cv j jm u bit).symm
  intro c hc k i b y ct cy
  obtain_dep ⟨v,_,cv⟩ := fn.2.2 c hc
  obtain ⟨on',off,_⟩ := rd c hc k i b v ct cv
  exact ⟨on',off,read c y cy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
