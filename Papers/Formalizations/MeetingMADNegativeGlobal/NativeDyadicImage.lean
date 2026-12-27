import Formalizations.MeetingMADNegativeGlobal.NativeDyadicArithmetic
import Formalizations.MeetingMADNegativeInner.DyadicIdealClosure

namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W : M.Domain}

section Image
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : M.IsOmega w) (nat : N.IsOmega (e w))
include Z C inj full hw nat

theorem image_finite_arity {n k : M.Domain} (hn : M.mem n w) (hk : M.mem k w)
    (ar : DyadicRowArity_d pairs n k) : DyadicRowArity_d (pairing C) (e n) (e k) := by
  obtain_dep ⟨P,pow,card⟩ := ar
  obtain_dep ⟨j,bj⟩ := card.2
  let zn := ZFC.models_zf_l C
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  refine ⟨e P,image_finite_power Z C e inj full hw nat hn pow,?_,e j,?_,?_⟩
  · have hkw := mem.mpr hk
    refine ⟨(nat.isOrdinal (ZF.modelsKP zn)).mem hkw,?_⟩
    intro m hm eq
    obtain_dep ⟨f,b⟩ := eq.symm zn (pairing C)
    exact ZF.finite_ordinal_not_le_l (pairing C) zn nat (e k) hkw m hm ⟨f,b.1⟩
  · exact image_injection_l e inj full bj.1
  · intro p hp
    obtain ⟨p₀,hp₀,rfl⟩ := (full P p).mp hp
    obtain_dep ⟨a,ha,ap⟩ := bj.2 p₀ hp₀
    exact ⟨e a,mem.mpr ha,(image_entry_iff_l e inj full (KP.exists_pair kp) C.1 _ _ _).mp ap⟩

theorem image_dyadic_grid (grid : DyadicGrid_d pairs w K W) :
    DyadicGrid_d (pairing C) (e w) (e K) (e W) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  refine ⟨image_function_l e inj full grid.1,?_,?_⟩
  · intro i k ik
    obtain_dep ⟨i₀,k₀,ik₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full ik
    exact image_finite_arity Z C e inj full hw nat (grid.1.input_mem_of_pairMember ik₀)
      (grid.1.output_mem_of_pairMember ik₀) (grid.2.1 i₀ k₀ ik₀)
  · intro p
    constructor
    · intro hp
      obtain ⟨p₀,hp₀,rfl⟩ := (full W p).mp hp
      obtain_dep ⟨i,hi,k,a,ik,ak,key⟩ := (grid.2.2 p₀).mp hp₀
      exact ⟨e i,mem.mpr hi,e k,e a,(edge _ _ _).mp ik,mem.mpr ak,image_kpair_l e full key⟩
    · rintro ⟨i,hi,k,a,ik,ak,key⟩
      obtain_dep ⟨i₀,k₀,ik₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full ik
      obtain ⟨a₀,ha₀,rfl⟩ := (full k₀ a).mp ak
      obtain_dep ⟨p₀,key₀⟩ := pairs.total i₀ a₀
      have eq := kpair_unique_l N C.1 (image_kpair_l e full key₀) key
      subst p
      exact mem.mpr ((grid.2.2 p₀).mpr ⟨i₀,mem.mp hi,k₀,a₀,ik₀,ha₀,key₀⟩)

end Image

variable (M : Structure.{u}) in
set_predicate HitSection_d / hitSection_m (K Y i B) in M :=
  ⟪∃ k, entry_sat_l(i,k,K) ∧ dyadicSection_sat_l(Y,k,i,B)⟫

/-- Construct the actual hit-section sequence of a new source subset,
not an external countable selection. -/
theorem hit_sections_exists (hw : M.IsOmega w)
    (arity : M.IsSetFunctionFromTo pairs K w w) (Y : M.Domain) :
    ∃ T, (∀ i, M.mem i w → ∃ B, Entry_d M i B T ∧
      ∀ k, Entry_d M i k K → M.MemberSubset B k) ∧
      (∀ i B D, Entry_d M i B T → Entry_d M i D T → B = D) ∧
      (∀ i k B, Entry_d M i k K → Entry_d M i B T → DyadicSection_d M Y k i B) := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  let ψ : BinarySchema 2 := { code := closedₛ hitSection_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let env := ((Definable.nilEnv K).push K).push Y
  have read i B : ψ.denote env i B ↔ HitSection_d M K Y i B := by
    simp only [ψ,schema_eval,hitSection_sat_l M Z.1]
    rfl
  obtain_dep ⟨T,fn,law⟩ := ZFC.uniformize_formula_l pairs Z ψ env (X := w) (Y := P) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := arity.2.2 i hi
    obtain_dep ⟨B,sec⟩ := dyadic_section_exists Z Y i k
    exact ⟨B,(pow B).mpr (fun a ha => (hw.isOrdinal kp).transitive k hk a ((sec a).mp ha).1),
      (read i B).mpr ⟨k,ik,sec⟩⟩)
  have decoder i k B (ik : Entry_d M i k K) (iB : Entry_d M i B T) :
      DyadicSection_d M Y k i B := by
    obtain_dep ⟨m,im,sec⟩ := (read i B).mp (law i B iB)
    exact (arity.1.2 i m k im ik) ▸ sec
  refine ⟨T,?_,fn.1.2,decoder⟩
  intro i hi
  obtain_dep ⟨B,hB,iB⟩ := fn.2.2 i hi
  exact ⟨B,iB,fun k ik a ha => ((decoder i k B ik iB a).mp ha).1⟩

/-- Every new source subset has one actual old finite menu of all its
row hit sets, by the actual captured width function. -/
theorem captured_hit_menu {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (arity : M.IsSetFunctionFromTo pairs K w w) {h X : M.Domain}
    (bh : Narrow.Budget_d pairs w h) (family : Narrow.Tests_d pairs w X)
    (captured : Narrow.Captured_d (pairing C) (e w) (e X)) (Y : N.Domain) :
    ∃ S, PacketMenus.Menu_d pairs w K h S ∧
      ∀ i k B, Entry_d N i k (e K) → DyadicSection_d N Y k i B →
        Entry_d N i B (e S) := by
  have en : N.IsSetFunctionFromTo (pairing C) (e K) (e w) (e w) := image_function_l e inj full arity
  obtain_dep ⟨T,hits,unique,decode⟩ := hit_sections_exists C nat en Y
  obtain_dep ⟨S,menu,caught⟩ := PacketMenus.capture_packet_menu Z C e inj full hw nat arity bh family captured T hits unique
  refine ⟨S,menu,?_⟩
  intro i k B ik sec
  have hi := en.input_mem_of_pairMember ik
  obtain_dep ⟨A,iA,_⟩ := hits i hi
  have eq : A = B := C.1.eq_of_same_members _ _ (fun a => (decode i k A ik iA a).trans (sec a).symm)
  exact eq ▸ caught i A hi iA

#print axioms image_finite_arity
#print axioms image_dyadic_grid
#print axioms hit_sections_exists
#print axioms captured_hit_menu
end Formalizations.MeetingMADNegativeGlobal
