import Formalizations.UniversalNull.PrefixCount

/-! Multiplication by the size of the prefix word space preserves
and reflects the exact inequality on empirical word counts. -/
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

theoremₛ scale (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hk : M.mem k w) (hm : M.mem m w) (nk : plus l n k) (nm : plus j n m)
    (sub : M.MemberSubset X P) (slice : Slice_d pairs w P n a X Y)
    (pd : pow D k) (pe : pow E l) (pu : pow U m) (pv : pow V j)
    (wa : Words_d M m X A) (wb : Words_d M j Y B) :
    CantorMass.Upper_d pairs D A U ↔ CantorMass.Upper_d pairs E B V := by
  obtainₛ S,ps := ⟪𝒫(n)⟫
  obtainₛ I,sd := ⟪S × D⟫ using pairs
  obtainₛ J,su := ⟪S × U⟫ using pairs
  obtainₛ K,da := ⟪D × A⟫ using pairs
  obtainₛ L,sk := ⟪S × K⟫ using pairs
  obtainₛ W,ia := ⟪I × A⟫ using pairs
  obtainₛ T,eb := ⟪E × B⟫ using pairs
  obtain ⟨ie,ei⟩ := power_count Z hw power hn hk nk ps pd pe sd
  obtain ⟨jv,vj⟩ := power_count Z hw power hn hm nm ps pu pv su
  obtain ⟨ab,ba⟩ := word_count Z hw power hn hm nm sub slice wa wb
  constructor
  · intro h
    have lu := product Z sk su (CantorMass.refl Z S) (up Z h da)
    exact ⟨T,eb,trans Z (product Z eb ia ei ba)
      (trans Z (assoc Z sd ia da sk) (trans Z lu jv))⟩
  intro h
  have fa := ZF.finite_subset_l pairs zf (small_words Z hw hm pu)
    (show M.MemberSubset A U from fun x hx => (pu x).mpr ((wa x).mp hx).2)
  have fk := ZF.finite_product_l pairs zf hw (small_words Z hw hk pd) fa da
  have lj := trans Z (unassoc Z sd ia da sk) (trans Z (product Z ia eb ie ab)
    (trans Z (up Z h eb) vj))
  exact ⟨K,da,divide Z hw fk (small_words Z hw hn ps) ((ps n).mpr (fun _ h => h)) sk su lj⟩

theoremₛ add_ge (hw : M.IsOmega w) (hn : M.mem n w) (hm : M.mem m w)
    (sum : plus j n m) : M.MemberSubset m j := by
  have wo := hw.isOrdinal kp
  rcases ZF.ordinalAddition_right_eq_or_mem zf pairs (wo.mem hn) (wo.mem hm) sum with eq | lt
  · exact fun _ h => eq ▸ h
  exact (wo.mem (ZF.ordinalAddition_mem_omega zf pairs hw hn hm sum)).transitive.memberSubset lt

theoremₛ tiny_slice (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hk : M.mem k w) (nk : plus l n k) (sub : M.MemberSubset X P)
    (slice : Slice_d pairs w P n a X Y) :
    Tiny_d pairs w k X ↔ Tiny_d pairs w l Y := by
  obtainₛ D,pd := ⟪𝒫(k)⟫
  obtainₛ E,pe := ⟪𝒫(l)⟫
  have wo := hw.isOrdinal kp
  constructor
  · intro small
    obtain_dep ⟨i,hi,after⟩ := cost_at Z small pd
    obtain_dep ⟨r,ni,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
    refine ⟨E,pe,r,ZF.ordinalAddition_mem_omega zf pairs hw hn hi ni,?_⟩
    intro j hj rj V B pv wb
    have out : ¬ M.mem j n := fun jn => KP.mem_irrefl_d kp j
      (rj j (ZF.ordinalAddition_left_member_mem_value zf pairs (wo.mem hn) (wo.mem hi) jn ni))
    obtain_dep ⟨m,hm,nm⟩ := offset Z hw hn hj out
    have im : M.MemberSubset i m := by
      intro t ti
      obtain_dep ⟨u,nt,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((wo.mem hi).mem ti)
      exact (ZF.ordinalAddition_values_mem_iff zf pairs (wo.mem hn) ((wo.mem hi).mem ti)
        (wo.mem hm) nt nm).mp (rj u
          ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hi) ni).mpr (.inr ⟨t,ti,nt⟩)))
    obtainₛ U,pu := ⟪𝒫(m)⟫
    obtain_dep ⟨A,wa⟩ := words Z m X
    exact (scale Z hw power hn hk hm nk nm sub slice pd pe pu pv wa wb).mp
      (after m hm im U A pu wa)
  intro small
  obtain_dep ⟨i,hi,after⟩ := cost_at Z small pe
  refine ⟨D,pd,i,hi,?_⟩
  intro m hm im U A pu wa
  obtain_dep ⟨j,nm,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hm)
  obtainₛ V,pv := ⟪𝒫(j)⟫
  obtain_dep ⟨B,wb⟩ := words Z j Y
  exact (scale Z hw power hn hk hm nk nm sub slice pd pe pu pv wa wb).mpr
    (after j (ZF.ordinalAddition_mem_omega zf pairs hw hn hm nm)
      (fun t h => add_ge Z hw hn hm nm t (im t h)) V B pv wb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
