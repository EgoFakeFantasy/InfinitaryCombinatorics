import BlockTrace
import PrefixContinuum

/-! Each trace of an exceptional subfamily is countable. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
/-- A local criterion on the subsets of a checked set already present
in one prefix. The family Y itself is only a parameter of the last row. -/
def SmallTrace (w X b B R D V : M.Domain) (U : M.Domain → Prop)
    (e : M.Domain → (later).Domain) (Y : (later).Domain) : Prop :=
  ∀ (j : (early).Domain → (later).Domain) (h : PrefixMap Z B R D V U j)
    (i : M.Domain → (early).Domain),
    (∀ a s, Check_d M b a s → Qval_d M B R B cut s (i a)) →
    (∀ a, j (i a) = e a) → ∀ Q, (early).MemberSubset Q (i X) →
    (∀ x, x ∈ Q → j x ∈ Y) → (early).CardinalLessOrEqual (pairing h.zfc) Q (i w)

/-- Compare the trace in the final model with its realization by
the cut generic in the prefix. The prefix only needs the ground
decision table. The final endpoints need not have a name there. -/
theoremₛ row_bound (st : Row_stage_d M α B R b)
    {j : (early).Domain → (later).Domain} (h : PrefixMap Z B R D V U j)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {G Y S : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ p, U p ∧ e p = y)
    (old : SmallTrace Z w X b B R D V U e Y)
    (table : ∀ x, M.mem x X → (e x ∈ Y ↔ ∃ p, U p ∧ Entry_d M x p H))
    (trace : Part_d (later) (e X) (e H) G (e B) S) :
    (later).CardinalLessOrEqual (pairing ez) S (e w) := by
  obtain_dep ⟨p,hp⟩ := h.generic.inhabited
  have gb := h.generic.upward p b hp st.base (st.top p (h.generic.proper p hp).1)
  obtain_dep ⟨i,ci,full,mono⟩ := check_map_l st.order zf h.generic gb
  have comm a : j (i a) = e a := by
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (h.names _ _ (ci a s cs)) (chk a s cs)
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf st.base
  obtain_dep ⟨T,gv⟩ := name_value_l (R := R) (z := B) (U := cut) name.1
  have pre := gname_value_l zf st.order h.generic name gv i ci
  obtain_dep ⟨Q,law⟩ := part h.zfc (i X) (i H) T (i B)
  have mem {x y} : i x ∈ i y ↔ M.mem x y := image_member_l i mono full
  obtain_dep ⟨g,hg⟩ := old j h i ci comm Q (fun x hx => ((law x).mp hx).1) (by
      intro y hy
      obtain ⟨hyX,test⟩ := (law y).mp hy
      obtain ⟨x,hx,rfl⟩ := (full X y).mp hyX
      obtain_dep ⟨q,hq,_,edge⟩ := (seen_iff Z h.zfc i mono full pre).mp test
      rw [comm x]
      exact (table x hx).mpr ⟨q,hq.2,edge⟩)
  rw [← comm w]
  refine small_subset ez (X := j Q) ?_ ⟨j g,image_injection_l j h.injective h.full hg⟩
  intro y hy
  obtain ⟨hyX,test⟩ := (trace y).mp hy
  obtain ⟨x,hx,rfl⟩ := (all X y).mp hyX
  obtain_dep ⟨q,hq,qb,edge⟩ := (seen_iff Z ez e inj all filter).mp test
  exact (h.full Q _).mpr ⟨i x,(law _).mpr ⟨mem.mpr hx,
    (seen_iff Z h.zfc i mono full pre).mpr ⟨q,⟨qb,hq⟩,qb,edge⟩⟩,comm x⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
