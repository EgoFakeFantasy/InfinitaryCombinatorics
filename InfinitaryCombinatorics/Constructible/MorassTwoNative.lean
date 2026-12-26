import InfinitaryCombinatorics.Constructible.MorassTwoDimensions

/-! # External cardinal bounds on represented two-dimensional diagrams

Both successor cardinals here are the specified ambient successors.
The constructible specialization states the corresponding two explicit
agreement hypotheses. The count of embeddings is by injection into the
internal family of codes.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

variable {κ : Cardinal.{u}} {U : M.Domain} {α β γ : Ordinal.{u}}

namespace Chart.ReadsFamily
variable {C : Chart E D (Order.succ β) γ} {h : C.Laws}
variable {S : Stages (C.native h) (Order.succ κ.ord).ToType}
variable (B : C.ReadsFamily h U S.θ S.F) (w : UpperSizes E U S.θ)
include B w

theorem small {i j : (Order.succ κ.ord).ToType} (ij : i < j) (jt : j < ⊤) :
    #(S.F i j) < κ := by
  have jk : M.mem (E.point j) (E.val κ.ord) := E.top_point κ.ord ▸ E.point_lt.mpr jt
  obtain ⟨A,c⟩ := B.cell j
  obtain ⟨F,fib,size⟩ := w.light _ jk _ _ c _ (E.point_lt.mpr ij)
  have get (p : S.F i j) : ∃ m, M.mem m F ∧ C.Reads h m p.val := by
    obtain ⟨m,⟨_,v,V,z,t⟩,r⟩ := B.put ij p.property
    obtain ⟨rfl,rfl⟩ := B.table.eq (E.point_mem j) z c
    exact ⟨m,(fib _).mpr t,r⟩
  choose g mem read using get
  apply Ordinals.small_of_codes (E := E) size g mem
  intro p q eq
  exact Subtype.ext ((read p).unique (eq.symm ▸ read q))

end Chart.ReadsFamily

namespace Universe

/-- Read the internal regularity and both true successor parameters
of a single code, without any comparison to the ambient successors. -/
theorem morass_two_iff (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ) :
    NativeMorassTwo inner α β γ ↔
      ExistsTwo_d (pairs innerZF) (inner.val α) (inner.val β) (inner.val γ) := by
  have e := (successor_iff _ _).mpr s
  have l := (h.base.next e).2
  exact native_two_iff h.base e (inner.lt.mp (l.next ((successor_iff _ _).mpr t)).1).le

/-- Equivalence with the relativized universal sentence, not a proof
of the existence assertion. -/
theorem native_morass_two_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL Jensen.MorassTwo.statement) ↔
      ∀ α β γ : Ordinal.{u}, RegularInL α → SuccessorInL α β → SuccessorInL β γ →
        NativeMorassTwo inner α β γ := by
  rw [relativized_iff,Jensen.MorassTwo.statement_iff innerZF]
  constructor
  · intro d a b c h s t
    exact (morass_two_iff h s t).mpr (d _ _ _ _ inner.omega ⟨h.2.isCardinal,inner.into h.1⟩
      h.2 ((successor_iff _ _).mpr s) ((successor_iff _ _).mpr t))
  intro d w k t u hw hk r ht hu
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals r.isCardinal.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  obtain ⟨c,rfl⟩ := inner_ordinals hu.1
  have p : RegularInL a := ⟨inner.lt.mp hk.2,r⟩
  have q := (successor_iff a b).mp ht
  have t := (successor_iff b c).mp hu
  exact (morass_two_iff p q t).mp (d a b c p q t)

/-- A fixed witness with both cardinals computed correctly gives the
full ambient predicate on the very same levels, arrows and embeddings. -/
theorem simplified_two_of_code (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (base : Base E.zf (E.val omega0) (E.val (Order.succ κ).ord))
    {C : Chart E D (Order.succ (Order.succ κ).ord) (Order.succ (Order.succ κ)).ord}
    {h : C.Laws} {S : Stages (C.native h) (Order.succ κ.ord).ToType}
    (B : C.ReadsFamily h U S.θ S.F) (d : C.Dimensions) (l : C.LowRows κ.ord)
    (w : UpperSizes E U S.θ) : S.Simplified κ := by
  have sk : ℵ₀ < Order.succ κ := unc.trans (Order.lt_succ _)
  have lower : (C.native h).Simplified (Order.succ κ) := by
    refine ⟨?_,sk,top_typein _,C.lower,h.root _ (by
      rintro ⟨i,m⟩
      exact (not_lt_of_ge bot_le) m),C.top_order_type d,
      fun i m => ⟨h.inhabited i,C.level_small d m⟩,
      fun _ _ a b => C.restricted_small h d base a b,(C.presents h).fork⟩
    exact Cardinal.isRegular_succ unc.le
  refine ⟨reg,unc,top_typein _,lower,?_,?_,?_,fun _ _ ij jt => B.small w ij jt⟩
  · intro i hi
    have p : M.mem (E.point i) (E.val κ.ord) := E.into (lt_ord.mpr hi)
    exact lt_ord.mp (l _ p)
  · exact E.point_inj ((w.top _ (E.top_point κ.ord)).trans (E.top_point _).symm)
  intro i hi
  have m : M.mem (E.point i) (E.val κ.ord) := E.top_point κ.ord ▸ E.point_lt.mpr hi
  exact ⟨B.positive i,lt_ord.mp (w.bound i m)⟩

/-- External readback from an actual internal system at the two
specified successors. There is no implicit successor agreement. -/
theorem simplified_two_of_successors (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (s : SuccessorInL κ.ord (Order.succ κ).ord)
    (t : SuccessorInL (Order.succ κ).ord (Order.succ (Order.succ κ)).ord)
    {D U : L.{u}.Domain}
    (sys : System_d (pairs innerZF) (inner.val κ.ord) (inner.val (Order.succ κ).ord)
      (inner.val (Order.succ (Order.succ κ)).ord) D U) :
    ∃ C : Chart inner D (Order.succ (Order.succ κ).ord) (Order.succ (Order.succ κ)).ord,
      ∃ h : C.Laws, ∃ S : Stages (C.native h) (Order.succ κ.ord).ToType,
        S.Simplified κ ∧ C.ReadsFamily h U S.θ S.F := by
  have r := (RegularInL.of_cardinal unc reg).base
  have ht := (successor_iff _ _).mpr s
  have p := (r.next ht).2
  have l := (inner.lt.mp (p.next ((successor_iff _ _).mpr t)).1).le
  obtain ⟨C,h,S,B,d,q,w⟩ := (two_code_iff r ht l).mp sys
  exact ⟨C,h,S,simplified_two_of_code unc reg p B d q w,B⟩

end Universe
end InfinitaryCombinatorics.Constructible
