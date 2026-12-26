import InfinitaryCombinatorics.Constructible.MorassTwoPattern
import InfinitaryCombinatorics.Constructible.MorassTwoLower
import InfinitaryCombinatorics.Constructible.MorassTwoLevelCompletion

/-! # Marked morasses in L and the level criterion

The first application keeps both internal successors. For ordinary
cardinal statements we compare each relevant successor explicitly.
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
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}

variable {α β γ : Ordinal.{u}} {κ : Cardinal.{u}}

theorem prepared_code_iff {O : Ordinals.{u,v} M}
    (base : Base O.zf (O.val omega0) (O.val α)) (l : α ≤ β) :
    Simplified_d (pairs O.zf) (O.val α) (O.val β) D ∧ Pattern_d D (O.val α) ↔
      ∃ C : Chart O D (Order.succ α) β, ∃ h : C.Laws, C.Dimensions ∧
        Prepared (C.native h) ⊤ := by
  rw [← frame_iff base]
  constructor
  · rintro ⟨d,p⟩
    obtain ⟨C,h,m⟩ := Chart.of_frame l d
    exact ⟨C,h,m,(C.prepared_iff h).mp p⟩
  rintro ⟨C,h,m,p⟩
  exact ⟨C.frame h m,(C.prepared_iff h).mpr p⟩

namespace Universe

theorem prepared_in_L (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ) :
    PreparedLower_d (pairs innerZF) (inner.val α) (inner.val β) (inner.val γ) := by
  have m := FirstOrderSemantics.sound_l zf Jensen.MorassTwo.prepare_in_L_derives
  exact (prepare_iff innerZF).mp ((relativized_iff _).mp m) _ _ _ _ inner.omega
    ⟨h.2.isCardinal,inner.into h.1⟩ h.2 ((successor_iff _ _).mpr s) ((successor_iff _ _).mpr t)

/-- One fixed pair of diagrams with small proper levels, marked points
and no cofinal arrows into proper limits. -/
theorem prepared_pair (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ) :
    ∃ V D : L.{u}.Domain, ∃ B : Chart inner V (Order.succ α) β, ∃ g : B.Laws,
      ∃ C : Chart inner D (Order.succ β) γ, ∃ a : C.Laws,
        B.Dimensions ∧ C.Dimensions ∧ C.LowRows α ∧ Prepared (B.native g) ⊤ ∧
          Prepared (C.native a) ⊤ ∧ MorassTwo.Short (C.native a) ⊤ ∧
          Copies_d (inner.val α) V D ∧
          ((∃ U W, LevelPieces_d (pairs innerZF) D U W (inner.val α) (inner.val β)) ↔
            ∃ T, System_d (pairs innerZF) (inner.val α) (inner.val β) (inner.val γ) D T) := by
  have ht := (successor_iff _ _).mpr s
  obtain ⟨kt,next⟩ := h.base.next ht
  have ab := (inner.lt.mp kt).le
  have bc := (inner.lt.mp (next.next ((successor_iff _ _).mpr t)).1).le
  obtain ⟨V,D,v,p,⟨d,n,_⟩,q,c⟩ := (prepared_in_L h s t).2
  obtain ⟨B,g,b,o⟩ := (prepared_code_iff h.base ab).mp ⟨v,p⟩
  obtain ⟨C,a,r,z⟩ := (prepared_code_iff next bc).mp ⟨d,q⟩
  exact ⟨V,D,B,g,C,a,b,r,(C.low_iff ab).mp n,o,z,C.short_of_prepared a z,c,
    level_criterion h.base ht d n q⟩

theorem marked_of_successors (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (s : SuccessorInL κ.ord (Order.succ κ).ord)
    (t : SuccessorInL (Order.succ κ).ord (Order.succ (Order.succ κ)).ord) :
    ∃ V D : L.{u}.Domain,
      ∃ B : Chart inner V (Order.succ κ.ord) (Order.succ κ).ord, ∃ g : B.Laws,
      ∃ C : Chart inner D (Order.succ (Order.succ κ).ord) (Order.succ (Order.succ κ)).ord,
      ∃ h : C.Laws, (B.native g).Simplified κ ∧ (C.native h).Simplified (Order.succ κ) ∧
        Prepared (B.native g) ⊤ ∧ Prepared (C.native h) ⊤ ∧
        MorassTwo.Short (B.native g) ⊤ ∧ MorassTwo.Short (C.native h) ⊤ ∧
        (∀ i, #(Iio i) < κ → #(C.L i) < κ) ∧
        Copies_d (inner.val κ.ord) V D := by
  have r := RegularInL.of_cardinal unc reg
  have l := (r.base.next ((successor_iff _ _).mpr s)).2
  have sk : ℵ₀ < Order.succ κ := unc.trans (Order.lt_succ _)
  obtain ⟨V,D,B,g,C,h,a,q,low,p,z,short,copy,_⟩ := prepared_pair r s t
  have bc : (B.native g).Simplified κ :=
    ⟨reg,unc,top_typein _,B.lower,g.root _ (by rintro ⟨_,w⟩; exact (not_lt_of_ge bot_le) w),
      B.top_order_type a,fun i x => ⟨g.inhabited i,B.level_small a x⟩,
      fun _ _ x y => B.restricted_small g a r.base x y,(B.presents g).fork⟩
  have cc : (C.native h).Simplified (Order.succ κ) :=
    ⟨Cardinal.isRegular_succ unc.le,sk,top_typein _,C.lower,
      h.root _ (by rintro ⟨_,w⟩; exact (not_lt_of_ge bot_le) w),
      C.top_order_type q,fun i x => ⟨h.inhabited i,C.level_small q x⟩,
      fun _ _ x y => C.restricted_small h q l x y,(C.presents h).fork⟩
  exact ⟨V,D,B,g,C,h,bc,cc,p,z,B.short_of_prepared g p,short,
    fun _ x => lt_ord.mp (low _ (inner.into (lt_ord.mpr x))),copy⟩

end Universe

end InfinitaryCombinatorics.Constructible
