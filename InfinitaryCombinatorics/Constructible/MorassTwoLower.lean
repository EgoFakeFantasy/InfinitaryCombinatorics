import InfinitaryCombinatorics.Constructible.MorassTwoNative
import MorassTwoExtension

/-! # Reading the protected Jensen construction

The existence result of this file has a common initial segment of two
gap-one diagrams. The shared part includes the arrows, not only the
ordinal widths. A gap-two upper family requires additional work.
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


variable {α β γ : Ordinal.{u}} {κ : Cardinal.{u}} {V : M.Domain}

namespace Chart
variable (C : Chart E D (Order.succ β) γ) (h : C.Laws)

theorem low_maps (low : ∀ j, M.mem j (E.val κ.ord) → Light_d (pairs E.zf) (E.val κ.ord) D j)
    {i j : (Order.succ β).ToType} (ij : i < j) (small : #(Iio j) < κ) :
    #((C.native h).restrictions i j) < κ := by
  have jk : M.mem (E.point j) (E.val κ.ord) := E.into (lt_ord.mpr small)
  obtain ⟨F,fib,size⟩ := low _ jk _ _ (C.cell j) _ (E.point_lt.mpr ij)
  rw [← Arrow.fibre_card ij]
  have member (p : Arrow.fibre (C.native h) i j) : M.mem (C.code h p.val) F := by
    have b := C.member_code h p.val
    rw [p.property.1,p.property.2] at b
    exact (fib _).mpr b.2
  apply Ordinals.small_of_codes (E := E) size (fun p => C.code h p.val) member
  intro p q e
  exact Subtype.ext (C.code_inj h (p.property.1.trans q.property.1.symm)
    (p.property.2.trans q.property.2.symm) e)

/-- Equality of the two internal ordinal rows gives an actual order
isomorphism on their native labels, with no change in ordinal code. -/
theorem match_labels (B : Chart E V (Order.succ α) β)
    {i : (Order.succ α).ToType} {j : (Order.succ β).ToType}
    (eq : B.width i = C.width j) :
    ∃ e : B.L i ≃o C.L j, ∀ p : B.L i, E.point (e p).val = E.point p.val := by
  have pts (p : B.L i) : ∃ q : C.L j, E.point q.val = E.point p.val := by
    have m : M.mem (E.point p.val) (C.width j) := eq ▸ p.property
    obtain ⟨q,hq,e⟩ := C.labels m
    exact ⟨⟨q,hq⟩,e.symm⟩
  choose f read using pts
  have onto : Function.Surjective f := by
    intro q
    have m : M.mem (E.point q.val) (B.width i) := eq.symm ▸ q.property
    obtain ⟨p,hp,e⟩ := B.labels m
    exact ⟨⟨p,hp⟩,Subtype.ext (E.point_inj ((read ⟨p,hp⟩).trans e.symm))⟩
  have strict : StrictMono f := by
    intro p q l
    apply E.point_lt.mp
    rw [read,read]
    exact E.point_lt.mpr l
  exact ⟨StrictMono.orderIsoOfSurjective f strict onto,read⟩

end Chart

namespace Universe

theorem shared_in_L (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ) :
    CanExtend_d (pairs innerZF) (inner.val α) (inner.val β) (inner.val γ) := by
  have m := FirstOrderSemantics.sound_l zf Jensen.MorassTwo.extension_in_L_derives
  exact (extension_iff innerZF).mp ((relativized_iff _).mp m) _ _ _ _ inner.omega
    ⟨h.2.isCardinal,inner.into h.1⟩ h.2 ((successor_iff _ _).mpr s) ((successor_iff _ _).mpr t)

theorem lower_of_successors (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (s : SuccessorInL κ.ord (Order.succ κ).ord)
    (t : SuccessorInL (Order.succ κ).ord (Order.succ (Order.succ κ)).ord) :
    ∃ V D : L.{u}.Domain,
      ∃ B : Chart inner V (Order.succ κ.ord) (Order.succ κ).ord, ∃ g : B.Laws,
      ∃ C : Chart inner D (Order.succ (Order.succ κ).ord) (Order.succ (Order.succ κ)).ord,
      ∃ h : C.Laws, (B.native g).Simplified κ ∧ (C.native h).Simplified (Order.succ κ) ∧
        (∀ i, #(Iio i) < κ → #(C.L i) < κ) ∧
        (∀ i j, i < j → #(Iio j) < κ → #((C.native h).restrictions i j) < κ) ∧
        Copies_d (inner.val κ.ord) V D := by
  have r := RegularInL.of_cardinal unc reg
  have l := (r.base.next ((successor_iff _ _).mpr s)).2
  have sk : ℵ₀ < Order.succ κ := unc.trans (Order.lt_succ _)
  obtain ⟨V,D,v,⟨d,n,m⟩,copy⟩ := (shared_in_L r s t).2
  obtain ⟨B,g,a⟩ := Chart.of_frame (ord_mono (Order.lt_succ κ).le) ((frame_iff r.base).mpr v)
  obtain ⟨C,h,q⟩ := Chart.of_frame (ord_mono (Order.lt_succ (Order.succ κ)).le)
    ((frame_iff l).mpr d)
  have bc : (B.native g).Simplified κ :=
    ⟨reg,unc,top_typein _,B.lower,g.root _ (by rintro ⟨_,w⟩; exact (not_lt_of_ge bot_le) w),
      B.top_order_type a,fun i x => ⟨g.inhabited i,B.level_small a x⟩,
      fun _ _ x y => B.restricted_small g a r.base x y,(B.presents g).fork⟩
  have cc : (C.native h).Simplified (Order.succ κ) :=
    ⟨Cardinal.isRegular_succ unc.le,sk,top_typein _,C.lower,
      h.root _ (by rintro ⟨_,w⟩; exact (not_lt_of_ge bot_le) w),
      C.top_order_type q,fun i x => ⟨h.inhabited i,C.level_small q x⟩,
      fun _ _ x y => C.restricted_small h q l x y,(C.presents h).fork⟩
  have low := (C.low_iff (ord_mono (Order.lt_succ κ).le)).mp n
  exact ⟨V,D,B,g,C,h,bc,cc,fun _ x => lt_ord.mp (low _ (inner.into (lt_ord.mpr x))),
    fun _ _ x y => C.low_maps h m x y,copy⟩

end Universe
end InfinitaryCombinatorics.Constructible
