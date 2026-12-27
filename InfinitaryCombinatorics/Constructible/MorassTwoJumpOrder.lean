import InfinitaryCombinatorics.Constructible.MorassTwoJumpLift
import InfinitaryCombinatorics.Constructible.MorassTwoPanels

/-! # External well-foundedness of the jump relation

For an arbitrary model only the direction from external well-foundedness
to the internal test is unconditional. A rank whose range is read on a
well-ordered axis gives the reverse implication. In the actual constructible
universe all the column ranks have such axes.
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


structure RecordedJump (D U V H p z : M.Domain) where
  row : M.Domain
  support : M.Domain
  value : M.Domain
  occurs : GapRecord_d D U V H p z row support value

namespace RecordedJump
variable {U V h p z N T : M.Domain}

def Below (r s : RecordedJump D U V h p z) : Prop :=
  M.mem s.row r.row ∧ SupportStep_d s.support r.support z ∧
    ∃ w, Rise_d D U p s.row s.value r.row w ∧ M.mem r.value w

theorem internal (wf : WellFounded (Below (D := D) (U := U) (V := V) (h := h)
    (p := p) (z := z))) : JumpMin_d D U V h p z := by
  rintro X ⟨i,e,u,a,b⟩
  let A : Set (RecordedJump D U V h p z) := {r | SelectsJump_d X r.row r.support r.value}
  obtain ⟨r,hr,min⟩ := wf.has_min A ⟨⟨i,e,u,a⟩,b⟩
  refine ⟨r.row,r.support,r.value,⟨r.occurs,hr⟩,?_⟩
  rintro j c v ⟨rec',sel⟩ ij step w rise lt
  exact min ⟨j,c,v,rec'⟩ sel ⟨ij,step,w,rise,lt⟩

theorem ranked (ctx : Along E.zf D N U V h p)
    (rank : ColumnRank_d D U p T (E.val H)) (wf : WellFounded (· < · : H.ToType → _ → Prop)) :
    WellFounded (Below (D := D) (U := U) (V := V) (h := h) (p := p) (z := z)) := by
  have reps (r : RecordedJump D U V h p z) : ∃ a : H.ToType, ∃ c,
      Rd_entry_d c (E.point a) T ∧ Rd_entry_d r.row r.value c := by
    obtain ⟨c,hc,cr⟩ := ctx.column (r.occurs.site ctx)
    obtain ⟨_,v⟩ := rank.get hc
    obtain ⟨a,rfl⟩ := E.points (rank.mem v)
    exact ⟨a,c,v,cr⟩
  choose f col written site using reps
  have dec {r s} (lt : Below r s) : f r < f s := by
    obtain ⟨_,_,w,step,l⟩ := lt
    exact E.point_lt.mp ((rank.lt (written r) (written s)).mp
      ⟨r.row,r.value,w,site r,((rank.col (written s)).read (site s)).mpr (ctx.after step),l⟩)
  constructor
  intro s
  induction s using (InvImage.wf f wf).induction with
  | h s ih => exact Acc.intro _ (fun r h => ih r (dec h))

end RecordedJump

def WellFoundedJumps (D U V h b : M.Domain) : Prop :=
  ∀ z, M.mem z b → ∀ p, Ancestors_d V h z p →
    WellFounded (RecordedJump.Below : RecordedJump D U V h p z → _ → Prop)

theorem WellFoundedJumps.internal {U V h b : M.Domain} (wf : WellFoundedJumps D U V h b) :
    Jumps_d D U V h b := fun z m p q => RecordedJump.internal (wf z m p q)

namespace Universe
variable {α β γ δ : Ordinal.{u}} {D U V N h b L₁ : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem wellFoundedJumps_in_L_iff (ctx : LimitProjection innerZF D N U V h L₁ b)
    (ln : L.IsLimitOrdinal N) : Jumps_d D U V h b ↔ WellFoundedJumps D U V h b := by
  refine ⟨fun test => ?_,WellFoundedJumps.internal⟩
  intro z m p ap
  have path := ctx.along ap
  obtain ⟨T,w,rank⟩ := path.enumerate ((ctx.jumps_iff ln).mpr test z m p ap)
  obtain ⟨ξ,rfl⟩ := inner_ordinals rank.1
  exact RecordedJump.ranked (E := inner.coordinates) (H := inner.axis ξ) path rank
    (wellFounded_lt : WellFounded (· < · : ξ.ToType → _ → Prop))

theorem induced_iff_wellFoundedJumps_in_L
    (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₁ (inner.val δ))
    (ln : L.IsLimitOrdinal (inner.val α)) :
    (∃ R F A, C.Induced (J := inner.axis γ) S (inner.axis δ) U V R F A) ↔
      WellFoundedJumps D U V (inner.val γ) (inner.val δ) := by
  rw [← wellFoundedJumps_in_L_iff ctx ln,← ctx.jumps_iff ln,← ctx.induce_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    (induced_in_L_iff r ctx).symm

end Universe
end InfinitaryCombinatorics.Constructible
