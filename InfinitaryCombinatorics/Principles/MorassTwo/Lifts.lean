import InfinitaryCombinatorics.Principles.MorassTwo.Across
import InfinitaryCombinatorics.Principles.MorassTwo.Joint

/-! # Lifting a prescribed lower endpoint

For a member of an upper family, fix the action through x. Any lower
arrow from its image of x to the target top can be pulled back by
changing the embedding only above x. This uses coverage of arrows
at limits and both branches of the successor amalgamation.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

namespace Embedding

theorem Across.mem_left {p : Embedding M a b} (h : Across p) (l : a < b) :
    p ∈ leftFamily M a b := by
  obtain ⟨t,s,d,rfl⟩ := h.strict l
  exact ⟨⟨t,s,d⟩,rfl⟩

theorem slide_of_image {f : Embedding M a b} (l : x ≤ a) (m : y ≤ a)
    (e : f.level x = c) (v : f.level y = z) (t : Arrow M) (s : t.src = c) (d : t.dst = z)
    (cov : f.Covers (.arrow t)) :
    ∃ q : Embedding M x y, Across q ∧ f.cut l e ≫ₘ left t s d = q ≫ₘ f.cut m v := by
  obtain ⟨r,h,rfl⟩ := cov
  have sr := f.strict.injOn (r.lt.le.trans h) l
    ((f.source _ h).symm.trans (s.trans e.symm))
  have dr := f.strict.injOn h m ((f.target _ h).symm.trans (d.trans v.symm))
  exact ⟨_,.step r sr dr,(f.slide _ sr dr l m e v).symm⟩

end Embedding

open Embedding

def Lifts (F : Set (Embedding M a b)) : Prop :=
  ∀ ⦃f⦄, f ∈ F → ∀ ⦃x⦄ (l : x < a) ⦃c⦄ (e : f.level x = c) ⦃r : Embedding M c b⦄,
    Across r → ∃ s : Embedding M x a, Across s ∧ ∃ g ∈ F, f.cut l.le e ≫ₘ r = s ≫ₘ g

theorem Amalgamation.lifts {F : Set (Embedding M a b)} (h : Amalgamation F) : Lifts F := by
  intro f hf x l c e r hr
  rcases lt_or_ge c a with ca|ca
  · obtain ⟨u,v,w⟩ := h.fixed hf l (e.trans_lt ca)
    obtain rfl := (u x le_rfl).symm.trans e
    obtain ⟨s,p,hs,hp,rfl⟩ := hr.factor l.le h.grows.le
    refine ⟨s,hs,p,h.left (hp.mem_left h.grows),?_⟩
    rw [f.cut_eq_refl _ _ u v w,refl_then]
  have fx := ca.trans_eq e.symm
  obtain ⟨g,i,k,q⟩ := h
  rw [q] at hf
  rcases mem_insert_iff.mp hf with fg|⟨t,rfl⟩
  · subst g
    have ix : i ≤ x := le_of_not_gt fun p => l.not_ge (fx.trans_eq (k.fixed.level x p))
    obtain ⟨t,s,d,rfl⟩ := hr.strict (e.symm.trans_lt (f.lt l))
    have m : t ∈ Arrow.fibre M (f.level x) (f.level a) :=
      ⟨s.trans e.symm,d.trans f.top.symm⟩
    obtain ⟨u,v,w⟩ := k.full x a ix l le_rfl m
    obtain ⟨p,hp,t⟩ := slide_of_image l.le le_rfl e f.top t s d ⟨u,v.2.le,w⟩
    rw [f.cut_top] at t
    exact ⟨p,hp,f,q.symm ▸ mem_insert _ _,t⟩
  exact (l.not_ge (fx.trans_eq ((left_fixed _ _ _).level _ l))).elim

namespace Stages

variable (S : Stages M A) {i j k : A}

/-- The local statement is meaningful for arbitrary linear orders.
This lets the same induction step work for stages indexed internally
by the ordinals of an arbitrary model. -/
def LiftsAt (k : A) : Prop := ∀ {i}, i < k → Lifts (S.F i k)

theorem lifts_step (k : A) (ih : ∀ j, j < k → S.LiftsAt j) : S.LiftsAt k := by
  intro i ik f hf x l c e r hr
  by_cases lim : ∃ j, LastBefore j k
  · obtain ⟨j,last⟩ := lim
    rcases (last.2 i ik).eq_or_lt with rfl|ij
    · exact (S.successor last).lifts hf l e hr
    obtain ⟨p,hp,u,hu,rfl⟩ := S.factor ij last.1 hf
    have ex := (p.then_level u l.le).symm.trans e
    obtain ⟨t,ht,v,hv,w⟩ := (S.successor last).lifts hu (p.lt l) ex hr
    obtain ⟨s,hs,g,hg,q⟩ := ih _ last.1 ij hp l rfl ht
    refine ⟨s,hs,_,S.compose ij last.1 hg hv,?_⟩
    rw [← p.cut_then u l.le rfl (p.lt l).le ex,assoc,w,← assoc,q,assoc]
  obtain ⟨t,s,d,rfl⟩ := hr.strict (e.symm.trans_lt (f.lt l))
  obtain ⟨j,ij,jk,u,hu,p,hp,rfl,cov⟩ := S.finite_factor ik lim hf
    {.arrow t} (finite_singleton _) (by rintro _ (rfl : _ = _); exact d.le)
  have ex := (p.then_level u l.le).symm.trans e
  obtain ⟨v,hv,a⟩ := slide_of_image (p.lt l).le le_rfl ex u.top t s d (cov _ rfl)
  obtain ⟨w,hw,g,hg,q⟩ := ih _ jk ij hp l rfl hv
  refine ⟨w,hw,_,S.compose ij jk hg hu,?_⟩
  rw [← p.cut_then u l.le rfl (p.lt l).le ex,assoc,a,u.cut_top,← assoc,q,assoc]

theorem lifts [WellFoundedLT A] {k : A} : ∀ {i}, i < k → Lifts (S.F i k) :=
  by
    induction k using WellFoundedLT.induction with
    | ind j ih => exact S.lifts_step j ih

class Lifting : Prop where
  at_stage : ∀ k, S.LiftsAt k

instance [WellFoundedLT A] : S.Lifting := ⟨fun k => S.lifts (k := k)⟩

theorem lift_at [S.Lifting] (ik : i < k) : Lifts (S.F i k) :=
  Lifting.at_stage (S := S) k ik

end Stages
end InfinitaryCombinatorics.MorassTwo
