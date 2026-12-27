import Formalizations.CHBracket.InternalDecision

/-!
# Well-founded extensional collapse of the internal ultrapower

Collapse on representatives, proving that equal images are exactly
the classes of equality modulo the source measure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

instance : Small.{0} (Rep W κ) := by
  have h : Function.Injective (fun a : Rep W κ => a.f) := by
    rintro ⟨u,_⟩ ⟨v,_⟩ t
    cases t
    rfl
  exact small_of_injective h

namespace Source
variable (S : Source κ)

theorem wf : WellFounded S.pred := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  obtain ⟨i,hi⟩ := (S.C.countMeet S.unc
    (P := fun n i => ((f (n+1)).f i).val ∈ ((f n).f i).val) h).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).elim
    ⟨fun n => ((f n).f i).val,hi⟩

def contents (a : S.T) (f : ∀ b, S.pred b a → Z) : Z := by
  exact ZFSet.range (fun b : {b : S.T // S.pred b a} => f b.val b.property)

def collapse : S.T → Z := S.wf.fix (C := fun _ => Z) S.contents

theorem predecessor (a : S.T) (x : Z) :
    x ∈ S.collapse a ↔ ∃ b, S.pred b a ∧ S.collapse b = x := by
  have eq : S.collapse a = S.contents a (fun b _ => S.collapse b) :=
    S.wf.fix_eq (C := fun _ => Z) S.contents a
  rw [eq]
  refine (ZFSet.mem_range (f := fun b : {b : S.T // S.pred b a} => S.collapse b.val)
    (x := x)).trans ?_
  exact ⟨fun ⟨b,e⟩ => ⟨b.val,b.property,e⟩,fun ⟨b,h,e⟩ => ⟨⟨b,h⟩,e⟩⟩

theorem below_image {a b : S.T} (h : S.pred a b) : S.collapse a ∈ S.collapse b :=
  (S.predecessor _ _).mpr ⟨a,h,rfl⟩

theorem replace {a b c : S.T} (h : a.f =ᶠ[S.U] b.f) :
    S.pred c a ↔ S.pred c b :=
  eventually_congr (h.mono fun _ e => by rw [e])

theorem congruent {a b : S.T} (h : a.f =ᶠ[S.U] b.f) : S.collapse a = S.collapse b := by
  apply ZFSet.ext
  intro x
  rw [S.predecessor,S.predecessor]
  exact exists_congr fun _ => and_congr_left' (S.replace h)

theorem replace_left {a b c : S.T} (h : a.f =ᶠ[S.U] b.f) :
    S.pred a c ↔ S.pred b c :=
  eventually_congr (h.mono fun _ e => by rw [e])

theorem identify (a b : S.T) (e : S.collapse a = S.collapse b) : a.f =ᶠ[S.U] b.f := by
  induction a using S.wf.induction generalizing b with
  | h a ih =>
    have s : ∀ᶠ i in S.U, (a.f i).val ⊆ (b.f i).val := by
      rcases S.splitting a b with l|l
      · exact l
      obtain ⟨_,u,v⟩ := S.separates l
      have w := S.below_image u
      rw [e] at w
      obtain ⟨c,hc,t⟩ := (S.predecessor _ _).mp w
      exact (v ((S.replace_left (ih _ u c t.symm)).mpr hc)).elim
    have t : ∀ᶠ i in S.U, (b.f i).val ⊆ (a.f i).val := by
      rcases S.splitting b a with l|l
      · exact l
      obtain ⟨_,u,v⟩ := S.separates l
      have w := S.below_image u
      rw [← e] at w
      obtain ⟨c,hc,t⟩ := (S.predecessor _ _).mp w
      exact (v ((S.replace_left (ih _ hc _ t)).mp hc)).elim
    exact (s.and t).mono fun _ p => Subtype.ext (ZFSet.ext fun _ => ⟨fun h => p.1 h,fun h => p.2 h⟩)

theorem collapse_mem (a b : S.T) : S.collapse a ∈ S.collapse b ↔ S.pred a b := by
  refine ⟨fun h => ?_,S.below_image⟩
  obtain ⟨c,hc,t⟩ := (S.predecessor _ _).mp h
  exact (S.replace_left (S.identify _ _ t)).mp hc

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
