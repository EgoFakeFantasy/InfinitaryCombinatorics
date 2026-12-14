import Mathlib.Order.Filter.Cofinite
import InfinitaryCombinatorics.MAD.Tight

/-!
# Points at infinity for the partial orbits of injections

We use germs of sequences escaping finite sets, not ultrafilters. A common
point of two sets is exactly an infinite intersection; partial inverses on
points have precisely the indicated domains, even for non-surjective maps.

See O. Guzmán, *Katětov order on MAD families*, §5, Definitions 35 and 44.
The germs give a convenient way of doing the finite-exception bookkeeping.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Filter Set

noncomputable section

abbrev Shift := ℕ ↪ ℕ

abbrev Ray := {x : ℕ → ℕ // Tendsto x cofinite cofinite}

def raySetoid : Setoid Ray where
  r x y := x.1 =ᶠ[cofinite] y.1
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h h' => h.trans h'⟩

def Point := Quotient raySetoid

def pt (x : Ray) : Point := Quotient.mk raySetoid x

theorem pt_eq {x y : Ray} : pt x = pt y ↔ x.1 =ᶠ[cofinite] y.1 :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ raySetoid x y h⟩

def rep (p : Point) : Ray := Quotient.out p

@[simp] theorem pt_rep (p : Point) : pt (rep p) = p := Quotient.out_eq p

theorem rep_pt (x : Ray) : (rep (pt x)).1 =ᶠ[cofinite] x.1 := pt_eq.mp (pt_rep _)

theorem rep_eq {p q : Point} : p = q ↔ (rep p).1 =ᶠ[cofinite] (rep q).1 := by
  rw [← pt_eq, pt_rep, pt_rep]

def On (p : Point) (s : Set ℕ) : Prop := ∀ᶠ n in cofinite, (rep p).1 n ∈ s

variable {p q : Point} {s t : Set ℕ}

theorem on_pt {x : Ray} : On (pt x) s ↔ ∀ᶠ n in cofinite, x.1 n ∈ s := by
  have h := (rep_pt x).mono (fun n e => show (rep (pt x)).1 n ∈ s ↔ x.1 n ∈ s by rw [e])
  exact ⟨fun k => k.congr h, fun k => k.congr (h.mono fun _ e => e.symm)⟩

theorem On.mono (h : On p s) (hst : s ⊆ t) : On p t :=
  Eventually.mono h fun _ k => hst k

theorem on_inter : On p (s ∩ t) ↔ On p s ∧ On p t := eventually_and

theorem On.infinite (h : On p s) : s.Infinite := by
  intro hf
  obtain ⟨_, hm, hn⟩ := (Eventually.and h
    ((rep p).2.eventually hf.eventually_cofinite_notMem)).exists
  exact hn hm

theorem exists_on : s.Infinite ↔ ∃ p, On p s := by
  constructor
  · intro hs
    let e := hs.natEmbedding s
    exact ⟨pt ⟨Subtype.val ∘ e,(Subtype.val_injective.comp e.injective).tendsto_cofinite⟩,
      on_pt.mpr (Eventually.of_forall fun n => (e n).2)⟩
  · rintro ⟨_,hp⟩
    exact hp.infinite

theorem finite_inter : (s ∩ t).Finite ↔ ∀ p, On p s → ¬ On p t := by
  rw [← not_infinite,exists_on]
  simp only [on_inter, not_exists, not_and]

def act (f : Shift) (p : Point) : Point :=
  pt ⟨f ∘ (rep p).1, f.injective.tendsto_cofinite.comp (rep p).2⟩

theorem rep_act (f : Shift) (p : Point) :
    (rep (act f p)).1 =ᶠ[cofinite] (f ∘ (rep p).1) := rep_pt _

theorem act_injective (f : Shift) : Function.Injective (act f) := by
  intro p q h
  exact rep_eq.mpr ((pt_eq.mp h).mono fun _ e => f.injective e)

theorem on_preimage (f : Shift) : On p (f ⁻¹' s) ↔ On (act f p) s :=
  (on_pt (s := s) (x := ⟨f ∘ (rep p).1, f.injective.tendsto_cofinite.comp (rep p).2⟩)).symm

theorem escapes {f u : ℕ → ℕ} (h : Tendsto (f ∘ u) cofinite cofinite) :
    Tendsto u cofinite cofinite := by
  apply tendsto_def.mpr
  intro a ha
  apply mem_of_superset (tendsto_def.mp h _ ((mem_cofinite.mp ha).image f).compl_mem_cofinite)
  intro n hn
  by_contra hna
  exact hn (mem_image_of_mem f hna)

theorem on_image (f : Shift) : On q (f '' s) ↔ ∃ p, On p s ∧ act f p = q := by
  constructor
  · intro h
    let u := Function.invFun f ∘ (rep q).1
    have he : (f ∘ u) =ᶠ[cofinite] (rep q).1 :=
      Eventually.mono h fun _ ⟨i,_,hi⟩ => Function.invFun_eq ⟨i,hi⟩
    let x : Ray := ⟨u,escapes ((rep q).2.congr' he.symm)⟩
    refine ⟨pt x, on_pt.mpr ?_, rep_eq.mpr ((rep_act f _).trans
      (((rep_pt x).fun_comp f).trans he))⟩
    exact Eventually.mono h fun n ⟨i,hi,heq⟩ => by
      change Function.invFun f ((rep q).1 n) ∈ s
      rw [← heq, Function.leftInverse_invFun f.injective i]
      exact hi
  · rintro ⟨p,hp,rfl⟩
    exact (on_preimage f).mp (hp.mono (subset_preimage_image f _))

end
end InfinitaryCombinatorics.MADTheory.Orbit
