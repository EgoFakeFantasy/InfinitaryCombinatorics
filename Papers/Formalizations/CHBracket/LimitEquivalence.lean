import Formalizations.CHBracket.CutThreads

/-!
# The completion at a limit is the countable support limit

The isomorphism preserves every cone of a chart. In particular the
inverse-limit direction at countable cofinality uses actual fusion
of a thread of arbitrary regular open events.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

variable (a : LimitCut t) [OrderBot Λ] [WellFoundedLT Λ]

theorem thread_dense_at (v : Threads D t) (k : Iio t) (x : Plan D k.val)
    (hx : cone x ≤ v.val k) : ∃ p : Plan D t, thread a p ≤ v ∧ p.cut k.val ≤ x := by
  have lower (p : Plan D t) (i j : Iio t) (l : i ≤ j) (h : cone (p.cut j.val) ≤ v.val j) :
      cone (p.cut i.val) ≤ v.val i := by
    have m := project_cut (show i.val ≤ j.val from l) h
    rwa [cut_cut _ (show i.val ≤ j.val from l),v.property.1.2 i j l] at m
  rcases v.property.2 with ⟨f,inc,all⟩|⟨i,from_i⟩
  · let F : ℕ → Iio t := fun n => Nat.casesOn n k (fun j => max k (f j))
    have rise : Monotone F := monotone_nat_of_le_succ fun n => by
      cases n with
      | zero => exact le_max_left _ _
      | succ n => exact max_le_max le_rfl (inc (Nat.le_succ n))
    let g (n : ℕ) := (F n).val
    have mono : Monotone g := fun _ _ h => rise h
    obtain ⟨r,rx,h⟩ := continue_thread g mono (fun n => v.val (F n)) x hx
      (fun n => v.property.1.2 _ _ (rise (Nat.le_succ n)))
    refine ⟨r.cut t,fun j => ?_,?_⟩
    · obtain ⟨n,l⟩ := all j
      have le : j ≤ F (n+1) := l.trans (le_max_right _ _)
      apply lower _ j _ le
      rw [cut_cut _ (mem_Iio.mp (F (n+1)).property).le]
      exact h (n+1)
    rw [cut_cut _ (mem_Iio.mp k.property).le]
    exact rx
  · let d := max k i
    have kd : k.val ≤ d.val := show k ≤ d from le_max_left _ _
    have id' : i ≤ d := le_max_right _ _
    have e : cone ((x.cut ⊤).cut k.val) ≤ project (includeAt D kd) (v.val d) := by
      rw [resume_cut,v.property.1.2 k d (le_max_left _ _)]
      exact hx
    obtain ⟨r,rx,p,hp,sub⟩ := available_dense kd (b := v.val d) e
    have at_d : (p.cut t).cut d.val = p :=
      (p.cut_cut (mem_Iio.mp d.property).le).trans p.cut_self
    refine ⟨p.cut t,fun j => ?_,?_⟩
    · change cone ((p.cut t).cut j.val) ≤ v.val j
      rcases le_total j d with l|l
      · exact lower _ j d l (by rw [at_d]; exact sub)
      have eq : v.val j = includeAt D (show d.val ≤ j.val from l) (v.val d) := by
        rw [from_i j (id'.trans l),from_i d id',include_chain]
      rw [eq,at_cut,cut_cut _ (show d.val ≤ j.val from l),at_d]
      exact sub
    rw [cut_cut _ (mem_Iio.mp k.property).le,hp]
    exact le_resume.mp rx

theorem thread_dense (v : Threads D t) : ∃ p : Plan D t, thread a p ≤ v := by
  let i := a.nonempty.some
  obtain ⟨_,⟨x,rfl⟩,h⟩ := cone_dense.2 _ (v.property.1.1 i)
  obtain ⟨p,le,_⟩ := thread_dense_at a v i x h
  exact ⟨p,le⟩

theorem limit_link : DenseLink (thread (D := D) a) where
  mono := fun _ _ h i => cone_mono (cut_mono h i.val)
  dense := thread_dense a
  reflects := fun {_ _} e => (cone_limit (f := fun i : Iio t => i.val)
    a.later (fun i => (mem_Iio.mp i.property).le)).mpr e

def limitIso : Completion (Threads D t) ≃o BA D t := (limit_link (D := D) a).iso

theorem limit_cones (p : Plan D t) : limitIso a (cone (thread a p)) = cone p :=
  (limit_link a).iso_cone p

/-- The complete projection at any earlier cut, on every thread. -/
theorem limit_projects (v : Threads D t) (i : Iio t) :
    project (includeAt D (mem_Iio.mp i.property).le) (limitIso a (cone v)) = v.val i := by
  have upper : limitIso a (cone v) ≤ includeAt D (mem_Iio.mp i.property).le (v.val i) := by
    refine order_on_cones fun p h => (at_cut _).mpr (cone_le_of_dense fun q le => ?_)
    let r := splice le (mem_Iio.mp i.property).le
    have sub : cone r ≤ limitIso a (cone v) := (cone_mono (splice_le le _)).trans h
    have compat : cone (thread a r) ≤ cone v :=
      (limit_link a).projection.cone_embed.mp sub
    obtain ⟨w,wr,wv⟩ := DenseLink.common compat
    obtain ⟨z,zle⟩ := thread_dense a w
    have m : cone (z.cut i.val) ≤ cone (r.cut i.val) := zle.trans wr i
    have n : cone (z.cut i.val) ≤ v.val i := zle.trans wv i
    rw [show r.cut i.val = q from cut_splice _ _] at m
    obtain ⟨u,uz,uq⟩ := DenseLink.common m
    exact ⟨u,uq,(cone_mono uz).trans n⟩
  refine le_antisymm ((project_le _).mpr upper) ?_
  refine order_on_cones fun q e => cone_le_of_dense fun r l => ?_
  obtain ⟨p,m,k⟩ := thread_dense_at a v i r ((cone_mono l).trans e)
  have h : cone p ≤ limitIso a (cone v) :=
    (limit_cones a p).symm.le.trans ((limitIso a).monotone (cone_mono m))
  exact ⟨_,k,project_cut (mem_Iio.mp i.property).le h⟩

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
