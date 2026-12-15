import InfinitaryCombinatorics.MAD.OrbitScale

/-!
# Adjoining a sparse shift

A reduced path involving the new shift either decreases its comparison
class or finishes with an old path starting in the new range. The latter
possibility traps neither old seed points nor nonempty cycles: a cycle
would have to enter its final comparison class twice, giving a strictly
shorter cycle. This uses neither a totalized inverse nor a bound on the
length of the words.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set Filter

noncomputable section

variable {G : Scale} {S : Set Shift} {A : Set (Set ℕ)}
  {f : Shift} {p q : Point} {w : Word}

theorem act_on_range (f : Shift) (p : Point) : On (act f p) (range f) :=
  (on_preimage f).mp (Eventually.of_forall fun _ => mem_range_self _)

private def Finishes (S : Set Shift) (f : Shift) (w : Word) (p q : Point) : Prop :=
  ∃ (u v : Word) (r : Point), w = u ++ (f,true) :: v ∧ Over S u ∧
    Path u (act f r) q ∧ Path v p r

private theorem classify (hb : Bounds G S) (hf : Fast G f)
    (ht : Thin G (range f)) (hs : Free S) (hw : Over (insert f S) w)
    (hr : Red w) (hp : Path w p q) :
    Over S w ∨ Finishes S f w p q ∨ Rises G q p := by
  induction w generalizing q with
  | nil => exact Or.inl over_nil
  | cons l w ih =>
    obtain ⟨r,hpr,he⟩ := hp
    obtain ⟨hl,hw⟩ := over_cons.mp hw
    have h := ih hw hr.tail hpr
    rcases hl with hlf | hl
    · rcases l with ⟨k,b⟩
      change k = f at hlf
      subst k
      cases b
      · change act f q = r at he
        subst r
        rcases h with ho | ⟨u,v,t,rfl,hu,he',_⟩ | hd
        · exact Or.inr (Or.inr ((hf q).then_near (hb.path ho hpr).symm))
        · have e := ht (act_on_range _ _) (act_on_range _ _) (hb.path hu he')
          have hu' : Red u := hr.tail.left
          rw [e] at he'
          have eu := hs hu hu' he'
          subst u
          exact (hr.next rfl).elim
        · exact Or.inr (Or.inr ((hf q).trans hd))
      · change act f r = q at he
        exact Or.inr (Or.inl ⟨[],w,r,rfl,over_nil,he,hpr⟩)
    · rcases h with ho | ⟨u,v,t,rfl,hu,he',hp'⟩ | hd
      · exact Or.inl (over_cons.mpr ⟨hl,ho⟩)
      · exact Or.inr (Or.inl ⟨l :: u,v,t,rfl,over_cons.mpr ⟨hl,hu⟩,
          ⟨r,he',he⟩,hp'⟩)
      · exact Or.inr (Or.inr ((hb.edge hl he).symm.then_rises hd))

theorem Free.insert_fast (hs : Free S) (hb : Bounds G S) (hf : Fast G f)
    (ht : Thin G (range f)) : Free (insert f S) := by
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | ind w ih =>
    intro hw hr p hp
    rcases classify hb hf ht hs hw hr hp with ho | ⟨u,v,r,rfl,hu,he,hv⟩ | hd
    · exact hs ho hr hp
    · have hr' : Red ((f,true) :: v) := hr.right
      have hv' : Over (insert f S) v := (over_cons.mp (over_append.mp hw).2).2
      have lt' := (hf r).then_near (hb.path hu he)
      rcases classify hb hf ht hs hv'.rev hr'.tail.rev hv.rev with
        ho | ⟨d,c,t,ev,hd,he',hc⟩ | hlo
      · exact (lt'.2 (hb.path ho hv.rev).2).elim
      · have e := ht (act_on_range _ _) (act_on_range _ _)
          ((hb.path hu he).trans (hb.path hd he').symm)
        have et := act_injective f e
        subst t
        have hrc : Red (dual v) := hr'.tail.rev
        have hoc := hv'.rev
        rw [ev] at hrc hoc
        have hlen := congrArg List.length ev
        simp [dual] at hlen
        have small : c.length < (u ++ (f,true) :: v).length := by
          simp only [List.length_append,List.length_cons]
          omega
        have ec := ih c small (over_cons.mp (over_append.mp hoc).2).2
          hrc.right.tail hc
        subst c
        have ev' := congrArg dual ev
        simp [dual,Function.comp_def] at ev'
        rw [ev'] at hr'
        exact (hr'.next rfl).elim
      · exact (hlo.2 lt'.1).elim
    · exact (hd.2 (Below.refl _)).elim

private theorem Finishes.avoids (ht : Finishes S f w p q) (ha : ADFamily A)
    (ho : range f ∈ Orthogonal (family S A)) : ¬ Seed A q := by
  obtain ⟨u,_,r,_,hu,he,_⟩ := ht
  rintro ⟨a,hma,hq⟩
  exact finite_inter.mp (orbit_orthogonal hu ho _ (subset_family S ha hma)) q
    (on_orbit.mpr ⟨act f r,act_on_range _ _,he⟩) hq

theorem Good.insert_shift (hg : Good S A) (hb : Bounds G S) (hf : Fast G f)
    (ht : Thin G (range f)) (ho : range f ∈ Orthogonal (family S A)) :
    Good (insert f S) A := by
  refine ⟨hg.ad,hg.free.insert_fast hb hf ht,?_⟩
  intro w hw hr p q hp hq he
  rcases classify hb hf ht hg.free hw hr he with h | h | hd
  · exact hg.sep h hr hp hq he
  · exact (h.avoids hg.ad ho hq).elim
  rcases classify hb hf ht hg.free hw.rev hr.rev he.rev with h | h | h
  · exact (hd.2 (hb.path h he.rev).2).elim
  · exact (h.avoids hg.ad ho hp).elim
  · exact (hd.2 h.1).elim

end
end InfinitaryCombinatorics.MADTheory.Orbit
